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
private def s39669 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15033983072) (lf 8781713149551467921500) (lf 155655)) (node (lf 128105521160329) (lf 954862087250018328) (lf 128105521160329) (lf 128105521160329)) (node (lf 14698586323) (lf 1117015867118256224) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735783) (lf 7674566188674247294990) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 351306061715726342) (lf 138551888470140) (lf 351306061715726342) (lf 351306061715726342)) (node (lf 103916265447589) (lf 8855446047466539712540) (lf 103916265447589) (lf 103916265447589)) (node (lf 1135028616763703452) (lf 891811142845382682) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 7852564533) (lf 7674584209669826576410) (lf 7852564533) (lf 7852564533))) (node (node (lf 51131384569883) (lf 13423067166) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860077) (lf 9371954888128416448552) (lf 68723570860077) (lf 68723570860077)) (node (lf 7181492323) (lf 990906279244038224) (lf 7181492323) (lf 7181492323)) (node (lf 139104664527037) (lf 8781541979780278698016) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123708011454617) (lf 117660629778496) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027620231151800) (lf 954868686198931508) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835915977) (lf 8191075019440519381000) (lf 136904835915977) (lf 136904835915977)) (node (lf 141303956119745) (lf 8117504244514963456060) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1351813) (lf 116561320050716) (lf 1351813) (lf 1351813)) (node (lf 4094009381) (lf 1008922874964869144) (lf 4094009381) (lf 4094009381)) (node (lf 122609976631495) (lf 9150666049822886068324) (lf 122609976631495) (lf 122609976631495)) (node (lf 7584211049) (lf 7305757407988951777294) (lf 7584211049) (lf 7584211049))) (node (node (lf 1237015) (lf 1080987068958376032) (lf 1237015) (lf 1237015)) (node (lf 1564839) (lf 9371720700947792756776) (lf 1564839) (lf 1564839)) (node (lf 140202833862815) (lf 1112511164489383968) (lf 140202833862815) (lf 140202833862815)) (node (lf 2040055) (lf 8191246166121964421146) (lf 2040055) (lf 2040055))) (node (node (lf 1302559) (lf 138549740404776) (lf 1302559) (lf 1302559)) (node (lf 106115557138605) (lf 7084333445201925619756) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307766132963) (lf 1044956071842349148) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358887647) (lf 9445732852826087604256) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 55528894341157) (lf 15302557796) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575462789314) (lf 116561655840826) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9150634525732254580904) (lf 8117414143935113560072) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522869) (lf 8781695117560772362300) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355901063) (lf 878307492130979886) (lf 13355901063) (lf 13355901063)) (node (lf 7449468943) (lf 900812294920142876) (lf 7449468943) (lf 7449468943)) (node (lf 6376104027) (lf 1112503466297262088) (lf 6376104027) (lf 6376104027)) (node (lf 132507192107217) (lf 8191291195521168441358) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2214797321) (lf 1135043458626453624) (lf 2214797321) (lf 2214797321)) (node (lf 12953526453) (lf 9297969753449839362088) (lf 12953526453) (lf 12953526453)) (node (lf 8657838175) (lf 1112516662316040228) (lf 8657838175) (lf 8657838175)) (node (lf 8523833435) (lf 8560289133987883630618) (lf 8523833435) (lf 8523833435))) (node (node (lf 105014032031887) (lf 98967723868206) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592315) (lf 8855446056262632734764) (lf 4362592315) (lf 4362592315)) (node (lf 108203214782563847118798886) (lf 1153051258992459884) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70927023808609) (lf 8191246171619522560036) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 6641602578041397330052) (lf 131956831289446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7114276942) (lf 8855446067257749012544) (lf 7114276942) (lf 7114276942)) (node (lf 68727060930661) (lf 8707800026287440527368) (lf 68727060930661) (lf 68727060930661)) (node (lf 3441009) (lf 8560289158177139441734) (lf 3441009) (lf 3441009)))) (node (node (node (lf 756688309476966532) (lf 1116999922454822970) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7583834157) (lf 7084360458003596869660) (lf 7583834157) (lf 7583834157)) (node (lf 52782799994908) (lf 1112479277443743758) (lf 52782799994908) (lf 52782799994908)) (node (lf 2007219) (lf 9445777878926756741134) (lf 2007219) (lf 2007219))) (node (node (lf 405355854179819538) (lf 138548666662936) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 138001394393243) (lf 116561655693352) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345490653) (lf 1112518862949941308) (lf 141302345490653) (lf 141302345490653)) (node (lf 68727329366109) (lf 8707601881097975398432) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 53330676293663) (lf 117659824472116) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325167) (lf 9298023799943902789678) (lf 17114325167) (lf 17114325167)) (node (lf 57731273498665) (lf 5903651732698609958920) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304359002353) (lf 8560289139485441769508) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15503581351) (lf 8264843990133075312664) (lf 15503581351) (lf 15503581351)) (node (lf 62128917192783) (lf 131955624050800) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091565) (lf 9445795890026731372552) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539325) (lf 8707863116264642429008) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1106053) (lf 16644595832) (lf 8781695136252470034526) (lf 1106053)) (node (lf 1044936279962468488) (lf 900822190256504856) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14698569875) (lf 1144046260975550576) (lf 14698569875) (lf 14698569875)) (node (lf 131407411994799) (lf 8707583856803861233678) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11678236815) (lf 125358554243172) (lf 11678236815) (lf 11678236815)) (node (lf 1098981675520925874) (lf 9372062967922403770396) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 69825498701855) (lf 1062947928685772826) (lf 69825498701855) (lf 69825498701855)) (node (lf 16712114357) (lf 8707601877799440515098) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241624093) (lf 95668786282536) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311925) (lf 9371972902526925963304) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504007331) (lf 1044949474772582480) (lf 15504007331) (lf 15504007331)) (node (lf 9445872513900345131196) (lf 8560226086891635212320) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1008911880453079192) (lf 131954281152576) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1153027620096901280) (lf 9371810779537410097204) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 132506789388489) (lf 9445453616455050592264) (lf 132506789388489) (lf 132506789388489)) (node (lf 9482770506747171569856) (lf 8781587031169715273788) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 2617319431) (lf 1116999920575774750) (lf 2617319431) (lf 2617319431)) (node (lf 7315234853) (lf 8412724187497681911832) (lf 7315234853) (lf 7315234853)) (node (lf 1108003719927611542) (lf 9372081028500401651824) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 62129722695761) (lf 8560136005003482988558) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671562903) (lf 1035953271707844708) (lf 10671562903) (lf 10671562903)) (node (lf 2023591) (lf 8264925063722461151272) (lf 2023591) (lf 2023591)) (node (lf 140202699579551) (lf 1112518861070893088) (lf 140202699579551) (lf 140202699579551)) (node (lf 8658034793) (lf 9445624763136495632410) (lf 8658034793) (lf 8658034793))) (node (node (lf 52228882915343) (lf 102266124582956) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472877) (lf 6862999537914772619308) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307766132901) (lf 1112519964609069148) (lf 130307766132901) (lf 130307766132901)) (node (lf 140203773386943) (lf 8781713116566119088160) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 450388552992489509) (lf 17047388286) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 128107132035271) (lf 8855446063959214129210) (lf 128107132035271) (lf 128107132035271)) (node (lf 893035) (lf 8781496930589865377800) (lf 893035) (lf 893035)) (node (lf 3522871) (lf 9445804925813288452156) (lf 3522871) (lf 3522871)))) (node (node (node (lf 21991843241990) (lf 878304193998700596) (lf 21991843241990) (lf 21991843241990)) (node (lf 130854635823270) (lf 8855193845887406506012) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832853203) (lf 1044933528968298504) (lf 14832853203) (lf 14832853203)) (node (lf 141303419347177) (lf 9445669792535699652622) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 87971199107208) (lf 86871619387416) (lf 87971199107208) (lf 87971199107208)) (node (lf 12953526441) (lf 8412553059507934543912) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329633) (lf 1153019921904435236) (lf 70925010329633) (lf 70925010329633)) (node (lf 16980599003) (lf 8707908122574102265882) (lf 16980599003) (lf 16980599003))) (node (node (lf 7010483411371519295630) (lf 14228504622) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341791) (lf 954862088726413358) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777063) (lf 5682236760618164142088) (lf 131407277777063) (lf 131407277777063)) (node (lf 70927023611969) (lf 9445624768634053771300) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8412526040113556504708) (lf 139654083887216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15705260226) (lf 9298185939426093072448) (lf 15705260226) (lf 15705260226)) (node (lf 504463088763568172) (lf 8560280116893024223240) (lf 504463088763568172) (lf 504463088763568172)) (node (lf 3424627) (lf 8707908146763358076998) (lf 3424627) (lf 3424627)))) (node (node (node (lf 900812294652502148) (lf 963877535526600768) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61575738523688) (lf 900822190524940316) (lf 61575738523688) (lf 61575738523688)) (node (lf 123709890978005) (lf 936847138313863182) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056403) (lf 6051252716781923729434) (lf 2056403) (lf 2056403))) (node (node (lf 120407194837147) (lf 95667980976156) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126004373065261210) (lf 1080973873006903336) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 141302345490593) (lf 1112503470458011718) (lf 141302345490593) (lf 141302345490593)) (node (lf 114852565098911132447113276) (lf 7674692299359418548256) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 432363708182921240) (lf 105565599039546) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 4362592289) (lf 1080973873409556526) (lf 4362592289) (lf 4362592289)) (node (lf 66528037642341) (lf 7674539163777948139528) (lf 66528037642341) (lf 66528037642341)) (node (lf 141304358969569) (lf 8707908128071660404772) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 2751782921) (lf 8264852997332330070040) (lf 2751782921) (lf 2751782921)) (node (lf 61579094270030) (lf 1117015866312949856) (lf 61579094270030) (lf 61579094270030)) (node (lf 1135039063399415980) (lf 6936669404126758780942) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 13087473688) (lf 8781695128555888640080) (lf 13087473688) (lf 13087473688))))) (node (node (node (node (lf 1204359) (lf 116561320017944) (lf 9445804944504986124382) (lf 1204359)) (node (lf 58277203640354) (lf 8265006119719660945432) (lf 58277203640354) (lf 58277203640354)) (node (lf 134155184283858) (lf 8855464099248444571744) (lf 134155184283858) (lf 134155184283858)) (node (lf 1080995317913796782) (lf 7305649321597894688782) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10403111059) (lf 1008923977362178134) (lf 10403111059) (lf 10403111059)) (node (lf 1515699) (lf 6420241649148895789096) (lf 1515699) (lf 1515699)) (node (lf 3542202753600629358622) (lf 846775146974248992) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 16443547861) (lf 8117414153830718210074) (lf 16443547861) (lf 16443547861))) (node (node (lf 12684861595) (lf 13423149096) (lf 12684861595) (lf 12684861595)) (node (lf 33538661785629) (lf 9150666016837537234984) (lf 33538661785629) (lf 33538661785629)) (node (lf 6778806309) (lf 1062963869255565392) (lf 6778806309) (lf 6778806309)) (node (lf 9445872510601273245884) (lf 8191345248612301635616) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 319523) (lf 1736904) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 9372026952319524274228) (lf 1630279) (lf 1630279)) (node (lf 128108474212521) (lf 8117306057544056471560) (lf 128108474212521) (lf 128108474212521)) (node (lf 3547567) (lf 8707854098070271393852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 1026927928699289640) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884133) (lf 6641539521041959993372) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510272537) (lf 806232303356608520) (lf 6510272537) (lf 6510272537)) (node (lf 7584194641) (lf 7674737325460087685134) (lf 7584194641) (lf 7584194641))) (node (node (lf 14429642899) (lf 1144039662764933220) (lf 14429642899) (lf 14429642899)) (node (lf 4362543157) (lf 9297942731852075089960) (lf 4362543157) (lf 4362543157)) (node (lf 1144037465621446814) (lf 1153057305031344160) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1153058410315284712) (lf 8707800036183045177370) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 105014166282395) (lf 117659287601196) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100905971869) (lf 8855274919476792344620) (lf 139100905971869) (lf 139100905971869)) (node (lf 9003074085041039229092) (lf 1112518865231642718) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 9445881518900173848766) (lf 7674692301558441803812) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 99517413531813) (lf 138552827412566) (lf 99517413531813) (lf 99517413531813)) (node (lf 127557309112518) (lf 1117002671636545600) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040960235) (lf 8191246156226359771144) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 8707800060372300988486) (lf 3522881) (lf 3522881)))) (node (node (node (lf 21991843241990) (lf 1008913530995081268) (lf 21991843241990) (lf 21991843241990)) (node (lf 3154485289) (lf 6420241642551826022428) (lf 3154485289) (lf 3154485289)) (node (lf 16846151899) (lf 1071955126732570632) (lf 16846151899) (lf 16846151899)) (node (lf 1153054011731837160) (lf 8781641049076476379150) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 101165808427144) (lf 102264782405656) (lf 101165808427144) (lf 101165808427144)) (node (lf 16711622825) (lf 900825489865179176) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313297) (lf 936852088599216188) (lf 70925010313297) (lf 70925010313297)) (node (lf 17114816699) (lf 9445795899922336022554) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191210140627843072142) (lf 131953073193006) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575611) (lf 954865387261345838) (lf 12953575611) (lf 12953575611)) (node (lf 9076870068535266394310) (lf 7305550239107557474312) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 70926889525345) (lf 8707800041680603316260) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 6912598055) (lf 5829873772398985314328) (lf 6912598055) (lf 6912598055)) (node (lf 5436465167) (lf 9298239982621621616704) (lf 5436465167) (lf 5436465167)) (node (lf 132507057873125) (lf 8560289124092278980616) (lf 132507057873125) (lf 132507057873125)) (node (lf 3424633) (lf 9445795924111591833670) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409156) (lf 1080971125838446656) (lf 1409156) (lf 1409156)) (node (lf 483379) (lf 8265006121918684200988) (lf 483379) (lf 483379)) (node (lf 139103053766813) (lf 1044933529370951694) (lf 139103053766813) (lf 139103053766813)) (node (lf 1728691) (lf 8117288053041151606810) (lf 1728691) (lf 1728691))) (node (node (lf 981886983818403986) (lf 14228357148) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738222026805) (lf 963886879764824104) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345375905) (lf 1112511167039520838) (lf 141302345375905) (lf 141302345375905)) (node (lf 139105067180221) (lf 8707709967489032486944) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 106113677910173) (lf 125356808634426) (lf 106113677910173) (lf 106113677910173)) (node (lf 8657575969) (lf 1080980470479323182) (lf 8657575969) (lf 8657575969)) (node (lf 504460889471877160) (lf 8707556831907562078216) (lf 504460889471877160) (lf 504460889471877160)) (node (lf 141304358772929) (lf 9445804912619148918820) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 7046766601) (lf 954855490180153368) (lf 7046766601) (lf 7046766601)) (node (lf 131956429430984) (lf 1117019164847833190) (lf 131956429430984) (lf 131956429430984)) (node (lf 69826572574823) (lf 8191048001141289992206) (lf 69826572574823) (lf 69826572574823)) (node (lf 13087637548) (lf 9445804936808404729936) (lf 13087637548) (lf 13087637548))))) (node (node (node (node (lf 1597603) (lf 1035935126880305176) (lf 9445804952201567518828) (lf 1597603)) (node (lf 1417261) (lf 1008916277895102488) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 9372063005305799114848) (lf 1761367) (lf 1761367)) (node (lf 62129856946281) (lf 8560027918612425900046) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1879244818) (lf 1117010368419266646) (lf 1879244818) (lf 1879244818)) (node (lf 2023609) (lf 900814494748737576) (lf 2023609) (lf 2023609)) (node (lf 140202833862875) (lf 1112503467907874848) (lf 140202833862875) (lf 140202833862875)) (node (lf 991351) (lf 8781496940485470027802) (lf 991351) (lf 991351))) (node (node (lf 14832378013) (lf 125355600674856) (lf 14832378013) (lf 14832378013)) (node (lf 4575080794195117834268) (lf 9372062974519473537064) (lf 4575080794195117834268) (lf 4575080794195117834268)) (node (lf 7852630117) (lf 1153035865829670992) (lf 7852630117) (lf 7852630117)) (node (lf 115457138711704186634616894) (lf 9445723845626832846880) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15235080355) (lf 16913072252) (lf 15235080355) (lf 15235080355)) (node (lf 56080328089606) (lf 8855301948771138011194) (lf 56080328089606) (lf 56080328089606)) (node (lf 136904835670185) (lf 8781388844198808289288) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522857) (lf 8707863105269526151228) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13355786375) (lf 1144021519011135528) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 6346436651858344083484) (lf 1433647) (lf 1433647)) (node (lf 6443155480) (lf 846775145363636232) (lf 6443155480) (lf 6443155480)) (node (lf 8657969233) (lf 8707754993589701623822) (lf 8657969233) (lf 8657969233))) (node (node (lf 1253401) (lf 1144040762276560998) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 900818892795314216) (lf 4362543129) (lf 4362543129)) (node (lf 53332690051153) (lf 936847139790258212) (lf 53332690051153) (lf 53332690051153)) (node (lf 1153058410315186360) (lf 8560280126788628873242) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 105014166282383) (lf 131952938975276) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298023808194401697948) (lf 1008916279237279788) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1099008067021611172) (lf 1071984266676387944) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70927023841393) (lf 8781496945983028166692) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 99517413499013) (lf 139653010145376) (lf 99517413499013) (lf 99517413499013)) (node (lf 127557309112456) (lf 1080980471687282752) (lf 127557309112456) (lf 127557309112456)) (node (lf 16846282987) (lf 9445624753240890982408) (lf 16846282987) (lf 16846282987)) (node (lf 3457381) (lf 8560280150977884684358) (lf 3457381) (lf 3457381)))) (node (node (node (lf 110512261111943) (lf 1116999922052169780) (lf 110512261111943) (lf 110512261111943)) (node (lf 7583686697) (lf 954857689471877148) (lf 7583686697) (lf 7583686697)) (node (lf 9224371956933029675162) (lf 1112473779885522958) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023669) (lf 8781650056275731136526) (lf 2023669) (lf 2023669))) (node (node (lf 50031738724379) (lf 117657945423896) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124059) (lf 8855301938875533361192) (lf 4094124059) (lf 4094124059)) (node (lf 6510223393) (lf 999902483382517820) (lf 6510223393) (lf 6510223393)) (node (lf 2072701) (lf 7674584212968361459744) (lf 2072701) (lf 2072701))) (node (node (lf 35736342749213) (lf 102266661453876) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325103) (lf 900825490267832366) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 8559928836122088685576) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 70926621089857) (lf 8560280132286187012132) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 15503532199) (lf 7084252369413516525592) (lf 15503532199) (lf 15503532199)) (node (lf 7449862223) (lf 9372081002112122585152) (lf 7449862223) (lf 7449862223)) (node (lf 130307900350637) (lf 8707908112678497615880) (lf 130307900350637) (lf 130307900350637)) (node (lf 3375485) (lf 8707854109065387671632) (lf 3375485) (lf 3375485)))) (node (node (node (lf 25290780827654) (lf 14228717763) (lf 25290780827654) (lf 25290780827654)) (node (lf 1466515) (lf 1135017067730141212) (lf 1466515) (lf 1466515)) (node (lf 139103053717661) (lf 1153019920428040206) (lf 139103053717661) (lf 139103053717661)) (node (lf 8121131109) (lf 8781370839695903424538) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537319477275) (lf 139648446742556) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504365) (lf 8412724196293774934056) (lf 33539064504365) (lf 33539064504365)) (node (lf 9445746397716005126304) (lf 1112518863621029958) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304224653533) (lf 8117459193125526880288) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 123708011454623) (lf 138550948364346) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171361) (lf 9298276001523035996206) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108608659657) (lf 6936696422425988169736) (lf 128108608659657) (lf 128108608659657)) (node (lf 141304224686305) (lf 8560181066288524214332) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 128104447402121) (lf 954857689203441688) (lf 128104447402121) (lf 128104447402121)) (node (lf 131956429430984) (lf 1080981572541087830) (lf 131956429430984) (lf 131956429430984)) (node (lf 4649083970763082022958) (lf 9445426598155821203470) (lf 4649083970763082022958) (lf 4649083970763082022958)) (node (lf 13087801408) (lf 9445732885811436437596) (lf 13087801408) (lf 13087801408)))))) (node (node (node (node (node (lf 286727) (lf 15302418532) (lf 9445795936206219739228) (lf 286727)) (node (lf 828755251310133384) (lf 8264952076524132401176) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14295916691) (lf 1135030265627770976) (lf 14295916691) (lf 14295916691)) (node (lf 132507192058031) (lf 8117288046444081840142) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96217938911367) (lf 139651400097918) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460773) (lf 8855464061865049227292) (lf 134702859460773) (lf 134702859460773)) (node (lf 1135030266232471708) (lf 936847139119169562) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980582645) (lf 8117306067439661121562) (lf 16980582645) (lf 16980582645))) (node (node (lf 4093911069) (lf 131951999451166) (lf 4093911069) (lf 4093911069)) (node (lf 68723570860061) (lf 8486529186987256873000) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504023779) (lf 990906275217506384) (lf 15504023779) (lf 15504023779)) (node (lf 139104664395965) (lf 9445624766435030515744) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 864779649745649816) (lf 123158187999296) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9445602264933595545760) (lf 8855301945472603127860) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136904835915945) (lf 8560009900915381501960) (lf 136904835915945) (lf 136904835915945)) (node (lf 141303419248833) (lf 8191291220809935880252) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1105927) (lf 1116999920441557020) (lf 1105927) (lf 1105927)) (node (lf 7315234853) (lf 1080980469002928152) (lf 7315234853) (lf 7315234853)) (node (lf 122609976533143) (lf 9150666050922397696102) (lf 122609976533143) (lf 122609976533143)) (node (lf 70926084202577) (lf 7674692289463813898254) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 2080579607) (lf 1117015865977405536) (lf 2080579607) (lf 2080579607)) (node (lf 1564823) (lf 6641611585233067819048) (lf 1564823) (lf 1564823)) (node (lf 140202699612375) (lf 1044933530578911264) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089207) (lf 8560181047596826542106) (lf 2089207) (lf 2089207))) (node (node (lf 18144022454287) (lf 139649252048936) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557138589) (lf 900815594528817196) (lf 106115557138589) (lf 106115557138589)) (node (lf 128108474425509) (lf 1062970470351863900) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358887615) (lf 8707908125872637149216) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 234211372563734562) (lf 16107864176) (lf 234211372563734562) (lf 234211372563734562)) (node (lf 963880284776317062) (lf 1135017069743407162) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9150666052578913616040) (lf 8191201120230085984264) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359031) (lf 9445777904215524180028) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 1080971124630487086) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 954855490448588828) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241869851) (lf 990890333439754248) (lf 6241869851) (lf 6241869851)) (node (lf 141303419363561) (lf 8560226076996030562318) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 88520954929289) (lf 1144050657881211000) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622761) (lf 7084387486198430908456) (lf 12416622761) (lf 12416622761)) (node (lf 6510338081) (lf 1062947929356861476) (lf 6510338081) (lf 6510338081)) (node (lf 8523833403) (lf 8707863086577828479002) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606218076303) (lf 102266258800686) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592303) (lf 6862999539014284247086) (lf 4362592303) (lf 4362592303)) (node (lf 131407277777123) (lf 1153057310131617900) (lf 131407277777123) (lf 131407277777123)) (node (lf 70927023808577) (lf 8560181053094384680996) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8412526040113757855906) (lf 136354877866086) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1794243) (lf 9150593972437638709312) (lf 1794243) (lf 1794243)) (node (lf 62129722662957) (lf 8781587002582412951560) (lf 62129722662957) (lf 62129722662957)) (node (lf 3457393) (lf 8707863110767084290118) (lf 3457393) (lf 3457393)))) (node (node (node (lf 900803497552822404) (lf 1135014320964337722) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7583834153) (lf 900818891990007836) (lf 7583834153) (lf 7583834153)) (node (lf 558499136593936412) (lf 846775145766289422) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 2056439) (lf 8781713106670514438158) (lf 2056439) (lf 2056439))) (node (node (lf 405355854314037266) (lf 86871887822876) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 855787295844221082) (lf 1008916278968844328) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025212065) (lf 1071960077420576828) (lf 123710025212065) (lf 123710025212065)) (node (lf 68726792364093) (lf 8781388857392947822624) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 35736342732825) (lf 125356405981236) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325151) (lf 116561655742510) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642343) (lf 6051225685288554807304) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304359002337) (lf 8707863092075386617892) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15503515783) (lf 8855139800492854706200) (lf 15503515783) (lf 15503515783)) (node (lf 61579094270030) (lf 1008923977697722454) (lf 61579094270030) (lf 61579094270030)) (node (lf 139104127590573) (lf 9445804897225986129928) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359103) (lf 8781650092559614853200) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 16913031292) (lf 9445777922907221852254) (lf 1204357)) (node (lf 1044936279962452104) (lf 7896044216647034552344) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8043744303020015894674) (lf 1144052858045317244) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773485231) (lf 8781370833098833657870) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95668115988614) (lf 131955624009840) (lf 95668115988614) (lf 95668115988614)) (node (lf 1098979476296319140) (lf 6862945487022662680606) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825364451359) (lf 1112518860668239898) (lf 69825364451359) (lf 69825364451359)) (node (lf 16980549861) (lf 8781388854094412939290) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805813403) (lf 98967321215016) (lf 10805813403) (lf 10805813403)) (node (lf 35738221912093) (lf 8855473075661373751336) (lf 35738221912093) (lf 35738221912093)) (node (lf 15772442787) (lf 1112516665268830288) (lf 15772442787) (lf 15772442787)) (node (lf 9445872513900345000124) (lf 8707800039481580060704) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1008911880453062808) (lf 136352327729216) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1630403) (lf 1135017069340753972) (lf 1630403) (lf 1630403)) (node (lf 132506789388457) (lf 6936714436824497684488) (lf 132506789388457) (lf 132506789388457)) (node (lf 9482770506746634698944) (lf 9445669817824467091516) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 4764803079) (lf 1144021518340046878) (lf 4764803079) (lf 4764803079)) (node (lf 7315365933) (lf 8855464059666025971736) (lf 7315365933) (lf 7315365933)) (node (lf 1108007568553853078) (lf 806222407751811080) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7584194665) (lf 8707709957593427836942) (lf 7584194665) (lf 7584194665))) (node (node (lf 10268893319) (lf 1080989267981631588) (lf 10268893319) (lf 10268893319)) (node (lf 2023575) (lf 8412499016312405999656) (lf 2023575) (lf 2023575)) (node (lf 1144037465621479638) (lf 1071955128343183392) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 113643749955258445950943288) (lf 8117504225823265783834) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86441664369572614550798358) (lf 105564659515436) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139101174472861) (lf 7084360466799689891884) (lf 139101174472861) (lf 139101174472861)) (node (lf 134705812644005) (lf 1044957171353976926) (lf 134705812644005) (lf 134705812644005)) (node (lf 9445881521099734106334) (lf 9445795903220870905888) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 95119098552483) (lf 123159664394326) (lf 95119098552483) (lf 95119098552483)) (node (lf 114912455614601) (lf 9298167921729048674362) (lf 114912455614601) (lf 114912455614601)) (node (lf 909419) (lf 9445579717244617195528) (lf 909419) (lf 909419)) (node (lf 3359035) (lf 8117504250012521594950) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1610686470) (lf 878307492533633076) (lf 1610686470) (lf 1610686470)) (node (lf 130853629116558) (lf 9150341751067296202780) (lf 130853629116558) (lf 130853629116558)) (node (lf 16846135515) (lf 1112516660436992008) (lf 16846135515) (lf 16846135515)) (node (lf 132507057856721) (lf 8191345238716696985614) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101165808427158) (lf 92369177608216) (lf 101165808427158) (lf 101165808427158)) (node (lf 12953526425) (lf 9150422822457658785832) (lf 12953526425) (lf 12953526425)) (node (lf 6510321745) (lf 891816092325429308) (lf 6510321745) (lf 6510321745)) (node (lf 16980598971) (lf 8781695098869074690074) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191075032088930599054) (lf 123156980039726) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341883) (lf 9150395804158429397038) (lf 8523341883) (lf 8523341883)) (node (lf 128108608413863) (lf 5903597689503081414664) (lf 128108608413863) (lf 128108608413863)) (node (lf 70926889590897) (lf 8117504231320823922724) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 8412526040113757855876) (lf 138555109113976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436465223) (lf 9298194946625347829824) (lf 5436465223) (lf 5436465223)) (node (lf 558507933760831532) (lf 8707854069482969071624) (lf 558507933760831532) (lf 558507933760831532)) (node (lf 3539315) (lf 8781695123058330501190) (lf 3539315) (lf 3539315)))) (node (node (node (lf 11611119749) (lf 1008913531800387648) (lf 11611119749) (lf 11611119749)) (node (lf 61576946499628) (lf 8855274910680699322396) (lf 61576946499628) (lf 61576946499628)) (node (lf 139103322218715) (lf 1112503466699915278) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056371) (lf 6936696432321592819738) (lf 2056371) (lf 2056371))) (node (node (lf 837756402579759250) (lf 102265050841116) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1126003273486450842) (lf 1117002670025932840) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 141302345474257) (lf 990900781685899334) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224768237) (lf 8117414157129253093408) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 432380750814494748) (lf 13423296570) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 4362575905) (lf 1117002670428586030) (lf 4362575905) (lf 4362575905)) (node (lf 62129454227497) (lf 8117261021547782684680) (lf 62129454227497) (lf 62129454227497)) (node (lf 141304358969537) (lf 8781695104366632828964) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 2751766537) (lf 6420223625954293252120) (lf 2751766537) (lf 2751766537)) (node (lf 61579094270030) (lf 1135030264822464608) (lf 61579094270030) (lf 61579094270030)) (node (lf 1135037413930598572) (lf 7305604285601620901902) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 13087506460) (lf 9445777915210640457808) (lf 13087506460) (lf 13087506460))))) (node (node (node (node (lf 1335431) (lf 963877532842246168) (lf 8781713156148537688168) (lf 1335431)) (node (lf 58278008963116) (lf 8412580072309605793816) (lf 58278008963116) (lf 58278008963116)) (node (lf 16376307922) (lf 9150666047623862812768) (lf 16376307922) (lf 16376307922)) (node (lf 1144046262788374702) (lf 7674584203072756809742) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14161240211) (lf 1026938375871692886) (lf 14161240211) (lf 14161240211)) (node (lf 1564857) (lf 6641602578033813061672) (lf 1564857) (lf 1564857)) (node (lf 4649011904371877330974) (lf 891811143248035872) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 16443547829) (lf 8191201130125690634266) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832345243) (lf 14228455464) (lf 14832345243) (lf 14832345243)) (node (lf 68723570810925) (lf 9298239969427482083368) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315726437) (lf 1112518864292118608) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 8560280130087163756576) (lf 2089087) (lf 2089087))) (node (node (lf 811043) (lf 15034024032) (lf 811043) (lf 811043)) (node (lf 56630687948871) (lf 900825491073138746) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803273) (lf 8191093033839028895752) (lf 136905372803273) (lf 136905372803273)) (node (lf 3383707) (lf 8781641074365243818044) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597689991) (lf 1080971124227833896) (lf 9597689991) (lf 9597689991)) (node (lf 15906218149) (lf 7084261378811794538524) (lf 15906218149) (lf 15906218149)) (node (lf 8120885273) (lf 720650715156185096) (lf 8120885273) (lf 8120885273)) (node (lf 70926084153425) (lf 8117459183229922230286) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10671546503) (lf 1080990367493259366) (lf 10671546503) (lf 10671546503)) (node (lf 3825639465) (lf 9371729708147047514152) (lf 3825639465) (lf 3825639465)) (node (lf 1144036915530088606) (lf 846775147242684452) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445854497302812360888) (lf 8781587012478017601562) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122606352326811) (lf 123156845821996) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100905906333) (lf 9297996777246626889772) (lf 139100905906333) (lf 139100905906333)) (node (lf 1062977070778040484) (lf 1071978769118249054) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 9408965512754617893054) (lf 8117414159328276348964) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 95119098552453) (lf 131956428636256) (lf 95119098552453) (lf 95119098552453)) (node (lf 114362699792520) (lf 1135017070146060352) (lf 114362699792520) (lf 114362699792520)) (node (lf 15906726115) (lf 8560181037701221892104) (lf 15906726115) (lf 15906726115)) (node (lf 3547567) (lf 8781587036667273412678) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2684551177) (lf 1026927929504596020) (lf 2684551177) (lf 2684551177)) (node (lf 4362461229) (lf 6641602571436743295004) (lf 4362461229) (lf 4362461229)) (node (lf 14967070875) (lf 1112519958971924488) (lf 14967070875) (lf 14967070875)) (node (lf 1085498367919587536) (lf 9445723835731228196878) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1269787) (lf 105563317338136) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 954868685393625128) (lf 16711622809) (lf 16711622809)) (node (lf 53332555735073) (lf 936852084572684348) (lf 53332555735073) (lf 53332555735073)) (node (lf 16846250171) (lf 9445804907121590779930) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140077751713934) (lf 136351119769646) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 8855274920576303972398) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266394278) (lf 7674485120582419595272) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 70926889525313) (lf 8781587017975575740452) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 11342766243) (lf 6420169582758764707864) (lf 11342766243) (lf 11342766243)) (node (lf 6375989319) (lf 9372026958916594040896) (lf 6375989319) (lf 6375989319)) (node (lf 139104396091627) (lf 8707863076682223829000) (lf 139104396091627) (lf 139104396091627)) (node (lf 3449251) (lf 9445804931310846591046) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409180) (lf 1116999922857476160) (lf 1409180) (lf 1409180)) (node (lf 1482931) (lf 8486367050803601473564) (lf 1482931) (lf 1482931)) (node (lf 139103322218709) (lf 1062947927880466446) (lf 139103322218709) (lf 139103322218709)) (node (lf 9224480056518695862450) (lf 8191075029336124031002) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 981886983952621714) (lf 123155772080156) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026797) (lf 1008922876038610984) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214564942032) (lf 1044943977214443590) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 139105067049149) (lf 8781496943784004911136) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 123705863954589) (lf 126456320278586) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268288241696) (lf 9150620984139798331438) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 540493534982864936) (lf 8781343808202534502408) (lf 540493534982864936) (lf 540493534982864936)) (node (lf 141304224751857) (lf 7674737350748855124028) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 89464347826474012186542088) (lf 8412471985918548705304) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 15034097864) (lf 1144040762612105318) (lf 15034097864) (lf 15034097864)) (node (lf 62129856897071) (lf 8559982882616152113166) (lf 62129856897071) (lf 62129856897071)) (node (lf 13087653934) (lf 8560289170271767347292) (lf 13087653934) (lf 13087653934))))) (node (node (node (node (lf 873787397950718084) (lf 1080971123154092056) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 368677) (lf 1080973871933161496) (lf 368677) (lf 368677)) (node (lf 5839151175) (lf 9372081019704308629600) (lf 5839151175) (lf 5839151175)) (node (lf 70926084202605) (lf 8707601871202370748430) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 3489857554) (lf 1144031966183538774) (lf 3489857554) (lf 3489857554)) (node (lf 1564851) (lf 954857690277183528) (lf 1564851) (lf 1564851)) (node (lf 123710025195679) (lf 990890335050367008) (lf 123710025195679) (lf 123710025195679)) (node (lf 1040503) (lf 9445579727140221845530) (lf 1040503) (lf 1040503))) (node (node (lf 121508719763613) (lf 126455112319016) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187757) (lf 9372080988917983051816) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315693605) (lf 999920075568562268) (lf 7315693605) (lf 7315693605)) (node (lf 115457138711701987074490430) (lf 8560289137286418513952) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1017911383462019235) (lf 17047289982) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 127008023060679) (lf 9150449853951027707962) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579048063176) (lf 9445471630853560107016) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375413) (lf 8781650081564498575420) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134610055) (lf 1026927928967725100) (lf 10134610055) (lf 10134610055)) (node (lf 385039) (lf 6641584557038233780252) (lf 385039) (lf 385039)) (node (lf 8053768216) (lf 891811141637423112) (lf 8053768216) (lf 8053768216)) (node (lf 111225898279995991999184976) (lf 8781541969884674048014) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 2214797321) (lf 1117024662070427760) (lf 2214797321) (lf 2214797321)) (node (lf 8120705081) (lf 8264952085320225423400) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329693) (lf 1112503468176310308) (lf 70925010329693) (lf 70925010329693)) (node (lf 2056315) (lf 8707854079378573721626) (lf 2056315) (lf 2056315))) (node (node (lf 122606352326799) (lf 136350985551916) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808194401632412) (lf 1008922876307046444) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892455) (lf 1153049059969204328) (lf 1892455) (lf 1892455)) (node (lf 70927023841377) (lf 9445579732637779984420) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125906229502117) (lf 126459138850916) (lf 125906229502117) (lf 125906229502117)) (node (lf 745551) (lf 1135023667215827008) (lf 745551) (lf 745551)) (node (lf 1126030764565946594) (lf 8117504215927661133832) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3539301) (lf 8707854103567829532742) (lf 3539301) (lf 3539301)))) (node (node (node (lf 92919001325701) (lf 1135014320561684532) (lf 92919001325701) (lf 92919001325701)) (node (lf 7583834159) (lf 954858788983521308) (lf 7583834159) (lf 7583834159)) (node (lf 1810525) (lf 806232303759261710) (lf 1810525) (lf 1810525)) (node (lf 2056437) (lf 9445732842930482954254) (lf 2056437) (lf 2056437))) (node (node (lf 261225272941174802) (lf 123155503644696) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 4228341787) (lf 9150449844055423057960) (lf 4228341787) (lf 4228341787)) (node (lf 8657838113) (lf 1112511166368432188) (lf 8657838113) (lf 8657838113)) (node (lf 70926889492573) (lf 8117306070738196004896) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 53328528793629) (lf 105565196386356) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325087) (lf 8486367060699206123566) (lf 12819325087) (lf 12819325087)) (node (lf 1908841) (lf 8707502788712033533960) (lf 1908841) (lf 1908841)) (node (lf 70926620958785) (lf 8707854084876131860516) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11745419427) (lf 900805697581842456) (lf 11745419427) (lf 11745419427)) (node (lf 6375989263) (lf 117661972889686) (lf 6375989263) (lf 6375989263)) (node (lf 139104127639725) (lf 8781695088973470040072) (lf 139104127639725) (lf 139104127639725)) (node (lf 3391869) (lf 8781641085360360095824) (lf 3391869) (lf 3391869)))) (node (node (node (lf 42882966872070) (lf 123158725681248) (lf 42882966872070) (lf 42882966872070)) (node (lf 1482805) (lf 1080980469271363612) (lf 1482805) (lf 1482805)) (node (lf 1135030266232520916) (lf 806232304564568090) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8121131061) (lf 9445453626350655242266) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129505521691) (lf 92369580261406) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064504349) (lf 8855446054063609479208) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564843680) (lf 1112519963132674118) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304224653501) (lf 8191246169420499304480) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 106113677893785) (lf 139650460008506) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197728417) (lf 7084387492795500675124) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108608659625) (lf 7305631303900850290696) (lf 128108608659625) (lf 128108608659625)) (node (lf 141304224686273) (lf 8707755018878469062716) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 101716168319113) (lf 7084333434206809341976) (lf 101716168319113) (lf 101716168319113)) (node (lf 6107619411) (lf 1117010369560117334) (lf 6107619411) (lf 6107619411)) (node (lf 132507192090855) (lf 6051252710184853962766) (lf 132507192090855) (lf 132507192090855)) (node (lf 1638595) (lf 8707908158857985982556) (lf 1638595) (lf 1638595)))))) (node (node (node (node (node (lf 286739) (lf 15436636262) (lf 9445804943405474496604) (lf 286739)) (node (lf 1044936279962468516) (lf 9150395792063801491480) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14698602707) (lf 1135032464651026532) (lf 14698602707) (lf 14698602707)) (node (lf 140203907735727) (lf 8191075022739054264334) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10604372102) (lf 117661972848726) (lf 10604372102) (lf 10604372102)) (node (lf 846777897163571364) (lf 9150611967044938924060) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1826911) (lf 1112503467505221658) (lf 1826911) (lf 1826911)) (node (lf 16712114405) (lf 8191093043734633545754) (lf 16712114405) (lf 16712114405))) (node (node (lf 6241394717) (lf 138549069316126) (lf 6241394717) (lf 6241394717)) (node (lf 35738221977645) (lf 8855464068462118993960) (lf 35738221977645) (lf 35738221977645)) (node (lf 15772459235) (lf 999913478498795600) (lf 15772459235) (lf 15772459235)) (node (lf 139104127525053) (lf 8117504229121800667168) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1008894837821505688) (lf 125357211287616) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1153027620231151776) (lf 9150449850652492824628) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 128108608430249) (lf 8707583853505326350344) (lf 128108608430249) (lf 128108608430249)) (node (lf 9482770506747171700960) (lf 8560226102284798001212) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1006706695) (lf 1135014318951071772) (lf 1006706695) (lf 1006706695)) (node (lf 7315365933) (lf 1117009266021957656) (lf 7315365933) (lf 7315365933)) (node (lf 1108007568553951430) (lf 9298276037806919712880) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8657969263) (lf 8117414147233648443406) (lf 8657969263) (lf 8657969263))) (node (node (lf 5838725143) (lf 1135030264486920288) (lf 5838725143) (lf 5838725143)) (node (lf 2023615) (lf 6862972514117985091624) (lf 2023615) (lf 2023615)) (node (lf 122610245099679) (lf 1112516662047604768) (lf 122610245099679) (lf 122610245099679)) (node (lf 2023655) (lf 8707755000186771390490) (lf 2023655) (lf 2023655))) (node (node (lf 52229017165851) (lf 95669054717996) (lf 52229017165851) (lf 52229017165851)) (node (lf 139101174472885) (lf 954858790057263148) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307497681061) (lf 1112518865097424988) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358756543) (lf 8781695102167609573408) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 450384154677518370) (lf 16644735096) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 1035937878814244998) (lf 1080980471284629562) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925227) (lf 8560136001704948105224) (lf 1925227) (lf 1925227)) (node (lf 3408183) (lf 8781713131959281877052) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7305658333200028598407) (lf 1116999921649516590) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131404458745999) (lf 8264898035527627112476) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376087579) (lf 1112510063367127048) (lf 6376087579) (lf 6376087579)) (node (lf 132507192074449) (lf 8707800029585975410702) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 101715631349897) (lf 1144052856904466556) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622745) (lf 900822191330246696) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329681) (lf 1112518861339328548) (lf 70925010329681) (lf 70925010329681)) (node (lf 17114833147) (lf 8781650062872800903194) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606218043535) (lf 105564793733166) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592287) (lf 7084360467899201519662) (lf 4362592287) (lf 4362592287)) (node (lf 128108608643271) (lf 1153052358504087662) (lf 128108608643271) (lf 128108608643271)) (node (lf 70927023743073) (lf 8707755005684329529380) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 8412490009117514285188) (lf 136355548954736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925315) (lf 9298167925027583557696) (lf 1925315) (lf 1925315)) (node (lf 68727060930605) (lf 9445669789237164769288) (lf 68727060930605) (lf 68727060930605)) (node (lf 3482023) (lf 8781650087062056714310) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900812293645844612) (lf 1144021520219095098) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35187459457064) (lf 8855247889082935050268) (lf 35187459457064) (lf 35187459457064)) (node (lf 68175962783772) (lf 891811142040076302) (lf 68175962783772) (lf 68175962783772)) (node (lf 2023603) (lf 9445795893325266255886) (lf 2023603) (lf 2023603))) (node (node (lf 87421711769747) (lf 92369446043676) (lf 87421711769747) (lf 87421711769747)) (node (lf 1126004373065261234) (lf 1026930677478359080) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 141302345490641) (lf 1112519962461585468) (lf 141302345490641) (lf 141302345490641)) (node (lf 114852675792889672658419772) (lf 9445471644047699640352) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 53330676293657) (lf 131953475846196) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 1026930677881012270) (lf 1581121) (lf 1581121)) (node (lf 62129454243881) (lf 6936669400828223897608) (lf 62129454243881) (lf 62129454243881)) (node (lf 141304359002305) (lf 8781650068370359042084) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8486285992611741450374) (lf 9150287705672744402968) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6443114574) (lf 1117010368754810966) (lf 6443114574) (lf 6443114574)) (node (lf 1135039063399416036) (lf 5903651735997144842254) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3383707) (lf 9445732879214366670928) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 17047249022) (lf 8781713150650979549278) (lf 1335429)) (node (lf 3959808035) (lf 900825488791437336) (lf 3959808035) (lf 3959808035)) (node (lf 134155184283858) (lf 9371954913417183887446) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203773452463) (lf 9445453619753585475598) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 136353670520952) (lf 1204243) (lf 1204243)) (node (lf 1098981675319574692) (lf 9297915704756752678942) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 69825364418591) (lf 806234503990509600) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980549845) (lf 7305757414586021543962) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914654638235) (lf 102265856147496) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311917) (lf 9150620980841263448104) (lf 68723839311917) (lf 68723839311917)) (node (lf 8634112179769926238370) (lf 1062963868517138483) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445872513899808129212) (lf 8781587015776552484896) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1335331) (lf 138551351017536) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 1080980470881976372) (lf 1728707) (lf 1728707)) (node (lf 136904835899593) (lf 7305649318299359805448) (lf 136904835899593) (lf 136904835899593)) (node (lf 9482770504547611443392) (lf 8191345264005464424508) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 4764852231) (lf 878307491728326696) (lf 4764852231) (lf 4764852231)) (node (lf 59927477723173) (lf 9150611964845915668504) (lf 59927477723173) (lf 59927477723173)) (node (lf 9076798001593970114710) (lf 806229004821676040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926084186193) (lf 8781496933888400261134) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14429659287) (lf 1117018065000661092) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361316282518) (lf 8486285992607378423848) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1008928926708973726) (lf 1112519960582537248) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141303956283625) (lf 8191291202118238208026) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88521357615255) (lf 13423181868) (lf 88521357615255) (lf 88521357615255)) (node (lf 103915996946589) (lf 9297969755648862617644) (lf 103915996946589) (lf 103915996946589)) (node (lf 134706081079461) (lf 1112516666208354398) (lf 134706081079461) (lf 134706081079461)) (node (lf 9445881521099734106302) (lf 9445804910420125663264) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99517413499043) (lf 125358687682646) (lf 99517413499043) (lf 99517413499043)) (node (lf 128106595147913) (lf 9298185936127558189114) (lf 128106595147913) (lf 128106595147913)) (node (lf 876643) (lf 7674737322161552801800) (lf 876643) (lf 876643)) (node (lf 3440955) (lf 8191291226307494019142) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2684428294) (lf 109964250480692) (lf 2684428294) (lf 2684428294)) (node (lf 130854635823246) (lf 9297915703657241051164) (lf 130854635823246) (lf 130854635823246)) (node (lf 14832853147) (lf 1062947927477813256) (lf 14832853147) (lf 14832853147)) (node (lf 141303419347153) (lf 8560280120191559106574) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101165338640520) (lf 94568200896536) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711688377) (lf 9297996775047603634216) (lf 16711688377) (lf 16711688377)) (node (lf 8657838173) (lf 1112497972228702268) (lf 8657838173) (lf 8657838173)) (node (lf 17114816747) (lf 9445777885523826507802) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843104918) (lf 125356003328046) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341871) (lf 9297969756748374245422) (lf 8523341871) (lf 8523341871)) (node (lf 131407143526599) (lf 6051171642093026263048) (lf 131407143526599) (lf 131407143526599)) (node (lf 70926889590881) (lf 8191291207615796346916) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 3154452519) (lf 139654620758136) (lf 3154452519) (lf 3154452519)) (node (lf 6376005711) (lf 9371981922920320254016) (lf 6376005711) (lf 6376005711)) (node (lf 558506284292014124) (lf 8781641045777941495816) (lf 558506284292014124) (lf 558506284292014124)) (node (lf 3375481) (lf 9445777909713082318918) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11544002692) (lf 1026927930309902400) (lf 11544002692) (lf 11544002692)) (node (lf 61576946483240) (lf 954868684588318748) (lf 61576946483240) (lf 61576946483240)) (node (lf 123709890977949) (lf 990890333842407438) (lf 123709890977949) (lf 123709890977949)) (node (lf 1859795) (lf 7305631313796454940698) (lf 1859795) (lf 1859795))) (node (node (lf 981871590655615122) (lf 105563585773596) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1126004372998078618) (lf 1135017068535447592) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890896033) (lf 1112510067527876678) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304224768221) (lf 8191201133424225517600) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 432380750814478360) (lf 14228602938) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 8657575997) (lf 1008922876441264174) (lf 8657575997) (lf 8657575997)) (node (lf 66527500738601) (lf 8191047997842755108872) (lf 66527500738601) (lf 66527500738601)) (node (lf 141304358904033) (lf 9445777891021384646692) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 7046766629) (lf 6641584554839210524696) (lf 7046766629) (lf 7046766629)) (node (lf 7516979281) (lf 1035953272043389028) (lf 7516979281) (lf 7516979281)) (node (lf 1135039063399366828) (lf 7674539167076483022862) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 13087522846) (lf 8781713142954398154832) (lf 13087522846) (lf 13087522846))))) (node (node (node (node (lf 1597575) (lf 1008913529116033048) (lf 9445795942803289505896) (lf 1597575)) (node (lf 58278008946722) (lf 116561655562264) (lf 58278008946722) (lf 58278008946722)) (node (lf 134155184283858) (lf 9372026976508780085344) (lf 134155184283858) (lf 134155184283858)) (node (lf 1144046262788341934) (lf 8117306060842591354894) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 945853788618670227) (lf 1035945575126450262) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1515687) (lf 6862963506918730334248) (lf 1515687) (lf 1515687)) (node (lf 4649011904371608895518) (lf 1112497970349654048) (lf 4649011904371608895518) (lf 4649011904371608895518)) (node (lf 16443416757) (lf 8560136011600552755226) (lf 16443416757) (lf 16443416757))) (node (node (lf 121508719730843) (lf 117659019165736) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570810909) (lf 9372026945722454507560) (lf 68723570810909) (lf 68723570810909)) (node (lf 59930430971941) (lf 1071971072536854608) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023726687) (lf 8707854082677108604960) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11208532131) (lf 16107765872) (lf 11208532131) (lf 11208532131)) (node (lf 56080865017927) (lf 954868686601584698) (lf 56080865017927) (lf 56080865017927)) (node (lf 136905372803241) (lf 8560027915313891016712) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490079) (lf 9445723861019995635772) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 1116999921246863400) (lf 10134560903) (lf 10134560903)) (node (lf 15906349229) (lf 954849992890368028) (lf 15906349229) (lf 15906349229)) (node (lf 8120967193) (lf 1112477078017802248) (lf 8120967193) (lf 8120967193)) (node (lf 8657969257) (lf 8191246159524894654478) (lf 8657969257) (lf 8657969257))) (node (node (lf 14429708439) (lf 1117019164512288870) (lf 14429708439) (lf 14429708439)) (node (lf 8120639541) (lf 6862999535715749363752) (lf 8120639541) (lf 8120639541)) (node (lf 1843297) (lf 891811143516471332) (lf 1843297) (lf 1843297)) (node (lf 1153058410315284664) (lf 9445669799132769419290) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521357582479) (lf 125355869110316) (lf 88521357582479) (lf 88521357582479)) (node (lf 7084401006900703232156) (lf 8855301941074556616748) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1099005867797004452) (lf 1153057309192093790) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 2105473) (lf 8191201135623248773156) (lf 2105473) (lf 2105473))) (node (node (lf 125905692598437) (lf 136354475212896) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044949476249747592) (lf 963886881375436864) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16846266603) (lf 8707754990291166740488) (lf 16846266603) (lf 16846266603)) (node (lf 3514795) (lf 9445669823322025230406) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001325703) (lf 1035935128759353396) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583686701) (lf 6862963500321660567580) (lf 7583686701) (lf 7583686701)) (node (lf 14698569883) (lf 1153019920025387016) (lf 14698569883) (lf 14698569883)) (node (lf 1153054011731837136) (lf 8560289127390813863950) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 32437673631771) (lf 13423018008) (lf 32437673631771) (lf 32437673631771)) (node (lf 9150449853405299277976) (lf 8265006128515753967656) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010313249) (lf 1112503469786923068) (lf 70925010313249) (lf 70925010313249)) (node (lf 16846119099) (lf 6936714450018637217824) (lf 16846119099) (lf 16846119099))) (node (node (lf 1318945) (lf 138550143057966) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 9150422825756193669166) (lf 12953575583) (lf 12953575583)) (node (lf 9076843046387410583718) (lf 8117206978352254140424) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 70926889394241) (lf 9445669804630327558180) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 11745435815) (lf 6641530511643681980440) (lf 11745435815) (lf 11745435815)) (node (lf 7449731143) (lf 9298276011418640646208) (lf 7449731143) (lf 7449731143)) (node (lf 132507057873069) (lf 8781650052977196253192) (lf 132507057873069) (lf 132507057873069)) (node (lf 3473785) (lf 8191345275000580702288) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11544002692) (lf 1135014321366990912) (lf 11544002692) (lf 11544002692)) (node (lf 1532083) (lf 8855301932278463594524) (lf 1532083) (lf 1532083)) (node (lf 123709890928797) (lf 1112518859862933518) (lf 123709890928797) (lf 123709890928797)) (node (lf 2007157) (lf 8560009910810986151962) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 131951865233436) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 1026937274548125736) (lf 35738222026781) (lf 35738222026781)) (node (lf 1013431976714698912) (lf 1112516664597741638) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304224719085) (lf 9445579730438756728864) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 106113677910169) (lf 131953878499386) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691421857) (lf 9298194936729743179822) (lf 106115691421857) (lf 106115691421857)) (node (lf 132506789404901) (lf 9445426594857286320136) (lf 132506789404901) (lf 132506789404901)) (node (lf 141304224751841) (lf 8117459208518689669180) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 92919941079177) (lf 6420241640352802766872) (lf 92919941079177) (lf 92919941079177)) (node (lf 16107839688) (lf 1135043458961997944) (lf 16107839688) (lf 16107839688)) (node (lf 69826572574767) (lf 8707556835206096961550) (lf 69826572574767) (lf 69826572574767)) (node (lf 13087703092) (lf 8707863122861712195676) (lf 13087703092) (lf 13087703092))))) (node (node (node (node (lf 1122437) (lf 1116999920173121560) (lf 1122437) (lf 1122437)) (node (lf 499757) (lf 1117002668952191000) (lf 499757) (lf 499757)) (node (lf 6376054855) (lf 8855473108646722584676) (lf 6376054855) (lf 6376054855)) (node (lf 62129856946257) (lf 8781388847497343172622) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3489890322) (lf 1026943873429831776) (lf 3489890322) (lf 3489890322)) (node (lf 1466535) (lf 8264916056523206393896) (lf 1466535) (lf 1466535)) (node (lf 140202833862871) (lf 1112510064977739808) (lf 140202833862871) (lf 140202833862871)) (node (lf 974951) (lf 7674737332057157451802) (lf 974951) (lf 974951))) (node (node (lf 14832607389) (lf 131952670539816) (lf 14832607389) (lf 14832607389)) (node (lf 103916399599773) (lf 6641611587432091074604) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852564517) (lf 999920071542030428) (lf 7852564517) (lf 7852564517)) (node (lf 141304358985967) (lf 8707863089876363362336) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1351717) (lf 14363033686) (lf 1351717) (lf 1351717)) (node (lf 127007083520135) (lf 9298023806540972556346) (lf 127007083520135) (lf 127007083520135)) (node (lf 9150666052579048063144) (lf 7305757404690416893960) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391797) (lf 9445732868219250393148) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 1080971124496269356) (lf 11208351879) (lf 11208351879)) (node (lf 909359) (lf 6862945485923151052828) (lf 909359) (lf 909359)) (node (lf 8053850136) (lf 1112497968739041288) (lf 8053850136) (lf 8053850136)) (node (lf 132507192107241) (lf 9445624756539425865742) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 270361) (lf 1135039060579942512) (lf 270361) (lf 270361)) (node (lf 8120639529) (lf 8855247895680004816936) (lf 8120639529) (lf 8120639529)) (node (lf 53332690051105) (lf 990890335318802468) (lf 53332690051105) (lf 53332690051105)) (node (lf 8523849851) (lf 8781641055673546145818) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365609119) (lf 138550008840236) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298010295745849426076) (lf 1080980470345105452) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 61029942616135) (lf 1071986465699643500) (lf 61029942616135) (lf 61029942616135)) (node (lf 70927023841345) (lf 7674737337554715590692) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125905692565637) (lf 131956697071716) (lf 125905692565637) (lf 125905692565637)) (node (lf 876623) (lf 1144030866470584384) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 8191291192222633558024) (lf 1941613) (lf 1941613)) (node (lf 3424615) (lf 8781641079862801956934) (lf 3424615) (lf 3424615)))) (node (node (node (lf 110511187370117) (lf 1144021519816441908) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362444841) (lf 8855220867485170778140) (lf 4362444841) (lf 4362444841)) (node (lf 68725987057693) (lf 1112477078420455438) (lf 68725987057693) (lf 68725987057693)) (node (lf 2007267) (lf 8707908115977032499214) (lf 2007267) (lf 2007267))) (node (node (lf 405340461017030674) (lf 125354526933016) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 8254873627) (lf 9298023796645367906344) (lf 8254873627) (lf 8254873627)) (node (lf 70925010214945) (lf 1044938479656304700) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889492541) (lf 8191093047033168429088) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 35736342749209) (lf 13423247412) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325179) (lf 8855301942174068244526) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243941) (lf 8781289765007005958152) (lf 62129454243941) (lf 62129454243941)) (node (lf 70926084087873) (lf 8781641061171104284708) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 15503515811) (lf 954848893110288408) (lf 15503515811) (lf 15503515811)) (node (lf 7449731087) (lf 123159531028576) (lf 7449731087) (lf 7449731087)) (node (lf 139104396091621) (lf 9445777875628221857800) (lf 139104396091621) (lf 139104396091621)) (node (lf 3416479) (lf 9445723872015111913552) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42884040613894) (lf 131954818703472) (lf 42884040613894) (lf 42884040613894)) (node (lf 4094074917) (lf 1135023664799907868) (lf 4094074917) (lf 4094074917)) (node (lf 1008927827197329564) (lf 1112477079225761818) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8389566565) (lf 6936714446720102334490) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093878299) (lf 95668115193886) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860085) (lf 9150593959243499175976) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214430625952) (lf 1153030368271532102) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304224522429) (lf 8560181050895361425440) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 123705863938201) (lf 13423345728) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197695649) (lf 900822192135553076) (lf 141300197695649) (lf 141300197695649)) (node (lf 132506789404873) (lf 7674566185375712411656) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304224555201) (lf 8781541995173441486908) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 128105521160357) (lf 954858788715085848) (lf 128105521160357) (lf 128105521160357)) (node (lf 49483795292178) (lf 1035951073825439840) (lf 49483795292178) (lf 49483795292178)) (node (lf 140203907735787) (lf 6936696425724523053070) (lf 140203907735787) (lf 140203907735787)) (node (lf 1736899) (lf 8781695135152958406748) (lf 1736899) (lf 1736899)))))) (node (node (node (node (node (lf 2281848838) (lf 16107724912) (lf 8707908159957497610334) (lf 2281848838)) (node (lf 1044928033423917192) (lf 7084387477402337886232) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430134419) (lf 1135039061720793200) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485287) (lf 8560009904213916385294) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 11678113926) (lf 123159530987616) (lf 11678113926) (lf 11678113926)) (node (lf 9002857885867424759972) (lf 9150666010240467468316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332690001951) (lf 1044933530176258074) (lf 53332690001951) (lf 53332690001951)) (node (lf 16712114389) (lf 8560027925209495666714) (lf 16712114389) (lf 16712114389))) (node (node (lf 51131384602653) (lf 94569274638376) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738221977629) (lf 9150611973642008690728) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772475619) (lf 1112511167710609488) (lf 15772475619) (lf 15772475619)) (node (lf 9445872513900345131228) (lf 8191291205416773091360) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1008911880453079196) (lf 126456722931776) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1153027620231119008) (lf 9298023803242437673012) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136905372803301) (lf 8781370829800298774536) (lf 136905372803301) (lf 136905372803301)) (node (lf 9482770506747171700928) (lf 8707800054874742849596) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1543577607) (lf 1080971123556745246) (lf 1543577607) (lf 1543577607)) (node (lf 4094009381) (lf 1135023664531472408) (lf 4094009381) (lf 4094009381)) (node (lf 1108007568553951382) (lf 9372063014101892137072) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7584211025) (lf 8191201123528620867598) (lf 7584211025) (lf 7584211025))) (node (node (lf 10268893331) (lf 1144037463741677664) (lf 10268893331) (lf 10268893331)) (node (lf 1368215) (lf 7084333443002902364200) (lf 1368215) (lf 1368215)) (node (lf 140202699612319) (lf 1062947929088426016) (lf 140202699612319) (lf 140202699612319)) (node (lf 2023639) (lf 8781541976481743814682) (lf 2023639) (lf 2023639))) (node (node (lf 52229017165839) (lf 98967589650476) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557073053) (lf 8855220876281263800364) (lf 106115557073053) (lf 106115557073053)) (node (lf 134706081112293) (lf 1071977669606621276) (lf 134706081112293) (lf 134706081112293)) (node (lf 140204578824415) (lf 9445777888822361391136) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 450388552992464930) (lf 16913170556) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 1035945575395639430) (lf 1135023666813173818) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 8707709954294892953608) (lf 7449976939) (lf 7449976939)) (node (lf 3424567) (lf 9445795918614033694780) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 1135014320159031342) (lf 1122313) (lf 1122313)) (node (lf 104465350049934) (lf 8412471988117571960860) (lf 104465350049934) (lf 104465350049934)) (node (lf 14967087323) (lf 999897532694511624) (lf 14967087323) (lf 14967087323)) (node (lf 141303419363537) (lf 8781587005880947834894) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 828750302635278472) (lf 85772107743256) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622837) (lf 8264979106917989695528) (lf 16711622837) (lf 16711622837)) (node (lf 53332689952801) (lf 1071955128611618852) (lf 53332689952801) (lf 53332689952801)) (node (lf 16980599019) (lf 9445732849527552720922) (lf 16980599019) (lf 16980599019))) (node (node (lf 122608365592719) (lf 13423198254) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523358271) (lf 900818893197967406) (lf 8523358271) (lf 8523358271)) (node (lf 131407277777095) (lf 1153057310265835630) (lf 131407277777095) (lf 131407277777095)) (node (lf 70927023743041) (lf 8781541981979301953572) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 8412526037914533249156) (lf 138554572243056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925339) (lf 9371954901322555981888) (lf 1925339) (lf 1925339)) (node (lf 68726792429613) (lf 8191345235418162102280) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391859) (lf 9445732873716808532038) (lf 3391859) (lf 3391859)))) (node (node (node (lf 900812294652502150) (lf 109964250579008) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 504438345724952616) (lf 7084387479601361141788) (lf 504438345724952616) (lf 504438345724952616)) (node (lf 68176164134940) (lf 1112497969141694478) (lf 68176164134940) (lf 68176164134940)) (node (lf 2056419) (lf 9445804900524521013262) (lf 2056419) (lf 2056419))) (node (node (lf 102815008792731) (lf 94568469331996) (lf 102815008792731) (lf 102815008792731)) (node (lf 9224227824150620029082) (lf 1035937876733116456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025113761) (lf 936857586157355078) (lf 123710025113761) (lf 123710025113761)) (node (lf 114852675792889672658288700) (lf 7305757417884556427296) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 288248520107065368) (lf 138550545711156) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 4362592317) (lf 1035937877135769646) (lf 4362592317) (lf 4362592317)) (node (lf 66527500754985) (lf 7305604282303086018568) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304358969585) (lf 9445732855025110859812) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1384489) (lf 6420178589958019465240) (lf 1384489) (lf 1384489)) (node (lf 7516856398) (lf 1080987069293920352) (lf 7516856398) (lf 7516856398)) (node (lf 1080994218402152620) (lf 6051225688587089690638) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3441023) (lf 8707908152260916215888) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597573) (lf 878307490654584856) (lf 9445795937305731367006) (lf 1597573)) (node (lf 31888924573730) (lf 954868684319883288) (lf 31888924573730) (lf 31888924573730)) (node (lf 14765695186) (lf 9372026971011221946454) (lf 14765695186) (lf 14765695186)) (node (lf 1144046262788374758) (lf 6936714440123032567822) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 221203) (lf 138552693776508) (lf 221203) (lf 221203)) (node (lf 93696104730989123072213014) (lf 8265006123018195828766) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 4649011904371877396558) (lf 1112479278651703328) (lf 4649011904371877396558) (lf 4649011904371877396558)) (node (lf 16980549813) (lf 7674692296060883664922) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506840682651) (lf 105564391079976) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311901) (lf 9371981909726180720680) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 1062963873282097232) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 9445669802431304302624) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 303139) (lf 139650862661696) (lf 303139) (lf 303139)) (node (lf 1859779) (lf 9298185932829023305780) (lf 1859779) (lf 1859779)) (node (lf 136904835899561) (lf 7674584199774221926408) (lf 136904835899561) (lf 136904835899561)) (node (lf 9482761497348356702400) (lf 8560280145480326545468) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764917767) (lf 1008913530189774888) (lf 4764917767) (lf 4764917767)) (node (lf 12684992677) (lf 9372026936926361485336) (lf 12684992677) (lf 12684992677)) (node (lf 8120967255) (lf 720650710592782344) (lf 8120967255) (lf 8120967255)) (node (lf 8657969261) (lf 9445579720543152078862) (lf 8657969261) (lf 8657969261))) (node (node (lf 10671546515) (lf 1135032463510175844) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 9150368779262130241576) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479582) (lf 1153019921635999776) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141303956185273) (lf 8560226083593100328986) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521357615247) (lf 14228488236) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100905971885) (lf 7084387488397454164012) (lf 139100905971885) (lf 139100905971885)) (node (lf 1099008067021611234) (lf 1062971569863491678) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 9445881521099733975230) (lf 7305757420083579682852) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125905692565667) (lf 136353804124246) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035209) (lf 116561655889984) (lf 128107132035209) (lf 128107132035209)) (node (lf 1007723) (lf 8117459179931387346952) (lf 1007723) (lf 1007723)) (node (lf 3506491) (lf 8560226107782356140102) (lf 3506491) (lf 3506491)))) (node (node (node (lf 21991843241990) (lf 116561320247348) (lf 21991843241990) (lf 21991843241990)) (node (lf 1071961176664227982) (lf 9371702679952213475356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967070931) (lf 1112518859460280328) (lf 14967070931) (lf 14967070931)) (node (lf 141303419314385) (lf 8707854072781503954958) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 828750302635278472) (lf 95667712540696) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416524441) (lf 9371783751342576058408) (lf 12416524441) (lf 12416524441)) (node (lf 6510321697) (lf 936852081955274803) (lf 6510321697) (lf 6510321697)) (node (lf 17114816731) (lf 8781713113267584204826) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191210140627843104910) (lf 126455514972206) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341855) (lf 7084387489496965791790) (lf 8523341855) (lf 8523341855)) (node (lf 131407143297191) (lf 6936615357632695353352) (lf 131407143297191) (lf 131407143297191)) (node (lf 70926889590849) (lf 8560226089090658467876) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 6912548903) (lf 139654889193596) (lf 6912548903) (lf 6912548903)) (node (lf 7449747535) (lf 9150666030031676768320) (lf 7449747535) (lf 7449747535)) (node (lf 558507933760782380) (lf 9445723832432693313544) (lf 558507933760782380) (lf 558507933760782380)) (node (lf 3408249) (lf 8781713137456840015942) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1278084) (lf 1035935129564659776) (lf 1278084) (lf 1278084)) (node (lf 434227) (lf 7896071240443822080028) (lf 434227) (lf 434227)) (node (lf 139103053766869) (lf 999897533097164814) (lf 139103053766869) (lf 139103053766869)) (node (lf 1859763) (lf 7674566195271317061658) (lf 1859763) (lf 1859763))) (node (node (lf 981886983952629915) (lf 13423050780) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548349) (lf 1144024267790204968) (lf 1548349) (lf 1548349)) (node (lf 141302345474209) (lf 999907980940656710) (lf 141302345474209) (lf 141302345474209)) (node (lf 139105067180253) (lf 8560136014899087638560) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521357631641) (lf 123157785346106) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362543137) (lf 1026937274950778926) (lf 4362543137) (lf 4362543137)) (node (lf 66528037642281) (lf 8559982879317617229832) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304358904001) (lf 9445795905419894161444) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 57727112224777) (lf 6862945483724127797272) (lf 57727112224777) (lf 57727112224777)) (node (lf 132506252353737) (lf 1117018065336205412) (lf 132506252353737) (lf 132506252353737)) (node (lf 1957999) (lf 8117261024846317568014) (lf 1957999) (lf 1957999)) (node (lf 13087604776) (lf 9445795929609149972560) (lf 13087604776) (lf 13087604776))))) (node (node (node (node (lf 1597587) (lf 1026927927625547800) (lf 9445804950002544263272) (lf 1597587)) (node (lf 58278008963106) (lf 963880281621315608) (lf 58278008963106) (lf 58278008963106)) (node (lf 16376365269) (lf 9298276029010826690656) (lf 16376365269) (lf 16376365269)) (node (lf 1974385) (lf 8191093037137563779086) (lf 1974385) (lf 1974385))) (node (node (lf 3557007385) (lf 1080981571400237142) (lf 3557007385) (lf 3557007385)) (node (lf 1515671) (lf 7084324435803647606824) (lf 1515671) (lf 1515671)) (node (lf 123710025195735) (lf 936847139521822752) (lf 123710025195735) (lf 123710025195735)) (node (lf 9298276040562678857908) (lf 8707709964190497603610) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12684894365) (lf 123156577386536) (lf 12684894365) (lf 12684894365)) (node (lf 2361457992901419434012) (lf 9298275998224501112872) (lf 2361457992901419434012) (lf 2361457992901419434012)) (node (lf 7047258149) (lf 1112519963803762768) (lf 7047258149) (lf 7047258149)) (node (lf 115457138711704186634747966) (lf 8781641058972081029152) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15235063971) (lf 16644636792) (lf 15235063971) (lf 15235063971)) (node (lf 47284235067398) (lf 8265006138411358617658) (lf 47284235067398) (lf 47284235067398)) (node (lf 132506789159081) (lf 8707601867903835865096) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457321) (lf 8560289152679581302844) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208302727) (lf 1135014319756378152) (lf 11208302727) (lf 11208302727)) (node (lf 129754989961380) (lf 8264852999531353325596) (lf 129754989961380) (lf 129754989961380)) (node (lf 8053850198) (lf 806234502379896840) (lf 8053850198) (lf 8053850198)) (node (lf 7584161873) (lf 8560181040999756775438) (lf 7584161873) (lf 7584161873))) (node (node (lf 14429642887) (lf 1135033563021803622) (lf 14429642887) (lf 14429642887)) (node (lf 4362543145) (lf 7084360464600666636328) (lf 4362543145) (lf 4362543145)) (node (lf 6510338141) (lf 1112497970618089508) (lf 6510338141) (lf 6510338141)) (node (lf 1121531563521933496) (lf 8191345245313766752282) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122606352326807) (lf 126455380754476) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808194401697964) (lf 9298023798844391161900) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099008066820260004) (lf 1062977067421630568) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70927023841401) (lf 8560136017098110894116) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125906229469349) (lf 138553498501216) (lf 125906229469349) (lf 125906229469349)) (node (lf 127556839325832) (lf 1008922877649223744) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943843) (lf 8781541966586139164680) (lf 16040943843) (lf 16040943843)) (node (lf 3391845) (lf 8191345269503022563398) (lf 3391845) (lf 3391845)))) (node (node (node (lf 110511187370119) (lf 1080971125033140276) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362461225) (lf 7084324429206577840156) (lf 4362461225) (lf 4362461225)) (node (lf 16846119067) (lf 806229005224329230) (lf 16846119067) (lf 16846119067)) (node (lf 111830139851395718072385586) (lf 8707863079980758712334) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 32437539397651) (lf 14228324376) (lf 32437539397651) (lf 32437539397651)) (node (lf 1531963) (lf 8412580081105698816040) (lf 1531963) (lf 1531963)) (node (lf 8657838161) (lf 990895284127760444) (lf 8657838161) (lf 8657838161)) (node (lf 9372081034554964132026) (lf 7305649331493499338784) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18144022470681) (lf 139649654702126) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114341567) (lf 9297996778346138517550) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266164902) (lf 8190993954647226564616) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 70926621089889) (lf 8191345250811324891172) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 11342766215) (lf 6862891440528599253016) (lf 11342766215) (lf 11342766215)) (node (lf 5302181903) (lf 9372062987713613070400) (lf 5302181903) (lf 5302181903)) (node (lf 139104127639781) (lf 9445732839631948070920) (lf 139104127639781) (lf 139104127639781)) (node (lf 3539321) (lf 8560280156475442823248) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1171471) (lf 1144021520621748288) (lf 1171471) (lf 1171471)) (node (lf 1466531) (lf 116561655595036) (lf 1466531) (lf 1466531)) (node (lf 139103322218653) (lf 1071955127135223822) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389599349) (lf 8707583863400931000346) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214830107) (lf 138548935098396) (lf 2214830107) (lf 2214830107)) (node (lf 68723839311931) (lf 1080980470076669992) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 1062958375723958342) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224719069) (lf 7674737335355692335136) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 123705863954585) (lf 136351925076026) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744801) (lf 9372026949020989390894) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835916005) (lf 6051252706886319079432) (lf 136904835916005) (lf 136904835916005)) (node (lf 141304224751809) (lf 8191246184813662093372) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 128104447402149) (lf 900814493674995736) (lf 128104447402149) (lf 128104447402149)) (node (lf 16107962577) (lf 1008923978503028822) (lf 16107962577) (lf 16107962577)) (node (lf 4132570630350539702318) (lf 8781343811501069385742) (lf 4132570630350539702318) (lf 4132570630350539702318)) (node (lf 13087752250) (lf 8781650099156684619868) (lf 13087752250) (lf 13087752250))))) (node (node (node (node (lf 11074084997) (lf 878307490923020316) (lf 11074084997) (lf 11074084997)) (node (lf 892973) (lf 963886878691082264) (lf 892973) (lf 892973)) (node (lf 5839052823) (lf 9150621013826612281444) (lf 5839052823) (lf 5839052823)) (node (lf 7584211053) (lf 9445471634152094990350) (lf 7584211053) (lf 7584211053))) (node (node (lf 3489890328) (lf 1035951072684589152) (lf 3489890328) (lf 3489890328)) (node (lf 1466519) (lf 9297933724652820332584) (lf 1466519) (lf 1466519)) (node (lf 123710025162911) (lf 999897534305124384) (lf 123710025162911) (lf 123710025162911)) (node (lf 974935) (lf 8117459189826991996954) (lf 974935) (lf 974935))) (node (node (lf 990895282853224602) (lf 136350717116456) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139100906021037) (lf 6862972516317008347180) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280612) (lf 1112511168515915868) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358985951) (lf 8781650066171335786528) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 55528894308389) (lf 15034122336) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044231) (lf 9371810782835944980538) (lf 127008023044231) (lf 127008023044231)) (node (lf 8855486620552901755048) (lf 7674692286165279014920) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473717) (lf 8707908141265799938108) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13355835527) (lf 1135014320024813612) (lf 13355835527) (lf 13355835527)) (node (lf 7449468943) (lf 7084306414808068325404) (lf 7449468943) (lf 7449468943)) (node (lf 1794139) (lf 936847137911209992) (lf 1794139) (lf 1794139)) (node (lf 141303419363565) (lf 8117504219226196017166) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 204809) (lf 1144046259834699888) (lf 204809) (lf 204809)) (node (lf 8120639513) (lf 9150395800859894513704) (lf 8120639513) (lf 8120639513)) (node (lf 6510338129) (lf 1044933530847346724) (lf 6510338129) (lf 6510338129)) (node (lf 8389615675) (lf 9445723842328297963546) (lf 8389615675) (lf 8389615675))) (node (node (lf 87421577519247) (lf 139649520484396) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808193998979228) (lf 1117009267364134956) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 61029808365639) (lf 1112519965682810988) (lf 61029808365639) (lf 61029808365639)) (node (lf 70927023808625) (lf 8117459195324550135844) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 125906229436549) (lf 136354743648356) (lf 125906229436549) (lf 125906229436549)) (node (lf 876635) (lf 9298122889031309770816) (lf 876635) (lf 876635)) (node (lf 68727060930667) (lf 8560226073697495678984) (lf 68727060930667) (lf 68727060930667)) (node (lf 3539303) (lf 9445723866517553774662) (lf 3539303) (lf 3539303)))) (node (node (node (lf 110512261243017) (lf 878307492936286266) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583670313) (lf 6862999529118679597084) (lf 7583670313) (lf 7583670313)) (node (lf 68176164135002) (lf 806234502782550030) (lf 68176164135002) (lf 68176164135002)) (node (lf 2007251) (lf 8781695092272004923406) (lf 2007251) (lf 2007251))) (node (node (lf 405355854314045467) (lf 131951596797976) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 94905178124558541550665754) (lf 9371810772940340330536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025212113) (lf 1062952878165819452) (lf 123710025212113) (lf 123710025212113)) (node (lf 70926889361469) (lf 8560027928508030550048) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 53328528793625) (lf 14228553780) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819226783) (lf 9150449847353957941294) (lf 12819226783) (lf 12819226783)) (node (lf 66527500755045) (lf 9445372551661757775880) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304359002361) (lf 9445723847825856102436) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11745419399) (lf 7895909108658213191704) (lf 11745419399) (lf 11745419399)) (node (lf 1712209) (lf 125358554284132) (lf 1712209) (lf 1712209)) (node (lf 132507057823917) (lf 8781713103371979554824) (lf 132507057823917) (lf 132507057823917)) (node (lf 3473789) (lf 8560289163674697580624) (lf 3473789) (lf 3473789)))) (node (node (node (lf 42884040736783) (lf 136352865214584) (lf 42884040736783) (lf 42884040736783)) (node (lf 93091568025198314593337380) (lf 8855401011470265925660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1135030266232520860) (lf 806234503587856410) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389566517) (lf 7305649328194964455450) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241361947) (lf 105563719991326) (lf 6241361947) (lf 6241361947)) (node (lf 33539064438813) (lf 9298167911833444024360) (lf 33539064438813) (lf 33539064438813)) (node (lf 6913040483) (lf 990906273405468723) (lf 6913040483) (lf 6913040483)) (node (lf 139104664527069) (lf 8707755003485306273824) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123708011454621) (lf 14228652096) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194305118368) (lf 9297996781644673400884) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 132506789404841) (lf 8117288043145546956808) (lf 132506789404841) (lf 132506789404841)) (node (lf 141303956250817) (lf 9445624781828193304636) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 128104447385737) (lf 7084360455804573614104) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430150867) (lf 1080987070099226720) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090799) (lf 7305631307199385174030) (lf 132507192090799) (lf 132507192090799)) (node (lf 14362894422) (lf 9445777921807710224476) (lf 14362894422) (lf 14362894422)))))))
set_option maxRecDepth 524288 in
private def p39669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xba48ad911522ce04848b7836b22c60ef488c85cb07b23f3c0b59171896a13241fb86471fa145be8b1916d877a172c7d8516b9dee03e474e515f810a0024037515ba2b63dec8af9169843208a48398f2ea2bf457c8add16322ce051c0a1911522b60dac83f82d912d225d44bc877b0709459e8b1911522cb0dac89b51638432089c11590731e89458611c826aa23f13941fb42e9877a0f448979151223e0f34174813b223145561dd915485d344bc174915fa28e3dea8aec0f722b30eec86042e9879a0ba488c51538066021a174d11f024244bc1de814322a60ba488a915d01f245628aec3bd0b960dac7e884dd02d5454e897911f0286454c8adc3bd22b3172c7525153877a172c6da8033227a021a174d11f028644bc8a98721028e0ef42e5911506d63a94135826d047207c47e486430c2616e4174915785b225d28aac2d9011e038a8a9c3cf227d447e1e8912f077a447c8a8c5cb1c71450e258844f010a448601d8428a23f0f3488f91212231447e897911f077a450a8a7c7bd0fa61f9a890c3cf225e44842748085007644fc39084af229b12c48a5c44f22931a9c214513f877a44fa8a3c3bd0b95451688b8009010944861e691212231450626c83eca243445489783bd2282172c7dd84d322423eea8a0c3cf225e447c1de91412287172c7e85141877a44cc390913f8b963f3a89ec3bd047244ee16c8212a273111c257513784d608e404451359b6236dc6dc9131888e1c848985133888e44c627084aea25f087410f8f7aa25b13441f6472789c6046422384af08fa11fc393912b8d1a1c22894c10708c5447e1de85cb07a238e488f80850012445c7dd84d12241447e7bd836d223e1cd41c28eff224f13744c1512589ae0fb2891c0330109447e25a9121223e3eea890cf7b02120eec231511f879a4464271910f2229447623b898ca2373dfc3908f7ca2330ef47e191131eed445e08c806ea22b0ef477f8ee7222708ac2e551118bfa1952887c4dd221b18e41f6510b8d4e1a8c25951098d4e1a8c2555107853a19bc2a9510584f6071a881c13b028639b2880c721095d43fe1bb837d055943f613c8277003543ee26584d91e2143e63908784a1ef04ec25650f587ca43ce1dd8460a1e343c487984bf09963fe2879d0f11fba12dc7f250f18982135c2668fd480eb002c03a50ef80ca018c16780caa1db04d409c82aca1d7134c1f650e9878e12b2873c6cf0d461db424c872a8bfb17f41e450e58162109a847c6a306ba423a397c6a30e5d17d635e869b0e7217d438b50e384e60b1414450e18bbe06ec11b42e384ea0b8a86fc64707ed4376271847e85c70d6c17146b58d421ad2835c6a120d51ae635082cd0b261ae286dc6a10d71429e12381e10c1d1f8e85387e2a08b1a8482250d98b2a432286bc3570ede0e1a86ac0a901950b7e13880d505bd434e13882dea1a30a5c1498148a19f02a40a490cd8526032a865c7e50fc5432635082d10d65431e222812901b943161518386a18705fc1c250c1811e037285fc687210941ae2cc906aa17b02d43f0c3ff08511ec63d887b30fc11eae3f287aaa1770d7c12350b98afe42de0ec8554a16b148433950b38d42163c35950b18c7218bc3128feca15f0d541c350ad8cd21c2a855c3610c211e861ab83808f231e443d050a98d461b1439550a78fca1f323cbc7c50f2d429614a8246a14709d436882eca143178438647d18fa61f4284fc68b0e150a36139828ca13b1b14384509b84e60b0414450998bbe071a0a7c79d0f9d052e0a582a3029d425e347870aa12b1e443d850938d421a2416386b2a123140c2aa479d8fba1e72847c6d10e5d1e4e3c987a3051d42360f086030aad422e34186b28f871f143e150898d260a2a143c273050d0a2e139828a849b1b14396424b84960a8412641e5832a0792843c00104fa026a842c3ff08251c4622680ec850b09cc142470d8e22196c3865083947e2adc17d8ac2a10309d436582eaa0ff09d41714af38d1a1c3a29cc6a115e514ce35281dd0a12154a1c4c5330cba14e2068c0d1052e03221c2c38905260e1283ecadf15aa1d0456d507b978e30543ac8c18984b2f3c612873d184d41e6348852ea0ef0b3c1045075846641ce0108070a0e30a841c0506f859a1ae21d2c38b074941b6350906b85a21ae220bc2c9059e0622207c40f0cbe105a834c65b0cd21032105c72109ca184c1e384aa840f081c14a820aa0cb0b4435b4a25a0ca2892833c2d30d712bce16986b695e32bcc2178af0a0cb288450fc42f143d418e27384b0a0c31a143585027810a021c0328063016a0d7c1679026a0bf18ac82ec5130b91416e0f7804ca0b316c41e45057889e19ca82ac6410b62179a829c23f00f9414622983c8a09f19141fa504d8c96179a825c1eb209300ac02650478b5608f410850458d061ad2821c1ed2083145c0d2503f859e081281ec2cb070d1f1e3ee87c6a077187c2e450398b52172281bc28f0f361f943d15035805a01f2819c1ff00c940c632083f4a0530d8c3629028a05f01f4816c3bd042140ae06182aca0531a8c25087630e5d409e35281d905590b9e1ae86d105cd4096165817b0195408e351860d184707842ac4b0da046308c2b58b0ca04715742b08b10a043157427f851ea03f02b4213501d80820e9a80dc4ff0a8106ce0d581b30035281615882b91409) (ReplayFast.packedGroup 6 0x41c879516381920ba417391df22c646e43718fbf09e213948e48fb706d60f647de864707ea47e41d791a2a3f336bc8fbc0c111be26248f0c2cb06fe0a8c06651df85d20b9c8dc80c907ee477c7e883f70c8e3f3c1ec8fc30c9e3f2467b8cf923c23bfc09d9123010a36d48fac023007a00ec8f9c1f121fe062405c804ea3c30dac8b191e106d647c60f8826ca3bf458c8dc86e31f7e193c8d1cfb922e30ef482e510385460dfa173c2e701920ba48b1917109da13ac1c291031f863bfc1ec836b02063f3c2768eff017a13ac7e88cf923460fbc3228fc90d5228348338bb0a20713ac27686dd1e060dac0819103234729d48c2c475177145c6064916305ce0ba41fb91851f860f647e7916d0c8e3bfc1c2836b22e2260a8c2c3f70dba440a8bdc12522b145460f88052a2070ef488183d922a2191c322905d1f9945461de91850c9e41747e55103877a3f1c327905d1f810b9e06482e90db2137c223847f01ea440c08c811305ce38e477f91511d490b9e26f86d9088e11fc089811908f603d436e91a305ce38f4754812323bd0b9e36c84df088e11ec17390bda2621c8425586a721790b9e36c84df088e11ec23f81190dba468c1b584df0db2111c23f811322f611ec08c86dd234603d48eb82e693ff02f404c42e7a21612b4257872507fe104c21486610d2a02f414b80ad05ce0dfc4ff51a3888e137c7818dff192a0f748d18f00a3df0b341bf51ed8c8a0fc28f5c4ab23d31a9c8f3c0b5085145ee6f583dd1d4d281e04780e093ff27fc17e8a06a207032426f844705d21b6423d9121024211fc08980f5220645ea8f0d1e51b69440e06484df088e0ba436c847b07e6448409083f722c611fc08980f50dba440c1b591e123ce0ebc3278db8a3cf0edc8f2d16122a5478e0ea8248a3c3011c1db864f23bf456475451038242456488151dd83e2476e05f8052a3b3111c26f813b2243442c256808507fe44828b2c01101e60b9613a82e4a1d7193c1f840c985d21b640648fb1236e08ac36e8fb521d645b436c8ef706d645948ec8113089a11fc8c588f50f0623b28ecc12122d6456474e51659f5a0f6c71891651ded43ae7da844709c211ec87584e1088e33a471883dd1f66468e8988721234543ae7da84e1088e11fc0898e9d01ea43ac8ebc12122b143ae0898e9d011e046477b80f5224636b4676c0bb0131032617483d1079e0f3406491b523aa43ac8dc86d902760224042803d007633b43718cf919ee3f3c8eb8fd099db04ec6758ced1f7a3efc8ebd0ff048a13a4390878903120b4c15651d59f6e1b8c7e151c99dfe1b8c77c50eb85d20f4406491b521d604840a191c91dfe3eec26991d3820e46ca8e4c6e31df23a7c89ac0f909b246ca875c2e907a203248da91b9224644d477f90eb1f7544d63718fbf1b5e3be41b583cf1f7a1c848d884af0962113c77c8ced085213640608297054602b41bf8a10819345b406450dd888e4372064c3cd05d21b6489a8efb019204848e38ea10226113423f84b5020646ca8d3c033003a0192064c3cd07a238d477d918d224636c48d38ea1022611340768011002e024404583c9019217fc08180bb13c546c625a83eca34f03e48d85135879e0f4417486d9088e44d471c8c671c761b748d35135879e0ba436c91350242050c0a291c90dba3bfc75284dd23a303e48d951c9a392473478191c71d51473e8e583c8a39b111c270872108f612ac3f0c6a70fc1472e2dc85b70ce547267808ea7238f03e48ac5135888e44d408980ed238b002c037513585d21b6489791350dba470c7525135888e44d489883851e060dac08191c5022603b440f8a7500220f242ff808aa38b3aa48e1d13d011144d61e783cd224644d42238fd31e02138423f80f502263a9c8e0c0bb237f023c04c51bd8046012a8ddc13b220146e636e86df1f7546de7d886e31f5546d671c86e31c6546ce1b5816aa3630eec8d7c08f235b0b6407051aba1fe0ab4357878ea35308e410951a79c7a13848d2d1310e4211ec8d1d0bd095546368ad8fb307b23eb28adc3cf079a3f12174c2e91ef6087c8a3509d843e172a03cc3db1eee111c26f83dd1efa456c23f847d0d1a4274090823b00f200948c88d9ca13b111c898909d095d456e07a81131d1a4546091915885d3458c174513f899a300a88cc4cd08bd445627683f285d3456c8a883db2232445417484e707ee4454174915b22a245b41ee913f0c8e1c3449e83bd046e0084037810b0b963a948c69174a2db04648b35151877a4542174c2e922d944062749100a3431ca4257519f8cba199c387519d8bfe0f228cdc64723331c8430951978c8e1c8489891958f1612bc3c686c90d061c3a365c6cb05c9464e1c78672a32300740375115843a44528c7c36b04d544568ad911506d609ac1de85cb231b08ec71c518b82063bda8c4c10b00dd461e1ec8f46a30b3f1c1ec8fd2a3072b341788ac0a3030b2c1bf517f8976118a8bac3bd2275456e8b7917522b63dec8bf8121025e4564746517f877a021400480710432172a8bad16f22e945f68be812f01fa3a728bec0f522bd45d68b1915b077a45d4090812f0b9645ee8ac8ea4a2f313c486f517789e20fda8bad16322b60ef40428089001201bc08585cb227a3a928b9c36504d5456e1de915b1ef644bc2e5515ba2b645be07a916780de01cc0108236a2b7)) (q (ReplayFast.packedGroup 6 0x25ce8ba8c8292e325cc7ec86df12e1278e10e913692f70b6475849738dba1b8c38d8fdc86cf07a40428009231202241228079079608741ea83d306da0d9c4b8471b810a00ec2748721229a46ea1b3c36706da41fc1de871b0b9525c6042803b1a263fbc2748721237612c422784288e370bdc184892912ea256411b86050c0606c4870897b12e624344b8869b0e3615840e7914f20351ef63e987bc8fcb02140049189011208e47f68eb3045645d2174c00914dd0b9e05c809883d301e41e582e91f0e087c03c83cb05d23ba47c383bd03d204147c0836f07960f5c7118ee907aa3e241e98f8305ce3e2c1b889e302861f924f1c3cb01ea0f5c71191610116004438887e581ee3a3a370c11f00dd0dbe36c85ca83d301e41e983cb05d23e0c1eb8e2303d20da60a191d71d1d07a603c83cb05d23e1c4f18f8103d20f2c1eb91371c4507a61e983cb07ae388c8918d9f1dd20f541de836506e20dbc1b480c10112172c36c86e11f1208e4121824504d23e247c18f8b0e42335466881f103d23e140508643055a1abc3c347a383e241220f4cf891f063e2c3908ccf19a607a40f881eb051e3e143d187a70c861f943e987870f361f9c356827f0e362e448718a2e93c70f2c1eb8e232246367c77483d51f120f4c7c1844722623e2c1c28371234a477a174c07907a60f2c1de82e913c63f547f08a7f8dc6444a4f1c0790796278c1eb8e4505d229fc0a18eb102423c2c7ec810705b20eec06f4a7f843a29fa8dac6df131929fe1e58f0b06d60f2c1eb91371c8929ce53f80e093c70ba403c83d707960ef411589e3223a29cc1e58143236a03e40838eaaa36b29cc0a1812104560f2c1de91b50b9547e616c8d68a36b0eec3718eab1796037a539c22b07ae0f2c1de810314e644763da8e3e94e708ac1de85cb07960f54891911d06d61b8c5398dbb234b12d48e14a73a2460f2c3718dbb0dba3f7436c8a72a23b08ac1de87b51fb5444616c8eb497970b647554bbf80260712539c3cb0192190c8ee8fd694df004c0e049e384560ba403c83cb077a3c143dac6e30b951e563da879485d30ba44f184fb13c601e417484b5236a0dac537810307ae0f2c72291c31b82448c090814322b23ac2537c07913c60f5c1e583bd045629bc8b18e4894df01e44f191b5020601e417489e3070a46d41b5844707aa0f2c8d291110242050c24f8bbf103e29d453783c9072617ec5394bbf879611dc88e86dd17a221d45df83c9072617ec5e5511da2b23ad2888c36b088e0e14891910b223a207c53a83c9222217fc2dc84b3011600ec214865f07fe1c24240511d86d6034488e8dc523eb030446951b5879646d253fc0050429278e03c82e907a60f2c2708f0702060f2c1e984e11e0e0dac1eb8e411a0e0f547f184b523ea04844f191f908da11a453649e389c21e0c3c0835506fe0a5c165814d0856044c53f89e308662a1a8fcc4e11e0e02f48ac8ead0226207c53a89d9079203442ff9152a3eb0dac1e983cb07ae39048918dbd238703040b6511d8dba44728d2cff10caa1b7453a847717a1455611c812101110ba603c83d707960ef417491551c8a4694724515587a60f2c1de91551fca46947f05155870a0f2c8e18f0b06d60f2c1ea8fed088e45548ef51e585b20c628efc4af0112181430588710791470e22383bd0456470c67685caa3b30f541e591591d6547561e4868d0b721c22676c3cb0db21b7423f80f502263ad40478ced1b8a475c89151c384560f2c1de91631e1d46d61de8f0b1e1e469611591638dba172a174c07907aa0f5c1e983cb05d23f847228fed1e1644c48aac1210286446e8e38eb085d30ef411582e90b9533361ea83cb1e1a44c4090814322aa39ba174c07907aa0f5c1e983cb0db20ba436c8079199a0f2c1e98f0722c604848d2836b0456446c22691591d59446e1e983cb223647946de516387a60f2c8d2822b22c5469607a80f908fe1134756516387a60f2c8918dbd223611348e18eaca2370f4c1e5847f022647047564ccd84560f541e5844705ce11fc78680f502260dac759808f07aa0f2c8f28ced1b850ba66358e411c8e111c8d240c98e42458a03cc2e901923dec6668ccb223601e48da8f750db63dfc27883f70c8e193c7be8f7907b20f747bb8e210276448c04291f51b3946d68b68078a2d313b422391d908f501e688d80c91ef60ba403c8f750db63dfc8b491b509ca3ddc1ec8f7d0c8e473620789a2a36b0fdc32791b4a25f133c230407981923b9c88d912f00f238828dcc0a921dd44be064911b1dce44bc2758f7f070a46c61b8914393120fbc4be512f81923b9c17486d9223644bc7bb91431efe0e141b884c91305450e1ec90df1ef944be26f844708fe11ec07a81131d1a475c8905127802a0f2288dc0c91ee646c40648f73079e0f347bb8f7b05d2449c7ba86db22363dfc1e88e211efa44bc66686d9237204ec8a191baa3730f4471083cd1eee0f3c7be91630c8646d68b88f78a2c71e2c3c282cd06fe051c12284af078e184a893c0c91ee60f4471083cd1eee0f3c7be82e90db245b489384b507da3dca893cee705ce3dfc1c28371224d0b9e89881452399032617480c905ce46e48b191b507ba0f6c8ea91df0dc63f448e48fcea3bf3efc7de91c989ca437a8d1c23b04d5458e17482e7237203248ef84b522c63eec7e884f12392) (q (ReplayFast.packedGroup 6 0x4ec04484e7088e45a41fb84af221648041b08366841745bc1c9820b03d201e41ea83d321160dac89b900d1fea429425a90f2a32f086411390731ec542967fa83f70c8e0e1438690a5201d44de0f4807907a60f54105839321160dac11591b51fee465c1c2870d226d465e32383f5234a0ebc8cb51a5a3ee371a8cbd1711fe544de1b591d51ff144762e586dd0dc63fe2391c723048a184a845cf11232e3c721c9d16f041607a403c839307a613ac1c2908b24063c72845c3d309d60e14901822b077a458c790439383d2082c03c83d507ae0f4c84583931cae08ac1fb864522e239524c0c35523f605421c9c07907a60f5c1ea81e90416422c8b3811307ee191c1c2913702420e4c8ac8ec287270484322864707a646941c9915322390e4e1e98121234a0dac1228603029a02d44c38393130146968ac8e72a26f0fdc323838522ce044c1e98089010a08e412285ff0c06002400a907f079201c42248471043244dc78e8ec323370dac667513787a644dc1b583d311fe260c4c3898d02be0e4c36e88d3130234d480f5137a2ea39ca88ec22b06d60ef42e586dd1bae47c4805508b9cb23c7c806836b045644dc09091591d8a284e0899166903f0304025420ba2de082a1b7c14322bd082e0f4807907ae0dbc40f820b09ca0e1438691e706d6284c732911d1c9d284e1eb91d72349082e40f836f03d2284c03c83d7240a0dac10583850e1a422c7328e4f214b1b7c8fe508b8e1a0e141b591de8417422c1058353214a0dfa105d08b0c8e1c848cd820b078e16e435384af06aa02d41bf82cd0f0a4824387508b8c8e1c8484586a10f19481640f836f00f20f5c8f3ce091c06465e11591b4a117191c39091970f161e34341870f0cd211448f384aa903f0dbc0f48a1323920e1440f9203211546d61de87b4a1174724386838521163cac78a836d2369422e8e4870d070a08ac845520386d6450a845d08b1e563c541b6911d8dbe4692845c3bd2239207e1b781e9142647241c2881f172e051c0a1908b06d64724386907f2406263436f8ccf1d75480e1b58ccf1da1422e0f48a1306de2e5c40f91c90e1a0e140a1814706d6472483f908b23ab1b744c6508b86d6422c8b0c6e31319422e1b58ebf199f0b644b44b97972e0fda40fc1e914260dbc8e4870d070a207c1b68ccf1e2a1b7c2668bc4999f0db48e483851da626325cbc08924020214302844f00764524258481fa3920ef478c8a7f1e550dbe0f48a1300f20f5c901836f06d6422c8b083851cca333c10e83d718ea31cc26f844707ee481425580b5172e044c40f847d08fe0f2434683ff23952e5e6fa814906b60b6418c8b970e762e7a667c36b09be111c66783f6a1170dbc1b5920303d2137c2238a1300f245841c283f7199e4814255908b0226207c23e91d508fd422e05a86a703d208ac1b5838507ee191403c83d702920a4c90387e108f6422c90552098cbe10a2903cdf905b20c6436c87e108f5481625485fd0c0221a41c9886e999f12bc3fc85fc86df480c0f48a1300f20f5c1de8e090456333c26f8447077a44c439084ab016a0dba901c1e909be111c50983f70c8e0e14900812102860514901920706d648140438015079217f42dc84ab0fc211ec38486832412482e4c789830e82262a904d1591da1481e22384df07ee48040a1812122b239da901ca13088e07a426f83f7240205143238385077a08ac901836b240a021c00a85fd09560dbe3f0836f08f548162ff87f90791480e1158a13088e07a426f83f72402050c0908647077a458c8ac8e7aa403022430284aea3ff1354231519d810a022400a919c96630b6459851fd89aa2f128fdc29706fd477e4c691d78dba1b8c729516189be437a88ec5cb1da71b743718f1899a71a9c1c68428999f458c7064a1383d201e41ea83d7142604846678cd31cc6050c7694cd387aa44741b5916107aa13941c2870d19a646965e883ef1765458611583bd0b960fdc11586e319a6193c8b88ffca23b08ac1de87b51e2d333e509812103d201e41ea83d709be333c7058e6306d608ac8898d5d07e60ebc8b88e5ea22702ec0b34ccf80f2284c09083d50286333c769d1591d9d333e1de822b0b9601e41ea81e9142604840a184df07ee0fcc66786dd1da6378c1d786509da7137c1fb864f045645648b88eca999f08ac1de85cb0dba333c8ac8ed2999f137c1fb864f23ba45647654a1383d201e41ea83d7077a284c6678e6314fe3942667c3d5224602140448009047201c410c8ccf231e3ca2667c07104320ef466784e521c3172c669c6dd0dc64012667c07104320ef41fb85cb0dba1b8c8028dcd0c9e47747fe4a1383d201e41ea83d7077a2e447058e6306d608ac2e58b91088e442c26f84af095a0f541eb86d90dba11ec73383ff07ee193c3b78e5f0852104c28980bd015a1a445094b91888e442c26f84af07ee0224890836108f60d9e3b0824c83d301e41e5836703d20f5c71183d31f060f547c48f87077a45b47c0821f145e3e2c537c6db0b9528be09d871a86cf07a403c83d707960d9c72283cb07ae08ac1de911d07960f5c1e98e4104560ef44f1c11906de4372393d1310e4d0d9e0f4807907a60f2c1de836702763f848b6821d0f6a3f521b3c1e900f20f4c1e580850112002411c9189043a0d9c3f2d1751d590d9e03c83cb03d20f543f2836713c5) (ReplayFast.packedGroup 6 0x465427490ff03121c9438f82ad2356105c169870f0cba1a2c611859c8e4f04ec8a24429819201e41e58a2f0415032603c80c906ce0f2c5c8810300f203241b383cb17220dac1c284290e4e2e44473811306dd239e1b58a6e8e4f1c344c6442980f203241b383cb07aa2e5c5c8838523ce4794223872711ce050c04480850966442c122803b085219a48b248e787960f545cb91e723ca111c1b587f9131e0f2439c85b91a32444417589688e4f0f2c8f391e5088e0f545cb8b910e4e04840a184a1079633b488d4727888e0224042860b224d032639388e7019203d41b78fb2819301e4473821d0e4e33940908143019212d48d990632225032639388e713c60874672814300f2185c06486d922260dac5e584cf023e23ca8a3d1cb0c1d2f2e5e58318a22746c4737825b22e933964f188e70e4e34a425a912322260dac6729167228d33968db8ce51f55444e8918ef720c645ba694c08500121c8425784530dc1278e473872700f2082c1ea89e2999b080415649e39fb63fb43718f0d12e7041c67248e78e4e01e41e5863107c23eec77f810706d6239c09091b291cf041c89191c31b691c9e03c8617088e13848f88d290e42032425586f70e4e03d44f1806f001e0f22393d1f11a520874898812100f2185c27080c90db2050c3908727028e33348d8844709561a9c0a288e7046e0084889803322a608e41218973055a07ec03082cb05a61e32889d159222635a2666c36b1999239e4738479125d34a639383d523e23c3469480f501f20dbc7594d299a52050c09091d8a3e709f404e47a9851e1ecc3d44d2989c2111c0448085007a34a2393d1f109c201e430b820b2262087406481430db245ac39351f189c201e41e5863107c2082c8988147028641fc75282d912dd479e36f86e31fdd47967ec862f1fb946c68f28e6ea2df46c41e5916f228f0eec2319146a2df0eec8b751b187960eec1b5916f88c63c128b3c3cb20c60dac1e591470dc6470c6e051478796470c6dd50639e161b8c7824fb39f6604040838e6e9f673c1407c8eaa9cfb0b241bf4ce58776133c2314a6f843a33943178a6e99cb444418c4b97a1623fc25c8cf0b0c5e3c3a537d1e51d61278e35380f508fa0ffc8e58103192d1c9e77b8e9d06d647921b3c3671f6218e47e843678c5e18c47da420b84163ec41e78fce8417187c3188fb280f30ef403c83d307ae0f540f4820b06ce38b47138e2b13c6389439391c914de38ba4f1c07907ae082c1b38e2b07a6389c1ea8e2d03d2137c1fb86451c5245c4393c219045241cc7074367a2de082c0f4807907aa0f4c1de83671f323e6c5cb8b911f1a278c8bc872693c73e347cc8b97077a1c9c5cb864707ea33941d789e299cb3bb473e8da297230f4c7cc8b9722ce45b47768b9109d6430c8d88f9c972f086411490731e692e461e983d51f360fdc32289e3a2e23e5a393ca6f1f390d9e10581e900f22e44672836709ce04ec1fb8089010a4804302803b20c50d9e0f4807904162e4467291c9070a1c9c4f183ef06ce3bc47d3837112f90d9e10f872719ca19148e483850e1a0ef41b38b97236a41747d150a5836a081a5cbd1b11f29278e0f4807904162e446729167172e050c08f472799ca47241c2870d0e4e3bc47d3837113111c9e10f83f5070a0d9c4f1872717a20dc48b88fa28e4f45c439349e3870a0ebc73e8dab13c6368273ec0c101a2237a1b3c3bd06cd33961ea8fa51f2639f409d91230112021401e803b19ca3ea436d91d699cb139c6728ce3214939f61ea8e7d1f263e94779914709ca0e147d4870d236b0dc436d898ca28f3bcc8a391711f42193c1c28fa9099e0dc44c15147843208a48398f389cfb3e4c7d283f709ce139477983851f521c344f14b9183d2082c22384df07ee2e448b3919d022604840a291b509561f8423d86d91cfa456474b4e7da28e0864114907322b239f28efc38d079146d62fe8605002a021a5c8c1e9041601e41ea8b910242050c8ac8e98a23b00ac40f49e386e21b6c5e8436786ce172a393cfa30db63e3a1b3cef50db63baa105c1e900f20f5c1e9820b06ce1c9c72b822b07a60f5c4f191b51c95278e11583d307ae0f5472c83bd09da0fdc322905d1ca91c9e8b781e90416139c1b3807907aa0f5c4f191c907ee447473287271c9e1b7c8ebc3bb08c91c9e393813723ad44760f4807907ae0f54105836713c647241de822b223a172a8ebc447023201bc23e800f0fc217f4255511da3ae046488e5197888e11f288ec6d921ba475a4f1c3bd1cc608ac8da89e31ca10d9e8b783668f6b0044042436783d2082c03c83d507a60d9c3da916d223a3fd48b3919722f2042c8078ec306da1b7c8f2511d87a60f543da916d077a08ac8bc911ca34b1b3c39751698dba3fe23dac3bd201a08ac8b487b51fed45a611583bd09da0fdc8b890090c9e458c808436783d2082c273813b0112021401d83f706ce4804870c60520c7113c8a490629a4f2c5c57f874116350d9e0f4820b09ce04ec042800900e208641b3803b007a008c044912300f20f54693870d081e43848009019226f1b7c89f50e1877a4382693c1e90416139c1fb807907aa193c6938d3d1bbe34fc8f990129a4f07a410584e700e2086403c83d5077a1ed46934d29895e0d841244d279a4e34a4852d0ff03120334845c29304910e4e28781c686cf)))) (q (q (ReplayFast.packedGroup 6 0x48c61038906a45f021401d82aca45b1b64232522b87fe109a914c219240e489600e8070a40f481c6cf50e587ba4392903d2251e62042c747808f02323e04221818f244e3dcc9148e23240e406a914d2251e62063c0858e8f011e009400352278056001a912d0750419488e2d8863d0bcd48860f8804ca43f111406e511380560f54889521d88821182815c0c52055484622091e6a41f0f7401691129f0f1334233420da2da3e0410683bb1f0e388c9089175824204bc9028e8e9f0f083490783bd1f0e45d411d921d22fa3cc290ed20f24370084037521983fe018290bc51b0b99485620789a6a4234844106520f841a0eec903920e8807100c04a52138072018a907c20d241e388c908d01b00a1483e10683dd1f120f6c7c1916d1f02483c1eb8f73077a3e1c82f91d91f0a3e2c2a391018c8644043908522a41f087c7c3520d8e4212aa902c08f01fe0372106cf87240a388c106813b1f0604bc74784452411481e09090c0816702bc059801aa40b083490292071f0e48262d483c0a2eb0864111917500d9430607a810b21823a3a903c44308823a3c0998f82a40b3e040fe8d9f004a0834090807aa40704c407891fd85ca1b2c334865b082612028fdc11900e547de2d49128a3e31a4420a51c78db618bc2e7517b8a8e0e82106cf87238e16a48f88d9f041a388c042800922f547c67c385a9238e00748bdd17b00dd08367c385a9238e08348f8800b078210fc22180ed1d1d47c68e3806f041b009407a810b1d1e023c003911b041a01f28f3c4b708c1479601c801aa3b31b6c31785caa38f3e040fe8d9f228a388c012811900de002c01087111e623a3c8dbc08f031e001a8d9c41d087146c625a8460a357110c2208e8f06de3e0a8cac443231b169c1e0518b848245f60c782108f4f1e9c3f3517b821644a4747517580423cc2291c3c70c1d065e0cb8522a2df19a48a4516b8b321e1a8b3c195003545962e583bf08c5456e2299100a2b31c843c5512988860f0288dc443140d444e29e8398a217107481351078a8e184287bc02500f5148e29185430a1943960129052a18f009403e50b9807e022a85bc23b00fd42ce2d4823b04254246368835d05c9423611f86b8a0df04a4863800100f5419e2d3823f0bf140d62a383a4a04f00b41cb501b807e021250fc23b0d711f7601287db847601f23e9c033204d1f2e1e583e68f8b1a542094719886a287a34ec69d2035150634e85408d571a64355469b8d361c6238bc69b0e2d09fe137827e8d9709d4365442988521ece1e5915a8f331ecc3cc47a78fa61e9a147c7d3051d1ee63e287b88f931f743ed47b78fba1eda32bc7cb0cad1e9e3e48656851f1e9c14746b987ae40d22fac77f0d710d361a685f4a0cb1a9485b50638d4a42e2830c40721c90936351824ca03f0b44859501d8d4a4232694c6a52121345e35090669a0f1a848304d058d4241ba676c6a120c90e9e1c583a687430e2c1d04ce587164072395c6a30e55281615d8a0485db09d417642eb84ea0baa399c6a30e651cb6351872c88170e3420546b78d421ada359c6a10d651ac635086b08e631a8c398409584f20252144c27305111556352855498471a9461145598d4a15622a8c6a50aa1154e35285528aaf1a942ab43a387160e8a286c38f0a19066e13b819a97971a9c80f44258d4e1092216c6a70859109e353842688571a9c2154b978cca441a5c8c6a90ae529be05f8a2f804a012a4bdc44b12f5284e38a85f892e7111c27190f68fcb10741cb47c7809601ec05c812103091e960fe83b28c17169c2fc43698a3640e20fec119232101a605f804a80cf019c0048068819313ac1fb40798dc6118a028c079019207f47b98f8707a60f543178f831f123e2c51780c903fa01e47b983d31f063ba402881431d1e03dc06481fd00f23dcc1e98f8306d201461e983d51dd23e247c3862f1f163e0c04291312246008c7c08d291b3e041425a805086cf0d940b54051818205b4060826300a1082e14786570f8e1e920fec079079618c47bd40c980f2032410581fd06ce0f4c7f0862f1fc907f603c80c90416182c0fe83d30fca04840978e9d22fa45623f2c0790192082c30581fd07a608740448085047200248c491751d3907f60fe8121025e3ab48b68fd5020245620fec21d0112021411c800923121f920e5c1fd0559070e0e5800d03851c6e01e8243010d182e03c80c90416182c38d8a1307a63c1c4b98fd49427082c38d83bb1f5a3bdc7d584bd2251278e09f82ac8e3746dc1e98fd50dc63f82305c60b024201e4064820b0e360f4c78391c714263ab238dc60b024201e4064820b231645645098e9c8c17021401d80330012032403c820b0852022412282430c2e182c1e98d051a0e3c1c6de82ad06d601bc08980bb1d5a1c6c16c896905962342305c085001201e4064820b1f5a3bdc03781130c1525ee224867292e3001407048e78006012238fc4c323651c6e83f82eb0b721c8a305d16b22f63a72214d18d07a60f547f1420b87960f343188fc2819301e4064813b04160d9c1e583d5172e10a43868971011209140428009231241fc4bc91110c5e25ea214c079019204ec1058367079602241ea8b97010a005422384e3095e105e30583c88417032409d8085007600f404484290e4e1c6c27480790c2e082c1ea8d151fda345c87f862b1fd2) (q (ReplayFast.packedGroup 6 0x183a5fdc08f23e52fde02083a4944b18c49864719944a1c645fd843118011c6638c843317ed4d6e2bc8d28a6b318dc3e553578c8e0fc29aac5a7079e0f029a9c63107d14d4609084aca69f0074031534d9ec23d0c9a5c13b20354d263718466a68f04142305345888603ec897534386be09228d1c21f234540fe031806503aa40fa9a0c10f0e214cfe88d809d05fa119299ec6e308c94cee2219204a6730eac1f9528f87a610749475337825e021299ac12f2245480e90180eca66712fc1f253318b520852997c02b072d1b2e26583e4863f0024008844d022603c4388806d08fe0d6c18f86caa65b1114967532b839e15840f95329838207142c39092a64f1cc439582930cb61ad2676c59919d94c960f08552a647114c07746c9803643f40ed82ac8d8f1b1c36483c8a643002400981c8a63f091409c8088a63b08f4109531b875a00e481a5319823211f298bc4ed07ed4c5601f808697e33c8c79386db1e250d1e1a3837297df18043984bed8bfa1cb2573cbed15d62b9c2af8ae497db2fbc2b6856717d92fbe5f8856117dd4c4e82e9311877a0f9a987c6310f954c361e883e6a61716c42f453098d8a1cba983c64b07e145fe220917ea60b111c1e4526386c61cca205c40b24c54c0e0898072a1d343a425583630e594c062d885e4a49f16c492783c8a5ff1e5c3cf5049a09203b297ec3c70bcd4bee226847ca5f30f1c23e52f789c2483297ac41924194bce22680f0a5e3110c23052638bda179c3639262a4bf114c92f52ef85261b2a976c39708620262975c13b01094ba637c84ef08fe4b9e1e385e4a5cb19b42dd5105a20a026a971c0bf01314b861e883e4a5bb088c96e52df89a60f9296ec6290b5214542e452a9888e12aa93fc6f908f549c60c781a4a39f138423f50b38476414c7c0c00325713dce00192709dd30e2c8e74d9f88a60542106c20d1b3e007496e4e8f843e42ca711c5b10c2508369548f730716388c1068ee9020a3e0407b8e8f25ba11341e48e2301ea002c93f8710a5bb388c07a806e9ee73dcc96dc02b00d106ee34981baa5b30694001804ca4ff49fc07851a9a352022a96bc23d259d4a6e114929aa59f16a496752d5843e4a42969c14501094b462818672a59f4afc06e52cd8b52087c2e452cb805a0f5c03d52c9883a12420ddc1bb050d4b1e390860ea58b448c1af9152a587051c8914a5b8496296a95cc5a9043e0842959c23b1f1316a41084f8581e23e140764f8383fe071a711d2b3003a08347748e2300de4ad47478113254a3e049418f828fa700e43e94e239c46083477492b925863e049418f8308a602f426789ff08ce10f421c800108320834774816902da04843a790531f163e2425952c3a5664b0600e92a6a57f0014108505387ba414a95ec6db09aa119a95dc2b50d554ae61068ee9256a3a3a95bc2a704914ad604789fea5034a04388527f828249fa959c20d1dd2367c958c0bb255b4ab404c52af88fe11f434686c70ce54ab6000804aa557023c90f46d18da20d761ae872ca553388c10682db1dd14a9e089806ea54b050c89152a38f921b92950c0430aa60e828dcd1b900c54a7e0129270a53b0774284819aa537146c94b47d387461f4c1d25299816a10aa94bc5a7207533360fc8ccca52b1114949c3d907814a462d4905ea51f11140928490a51b0d64172528b848609141565289828a4a1e0a382aca50b101c8a45283897a4872940c141079203c493fc6d305c949f6223847aa4f70a4c0a6521f824a487a93cc5ab0421278e0a089e29f131c847c452778886048c06e52758026071a939c38b20b149c61ed812700f5493e1c79248a357048c03d5175848201fa860c5b120a1412624080f11f0b0d6c3654f3181a202ec4634cd583de412216dc0c1145d083610682db1f010b7625d845e841b430416e8f73041a388c8d591752035083610690c124823cc48c88d9f19a307ac3d2c02500990b76860820d2322367c015927085b73e149398e23222e002416d82dd1ee6406c04383a50272151c2a5824885bb07f46cf802b24ea451216dd0c100e6086488b800d00121e94043823919a1082e16d82dd0415334610690c124823cc40c781fd1b3e07ac6688cd5034a411c108850f1f12169431e924ea4eb083486092411e6201cc0c7821903d6048409d812f1f063a3c04784450346013c04b80dca4e7083486081fd1b3e0094938d24124763cc2920c233004201b27c2c20d21823e1403990750432490479852558d12495290cc01f2431499e20e9266a4df0f6c094807ea4db04ec891526b8e3643b4891526989de11fa933c3d50a7a0e52932c5b524c716cc33952618d260a3292fc13301d949761cc82390a7618428c5c5ab2315496e4bd86730b6a0f2292cc5b124af18f48835255858e1ad2929c207122149461638288a49f151c2869248a49b04bc045524b88aa19ca924c5e5248b1bfc8efc6ef12f6477c339522986b21b2a903c5ab0781430610680f52452481c085801d1d1e41d40478f31031e43047b98039248a0b9c0315245875a410c7c250c1a48a388c90381191f02042c74784432182491e0909122a48b083483a8f31031e042c747808f248700b40035241831e410a91fc6f50ce548f637c85e4a47707ac05f804ea47310142518426a46f1a5414452358a760e62919c35d0da21cca85ac5272169) (ReplayFast.packedGroup 6 0x38bc8de8f950e4e3e74a2ec3cd28b546f6a3d8ef50b7e38bca3c9205041a5174a448f9d02764bac8de8184a8bb4814106947b1dea16fc71780f521ea12e47ce934b261e3dfa2dfd205041a51ec77a83d128ba03d408c810b1f2a3a6c22183c108ca16fc1f35479a40a0834a3d8ef5096a51e4717945d01ea046487a8f94a8f312d4902820d28f2406c7bf948d87960f92a3cd47b1dea12d4902820d02763e741e683e4a40b51ec77a920509da103c03480bf11ae00940be817722be38ba902d47b1dea0fcc5378e2f00d2008c01592eb010a3dfc7ce8121025e0ea474d8fa3088a48147ca91db28e607bca3c548b88d60f22a44c3cd09720f929bcc3cd26f1521e2208462a90b0f248c9c38d2325520e95b814ca8f751eca40c0bb02aa011ca3fc0d111ad51eea3d8e9b28fb03dc95a547b881e4a0416d8e2ea503044c226806f0016003c940547980423cea955c0f7255551de1dd83e4a8eb02ec08292aca8e7445c77a54718226042c7ca84d31de926ae46d8433135551be34386b0a8db0f3c30e83e6a8d711041e983c0a8d3184430a83630b721284397546781760344465546580561f92a31c0bf255951860f5818f0436068c04b8052a8bf01bc8c8800b004236ac79d8025031e001ca2c808f1f3a497c74d545d944a3e9c92091911e7633446d5545b8c620f9aa2cc3db0fb9515e2208490a8ab0f4496f502f847640baa29c4ed07f151461ff8424a89f05dc031544d88824a4aa25c6290f95512600e9191075e46e48278fa91c5e08fca23c24b128d46e6019912300c605bc8dc54418432462a0a7d441029e4aea8b3c38b0086459a3f2c3d30fc9511635f86e68be707442f9869c8dcb0c342e386e4a8870af435554278696509a0a9c0b502a533b61ac82468f631a1c6764373857619dc17b86bf06e61ec437245958b2a41b2a20c67b04fd50fe16082878d1e0a1aa1ec777059a4112a1dc0a9019d1eae3d590d2a87337f416c8de4a86f046ca14543586c21cc234dc6bd0d3550ce1ac82eca86338bc0948f9ca85f0d64309542d81f605aa4b8c213041e0efc4b8542b87ba01f2a14c6fd08fd509e36184890d3540d61d49034a84b18dc1f35423858e1a24143525d87ae4972a10c18f0345426e34a909aa83f0d6483f541d8e0a17a2a0dc18f034d50661c5838d2719505e400801a8f430b343b587a0a82b1a1c29c54138e4a04f42575411881e267a4cbc9971a2e41b4033540fa0d6345c030540d864e0e12964c4412591502e00e93caa81304749f85407822601b2a02c6170f95500e26583e8a803018c2cb8060a7ff063c82353fd8e0619ca9fcc44727f14fee01f801aa37b02e48de53f989be12ba9d7c227275d2f6e1ed8bdaa7e300849f853f789a60fa29fac021045e01c29f9c0d111a5038622182d901c200148aa53f1845e01b29f7c03d04910c661b68318a63b16ac98e53ed89ce0fca9f5c2c505094fa605d9398a7cf02f40b453e5807201929f1c4d907c54f862d59128a7bf110c07053dd8b120e229edc41d13554f6680d83b2977f00245df4533802614cc1d253d787564f5601c83a4a7a70fbc4da53d1817212d40c443198dbe0c62070c2d9020203820b5c12302d54f3e048812d01d94f361618284a797045c03653c9807e40d29e3c52d0a4a19ca9e2c17320354f0e25c83eaa78300fc2a683a4a77f0f3c30e83e8a77b18dc1f6502787ae409a9ddc64b07e94ee61e783e6a76f16c498291a507914ed6294823324454976016925d00f94ece11282d901c2001499853b1846a01ca9d7c36b04d94eb601993aa80f3041c25e844100f1455606f9155041d4eae8dc9122a6a3135c1f25027805a409c03d841926a1416e012905aa75300ac1cc53a789be0fca9d2c0fb077644ba9d1c0c111a94e8605a8426a73f14a42f6539d80c60e8c05690eea737139432683f097c30ea45f0539983d6014a93fc44709c249fa97dc11325f54e5e31983ec97030f541cb4a6d94da283c04b8b80a72b0e2c1e4539381764e4613e89d4a71f00fc1d1538d815a45229c5c2a30526033a9c4c7b70f9d4e1e1d98990a4eb002493a538589b205a29c1c3cf2703189c1f3537f87a24dea9bec3cb26f713641f25379898e0f929bbd27500c1036e16c80daa6eb02f446b496384fa145c4b1537389da0fdc9b3c597040d4cce179895aa1ef0f5c8134bdb825243da52bc41d17b5295625083630e611a6634c8e190a26386a34cc5170a363972188c11d00d90a3e34c82bf01460a3a185c4270e310bfe185831105fe2dea529ca551656294c1788a569657295417a82fb16552cde1e693329653151c3088247007e109c1d34a5594aa2ca41838b2e966709d41399366965b4dcc59b8b2d05e22cca9b9d373165e0bf4595537385ee0c2459440a78156029c00d537187a2431a9b7c60307494db6012802b18c94dae62f8025186d4da608d86fd09054d9e08d837b0dfa0ce2989cc7318d218ac989506f87b641ba9b2c63f26152fa6290897a97cb15341d34be38d2a0a2a498c933126210bc49d4a1d8dee1a442414a1997c62f9450c842f14392f96219843117d12f8e5f18a17086a2f920dec1bd07114d8e1e8807e810300b41eb808099cb15346724ba3862a0bec5d15361897e0fae1e683eaa6bf07c40f68d96a6bb0f1c31f85e4a57719ec95d47c18fa21f02600c6a50d46))) (q (ReplayFast.packedGroup 6 0x156c0ce822f00da032c81282c505a6070c2c489c512ca26241b8814eaa3b09cc13b81c6a70b0f2c1e692d51f81491e0d882c3065a0a124d5d2c5029a448a0b4d02d006654d40b48eff079626ac78e84bf083a46cc05c92192a6e3c542209247092126ae653801d00664a9496192d31cee333403080b92a5d05a681693852a6a07fc0fc820102d200740199123258a53b4a9b805f0b32547427a89b5100243f4a4e89aaa70b00cc00e80610172448c090938482d34b4c961953502d233349be8cf682d300cc00e8061224604849528168aa73086c8be416981724dec26c83cb02d203dc7525385a32203d49c25537803a4644038811d046d54d61d894ecaa6709cc13b86610cde14bc0e35531854e0a54065552d85420532a94c0030fc9546e05482aca31f08ac8c751d1824a4742816d51b22a600cc1c5801d21fa1f4c1d69529205a3b8479181ed0a2e18dc2b993611e3a4a9473b952d086a54be8c880f5237d54b69de8f22a05b4dcc11c8f6909b20f940c7821b205954ae2d4822322f954a6a8c863125aa07dc76f55278a3608a4988d3110b9154962d385c8aa3f110c9d9c1012765546e891812129da0eb4a8d951f254a5492809c6270c6e404aa92d5251cee023c99d8f152812464477880f501b554968a086372a4751f4764551faa3653b41d6951f1e463c74a90c63726c1547e9bc9373200d546ea8d92a522a608e4891812129da0eb4a8c92d51cea4cec2d4821f1e26084ca0482d91ddd546ea7683ad2a35547626390faaa3718c4a8c936125aa3c6aa8cc6312281187630e83cf27c5545e1ac8248aa2b08748c754f18b5653c2a89c1472a23091485c550f9b1e543628d9509845216a4a8492cca38303ec8e0550b845e08323dac1430f6a03caa84d27104b245f2a83c4432a0d458e115862f22c5541e07d8460aa0b08bc081820caa0702a4048871083ef16a4a7941cb83ee072aa80c113089a1202a7fc10302d915262a481e4a9fb087416c931ca9f70dac16c8b4ea9f31b64371820d022208bc19d4281845e0a02a7bc113089a03baa7ac23d0b4e187c1ec85f6a9e7146c11485c8a687406c9a19314a9e308f42fb54ef86aa0dfaa76c033003a4eaaa75c223252153a6088814ca9cf0dc413654e58066007c87e54e3806600fc1db54e184e609dc0e454dfa96e03c40499264a5a700ec96954dd9e963e8c7a654db87160ed43fd54d9878e17a2a6bc6a50d4e00fc1d354ab879e52aaa6ac443088235b2a69c3cf079a3fdaa68c3cf079636daa67c4b909a2375aa66c3cb079a36c2a65cd8909a235faa64c3cf07963c02a63cf2d098a3c7aa62c4b909a23c82a61c51724e1530635283a6a97f0ec40325279831e49e2a5ec5e5078e11ea949c4410b564a4aa5dc44308823ab206fc445024a037aa5cc27304ea0cf2a5bc27904ea03c2a5ac4c709ba3fe2a59c143010952c6087812f0f6a1c42a57c1fb00c1492e22b924a87d7131c1f554ad878e17aaa55c62307cd52a61e786caa94f1aa421e54a58d1e0a22a51c3b90749528609d808885030a040e1549f8cb6199c29a522fa1da48baa4ec6a7016a0ab2a4dc6fb261150fe382811b21b9284e1ec8a12a4ef1a2c29a512181f649da595d01b22411b9633e86e486e71d3c1b942ff85fe2caaa09c3cb25bd487e07d921ea0cf187c833414f856a053a9b4c4e92825442e1eb910a8be715742f9515b89de4da288dc13322b5426e07f911a86470c8c84d4325864a50fa5f1c2c517c5526605687e0832f16dc0cb50618d4e418280fc685203d525e30b930ca92b27344c7874f139d524e14481c2a92311349ca548f8b560852a3dc3a9277551e61d793baa8e71134087847ea8e30dc4135546186a6093aa24c1ff00cd42ae855860ea8630eac88a52b5896a0f928dcc44709c611f2314c62907cd3e9e015804a9f4704149414f9d811e0f0410b80d981b202627cac13308a604340764f8b846a01c27bfc4df07ed3bd6891934322a53a6e29e85709c5f18dc9864dab87a21b2a682c5bf1b56464407a8fa71d364ad42df8dab1c5e3e2c7d38e9b011e464407a9449003a3bd4a398f95081e110c99d809908c2048405c8435096a062468289a49c5f46e42df8dab28620f441e683cb1c5e3e747bf926d075a3bd49b98fa2a8bf13649f354318b7e36ac00e83e526f651cc2658f94a6e713649de51b99f4e3a6c2df8dab003a4dcc0fe8f9528be46449f691b91f3a50c425b890102e6264aa2fc5bf1b564dcc0fe8f95041a132c4c984f324da4b8471753738b7e36ac77a9373041a13644c984fd23224e7623a8990a6e73bd47d38e9b0b7e36ac00e9191237238bc091890102960fcc26f811ea40b08ec4a34fa9803a00e49b94fa79f52042c2df8dab003a48147bf80391f4e3e2c9b9c3ab27393e9e7d38e2f1f5251c497052059f4e287c7174fa98b7e46446d54fa78b7e36ac8c885bf1b5600748c48ef5254a3e7407a811325063e522dfc5bf14de38ba2dfc5bf1e7703d4a3145bfa8f63bd42df8f9522be04bc74d80ff081e23c22dfc5bf1f4e51ec77a80470232490479d81eb23f63ea47c584ed07e64dcc1fb864b0bbe3e8c8dec51712313ea62df8fa728f63bd408c92411e76517c71791fb031e086488b800f03d6410ca308fa311de23942cb858511ea189c7d485b1263e4edc30745bfa8f63bd4902820d0b7e) (q (ReplayFast.packedGroup 6 0x103c05e9527820a2772a00c5a70c3e53cc6c7940922ca08329bdcd7d28020eeca7f8dbb26f6543aa7fc105225d5006a878d7d280236f426185a9078211046dd940929f30834a6ec36b017a53faa00d50f0b52087c1e0843f26f636ec267844323b235a46e281430e42323c259537b804251f49538d68a65b000c99852f586ae1cc295cc239257110ee0a2843aa5531c8495440e182020382954c5232419342e21f92f4991f10649434b3d87922cc636982ea8a930e8c1d38547077114ae2a783a681bf03e416c80de88774dec295863102d210ec2a490f91db5152621d852b26f615240b493831dc515260b48c8d191e18c49878ed707160fb48929361096a3b9476e87212262111ca8993052552050c2dc85b7084239a417692af043e4b5408e8edf1daa08dc3218b30887714ac318937b167a342c9c183ed087615242658f168a9318c41f383cd07da10ec01f8021071643f487d9513096a0ef4a6b821f25aa172c36c932d0a8e0e9c21181cb0a9244942658f190c861c843578784a65b132c789443b8c620fb425a83e7079a0ef49c1940908763c7c77984470456172c36c8f3b08fd10eea0492d50c620fb425a8169213a4cb401f91252802151c1d3841900d202fc00092ad0876026c18a814ea8033bbc73a932f81fa518a503c0fd140d342e318930f07ce0fb4028940909963be2295d37b167a14ac770861583d6476a295d37b194e32a430a8f151dd23bfc01f938329123ca478e951309960fb49de86170c723c8c79585470e420e9c30784230842472c0e5852b1a153ba61e586ca8c2b00849bd8ca719522cf4997803f27063ca4a0086170c7218dc7958f230a8e0e9ca6e8615166e3c7230ac03f0a8e0e9c1ff84472a261c842118ee90c2a072c29586ad0d2a553aa6ec41929ba53b605f8438a9bb329c65484b5097e3c74223842108f61bdc77454018716329c65483e707da0f3425a8f1d088e4c142db91251e5648342108f3b255d4cbea048eff00a20f947d38431265d4dee59e80bb09b245040348cf5277a18e4000809b087a014c0f5814ea65b18c4089844d239f11fc36c909d8b5242728cdc53b0749459611e95149a171ab42ce4cf582064ac2627d47d1d2d2cf659e8c4f29ae4c3c61e4b3d99ea361459e81691aed2cf66858b3d2706361a59ecd850b52087c59e50f989960fb259ecd7f0c62417c6c185cb23b21b8c6c48d790c8608bc2078b3c9a1736143188d0b2772361a685d4091b0a16a46bc822b20be360c6c2863118620f9c1f683cd00a212d46c0838b007e151c98283a70842135c8e58d890d5a1bdc32190f899f3111c8e74cf5aa3233d49c18dde99eb4dcc6ec937b079636d401f8547074e450420c83e1250d32962d385ca872708ac371810722c905a63189526828b05140b48d130726543465d43939a260a64155803325aa0e4c685416982d205124b8c24922a5084e16c897082d305a43188299055600cc10981f725aa323c652839381964862109c63129ae084ca2d83bd079653cc65b42138c620074a6b82ab0066516c1e58051045e087c96a8939125a33d4a0085972a5d05a6a6b8cf9079632a435186a10cc61964152829922a608e41c9816919c20dfc172821d06d6084c1358c8b0c2e18e49608d430e1e1e1a1c9c3cb2a6e1b2c692421399520a9414c8ce106fe466a0b4d40925be34920a2c16907260514109953722a608e4a6e85a70c3e53cc76c94dd0c3e169ca798f4b265a51347a6532da9ba187c10f92a52246048499654ddaa1a3d4a996d32d0b4e53cc7a5953f1d014cb60fb8f528427084c0a280332aa24862109d5590426454c11c932ca05b187ca7949ab87aa554a109d15325a64b0c0a2801d006640b20a2d15304720514a9a931b04263c1c77b85a9043e54a41084213aa6a05148a982392246084ca9b952b29b9084e00e803303fe4864a7680a901960b1416982cb13564b0427a821f0b520844109818d05ae071c2878589259a173431786d929f21e3c7ee5535aa6a556696a8f08aa6b454c11c8145265b448c090821f25aa3f7c7d18fd72582464475780f526590516891812122a608e495281451cde16a410f933b1e0a54dca04913b041905169528145263651f496a8eae828b4a94a9a814528fa5416a868e80828b448c0a291530472007401981ff2432032c16285a9043e0844002818d13fe54140e05557a5aa3f5a945c4c3083a4a1e05e84388a934a2c0458549250d554e29e85130c3e169c2e4857104a217da1c9c169072540b612491e3052a032c03043939e16448ca3e8eb102864b047f08fa31fb105a6816839302d15526090933aa6ab110c9aa51b38b4e53ca1c9c3930c62546489181212aa602e4aa4814303ee3b5c8d98edcaaa754dc89181212a6a0074019806100c61664aa984f52a6e448c0909549081e04fcaaac42b0e31554e9529548aaa3454c84580cb256f0a8c95b51b3897e46ca1c9d535224600cc00e954d0152032c0ff915300660074aa682c504720e4c0e0818d25710e4e11c82190725553e0e38019079218242ff859c872718c42d492b9031a0e4c2e4554d80c648641d8554b8a360692aa4d5370b5253cc734933b1db5551e1aa832706fd551611e8950aa87146c2898edea35b11148d65541820a119a845c295211554fe22180fb259d54f6184814eaa77146ca92552f85de) (ReplayFast.packedGroup 6 0x34aca87402781de185400492eb004200740288dc11ea23f840138fed0052048480d94651f6100a699d8fd923f608649ff4027a5d63f842228dc103d6344c687931f0e36021c9178239055e086c0c7808f1b8234446869227034a3ec428e8511000e15241078027005210641fe820a8c2b03bc0288f810c2a440488b912319de110c88293b30419441608b806ea203014407793cb0c2a3e040448239041a08ac2d4913a8c2b03bc0288f810242185488b933b1f9f54347a5461581de3e0402893cb041a547c09d8121222e3f5422286149f0303bc0288f811f9e3d4489180851b824026011923a9f9f445c7ec808904724f2c10681011f3b08741094f81a22e55247ec4d43817e03fc04c4d2b9f12000c0344cf189c6111c8d04cef9b7654bc7a54cc5897607d25d0d1171d564f2c10685a90dc604248eb83c08c2b023c06e80f501fa542c03645af8c3e169c53f45ad8c0a18342ce42818b4e17da028c0ef00a216bc1408009010e08e47c08068850316bc31890f90b5e51741409117270616b47fb42818b5e18c487c85af0c624d842d6871b263e445c8c481690c62011c7ab8d1f1a363adc91782970b52087c96a85c9261e3fcc2878fb7039600fc2a48281084e3e3483f865f0cd20b64387897512f2190c8b445af8b5e002401092eb166e18547b145af966e445c8c485af17423b0c644c4cb01fe43d25d0c04726960ecc36583cb099643e44c9863909d23f422d7cff50b5b4bac2a0c02300d1124625c81f4887708dc8fd43e980124cda0fac44301fe11820bac2d911d50146077805102ea07d431883e90012008497593612ac50fa60ba863100a207d48c4911707d210ec9b0935488774624a6892eb294200f41249209087e110c9b48d73295635d21f4d11702ea18c402881f507d24d846e343e982ea18c402881f529a204ec97592d3294200f4124829306a60f8c25a80cd031107d600e81f524da18c49b084cb043e0fa41e7842922e234cc2a0900883eb51740fe926d29a618c400e91891fee3adc2d394f31eae07d405c954d03fe08f404792cd1f3a143c0c6910482eb01440ba8ddf29a2189c21d800925d64d846e9443ba22e500c6e54175803a07f49368175087612e41e683e30c72189c31b90131a7a12447e78541875a1f4a248c41d088251ac3f28395091e515c2d685af00620d3c2a0914f0e2d10eea54900c82eb3fd4800862726c101460ba863108760144004802125d65174aad40518876124401f83b300a2124401d863119122e82028c631077a0f2ca7980509743445c8c4871b263e310c6228d6b245e5584aae81cb259a143c140907f1b420b642078ba0892318c49b0808502424bac88b91891ada4cec6e3443ba8ba448c09a8033003a49b438d931f09220f2c21d931b19e233bc100443b8c620ef4a79801d24da00cc9c28d2b29ae10ec06292d51ec1124698f871b006649b400e81fd224604d42488c898c62500a248cd1f1a365534100d02b199a01820bac1750402002497580851ba6048409783cd097e35c42228c89092108060ba82011ba63314011803f0fca36d2662c175222e372c8c48d712a920212644c4190a9210746da4201a22e372c265813b26964bac6da802307960e641f1853b0c7218dc6f091011bb105d638d931f006600740fe915322464cd411c8121026a3224ab382010c2e18e431b956b02ea07d40308ccd180233142d2953882eb40ac0bb81750d421a8c3c68d42aad74cd489181212ad34cec7644201aace4f0c019926d0e364c7c698902b055a07d40308f6303ce0804a7a9006aacf00cc38d931f1a4a40ac15681f500c23d6c0f3820129ea3feaab2c389137953461e783cd29a24d2c6ea405180a236349e5c22f2795558e6c991b31ba94d566ea8d6d26aa371aab0c1f71b21557e28992ccaabb4b546e4555b83ee364aaa8d2d51d7134ae96a8d2aaa9b4b547f94c8999124cec69154f58a2e52be10d9270a80333348158066a7b3110490453318c724492996c63121f14ab63b2824ca26704bc9a050ed8f660f9a21dc38b262a406c09c90ed0d9207841c9d061074d07d601980c5003e5534030838b29ae406c0fa94e521d9031600f80c5295d05161a9824881df051421d839301de44cc78595531e0e4ab478284f5096e034420780bf14414ab67859409041a08aca04820d017e01a4956800300024cc417d809aa573169ca2651a986da3c3a899c0ef072644cca9780c123523d3488e84c3087201a479e8419004615241d38f530a7653d28d4c0d12aa144ce7f080c109863e8c7ec94dd041a5024a0040efa5720e4c89980bf01de3b6428d822903d6239e47381a481df02fc06891a91cde050c22980ef041a08ac996840f27b22852996d4f705ae4cb402551a9811e026407e80ff041a502478240ef822203bc07685a9043e0b5c00891a8aaa7543476c52b9a2660e4ca3e952f01a25544740814300d2000c01192b9011555460609553081e5544117821f13f1554ea04955199ea0832aa7c579074d54fe2a1860eaa6b169c1ea83c0aa5f146ca94c22929ff07ac96c513387263c2c060913328034e647a8513387263c2c06094011d62050c06894751fb2502408994f7041a42441b5810322660e144ec5401a8fa3c2a9bdc443225d0e4e6e0937b1b86187c6be94011b76133ca7f8393088608346b4811101a2))))) (q (q (q (ReplayFast.packedGroup 6 0x52e442645bf85220a741298203128616fc4ca8cb318ff07ac10d89068b7f094c4a1829b05220dfc14e820307be16fc63f8c8d03d647066618027208318c46cfd30d18bd323613a827312162434178890e98ff337c0b48cb28b7f0864129894305360a441bf829d040626546488cb303d6063c0d2890f2082143c1b88cdd0b7e192448e862719c616c42f286f928ea335a4cac25312860a4414e820304ea09cc4ca836b191a07ac48582f112192656129894305360a441bf829d040609d44b4890f05b207ac6468c7f2b9651d465e494385360a441bf829d040619bc3308273186230dc61c822706d624acaed95e7130a178c29b484d8222323465e91c118fd0cd614d829104ea09cc19a833d0df60e1a129d07507be0a7414d8027048e41d414d8291109a0dfc010866f0cc209dc139894303920704297858b132a094c495825b1271094e12a825313112656492894504c225424a1c29d053e00844ca90fd20ea0f7c0138045109a08641ef802705360a441bf866f0cd619844a194b7047616ec9898c5b18c631cc638836b2bce18c46cf8988928709d41398941128625141788cdf144a318aa5bc29b05220dfc3358661047608f49898c5b18c631dc638836b2bce441c6cfc6430e11265614d8291109a0dfc14e9073046629c4123838b04ea09cc3fb87f50ff21fcc178825b0f96332a426c021033a0a74148827704e609e4177822f03920704104858b0b1e156c2c88995003621f4426887f0c72053a4cac02104e609dc11781c103920a7414882090b2214a42c59409004629c44ca8c5b07a21f6a4cac9950c6252dc6914a7187be009a508c1111b3d057e11d88ce82b70304465415782b6057c0ab8a7082b728440ad89d8abcf09d413995e592b625a417e898cabc731440f58cc6abc330ec0f58cb4abbf091caeec23b1211576e487819f12b552dea3a8c4ca3cb00748f24d9f85360a7c13a827901d6367ca5b40db811e036a843d08700d1576613a8273185a30dc61c95d784fa0b644ac55d58176235aae9c0bb1191479613b827907164792ae5c1132b951ed622987b4aba30a4414f80cea88b19fca2255cf8176236aae6c23500d944860479120ab971134a5b54b9823a1c1411a94b8ab93189c62855c78a4e496a357c78f0f161abc39282aca5cb19a497245078a0e154a5f4c52717d147f608992a7089a002c07680f106b647f2ae2c1112761570ea3e8d70ab8351f46b255638db6558aadfc6d90f0952f637c94bcab7b3b6488e8d8eab771be42f655b984fa027a938c22124e156de229814301d956d61d988d4a4e30b649385171888603ec8b855b382124d22ad8c6e32a81141628285ba95071a3c14645f78b4e0f542fb4a65950629240cf8a64a91f19a43845271831e523a8d7c0fd235d088e1119270ab5f51f474355ad875a323c9c755ab888a56a607e915585b24552ad3c08f235b03f48d65277871e0f142f492770bcd3a6e28b8e9aa4f308e493c4d25a7d6019a645cd252676322aad2c51703514a3e261928ea15b1bbc37f85db290934fe69e8d3f055918ce31983e29953197c8564ca7994e32a4156541b84fa506aad1c0a90299453e382914ea7fb1bf48a746f38de64ff2a5ac4d32969568626a8fd4ab3f3f947d18fdcab3b19742dd5585ab0a0832acdc2cb019523e647a88ed0e8e23e2accc691081a19b429a5079a0f219b420954a7899a529aacbc6a909b610f2acac08d1f294f4699d808f03ea04849e88098ab2700e41d583a2ab23396498d8e34ab1f024c209558d8d92077c156558b817e2852ac4cff322163ee2ac3d395076d4f2e26f93caa99f533c6e384c51b9d561668284dd098a3bb2ac1c6df22fd56060928dec981b107426087151819319e6328c670ce555fe1e38480aafb36d48858dd2aaf738e4a328e56a32f137c8cb557983c21672205d2fd081555de1d683a2aaeb1c142f55573a4aa1ad434281c6aae30d5c309556f86b60542ab6c4e507f155ae139827703814f961d593e4aacf49540e1556389aa5502ab0c3b707e9557682286b50d0e1202aadc3a907e918a61e88628aa9b1dd492a520b8e6e053a4dac71324161d0c3a489b4aa7316ec1e4552588b20f22a87c6172071542e36e9384a9db130420e94ec87c713141f155058a36144c7b654d38a8e45ec5fb860f2156109c334872ea9a30f6c1e054a98db64e12625c6690e0d31266258c490559521e26881f4a8e313b423f540384e609d419a4db79b6e442c6ea53cb888e409a9d9c51b0b9d4e1630d8ca497631cf439b8bb0a6ab146c99ec61b2a4949f61cd8718a4d71a84351878ca47713c41fc51ff875a4f928ddc295019946862759356a2e31b6c8ff51698c9e03228a7c44d022a11fa875c4eb21d5440626f927ca06712f4a434fe980661442062c033018a49aa7c0c5a70c324172689c4412679344630f862b1fd134361b8816c99df18bca384ba1997232ec66647e38ada2a0a38bc7e30e2d185608d84828a3b15fc3294511803e40ca1f4c021279503be01f83a500a34c540f09342804f0144077802707d200a47588eb30b4e187ca798e810042445c9e58eab0b5e08321f4c02700a203bc0148eb12a0a00a40108ba1222e0efc21f8eab043e110475691bb23b23ad2014c3e92311009e01380ef0c2a0024010801d00a20214043812104724cec67791fb0432) (ReplayFast.packedGroup 6 0x3a1a0bac3cb1e9e0f4c7bf8f6081a723e476f80d302ea3d0a069c8f91dbe034c7b083d91ed649cc9558e87089a3e8c7ac40d3807e23e476f896f01a63d3a4b7c38b11f23b7c1e78f6b191a3d64269838b0b6241447439273089e1144a89803f198232fc80d93150936129417683a717ca25bc301867305b226cc79b8639046a1c049b28f6c91f323e47a783cb079a4d3247cd3fb1e8600fc9a5901b19663d841ec8f6b24e619048bc91a507ee3db40b9817911f24c5c59e8f58a7f70f4c1ea8f611ed6139c8e8c64107ed2cf60148d231d0e040479b40d381a652cc743417587a60f2c1ea8f611e9e3dac06986410b623a1c1fa92a508a6561a069d3fb02ea034c08e937b1eb1034e79b80d302aa0dac16c91d1070a1fe44b482eb0daa2cf28e8c64d07ee12d427291d11ec105d6069806f2762002479b8cb320fe05d29fdc0f501f24ec479b531382224fc297fc033011514260ee85090aa9495e10d93fe94cf1dfc2c386b294bf1d3ca9e4a5384fe4bfc0f947578ce2198420642ff94a60bfc3ab8a5f05e629823abc30505f2299a3a2c7570e8a2f0c3a38c18a3832cc41ad87108e8b1d143ae8bd68eaf1d643ab873f178d02ae05480ab010946ee39b898ca1e70a9c8dd4403815e039420150bd89a244326cfc10f28e211f434692cb0242563c9a04d33888e42f2659c08706be0212632c4990791311e37c9364987713546864b33880e02c404a4ae18d0e1ad255cc91d121e096c484499586ae0d4436b45f78a7a17da4a1c033053a0a6c426c249010d1dde01f83a48d730b6484d459f822e49020d0cc651286213483a8617132a30ec148829d0406094c1ef86390c4e06841dc859f03d61ae43bb8b371a651dde0f5934b0f4a31da35cc2530cd60a6c2d885470c1e1ae439787a5269631e22cfccc90d72331a0d0c6370c4e18e430b8671053e06842cf8cc9198e16c48bd8547258e109a2cfc62703d6167c28785a3809a000c10d81a48b3f09d456282731572185c1298661052219c42d1859f0d6a151c3bb8ce316661034570477785e20bf4568877715d9068633786610a6a068465f4c3b87be0ecc96d8291053a080caf08910834307ac1398ae51572068413e8a99046a33724cac6172b9218e431b8c55132a30ec1e585b107be1984338841307661b2c59b8c4310f24c14623499585220a7c14d829d18921ae62d886b8909b250c6328995053a0a442ad8209199621341298cb31b3e41060f694f4999709dc139802104660702659c29d0522156c104866f0cc20a6c01490751a4614d4aec81f1123a246431f851719920e04659836d121d2136129829d05360924665802920ea4c544264f8381fa28f24cac943132a332c4ca894318ca3e0c129802920ea213669187cb10993e0e14e93431997332c9c18c5099974ee45388c76932b250c632825319963e0c2d88253053a0a6c4ca824724ae29c46384995a4e619ac3388029269641d422c94b92082265465f50418b620a7414d8671053e18f45944f838b620a7414d82910ce20a7c624863d220e2ca49a58246999731941298ccb1a47045c9d84ccb928631946918291053a080c13987cb19e632d4af08ccb0c7a09f455e4d239286319411993b5053a0a4413b8273041232f601081c0992709dc13c838b27f532362d893049287250c6324c81883a1ffa63fc27704e614a47c1494384a6198433881fd003a479483a8f8b00de1054085884d18fe287c4a14c7f803a00cc3fe90fc98cf0814030484d999632d44268c809287250c62f4c6598ca313412981fd1a460f7c0138dab18e531961ef802718e629c611d937092d7042c8c8495d92d62574178897c932b33744268c869287318c62b884d84ea09ccaeb405b847a213202ac05b00aa006a49accf303da32d235cc29d053619c414f86b8909b08ec63b46b98a8e4b1c594433589a643cc96f425384a647941ef83350d7224d41ef8253066a1ae44a1884d297247944ca83d120ea4b7c65e49958cde19ac330867118ce504c636484d92860a7414d83df04a60cd435c824705220dfc426823b18be08cc912484da0ea2134659494387be094c19a86b923ca0a6c148894310020dfc4ca829d0536091c13a8cf718ca332c31883d1047653ec9fb8c812b9633aa4cac3cb143e516c6394943996a4c3c6614801803a19bc330827704e608bc0e481c103fe14ba35cc01d052209d4139803321fa464403887f70fea448caa387f905e2009c83a8f8b19650cd612991e5003a0a6c1488671053e09d413983350d7200cc87e8f8b0fee1fd41bf87f905e232446658371079634148a484d90d961ffc4008cd7083a138466c46b984a6479435c89359926287c62d46b9853a0a6c1238253066a4794148893506fe250c11d894506d61ae4665494385360a4419a8253126a0dfc00e827704e609e4631836b244a1fe4af3897d0036178c02c95db130924d6129892f803a3e2a426c36b128916fe1b587f8866b094c8f283df004e05a467b8a1f18e5094e12985bf066a08d44268c3702d23132426c2530b7e0cd411a83df2382094c2df8335046a0864148829d0406063c0f583df053a0a6c013954b048e577463943358b7e0a4414e8253040619bc330867104e60cd461b821b120e249c0cf89350a6e52e420a892e866b16fc148829d04a6080c63f833514e241046614335866a)) (q (ReplayFast.packedGroup 6 0x41d479a81eb261a389c98a8239043609a2743cda30122083431b81f1261a389c013907529ea3cd2660c2330bcd02460488f9719823e6483a90411e69330604892d51f2d02460488f8d1d0e3cd466086450c96193c7cd8f991a0a1b6c8398219270933067ac8cc11b453d661d783f49e9f0ebc8274cc1aab633027a1d0ab048d3cde2a392731dbf183c85591a49d0f3a1c7cd8645209e556c1d78f772096368a743ce8725363e62743d4791b46192caad904b1eed266636d89989a570dc46824cbf8c6a539a048c0911dda32fc0fe8da2997f32fc7138d2b1f2e38660f887a49b3f08647c04d2b81223bb46ca8d2b1f35365632293169a570244776911700423cd48fd8219197e462c7134cbf81223bb427683f3197e3e5c1d48cc1a5b63dda65fccbf1f36024477691fb222e08640048021010e49e479a4cbf81223bb427691d125aa3e62614c3a923d930261ee917481230244a3e8e92812302449408e26812302449608da2812302447bb802d1812207c776409182261134614809101e130a6226838b07921b4c17291c10123002c9534041808202441d180b50e21302e1d08bf724552cf60c28b3d030d30266048da3296229bc7134c09a8624cd47bb8e2709da11346cf4c07875e193c91d4bbd8db61b8c6824bb99772301c5de87531815301e39c874717752ee66038bb90e7a302230cd1230066513a2fbc6190bed309630283610e592f961598a52978b004c0068064932332cc1244189848e0d4c1af81888f8f5254304c991184a18243e349918e7e1d1c39c8bd48c131d643a186088f8f1cfc39b8bd08c131d3c61442d78e6e1d045e240dd853e19c421340d389864f9a03dc0d31dbe01ec7b08fa31eb2037474381132322365405d82d7145e386216bc11323223654940806f00e608d400482191ed2021c11c8d2a81bb4d5c069cf6b1e9e03747a180d31c320b5c7ac911703fa04648fd84ed262e00246ca82190c2e021c11c802b009602e48b9818a85af00a4743807b1ec2038e25b81f481a703747a1802d00f63d840698f5901c63a1c4b580691b29038e094933a81a73dac7a780dd1e8600b406981fd023213b43e38d9481bb3dac7a786090756365406e8a6f1c3103767b58f4f262a18241d58d9513220fdc0148e872036048499d8f5923f6086408c808f00f63d842228239007e185c05f838b01a6330465f83c104d6038c06e85a501360d9417a82d7079209ec0c58f3708920ce411a8bcb0dfa1bcc5f2865093233dac7a784b509da3d640fa80691d0e00940148e188c133dac7a79115081e2642283c60903c2141a7b5c07b166e3d82747c6f924d1344e0848d12918f536423f416b89b205aa0bac235062101ee03d8e8f1e623a1c463811d1eb2110c0ba8f6b01a6481a463c07b1d1e3cc474392d302ea01bc8c880091b2a4bac0438cb31dbe092407b80bb052a031c4634f3182220dba747c07b02ea38647988e8708a6044403793b100163da407882d71d1d3cc670c8f6b01a63cc40918edf022e46447b6407b80f64b4470c817526ca4dbea5981430f6a00f4a8b8088a6cb3d6479b86b91d0d4b460ba8f6b01a609042d5807d000600946ca801d00e208641084f3181a645d203dcf3725a201ec76f93652582044c7988d94a6cb3a1c79b92d100f64d5ea3e8ede85cf187c8c7407b89c6046439381fd222e38646ca800b23463a1c047807b02420b9c0c2407b804a034c03d52d181ea03f4081806f1d0e3b7c00591a382664d02870c4d303e905d687081751dbe034c03791910012365497587dd1c3143868708f5902ea3b7c8d184531d0e045c35c8f36a2b313a48ac5201889e11441e387210c7e4d942f3860f0dea4b428d1c1751dbe468c085811707923a1c79b85b116620b6410e82371251468e1c5801507863d0c9758e190ff6409c27383b0a1c305d476f80d30e4e07f470c8f6d8fba36520bad0e11eb2480470c817523923dfc7b683710c823da430b91a282eb034c7a7817528b63da20bad0e11eb205d42d8930507160ec2900d0e11eb2111c0ba9201004e49cc1d85201a1c23d6422384df1efe48040a195aea1c34d5c70c90e123924dbc74392a528ea36529b7cf6d09aa07d29abc0d326ae4b7c7a7535782ea0b6c6ca83ab143e3d0a0bad3571eb205d43fd8c8c82eb05d47a78f690c623d3c06993e2a6af05d4870cf4f01a64b7a4b7c2350df64d920bad1c920620fcc1fa8f6d1ed2137c30b90e11eb1034e0ba80d31c320f6c7b083d11e9e25bc9f68ede92df034c70c83d11e9e0f747b5817512de3d641ed8f61269a3db41eb8f4307160ef426a837122ba3da42d89051285a3a1a9a6c4e526ad457610f91d892df05d40698e1907b63d841e893a71e9d05d60698e1907ae3d0c1e88f4f075629bc6ca40d392de3d841ec8f6b079a3d3c0ba803f01a63da498a8239043e45741d58d2b1b2945769b783f492df05d401f934b296656bc76f41759e860f547b5817512de3b7c1e98f61269a3d64223919d0242050c8ae8e8699a7137c22392d322a618142ff84ab19a64c129a6cf4307aa3dac1e58f4f02ea191c7b6861701a63da4870c6db21392cf616580cc92df3d0c1ea8f6b07963d3c0ba83d31ec204ec044919d25a643820bacf4307963d3c1e98f6102ea3b7c47cc4e707ed05d67a181751eb20f2c7a783f5076e0f4c7b092a5274a) (q (ReplayFast.packedGroup 6 0x57261d78388ab8f1cdc49155af8bd214daabfd57f283956961a98386ab470d5c397554b86ae1dac1c3554784363d4297fc35506a64bfaaa1c3c3003554f62268449012954e62698ff2aa4b201c3f982590fdd0b7e1a482de83e70af40e681f295131d3439d8a88aa2b156c2aa8ae6a1f7187c11e8b26897f12fc87d550584765452a7dc1031e213ae6084820c98430214123452b808614aa0e2c19503892c365868eef1d2a03ec7c74b0d961a39d40808f12961b041c07c8eb89607143c5868b02983f1cdc5804b0d8ada15a44194b03906a22ec2b588ac8acb2c0c5868c210aca307aa7ac03d0109539e1cd914883af1b8c0848a7c83a7075c0e954c5886243daa61c5b9079152e62728650a2ff1b6c8bf520d8c9a04ba79ac3d721ee3cd420c83c7241952dea328090a96704649745485a1564c22a2fc6b11a0e1a0c2f2535387a24d4aa2ac1271811074e0e9801aa89f11cc20746798cf215a43555445a5324184212840501e550c6366872aa827133423054118c820fc29e8c0ff27a110ae80d8085007610aa951c67b25764a8c3e74f61a7f63d846c853fb83da07ac6e453e38cb616ea9d2cec3024e37d29c2d4651df14d961c583b6a6af127c94c52d18cda199c22c5127825e0b6473b4c1daa864b447914b078a2e3762285c019033619b4333850b2a4915962b28b069617449c0434b05824e048c7604b0396063074582855f161530762b6856718392c0e2b785630ad22c0a3e0c7c10d554b4628985171dc10e7e2c19064816f418400d839f016e10aa067c047019d4b3e68282d91d994abe0cf807aa50b0a841498202a4774ed477252359e4e4104772522f83de530a7cdc6ef0ba61bfca424f9989ce04ec969808907ee3e647cd9148a40f184c30781e10aa947069c595a2a2fb110c7b65175831e489a8b9c4cf1441034e09380d2a0cf137c1f850138d1a42127f4c08f01fa02627d2c24501153e7e13e95a49f3719a42278c25095d3e6625684b108a230927cbc24313c53e462b6819f14bd3e36a8290149cf70b6473d4b7f84e60b0c1564b7b86260c045bd42f385e60c341828b7e9ef70a5415380ce9de33bc47b4c1eb1ec307c403d4ef19b4a07b46c54eed8a3601ea304c7130c110b5e3a182d69d2f0bf4a224d118c623442715c6312025324e0b8954686e7134ca62434186820dca3e9cc930fa5369e1ee90669a1f138c7b04a67859a299a63fc01f18fd33c609e8cf099c30ebc7f44cdf80124a9a058c0b12509325e1298c96999b0684687420b84e2082a627c3c7255d301e36683c893532954a1a80888b5b08ec8be4139a7ae00747ac857f27c904be776820d1352369c8c880f5025e3bc409c8f91099e02f47d185ad0122139461d8d04935304e47c8812f28ea3bc209cc12f1de226a409c8da693534b046274139825e3bc409c8f8d1c5504e609782db1de104be0978e2b027229bc6d34997847e252209cc12f1c563bb4106899707563dec09c8f912796442c04841399dda08344cb83ab1ef604e47cf812f1c5626a49078d0522f23e924d4c4cd12d63da24cbc1391f3e3bb410689a909e23414354899693533bb41f9820c82733bb410683af07e604bc7158eed041a0ebc8278fa5047e4fb40488c071a0a1c54276840f135250d44a4412f9dda08346708cdf025e3a5c6d39123075e04e409a83f3199a05dc0334e979f2e3e440148e971a87023c6a1412f9f2e3e447cf8f991b4e04bc048934b0f463dea097cf911f32369ca328f7b20360484097933b1d2d3e6699a91232a923a5a7cbcf9703fa369a7cbceed041a4c5c88a8f97075245a47bd94650122111c97592d3027652844b9801522924fe4334836117d93e5e0238eed041a4c5c88a83b729c6406c98a934b026a3e5c1c585ff0c060f241d38449084d3e5e98a838b268607841d384270cd219b422495389f1b4a046274f77817a10f27b6c4cb08c13dae84884b09ec3111c98c4eed87be3d847768da69ec30f7c0138e2b1ec24dfc7784f6187be009c7b08e2a9ed307d474b4f6183fa36ac7c84487890e024279ac02d0e4248d43074eed841a009c5388e2a9c4f08ec09492ce99b71c6c98f922e8b5b116ca08420189ca02462d6820101223e6400e8071047a16ac10c907522fa3cd2048ccdb1c4e0244749c5bd004d336e048820d0402336ca368f9899b7080466d82190466462c79a4cdba44a16b266cc0390a2108062d68091041a336c66c8f9b04023a4c77681fd018a3e346d58e269d270804048820d1ed2389c1e88e930466516c7cc4e93812208347b48e2707a23d847c68f9b0b5a007403681131d26048c7b58f9726364b2c7bb4f6b812250941064f69840202447434f61840202441068e8728aa389a743d075004d08067cd8f350b5a024410682011c4e0f44a128f9726363ddc0168e871dda25ac8db8e929d0f0244106820126fe389a100c091041a16b400e8cdb19b200cc891871b232201c4659812101ea08640c790431f2e0804a2f8eec840300cc09a82009b471484ae348cd817e23322d6cda3012208342d6802714e2389a2d6cda30b5a3ddc82590751e6916b67438f971b4602441068f610c2e189c31c8f9b1a0a16c42a392590c1e41d479a8f6929fe143c2f2923d0ec61d7c7c685ad19a207547138203007e132c14b83a72456267a7b4d07504363cd27b0c091041a) (ReplayFast.packedGroup 6 0x9a2022c059008a01f40f386171a2a08f4134404580b201f40d085bd0ca614742c585970caa0a741488203034216f40f3829f004253843b9877b004e01123bfc23d128d1dee13c87fb03651dce1c5877721fa008c0268c5118560f3c3ed4655834216f4013829d0536093c330867104a607f420a805b16c5088e28d822288bb4a6c62f4149803e547203ec05900fa185c0a4845d261a31da22ed46d0341052603e8e93034101f603e80591a2a052461f81eb19721174665802688bb30fc8728c688293016403e845d029231a43b980268293016468a829d053601dc12786551a0208fc03b829b05220a7c0fe95cb192e032c6418149017a048c4f3477380b2345463f93ff1971195614e829b00b201dc1278d15047e01f422e86170cc219c4139845b0caa31fc20a8cb9164a2d242ef819f16dd195600e8ccd0b4e1724287851b2a3a32e222ec653175a342203ec05900fa068422e85bd004e016a22ec1a10b7a0a7414d8027049e242203ec0590c2e345432a8ccd0b4e172c03e836504ea09cc36c8889041a0ce408b811d192e19841488671053e032c20880bd13e101f602c86550ca601f44a6845d0b261dfc568445d8ab61dcc10687350cc219c413a827308ba2adc5618adb25761f3c3e48e9708b61044569445d8e6a09cc1bd876f0f06325c4858275123e19fc95d87cd0f9e432c3e4877b152a2b3c56383270d7a28f422e86e68ef73a5c08287ab064e2a843bd8a9c8f572914527877b897a0d2c34d4773841a1cd413a82730ee627b41bd876f0ef6325c58d8acd15822a7c58b86c306960c9c95d8a4d0f9a03dc3d549ed8ee6083439a827504e62a5c55b8ac315ba2b6c37e83330ec24aec6808a3f15be1f3407f86c306961eaa4a6c07d129a27b43b9c77f0ee62b724f6c07d0caa0164329894d05de156c335866104ea09cc4f6908315ba1c3c23c8ad293db0bbc39a829b052209d4139876f0ef61e0c1bf8b1b159a2b0458b8aff05f64aec52687cd02e2432ca138a8c929b0bbc14d8291129a1dfc3c1837f04ea09cc4f78ab515762afc1818a3b086a05ec4f649ef85fa0c545638acb147a05ec21a89ee929b09d41398ab705fa2b0a32ac0591a2a01f432486551a1124d613a82732306222613a827305ee0c2455a465580b219245cb8661053a0a6c148823d04922a4455685df1556157c35b8aae80fb016414e829b052219542de81a11a2a3464124823d24ae2a4465c8231070224d4106405980fa016444485bd0c820684af590751a1232e44a68cd519cd2536444805900fa0a4414e820918de222432085bd0342016483a8cb900fa57a4684863f05221984359829d041257ac4a6803f010e180c5c7494d99a231a2444c05900fa198414e829111123334af5864704121acc6a08d3703e21aa448f493586da2a9a444c05900fa0a741488209126a25343378661111124d6148829d00b201f4104866f0cc224d45e4894d2bd214c448c494d804254ca49ac61700b201f4148829d041207c43378661126a2f7c4aa49358a62144c48c4889abd214c403d88018a362462332d04b00f501668f2807d0c2e016433288010b7a06846514801a3ca007440081e9047601dc14e829b048e1fcc3ed802321f9200666691e51002222449a894d03da512c65c494d9a1205a403d488985220a7410280770536577a332c05900ee01f414e861705360a4432086470cca081412395dd23ca287c49a46658cc219bc29780770cd60a7414d82911002091c1c087090cca2224af08d410a2608ec4a64889aabe04ba332c29105360e0469d95e119b9016603e80591a4219043239191244a199463c8c7318e219bc330852f1112144c08b8327130a0dc462d46658522198432386b3244a4644320801d2246454c3328033192618146a090fd0ff220343a188089a43007414e829118d23424019802721fa41d45d682050fdd01661ef8253034216f401380589947287c6734bdf8a1e4b325e4c29d05360a4414f851318912eb62de81a104ee09cc0f381ed1972007c84c81c0971f247c48d855f1231222663c8c630a262e3a332c64723ca0a6c14f91230cca4b040fe8cd3029919963309191244a0a446498665053e0a6c13c801d0066454c36486b30cd61c1c44492d51a76328c69086db06e221d2444d1910cc219c414f926d02e605bc20a830a80b307f400e866f0cc219c4638852f082a144c4448bdf21fa0164a998af503da317a5c7c66b0cc20a6c148827504e60bbc36e83810e122f245c782f1175957ae0d08c3f0c823132af4cf69053a0a6c148829f189207b461b4c6f8cde1984665853492ab0084a8e407d8c2e18f43228643199a01f44aa8c6f261a05a4129866b0cc231e462f83ed09a231b408c94090e124372637d36118dd579e26283ec98df4c3463755db87a20f8a4aac63d0c8a009a03ec63d0c8a009c4aa8645187e31a4aed802500fa1914aed86431a32185c31e8ccd077a09d413985cb23b209ac36c86dd1a020d94106811d0671255632186450c7a009c4aa4979822e08da4aad31b12a9259e4b382f112f157861b695e692ab333414e829b048e578412981fd12aa31e46368ceb8b5247624aac66b0cc2094c0fe8707143e33f411d8ceb0db62552af0cce7143e31a2aedc23b18d1576625191a4a1f7087c87d55d7871e0f1429a85370c9256ba36bc6d72325)))) (q (q (ReplayFast.packedGroup 6 0x91a4a6c94b1cde24c473b94791299253e2008410929724c473b83df27fe39e44a58e6d263649cc6b0894f19a237924a7d3ff1cf224c473b863d0b62151c30786cf263635840f590ab007e152420295d90946063c22c81a50a1e48f24a5c3cb129625368258d6092974ffc73c89311cee18f463e8c7b003a3e2c0c78e6b0d9639c459b827d1ce6069c223850f249d251e2d8863d24b9250e9c18e6e926b151c60549318a364a5c73c952f1ac205a47a78e6e814f029c065490b8b5229fa472c43f08c1231e268939691130ee49c7484d8de219ca3e6c63f23311eae47288f504c623b21a2c26f068a40dc3b9475f8ebe4c223cfc2cd0d651dee1af951a8ee719fc184827e86630cc484b42c78d124942073c0e705c50a2e34482c705151c1e3dc879e8ce350c485485e88ccb08d408e8705118d195608e93b083f307e401b8035280107e6031806503f240aa2fcc0bf04fa2802298c0bf11ad09de06091728393016c4d0405982121182022c045043609dc2de81a10392016403d864b197109de022821f0392011410d8cc2839341d42fc8531008a086413b82730caa162c01081c88cab011410c827704e632f2298c04504320a7414882090a6117e60228219244915d6287857080b3156c2ba80590bf2087c02245f9808a086414e8291198614c4912820880b315d402c855b0522198432686b3053619040228219053a0924912820920ea331c66495e9047a1aa455740598b7a068402c457584360112298c66f0cc209cc29781c288bb00fca51428181d20532063c4e3027644e203ec561255d016e2898eec80b341d465c4045808a016c1409314808b0114063805b00b2117403e41f38492022203ec291053a192c4a182090cc2193435981f300fa19bc330829d05360a4414f85352a2a33cc3328c4883e70a7414d81f288bb016c02c829d053625c402280c70c960eda03ec07d2a390a0614e829b00b209220a4d07d1a4e1cf43a787551831031e02d80590cde19ac14e829b053e250c12485bb010e0224585800900de03a414080c7222e0522063c05b0536016414e82490112021c004806f01d203d421f81210cd619c422c813b094a126c22e80c718a24b5c616445d99564b5c63d40c7808a016c1f9829b00b20a741248087001201bc044829100e2324c07a8121053e1174104853103e2243c48b8165018e232a298cd3925ae321a22ec661052219c414f8593081a033438c428180b6011414d8059053a0924043800900de02241488071192619ac33785bb16164d0c4a186170cc20a7c6268d3d19ee08f42d583d5222617e469b864f1a82284c697813b088e126c653870707e60b5c1b8859316bd07ce004884c8293111c0a6407d8bbe55aa02dc29d0536016412780450cd61984148829f050207cc2ad805b029201f469f864d0e5a1acc2ba8d4480fb016414081f300b60a7414d824f0a620524022828108ba4f5c03e8cf71996495c65a41498c2e016403e828103e6117402d8f81029114c629e894e82930a7414d824f0a622f7c0a445318b7a156c33786610a62331c0f685151555117614081f30ab601f414e829b00b2093c022866b0cc20a4422e865518e630ac32681f10e5a1acc63c805b15661dcc55783ef0e822aa232ac28103e601f414e829b00b2093c32a81f100b6242232ac45d050207cc2ad829d0536016412780450cd619841488c51189a08fc326872d0d6631542bac77307de14764a589530e82255a22ec28103e6156c02c85bd00fa0a7414d824f0cde198422e852f12a9117602c845d0a3a1454663936b20a5147602c85bd0ab6198433785312bd2016c555445d9f0231da140c07d00b201145cb85750c960a0463b8c7312aa1172140c059053a19bc2ac91e5008a01645cb864b0a76185c28e8c51189a08fc1ee82808a3b0164022807d21ca2e5c14d864b053e0a741488d3f0aea2554af18801198d07ce0228059053a0a6c148829f03e6147432788888a3b07cc14e829b00b2093c02282910ef6242c32887cd07520e043d5865518a208fc28e46558cc219ac38490e50caa3512485c29d05360a4414f864b111334e46388c4900b60094a1547cd808a1dec1f781f300b2185c32883a90b261eac3e68c4d21ca34f23e6c7cd18a2169ca7993f5186d1f3614f867122924394498952f045e331a3d5cc2b26da01a228ecc4d18aa19ac330829b052230e41c087090a391dee02c829b053a093c02d894683e707cc3bd805900b60a6c022829d049e0ebc4a34799a32225e4912477b80b234e433dd25700f507ce022804700fa016400f81492ad6177c3bd9533033a0a7414d824f0cd61984148827504e6193c2c383810e1207cc33d8aa7168a2d3c5ad8b61056619fc3d5467b84ea09cc3e682b711122d345ab8b7916ea0bc433d879891130adc13a827311122dcc5aa8b4b039e0bdc33f8a52911309d4139874f14be341417b8b428f9b2a8c5578a5f156107ce0f98257126a338c11f8c6283e70a6c335872d04ea09cc0f98bd717122f645cf8bcd15be0af433b87ab85fa1e660e78a5283e71eac4c681cd04ea09cc0f98b8517360acc33f82fd14a507ce33b81f30e6e1e643eb94428f5709d41398ab715862b6c56e82fd24151dee03e801f045e55aa3b9cb6716462dac2ef855f16c91956af08ce28a3b0db436e8b6080fb185c02c81e700b6) (q (ReplayFast.packedGroup 6 0x20b6416883699e70e3c00c800f265222de3428534906b33cc45b482d905a1d3c41a4cf3916a1d3c437487f90ce21fc3a7888099c716343fd4995878a0f0c1668995070532f665e88bd11761d3c4384cdd99ba1d1c3a988c499bb22fc39e88bc997b32f443a874b10e532f63ac87531181329e832880490630e341c58809086a10bc3f4938d0ffd1bbe00c800f002a005ca0b458b83b215620d4c1a90dde162c1c58fb5004e287c724458b8dde06a465e8f0f001e3e2c67941a9997a20c40d4858b197a2b3410c8233046a34141b58d891dca07ac563c27d284106a665e81a91063003c0378071281a1fe20d4c1a910624fd46824831997a0dac2c58d89197a0e2c96d8f028353162c65e88311a0a0dac0d4822b1e5506a61b58f2b1b123b9428d81a89063162c65e800f106254347958de128ea400c08e806e9063162c1c58f4925b6366a2dfc6950519162e2c58d0523220474653458ba44a464465e940d0b7e48942c5823328f2464465e838f1dca3c9c13e88310a6a1a4c3fa458ba44a086465e80150b162b1c79585a920be3c9c1d78510958f464465e9225281a16fa42fc84b05fa217a2c5d191197a4894a068ac70b160e247938f8d06d621b22c5d191244a32f4a068cdd04fa0bbc0078015075e3d64031806527d6162c425885306d6146c7954cdda32232f4912940d0b7e3b92563ccbd0ab60e244188ee51ede0dac02d886c906307b428b8ac7248e20c2664c8ab106215bc4564ac784fa145c42946ef997a1bbc1c58ce31e0521a6439880f086621a2377c6ef158e3412377c38b07be33740138ce31c7a3f443778617199205a49f88f4899ef003c038832700dd338ea0286ee958f32f41778ac699bb32f4377861719e6003c1c581752b9a03d43e583351f7d1bbe377880699930f4408e93f71f7d2b1e1c285be8ddf18c465e838b0dde3c0c67b8fd08ddf18c431386ef158e338c80c4ac78c4e332431b8cbd04a62b1c68283850b7e3c9c91d8f2c8ddf0f2c65e86ef19ba33dc3658f1899ef32f4129862719922b1c679c3850b7e341266ec3cb0c6232f479592df20051bbe3138cc90c6218dc65e8253078a0e3c1c68cf32032405c9248cdd216a1bbc2f44cf3833a189c6648cbd04a60f141c78ce32492337493b930b0a4e477a671c63107be0f14013925d1cc933760ce8627199232f412983c5071e2b1c9248d05070a0f0c856948d096a11ec348828d0ff2202c18487f499930f1466441a3800a068a66ac3b10ff5332e888909b1d6933266008d46998f0e2c1d987fa997b32f43fe4cc38b4e016c2e44cbd801e445c2074cb5801e0054a074cab8d1614ba653c40f0ff906e622894c2835b06b40dc801a99470a5c8624c87807255da63fc29f0522033263ec44d24e531ee32f948e98f313340fa49558b62255263bc64d223d31ce326917685bb110416e4633879a18ca638cbd71a52183a637c451278d318e49c890704b2249262fc2a10aaa42aa056c0ad29cd31761ea83988ef70b3c3bd4c5586aa05c41bf42b5856a19e2628c2c921ad31261b2861704c62ae259fc9f9086a2cfa423c69120f12116423874f10892c6e3a7874316351d863b0824c929f1a44234894e98730d541a980888e0f09fc38390208ef311dc3bc90a095e711e457940e7863a039a61bc1b12799306e1648380983305ec8c04bed85820c841bf4a678d0a299a529c44708fd04ae6038bec81ab035409546818d02067c5294c0b85820c841c04bdf87de16241d84bd9a1a253ba5ebc60f03c2184a5e6c5090aaa0e3c00d4bc98b6218f43074bc7843a411a5d6c6492b752e7e32486eb0bc92e6e8a981d51de92e5e76d929b1e2d2e262228e26970b2b4c82c4b79a4ae35ca3bdc1d50ef52dd628b81ed1721173e28985ce96e71e24931818696df13bca144b679d1e19245b34b6b8e661e225b3cbe925d12d9631e930a96c310fca384b5f89da2d6e1d783f296af07b474d4b55875e4c1a2abc557203a078c0434b4f8e2a248a5a6c6a70d4a0e825a5c7050dfa19425a4cb371d6d2d1660c8c1b0e9e2f1a5a1c61707d92c5e37d86490bd92c2e14b829302a12b762eb83c895b71c14abf4ad38892368a0d4c27d03d606a2567c18f04c60692563c3c5046a2b1c2f44acd801e01c2565c68d08192b1e378870123252b0622086db05b92afe9428e7c956b023c221933e95671b1c8954ab18bd21b6423147af843e417a3cac4a5274104ae1a490d302561e543d74aaf86aa0542556c2ed06712aae2d8864128bd2a9e2239436954751dc22f4aa188825342546c45301d9293e1dc93c0949b10142518458948b0b2451fc1d5040528f610d8ee1147708648394a0198ba535c64a49ef889e0f22426c64b0a4e21342f449ed9e764902498c931043639a410f90751ced25e632380c892e3007405b495799660532498c957126239d483a90411cd1255e73b893125aa39d22a7c0430a9e0e924aac6410c25254e26593bc929b11049088943861e117a498c9311ac2250c96d8e6c926324c473489431cda254c670894c92a73a1c4a6ca1f1bc9250e4a189311cd2252e00f81ff23fd250e4a1894b1ac239bc0138a711bc9252e1d4894b1bca4f24077494b9ac200940348d60928724c473493b51cf251ec4a14931926239dc9ff8e790c7a16c44a58e6f129a39b492c83a90a8e0e949e490ab0086) (ReplayFast.packedGroup 6 0xd36454855d0ac622b21a5c43107ee202c050825b03aa0fd415b83c506a61dc43078248856f0e3c1c5868085630ac41a586c30e2e4aea12dc431078a096c309858b101620343f98807100a028439c834d0fce1ef43e885f3100614bc3c38785101219dc2b186ab25760afc3fa87e904e606dc34981812bae0adc5f6452f8b1e14ba12dc80b0142096c3b8876b0b8d162e1c7838b0b15096e21887f90fe6096c40346818b0a1552218c4311015161e9fa811e8863028434f843107de13ac20788788863028434f83f30b0e10c4340875c88631b5c3d88811110a10c444346d78ece1b5c448843511311d9e40a881d085e204a3aec3c3071a0e2c2128751a29202d425745878d3e0fcc68c85868ddf011c1db46e98cfe19dc42c46d7886610c445146af8abe297a34fcd1910811a76007806f19ee3062340c7670b8f00640078015002e147e418941689ff0e341c591e8857722bc43688ad14be214a03ec07d0e6a202c402880910061fe43f886770576171c27f86ab2712147a2c3c05f26c914be1e2838f0b0e1a140da85e90a5d170e2e1883f107620f22e1cb030b8a170c45746758b82200a30cc38f0cea19f433b85371159180618482f71091161e1c788b68aa30f1c874438387064eb215bc357056d121e2da8b9e885b046c5b7440d871a27ba1cfc4e1154d0e0e30c83f2861b0c345bd435586661de21a4c4050f290d161ab92ac81431b640504335a4d61aba16fc1ff17410a3e2708d3283a3041419a41a9878e537a06ac38f07160e7a051c80b014306a406a80a10032003c00a801710121d34a0b40a183a201f4051828f0596028486b880c851f1fec0e883ef00fa028c0078015071609c46288d1484e3028440641d1835207443a5880684df10cc40d41d19012035606a8d4500fa0b3435080a301420e3c1c5826f132a0e0c14d82a106ae0d4469d919324aa217443285590cea1a1417e888320d60742137c07d059a028c05082ef0ff609bc83585810b1a495435a86752a96074645f8839117222c442e85c1056607360cf870681ab01f41668ae1035203540e6807c814b04a449840a380fa028c0e8817f014a060492a884f1041074605180a107860e341c581d105460a6c1ab835506a20adc1ba88a710ca20ac2578689085a217444d82fd090d074605182cd19ee0e0206ac8870ea2222a03ec07d0ff1028e03e87f9035220243a680a10032003c00a8017282e06a43a6835d01ea05541e1801702f2060407687ed101a1fa405183450fed028e051835703521d2c40382710d7e0c0c1a482df01aa1eb4242828f25ea2fbc302880503a21fca1aec6ef02fe1faa1a2c35721450d0e24f814c81430284405884503510ade1e283c3054a0d4436b42b18e7e1ce446040a183520284052888f0e72222a050c0a1039b17d4052887881431c4c03e81a910ea21ac39c88711a82219a03ec1a906ca01f4389873d10d6230c66e8d41110101f603e88c503520734407836510fe32f41f7838b0142181441b83b10b2e095c41640a180fa23140d481cd101e0d9446082bb056222bc43f8cbd07de0e341c586d110c60ecc1d8888f008e15f42cb87c5106a20b4050885a856306a41b281cd10fe07340d4880f06ca32f41c58bde839b01f444780a5871a34f2050c561039e0bc4340407d83521d5468080a5014234843ae8c250cb6436403e40a18142340415888a503521d4c44540a5814234040d480a5039a0ac415b8cdd1a82220a15bca5510f209bc6a0858128d107360d48755039901f615b807c814b34040d48755014a0736690875d0b2a0d0c03ec07d113a0d740e6434383521d7415bc59310f501f6287882f0032003c8498551038e214403e889e85630e34343834310461032052c2b10149073680f858719e5029668081a90ea633744218827093a225c34f80a5039a22ac80f8257106507360d4875310fa41ac4199255056e073442b819f06890d762ef8d4686870e3423a882485633514680426f996a4d92050c0a124aa06a43a7826f111a0e3434a841484df03d41e1838d1ac1028618780f503521d3c1b283c3071e0e341c5887708b611fc24088a1197a230c42c826f056219fc04b860129322264209869f0cb61a4461288ad106e0d0c12b882d20c60b3c41a81d101421e4c3d4879b0fb21efc3b9851b0a2e1ba434e86bf0bde0d7443040a1814202940658177105121de0d487550ea621dc207888b110e22966a0887890ef1d3c207888c909f213c04b881090d7348443b88750e7621aa450c3c3071a34f4240475d914222f43ae88a491431d4c3aa88a09187230c3a78743118935863e284809a8f0e3c34285870a5d35163fd8d418716164c1f783b09a7f16640e34d019a0206a224ec38d07161272412c6870819208e0d483c3071a2094240874f104634f634384129a770f1469cc3532ae120ee2e0883a99930d4c1234551871e0e2c2a84b039156171c45e4283960633220e0c38f0032003c1c4852f05060702697d4bf29b5348669088c50e922292690c7550e7a229a407c80f11821d6c45248c391861cf4460424d86c6093268cc5970ff5345603083b29a031d3c404480f8e9e1d544514601903a1d3c40745518c02154266ac29520e1127624e8424915322d42b488a898bf0f141c7838b18bd1dce1588772908b1cdc40448418716335241bc8451081))) (q (ReplayFast.packedGroup 6 0x1e74073827f033a201c12f87f101aa06c43fb86bf2546187c31882b1041a20343b883f68363028439a9091101a08dc35e85bd2545039e03187ef100e097c3f880d52a4a0d4c3fa880b078a005417781b505fa1fdc84880e7010a30845eb824a8303060481e419f80fa018c0d882830032003c0e3819f00f506c640580a1036e018c06a800f002a06c403082cb039a07041bf83532a49070619381c0839b003c00a838b22ee34ba0e0c3c50bd207020dac80b0fea0c543f541b1a6ca0fd4a6d407d80c601f40d88685001e005403280610b1a14e20d8c07d03620fd42c693648363338ca6d419f80c6067a03ec0630032003c0e3807d05de035416687a104e21e04566806f192606c40cfc7ef0fea067c40141b1878a17940d885f3101506c61e184af002a006400780171ec62034a0b84890fd901f6405807d07ee018c050878101ab1fbc40382630ff101f6031800f002a0e2c663804700ca0ec42ad858d1016160403e87ef0fea200c2f98805056619fc0e6407d906622ac42b88b3033e19f40e78be480c710c440580d500c601f406a880b086209ba03ec1b50be5018e03180d50b7a0ad2031c0d50b7a202c218838f00c6198429b85f280c701f412d8a4503aa0b2410283530862003c00a81b10b220adc03141b1901610c42f980d480fb0354405843100fa14bc2f9407d836203542de807d1016028412d81d508620e3c1c587870f1e408c1b081fb04ea0a7c14886610672081410185370b36017c24e82bb04a60b7c28d85c68577005418941fb8576202c05084310f1e07ec12d878706c206c40ea801506720c4e0b98c2083f707ec14b82bb03620cdc12d8431101602843c383610f1e075400a8247010a12841a642bb8862202c06a831304df09bc40341fb84b610c440580a10f0e0d8415c81d5040a080c0fd82ac84df17143f841fb90160284218825b0f0e0d840ea8247101610c406a800f002a02149d580ab09fe164433a826e836310c406a81b1186e0cb40dbc00f00dd06c61e2838f0b8606dc34995ae81ab10c41e282bb0bca17a418e80d5058606ea06ac431078a0aec40580a1036217942978787063a42440fd807d063a08344058431078a0aec2f2852f03620d2c12d80a10f0e0d842f482190a1e0ae406a81d5071a005461091e3056e13fc38e90b504de21a431b8acf00f50d2e1398275034207ec106431d88620f1415d82350bd10aee0d8880b0142096c0ea8431002a0aec18e829705260b4416187870f1e3084250834b069b0c4c19c8111022e05321a5c43103621fe440382610fe10c7612d81d501aa080c10282bb00fa33340d88431001e0054037811d022e0c742cc806321de0a8c15b431d8862202c05082b900fa096c0ea80150f0e1e3c1b0824718424a2427a4313801e0c7403742bb81aa0ad611b8acc83f7180442f41b184b603540ea82c9040a29141a9800f002a01bc67b869d01ea0dfc031835d0b3220c206ac80b01421cd4218838f0716067406a852f036a06dc40388090fe21fd4189814f0ab6158c65340d580fa202c050825b08620f141c7838b0bca33340fd82b503620354811878685731a843518786836306740508735071e0e3440387e90ff2200c40282b90cfa40843dd87b70f721e443e787df0ee619e43fa88090d1206c435086730fe21aec37242b5878a10c42f2807d04b6075415a802728c10ad612d807d10160754218838f07160aec15a855483f701f41e284310bca333412d81fb06a60ada15dc0a1078a00640078015002e183c3b587710a3d0ade0ea83c5002a30848f18c010ef507ee03e81fb056b07fc66341fb802a01f41e284310bca333412d81fb0d421dec04281d5048e317c12541fb80fa0f1421885e5199a202c050825b03aa00543c386a306c20ad203ec80b0142096c0ea8431002a0e2c1fb83f509e20d2c0fd83b70b321e1c351836100fa574415ac77b184101f621888070862202c12d81d507ea0adc1a5838b03f60edc2ad85910b320d342ae819d00fa06c415d867d01421cd42c5886f10e6212c81093890569162e33e8a050b1622d442c83090e0d162e33e80a10e6a1aac52f87d510aa1ee4810455d833a170c0d8855d0b820aea1a6c431100e10c41fa838b03f60edc2cc880904b607540fd8203055e202c21883f501420e2c1db8599078a16442f2861906961e1c1b0855b01920fdc27283df0e6a1aac3ea87c3069a41a439985ef0cea18ea1a6c25b03aa07ec10182c30522202c21883f501420e2c1db85990b220d2c3c383610d460e3c1c686970ce61c7412441fb86960e2c1c6843107ee202c05084e5084a096c0ea83f5056e0f7c39a83af00be07ec1028293055e0b4416187870dd20d34ae4949f0b7a1ccc2f7826f1012162c3e0863a8b17158c44a8433103109be45d826f112d0d3612d81d508620fd41d781fb040a0b4415b83f71016028427283c50bca163c1a6858b1175163e2c785f39006170440345c7915a205c21988928b1f0e2c1c684251f923204803458b869a22cc2af88aa83f710c41fa825b03aa0adc40580a107ee0f142c5860f0ed207ea2c5cef5049507ee0fd819d08620fd41d7834b04b6075415b880b014203241fb84f1078a00543c386a306c2478c1238c21159a06c40da85e50aba0d3415d85c11a6e3fec7918f97268a3b222aec8b310e222ec45586af10ad) (q (ReplayFast.packedGroup 6 0x3e2c3704769a61e1da23b6c2d912d91da677483df0ed2009c50f8e4e8ed341d43b4476b876a24423b4c3cb0ed21dac3b6926d1dd237bc01687da8edb3ba45a4476b8ed649b4774808f143e393c70a8d232322389407a91f28ed70f7c3b5808f143e1db40138d23232203d459b809123e63d5a3b6cb371c951dae1ef81f50d724f4425c90f106f602423b4c40f07be0e449c347678b6215ec600843f0372113c85a922d0bc91d76085925e8e9b01d454647398812550a38ec3910c311c5e8208d908e0f356c8258e1a8cf306e433c870b0a864b1a374c45107910d2e080834a8dcf0e14372c60112f9161e8c892a50b0d1b5e2aa80268da31b0c01346c98b6248f2363c0271cb91b0e2d8863d18020ad235fc2b307be034406095b48d774dfc15946af803a1aae961803322a609248f1829503b6029c030469f89b2573a2c7d12322a64b14a4142b9852a163a00bc01705711a7697f8e7c8d37137426390108d2f13742638f668d271c1408e8a528d13009c7314681804e386a33fc5bb079119f606880bd11bd19e624e85fc8ceb44746aa463ba8a24f6a30cd37d056518061b58d2a8bfb300482b83c88be7041c81945dd8c721f2a2e3c10701f635922e2c0fd126106b624e8458801f003c0d641b9801e06e22e1c00f15b904ae007812a8b37003c5594591801e522a059c00f0165163e007958c814f003c053458b801e25c202ac00f00a9074e00781d28af7003c82c40b7801e02da2b1c00f218115760078c648aab003c6464539801e368a29bc00f29c914be007925a882f003c20b451f801e4eda27fc00f21f9127600786c6891b003c9824489801e1b22243c00f20a110c600785fc8793003c1e441b3801e06ca00dc00f00350ec61b98f18871f08c49cf4315a79a3492159c31507620e3c15983b1a61e0c540d383b1143e10c223ec23b24dd10c60078e09191a0cbe59b8e04862b0c5450f81a71bfe0f2c19743c58226024c82443c3851e11f21c7c1a71bfe0e3c0078c8d166e3bea1d8ca1f034e4e0c705438f944a3bfa1c6c4d125c10c560d38dff07a21b2c77c429982524b2a129c5ab047a087495f93de834f069c12983df05320c5401382ab801e4b049628033003a448c38d9075191a053414b82ab01560ad46334315853200741ef83151f16009a18ac1a705320f7c01383150717003c891905901d246421a6ced520823bba18ac11f23210a6600781a70532094c1ef8c35004e41d482c8d77087e41046c182b50c7a35fc1a680591af208d49d880f506290d362658d7e868f1b5417543159afe10fc2d88c3504a62ac425c94cb240236020d3c3df1d26532414c831505660f7c1a68e87232204749128219258224c411b81a724ae53f476a41a792620d1c779818f284a09f416c8f25034e143ca4687cb096a185c31c8f2d090e52f417585bf12b10c56a64831486bb495c76b4315a7060c521abd2571db50d369c08d86856b003c2d890590c7a323415a8ad30a86179491e948517910d2e2d5844305b229ca1a3cee320ea3ca2197c6cb1c050c8e110918a86430884a0d431d86ae1d9498443158d963c5a189c44725ed0c3ea328f1c85bf087c51e42c78dba427215dc36d15b10a6696d8298856f4cec49842b5801e16c45c2924885330ad477f82992a5e3b5a15ac2b30532011c15a820705750ad615985b105323b5c0f5863d056a18e4781896f1dce089c96c850f0bca48f436c8ef909962a8a15ac00f056618f41ef8047076616c414c8ed703d6325412982b515d23be49429059191a2b4c225923d24921cbc15b42bd8cbe116215dcefd0c6e0a6476b81eb008e0f7c28b93bd076a2ba4572863f0bba15cc781874d15d90ade2a18bc8856b003c31e85b105323b5c0f582b5043208d496c8ee70a1e179436383e7079a3bec860893105d6455a15ac00f20b23254129922316ca1b1ca4490b5089e3bea159c2991dae495c78042b18dd648fa14cd0751dfe0f7c0138a251bfd0a1e0848a76850718bc84e41d98b5608f45094161865e0a1a0acc1d90af634a20abc15702c205740ac89e084ff55248af42719f5612dc7d6426f8e7a1d0c4e5425b85b23a120fdc97511ea0bec4b241e3801e1b44646908e83bb3354a3041cf801e07740f1801a839b003c8d28c070e5d07064de856d138906de6ed81ed1b3106d619682c683630f3c1e88e2c833f01ec6688dd881cf0a5c88140d59f660832051c1112b9902861a7848d0d3501f619990a080c708ac51e40198c9e192c386400f801e06da00bc299054a0dfa007c00f071a1ff43468479082900567158d111fcd003e031800f002a0284030806500fa005c2c994150ff9005e40480a300c6028400c8017001e0054a0b8061283210bc3ff40a380c6003c00a80a10146019403e838b0f060fbc5ef83b10ab615f406a87f901461cd4405867728861f543cb82bd00c6003c00a80a100c2011c03e825d100620143f880e71f224cac3f587f5033a0cb49f540e7861e1cd433b86ab0fae42543e787c90eda203435e8347020a1b9a050c07d10160284663864f26ca1fea06ac0630fdd01f603187ef101601f403180d505820f14403952504be0d4c3f88bed064206ec2f285f301ce04bc3fb83030fd60c8c3fe40e7801e462483f407d80c6035467b80630fde01f440482bd10161ba43fa819f0ab6028439a94430f9e) (ReplayFast.packedGroup 6 0x1c1411a8b65040e1f541da821b15311fd61c883cb0fe21fd46428c830fb70ad43ed47f587961de410647f3876a2b123f8ca1f079616c40fe801d091a05d410682ab1c0237b406f8e40855700740fe803309fe0aaa3f7c47d1d011fb611a941c814b049c05247c9817a232a2fec5810e310ade0dc85fc801f0adc4a3800e8f7b03d4ae68eb88ecf18f4916930a856f003c1e582b71c7e4ed47a58243209636ea121c38b04861b8215bc7c9056e1ef400783cb0ece348c10687ed20960f2c10687791ad11fb635c8e808ecf0f2c3f6904b0c7a30fc6b48d7d01fe023c90f87671b791fb61e595bc8f7b0adc3e483cb003a1b848c8877301ea08341218e1317f637b2121c01d0ee6090c2bd42b78f920f2c15b85630f7a00a46a994651c811ef62b183cb0f7a35f48258ed88f7b0f2c88e87bc856f0f2c4b5838b056d1f269da800e8f7b3e8c6de47a3896e2532007ca1f0b7a003a362d49f0d8900de1538295006e0254244473988b2142c39c46c5a5a2116432f85348ceb15740e645878d8a1d8c385404d9e861842007c00f0b0e393c72e804d0f46356a026c01d009a44148c4812f0d7237d2026c3cb1c8a38247d18e572392013473245878b62003c2c383c90c820e4433a8d2311f245dc83a95610fd625ac2f282bd893a0af43854675801e161c33a8e4d1c0e1ef4a3a8d588f7b16c41e4843f232203d48d891d08ceb003c2c387bd20ea1f2433a8e028f931f2482094751a991ef62d883c9244a464411a91d1096a1ef23e4d0411bf51ef607a843f0722047c2b18455084a11842078e4b083a26722c3c3cb0b0e354c01587c88b0f0f2c71f801d0b0e1dcc4b5820d0d7237b22c3c3cb1c7e0ade70084cf009a39244b794f8809b02f40828c3a801f1ef40268027001e0ada284c0bf11950ade1c887ef056e161c0148509025e1c3411b87ed127a3fec36f90148a1300a408b915f02421424ab48ffa8a13081c1c487f10a12145c9af89188b0f161c791911d1bb1161e10383890b0e1fc67ad8f612379161e2c394752082365a15bc3910fde1c6c01093f520e6486c09782b723121fb47fd86b91d911fb63f687a31b951fb635c87a31ae10ade386940d0fda3fec15b8f228fdf191cab047ed825e503438687ed1b963c540f880bb06d6243c83b88d28fdb0adc2c3c7a31b090ade0978601131a1b7ca3a8de0801f007401984ff22460484912800f2312441411b8c8b0189003e8c89123024248941c8800f071208dc088840f056e161c28489a10a2e55a215bc2b71e29161ea3e8eba8a134cec744400f803a4644912803322a6448c9fa8587023e04fc07280e90366003c00d83c900c206bc2ff80cb05a614247fd8f231f46401a3ebc20d0c0246a2284c1c70a1215923dec04d072215ec3eb90750f7a090c1db90308fd731c4a4f87c50e5d1ef632085b1046a41543e287bc8ad32924523856914951fa648e89190ad2247a3f3c20700f63f5c6df8feb03d61b7c49047df83d624423ebc7d70af60f2c1c8907504861f6e1da87d524a5090e0199153224600748c8824301d2047c93681350a16006c3ecc40901291f5e1e58391046a48941da9075040e2a643eacf690fa336fc8208d8e8f9f158c39781411f4a004407547c18f8235323e6c291053a0824ab547cb896a55023e0c2271a9d013651d83cb0f8200ac7b4804c8f831f0410c9225043635323e0c21907221f2c9128071001202143e0821b1b2d1f2e10c92250436363a3e4d2211c851f161508d2921551f0ea3a8f088f83190482a85b123a231c4814930a8f7f087410647bd8c8241542d891d118e24c2c2ae949a8f7718e47ff47b98c6e37223dbd26507911ec631b8ffc8f5b2644043425d84ba260a3d0c5b10c7e183a364c63f0d911ba62da86e88f3b18e49b041cf839e2f323cdc4050849188e31189b28f2b002c7c247838dd61e1a3b4c5b10f991c1e22692028c33044c90d43cb8ed20f2c96087690796044c90d8a1f07960e4438386190ed20e440148795166e1e6a03ac113089a453c23f85db00ea3e12383c3cb07221e0c50f930f0e0d1e6e70b904b1aad1e56089943f0f290f0e27083c28f2f563c7c24795a346138c099932301623daa3c9ccd11ba51e3e0138e4e8ed34c3c3b48ee90f1e0e4430c8a1f021600a49208e4e8f230744159428985260a223c7c3cb072218640148ee9143e1e3c4b58d548f1f412c1c883cb143e3ba470a87838052186238ed37305651b46177836b070a2b422eec11d23210f2e38e83cb28b617743b481fd0da24b6c6b846d1879650943c18769023249042ee81a107960f7c3c7904b00f61b449c08e8a8f1f1e0c3b481190bba06845388c591be62d9c3e586391bf11e0e3b48119248217740d081fd1ac635bc92b86c31ae517769ac87690bba1dee01091168bbb0f7c2ee80270ef51e0607e88f48ef71774047876903fa1dec8ba8a711c351dee50f8d5a8bbb1da408c81fd07be0e443bd8d230f02348c39381a1023207f41ef86d10bba4b6c0478d93235a362a2eed2db24ae314c5b385dd1bc51e061da807b040e23bc48880fd03d636923bdc08f0ed207f43bd8a1f0f024b6c6a64781a2ea495c6ae477b83421da408c8a1f0ef601ec6308b670f9618e470f477b8aaa023c0fe9175166e355a3bcc57b087e46ba3b9c1172b991b8600e86e08ed30e443b486188dc3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e8240bd273007e203c2d886c50bca127422c84011ed2244a407c54717920e9c3678a4c8f43179c84f94d8892f081c7b48219070a125c308c50f25b1125e2f2870b0d062474487890d0fd2247c3ac92ce860f49cc05685b10e421e842a682b70dea17943428785092e222215dc2bb0c7a18fc93983070c2118ce40b8517101e4c348968e608c23185c2298611261a393472986331c9518461f683e7097213441e88e5a860f00a415d863f0c2e49cc22983ed07ce52d41b983cd1e210aee2de81a10b623004939845508ae0aec28790b50c220c1c93985b1180216f40d082bb2496140c93984530b621154026881b854e109c2954307a4e6115c2d88c010b7a068422a82bb216a143c18386118d1617a410c8816860f02b493984570b6230042de81a108aa0aec85a8a4f24950aee2de81a10c2216c4600927308a6179497e82190576066492586f51e6e205c28b83070f76203e9868e4c860f04245388e28857716c42f280f524e6114c2de81a1015a00a440e86f50d1e208c27c8385040e0aec0f7863715b22bec55e83072b090aee1c281eb101e3ffc3dd82bb1f1d203e08283731dde2aec1838ad48c2316c4600927308aa115c21f85bd034202b440785e729b2143c85a868b2496140c3088239149e48b440b9371044e3892407c5bd03420864407881b0b62300493984530b7a068405685e50332492c37a868d1e6e08641038821021613e410388170a2e20949fd87a51c9920961b981eb122d20860f58a428333153428681990099206e9398453087e16f40d080ad0b6200a440c881b0bc6207437a868f1042208e92c8547048a46945e44821840e299441087bb8c6e1eea410c37308c12076600924b0a9a1434006806e903708642d885bd03421794407c50f101e205a40cc0e92035205e7b492d8902b0d8c9844813a50a306a408c023074d203e2d8863d1802149c290924b24e5202e493892905e224aa3f7c54d0c1d1c7e57f873d1601147e1dc891089af16c431e8c010792147c5f486c885570ee41d1426592a601ea07dc4d71ca502b607d80ac848754847ab4189aa423d0207dc2ab0485030e4ab8084815b030c07d80ad18fa15540c48e130fde3d320c4c0fb015a030c63e931b031209942aa8e4308fa3f7a132c0fb015a00740ba87f70419062600e8175041a03563fb8eae815b03ec0c480ad01aa51f475540d5831203ec051820d020603ec0568e3f0312158c051820d1faa049c38f40ad803a03ec0568265101603d4ae680d49017030c2d89395087e44bc0c44265831203ec051820d020e030c2d89395087e44ba0c4c0fb01864c6c0568f0920823b6207dc0c3263602b400e818901f631f40ba855504ca202c6f98e2901be3952405c80b1c2e379c06f8e0e901718dc0f69379275e0242132ce072a42381207dc189018616c49ca843f263602b4132880b1c9a203c6f980fb1ed9203e98d85b1272a10fc0518e29101b041c7b6480b815a030c98d818926e609923dec4d32779099670189531c0d0626061931b031231f42aa82651c5e2c149bc855518fa4c6c760801d02ea44d40484265815a030c0c48e2f263631f42aa8f1b014a09923b3d47d1be506269bf81888e3b4a741d3418987a2030c98d80ad1b56509478940c3815a003c06181891c621c742aa8e311f5a0f6c3758ef68e3b003c77b85b11f561c7424393451d391c760078fab003a3eb4220871d041a08d43de87668e3b3eac77b8fad097a049c8e94189815a003c0c4871d056616c42aa84871c6643846f5471d801e062459b8e348d7709f40818a60831302b435d416b852a0dfa061c0ad001e030c0b58e311dee028c74e801d12de05d47da8fab06e2136ca16416b815a0acc007816b26e638da0b5c16b015a0acc00781891d46048c132c23b26c50626056871c82d7030c051c01d0145030e056800f1012030c79e8e31041a3ebc77b836b03da08ec13240c3801e02b415980c300f6384479786372a09030e05682b3001e062400780c3015a0acc9b98f791d460dac07c816a9013086c10e8f2e8dd708ec093807e8187003c2d884870ff6030a0c4ce211c6e18dc0f693ae8187003c2d88487284a2cdc7e040ad803a01c410c919101ea1dcc0fe896b0b62030c98d9395087e02b40c4820d0dd63d2c55a8e808dd7410475782130476390a0c4c18900f618dc7b691251ebd06267b68189208239320c4c3d1284a4d447ff40ad8b624e5498d80390dd6113c27487690e42062481f87a102de02b425846eb8c7e16c49ca86c50bca1bac39cc73908b2101429540c3a32203d400e877312d6003c0618f3d041a2fec74e40c3a32203d40fe896b001e201c40480c31b564cc47df4809900e0f443658e9f20de3eda403ce33191237aa061c5b109d21c840c483c9018605bc8a6457383da15ca402c51703da18d45c848038d0a1ada3ffc10924211ff6080917c8ff70f341e88e348e0f0b641024319897648720c4c4e90b6218fc8cc87210f4207840c44205843a040418c410f821e1c1a0e9c1d304091fde0f682271f3d17ce2f286d90be5068e13e81a301391f6e0849582841f24c46be8bdb1e0d003e83a87db001d035e06b820e8feb06e485a92228fb71f6c3f8c44d0af5120614686950dfe12023edc3cb07221fc43fa8cb919761f6a3fac39107961fc43fb87f48ff30b6410387f28fef) (ReplayFast.packedGroup 6 0x69479f80ad04850aaea448f408487363403d82071ed218dc46382431e91099636a82e4834b16f40d081a50ac60aac13281de855706942de81a101f602b415583071b22362c2b18d63097e1c1c6cd4307855603ec1838a711c290c1e07d82ab034a01ec2de81a1097e231c7178e1e855703ec03d85bd034206942b19273015a4d2c1a383070c6e0e141558d9b1b22362c6b186df06da0b6410e8b9d165e17845cc42ab81f606949a585bd03420c1c9398563015a081c1a3838505563da47998e831db60b641b58ac2855701ec3de88c71dc906962de81a1034a0666132819903bd0996939803f073a203a121c63f1239069607d807b0486056613280fb815a003c0d2896f02b2158c07d82ab1b5e36e4a438d66855703ec2de81a1034a08d40ac81a712de003c1558fbf1f724ef426e838c855751d41c640fb81f616f40d081a502b208d40d3896f015a0aac3dc91251b9d0aae05685bd0342069411a8159034e03ec4b782ab076618dc1f383ed07a213446af43b3a17a3772155c0ad034a05642de81a101f608d40d385b10792113c0dc896f29ae348c22e82ab0a9a19cc3808b430bd10aae26994ca81f716f40d081a502b208d407d81a78b620f24227863d18021fd207dc1a512de069c3dd82ab0766416c07d83ec8767069411a896f02b2069c05693fb05561eec2d883c9089e06e42de81a129ae117429d854d0ce61c042ba94ac85571eec8928ffe834f06944b781a712a629c485e8e60834f02b40d281590b620f2422781b9046a16f40d0803f29ae11742a686730e0217a430190b9094a0aaa0acc0ad001e05640d38daf291236c20d3c0ad034a25bc0ac94cf24e60a1c0d393bd1b91069e05681a502b225bc9398287299e1f3c0d386392785069e9de8dd082b306944b7800f034e05647db879d1f7d0e3669182b282b3069c0d2838d046a488c31e896f0b6215ec6918edf09f20dcc0ac857903d62b8a1c6c1a7034a25bc05683b5040e07ac69184f906e62b8a0d3c1a512de49cc14381a71a461eec9b08ff91fe63c4426e93bc834f069469181a512de49cc14380ad09f2069a143c5b10c7a151c76f41a7840e25bc1b9823503d6086c54e41a5834a0a1c056800f034e36bc00780ad1b5635420d3c1a5050e003c1d985bd0342069c2d883c9089e06e40d28287001e0e3431e8c01216a179433c86f519a242f471e41a7834a0a1c00783b3001e52240d343b399a238ca0d3ccd11c6906962bd81a70ac60d1c22781b9001e0a1c2de81a1015a16c40d28daf187a36746b382d902020ecc31e90b50bca19e437a8db909a20db431c8ba91732430c53541a58af6069c2b18347001e0a1c2de81a1101202b42d881a503d6124474f92d920820b642878fb90c7a179433c86f51f7e0db431c891d10262e62248c1eb001e0a1c2de81a11012069c0d2857b089e06e421f80ad0b62124431e8c01216a179436c8717056640249754491840e1daa0d2c5630b7a06842d88f751d1a07ac0c79041034a3de4287863d0bca19e437a94871a090ece1038db303da243215dc2d91219069e0078287101202b40d382bb1b5e36740708d668577069c007828709220aec3bc8e9e857716c400782870af616f40d08809034e02b415d863d03d612446008347087e20341598cdb076618442f243b3857a1bd41be828d07662572248cf750122124474641a7801e0a1c2bd843f015a00a40d384971b5e20346ce4497850e00a40d3857b08aa115c00785bd034210fc2d8838d0c7a300485a85e50db2125c38b93791f6d1c5e08384d308c5125e0e88f74871b0a1c05682bb840e0ed43ef4287815a0a1c2b1849703be0aec2de81a10e2e0e3425fc63f0e3d0e368208d59071a377224bc0ad050e49cc2b1803f101e0ee49c784a520350c1e31f8306850f02b424b828703be081c15d881903da18dc48e863f299e13cc48b41dfa4e616c492c863d03bd0a1e24b85bd03420a1c0ccd27308aa115c2d8863d0a8e300476f90b503321792143c497057602b439c80ad044e0ee425f810b0e2e0a1ca6784f30f9e2ce436f863917d617845f342878e2e2d342a792730b7a06842d8863f009a153492586f526ba566414344bf89ea12fc4c948199ab2374423e8d6e8f9f52246eb47a1a12250bc17241998dea066492547178e2e372239ccd4f1c5e369224bc4970e711da60f68ddc8e7349cc01f880f015a0ee49c783492035125e2de81a1015a125c1ced27308aa115ca6b85b124b218f42a390b5048a4bf42f28bc905ca20641ce87ce892f00a425f84f50772264a1ced273103218fc2d885e30dea207215dc0ad057618f41038f690a3d0aee15d8497073a49cc2de81a1015a16c41a3871f0e721da2021c04300991da610383b91ed2517c5758ae9158a18dc3dd92cf09a21cfc571855d15dd1c7e2d88c0124e6113c0dc87690e42183c5eb854d048e19cc1a986f50f0e1a142f246338e3e2b521cec497057649cc1ce86170c7e18f415e86c5295a0864319439d892e0aec93985b10e7216c424b82bb24e602b436285e5093a1164202839d00120aaa1ced2730b620e7439cd25903bf151c40781df00990e7693985b1040e1b142f2849d0e72010c026839d1ed2244224bc497015a49cc15d803f101e4c54301845c892f02b493982bb007e203c10385bd034216c440b934b2a2606e4183907f092e)) (q (ReplayFast.packedGroup 6 0x113e3fd8fad07b638c212cc2591289104631c930c876b1974333870a87670d8404443b185663bda1c0c5b1056d0c961b6832486e734e40d340ad815a0dcc1c095a11e0d0e7605295811c010c2e334906906150d061a0839d0ea61d644e5439d93161d2c4c6438d889e31ba1c0c4c909763c121b9c4dd06e61314788425198c60e0448e825112a10e0612f82551211003e83a800e815b02b4acf8f0e85ef26244ba82f7138d0d8e1c0818283c7078c1b187590e8e27321b1c9c50e8627221a8c26f034a34121a0c9c7138a1d3c4c44305860a248219fc0e72b350cee121880a864b2e645c182fd17a10c36599801a860f44946824303860e2e8c5be830317150c260cc9510860f29e453482fd14c50c164868341121d0bee4bb89cb05ee262a137d49504de46ec4c542f99242571c48f42f59a4e307c57e42f386c6073216ec21d1a090ad60d282b485af23dc54488f2857b2d1416b8c170e7a2f0a15dc6a729810ad668282ab936a5252143c783247e1e1a121c24305f24cca121c959060a25a20f1c98913161cfc4c741c18fd207042b7856b137d054ea4e815309522f5a0d3cbd7048e184a0d2d5e512ce0bdc184895883330d8c1af861282b31d1483d8c130e862f02094c569025215bc3f14129950e15ac54240fb81f62cb41868b8705f22e7207dc36505e62cb2056d4b50761003e00785b1015a03ec0948159034a08d44b787ed023a1c14aba8fb50c7a066410387d5076a078c5768aef0e7a1cdc5688a6715d50696007812901f633a46738159056a03ec00781291e7a02b46d68faf03de08340ac87f10af63a741a387f882b303ec007812919ce3eac0ac81a5046a25bc5b281a71f6a1b6416e8fac834b003c09480fb034a03ec1068129001e3eac121825b8d723a72121c0fb041a003c0948ce70af6056431e8fab19d216c4243802908ae11547d68ef703bf42d42f94159825203ec0078faf02b2003c09480fb12de3ed479e80ad1b5a07bc6918ef7043632fa0acc0fb001e04a47d58159034b38c407d80ad001e04a46d68cd11e79056607d820d001e04a479e80ad1b5a3ebc0f7857b040e05641218e9c82b302b407d800f025215ec1068dad08a600a47d68ef7020e0dac25e91c2825316c493981590aaa1124094863d0a8e2f2485581a509ad04a60ac9273089616c4a488129046a0474382957503320bb40cc829306a2422419f4199867a0cec1609088825303ec05681590faa081c2d894910aaa49cc10681df1ad236f40cc8d5302520d1c8fc8a8b04762a9485d835f02a614aa0efc0fb015a05642d8949124e606641a381df0faa1e9470941df841a1f5410383b9055633446f6419981f6083405681590faa081c2d894910aaa49cc1a381991d02087416c8a951f06046412d4199a4e616c40ac9491068e03ec10680ad0faa081c0cc8c4704422a540ef82f505f60c0c54b8a93064a2a7a0efca3902321f5c1c28a96833349cc2d8815929220d1c07d820d015a1f5410381990cc219bc6848c830a6a145c16c8ac8833349cc2d8815929220d1c07d820d015a1f54103819902b216c4a4880fb015a1f5410383b903bd096e01f806b0e36021406180b3016a33940cd41df807e153c9e0938f1482066c599806b003506661dc94d70b624f04562924506062bb20acd273015a16c40ac863d0a8e2f248558199046a25bc91182872bb219d429381a7089e45ec2088c7f0b1a1c620ccc15924e60664407803f03bd066631e85b10a8e42ac939845308aa06640d2c29f053a2ca20acc159015a03ec3e841898db203d423241598312056407d896f1eaa3d2c6918ed9020a02ec61d415981f606246918158831303ec0c480ad0faa081c93981a51d020834121c3470575069607d818924e6114c7a681a528b2384a0d2c0fb031249cc7a5820d00523b6408384531e9a3d2c0148ed9097a23920c4c0fb034a49cc0c480fb041a02b43ea820704864d2c3628817123218fc28b82bd0fcd090e07d8158831303ec0c481a5815a1f543d290411c85062607d802902b341043e18fd681f703ec0ac85bd03421b0a0acc15901f6155400781a5031201ea0d2c15901f6155405685b104861fb430b81a5299a0f9a0d2c5b1046a55d428781a48487056407d8555015a003c12194cd284a36ca121c243079a509412d42ab85b22b1212dc57b01f61fc41a380ad001e05641038f791d460b640f587f2848715ec07d87f1068e02b410381590aaa003c0488ea11ed20b643f9415981f615542de81a10b6249cc22481590c7a0a1c60085390d91056607d855502b201ec121896f1a4618dc9b08edd0d2e0fb2121c15901f616c4a4892730aaa02b41a3825b1b26358c6c582d901be090c6bb425b82b201ec93985b101f652441a380ad040e15547b495210122096c4864159815a03ec0ac82ab0b621fb430b855520824d846e842ab81f602b40ac92730b6252442aa8347208236946e88d6f05b2037c6c182438232081607e88ea834b07ac2d14159815a081c0f5851e81f716f40d0800f01f6069411a81591e7e081403d81a7055508164b788c71e9105660d2896f046a16f40d0927302b2069c1434159834a348c07d896f02b23d7c8878eda834b03ec2de81a1001e16c40d28f3f196e3cbc121863d29123d042b181b9079239fc22790b505b2179410286790dea3d22121c00f01f6) (q (ReplayFast.packedGroup 6 0x5440a5839d1206554c3a7811d0dfa238c48285c12a1203dc740474f841a0dac47f91e106bf02f44644151a54e044c005807325e61c445858151054e080c11b831b19da095a0a8c151155e4a141af4541837601e402680270a823804a868e132812083426194dc8a83009c960839d09a30f6c85b435f86be095a138d10b076101361388027009a37145378e48809b1344138802700f206ec277874f1aa654bc7098119281208343ac8ded28ca38c402694fd1c8d01360cb85470a824e540268449103515066358c6925f2313c1ff8541074d1d3e03c827103761d3ca04875928b211f623e8d688eb30464277844d25f651cc3a9c6f70f2d1d3e5378d8f0e8b08eca9544d184e206ec013874507b613423a2d2d51c8513463ee84d084e307f403cc079037609c459b8fd884e306ec59b82708dd70fa402c812e84e3009c03c81bb1c8a0f6c13886eb1e1509c60dd807904e21ce622083e9089e0832138cf51004e39141388cd11b8109c67a880271c8a495c7f6827126361cc68208fe684e3442c7d840798e6209c403c80270c2738fc5378dba84e306ec2208271096e118422f80f50dc64fc410644d1a5aa36fa138c02700f209c46a9952f1c2509c60dd80792a1a51646c7407984e201e4268458b8c56187c7eb931b1fb51346aab931b1fb6103c25ec61f134501e613880270376162c3098079041a1ce425e862b0c3e390c98d8e46897b380425e822f09a11ce603c820d045e4b5439c931b07b6092c37590fb1e191ce61ed86eb1e1101e639c80791c011ce622083db00f24634786931b2ab1184e3098e1329d6390c98d8e470c3e1d3a309c58b0c264c6ca868ed928aa3d4a309c58b0712016c39c862b09ea12dc608458b8e8a184c1d68c8727aa4a742c546138c2618ac39cd50d00f5113e25b805884e3009c0dd82711c7e442c7d54271804e06ec39c844f1c6209c437583b084e311043a983e9041a1b8c138845e8ea7543479e47398376009c39c910b251638023a7c1f71c251ce60dd80270e721d161f48d1304191ce6885950d1c25101e202840701e11cc6a2e81ba8917122c8c6471f80b6246238bc0bf0d7702f46c24393807e4d0c028839322cd122e6d3848b181110ae94c842a8d3707c4134469784fa3d2a33ed2ff183119c628383a68ccb08a494b462382064e4226ec5c111c106ee26e81bb0cca13740dd92d50c45199680380271c5e395a31ec23b231d13e627c93528c4718c4013930d1ca9184e02d956489f354e478d44dd837613740138e5707a213e45388dd289f30f2c7e1931b2702403226ec1bb0c2613e401384dd0c46289431893b91cb1188e5128169023218c472d8e1709de5024048822b0b520f9c2e586d908fe51cc1e38df1227a441a309c1bb0c26009c0dd932d144a392a26ec3cb09b9184e7fa80271b56395a27cc02709f2184c72b86231ba6009478e881f1ba5188e98d83ad0c4633647b14623a4ae4032309c0270376184c30eca251c09184e0dd84f9004e184c318867c8c27289498d861d1cb113e601381bb07963f0c26eca251c69134627a821f16810c9600e83ad0fa506ee0dd80271c823f841928a6f1b790c961928e411fc608fc30f863c864b390498d8a1f1f5906ee7f092d51fbd02b639a800f03ba06ec26e8fe31e0e18941b880ad09a202441c28697001e3f8c7568091047a0b6434d40ad9e0e02b427c8fd5064a041454081112976118226ec6710e6a077430984dd0c721992309c6710376077439a800f09f2188c26e87350c720c9411a92250c251a6e5cc941f16b9188e26e86228ce306ec0ee800f29563c7a309cff728ea37520ddc1dd0e6a003c3ce869b0c26134410683850c0219c4226811324824c0c24081bb0d763d4a338c7350c02083400786710e3e06ee38a81ba8ce31cd400786710e3e1c5438b471f81be3aca268c73509a106ee39a862517a61cc4919943103751c5e3128bd28c271e7434d81dd0e6a13e400787170e2a132438f83710c251c7e3128717801e3e8c7ed469b8f3a077400781d91e19199627d866506491a5e089810314e919e6a18872b0d9e0f22268c4fb0cc9104623b85ec864b0e143008bc083bb10440ee800f1fc641d492b8f4c83bb077401483250822003c691863901224e0c76281190f010c960ee80290822003c1928fe31d5a348c048907524e23d32192c411001e348c04894ab1fee3b1426886df0202110c23141bba1520a4c19281bb0bc9104620881d98c4a076233ad4bb088a3aaa208c1dd001e1e74691820d0052569c75941dd8822077469190751e9a02440078fe30c7f063c5e341dd882218fc3128715047a1cd40078d23041a0db433a943503ba2f4a33acb7725ea2d7231fc411001e391c1ed863f03fa1f746e1463f801e3f6c69187db04191046007879d2706104231ec24b12a110462088e588c27305497a8bc08c23092c52e45f39fee1ae476245a39a0e1f1a2bacb3f167515ae0ff9275243105663a281590ad61d6c3a48c268ad705643a28bd30e822f3a2b4c6272a890966879907684af2ae412b8c4904b1095e4c4825712a1153e1e3844b08924f1c2f2426584ca0f2229bc4cf1eed0f1622483c4836f3da40db452b8d36531a293caab001d031629b80c48a43148442644d7808a3e6a262ccd31efd12fe10f8b88892f132c87a4491a6963e6222ed5a306e5) (ReplayFast.packedGroup 6 0x7a212dce5d2082386a0f4c6992621072600e80550392003c4b58f8b049607a433a83cb1d3e53f47ba41e983ba0f2c71086b91bd5077611d81dc8393001c30b81c907d207a41f3805483930154003861701aa0f2c70881f71c7104362a5878e81ab0154a4b800681434ee47284055803a0154050820d0ee6009a050c055005249b40138e87001e464407a844e81031d6c98a4055803a001c02a800f12d641d47c58071041a17840408649081e134410e80a10dbe269a050cff106963ad2040c0d509a10156003861700aa02047ec80a107d20432050c0071fb2185c163820c8103020408b91908103015439a820d0e1a1b7c90a405580aa0fa410680811fba3fbc386840f0d72075c0858eb4810301541f4820d0392252c00386170c86096c7ec8d0319fe3f6c71f8fab0456169c11f802d18ba14fc2e485192a6a172c6d3808117021b041fd87a70141096e0e4894b07d2083421187391fc213a419a825a8847001c30b83e91216083202ac0070c2e108c00381c9003a01541d2c039075a47fc2bf83a480ab001c0e4864300aa3fb492b8f5080ab001c0e486432a1a0152211cfef03ee3d520e4c1c907d208342118fd91fae15ae10e929088470fa410691910216108a0e4c389081e15ac0e487308ad701ec96a8f508a8308ec186c24b03bb103c4a440559e7a384c8468f52800f07f402a80070c724732003c1fd00aa0c34312800703ba49b4007824b047a103c5b844f38a2e15ca186c007001e01540ee926d003a07f44b58f8b061a3f6a1bccd1724aa41b4683937685631b747ba41f9843208ac114940b1c1d001e003933100a9001e02a81fd03f23f640138e4505620fa408b8f51031e08ec20784cd20823f9c1bc90b126363ec4016910b03ea3f847589595000d0de602a8fd9099a009c722873517fe29ec5b884f30ad6092c98d8f951f62023492142b183fa07e47ec80550e6a0834386836d02121b7c20784cd14fa300c0bf8bba81af00b406b800683f3015431781fd239904360fb8f4a80ab07f4086854124da07e402a8e53099607d44b58df880ab150408681f903fa0ac401c801d24da0de4007896b20ea092c3a983ad190e47fc9ea934f16664a7402a437983fa0f446d5945b20050ac61e58dab1f7d07e60fe801d021a150493684e903f216f4007896b20ea1dcc0d0840f0b061d6415883791c9a410470a47598b0625ac2a081fd021a49b41e5880686f30de431385ce8b0707e4007854124da04342de81a103fa160c158824b0ea736ac11d89510c4e1ec22c1c1f9001e07f4086840f07a20f2c4d1862706ef1b2c7de41f98a8213a400e858306ee479401c83ad23fe0e9415d81f886ef0ddc0fe840f0a8249b4274833503fa04343a983cb1c651d4e1bc84cb0c6207d46fa458386ee07f42a084e9021a49b42c187458c6e18c472e4583881e0de4727854ba5aa39321bbc54109d200742a591e500720aec2c1874483f30ddc0fc4745821a07f42078dab134618dc3188ffa8a9704340fe854124da103c1e589a30c62152c7dd46978c4e18dc72f45cf9bee1ae471642b180720aec27482b08b1743e4728454b879636ac71c437989962ffa1bac37906ea0ab2086c541021a41d400e877312d6003c0fe926d061a13462688fda861b103c106824b0d7237b44cb8eb281ab1ae406a417b874614cc18640d581aa3a02086c10d1fde05ec1f4950d1ea905ee0fe8fdd1fde08343868ccb03fa3f74085840f03ad04362a084e903fa49b40bd83e9022e0dec086854b1f9e3f622a5c1fd081e23c42a5856b81fe3ac22a5c0ff1bda1d14740417b8a8213a40fe801d041a103c0bd8fd90a9615ac2c5894b23fe1a5c9e68b8c8ad707f49368e3f066a3eac75583d7005a023c07e90f725da026404e841917ba02e413d86970e3216342b5454baaae3f620bdc4e9003a05ec8f28039057625ac2a58583875a47fc0fc93d506ef1c941bb85830f19152e106842384b608ac37186b90ad23aba12dc6b91d6105ee0fe840f09d20cd475c820d02f61b6412d84e9066a49b435c8eb11bda16bc75990f71a1611920bdc20d04b60834274926d08461ae475881d70b5e05ec8ac8eb28847083435c8eb11bda1b8c60194c5144d0cd608584530266173c54642b1875a321c9ea8423084215142a590ff05620cd23a7c44308c90436099810d030d173e05884ac8ad318ac2e741a7a396069a2a0c04d001e25ac8c8801d03fa15043a7875b0ea615a43ac4753881e1d4a3adc0390496406c9a1816f03aa01823accb371fed1d4e07a87530c4e268a3a9c4cb19124874762474f809a003c2a081fd12d61d3c31391cc8e9f19d41e58c891d4d19d61e58fbc8a8301340079191022e083407a81fd20ea25ac227c44f09a252ec8f386b91d59134692b8f4a889f3f8c7ed8675089d11f61ed93d8873b1dc41b9420f87b648220ddc113089a4bec3a9847e80f3352c0928d48809b013459b81ba809b06ec0268079004e39147858151824e134203cc1bb004e0134722807903fa37040a88bdb1d61054602680791fde11342168758809b009c03c81bb009a15041078d531c0202ec0a8814b073a37b446480f70eb604744714151a54e00840a8420f809a15040dd820f1e1e4a7c6e2420f809a009c2a0807903761d3ca048021254e052c1ce820f08fa574c3adc20d23c20dac47f474f804e)))) (q (q (ReplayFast.packedGroup 6 0xa46c38da91b9a041c34341fb87be003c03593831ae607ec10282e3a8fa361a102cda91ae60b6408c914505c608120fdd38307be003c0358da90ffa37320d8c21d0b5644ea035c06b03621afc1e583df001e4e0c0fd8d231ef907ee1ef800f023249041e593831e8e07ac67d85bd0342089c96c85171f962d9c7e98639261a579c22787271f8906c603581b107960f7c00793830f223ef20d8c06b03624e0c03583cb07be003c5388e3a83630f2c1ef800f1a4600a49c18fbd1efa1ae4753406b83621954035938307be003c83a8a6f017e38b48438e1c8103111c1e485b30dd204642718e8f0aa24424375406ba70606c42de81a107be003c03580811a4650240fd861707ce0f3478f93e91ec907eea04811d046a1c143f685ed15b616cc34883e50a6902060d8806b0e0a535c9c185bd03420f7c00782350d2612d427083ed221a4ef430b90170cfa17b2035c9ed06064e0c0d8806b01020c1c1ef800f03f614ac1f641fb805204648fd914526860b8c14a8cd5050a06942f081fa810301ac181938307be003c9a58081060e07ac11393af04da0db47964081a2823b8a035d383036216f40d083df001e01ac0408f39012207ac10d92d90a2e0f342878fa10c920eea040c3df0b7a06840d8806b060600fc9c1800f01020f9c1e68f1f1eca07ac9d7406b801e01ac32486d4860741d40d893830c2e18e42de81a107be003c1818f391a0a07ac10d806b25b2024428783cd07750c0e0d893830c2e18e42de81a107be003c18183cd07c214e47b8879d04fa4d2c796863782061de229cc03f001e01ac0408f1f020602ec0b6c36b02d90c0e9c1863907be003c1818f71097307ac1138ac6860706c430b8637007e16f40d083df001e01ac1dd850f01020c0c1f28f69295e01ea1f2c03f29ae14e41ff8674810300a408c808087771be491e83c729660f9425a80750f7a11fa035c6f929ae123467c927f0b6601ac2f6867d0d2214d2035c03f29ae01ac98a901b268632cc9698403052a12220d8c1b1077612e49c18f8b00420f7c007821b0d2d1b2e92b8e1489730eec0d8938307be003c25c90750d2d12e611384b91c5a0954986469794e2387225cd371044e38b21ddc1b107be003c25c93830776348c78b80bb2282097c02945f383a23b8a0d8c3df001e17cc0d893830d9608d487c83df001e18e46d586971cce1d3458b41b18be60f7c007938303621b2e72887390fb906c61ef800f0d961f7c0d8474d87be003c287852914e253fc70e45f387be003c9c184b90be60eec78b823522820f7c00786170c6e18e47fe90050df62c5c1c7850f29fe3d721ddc5f309724e0c87c83df001e1b2c1dd83cd07c208d43b5947503ea118449880f502861d322f9cd2309730f7c00784b9270617cc78b8cf51f2517ce87c84b927061b2c1ef800f07c207441dd80591de512e69c184b907be003c7c9934b005217ccad38ebc897300fc1ef800f269600a402883a72036106409084b90ee51f7e08484968faf0f441e68d568fa735c49e88dca8fa30c8c6bb47cf84fa040c04f478185b246ac001821480f301e46c08d6d0246355a2e3c5c71b4235fc07c8d6a8b8f173c2e38d788def1b7411693b28ddb35d49388d9a8d0f125c6e644ef8dd2050c79887b5251a0222040c00f0df213bc0408e8e86fb02fca3f41a7834e1bdc3768780834f120c3c2878b059a31520a9c31307fe111c27791090e4244c467881530dee069a0a9c3ff22361c848ac878506fa1a1c8e581528f8710842a3914686071be43e1811306051f0e37c92b509050c0ea6b83e5096a11eca6c854f06051ef62f68233060701ac38e4081810e32cc1a3824901020aa41818b6707711eee95b80c28f731c84321860e8f63003c0134795889a044c953879508fd1e9ea3e8ece8f3b0f3c1e690108f2f03d495847838232437468784e3088e44242cd8731051d1e0633991cb0fdd1de605f809e8ee74cec762477185b23aea3b5c1d11e3d1c7601f901b018602d438e80b28eb7395496e8e168eb3522472b4753879638cc2a384d900951ce61e883cf1ca1012e0608439083220440254731891a16dc08c8d0f09c64374627859b08420c4a375c421189d1b561dc80ee8da7034446846c1823646e234ecda91b32040c13e84d9017a280c23a89d48c0f181c1d3467d807e14e42108675aa9e4e3a316c2a72a590ae601f901b262a4d0c659813f01ca0ae22e7c107020224c22e6c3490b9701441d34583a0c2109c22a80ec8ae70f7c30b862d0099152e0a1901a8a7f02446e9951f1ad90296191809080f3029403c43fb8da60fea132c2e50da6099225cc3cd0972515a268cdf7001e37d2227ce3b001e38e2211ce09001e382a1fdc6d507910ef6019869d0cfa01821d2c6e30a3611941df85cc866b1cd4321804c84b7391c0fcd2571c2507a695286e0806f0aa401b41c980b640e20cdc5d50791001e0fe8006821b08f472f40d587fe11ea050cbe308962ab2040c28d28460a14160865b16d5015600d866d0335001e050926d003a01540038617004e003c8c8808121d90286003861700aa0354007930d0142001c30b805501aa003c4b5801d1f164c3430b93b90b9d03560e4801d000e0e9406a810d03d2001c02a80d50c2e07e426586eb07760f9a0fcc3e90c2e0f9c1de8a7f25aa38a20f4c05501aa001c30b825b03f2) (q (ReplayFast.packedGroup 6 0x6840fd804b09b20f2cad681a100960f2c0aa832f27060f7c0a9800f03d21ecc19241a1865e4e0c0e883df02a616f402581a1000e108a197c32f07970f7c025800702a616f49c181d1084613640fd83cb089e0eb401c8c8f07450ace16c8b9283f74e0c0fd83df02a6003c02581d11cbe0f2c7e58e87232203d41f384971ff907ee9c183df079e0fac8208e8707be012c00381fa83430f7c025800702a616f40d0800f195a0acc00e919103d20ae42c743eb865e0f3a1f3c3df0096001c0a9800f003a4b04357871c865f0f7c025800702a6003c19743cfa7060f7c0258153000e07442de937308450dde8b28f2e865f1abc960858e864b0f2c1ef8153001e0dda0fdc153001e17cc7ae41d1a6fe012c1f382b303a20eb403b815307be003c125920483a34c341f3862707be054c0078e2f1e49054e0a9804b07be009c00383cb03a20cbc7048e3903f64c6c34483cf0c4e0c94097940927ee393a192c15300960f7c013832f000e0f2c71c81fb26361a2431391651c1107ee0a9804b07be009c19780071c124dcc36341d1864a054c1ef8027065e1a040fd83eb03a2393a1f5c04b003a0c4410c818f00960f7c0138153079638e426c92872086106464386c683f7054c0fd812e865f4dfc192c15300960f7c01380071c120acc7178f2326364e0c79441fb8206054c1ef80bd013e09f49bf868082a7012c1ef84cb09a6001c2b984f903f614e41c8832502a60fac9e18e0282a7012c702959102a64efa0fdc4f90a56132c2b983df0096001c269853907224c6c19281fb2b220fac70541fb865e0faca0481fa865f012c192832e8a7313e402584cb0ae60f7c00382b3004e0f2c1f58e348a57132c2b983df0096001c26984f90a720fac26584d307be012c003857309f214ac29c802702a60f2c9df95908a73012c159832526c23812295d53700950fb622683ec89f3132c2b9930c89a7132c2b993610a560f7c0258007004e14e496a8e5509f23954a0484d3012114e61ef804b000e1872295c57326c215cc29581f700f514ae1ef80270c521d6a1d2c22d02120e92265c4cb07be009ca8c932d07be012c0038a251c05145636d954089970f9c26583df004e28943189141091a169402582b3043e4c6c82f8e0689a718c431e44d1a8fa37a2265c3e707be51b401386312282289470544c7a2ca3de21f6c11308fd0f9e02583df000d0f9607e821287c7092caa243e1a4ae3cfa1e8cda50a2a362a1e6cb3322cd0bae91b9274840b141c1e4410d847604320d3c21d05b22c7a035cf69040e2472025c2eb034e08141e8804b00d650946ec43bb8a8e45ec5fb8426834f0bac0d3430783ee36620d3c04b00d6069c1dd8d84834f08141e8806b060e069c0258dd307be4e0c6ef833507c63782183c3cd009601ac183839f266237821e6c04b270601ac6ef83df079a374c0d383351bc2576c10243cd80d6012c9c18ddf189a1e0c18343bba6fe0812183c205144a01ac0258dcb1b560812175ca25040b01ac1ef8027009608143eb945b1ab50816035804b07be009c6ad863105d6355424685a5040a53cc6a6420580d60f7c013804b05d6355461593831aba502401087831a964a9c10242eb80d60f7c013804b265a356a0b4c01120c21522025ca710095054e26984c71c95012e02583df00d6054c0139383077605a41758335077203449d1832e85d701ac1ef802702a605a427d80d10d3e0cba0b4c307270601ac1ef802702a6012c1dd81690c6206e48a08dfb0042502405f92a705d650e436943bb8c624504705430780d60f7c013804b0c620f341dd90f9060d0eee03583df004e012c31893830b16054c1dd43cd879643e471943bba1f21d4c701404b80d60f7c013938302a6108c02593791cad012e1ef938300d6009c0a984230182136402580d12282236c31c84e11cc9012e1ef80271cc60f2c22784231c9e134c1ef802721f2012c2a3874482a701ac1f083df004e054c59b91dd1ca9054e9c1806b07be009c0a983bb07c20f9419a81690c620f9c1e68e171cb65024163809087cb2cdc72c43e18776054c27184470c6204648e743bba70601ac1ef80270796054c318858b077638cc183840f224a394c32189a2860f0c1c72643bba65a054a183c3b92442144c0f88023233615c20a9c06b07be009c0a98b371cad069e1ef86170c7201320a9c06b07be4e0c183878f004e0f2c2278e6318ea333422381530e6210b48928e6482a7138c63a83df199a185c31c8e6502a644c4189872122b610840d3430787be009c73183070eb20f7c013911b26623992183c3df004e398c1e5844f09a21d6422190f907be009c63a8ccd0c2e18e43a28e650a8e1c8427492a90f86132c35695bf08bd0c0e10f8b2485c744a46b14205a8fa35220fdd165012101ae0fd95c5270601ac1ef800f1ae60814171938307be003c03581fb287e2cdc6ea4205a70601ac1ef800f1b9a03fc34341fba7060f7c007806b03f635746d48205060635cc226811324823664240827d049608ec4a04303a7060f7c007806b1b5207ec6ae80fd04763e72102d38307be003c0358da91b9a042434341fb87be003c035938303f60814ae28d72840b4e0c03583df001e07ec69182e283f70f7c007806b270607ec0148d87040a4c0c226811304660f2424085db2a02034434e4205a70601ac1ef800f03f6) (ReplayFast.packedGroup 6 0x364c6b1874d89be01d42464745840e0e243a281ed23791d1687292d51b2d1afe1158f808a3f081c35f851e86ef17bc00e953702ea1d1496080b706ee423460481231d450dde92b8621211a0dda3a2d25728fa4b0429c4739817a1f3a398ca6f089d1b56a3e85528b3716ac3c0453381824542245c64d0191120627593fc882307bc8ed43c189be294a05bd59327ae0eac29993a7016d0eb610d918a868b02042f7840f049608f44a441379e7e442c7ab410f9b8e442c6d740818102043c09b83c0864b08f45ac417b89be465c2cd8a52826f04dc1d490eb027203440bd8d4b1c1a02fc3128a1b0c96382494d8dfb28120eb46fe417b826e0ea48758139064a05eca0484810c964c1c11992410a5210420bdc23f0bde19e41a2848b0c9633442f78d891b02189438a817a89171b54312861f1e550c9687584df20ce4c1c30b8324890312048728d84890343946c48d79075b018ca854345a1ca35da09bc3450bde0f2c11f83ad003a04dc314848b0c8605d4106926f1262044c22692410902108c125827d168d04de00e83ad079608fc2f7848d190e4f542d284210a8a04dc21194090496083410e8b2316c608cc9f19084826f0f2c11f8c970d0e17bc81686430a5e092c5b1869502ea04dc5a343ad875a0d12375ca6f092d0f0637583c11bfe1cc49d38e05083a1ce46a580d1017e285ca28958a8e730f046ff8731274e3814960893123220474ad38dfc8e630ebc96d8d4a8e3b465c529868d049b421412646eb87821bac9d3871d07821bac9d39191244a4b0407a821912621cc49ce83f88e63185c3258731289202e48df47318e620a6477f929b1dad1cc678e953b1db91bae1d786eb1efe1c7687287059af6442c6c046eb875e185c327864b064b1b54010940924364a9c07a8931011e4b8c6c28d891af21b7419246d5a1ca1b4e6bb91b31b090f061d8908d07950d161e590e5092d05ee1258b76826f09f4106410f810205ec08781370c964c5a09bc5ef023204dc12d921b068a0f04369929b2af51b4e70b94651c210f066a6929b1ab50d1687285ef023204dc8fd821904b6486c1e083452af91b1e8858db48783364c8858d8c868b0f742d392170db22d841e0410f868a445c8fd800b04321b1c691820d047a043c1f285708d8f046490d82bb23f608640d385a7242e146c36c85c9267a437430b804c868b29bc08c834524820f3a1a2c3450cf9122e1ee848a868b169c1ee811923f6486c1a28219089e146c36c83c1267a10fc93484ca868b04648fd921b0432485c22743258c3e4272126c325095904de12d84471efe45a4325824d026d096e1d49114849b13b4a38824d068a061a025c04b04b51b0602587be8d7f012c3ea46ad809647e234fc04b2a8d1a760258c3e8d37012c7f6469780963102106c04b04191a260258f0c8d0f012c64c468180963f9a33ec04b1b8119d60258f508c87012c785463d80963f6231cc04b1fa918c60258fe48c53012c7834627809636f230ec04b1fc5184e0258dc28be7012c7ed458f80963aba2c5c04b1e1d15ce0258f048ae3012c6f6455380963ac22a4c04b1d6514e60258e808a57012c6b4451d809636fa27cc04b1e1113ce0258dac89b3012c7da44d3809636ea265c04b1b89125e0258d7c889f012c6c7442380963b621f5c04b1e950f9e0258f5287bf012c72343cb809638021aec04b1c810cbe0258e428577012c70942b5809638fa12cc04b18d107ee0258e30837b012c6a941a7809639120c2c04b1c9105ee5af80068103069c040817b1c0606146bf8f131c32380a0c2cf13241e3ea477c417b8102069c0bd81851c9a29bc6e44185881e0f2c05f81f111ae0964489417b8102069c2f7803902f639348468fb882f7069c2f780390102103c0fc8e33047e054e12589488103069c040815302f6381c5378d8282f7054c0bd91dd1a9505ee70c817a82a74b044988fa902a63bf4703829927963c6a0a9cfa902a641d431081d106b9054e7d492250432054c8468f811c11054e7c08efe8103069c08c921b03fa081c8fd821909da17bc0c2807b02a64c5c30b8045198606f404081fb0bc219e4241824b021a51bc484851d1ed21da20decdd919a239720c2c119243607f410391fb222e002427685ef02a64c5c15d8045037a020432a832f03f6178433c9471090611241a3841328de197434a82b519aa154c1d38bcb069206120dec6210432330c0de935f12321a6428b87a51b2d07e631081d18a7a07420d3c04b034e184c02581a7000e3c120d3c1f900963c2470081a71c3235f20d3c04b1e12380411f85ef003a495c76c9409041a0f7c1199407126249bc783848d04962cc40d343df80963c2c0318f8083f3012c0fe81f91c8643946df41f9809604640fe81f900424904036823d04320f7c6a986210d350f7e1ee90c7009607f48598dc083f3012c1ef81f8879f012c1e743df809607f43ea87a5009607f41e7d2571b1d0f2e2078dc9079641d48398d9f1b950f2e6e48621040e3d846c88af7236613cc6e586a90c9a373a0bdcd8302f6361483a8655079505ee3108f81236608648398d768073007401c83ab12d605ea1e5cd4b0fa235e2197c44d09ae51ca192c24d095507ee326931683a30f54a7841a183fa445c0108d9682a707f427683b707e504de26f844727f212ac09b87e122921b0463d91008097))) (q (ReplayFast.packedGroup 6 0x34405e844d063e0f242db87b30ed605446e8476b8a262372398c6070ed651f416d852b0226486ca8687308c0f464407a9225043227fc0028001205d1386088822f14b10a3e270828f25f5147e0f6851713e500e626f8038863f1234089831f0a3e137c3c0451fa436147a18fc11301a2111ca04851f09be465c1e0831f0dfa1a343589085143212ac30383b6880f0ea41dd917b0082101cab785828f67211c65595008f4b00d453786128f3b51f42a4477394de19f23b5c2db0cf917ee39c85388b1f0ea449a4553881e57521f8cfa31ba50eb626f848d07564f5c2fd83f0848319147bf423f8c8e13da01cc3af23d900d601a807700720d120a9d257084502de2d78ee6806b01dc01a80390ee61daa01cc45b081e09042f7807702a500d62f78077047e00e43b5845b009602dc0109409025e0dac1d681ff0496154c8c883af00ca2514a2480352049154e1b5947d0646154a1d6ca6f00721dac22d8077016e19f42c78d7128aa1e3c6e94039847e00e42f780770ed6116c02580b728120eb43ce820d25820ebc9d3824b0296024409388fc8f3b01dc3b5845b075a29bc05b9409004251f49538d648ed708fc01c85ef00ee103c05e876a813f156c04f479181a24dd23c7c4df2812044c3c0c1bb02f51dce83a80b68ed7252432988d68ecf04140694653aa62093c15190cc8c23193cab6459f8ca60fd229fc40f26e90f7622a8457278e4bf21e7c27d0ef10c0620788d685c7237c46a83ef11b5094e26795b0842f084410b830108cd027e08280bd099e550404f86db0dc6053c29b420184023412052c111041900e6537853f20ea0f3c1ee845b00ee17bc01c84b704960294207824103b22db492b84f11b3502968c880f524220f7201cc53f1a460b8c01c80a51b2500e62f78077049614fc1e78d2305c602441ee845b007225ac207823f04a60ebc5b1425384a63a1475086811d810f3e5378007079e14fe171815500ee0d14308853f0ece486c07a92110b3d1d9e03b8155068a4a4c29f861100ee05541a282e31ba63d8c6a18ec302165104039453f80ee05541a285a7289a184403b8155068a0b8c3b3802127ea4624872853e8ecf184417190e52536364a308c07702aa0d14171801d232225ac88280f50c221bb60978675a42219d201cc139007119d635c8ec28c23464407a92110b5e02422cfd0e51ba50f760aa807706890c361d7944885c7055403b85ef061a0d1422d82e307ba139c9f688f9026641d43088d2326ce192c11f824b0b3e19d420786ed099a2db233acf691211167e6828ef1099a2aa21eec2e3061a43941e7c3dd041a167c1e743dd80ee05541a290e5047e116c18685ef081e0424129852b0216296a171c07702aa0d1422d830d0ece04cc87282e31ae21f4c3b481f5025e13341bd8de085c70f742d3929b0cea4fd417146758cea16bc6b247698d7235c23b3c30d21ca19f4186807702aa0d14872929b089e1d9c106822f047e116c2f7840f0607092c181476780ee05542d783448eb70424971413389ce04cc229810b279e2cf2186c0770bde07f411f830c877b0c9c1de41a38212068a035c04700d51d66007833486f3007c1bc475387a64b221c0c64107011d161e38ede8dab255400746d1a0aa003a35fd411001d1aee8e8800e8d3f40c400746418c82003a290c52120991a3e0aa86d08d0318845ab467587ba465215ec4cd0579194ea5c83f28c4742d482646118c9a23e22cdc229238d0a367b487a4821b044c0aa820d051a0d4c081827d06d604345304353822608341468622816f0d1405b859a82d70d4c0b5459b82aa17bc268c0d1017a092c268428d851a1a3c34a950089a308f446744c7817a188a05bc04b0bde02dc1d7919125824e9c08e84c70c960fe412584eb2186180411f8944898f05540a584c709a24e9448044d182462402263c3ad28aa02421d6c61f047e463a05bc01d0bde092c11e90b3016e501c10c83ad041a05d48c58674875b0dac191c11302aa02f408189d3128a0436a81959a816f02dc10681750cea1a7c8c540b7843a0c8c1ee859b0a71012e0258015802a50240aa85ef016e38a41d68d590182134472e823301a2092c08684c689a3005405b94091c520dde30f9164816f00541bb80b720ea502401084d10a66356a268c5a720be0864a03822b09a102de01085ef244a41d405b82190c423e040e88e3886ef0cbc1bb81a72482044ca3e857086ef502435f820c802b00541bb86110226490487290b31bb118468728d6f0b1f048c6044377802a502401085ef06ee044ca0392410432092c0aa80d1047e43947c086bb025e040c4e94377a81205542f783770466034411f90e52b8202f412584c7843a27d21bbd409047e4394ae086112b850056a0480210bde005491292c120ea02dc10c83772a46187c84684c686ef42347c0947d1d4900561bb80152482044ca3e858e802b5024106823f0bde1a0400a918e8c2318848c74377a0ea17bc3298621047e502410685ef02060ddc089861086ef1afc36a404b86ee012c3a2807b27d235623a2c04b040e1d140f6815501a21f223a2c04b1a9a03047b480528097012c1d6d2c10ecd012e00e85ef009602dc92b81f91c21012e2f7804a86ef0ddc3a283ad00f51d160aa851f040e17bc3a2823f03da034412580bd13d51d163a283dd047e439403f81270246) (q (ReplayFast.packedGroup 6 0x48c293816302ae183c0b386d1046a0dcc300909714d9059e34585030a69055e24c815682c7003c0a8d191248203442d886412616179411a9261095e18045364123801e464432085b112de4e6c2728721095e0edc30781ad0f1a153437a86b705220e0205cc0250b620f2432080410172048c093811f046a25bc36884f70e8a15e435f41278b6210041e44123804a003c05c947901a216c41e4864102a2103c09184f70e8a0c8c35f85810f361c62091c0250172003ca3c80d102a225bc0918025001e02e4a3c8041024d048e01280b9001e51e406881510b620f2421f812282a316c400783c90c8211240a88745064610940b1859108de17f435f41638c8216c42f285790d3d02e601285b1079219040208167081e02e408f823512de1b44912930b09ee149c3a2835f01a2058a05cc167081e01dc020814b004a16c41e486412482464436280d1040e1b442f28235093a116465480b9024f0b6c2e340b9824e1dd4a1e80b882cf00942d883c90802009425180d10b62054429384ad0b22059c1db86be895b16c432087ed02a2180403b83c90896117492087450bca140c29a869112fd128e2d883c92322100623686ba82af128c38c40b982ae274405c8a3287db16c43208c01213e178c85a8373280506b62d886410c1e17943c587850af20b344014129835a0f22093ca3502522c12091c0770082052c2078a350246049c8978eb686bf31c43e2930886470ea4a6941678c8216c41e485910e8a11bc0b1d27d0d7d01fe03f8c7082a3003c36486f909d6034e23f8483143a1004209407f8e5e1d141508d288083034c06880bd060201fc06980250f4a1d3403f80d300820b6c01a8db6808301fc069802501a202f43d281132482524403a84eb02a20ea402082db00ee092c01a8dd50476058c0938aaf13cd054601a82db1b32378c4028dda81a701fc96080770a8101fe0a880250b620f24226843f0ac6059c01280d300fe371ca7d92b080ff130c093807e81a700948c8922501ea08cc06987391ead059e083912e80ff0f6c320807f092608e43898e2282a300942d883c902a20344226853e82a300942d8800f079211342b18fa9014602443b38780804b0d7c0b380250646054401a8077023e464405e80d1095a0dac08183ed13b20e145ec84e513a2278409184cf1d7912b601a8f9322423a621f6c16d006a373494f8ff686bf0d7c1b58167004a02f42078301067e25fa1afc02502a200d43818167004a00d40a88f93099e0c8c8c880f51f523df405e87672596343404881210402114c25688db2932267a0b3c02502a20d7c1f6871106d602f453780351ae6048c07c81668e2300d4381c2db1b510fb61af8323004a0544226811307da0f040bd80bd01a2160c1b5870302062762381c4df0eca0c7c2554583806a29bc6d443ed86be00941918077017a0344381836b0206044c4ec838501ce2604275858307da27844ef943d085e2792381c03506be054405e8025145e36a21afc151006a4b043d3807706460094960835f1efe05449d383af0ca21c4422383c90b4a1c0c1b59225043200d43b7812311fe433c3e1c0bd11a51dbe82f8eca8e232f643b793f886bf054401292c10e060dac01a807702961a6c47f833f06bd1c0e01a947d1d311bf605e824c8ca705b404841dd8756484a012c025017a0c04012815100ee194c0ee431b84762522188c10501ee3af2126c40f13b90096191811d02a2009422384df0782465c37e870304990096012811d2322034401a8151017a01dc0b2c14b0d362322012c32302a21f0c1918481023a01dc0128ca3155e53dc388831b00160c42012c03502a25024191811d232202f4240802506e203440b240259ee200946f1416580ee092c11d89fa82c701dc1258035047627ec1b882db1bc502e605c816502c51f0e2408115089a1c7626f871c8f7f08ec47e469b8246049c762432382a200d419185f30d36148e0b6820c864700d40a88523041a1efc1b287cf0a9201dc12583228f7f00d40a887bf041a1f0c2f9816d820e133c05e816c8f871efc106803502a21f0c2a487cf81f21f26091836b017a059a3e1c11302a21efc106836b00ee02f408189d90ca60c8e11d83228f7f148c34dc03502a217cc34d91210a911a6e01a81510be608ec03b824b022204144744523806a054434d8035281254341f344af870a039c5ec86470e4213949a684b1095e1014a7385228f7b18ac31a8de08f67136c2678dce8f03442c7ba476b8c8a556a11fc3f3047e0fd2398c241076e4e9a303c90311f6098c47f43c3888e0f0a0b1c9e9151e058c51b404989b60b8a012c02503d601222d6c4c3099e18e2203c5ff1efd0c7e8cb90130781067e26f844723d64fe20a8c60702a2103c3c841518c0e51f40cf815105b635c20a8c19f02a21cc4303840709be30a418f4407822601dc203831f85b6287c6da419f82a251f4398860701a202f416d819f063e137c9e58c291acd0c7e03b8d6d0296049c464419f822611341e485a5033e137c9e5878f1852363410f85ac833f01dc203821f0476287c7c48f731b610546a3e860702a2067c5378d70833f054430380d1017a044c18f8781020604bca04876b033d1e0606992b11ba51dae90d820726be232a0a8d47d0e62181c06880bd05b605446b7862b2b2e1dac6ba88470c8e288a0a8c2db0c0e) (ReplayFast.packedGroup 6 0x16c012810f22f24fd40109189222e075c098812f243603d4839821903123b4418c8ec28263103c097807720061dc411d836d16a22e5466a8cc8821f016c01c877280b704c4012917900b6116c207810f0e1a2ef44d34137869210142138bcb052e0a8c1b1410f804a04c402d816922f2045c8c88073043254345378ceb1b35016e0b48131004a45e409b81c900b619147a7810e80b71c341c4820f004a05f4012805b04260a6416d88f90c2e1bdc3fb8ffe82fb00748c881dd02fa4ce216dc7f72b110a666828f8f0c5e2dd2109c40f1ebe3ccc36e8c04839304dc0b4843b004904de0b48131004a045c8c881c904261914087c76b11f2043c668813684270e24107cf61040e1c7a0e4c131004a045c039821902d2365498b86170391060e066818282d304c401293f50042445c8bc870d243603d42078169041e139c14c8212841f083c14cc6e3134d084e68286db227d083e04881b9a2fe34120b4ca6f004a04c49fa80212312075c88b91790e1a083c0b488f90c8a06e4109840f05b22e9a109c6dd25aa3ffa0dcd2d51f1d05a60988025041e4fd4010911722f2486c07a9073043205a40dc8f4f097e371a0dcc5690371083e0128021222e46246b58f4f2aa1075e5988347079106e625f8ff282d305a436e84bf1ff105a625f809082cf110c0808464826329bc0128007026254342274131804a04c40b38168831308ec1094169800e1a740b184d3041a1b8c207810902d21d3c29541698216446c38681d682cf0fa40124163a8121e0a0a8c6b90a71013630b862f009904c653780250262001c313847d09a504c601281fd0c4e0544098910b09e504c601281fd0c4e05a4098852b088a083a098c1fd02324bcc9a087590262132c132862f281207dc2274151804a07f496a851c80fb197c62540438db6446201cc007004b00d4012804302a200e4012803500861a2483a8ee3208251e47924039804a00d40218151006a0094021868902c63c9479480391e2e464491283af01ea484478f86111eb23cb403e899882c7009401a804325aa3ca20afd3d317e9035e322854707520e843078bf72471010e01281b902ce057c2d883c9087e0b6c0c4864100ee035c668925d00f6010c76b40d7804a06e414c816702be16c41e4843f05b6062432080771b0635dc10d818f0476010c6bd910b1b02158c498816301ae504c6c440438a8e010c81a42db853200e40128d7f1e264ed46688eda82cf06e414c8167004a29bc6c2416782ce06e414c815f004a0b6c53785a91b060b7c32291d91b124d3427283a91e6a35ea16dc02514de16a45508d8082cf06e40b3829982be00e40128f4f23223c4c07a92111e3647247938299125e158c777870712610a667a78f131e4e13348c880f517e2119a0dcc039004a06e414c85b1079210fc16d8e19031241046bb41898c8208cc920818926150b6e70c8d7e853306e401292d51c323612138c0bf1b1106e601c8025232203d40dc85b120ea1aec1e484b5087e11848208eda837306e401c815f232203d4912855b004a410496a8ee127ea48440978f1d23923cac1bc870d281a1aa41b686df17a9091e60e89a0837300e401292d51e29059e01c802514de35fa0afc0250dd600940af8025001e190c96a84f88247103c068958a807300d401280390d12048c22383c909be01dc0b38f2900ea1a4c1258b3112623bcc11d82d9043a2c7c2ea8f7e82cf00e401280350246054434484470792169491293a71efe08641d7861720ba3c92091c025006a00e478f8035004a00e4344910b1e023ea40a8403994de048c223802502ce137c0dc80391852409c6bd41b9891a16942aa81b91b0a360c16f905e8373137c2aa844723223ea408e91c91efe066e218819f095631ec1ff910082cf048c24685a50aaa009424b864305be417c27c815fa636287c1d8412394de048a0abc3a90b1e562a091c15702be00940918d830ed61c12091c02525823d3c7d481231261057e01284970c5213e498d827082af29bc012815702be1c140ab92c1004a24c4251815f004a059c96a8f1c82cf009496a82991dfd057e7d481670b62190409387ed2482057a0b3cfa902cb4b546c2415f9aee1fdc6bc4157804a003c96a864282a329bc6c341239e360a6477e40d3889a0f2205cc5b10792190496886c509ee481c3b185e4808316c424d83c8804b02e401280d1017a01dc125815e804b034c0208025024624bc08f4123804a034c07a80b9008201dc08e8123244a092c0a8844703363dfa0a8c041017200d403b814b0d361efa091c0350a921f2410640d38172010401a919101a2034c18886fc81a700d405c80250082048c8c880bd01a201dc0698164824700d43ce40d3888e1c7432686f909d611fc06992e6817300942d8800f07921904600804100ee02e4223840d081e048c08f823512de1b44912930b0d1603440a8852105220a6c14e86b502ae091c71141518c824c2c91286d10b620f24600852702ae183c0b380210f9a0e32091c0250b62003c1e480b9088e103c20681b90c823004020807723220344091816302a20b6c822868305221c2c11a862285b716c420681b90792111c320807702ae0fb4368823506e606b6300897e82a3003c0a88163801e19042d8896f2736139439087b9095e16043c64123a322034492085b10792111c20781b90c82))))) (q (q (q (ReplayFast.packedGroup 6 0x79c9f28e3286f3193c5b44373804a0ad41d7823d0bde511a0e3c0250d96071c7c081d0838f17bc0e383af1736469a0e8d29b00f505860cc826106f205840e892571eb507461c781610c7a3fec1b9801f07060eac0e88fba82c300942f780a3071e00cc2f79153196609240f093d720ea058449b867b0a7a0f820b0c5ef06e609ac1e481610bbe0fdc4a789a282c317bc1359153006632cc12481e127ae0a545cd81610c9a19ec1f0853d123626ec2b690db138505864e0891d0bca26f40b08561255e2592135c5d504d60fda1c7c0251c9e00942f7824b24ae38541198381847a24921bcc02503320dcc1bc82b51c9e192c2f783e286f3071c0cc83af003a0e0a1b9c373004a185c2f783f701450dce01286210bde09ac15a8e4d075e092c3bf426ba32200cc00e912322a62e6c659817304630184a988248838f00940dac5ef014506660cc8dc90c4209841188f811b9506660da823d24ae364483a8dcb0c3e06620dac1b507ee134a0dac4d30c2e192c1308dcb09a6169c7c094f31b92364432793f51b9e542c6d0419983320094130826903ce09ac1b28d55007e36bc1ea84d3001201bc03880130462372c2d385f70c16372438994f3194a17246c886d90e7a143c0e38dcf036a193c3c34199804a355404282311b9606641b9921b1b223d84103838910010dce09084b501ea05cc9f38d7e833308c46e584d30332193c8e64199804a35540428199253636420cccdcf24364fd40b98da106da06621b1c3a901dd08c61308231047a09aa118c36306e63684118907286c70dcc6d082611b22134c11a836286e7134c1b6836b1b9e31cc6bf43639272192c9fd923084c3086491282190bde41cc130431d863a0f221afc155068901d603a80d28647012c1a2431d8aa20c0c255431b843629420b4c5bd02aa116c38683850c0246d40b44311808e055422d840f018203444fe43078cd21144181875109550c0e22886cd07910b6e2078b248533467c14c42b981fe119213cc10b238a1d72049c2790126492c3db4299893a16ea146d2a1074509866e692571b21097e0128e5c84ab33540a24151a41a0832051c151056a0f7c20782550ae2097c1e584cf020a098405181a7253656c415d820d043e1382051c0a30a4509863c883ca84bf09542b883df000e042c0de80bf04be069c2d7929b041a0aec117823d0605097e920939905750956a3e83cb000e350c0de415385de0b640eb89d682a305440a98255003a15cc2078027125e07a49129191041a13d42d683bd06d62eda12ac57309a6030411dc0d10601054e0a8802702a608ec497840f099e034405e8a21051a13f437d8649071e288c12a823513f10956130825f04aa283c4f88a4513f90a361dc8a1482a71a2411d8235244a125c6a189312626054a11dc0270a46325c343823b003a07a437091910c5213d415c84b7076218ec4cf423b841a125c03480010eb505460138d23004e41d400381510c2617cc0148d430a910546106925707d600a40a841dd81ee04944e841998b7a1c341c28dcf23aa36820bec111232102e67a7907501721aea0b4d1611a0904b69e38cc080ef003c32085b102d245dc1e4812d0d3e1d142c0852680b708cc1ee403982fa3ea201ac1030b8900b66ba86dd1ac900965378025081e016c03b824b063500960cc803500b600e401284ed005a47ec32a82190f2a36a46b9823b07c906660fe8024807300e4146402d80b6009401a8299005a40040ee801d12d6441476781898d7204ba016c299005a06640c4805b006a29bca868d9883130094010921b27ea462407a805b006a062437186b923ae1f746b9418980b6160a016c025000e0074038821900de03d40be9189220a016c01a818905b61b8c35c95b323ae3a9c01692b3000a4bb216dc05b006a3df474c83d723ed062602d80351f26062475e429980b6009401a81fd03ba009408c81fd051a486c98b861714de016c01a8306851b016c3d242138cd2083e33685bb081907765378dde8333016c01a8a6f1b99016e02d86410b62009403b83c90d7605a42f28213025905a60078d230c824c5c8bb88f90b62127465487a102524624085896b0016083c075816903320772096c00f0b620f2432088f922ee1d1469193170d761a7c83a8c012616179493085030af214d4a4f87eb0d8a197c330845d0f4205f440d91890216429400580eb033205dc09682d50559084e00786410b62139c278945f0aee1d12107c31d06e5077685386d4830719042d885810b1a2f24855875f0bc905a6984881505460a4c0c141338a2e07b457a41318c8216c430790ab2935043e92a8d3e80b7043c012917900b604c40ee88f909ce19140b4845b081e04cc097870d226e3dbc3fb90148267009408b9191026629bc6f08c791ae10776087802522f2016c0b4820f025e07745378212841f083c0b4810f004a045c8c8917900b629bc6f08d71198a374a109cde10fb6374a107c131004a25ac02d820f0f263d8a107c3db0fba00940879189001225ac02d8d970d8e410481a8dd883bb464407a802512d619d20b4c13100b600940ee8f5b0f3205a20eec131021e00948bc805b1b2a4c5c30b828d039307f40d08de116ea37620b4ccd11b9504c6087802522f2016c010907324364fd48c491170432075c07a812f0e1a103c098816909ce44dc0c48ed082d3) (q (ReplayFast.packedGroup 6 0x18040688a0c80db50241bb911d095d00c61a2929b014e00dc18b822d02da01b401892db0ac100c601b8345018205542f783a9006215a41b588d51ef64e2c1279181064900c6117803080db008410c879700d908b601b85330689085626184db0801029e91282190b4e40ec023822d006e00542de80a7075e190c9fa85130b5e12b2053c22d002a489410c801d042a4fb41f984e50a36143c0238037002a144ca5483a3014e0f6a10ac22d042a143c0238037002a464407a8039003a169c289851b057e46241d880a707ad0afe15f921108b90afe1ea9211225215aa10ac50f008e08b401b8015007200740aa851b042a4fd405384cf0a2656c4256422da44a086400a8039003a116c88b834500960ebc9d392970a1e029c28d8214814f0ebc0ff830d0a222f1405382c524e908561d0928b056907460e889ab25360e8401c85330a45074610a81d107524b6c94d83a0842b085494d8522842b0ebc0e8416d864613ca0b5d1f115961792086c641260100c606889f6805f10741e984b708821f941ca8753091e10dc21c845f000200bc018834f0d7a19dc15f946b07fa1ea4280865681f30ec47d182b4814703e4051820d021a177404f410d821a03e60de80270146083432a838e814703e40de8155004e003c309838f06d6028c22782ef043a05ac0b686210c4a14742658233175905b607c81bd004e003c8b2861282d7003c309838f047a1a5c34e852d0a4a14a44bd851d079218842ec85d1164e2cd40b0c16b028903e6051816101f20bbc9608539244a08dc00794fd07cd058605180f902da0faa051c0a302c20e3a051c0a30a5619f4116818f0b520d4c35682148a5714ac1a9c19d05de055405e80d106a514ae295800f24e2184a01ac675051e00d43438103041a543433f4687802a4ac40de467f8caa069a01ac015037a0aeca048619041a00d4958467b88b6027a33ac67508b6027c052c00f004e003c082845b002a069c1c780bb081e034426789dd2692029233ac1b528fa15243d885708c6f09f431b4025804a1f02324c0251401190e01286988c7b00946fc463b804a356a314c0251ab9189e0128e4e8c4700946f74611804a38e2305c0251c1117f60128e3a8bef009471645f3804a37a22e2c0251bed16b60128d488b5700946f54571804a15c22c1c02518ad15de0128de68adb00946f9456b804a37c22b4c0251c4915860128e328a9b00946aa4547804a353a2a0c0251c1d148e0128d4c89fb00946a544f9804a383227ac0251be913ce0128e4c89e3009472944e1804a3962269c0251ccd13360128e0a897f009472843df804a0f7a257c0251c4112b60128e2888fb00946fe446f804a380a1e5c025079511760128e3488a30094702435d804a0d7221dc0251ca910ce0128d56884b00947254409804a395a200c0251cb50fe60128e3687db00946ff43e5804a38f21f1c0251cc50cbe012832e87c3009472f43dd804a35621edc0251cc10f5e0128e068577009415d43c3804a38721dcc0251c350ec60128dfa8747009470f43a1804a384218bc0251c290b9e0128e64856b009470b428f804a0ad2141c025185509660128c6c83f7009412c41bd804a06f20d3c025034d0616012818482eb009462d40a3804a043405180f9021a05d41f38015004e24bc106801d254e53f429c4175804a04340518015004e24bc1068007021a495c344801d254e1abc2a480df0c39058604f810d8f62005207cce870029027e01280a280ab02c402a9148809b26744d2843311ad00560128007013e0ad400a82bb01f215c40ba81a705060094003809f056a005407c857102ea069c2d482bb021a0134a79410d804a001c04f82b5002a03e42b88175034e04342d4811302c207ec1ef410d804a001c04f82b5002a03e42b883cb004a043415d4175804a0aec1e58655021b02f408640f9804a001c1e580f925560d7207cc025002a0aec04f82b5003a03e41068175023a069c2d4816107be07ec141d4eb065d07ee01280150576027c15a931b0786061431794f282c3009404f82b5002a00740ba81a725360aea07cc025002a001c1e5802501f20aec113836b05b209f418b4015804a001c1e5809f056a5024106836b002a05841ef823d0d82092c0fd81a7046614a45908bad070907ee012800705ce0f2a0b0c025002a027c15a9409041a001c1e5800f2636069c0fd809d28fa4a2c0c28571051e0d7200ac025065e027c15a8007079600541ef800f034e50242b5820c813f009422d80a3001e069c04f92d5065d027e0128161033a116c051800f034e001c04f83ca82c3009422d80a3001e069ca8682ba813b1b741414005847a16ac10e8465042200140b0809c836b009422d81b4871f0094134802703790dce08882650f6909a6012800f0145098633c8c0e8463116c023823104c2514c9129191023a50341fc86012309098622d8344846300dc30b83f9004a185ca29861f0c4a17bc2758e651c1a48948c8892f281a092c300832483cf00946e784d31aaa1ecc2608d7f0922371a0e3c0331966454c00e8b9b046106668918033232200740b78b9b00c1058617e931c806f06640b0826103ce00cc0e3801f0b7a17bc8a98cb3256e09240198cb322a60aa414a8489173601840659335006e19a433684090cfd079e01281c7003e187c1b98e4d004a08f415a826903f2) (ReplayFast.packedGroup 6 0xed424d8683011253d46118249250a167200bc079079204c411993bb0c960fdc2f1858d002e34140a9838509ee15743e340178c960fdc39a91770402016c00b90b48467192c00283c900e601c482685e90012427c6598087010a447c8bb92b70501052e1e4807903ba052c0029075026208c401f85cd203508c679790411ef1077e773815b1b3907760029123232200cc8a9819903d203a43dd414b879201e40989075040e3bc40a583f70c9a34140a9838502ea3bcc6bc91131ddd05d630084d515a9054e0028029092211620a5c005079201e40988391076e052c01484e708b1052e00283c907ea193468290e720ea3bc410384f70936021404494f500120924037807105260d5486d82f882673e8c7794131800a24bc9d88f8b0222002422c8085093612941f983f70c96037c1db412d806e3732093c12112624cec07ccd7f1e263c5c8898ef881bf172c0024079800a0f2435d807927623e2c088800908b201040424079800a1a7c35d8641079201e422c848511f24724020855d04020e14042860f29c616040f14079800a19046009075090e0e2c014809101a2016c01285e5216a081c778834d00ef056c7d18da0804b0344541802480b7335c7d18c90804b121c38d869f0d7619046008025076e13dc37a87632a7e19ca012d55b2036081c27b89e30eea1df416a4005846616c402d8005090e034c03b802508fa02447d18568804b41d411985b1000a034c09980250a9a12e418b4025846616c4002848700ee03e401282330b620f24002845508ae121c3208c0102661fdc31b83dd0506077c2194025846616c4002848700ee0f2422a845701a61904600813308de05d427e8109025a0092002c05b046616c43208133000a0afc03c848d11f2049c06f846f0d7224c2093c54708fa51d42b440df826608cc03c85b1091a040c06f85ad156a153206fc1330466016c3208005057e01e447c85b1091a047c92084b90a4615dc2a080bb01ee0dac0a991e111d901e602d81330262055409380df248249841258155029608c4081827d146207749c9807883bb055406840df82620554093814b00b608cc32085b102661b44660831b01a2037c26385470be6024405d81dc824f016c1198127023d037e2bb82b501be1502098c05b046601dc498847d2b4e114202dc2330b62190411a8d230fda4c2c36c831505720c5411982350da2190498587010b621fb41e48005057e016c09882b70a06183c24c83f68263160c9a2825880b70c5402d8233046a1b44320930b0b621fb41e4843f02621b142bc86bf096a4d1c18843158466190411a930b0e021b4469185b1079230042438a112496140c098405b846608d4368864126161b642d887ed1a460f2421f8c010266490401093b50f9a016c07a838d062a0ae615c846e862b1194188c4252556188a119c005046617dc69186552762133425f811105b74d142e24233800a41d41e18133097218a2099c005244a08d416d85f704660f0c099850f064104ce00282bf244a08cc11a82db026617dc1e1896328f20f82099c3c32322489493085bf248e0c541d7813307c10b6e00282bf232203d49128235046616c43208f4f09461aec1e484b5087e0c4403b84f706360e7416d832308a24874237432386460dac4ad432384fa016418b431b8c8216c411a8233150649842f243118946190400282bf0ac623e437042db8a82410425640b989463ea405c42bf801e0f7a125c57725560ad2118c091255617ca012c3cf076100162f7802504960afc0028d23047a495c1d8865506220c5a002c2bf000a4894012831b23f601cc07a810b05b60f3c118831685b717bc1258541043608f416d431b8bde092c18d854104360e0218dc5ef049608f410e831b076207ac13e8a91279a2c7218dc36b1642478405d89f4857f001483942b99262110c15c8930845b192c7b44025800a48942f7822d20ea00941258380845b00149128d2309fa08b401b940924ae148a116c005244a17bc082947d0b5a4c4c088823d0a46092c18d4005845a05541a2822d046608d492b85410462042413c82b508820012118c5410d7215da116c233036a08b401c82bf04620ebc92b83a103f201ea15fc23324ae0ec2118c22d008e08c401b81b504661b8419182bf25260ad2191c4870baa0fd215fc1b5045a08cc11a8315057e0c3632683f4857f08d41c2860112b609f468281d9012108c60da822d049e192c1d78b5509d608c2127c45b064508b62f7824b046608d40da925707621504291836b047a251455f89091ed251ec88e83a083a3180411641b58bde19ec03640a7809606d4025806d86be00d601a83ca8097012c28d8665009701b40259475006101b60368031014e16bc2a3406d8096029c12781d127e203d4958806c83a3093c30f804b006217bc0e8857722e20e8c125823d25aa0de403d424f8c3e012c2f7931303a2092c10f823d25aa01ec1bc8cef0745012e127804b00624a6c1d893130b5e11f2127c04b2312008413c803125724a6c15a422f8712291a025c04b0062029c94d85231a8615da025d3f50062029c02585471a8617ca025c5af00634a6c05383450062012c291921b022601b6a3e85ac80970d14018804b00da4a6c0e880c10c3e055405380d105c6286c26d864f074508b61c293f280db0304a048155014e01b41d490eb070a))) (q (ReplayFast.packedGroup 6 0x4adc04180c30f5a03940ed801a81170d840e6405b800a16f402d865b0cce16d404586e901d608340489075093a0f2436781250bca0544320864b1a0a07741038ef10266066438a8b090292095466a879f262a156458c855f161d052656f8b1b0d622c62092c05b0b6a001404580eb041a0f243678457093a41d4374949f0c964eec1fb858d0af2183c092807709ee00f43c38c3902610496002805b011603ac1069075293e4eec2c6864b07ee16d41e486cf093a31cc68287c702fe05e48af40eb8b6a19ac3348663046a1bc42f580eb20ea1484a4f40eb8de216d411a85e90c82027a045c05b0cce196c33586690cc614ba02dc01700b61954106406ba8660bb41ad808a80b7001400b86552502016c00e8033094607f4355807680b7005c00286550916341483a805b00d6445c98b914523f64454276811900121904325936724c6178404387ad1de2120c12a829515c20522035c017000a195402d8091091634149409075070a01ac325947b27760fdc03c8077036e00f4098928501d6052c09286070106095a0a5cd7903d63b52075c0d11572077c0418607024a51946bc40798b6215ec38d87450b2208ca035c017091619541c2805b1a0a41d41038ef100d616c4320857b0d761d1455c85910c1a517c3e3406b800a41d400b86551de2081c245838500b602446829281024e01ac1e48077001201bc238846d0c6613240f940778f76021a035cef1040e34141c2806b00ee07cc3008ad080ef0fbca7187bb157101ae1e383f70ba60524a37847a80b7001432a90750aaa12343938f7f09be111c9d3864d0c96174c9b3847b063a34141c28ef1217e2cac2548148802f001400b85b100b601dc075806b046201e4639849080f341d41a68079000a41d4778820709de052c74a8b0d26f5052e242891102960fdc48e86350401052e32683ef1a0a0e140ba406b81d601dc002805b002e16c404881270296055483a85b10462071c0358132838f41d40e392571b1508c62d8800504d648920e3c005038e36a2035c06b0333410479c406b808e081c7b48621169e01ac3268d04829716c42d98199000a41d40a5803f262a406c9928777074e02d4213865f069a4d0c1038ef118e60a5466a8d0519521ad40a483ef0f8d052e0cc8091000a10ac0a54199800a06640e3414ba0ea0edc2078a57046103ae03b800500b651e4a3d80eb005213bc06880910a7e052a075c05b002e192c1fb807720ea16c4075848511f2447c10081b7049601e603c8f328497110c07f912f03e73bcc92b8ed4836f0e1474c89310c4a18044c440eb800a016c00b80770b62049c075414b9af251947734127a4c60ecc39940eb800a103c32583f701d6047c0b9817f18e60214682800900e2176c5dc40eb800a103c32583f70b6201bc03980090bb6021c04292b7018631cc0bc8bb91a0901de00280170b62348c9d88f8b0222002404387bb002e001402d8f8b001202140438cb3125e348c11a90750b6616c403b947b264a103c06883a7093e12a41fb934323c619342e98295215e436c073c0e701d6052491a40eb9ec23da415e8d8881cf244c7b08575099e097203bc017000a016c7c58009010a4ec40888087286632cc4978d23046a41d42d883c701d61eb48f1807705520a7414a80e72876193432585d30256569419b828b024e06dc0f98371029605220f9c15b1bc503ae02d80051f160024043801727620444a1980ea81f32c545888737162503ae0028f8b0012021c2d985b1184602140908cb3276204444978d23046a41d41e387ad23c60aa414e8295287601dc073864d0c96174c09595a5066e0a2c075826f01f1052e1f78ad081f303e499d8ecc81f303e47b48b8e81f3495c6cd40eb806e3d840ad80f881cf00147c58009010a002c11a83f70bda127c380944f081501de00285b11f1600243d68295010a348c11a90750ba2175c844911f215e0cda02dc0170b62027a00bc269000a41d41e480170cbe19b4206845501d6024402d814b07ee07cc07385350bca32a42c39177240e0d3405c901b040e3bc48e0807681cf001438d83f507921154206947b01ce32a43a28233a6b61792073c00520ea0244a3c947b046645dc08f806f01a2002404380c3052e039c51f87ab0b8e07aca3281de8467362ca328f2e83e700141e48017081a1154075805b02960fd41fb840503ba054c1db81f3001201bc1199177023d08ce6548d050e56430c2f2858d0f8d07ce32f8cb3010e02143d68733256e0a540618c7302f232a468286b50f8d054e01f85ca82970244202866d0cbe001483a864d0c82192c6548d0503ba1cac1038ef10a6a12ec099814b07de0a342ab86b115cd052e17a879f0c6504ce03d92571f4104c63d6803b029a07ca075c0051a463e2c00480c3054e03ac691823507ee17a437d84f681d719043d6405b802e41d4799805b0c8201e692b8f9280b70f2422a8e91081a41d41fa805b22ee51f4775405b9e6619b432f8ca90bca495c29a8f930af21d1200bc3c900f204c400b8f9320ea495c7994017800a0f2403c813103ba10fc83a814b0c9651ec1fb80170bca016c39a911f22ee1dd4100845902660f64075814101d201bc00480870f5a478cabc40eb810a0224a7a80110046545c12480eb250a03d42ce853b073244bc773405b800a192c1fb947b03ba41d40a984f70e16) (q (ReplayFast.packedGroup 6 0x52820dbc7b1239212420cbc047018209c2078c5df27b901e60788f6700f2375c083900b03de081c0cb94671e41065e083900b080200a4763819701fa016c96a900e832f03c47b381072016145c03c82071bae07bc0cb8d0500b6045c117419781e23d9c08387f72015041e0cb8fc700f2375c0838f2101e23d9c200863103d60ea43bb83f50afe519a0cbc1071e4201e488e8dd6820f065c31880791bae096c0838ff881e310040788197033300841c9419780f2375c96d8fc681e318c40789075201e191496a900a81e305947fc80791bae1004318921b07ee13dc9e280f082cb01e46eb80bf0ef64fd40e88f2080f3100469a8197201e06640b281b71ece071c80880c50c821aec03c84f6838f18c40cb900f28f2402c0cc81f91f8d06de3188197201e51e4820900a82cb06647e386310802065c807947920160e0c34f801f02ca40420ccc0390c61065e318840125aa402c1d78ce11ece413c94d90108307164c38c41658d023d9a083c401007e4cdc6a18ec681e310040148d431d52519476340078996028c003858a8017028c22d8151020e03dc01680d3089a4a040898cdf254e19540438cb3001619443d691e301e20a540f082e12aba14142d040f781460fcc0aa80d101ee02f450a847513b5054608a804b0c51041e323812d09d60fca076c02d014603b432586451bbe041c6da83d51bbe028c9f0812d274e4aac6e94107814618ec0aa810707e503b601680a307e603b425a80a309d6191c0fa812c822b001431d40ed805a05540768de106e204549fa812f070a075c15941159bb2081c1c4935f1b2e145c57240ed82aa016c17786e6805b028c07683f5005a35c4325864d20ea016c6b78d63040e07b4347402d814603b40aa83f307ea0454827864f1ae635d41b8929b1ac64fd4839921b005a0e141aa8bb2822b4b546b74107807e406c9c78cb3016a0d0a076c0ed1ad6133c08a8d7120ea016c6b1810708c210fc2bd8b78822b03b46b584cf02a256c46b240ed814603b46b892d51ade0ea48b48d7509b6028c08a873109be1234943830708321542076c0a302aa41d402d848b0caa358c1b5838504fa03b46b782070a2e07b455b926115ad03b661686c30752192c6b38d730b5a122c7bf8d751ada10ac07641159ada02f408a81651ae2016c83a95b91ac5059605185ad02a23594115950d2516358c6b38021007e0e4c2d4903520be35ba0a8d3f52a1a358a08ac0f500de008407b8d630206016ca868d7081f3135c23d40ed8c4a1c5420e8260804b15ec2d883f707ea115422b9561030642d427b85e50efa1d8c0128197050d036e2468f7f0bfe4c5439840d789d60fdc8b4814880b30a9c01d87ac805f125c06480d71b0200bc6c3805907ee19343258d891b061c5426080da80b312d406480d71b0200bc6c3849701da1c546c4848b1afe110402c805a81db12d424b80c9005e361c06b8d8107b213f406d8d8328f635ec20e8495091e048421f8441088a02240428d7f1262004407980ed06b2045413240db81b600bc6c380d71b020f6427e855b24ce35ec01f9315203604842498495087e1064338958681b7125c06480d71b0200bc6c384fd01b635ec07c8d890cf21c549dd83f51b06155c29e8bf281f3125c18680c881b713f401780ee819303246c2802f1b0e035c6bf92b91b0103266c28497005e361c06b8d8101b60fdc06484b51b1219e438a861b02a1036e0178d8701ae36142d38d810c2e4a54498811324361b4a06bc02f1b0e13f406b807300de486c10c80091aee49e404340d781ea13f403f893101ae048407c80db1af103e608e933b1afd035e24b84fd00fe24c40178089010a53d4004802300e20864124836127f235fc06b93f5236e35da06bc02f1b0e0d2c6bc402f89fa035c017807f82860dbc3da808906b20dca017c497185e30cc6c080f90c8e25e46bf807f1b06556c01740f981f2360c03fc07f02c903e603f8d851b1218bc24b84fd01ae16a432283f729e613dc6bb93f52501035e07c8d8901ae35dc03f8d8502eb18bc0fb40f99262125c32383f712f212d40fa8d7e81af24c49fa8d7900fe361411285a9092e13f48b18d890c8e03240708d7e80ff41d42bd843f0b62190424b807f0db20fdc25a859108be35fa03fcd7702ea15ec2d886410bca066406b807f01f206dc6bf4175892e13f42d88641186205d42f285e720ea08d4012c57b08aa115c3f885b1004905d62bd845508ae30d461893c7216a05d46bb40d79b02035c2bd8641092e06dc0648d7e836f116c36240d78af616c424b8c2f186630c43618d7f01ae00be0178d7a81f319042bd8745092e15e41fa407f8c8213f42bd87450a0636242d88c3518624914361844b12f6153c6c1807f0d0a35dc1038635061207b40e680f8833316c420686e9186a30c485a8175a082360a0a3c72d028e0eca0a8c9b913360fbc4e4411b800a029c20440a1823613b41ba86f30142062a0a4c11b09da19445a5842d19f20dec22583f302922dca0a5c18b0652120a0a4c11b0bea062c68b941522b5028608d84ed28e2028430a4125a0ea0494007805b0292052c344893124e2108a0a5c00f0296027c02d81250a720b6400783e723f6086498e414b80b60494007800504d21c9c31f85492b4e18720a4d47d00b604942fd4133808e0342092c269000a016c177928081d7) (ReplayFast.packedGroup 6 0x35e0538005022e044427a80a7000a51f430540d38016032425f80d301ae17dc08b811105b6133206bc00507c6350c2e2810b04a61332069c0c9097e035c06985f681af00141f193f12a1a0f0a069c00507c6486c1d283c28193002c05f800507c6032426691fb0ef608641e181eb0a36239a064c00b0192502467a85f68193002c00283e32a5e0f0a063ccb30912021a051c65b2b39027626f9169027500be1fd82ec805b09940a083590111009624081ba80170094005800500b641d40168d91005e00a435c8d62805f002c83a8025005a3644002805b005e358c10e80e0805f41d40168d91005e001427780c8805b001483a844f00b60bbc9408d63018e00bc05e8fe88017002c01380988017002c012802d022a365c0d0802907d241cc6e58d71025e0864070402d801600b48bc809d0ef6486c9fa810b03ae1c340518d6b1b9e079c6d082d90dba0db45d5817f1739028e04e800b0ef600b48bc93f50e1a2ef490a409d801600b403680250a46364c0148d63013a038c6c8409d804a365496a807a805b002c0368025005a365c6cc8d93043e16a482f81d900f6366c03fc64f22ed00b60058151005201b41f4877b033204b4a6a802d00fe36a4a9a8d9c80ff547c2d78d72805b1da4097400b801600bc05180d1013a00b4069921b20e6047c10c807f01ae371c6e5854d025a191c05e80df085603b46d740df8b52556c82f8dc881af00bc051809d005a002c069921b023e035c03fc07f2392054206bc02d005e194c7d1802e81a7002c016802f004a365c6c882531b1503267d18d92805b0344005802f004a4fd46c880bd020a133c12681112a0e00b204ec00b005e009404e93f51b2e3644ab18d9a813b0344005802f0c020e1420780c8801700bc05180d1001625e404e921b27ea41cca0686010f85032605e8a0e813b028c4bc80250a46365c05e8d9b09b6087c2d4905f00f60324827400b805e028c0128151013a365c6cc80bd0c3e002ca3e8d63260601fc10c8d931986130c064400b8146002c1fa40c981460ea4a3e84391b1a358c20e807f1b25027601780a302a20344839921b27ea008430c802d009202748b480f7281a180406483f71efe26a423a8477085601dc009803d02620a4c069906b2ae5034e3e38bb502ca10746dc40c9a2d20fbc2c485970b2604ec21580770e3200f493a81310d2a0a2204ec0a32ac20edc0054049a6860f340a94025813a5434012867d01a6067408a804901924c5c9b3861723f603c4a588d71023213b48a2806d01be37640e481ed0a2e25e452380d701fa04ba06fcdd30cfa0ea48b486451b6a10ac6f082f3181a377a024c09d2a1a009433e815501be377c068871701ce45a46f086250091039e0ce8dd9040e0e2428f40df813a5434012867d01a6045433e89791bc20554068871709b6037c7bf8dd301ce37641d48db5085603b620e88d881cf1ef45ba40df8cfa06741f793dd0c8a2c1c51440d3822a0fd488a802f01da002c0698cdf0bfe021a04ec025013a54346e5409d813a0094a868115005e037c03f83f081bf4d14016409d871e009404e80df01ce543431d40e7804a00a40738d71025e045c13f40e780da00a40738d65012203fc0dc8229033a45dc323864f1b520f4494b40e78052045c8af812101ce03bc8bb861703ed03be99d8d7481cf146c2cd40df871e00946e5812d22f205d46e7409d871e009406f8dcb025a45e404e8dce81bf009406f83a50c75037e1778025033a08dc039810b00e20024042817307ee185c0fb8768804b001402d82ef024a037c012806d18e600a40eb840f01ce1db46b687db1ae9039e0c782271b8e56ac6b5402581be0014092818f00b6089c017836b01de039c3268c7707ee12d4081812d0af610fc6218c45005e063c11382ef22aa410c0168dc928f60092081d12f25060efc21f82170af608f46ea40ef8206016a073c05b05de0e140c7800501ce04b42bd86bb087e13dc2b191551ad5039e01787b300b60014070802d09de103c27b8bb681bf0014092805b05de122c94081d7018e00bc1c2836b199e00b2063c48b00b60bbc03691fb262e445408c864b0c8217841db9471026e054a04fc45b007e027c374855b00da07a483a805b01be13bc07793152036081c1778421268601ac24f84a50952058414e82951ef60fdcac3864d0ba6175493290db01f61a540734099802a06f2036c0c7000a09e4063806d09ea4b542b6813d018e23e402586450b8901b6036845b081e01b404780ff027a4fb447c81f527a217d404c84351349058e002804b031213d209ec0c7027a06140638005034e16a48ae806c827b031c00281a7027a045c9f8950d057504f606381b507be446c2b88005034e01b4a8f820c80db01b409e80c7073e00148b6413d80da031c147800522ee189c323804b097d01b6063806d051e001447c8627009616a425f86450f5e13ca036c0c7088e138c0029319023211fc34691fb00da23e40bd8329030e04f40959085095501b6063844709c647ec10c811908fe1b6400281fb00da069c2d483df02c6485c15d413b888e0c74183820f2292067c151872c81ab31ec06a40c7818e04ec24840c7a69606dc04f80c712e604ec0db92d322de051a063c1b7018e027a09dc1c726964b4c8a59369294204eca7a81b70491071e97584e9027612c439281b727de)))) (q (q (ReplayFast.packedGroup 6 0x2018c001075a1312006c0010062009c018800112f201e438d80351b2a4c5c8a2877b222e4c7c8b68389008a04d4004800d010e180c2ff850d079211240508d2d25aa34c201acf1d05be16a431783691dba4fd48b180908063003c2bd8641262e327c05c86c320ea0fdc00582071e3607c42348912802b000400a8eb71e224c7c017803120ea016c2bd8f57087e063c11095a88063000431c808f22f23fe468f8d1b19b60abc68e8ff50b5200c400592d51fe61914aad840f08563edc10f862f17f22e9491385c9083e106c0c981910a32082a018c001018a1e6200ac00100da24c42b991c91e32005400580251e2a41d402d857b0b62190435d869f1db60bbc16c836d068e126c24c81eb070a406c3078ac30b0a0eda012c5a90c5e53cc76d93f522c63baa00ac06d0ae600547a78f1525aa3c4a00ac0010c820fdc0209122800b0eac0054001800a0094000806309e500060008031002a0094036800508de002c05d812307523e9c2b04031800a009401884f3008e039c000806d08de00548e4803909e100c60028025008e039c7a78014800b0004036803100960f5c01a8025000a002c06b80d1081e02fca538a230c56026a025d4750016001601a80150002001488f8052806b000401a80d70c82002c018806d28ea0f5c96a860a806b0014012840f002a014c323800109ca00c4036803504be012c1f04035806a005403484cf017a27fc943853717ba288404684190756017402b805f15e2073c2b38bfc80a70004036803100a600d47c384f9099e119a029c05328fa020436d8bbd02fa18f2040c25f00720b9a029c60b0db613e2018c031000201b400a80051e9e014c034c4cd0096182a029c031002a46440008b5b09ca01b41d79225281a3d3c0028035004a103c02982e706e22eba029c01500964af42694031802a000403680250016035c06880311852103c13b805280630094207800b002a000406b864500da0344aea801500021394002806d09f2182c05f862f144500060408031004a103c0529211096e11042ad8005002a042408280350016029c05f94650c8a117c21e80690002026e00a80050c1645e41734069802a1b6c3a58be10c21000605f950d029e026c0008068814b0054002811b081213847a7800b1a8615aca31810901224c4ca8682b4810300c40028025081e0204052921125aa10ea052d2110811020607a80350016001490d83890c86081c7b48af4806300c400a8025010213cc32284251eb2002ca32955b0ac102060128063800a4b543134031804a00c201ac0f5232100c60028015097e00c43134025804a001401a845b00c6182c20481fd0ef6002c1dc81eb014a02041f140a5802a1dec0fe84ed1b2a45e43218389040e0b9c2608af880c700940028063002a012c05281fd0ef6034c6ca93170c86543a052c035002a012c26680a50b5211f4228905f07ae3d3c00580bf28ca3fa41f689310752163c1e283ba814b502408e83b12322146ca94800a80c708648fd860b00c608a423e9409076100960aa803508b60054052800b01a202ec01280c9000a093c018811b0986447417186110c4a0ea487582e6804b0294005815501a200d400a80df004a001405d8015042a0b8c07782e7223a01a431583e5004640d41ed40ef800a005431a862f04be44740ab8610804b13ac01240df81be130c955800509ea5374a9785f3281215da052c035014a00549608f4f12f2037c955856d007218f206fd47d0ad502960028035002a037c09c80a5002a4b0409c845b0062046c308928f09e9037e0aa80151f52093c052c5fd2516138201cc0bd2b2d00d60368035002a137c22380050792182c2d2804b099a0b7c01c800b20be0f5c6148053a5b60fb201cc0392322047404c4035802a137c00280350722014c5ad92c12322093c08e809928fa171204ccf7f09be111c86f819a80a7005406b8241088e005406b80350722001426f83b720ce468421884ab033e0c7c08e80d4806b005426f80350132002c02980d68133005401c8b5b07f1014e00a84df000a014c61486112a5e51f41d0878f0b55014e01a8005002a097ca97947d00f61e3c2b64035800a005403680350c223ea4005871722a100d62ad8447002a0f242d2800509be01b40258513014a026401a80f5001603448cb83c1063e02ec423868d062612ac3588431145a28ac2b78052814b005406b80390bf9026606f8035a44a086482f4015802a01b401a4015802a06d41ef401581e2061400781a70c5e005414780f1030a003c0d38099014a07ac15d9409058e0832052c015051e03c40c280a528120834360836d04d9029615d800f0446069a00ac0a500da03bc0c28015014e03c60078335065e4b540d340a5814a03c42b840a58796005405280a681e3350c04c40ef81de0f2c036835d002a029c0078ac1034d03be26a8015014e003c28a81a681db19b432e841281cf00dc25f40d781ae477400540d781ae034c03684d10795035e05380d302da034c073804b01ad039e03680a701a6002c3258c771efe0fdc278846f096a18941b880c105c6450c9c5818081af01b4053800b0c4e182c26f80c107e60ea47d38610814f034c06b8005014e002c22d840f017e039c30580d12a4d039e03692930235035e06980e7021606d406b816281cf034c07a8005014e182c06fd2b10015) (q (ReplayFast.packedGroup 6 0x45b403e802120e601040198181003e021409c80a9029a12347bf93a70bfe00140184041805600bc8b691fd025e00b409980bf016202cc05588d102860dfc1c282d9052a25e47648041026102ce05f812f1fd224c2058c12f02be45a401c8385029e02ac78e91271dfe107450540ab86d6234a03ec02b005e45b411b807100fa0072050cf6900ca241a03ec1a702662332017c02b005e00a402a812f00fa3aec7fa8771016101f6015802f0052032c02a86ec805f061c0198085003a01c40158237003e02a40378139030200bc014816f02e601841fb91e3036617fc3ec83c8805f060411c8033010a069c08f80e901ca0f2400d85a5031a0842015d3f5005600cc00e808500de441408e811100aa18b4061850b016500ae01593f5005e07ac7b48f5b02be45a47a28f6f29da3d8c120813a805f02840c58055081e02fc4f881330156011c16282cb220a045c0148119052a0a4c004802f02ee055c043833907ee45e42ff807d0251062e05081a7023a01bc0048085010e08e40d584ed262e03dc0db8617036a422c023818b06ca099a0dbd11502921bba0a5c087232e01648458047018613b40a541b59b2a06ae099850881434fd406d81a105920b44032815f0142103c8b4811d00de00240ab864504820fdc04584730f8e3f44a32807881434fd406d81a1059e14c2015c0bf08b6103ca3a93f5034e00ac0af8115014a01947b481ab01ee27c402381772116013e0c983f68057116c02a93f5014200a40da81eb009e00ac6a18ea4836b350c74441ab9dc248bc79141a7843241cc039821f043a086c097811d022e04447ad8a3d268a3a220a4c25b262e064c0a4406b87f601aa057c46d272902a614b80af015202cc03081ab03a5044e0898080833f0f240ba85ff0ca1066606d81568327064c08a40fb8076041c156409986fe0b9407d4039a74e3dfc04c86ef0c9600e200fc01f033e067400541818066021a06ac00501a9033603684ed0d7606040cc4047808e03320d2c04704110686023820280cb011c103400b80ca002a030c0610015019e033800a833f07fc005419d875e002a00ec01d0015007e00f800a806700cc005419b843e4b5a09dc4df027502662aa8098821f16340874081809602020a3c1470cf100b601681d682bf1dac0af406580660192030c03300c10626a3c800a81fb01b407e8930826f00fc1d3411b85920e1a078c0a325ca104a020c55b0082011c2cf83b7091a021c283804b026e06240cd855b0712011c10380a302360a5435b80f0833700848b3811a832300fc0c841938bfe064a0c0c181014906661fb86bb025a03e40a980592455064e08a80a5007e180c0c8c3a706924e520c7c115080e12320c4c03f166654f41d385072729061e023840f06f9051e1818146830b12642508417011106061a4815282fb1904985417b878e192c5f483f70b2217920bac57b02ad05b6134802682c7050c8f740c993362ec40644127824e1b3422b83c882b73da40ad4161888e1e6a000c9a9000104c6098800081d703ac000407780ee0002093c1270001054e0a98000805b00b40004147828e00020afc3630001055e3d6800080930124000409f813e0002035c06b000105460cc8000829f10ac000405180a20002061c0c30001050e61c800082834cdc000413fa9ea0002055c0ab000104f69268000827332cc0004137a5a6000209ad38f0001009e0138000825b535c0004123a266000208dd343000104668af8000805300a40004115a62a0002070c0e10001042e9e28000820f1c6c00041058e460002081d19d000103fe0a08000807b00f4000408381060002019c033000102260448000810b02140004087810e000207ec143000103de09a8000807f00fc00040538002014c215406380c62672078c1f1171d03be0778000818f031c00040ef838a2efc3d640ed800203b41758cb280b3016400040ed80020ab401e94f503ca100c24440e79de63c5c4858f2881bf3bfc77c890b1dcd036e000803d03aa021a06bc29505420e1a045c00105e6022c04440bb8b6e02ea06ac001271e1ddc98a901b06920812069c4df088e0c72068c1071f7e4ae47e940cb825e042407e8eba8193057c3a18bb2818b1274238870901460f2205ecf7f00a902ee96883c881733b5ca328edc8163111450340a7852e49ea052d01b000102861878efe81373c7ca328f00811b51947e94081800200a427b83f68077000401d813f010901a6a328fcc80bf538c000405d834a176c19d4055800201b4025805d0dc2464400e811f081e0e0c9fa83af2b92091c000805d006601b47d4801d25a6012c8c8811f27ea1aac38d805523921b84912832d06660ef400083832b920ebc207803300be0184835804c80bf103c06582d3059e25fc02f89b1122a26bc4d68f9112c1017e207806300be268a031c3ef134a10bc4cf405f8c2e0d040e08fff268a3b3202ec00b017e01b411d405791be234c13188ca8097012c9b780008097012c2a5800080a74b4c8a4404b8002012c229814300a6105c2594053800202c4adb81110002012c0a1845301e60914132404b8002050c04440418002137ca7183f28073000496993a709be111c1d49169063a03548a440359e564b547934031891a137c183813b0b76083c076819f22021c943b083f6801b00540068001006a00c406d40358dae) (ReplayFast.packedGroup 6 0x224043803d00e201bc00a802b006200bc01a93f502220c9c1998055014e46d40d082570c9e3e8c03c4035802a008c005806f0032004c018802f005605a4327911f07ea0fdc25a81690c9e022409080f5023e049c07483c905320d9c8b58256806345a408e8133070a180405f88d2805f00ac00a8023001601bc00c8013005e022408f80e90792028c972841502665752017d3f502220154a978e8325563d5a009c0190112048403780150056004c01793f5022224c499d8b96805f00ac00a802300de03d400c80890242004c0178031005a0b64a8f8f170c3e08f401b864f16a500c67758ef30886066a017c071046e00bc009801500460064044808700de0164005802b034e03f449880e901fe0f242d294b70062344c2d78f1e806303d464d8f17193a072c30f85c90a1e49d413d8778805f004c00a802302be00ac77c8f0125363b5c9fa80b6802701bc011815f002a00ac8b4811d002616a478191631dcd004e00c8089002a0164953802302be02740a6829b054a029c038806f023a08dc8b4808b070a053c0058133018a021c009802f021e00c43e3946502c900be00a801901124a9c011815f013a029c8b4808b00de04741c2800b026603141fa83f311aa12d423681970792032405186b4803301c403780590046002c00a908b005e00f4a8b814504920d8400c83f507e6193c25a8355006a00e4953811d08da033c1e480a30d6a032468281971cf6282201cc03500e201bc00c83f507e60d5425a80230c9e185c017803d2a2e020c00880f5002a00ac0d3803927ea010c4cc8f1726aa3b6a021c1f71dc900e600a802b006e24c402580f3087e007c78c8f1703b23c4201bc0150046057c01580e701be0f548ca80251e3100d6037801907ea0fcc011864f005e00f40a28015006a015427b403587e60fd4327811d08ea06b200cc02f007a09241b0829b054a0514009908b047201c403780590046002c0af8015019e00648b4811d013a031411b810f006a1804137819711a500d60af814f00de0474953916900b2002c067893100621f1c68281b11e5900c61f7857d0b12165c07687188033016400a80230016422c067802f007a05140af802b0032068402a840f029e00c404d861f13460fbc0c140318062030402b40318b26018a00cc059002a008c005908b019e00bc01e824906c20a6c15281452a2e01bc0af802b27ea00dc1f7864f0b2615f42c4859700320aac0768d05006a00c438c804b288900de9fa8059002a008c005908b019e00bc01e824906c20514009806f01ea057c01583f7096a00dc0a784f700720106020921d270901067889349012100e61fb8059002a008c005908b019e00bc01e824906c20514041806f005600e42cc87750b1a015c303815d131226142e0898c80731e1c24e8af3009900de9fa804b223e1c3408787c71a0a00c401ac0c1015500c64988f191da6059a017d08b00de016400a808502ae03ac154804b04260254063400b8066060400e819d0272413c8f1800a8047005401180350066060400e808500de01c495380a9023a030c017848d1efe010c2ff8030806b008c00a803724364fd430c8041008600e437783f507e612d4275847708da430c328808b006a040c05390db0191010e30c921b004200fc08a80a5009204e40c78193029a0fdc05a80af0a0e04da020c015004600dc099861927ea486c0108041014a01244bc818f03260e140458601014e0fdc4c788d321b611dc304819680831bbc1f984eb21861b9201bc01500ca3da41c48133006e307405f89f2806f01940ad4023802a00dc017805500463da403280410182103c1c48c1d15e9010609988ca806f005401580370082015411f86ef0326017c0438085243641cc9fa8021023e00ec07480e50792006c28385b9035e04dc213865f0e1e04cc05f88dd09ba237a020c037002a01540a8840f02661bbcac54037a436008400a80330302021401b805501d500de83980210066021405481810272035490d93f5002a00ac01b91c90c8e437c0a680e901ca105c00d81b3039e06bc030833f21aa0b4c3c385650db201047778f131a263c6a020c7cb1f724a2c7f94037820e4fd490d811f006602140c0808101d2067a017c1a7046e01c4050801c804700cc00e8085027201bc03880a929d1007e5de8462802b00ac2d4806d034e00540af905f2a1a01ec90d81510216013a00ac02b0b5200bc014806d034e008c00a8fb71d42417ca868d431f82007c7a040158052055403680411d6e00547fb808f006e0f5405f920901b24c72020c041088601b4a8680e12a6a024402193f500f245e47b240418b5200a4036950d20be3a1476092db003d008e01581a700820f4c20e83970007000c0118f890472021a020c02b0b5200bc0d38041243603d4034807c80ff478c0b7806080fb417c9088fb880d301a49fa807f00da16a4068862f23b20ac484e4069a7ea486c2d4840f005201b48bc808b0e1a01a432283f702fe2ee47df8ea92a3e3412034d179243603d403e905f00d20c647dc407da2f2041c839921b004200a40198181010a03dc0b7817300c20fdc0d987d9033d0106015802f0052543473f80e31e7d00be014806d005645b408e91170ef644540a491fb001200743778d95029603c41e4843f2a1a482401783d3230d00be7a095351ec900ae015802f23fa))) (q (ReplayFast.packedGroup 6 0x13dc0458037000242841fb404189ee00de01b898f131a1cec4c14037806e273c3aa89b8806f1cf43a489b6803f00ac0118735281a050c1c2802918160ca416682cb006e00e400f403f846a004a00fc001081e1cd427b801f05ad00e60008055004500de0008055000200a416582cd194613dc18595a28057008c01b893f007224ac3a38749127200ac4994039806e24fc01880230e6a00a4166892d12761cfc3a0893907de24ca01bc0230e6a00d60458147030a1ca41fb812b0c0a129c0444031800200b600b802280570fbc4964023824a004a010c32b07090046035833c801f064c32286ee8003004c0008641024a1934325865523fa0044019802101aa021403b800f01a50046092865523fa00b4000864b0c9a41d402d80651ed200441c280230dde1a3c5628ad106da39ea011c65523fa41d402d80010c8200fc0968115014a054c028813900ee422c1a481910dd20a1426b85d5013100460118124801f0004353935702c2014c1ff80f8801706240158180800f0b34014400180020bbc02d4001824a00040aa80071efe122c1c28601001e002c0c4400f80b60fd40aa805f006200740cb813301550006003800f0002004409293171efe122c04583850b4601e2008c125000e0434000931707ea47f47bf805f00ed0006003800100221794092931720ea058ca118038802300042c683f50249003e0928035001e13ac00686c3090a00049938011262e0e14003803721162b845dc403980b600b402e4037824a00d400784eb00024c5c1c283f50b32095a01ac011024a4c5c00784eb070a1214003803187ea022c02f87c7010e149c015d08b21b50046007812509d6121400893171e4e0fd483a805f1dca104400e4011824a4c5c00784eb196234141c2800d000249540bd802d00ba0f22007c3f70249001e09283f70df211ac23b800f0022341409293170792170c1c285db000e553482292ef05fd0046007846b0af611dc37f86f900224c5c1e485c3070a176c00386a1208a0a541498265035204c2008c0ad001f137c09240078dfe1be400086d10cf2003c008847708f2056400382dd0056422c01881c321c615d2015c00f000200bc04340118002003c01786f90da2179c37f80110056021c8458034805719e4003802b09f500d6a49803183aa0692017c03d00664c845df82c30349004698b820d00220bfca5282c321162efc043400fa3f6003a008d0812452048c008813c801f1be436886790002003c0178159000e3da4018847905ba2a6a018c6f91a0a00c454182fe806301d4840402f80021be436885e70dfe13ec23b802b87ea00b402c805f0186055c15481a8801f01940198198800f05641fb8006800300049dd812480030494245800d0d860ea498b800f07ee137c0a780010dfe11dc23584730b22170c2ed859d01b605d40088f8508160a940984001801a1b0c0c484df262e0e1400087c700f200b41c287c71a0a16f417b835105f600ac1318601060a0b0c06d9075034100ae4c3898f0be20232007c02b001e00341d486c3005d003e015800f00620e6c0a94031801e00be6118559007a021a015c5790d4a14ec33785b30a8a150c246923d005610a4017800727521362017c5b3091a1a9433780ad005705ec1e4401d810e021400e806f00e203ac054857b01d2030a014c143070d009e0a1811a804b005c012801d222d009600b800300474c5c3259115019a1bba00bc06d000631cc0458023006606240a080d5002e0082011c00318e601b4014805b20ea008c012816702021b7c9088078804b1ffc05f81092b723a12011c00320ea00a4639806d00463adc7418ebf017e53b492b8e9f1d7a0294a3d81930d7605e40bb806500ad008e001932f00b5008601980850272060400e807f00dd005e2d886410176481a006c04507ee0084022800d262e13ac14d84df0cd61cbc14883870cc21ad400b81e3195d005e022800d262e13ac14d84df0cd61cbc148829f019e0e1c33086b501ba03040f1911d19fa04d41d4801500ad00360118757008a19ac00183f7002e09d44b6827312be0bc417e897f134e05fc3be800c80471d5c148829f04e623c40108047003d0086019801d09fd007e4af809711ad005606d81a48027000c013400d85220a6c1c3400b826647d2001c0230016003401581a70006207a006c023002619141fb84b50016057c00a802b001a25e48e4950d0172486c9fa80f5008100669c28f10801b008c00986450016057c00a802b001a07ac00f80bd0031007e1fb84b524364fd407a8113005e18bc49880f5096a007c01284751345003601180130c8a0fdc25a904f0016057c00a802b0042486c9fa907301ea5034089802f0c5e24c407a84b5003e0034012848508ee022c3e3906b162a2b6439e8b12803f110c00f402f9e0634149a494650019008601180130c8a002c0af8015005602f4a8680199dae3b94a768edc8027008c005815f002a004c0048021010e04e484591e3003200bc0a3838700b2033c01881eb25b63b5a018c9231196243c0cb87430e7a247c8228920805f0064011800b002a057c01591690c9e447c20784bd01350066011800b002a004c02c8009010e422c067801922d2154a00cc0230016005400980590012021c84580cf0272478c010815f070e47d41b88197119607ac96d8f488027008c00580130032) (q (ReplayFast.packedGroup 5 0xdc26180030056328c005959b000a5552007c139001b00cc004c013001a51d4004400d801241d402d800d001e004410e80310ffe3b740f581a2800b00140114007800e01e200dcc77004500660c48022802b31cc0114011a23e008a007c64d00450006000840e8007000c4c1400d800e008c012907500b6007c772904107ee192c79340098012003c003802300020e440128f190c9a447c006400fa23a00260008023004a002477c80c102660c02004c00928f6008a004c0230012009483a80650355002683a8f68800700040b680010006002420794808013000c0aa8033001200540094003800200b400182ef0021003600080188007008c008800f001a000425a800320ea006c010894d1e2d0086000894d06ad006e00d801f09ca495c76e401b800e3cb42728f1e801b00041b28011002e003c00f8647096a006c0068107002615ec2d89075020a008476d81eb265e24c407d8455007606ac167816b16fe17e2010c0130af610fc4a18460803f000400384b51e3213dc02585cf25e224c2007c017003e0fdc00783f2803f005c00f83650036004400080071e5a3c641fb83f30b5e1e8c79580790c961bbc04f8f26803f0fdc32680028037001c00086590cc61a843518cb1003649ac3c4864d0e1d006e003864919621394a328ca0802f004c0928007031200cc00e907518ee48d200ac1890039004602d801280170b341c340078e6a008c00f82190042069c0be80070016008c012800700360602003c023000e00260008054800f1cd4011801f034e00d4010821902fa002401280110286035c013800704920be411682508023000439a8023006a00840128040801300040118017002a004400480870037008400f821900461cd40d3817d006a422c014826e80230044010801f0432008c0d3817d0bda192c07780db005d0056008801f043200840d385ed0022007c10c87350b2a559a008c01f0432008c0108735034e05f42968529006a005400d8009037e021c0428157211600f406b8cd502e20504008403d8e6a1acc01e40158e6a008c00f81a7006a008410c817d01b643240ab8033002a0b24137401b8002008c010801f0432069c0be85290e6a006c0ab82e9212600fc1608017005100fe39a8023006a00f6010826e80370004011801f034e1494296803d0552065400d8093002e14b439a8529052a1acc011813f055200d4010800d01ae18b43e3838d0ba20f22017c6d1005e055a01bc00109ed0086000801f034e127401882190e6a01c4039805b0012008419882ef010e48a4121402b8052009c1658066803f000401180170056007c000802300aa0004011803f0e6a) (ReplayFast.packedGroup 1 0x13001a000400480190036005400e4001801200c400b800f001200c40008039000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39669 : (runProg 6 (evenMask 217) (s39669,get4 s39669 0) p39669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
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
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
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
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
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
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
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
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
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
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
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
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h34 h36 h38 h44 h70 h72 h74 h85 h88 h98 h102 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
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
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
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
  have good : Claims4 f s39669 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4024 u8 8) u72 72),Z7840,(R u1 Z9 1)⟩,⟨Z1035,(R Z4982 u42 42),Z1035,Z1035⟩,⟨(R u121 Z2096 121),(R Z5799 u42 42),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2837,Z7074,Z2837,Z2837⟩⟩,⟨⟨(R (R Z326 u5 5) u135 135),(R Z4584 u36 36),(R (R Z326 u5 5) u135 135),(R (R Z326 u5 5) u135 135)⟩,⟨Z1344,Z5174,Z1344,Z1344⟩,⟨(R Z2380 u102 102),Z6258,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z2955 57),Z7312,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z681,(R (R (R Z4774 u8 8) u36 36) u72 72),Z681,Z681⟩,⟨Z1509,Z5402,Z1509,Z1509⟩,⟨(R u57 Z2499 57),Z6606,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3202,Z7459,Z3202,Z3202⟩⟩,⟨⟨Z822,(R (R Z4851 u8 8) u72 72),Z822,Z822⟩,⟨(R Z1654 u88 88),(R Z5599 u42 42),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2681,Z6788,Z2681,Z2681⟩,⟨Z3309,Z7706,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4156 u42 42),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u21 Z1100 21),(R Z5022 u42 42),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2207,Z5857,Z2207,Z2207⟩,⟨(R u24 Z2866 24),Z7119,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z512,Z4660,Z512,Z512⟩,⟨(R u91 Z1387 91),Z5326,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,Z6332,Z2418,Z2418⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7365,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z724,(R (R Z4797 u8 8) u72 72),Z724,Z724⟩,⟨Z1537,Z5420,Z1537,Z1537⟩,⟨Z2568,Z6658,Z2568,Z2568⟩,⟨Z3245,Z7482,Z3245,Z3245⟩⟩,⟨⟨Z901,(R (R (R Z4870 u8 8) u42 42) u72 72),Z901,Z901⟩,⟨(R Z1812 u103 103),(R (R Z5663 u36 36) u42 42),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2697,Z6833,Z2697,Z2697⟩,⟨Z3570,Z7728,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4380,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1164 21),(R Z5078 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2278 37),Z6000,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2888,Z7147,Z2888,Z2888⟩⟩,⟨⟨(R u44 Z583 44),Z4724,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1421 91),Z5350,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2441 44),Z6388,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u57 Z3117 57),Z7388,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z764,(R (R Z4813 u8 8) u72 72),Z764,Z764⟩,⟨(R u27 Z1554 27),Z5490,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2616,Z6706,Z2616,Z2616⟩,⟨Z3270,Z7534,Z3270,Z3270⟩⟩,⟨⟨Z930,(R (R Z4894 u8 8) u72 72),Z930,Z930⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),Z5734,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165)⟩,⟨Z2764,Z6860,Z2764,Z2764⟩,⟨Z3828,Z7787,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4504,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 Z1216 24),Z5116,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z6116,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨(R u121 Z2934 121),Z7169,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u141 141),(R (R Z4749 u8 8) u72 72),(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨Z1483,(R (R Z5373 u36 36) u42 42),Z1483,Z1483⟩,⟨Z2464,Z6524,Z2464,Z2464⟩,⟨Z3175,Z7408,Z3175,Z3175⟩⟩,⟨⟨Z787,(R (R Z4830 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1597 91),Z5540,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2651,Z6764,Z2651,Z2651⟩,⟨Z3292,Z7557,Z3292,Z3292⟩⟩,⟨⟨(R u91 Z980 91),Z4914,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2019,(R (R Z5757 u36 36) u42 42),Z2019,Z2019⟩,⟨Z2794,Z6882,Z2794,Z2794⟩,⟨Z3879,Z7809,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4040 u8 8) u72 72),Z7844,(R u65 Z19 65)⟩,⟨(R Z1040 u88 88),(R Z4992 u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u121 Z2109 121),(R Z5813 u42 42),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2845,Z7079,Z2845,Z2845⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R Z4600 u42 42),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R Z1356 u74 74),Z5191,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2392,Z6282,Z2392,Z2392⟩,⟨(R u121 Z2976 121),Z7317,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z4785 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1513,Z5407,Z1513,Z1513⟩,⟨(R u121 Z2529 121),Z6614,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3206,Z7464,Z3206,Z3206⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4855 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1658 u88 88),Z5607,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2685,Z6792,Z2685,Z2685⟩,⟨Z3313,Z7710,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4244,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1108 24),Z5036,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2220 u108 108),Z5871,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2871,Z7124,Z2871,Z2871⟩⟩,⟨⟨(R u91 Z544 91),Z4676,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1391 91),Z5333,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2427,Z6340,Z2427,Z2427⟩,⟨(R u44 Z3069 44),Z7369,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z739,(R (R Z4801 u8 8) u72 72),Z739,Z739⟩,⟨Z1541,Z5431,Z1541,Z1541⟩,⟨Z2580,Z6668,Z2580,Z2580⟩,⟨Z3257,Z7486,Z3257,Z3257⟩⟩,⟨⟨(R (R Z909 u2 2) u146 146),(R (R (R Z4875 u8 8) u42 42) u72 72),(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨Z1850,Z5689,Z1850,Z1850⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6837,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3579,Z7732,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z4424,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5084,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z2307 101),Z6014,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2896,Z7151,Z2896,Z2896⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4734 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1425 91),Z5357,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2445,Z6398,Z2445,Z2445⟩,⟨(R u121 Z3137 121),Z7392,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z771,(R (R (R Z4817 u8 8) u42 42) u72 72),Z771,Z771⟩,⟨(R u27 Z1565 27),(R Z5512 u42 42),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2627,Z6732,Z2627,Z2627⟩,⟨Z3274,Z7538,Z3274,Z3274⟩⟩,⟨⟨Z934,(R (R Z4900 u8 8) u72 72),Z934,Z934⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z5741,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R (R Z2776 u38 38) u182 182),Z6870,(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩,⟨Z3837,Z7791,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4524,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u152 152),(R Z5128 u36 36),(R (R u24 (R Z1224 u8 8) 24) u152 152),(R (R u24 (R Z1224 u8 8) 24) u152 152)⟩,⟨Z2356,Z6138,Z2356,Z2356⟩,⟨(R u121 Z2940 121),Z7293,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z648,(R (R Z4754 u8 8) u72 72),Z648,Z648⟩,⟨(R Z1497 u85 85),(R Z5378 u36 36),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2471,Z6572,Z2471,Z2471⟩,⟨Z3183,Z7436,Z3183,Z3183⟩⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R (R Z4838 u8 8) u72 72),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R u24 Z1614 24),(R Z5547 u36 36),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2658,Z6771,Z2658,Z2658⟩,⟨Z3296,Z7561,Z3296,Z3296⟩⟩,⟨⟨(R u24 Z995 24),Z4930,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),(R Z5771 u36 36),(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨(R Z2803 u102 102),Z7057,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨(R (R Z3976 u8 8) u72 72),Z7813,(R (R Z3976 u8 8) u72 72),(R (R Z3976 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4088 u42 42),Z7848,(R u65 Z25 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),Z5005,(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R u21 (R Z1065 u5 5) 21) u149 149)⟩,⟨(R (R Z2166 u74 74) u108 108),Z5839,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R Z2855 u103 103),Z7086,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u65 Z443 65),Z4624,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1378 91),Z5313,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2404 u175 175),Z6306,(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨(R u121 Z2980 121),Z7347,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u70 Z705 70),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1517,Z5412,Z1517,Z1517⟩,⟨(R u34 Z2551 34),Z6619,(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3210,Z7474,Z3210,Z3210⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1765,Z5649,Z1765,Z1765⟩,⟨Z2689,Z6800,Z2689,Z2689⟩,⟨Z3339,Z7720,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4292,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1139,Z5060,Z1139,Z1139⟩,⟨(R u44 Z2230 44),Z5970,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u24 Z2875 24),Z7137,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u91 Z554 91),Z4692,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1395 27),Z5338,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2433 u103 103),Z6348,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3099 u108 108),Z7374,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z753,(R (R Z4805 u8 8) u72 72),Z753,Z753⟩,⟨Z1545,Z5450,Z1545,Z1545⟩,⟨Z2589,Z6680,Z2589,Z2589⟩,⟨Z3262,Z7514,Z3262,Z3262⟩⟩,⟨⟨Z920,(R (R Z4881 u8 8) u72 72),Z920,Z920⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5714 u36 36),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u101 Z2729 101),Z6851,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3619,Z7773,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u36 36) u132 132),Z4444,(R (R (R Z166 u8 8) u36 36) u132 132),(R (R (R Z166 u8 8) u36 36) u132 132)⟩,⟨(R u24 Z1202 24),Z5088,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u101 Z2316 101),Z6022,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z2907 u88 88),Z7161,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4739 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1429 91),(R Z5363 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2449,Z6502,Z2449,Z2449⟩,⟨(R u121 Z3144 121),Z7396,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z775,(R (R Z4822 u8 8) u72 72),Z775,Z775⟩,⟨(R u91 Z1580 91),(R Z5523 u42 42),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2641,Z6739,Z2641,Z2641⟩,⟨Z3278,Z7543,Z3278,Z3278⟩⟩,⟨⟨(R u27 Z954 27),Z4904,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1962 37),Z5748,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2780,Z6874,Z2780,Z2780⟩,⟨Z3860,Z7795,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),Z4540,(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5141,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2365,Z6154,Z2365,Z2365⟩,⟨(R u121 Z2944 121),Z7301,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z669 u69 69),(R (R (R Z4759 u8 8) u42 42) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1501,(R Z5382 u42 42),Z1501,Z1501⟩,⟨Z2481,Z6584,Z2481,Z2481⟩,⟨Z3193,Z7441,Z3193,Z3193⟩⟩,⟨⟨Z806,(R (R Z4843 u8 8) u72 72),Z806,Z806⟩,⟨(R u24 Z1626 24),(R Z5555 u42 42),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R (R Z2670 u36 36) u180 180),Z6776,(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩,⟨Z3300,Z7566,Z3300,Z3300⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4943 u42 42),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R Z2058 u102 102) u103 103),(R Z5780 u36 36),(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨Z2811,Z7063,Z2811,Z2811⟩,⟨(R (R Z3992 u8 8) u72 72),Z7817,(R (R Z3992 u8 8) u72 72),(R (R Z3992 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4104,Z7852,(R u65 Z33 65)⟩,⟨Z1095,(R Z5014 u36 36),Z1095,Z1095⟩,⟨Z2170,Z5851,Z2170,Z2170⟩,⟨Z2860,Z7091,Z2860,Z2860⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),Z4640,(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1382 91),(R Z5317 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2411,Z6320,Z2411,Z2411⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7351,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z4793 u8 8) u72 72),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R Z1524 u158 158),Z5416,(R Z1524 u158 158),(R Z1524 u158 158)⟩,⟨(R u34 Z2558 34),Z6626,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3234,Z7478,Z3234,Z3234⟩⟩,⟨⟨(R u65 Z872 65),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z5659,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨Z2693,Z6804,Z2693,Z2693⟩,⟨Z3515,Z7724,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4312,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,Z5073,Z1148,Z1148⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z5986,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨(R u24 Z2879 24),Z7142,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨Z565,Z4708,Z565,Z565⟩,⟨(R u27 Z1400 27),(R Z5342 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2437,Z6370,Z2437,Z2437⟩,⟨(R Z3103 u108 108),Z7384,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z758,(R (R Z4809 u8 8) u72 72),Z758,Z758⟩,⟨Z1549,(R Z5466 u36 36),Z1549,Z1549⟩,⟨(R Z2593 u98 98),Z6694,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3266,Z7520,Z3266,Z3266⟩⟩,⟨⟨Z926,(R (R Z4888 u8 8) u72 72),Z926,Z926⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5721 u42 42),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u101 Z2740 101),Z6855,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3780,Z7783,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z177,Z4460,Z177,Z177⟩,⟨(R u24 Z1208 24),(R Z5093 u42 42),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2325,Z6108,Z2325,Z2325⟩,⟨(R u121 Z2930 121),Z7165,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z628,(R (R Z4743 u8 8) u72 72),Z628,Z628⟩,⟨(R u21 Z1455 21),Z5369,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u44 Z2453 44),Z6514,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3158,Z7403,Z3158,Z3158⟩⟩,⟨⟨Z780,(R (R Z4826 u8 8) u72 72),Z780,Z780⟩,⟨(R u91 Z1590 91),(R Z5532 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2646,Z6744,Z2646,Z2646⟩,⟨Z3282,Z7553,Z3282,Z3282⟩⟩,⟨⟨(R u91 Z971 91),Z4910,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1972 37),Z5752,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2786,Z6878,Z2786,Z2786⟩,⟨Z3873,Z7805,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u5 5) u8 8) u135 135),(R (R Z4556 u36 36) u42 42),(R (R (R Z321 u5 5) u8 8) u135 135),(R (R (R Z321 u5 5) u8 8) u135 135)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5155 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2374,Z6166,Z2374,Z2374⟩,⟨(R u57 Z2948 57),Z7305,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z674,(R (R Z4767 u8 8) u72 72),Z674,Z674⟩,⟨Z1505,Z5397,Z1505,Z1505⟩,⟨Z2485,Z6592,Z2485,Z2485⟩,⟨Z3198,Z7455,Z3198,Z3198⟩⟩,⟨⟨Z813,(R (R Z4847 u8 8) u72 72),Z813,Z813⟩,⟨Z1644,Z5584,Z1644,Z1644⟩,⟨Z2676,Z6782,Z2676,Z2676⟩,⟨Z3304,Z7701,Z3304,Z3304⟩⟩,⟨⟨Z1025,(R Z4957 u42 42),Z1025,Z1025⟩,⟨(R (R Z2062 u72 72) u103 103),(R Z5792 u42 42),(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨(R Z2830 u183 183),Z7067,(R Z2830 u183 183),(R Z2830 u183 183)⟩,⟨(R (R Z4008 u8 8) u72 72),Z7836,(R (R Z4008 u8 8) u72 72),(R (R Z4008 u8 8) u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4028 u8 8) u72 72),Z7841,(R u1 Z10 1)⟩,⟨(R Z1036 u88 88),Z4984,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u121 Z2100 121),(R Z5800 u42 42),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2839,Z7076,Z2839,Z2839⟩⟩,⟨⟨Z343,(R Z4588 u36 36),Z343,Z343⟩,⟨Z1351,Z5179,Z1351,Z1351⟩,⟨(R Z2381 u102 102),Z6262,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z2973 121),Z7314,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z683 10),(R (R Z4780 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1510,Z5403,Z1510,Z1510⟩,⟨(R u121 Z2516 121),Z6607,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3203,Z7460,Z3203,Z3203⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4852 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1655,Z5604,Z1655,Z1655⟩,⟨Z2682,Z6789,Z2682,Z2682⟩,⟨Z3310,Z7707,Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z88,Z4180,Z88,Z88⟩,⟨(R u21 Z1102 21),(R Z5025 u42 42),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2214,Z5863,Z2214,Z2214⟩,⟨Z2867,Z7120,Z2867,Z2867⟩⟩,⟨⟨(R u27 Z518 27),Z4664,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1388 91),Z5327,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2420,Z6334,Z2420,Z2420⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7366,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z726,(R (R Z4798 u8 8) u72 72),Z726,Z726⟩,⟨Z1538,(R Z5421 u36 36),Z1538,Z1538⟩,⟨Z2571,Z6662,Z2571,Z2571⟩,⟨Z3246,Z7483,Z3246,Z3246⟩⟩,⟨⟨(R (R Z904 u2 2) u146 146),(R (R (R Z4872 u8 8) u42 42) u72 72),(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,⟨(R Z1813 u103 103),(R Z5670 u36 36),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2699,Z6834,Z2699,Z2699⟩,⟨Z3572,Z7729,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4408,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1193,(R Z5079 u42 42),Z1193,Z1193⟩,⟨(R u37 Z2285 37),Z6006,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2890,Z7148,Z2890,Z2890⟩⟩,⟨⟨Z596,Z4728,Z596,Z596⟩,⟨(R u91 Z1422 91),Z5352,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2442 44),Z6390,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u57 Z3118 57),Z7389,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z765,(R (R Z4814 u8 8) u72 72),Z765,Z765⟩,⟨(R u27 Z1558 27),Z5509,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2621,Z6708,Z2621,Z2621⟩,⟨Z3271,Z7535,Z3271,Z3271⟩⟩,⟨⟨Z931,(R (R Z4895 u8 8) u72 72),Z931,Z931⟩,⟨(R u101 Z1898 101),Z5735,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2766,Z6861,Z2766,Z2766⟩,⟨Z3829,Z7788,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4508,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u24 Z1219 24),(R Z5117 u36 36),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R (R Z2353 u38 38) u174 174),Z6126,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨(R u121 Z2935 121),Z7170,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u141 141),(R (R Z4751 u8 8) u72 72),(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨(R Z1494 u85 85),(R Z5375 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2465,Z6526,Z2465,Z2465⟩,⟨Z3178,Z7409,Z3178,Z3178⟩⟩,⟨⟨Z789,(R (R Z4832 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1598 91),(R (R Z5542 u36 36) u42 42),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2652,Z6765,Z2652,Z2652⟩,⟨Z3293,Z7558,Z3293,Z3293⟩⟩,⟨⟨(R u91 Z982 91),Z4917,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),(R Z5761 u36 36),(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,⟨Z2797,Z6883,Z2797,Z2797⟩,⟨Z3880,Z7810,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4044 u8 8) u72 72),Z7845,(R u65 Z21 65)⟩,⟨(R Z1041 u88 88),Z4994,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2112,(R Z5816 u42 42),Z2112,Z2112⟩,⟨Z2847,Z7080,Z2847,Z2847⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z4608 u42 42),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1357 u74 74),Z5196,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2398,Z6284,Z2398,Z2398⟩,⟨(R u121 Z2977 121),Z7318,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u70 Z699 70),(R (R Z4786 u8 8) u72 72),(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1514,Z5408,Z1514,Z1514⟩,⟨(R u121 Z2532 121),Z6616,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3207,Z7465,Z3207,Z3207⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4856 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5615 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2686,Z6795,Z2686,Z2686⟩,⟨Z3314,Z7711,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4252,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1110 24),Z5043,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R Z2221 u108 108),Z5958,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u24 Z2872 24),Z7125,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u91 Z546 91),Z4680,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1392 91),Z5334,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2429 u103 103),Z6342,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3074,Z7371,Z3074,Z3074⟩⟩,⟨⟨Z747,(R (R Z4802 u8 8) u72 72),Z747,Z747⟩,⟨Z1542,Z5432,Z1542,Z1542⟩,⟨Z2582,Z6674,Z2582,Z2582⟩,⟨Z3258,Z7487,Z3258,Z3258⟩⟩,⟨⟨Z910,(R (R Z4876 u8 8) u72 72),Z910,Z910⟩,⟨Z1851,Z5691,Z1851,Z1851⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6838,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3589,Z7770,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z4428,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5085,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z2310 101),Z6016,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2897,Z7158,Z2897,Z2897⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4735 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1426 91),Z5360,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2446 44),Z6498,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u121 Z3138 121),Z7393,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z772,(R (R Z4819 u8 8) u72 72),Z772,Z772⟩,⟨(R u27 Z1566 27),Z5518,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2630,Z6733,Z2630,Z2630⟩,⟨Z3275,Z7540,Z3275,Z3275⟩⟩,⟨⟨Z935,(R (R Z4901 u8 8) u72 72),Z935,Z935⟩,⟨(R u37 Z1959 37),Z5745,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2777 u38 38) u182 182),Z6871,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩,⟨Z3841,Z7792,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),Z4528,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u152 152),Z5134,(R (R u24 (R Z1225 u8 8) 24) u152 152),(R (R u24 (R Z1225 u8 8) 24) u152 152)⟩,⟨Z2358,Z6140,Z2358,Z2358⟩,⟨(R u121 Z2941 121),Z7296,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4756 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1498 u85 85),(R Z5379 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2475,Z6578,Z2475,Z2475⟩,⟨Z3186,Z7438,Z3186,Z3186⟩⟩,⟨⟨(R (R Z801 u8 8) u144 144),(R (R (R Z4839 u8 8) u36 36) u72 72),(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨(R u24 Z1620 24),(R Z5548 u36 36),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2660,Z6773,Z2660,Z2660⟩,⟨Z3297,Z7562,Z3297,Z3297⟩⟩,⟨⟨(R u24 Z1001 24),Z4938,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u168 168),(R Z5772 u36 36),(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R (R Z2036 u8 8) u36 36) u168 168)⟩,⟨(R Z2804 u102 102),Z7059,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨(R (R Z3980 u8 8) u72 72),Z7814,(R (R Z3980 u8 8) u72 72),(R (R Z3980 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4092,Z7849,(R u65 Z26 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u149 149),Z5006,(R (R u21 (R Z1066 u5 5) 21) u149 149),(R (R u21 (R Z1066 u5 5) 21) u149 149)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z5847,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R Z2856 u103 103),Z7087,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u65 Z450 65),Z4628,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1379 91),Z5314,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2406 u175 175),Z6314,(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨(R u121 Z2981 121),Z7348,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u70 Z706 70),(R (R (R Z4790 u8 8) u42 42) u72 72),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1518,Z5413,Z1518,Z1518⟩,⟨(R u34 Z2553 34),Z6620,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3211,Z7475,Z3211,Z3211⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1782,(R Z5653 u36 36),Z1782,Z1782⟩,⟨Z2690,Z6801,Z2690,Z2690⟩,⟨Z3341,Z7721,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4300,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u70 Z1140 70),Z5062,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u44 Z2233 44),Z5971,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2876,Z7139,Z2876,Z2876⟩⟩,⟨⟨(R u91 Z555 91),Z4696,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1396 27),Z5339,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2434 u103 103),Z6358,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3100,Z7375,Z3100,Z3100⟩⟩,⟨⟨Z754,(R (R Z4806 u8 8) u72 72),Z754,Z754⟩,⟨Z1546,Z5452,Z1546,Z1546⟩,⟨(R Z2590 u98 98),Z6682,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3263,Z7516,Z3263,Z3263⟩⟩,⟨⟨Z921,(R (R Z4885 u8 8) u72 72),Z921,Z921⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5715 u36 36),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u101 Z2732 101),Z6852,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3620,Z7774,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z4448,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u24 Z1203 24),Z5089,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u101 Z2317 101),Z6024,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z2908 u88 88),Z7162,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z618,(R (R Z4740 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1430 91),(R Z5364 u42 42),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2450,Z6503,Z2450,Z2450⟩,⟨(R u121 Z3149 121),Z7397,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z776,(R (R Z4823 u8 8) u72 72),Z776,Z776⟩,⟨(R u91 Z1584 91),Z5528,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2642,Z6740,Z2642,Z2642⟩,⟨Z3279,Z7544,Z3279,Z3279⟩⟩,⟨⟨(R u91 Z964 91),Z4907,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1969 37),Z5749,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2781,Z6875,Z2781,Z2781⟩,⟨Z3861,Z7796,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),Z4544,(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5143,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2367,Z6158,Z2367,Z2367⟩,⟨(R u121 Z2945 121),Z7302,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4761 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1502,(R Z5383 u42 42),Z1502,Z1502⟩,⟨(R Z2482 u108 108),Z6586,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3194,Z7442,Z3194,Z3194⟩⟩,⟨⟨Z807,(R (R Z4844 u8 8) u72 72),Z807,Z807⟩,⟨Z1629,Z5578,Z1629,Z1629⟩,⟨(R (R Z2673 u36 36) u180 180),Z6777,(R (R Z2673 u36 36) u180 180),(R (R Z2673 u36 36) u180 180)⟩,⟨Z3301,Z7697,Z3301,Z3301⟩⟩,⟨⟨Z1013,Z4946,Z1013,Z1013⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R Z5782 u36 36),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2813,Z7064,Z2813,Z2813⟩,⟨(R (R Z3996 u8 8) u72 72),Z7833,(R (R Z3996 u8 8) u72 72),(R (R Z3996 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4108,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u24 (R u21 Z1096 21) 24),(R Z5017 u36 36),(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u44 Z2172 44),Z5852,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2861,Z7092,Z2861,Z2861⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),Z4648,(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1383 91),(R Z5318 u42 42),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2412,Z6326,Z2412,Z2412⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7352,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z713,(R (R Z4794 u8 8) u72 72),Z713,Z713⟩,⟨Z1528,Z5417,Z1528,Z1528⟩,⟨(R u34 Z2560 34),Z6654,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3236,Z7479,Z3236,Z3236⟩⟩,⟨⟨(R Z878 u85 85),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1799,Z5660,Z1799,Z1799⟩,⟨Z2694,Z6805,Z2694,Z2694⟩,⟨Z3563,Z7725,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4348,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5075,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),Z5994,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,⟨Z2880,Z7143,Z2880,Z2880⟩⟩,⟨⟨(R u10 Z576 10),Z4712,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1401 27),Z5345,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2438,Z6372,Z2438,Z2438⟩,⟨Z3105,Z7385,Z3105,Z3105⟩⟩,⟨⟨Z759,(R (R Z4810 u8 8) u72 72),Z759,Z759⟩,⟨Z1550,(R Z5474 u42 42),Z1550,Z1550⟩,⟨Z2594,Z6698,Z2594,Z2594⟩,⟨Z3267,Z7521,Z3267,Z3267⟩⟩,⟨⟨Z927,(R (R Z4889 u8 8) u72 72),Z927,Z927⟩,⟨(R u37 Z1879 37),(R Z5723 u42 42),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2748 u85 85),Z6857,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3783,Z7784,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z181,Z4464,Z181,Z181⟩,⟨(R u24 Z1210 24),(R Z5106 u42 42),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2329,Z6110,Z2329,Z2329⟩,⟨(R u121 Z2931 121),Z7166,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u141 141),(R (R Z4744 u8 8) u72 72),(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨(R u21 Z1461 21),Z5370,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u44 Z2454 44),Z6516,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3172,Z7405,Z3172,Z3172⟩⟩,⟨⟨Z781,(R (R Z4827 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1591 91),Z5537,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2647,Z6745,Z2647,Z2647⟩,⟨Z3283,Z7554,Z3283,Z3283⟩⟩,⟨⟨(R u91 Z973 91),(R Z4911 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1973 37),(R (R Z5753 u36 36) u42 42),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2788,Z6879,Z2788,Z2788⟩,⟨Z3874,Z7806,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),(R Z4564 u36 36),(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨Z1307,(R Z5161 u42 42),Z1307,Z1307⟩,⟨(R Z2376 u102 102),Z6234,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z2950 57),Z7306,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z675,(R (R Z4768 u8 8) u72 72),Z675,Z675⟩,⟨Z1506,Z5399,Z1506,Z1506⟩,⟨(R Z2486 u108 108),Z6596,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3199,Z7456,Z3199,Z3199⟩⟩,⟨⟨Z815,(R (R Z4848 u8 8) u72 72),Z815,Z815⟩,⟨Z1648,Z5587,Z1648,Z1648⟩,⟨Z2677,Z6784,Z2677,Z2677⟩,⟨Z3305,Z7702,Z3305,Z3305⟩⟩,⟨⟨Z1029,Z4968,Z1029,Z1029⟩,⟨(R u57 Z2076 57),(R Z5793 u42 42),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2833,Z7068,Z2833,Z2833⟩,⟨(R (R (R Z4012 u8 8) u36 36) u72 72),Z7837,(R (R (R Z4012 u8 8) u36 36) u72 72),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4032 u8 8) u72 72),Z7842,(R u1 Z15 1)⟩,⟨(R Z1037 u88 88),Z4988,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u121 Z2102 121),(R Z5805 u42 42),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2841,Z7077,Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R Z4592 u42 42),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R Z1354 u74 74),Z5180,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2382,Z6264,Z2382,Z2382⟩,⟨(R u121 Z2974 121),Z7315,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z684 10),(R (R Z4782 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1511,Z5404,Z1511,Z1511⟩,⟨(R u121 Z2519 121),Z6610,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3204,Z7462,Z3204,Z3204⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4853 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1656 u88 88),Z5605,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2683,Z6790,Z2683,Z2683⟩,⟨Z3311,Z7708,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4184,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1104 21),(R Z5026 u42 42),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z2217 u108 108),Z5869,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u24 Z2868 24),Z7122,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R u27 Z531 27),Z4668,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1389 91),Z5328,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2421,Z6336,Z2421,Z2421⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7367,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z728,(R (R Z4799 u8 8) u72 72),Z728,Z728⟩,⟨Z1539,(R Z5422 u42 42),Z1539,Z1539⟩,⟨Z2574,Z6664,Z2574,Z2574⟩,⟨Z3247,Z7484,Z3247,Z3247⟩⟩,⟨⟨(R (R Z906 u2 2) u146 146),(R (R (R Z4873 u8 8) u42 42) u72 72),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R Z1814 u103 103),(R Z5676 u42 42),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2700,Z6835,Z2700,Z2700⟩,⟨Z3574,Z7730,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z139,Z4412,Z139,Z139⟩,⟨Z1194,Z5081,Z1194,Z1194⟩,⟨(R u37 Z2291 37),Z6008,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2891,Z7149,Z2891,Z2891⟩⟩,⟨⟨Z608,Z4732,Z608,Z608⟩,⟨(R u91 Z1423 91),(R Z5353 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2443,Z6392,Z2443,Z2443⟩,⟨(R u121 Z3132 121),Z7390,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z768,(R (R Z4815 u8 8) u72 72),Z768,Z768⟩,⟨(R u27 Z1559 27),Z5510,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2623,Z6710,Z2623,Z2623⟩,⟨Z3272,Z7536,Z3272,Z3272⟩⟩,⟨⟨Z932,(R (R Z4898 u8 8) u72 72),Z932,Z932⟩,⟨(R u101 Z1899 101),Z5736,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2768,Z6862,Z2768,Z2768⟩,⟨Z3830,Z7789,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4512,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R u24 (R Z1222 u8 8) 24) u152 152),Z5123,(R (R u24 (R Z1222 u8 8) 24) u152 152),(R (R u24 (R Z1222 u8 8) 24) u152 152)⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z6134,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨(R u121 Z2938 121),Z7171,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z645,(R (R Z4752 u8 8) u72 72),Z645,Z645⟩,⟨(R Z1495 u85 85),(R Z5376 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2469,Z6528,Z2469,Z2469⟩,⟨Z3180,Z7410,Z3180,Z3180⟩⟩,⟨⟨Z796,(R (R Z4834 u8 8) u72 72),Z796,Z796⟩,⟨Z1606,(R Z5545 u36 36),Z1606,Z1606⟩,⟨Z2654,Z6768,Z2654,Z2654⟩,⟨Z3294,Z7559,Z3294,Z3294⟩⟩,⟨⟨Z985,Z4918,Z985,Z985⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R Z5765 u36 36),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R Z2800 u102 102),Z7053,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3881,Z7811,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4048 u8 8) u72 72),Z7846,(R u65 Z22 65)⟩,⟨(R u21 Z1053 21),(R Z5002 u36 36),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5822,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2850,Z7081,Z2850,Z2850⟩⟩,⟨⟨Z406,(R Z4612 u42 42),Z406,Z406⟩,⟨(R Z1358 u74 74),Z5206,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2401,Z6294,Z2401,Z2401⟩,⟨(R u121 Z2978 121),Z7344,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z700,(R (R Z4787 u8 8) u72 72),Z700,Z700⟩,⟨Z1515,Z5409,Z1515,Z1515⟩,⟨Z2537,Z6617,Z2537,Z2537⟩,⟨Z3208,Z7466,Z3208,Z3208⟩⟩,⟨⟨Z830,(R (R Z4857 u8 8) u72 72),Z830,Z830⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5621 u42 42),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2687,Z6797,Z2687,Z2687⟩,⟨Z3315,Z7718,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4272,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1113,Z5044,Z1113,Z1113⟩,⟨Z2222,Z5966,Z2222,Z2222⟩,⟨Z2873,Z7126,Z2873,Z2873⟩⟩,⟨⟨(R u91 Z548 91),Z4684,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1393 91),Z5335,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2430 u103 103),Z6344,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3089,Z7372,Z3089,Z3089⟩⟩,⟨⟨Z751,(R (R (R Z4803 u8 8) u36 36) u72 72),Z751,Z751⟩,⟨Z1543,Z5441,Z1543,Z1543⟩,⟨Z2585,Z6676,Z2585,Z2585⟩,⟨Z3259,Z7488,Z3259,Z3259⟩⟩,⟨⟨Z914,(R (R Z4877 u8 8) u72 72),Z914,Z914⟩,⟨Z1854,Z5696,Z1854,Z1854⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6848,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3593,Z7771,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R Z4432 u36 36),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5086,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z2311 101),Z6018,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2899,Z7159,Z2899,Z2899⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4736 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1427 91),Z5361,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2447 44),Z6500,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u121 Z3142 121),Z7394,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z773,(R (R Z4820 u8 8) u72 72),Z773,Z773⟩,⟨(R u27 Z1571 27),Z5519,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2632,Z6734,Z2632,Z2632⟩,⟨Z3276,Z7541,Z3276,Z3276⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4902 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1960 37),Z5746,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2778 u38 38) u182 182),Z6872,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩,⟨Z3858,Z7793,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z4532,(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u152 152),(R Z5139 u42 42),(R (R u24 (R Z1227 u8 8) 24) u152 152),(R (R u24 (R Z1227 u8 8) 24) u152 152)⟩,⟨Z2359,Z6146,Z2359,Z2359⟩,⟨(R u121 Z2942 121),Z7298,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4757 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1499 u85 85),(R Z5380 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2476,Z6580,Z2476,Z2476⟩,⟨Z3187,Z7439,Z3187,Z3187⟩⟩,⟨⟨(R (R Z803 u8 8) u144 144),(R (R (R Z4840 u8 8) u42 42) u72 72),(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨(R u24 Z1621 24),(R Z5552 u42 42),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2662,Z6774,Z2662,Z2662⟩,⟨Z3298,Z7563,Z3298,Z3298⟩⟩,⟨⟨(R u24 Z1002 24),Z4939,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R Z5774 u36 36),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R Z2805 u102 102),Z7060,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨(R (R Z3984 u8 8) u72 72),Z7815,(R (R Z3984 u8 8) u72 72),(R (R Z3984 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4096,Z7850,(R u65 Z27 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R Z5012 u36 36) u42 42),(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R u21 (R Z1067 u5 5) 21) u149 149)⟩,⟨(R (R Z2168 u74 74) u98 98),Z5849,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R Z2857 u103 103),Z7089,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z455 u74 74),Z4632,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1380 91),Z5315,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2407 u175 175),Z6316,(R Z2407 u175 175),(R Z2407 u175 175)⟩,⟨(R u121 Z2982 121),Z7349,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z707,(R (R Z4791 u8 8) u72 72),Z707,Z707⟩,⟨Z1519,Z5414,Z1519,Z1519⟩,⟨Z2554,Z6622,Z2554,Z2554⟩,⟨Z3219,Z7476,Z3219,Z3219⟩⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),(R Z5654 u42 42),(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨Z2691,Z6802,Z2691,Z2691⟩,⟨Z3465,Z7722,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4304,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u70 Z1141 70),(R Z5064 u42 42),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u44 Z2242 44),Z5972,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u24 Z2877 24),Z7140,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u91 Z557 91),Z4700,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1398 27),Z5340,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2435,Z6366,Z2435,Z2435⟩,⟨(R Z3101 u108 108),Z7376,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z755,(R (R Z4807 u8 8) u72 72),Z755,Z755⟩,⟨Z1547,Z5460,Z1547,Z1547⟩,⟨(R Z2591 u98 98),Z6688,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3264,Z7517,Z3264,Z3264⟩⟩,⟨⟨Z922,(R (R Z4886 u8 8) u72 72),Z922,Z922⟩,⟨(R Z1867 u98 98),(R Z5717 u42 42),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u101 Z2734 101),Z6853,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3763,Z7775,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z175,Z4452,Z175,Z175⟩,⟨(R u24 Z1205 24),Z5090,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u101 Z2320 101),Z6026,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z2909 u88 88),Z7163,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z621,(R (R (R Z4741 u8 8) u36 36) u72 72),Z621,Z621⟩,⟨Z1446,Z5366,Z1446,Z1446⟩,⟨Z2451,Z6504,Z2451,Z2451⟩,⟨(R u121 Z3150 121),Z7400,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z777,(R (R Z4824 u8 8) u72 72),Z777,Z777⟩,⟨(R u91 Z1585 91),Z5529,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2644,Z6742,Z2644,Z2644⟩,⟨Z3280,Z7545,Z3280,Z3280⟩⟩,⟨⟨(R u91 Z967 91),Z4908,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1970 37),Z5750,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2783,Z6876,Z2783,Z2783⟩,⟨Z3862,Z7803,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z4548,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5144,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2368,Z6160,Z2368,Z2368⟩,⟨Z2946,Z7303,Z2946,Z2946⟩⟩,⟨⟨Z671,(R (R Z4764 u8 8) u72 72),Z671,Z671⟩,⟨Z1503,(R Z5384 u42 42),Z1503,Z1503⟩,⟨(R Z2483 u108 108),Z6588,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3195,Z7443,Z3195,Z3195⟩⟩,⟨⟨Z809,(R (R Z4845 u8 8) u72 72),Z809,Z809⟩,⟨Z1635,Z5579,Z1635,Z1635⟩,⟨Z2674,Z6778,Z2674,Z2674⟩,⟨Z3302,Z7699,Z3302,Z3302⟩⟩,⟨⟨Z1018,Z4952,Z1018,Z1018⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R Z5786 u36 36),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨Z2815,Z7065,Z2815,Z2815⟩,⟨(R (R Z4000 u8 8) u72 72),Z7834,(R (R Z4000 u8 8) u72 72),(R (R Z4000 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4112,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u24 (R u21 Z1097 21) 24),(R Z5018 u36 36),(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u44 Z2175 44),Z5853,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2862,Z7093,Z2862,Z2862⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),Z4652,(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1384 91),Z5320,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2414,Z6328,Z2414,Z2414⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7362,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z4795 u8 8) u72 72),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1534,Z5418,Z1534,Z1534⟩,⟨(R u34 Z2561 34),Z6655,(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3239,Z7480,Z3239,Z3239⟩⟩,⟨⟨Z883,(R (R (R Z4868 u8 8) u42 42) u72 72),Z883,Z883⟩,⟨Z1801,Z5661,Z1801,Z1801⟩,⟨Z2695,Z6830,Z2695,Z2695⟩,⟨Z3564,Z7726,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4356,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5076,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z5996,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨Z2886,Z7144,Z2886,Z2886⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4716,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u27 Z1403 27),Z5348,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2439,Z6378,Z2439,Z2439⟩,⟨(R u57 Z3106 57),Z7386,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z760,(R (R Z4811 u8 8) u72 72),Z760,Z760⟩,⟨Z1551,(R Z5477 u42 42),Z1551,Z1551⟩,⟨Z2600,Z6702,Z2600,Z2600⟩,⟨Z3268,Z7531,Z3268,Z3268⟩⟩,⟨⟨Z928,(R (R Z4890 u8 8) u72 72),Z928,Z928⟩,⟨(R u37 Z1880 37),(R Z5724 u42 42),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,Z6858,Z2753,Z2753⟩,⟨Z3787,Z7785,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z182,Z4468,Z182,Z182⟩,⟨(R u24 Z1212 24),Z5111,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2345,Z6112,Z2345,Z2345⟩,⟨(R u121 Z2932 121),Z7167,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u141 141),(R (R Z4745 u8 8) u72 72),(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R u21 Z1467 21),Z5371,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2455,Z6518,Z2455,Z2455⟩,⟨Z3173,Z7406,Z3173,Z3173⟩⟩,⟨⟨Z783,(R (R (R Z4828 u8 8) u36 36) u72 72),Z783,Z783⟩,⟨(R u91 Z1592 91),Z5538,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2648,Z6746,Z2648,Z2648⟩,⟨Z3284,Z7555,Z3284,Z3284⟩⟩,⟨⟨(R u91 Z977 91),(R Z4912 u42 42),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1974 37),(R (R Z5754 u36 36) u42 42),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2790,Z6880,Z2790,Z2790⟩,⟨Z3875,Z7807,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),(R Z4576 u36 36),(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R u10 Z1324 10),(R Z5163 u42 42),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2377 u102 102),Z6236,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z2951 57),Z7309,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z677 10),(R (R Z4770 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1507,Z5400,Z1507,Z1507⟩,⟨(R Z2487 u108 108),Z6598,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3200,Z7457,Z3200,Z3200⟩⟩,⟨⟨Z816,(R (R (R Z4849 u8 8) u36 36) u72 72),Z816,Z816⟩,⟨Z1651,(R Z5588 u36 36),Z1651,Z1651⟩,⟨Z2679,Z6785,Z2679,Z2679⟩,⟨Z3306,Z7703,Z3306,Z3306⟩⟩,⟨⟨Z1030,(R Z4970 u42 42),Z1030,Z1030⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),(R Z5797 u42 42),(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,⟨Z2834,Z7071,Z2834,Z2834⟩,⟨(R (R (R Z4016 u8 8) u42 42) u72 72),Z7838,(R (R (R Z4016 u8 8) u42 42) u72 72),(R (R (R Z4016 u8 8) u42 42) u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),(R (R Z4036 u8 8) u72 72),Z7843,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129)⟩,⟨(R Z1038 u88 88),Z4991,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u121 Z2106 121),(R Z5812 u42 42),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2843,Z7078,Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R Z4596 u42 42),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1355,Z5187,Z1355,Z1355⟩,⟨Z2389,Z6278,Z2389,Z2389⟩,⟨(R u121 Z2975 121),Z7316,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z687,(R (R Z4784 u8 8) u72 72),Z687,Z687⟩,⟨Z1512,Z5405,Z1512,Z1512⟩,⟨(R u121 Z2525 121),Z6612,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3205,Z7463,Z3205,Z3205⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4854 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1657 u88 88),Z5606,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2684,Z6791,Z2684,Z2684⟩,⟨Z3312,Z7709,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4240,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1106 24),(R Z5027 u42 42),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z2219 u108 108),Z5870,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u24 Z2869 24),Z7123,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u91 Z541 91),Z4672,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1390 91),Z5329,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2424,Z6338,Z2424,Z2424⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7368,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z733,(R (R Z4800 u8 8) u72 72),Z733,Z733⟩,⟨Z1540,Z5427,Z1540,Z1540⟩,⟨Z2578,Z6666,Z2578,Z2578⟩,⟨Z3251,Z7485,Z3251,Z3251⟩⟩,⟨⟨(R (R Z908 u2 2) u146 146),(R (R (R Z4874 u8 8) u42 42) u72 72),(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R Z1817 u103 103),(R Z5678 u42 42),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u37 Z2703 37),Z6836,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3575,Z7731,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z4416,Z141,Z141⟩,⟨(R (R Z1195 u85 85) u88 88),Z5082,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z2304 101),Z6010,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2893,Z7150,Z2893,Z2893⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4733 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1424 91),Z5356,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2444,Z6394,Z2444,Z2444⟩,⟨(R u121 Z3136 121),Z7391,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z770,(R (R (R Z4816 u8 8) u36 36) u72 72),Z770,Z770⟩,⟨(R u27 Z1560 27),(R Z5511 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2626,Z6712,Z2626,Z2626⟩,⟨Z3273,Z7537,Z3273,Z3273⟩⟩,⟨⟨Z933,(R (R Z4899 u8 8) u72 72),Z933,Z933⟩,⟨(R u101 Z1901 101),Z5737,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2771,Z6869,Z2771,Z2771⟩,⟨Z3835,Z7790,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z4516 u36 36),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R u24 Z1223 24) u152 152),Z5127,(R (R u24 Z1223 24) u152 152),(R (R u24 Z1223 24) u152 152)⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z6136,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨(R u121 Z2939 121),Z7172,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z647,(R (R Z4753 u8 8) u72 72),Z647,Z647⟩,⟨Z1496,(R Z5377 u36 36),Z1496,Z1496⟩,⟨Z2470,Z6570,Z2470,Z2470⟩,⟨Z3181,Z7435,Z3181,Z3181⟩⟩,⟨⟨(R (R Z798 u8 8) u144 144),(R (R Z4836 u8 8) u72 72),(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨(R u24 Z1608 24),(R Z5546 u36 36),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2656,Z6770,Z2656,Z2656⟩,⟨Z3295,Z7560,Z3295,Z3295⟩⟩,⟨⟨Z989,Z4923,Z989,Z989⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R Z5770 u36 36),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R Z2802 u102 102),Z7054,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3883,Z7812,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4080,Z7847,(R u65 Z23 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u149 149),(R Z5003 u42 42),(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R u21 (R Z1063 u5 5) 21) u149 149)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z5834,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R Z2853 u103 103),Z7084,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4616 u42 42),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1377 27),Z5261,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2403 u175 175),Z6296,(R Z2403 u175 175),(R Z2403 u175 175)⟩,⟨(R u121 Z2979 121),Z7345,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z701,(R (R Z4788 u8 8) u72 72),Z701,Z701⟩,⟨Z1516,Z5411,Z1516,Z1516⟩,⟨Z2541,Z6618,Z2541,Z2541⟩,⟨Z3209,Z7467,Z3209,Z3209⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4858 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5641,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2688,Z6798,Z2688,Z2688⟩,⟨Z3316,Z7719,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4288,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u70 Z1138 70),Z5053,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u44 Z2229 44),Z5969,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u24 Z2874 24),Z7127,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u91 Z550 91),Z4688,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1394,Z5337,Z1394,Z1394⟩,⟨(R Z2432 u103 103),Z6346,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3096,Z7373,Z3096,Z3096⟩⟩,⟨⟨Z752,(R (R (R Z4804 u8 8) u42 42) u72 72),Z752,Z752⟩,⟨Z1544,Z5443,Z1544,Z1544⟩,⟨(R Z2588 u98 98),Z6678,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3260,Z7513,Z3260,Z3260⟩⟩,⟨⟨Z916,(R (R Z4880 u8 8) u72 72),Z916,Z916⟩,⟨Z1863,(R (R Z5708 u36 36) u42 42),Z1863,Z1863⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6850,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3595,Z7772,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),(R Z4436 u42 42),(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨(R Z1199 u88 88),Z5087,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z2313 101),Z6020,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2902,Z7160,Z2902,Z2902⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4737 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1428 91),Z5362,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2448 44),Z6501,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u121 Z3143 121),Z7395,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z774,(R (R Z4821 u8 8) u72 72),Z774,Z774⟩,⟨(R u27 Z1572 27),Z5521,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2639,Z6737,Z2639,Z2639⟩,⟨Z3277,Z7542,Z3277,Z3277⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4903 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1961 37),Z5747,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2779 u38 38) u182 182),Z6873,(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩,⟨Z3859,Z7794,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),Z4536,(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5140,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2361,Z6150,Z2361,Z2361⟩,⟨(R u121 Z2943 121),Z7299,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z668 u69 69),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1500,(R Z5381 u36 36),Z1500,Z1500⟩,⟨Z2477,Z6582,Z2477,Z2477⟩,⟨Z3192,Z7440,Z3192,Z3192⟩⟩,⟨⟨Z804,(R (R Z4842 u8 8) u72 72),Z804,Z804⟩,⟨(R u24 Z1623 24),(R Z5553 u42 42),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2665,Z6775,Z2665,Z2665⟩,⟨Z3299,Z7565,Z3299,Z3299⟩⟩,⟨⟨Z1005,Z4940,Z1005,Z1005⟩,⟨Z2054,(R Z5776 u36 36),Z2054,Z2054⟩,⟨Z2806,Z7062,Z2806,Z2806⟩,⟨(R (R Z3988 u8 8) u72 72),Z7816,(R (R Z3988 u8 8) u72 72),(R (R Z3988 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4100,Z7851,(R u65 Z32 65)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u149 149),(R Z5013 u36 36),(R (R u21 (R Z1068 u5 5) 21) u149 149),(R (R u21 (R Z1068 u5 5) 21) u149 149)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z5850,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z2859,Z7090,Z2859,Z2859⟩⟩,⟨⟨(R u10 Z471 10),Z4636,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1381 91),Z5316,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2409,Z6318,Z2409,Z2409⟩,⟨Z2998,Z7350,Z2998,Z2998⟩⟩,⟨⟨(R u70 Z711 70),(R (R Z4792 u8 8) u72 72),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1521 u158 158),Z5415,(R Z1521 u158 158),(R Z1521 u158 158)⟩,⟨(R u34 Z2557 34),Z6624,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3233,Z7477,Z3233,Z3233⟩⟩,⟨⟨(R u65 Z866 65),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),Z5656,(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨Z2692,Z6803,Z2692,Z2692⟩,⟨Z3512,Z7723,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4308,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5066,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),Z5974,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,⟨(R u24 Z2878 24),Z7141,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u91 Z558 91),Z4704,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1399 27),Z5341,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2436 44),Z6368,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R Z3102 u108 108),Z7383,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z757,(R (R Z4808 u8 8) u72 72),Z757,Z757⟩,⟨Z1548,Z5462,Z1548,Z1548⟩,⟨(R Z2592 u98 98),Z6690,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3265,Z7518,Z3265,Z3265⟩⟩,⟨⟨Z924,(R (R Z4887 u8 8) u72 72),Z924,Z924⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5718 u42 42),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u101 Z2738 101),Z6854,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3776,Z7782,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z176,Z4456,Z176,Z176⟩,⟨(R u24 Z1206 24),Z5091,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z2322 101),Z6106,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2929 57),Z7164,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z624,(R (R (R Z4742 u8 8) u42 42) u72 72),Z624,Z624⟩,⟨Z1447,Z5367,Z1447,Z1447⟩,⟨(R u44 Z2452 44),Z6510,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3155,Z7402,Z3155,Z3155⟩⟩,⟨⟨Z778,(R (R Z4825 u8 8) u72 72),Z778,Z778⟩,⟨(R u91 Z1586 91),Z5530,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2645,Z6743,Z2645,Z2645⟩,⟨Z3281,Z7552,Z3281,Z3281⟩⟩,⟨⟨(R u91 Z970 91),Z4909,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1971 37),Z5751,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2784,Z6877,Z2784,Z2784⟩,⟨Z3864,Z7804,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z300,Z4552,Z300,Z300⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5148 u36 36) u42 42),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2371,Z6162,Z2371,Z2371⟩,⟨(R u57 Z2947 57),Z7304,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4766 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1504,(R Z5386 u42 42),Z1504,Z1504⟩,⟨(R Z2484 u108 108),Z6590,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3196,Z7453,Z3196,Z3196⟩⟩,⟨⟨Z810,(R (R Z4846 u8 8) u72 72),Z810,Z810⟩,⟨Z1642,Z5583,Z1642,Z1642⟩,⟨Z2675,Z6779,Z2675,Z2675⟩,⟨Z3303,Z7700,Z3303,Z3303⟩⟩,⟨⟨Z1019,(R Z4956 u36 36),Z1019,Z1019⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R Z5789 u42 42),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R Z2829 u183 183),Z7066,(R Z2829 u183 183),(R Z2829 u183 183)⟩,⟨(R (R Z4004 u8 8) u72 72),Z7835,(R (R Z4004 u8 8) u72 72),(R (R Z4004 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4148,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u21 Z1099 21) 24),(R Z5021 u42 42),(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u44 Z2179 44),Z5854,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u24 Z2863 24),Z7094,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),Z4656,(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1385 91),Z5325,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2415,Z6330,Z2415,Z2415⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7364,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4796 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1535,Z5419,Z1535,Z1535⟩,⟨Z2563,Z6656,Z2563,Z2563⟩,⟨Z3240,Z7481,Z3240,Z3240⟩⟩,⟨⟨Z898,(R (R (R Z4869 u8 8) u42 42) u72 72),Z898,Z898⟩,⟨Z1811,Z5662,Z1811,Z1811⟩,⟨Z2696,Z6831,Z2696,Z2696⟩,⟨Z3568,Z7727,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4364,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1158 24),Z5077,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2276,Z5998,Z2276,Z2276⟩,⟨Z2887,Z7146,Z2887,Z2887⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4720,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u27 Z1404 27),Z5349,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2440 44),Z6386,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u57 Z3112 57),Z7387,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z761,(R (R Z4812 u8 8) u72 72),Z761,Z761⟩,⟨Z1552,(R Z5478 u42 42),Z1552,Z1552⟩,⟨Z2606,Z6704,Z2606,Z2606⟩,⟨Z3269,Z7533,Z3269,Z3269⟩⟩,⟨⟨Z929,(R (R Z4891 u8 8) u72 72),Z929,Z929⟩,⟨(R u37 Z1885 37),Z5730,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2755,Z6859,Z2755,Z2755⟩,⟨Z3792,Z7786,Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z187,Z4472,Z187,Z187⟩,⟨(R u24 Z1214 24),Z5115,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z6114,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨(R u121 Z2933 121),Z7168,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u141 141),(R (R Z4747 u8 8) u72 72),(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨Z1470,Z5372,Z1470,Z1470⟩,⟨Z2463,Z6522,Z2463,Z2463⟩,⟨Z3174,Z7407,Z3174,Z3174⟩⟩,⟨⟨Z784,(R (R (R Z4829 u8 8) u42 42) u72 72),Z784,Z784⟩,⟨(R u91 Z1596 91),Z5539,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2649,Z6747,Z2649,Z2649⟩,⟨Z3291,Z7556,Z3291,Z3291⟩⟩,⟨⟨(R u91 Z979 91),Z4913,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2011,(R (R Z5755 u36 36) u42 42),Z2011,Z2011⟩,⟨Z2792,Z6881,Z2792,Z2792⟩,⟨Z3877,Z7808,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R Z4580 u36 36),(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨Z1329,Z5168,Z1329,Z1329⟩,⟨(R Z2379 u102 102),Z6238,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 Z2953 57),Z7311,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u10 Z678 10),(R (R Z4773 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1508,Z5401,Z1508,Z1508⟩,⟨(R u57 Z2490 57),Z6605,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3201,Z7458,Z3201,Z3201⟩⟩,⟨⟨Z819,(R (R (R Z4850 u8 8) u42 42) u72 72),Z819,Z819⟩,⟨(R Z1653 u88 88),Z5596,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2680,Z6787,Z2680,Z2680⟩,⟨Z3308,Z7704,Z3308,Z3308⟩⟩,⟨⟨Z1031,Z4980,Z1031,Z1031⟩,⟨(R u121 Z2093 121),(R Z5798 u42 42),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2836,Z7073,Z2836,Z2836⟩,⟨(R (R Z4020 u8 8) u72 72),Z7839,(R (R Z4020 u8 8) u72 72),(R (R Z4020 u8 8) u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39669 ok39669)
