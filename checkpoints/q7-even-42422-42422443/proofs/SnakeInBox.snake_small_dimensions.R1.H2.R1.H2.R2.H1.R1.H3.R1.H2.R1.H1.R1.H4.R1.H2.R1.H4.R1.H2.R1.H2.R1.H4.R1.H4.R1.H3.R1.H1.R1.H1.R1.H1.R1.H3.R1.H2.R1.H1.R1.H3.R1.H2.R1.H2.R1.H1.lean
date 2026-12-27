import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s38243 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 8781541995173441486908) (lf 57349)) (node (lf 22542605918217) (lf 7084261376612771282968) (lf 22542605918217) (lf 22542605918217)) (node (lf 125358554284164) (lf 738665109102297096) (lf 125358554284164) (lf 125358554284164)) (node (lf 8657969263) (lf 8781343810401557757964) (lf 8657969263) (lf 8657969263))) (node (node (lf 756688309476966532) (lf 3391859) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 855780697969049742) (lf 8486258964412544385052) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5839151175) (lf 806234503587856410) (lf 5839151175) (lf 5839151175)) (node (lf 16443416757) (lf 936826793187606542) (lf 16443416757) (lf 16443416757))) (node (node (lf 2214797321) (lf 1080987065200279648) (lf 2214797321) (lf 2214797321)) (node (lf 1564823) (lf 1026930677478359080) (lf 1564823) (lf 1564823)) (node (lf 123159933796510) (lf 1112510067527876678) (lf 123159933796510) (lf 123159933796510)) (node (lf 139104664527037) (lf 7305703371390492999706) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10671546511) (lf 126455380754476) (lf 10671546511) (lf 10671546511)) (node (lf 106115557138605) (lf 9298023803242437673012) (lf 106115557138605) (lf 106115557138605)) (node (lf 1621361844068057128) (lf 990866690986475528) (lf 1621361844068057128) (lf 1621361844068057128)) (node (lf 9482770506746634698944) (lf 96768029491236) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1204359) (lf 3227975) (lf 8781713149551467921500) (lf 1204359)) (node (lf 101716705222793) (lf 8855211858086892765208) (lf 101716705222793) (lf 101716705222793)) (node (lf 114912455614601) (lf 1153019920025387016) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303419363565) (lf 7674584201973245181964) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9887652997285959254020) (lf 3539327) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11216124826914795126824) (lf 9297969746852769595420) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12691900407449786155032) (lf 135801497583648) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 1153058410315284664) (lf 108861181181966) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120407194837147) (lf 116558433779736) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 8486529186987256873000) (lf 16711622837) (lf 16711622837)) (node (lf 17248821469) (lf 1153035865829670992) (lf 17248821469) (lf 17248821469)) (node (lf 141304358887615) (lf 9445669799132769419290) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10625756967207516225560) (lf 131953475846196) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362592287) (lf 9298167925027583557696) (lf 4362592287) (lf 4362592287)) (node (lf 68727060930605) (lf 120955406614536) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260685) (lf 8707755005684329529380) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074117765) (lf 3211609) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 1035937875659374616) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302181903) (lf 1112485874379390988) (lf 5302181903) (lf 5302181903)) (node (lf 1007733) (lf 8781442889593360089100) (lf 1007733) (lf 1007733))) (node (node (lf 1204243) (lf 15301959780) (lf 1204243) (lf 1204243)) (node (lf 1080969475564880044) (lf 9150611967044938924060) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698569883) (lf 990890335318802468) (lf 14698569883) (lf 14698569883)) (node (lf 17114816731) (lf 8781541969884674048014) (lf 17114816731) (lf 17114816731))) (node (node (lf 51129237069837) (lf 13423050780) (lf 51129237069837) (lf 51129237069837)) (node (lf 1126003273486450842) (lf 7084387488397454164012) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15906676963) (lf 7674476113383164837896) (lf 15906676963) (lf 15906676963)) (node (lf 70926889590881) (lf 11811553312) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88255274414894044026257412) (lf 16644636792) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 1117018065336205412) (lf 17114325167) (lf 17114325167)) (node (lf 1135039063399416036) (lf 9445624753240890982408) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277083) (lf 114361826410556) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763625100) (lf 8486511163792654336024) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6107619411) (lf 738668407637180430) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 9445723834631716569100) (lf 1728691) (lf 1728691))) (node (node (lf 2080579607) (lf 109961632899100) (lf 2080579607) (lf 2080579607)) (node (lf 134702859493557) (lf 8264925063722461151272) (lf 134702859493557) (lf 134702859493557)) (node (lf 139103053717661) (lf 15972810803) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658288700) (lf 990876586591125530) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103364630364300) (lf 105564391079976) (lf 103364630364300) (lf 103364630364300)) (node (lf 35738221912093) (lf 8855473077860397006892) (lf 35738221912093) (lf 35738221912093)) (node (lf 1108012517094375590) (lf 6051225685288554807304) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141304358969585) (lf 1071960072789655584) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 8412526037914533249156) (lf 138554572243056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 869299194305118384) (lf 9150621013826612281444) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 132507192058031) (lf 6936615359831718608908) (lf 132507192058031) (lf 132507192058031)) (node (lf 3457327) (lf 140752253354076) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 90119) (lf 3309885) (lf 8707800060372300988486) (lf 90119)) (node (lf 31338833158153) (lf 900812294651707416) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504854511682) (lf 806241099449761800) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 70926084202545) (lf 792710503452639244) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 900812294652502150) (lf 3449251) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8781505959783715618958) (lf 6862963500321660567580) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108003719927611542) (lf 891811142845382682) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974951) (lf 1152999578522615822) (lf 974951) (lf 974951))) (node (node (lf 12349284502) (lf 1117024658312331376) (lf 12349284502) (lf 12349284502)) (node (lf 2023575) (lf 1135017068535447592) (lf 2023575) (lf 2023575)) (node (lf 1843297) (lf 1112519963132674118) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 8781442897289941483546) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 35736342749213) (lf 139649520484396) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472861) (lf 8486511179185817124916) (lf 139101174472861) (lf 139101174472861)) (node (lf 13355992209000642732130) (lf 90169080578056) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3318163) (lf 120957285662756) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 828755251310133384) (lf 900818891721572376) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 876623) (lf 639588120886624268) (lf 876623) (lf 876623)) (node (lf 141303419363505) (lf 96766418878476) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 94567463469188) (lf 10470121500) (lf 94567463469188) (lf 94567463469188)) (node (lf 106114751783085) (lf 7822284264148849655836) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241869907) (lf 114357195898912) (lf 6241869907) (lf 6241869907)) (node (lf 8523849851) (lf 130851414065166) (lf 8523849851) (lf 8523849851))) (node (node (lf 8043618172539944263818) (lf 126454038577176) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416524441) (lf 8855473075661373751336) (lf 12416524441) (lf 12416524441)) (node (lf 106993846205060452603936802) (lf 1071977665580089436) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 9445881521099734106302) (lf 8781713113267584204826) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15235063971) (lf 138550948364346) (lf 15235063971) (lf 15235063971)) (node (lf 8523341883) (lf 9298194946625347829824) (lf 8523341883) (lf 8523341883)) (node (lf 13429788191944845590572) (lf 7305703361494888349704) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3211535) (lf 8781587017975575740452) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1006706695) (lf 3342681) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577765) (lf 7896161310237346398232) (lf 130304007577765) (lf 130304007577765)) (node (lf 184724396580942) (lf 936825696293617676) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007267) (lf 8781496932788888633356) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 16912572540) (lf 1812127763) (lf 1812127763)) (node (lf 483379) (lf 6420241649148895789096) (lf 483379) (lf 483379)) (node (lf 12839366271999406669852) (lf 12013928496) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9372081034554964132026) (lf 8781587005880947834894) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6241394717) (lf 125354795368476) (lf 6241394717) (lf 6241394717)) (node (lf 35738222026797) (lf 9298023798844391161900) (lf 35738222026797) (lf 35738222026797)) (node (lf 134706081079461) (lf 9445363544462503018504) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926621089889) (lf 14764703776) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 99517413499043) (lf 123159664394326) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862567473) (lf 1135043458961997944) (lf 70922862567473) (lf 70922862567473)) (node (lf 1135039063399366828) (lf 9445669789237164769288) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3211553) (lf 140750105870396) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13355901063) (lf 3195245) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060943) (lf 8855464059666025971736) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 1112485874513608718) (lf 14295916691) (lf 14295916691)) (node (lf 8389566565) (lf 6051225688587089690638) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893319) (lf 864777999202385950) (lf 10268893319) (lf 10268893319)) (node (lf 1098979476296319140) (lf 6862999535715749363752) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1135028616763703452) (lf 846775148047990832) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224768221) (lf 7305649328194964455450) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 990895282651873420) (lf 123156577386536) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570810925) (lf 9298239971626505338924) (lf 68723570810925) (lf 68723570810925)) (node (lf 8121016421) (lf 7305604282303086018568) (lf 8121016421) (lf 8121016421)) (node (lf 141304224751857) (lf 1071965570347876384) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 6912548903) (lf 139654889193596) (lf 6912548903) (lf 6912548903)) (node (lf 1153027620231119024) (lf 9298276037806919712880) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140203773485231) (lf 8707502790911056789516) (lf 140203773485231) (lf 140203773485231)) (node (lf 3244337) (lf 7674737344151785357360) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 8781641079862801956934) (lf 286739)) (node (lf 3288670217) (lf 8412471985918548705304) (lf 3288670217) (lf 3288670217)) (node (lf 127007083520135) (lf 891811141637423112) (lf 127007083520135) (lf 127007083520135)) (node (lf 7584194609) (lf 990868890009731084) (lf 7584194609) (lf 7584194609))) (node (node (lf 221195) (lf 3391869) (lf 221195) (lf 221195)) (node (lf 35737416622125) (lf 8264916049926136627228) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120967255) (lf 1062947928685772826) (lf 8120967255) (lf 8120967255)) (node (lf 2023655) (lf 7305649321597894688782) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 85772107743256) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 9150539916047970631720) (lf 8120639541) (lf 8120639541)) (node (lf 70925010313297) (lf 990906275217506384) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872510601273245884) (lf 7674737332057157451802) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 53330676293663) (lf 125356003328046) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100905906333) (lf 9298023806540972556346) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040943843) (lf 7674584199774221926408) (lf 16040943843) (lf 16040943843)) (node (lf 3211529) (lf 7674638258362913259556) (lf 3211529) (lf 3211529)))) (node (node (node (lf 73733) (lf 3293515) (lf 73733) (lf 73733)) (node (lf 33538393350181) (lf 8855274908481676066840) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925339) (lf 98415686189068) (lf 1925339) (lf 1925339)) (node (lf 132507057660081) (lf 120955675049996) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9961593097067773902854) (lf 11678081070) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 132504104607919) (lf 9298023790048298139676) (lf 132504104607919) (lf 132504104607919)) (node (lf 8255135771) (lf 140749501890592) (lf 8255135771) (lf 8255135771)) (node (lf 8523833435) (lf 8117360104038119899150) (lf 8523833435) (lf 8523833435))) (node (node (lf 2214830107) (lf 139648178307096) (lf 2214830107) (lf 2214830107)) (node (lf 1531963) (lf 9150666016837537234984) (lf 1531963) (lf 1531963)) (node (lf 15772475619) (lf 5239505895649074839560) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841377) (lf 792723697592205344) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 29140078370853) (lf 131954281152576) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575611) (lf 9298276011418640646208) (lf 12953575611) (lf 12953575611)) (node (lf 132507057873069) (lf 8781442887394336833544) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178773) (lf 103365904662576) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1543626759) (lf 3277149) (lf 1543626759) (lf 1543626759)) (node (lf 103915460010125) (lf 9298113859841822457880) (lf 103915460010125) (lf 103915460010125)) (node (lf 184725470445649) (lf 1071955127001006092) (lf 184725470445649) (lf 184725470445649)) (node (lf 2023651) (lf 8781541968785162420236) (lf 2023651) (lf 2023651))) (node (node (lf 5704687641) (lf 864774700667502616) (lf 5704687641) (lf 5704687641)) (node (lf 1532083) (lf 8412490009113151242280) (lf 1532083) (lf 1532083)) (node (lf 123709890978005) (lf 16577511494) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727731888189) (lf 9445723835731228196878) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 4093878285) (lf 138548935098396) (lf 4093878285) (lf 4093878285)) (node (lf 33539064504349) (lf 8486511174787770613804) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 6493893499862860808200) (lf 1892455) (lf 1892455)) (node (lf 116061638510497148659695712) (lf 891809487940616224) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 125905692598437) (lf 131956428636256) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268288241712) (lf 9150593984532266614870) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 69826438291503) (lf 8781713103371979554824) (lf 69826438291503) (lf 69826438291503)) (node (lf 3195173) (lf 130855172161606) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740061028098481635332) (lf 3342701) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 91277957943850287122137102) (lf 9298239960631389061144) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 696403) (lf 1112503466699915278) (lf 696403) (lf 696403)) (node (lf 16712114405) (lf 7305604285601620901902) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546503) (lf 1116987274916986924) (lf 10671546503) (lf 10671546503)) (node (lf 1564857) (lf 7084387486198430908456) (lf 1564857) (lf 1564857)) (node (lf 17114603735) (lf 1062947930162167856) (lf 17114603735) (lf 17114603735)) (node (lf 139105067049149) (lf 9445471640749164757018) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 34636831121435) (lf 136350717116456) (lf 34636831121435) (lf 34636831121435)) (node (lf 95509714830349899516968988) (lf 1035937877135769646) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8121016361) (lf 8781343808202534502408) (lf 8121016361) (lf 8121016361)) (node (lf 141304224555201) (lf 1071971067906097184) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15503532199) (lf 7084252369413516525592) (lf 15503532199) (lf 15503532199)) (node (lf 811075) (lf 806221308240166920) (lf 811075) (lf 811075)) (node (lf 1144046262788374702) (lf 6051225687487578062860) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3375413) (lf 8117504237917893689392) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 8707854109065387671632) (lf 1138821)) (node (lf 97318121824393) (lf 900814493674995736) (lf 97318121824393) (lf 97318121824393)) (node (lf 1035945575462789254) (lf 990890333439754248) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8657969233) (lf 90169349013516) (lf 8657969233) (lf 8657969233))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 6862999529118679597084) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510256153) (lf 417824) (lf 6510256153) (lf 6510256153)) (node (lf 1056889) (lf 8781388847497343172622) (lf 1056889) (lf 1056889))) (node (node (lf 85232590957989897477251082) (lf 98966247473176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825541145) (lf 8486511172588747358248) (lf 3825541145) (lf 3825541145)) (node (lf 6510223393) (lf 1112518864292118608) (lf 6510223393) (lf 6510223393)) (node (lf 14093889002893308969022) (lf 9445624763136495632410) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 10625612834976808796184) (lf 139649654702126) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298010295745849426076) (lf 8855392024062220468288) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 68727060930667) (lf 96766150443016) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326217) (lf 7305757420083579682852) (lf 3326217) (lf 3326217)))) (node (node (node (lf 303109) (lf 3260753) (lf 303109) (lf 303109)) (node (lf 59927477755949) (lf 954873082366558232) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436465223) (lf 12013633548) (lf 5436465223) (lf 5436465223)) (node (lf 1085498367919390896) (lf 7305703363693911605260) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 86871016292486) (lf 1638539) (lf 86871016292486) (lf 86871016292486)) (node (lf 132504104607913) (lf 1135017067730141212) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832853147) (lf 1112485875990003748) (lf 14832853147) (lf 14832853147)) (node (lf 16980599019) (lf 8117414147233648443406) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946378253) (lf 95667980976156) (lf 1946378253) (lf 1946378253)) (node (lf 138001394393243) (lf 900815594528817196) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876069) (lf 76974940848136) (lf 1876069) (lf 1876069)) (node (lf 70927023808577) (lf 990882084149297184) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 88253503491431971867082756) (lf 15034024032) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 1117010368754810966) (lf 12819325103) (lf 12819325103)) (node (lf 139104396091621) (lf 7674737322161552801800) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293461) (lf 129754184122416) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 846773498580074636) (lf 9150548914451132366872) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16107839688) (lf 1153057303689166860) (lf 16107839688) (lf 16107839688)) (node (lf 2056403) (lf 8781587004781436207116) (lf 2056403) (lf 2056403))) (node (node (lf 10182981059645284696068) (lf 1080947480969371672) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 3825639461) (lf 9297933724652820332584) (lf 3825639461) (lf 3825639461)) (node (lf 139103053766813) (lf 16577593424) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889361469) (lf 10335027226) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 103914386186381) (lf 94569274638376) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860061) (lf 8486529189186280128556) (lf 68723570860061) (lf 68723570860061)) (node (lf 131407143526599) (lf 8117206978352254140424) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304359002361) (lf 1071953475719790624) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125906229502117) (lf 136354743648356) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171377) (lf 9298276029010826690656) (lf 106115557171377) (lf 106115557171377)) (node (lf 132507192090855) (lf 639588115048153100) (lf 132507192090855) (lf 132507192090855)) (node (lf 3326245) (lf 130855843250256) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1188972293469052932) (lf 3285391) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 131404458762415) (lf 6346391615862070296604) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832804051) (lf 1062927585371848718) (lf 14832804051) (lf 14832804051)) (node (lf 16980549845) (lf 9529720846) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214797321) (lf 1135012668542779456) (lf 2214797321) (lf 2214797321)) (node (lf 1564851) (lf 8265006128515753967656) (lf 1564851) (lf 1564851)) (node (lf 14698602655) (lf 891816092325429308) (lf 14698602655) (lf 14698602655)) (node (lf 141304224653533) (lf 114359544709146) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10551816850382935736334) (lf 105564659515436) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 103916399665309) (lf 7084387492795500675124) (lf 103916399665309) (lf 103916399665309)) (node (lf 8121098281) (lf 792708304429383688) (lf 8121098281) (lf 8121098281)) (node (lf 141303419248833) (lf 1153042459476590624) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 15503581351) (lf 8486204919017992585240) (lf 15503581351) (lf 15503581351)) (node (lf 15369674885) (lf 639585921863368712) (lf 15369674885) (lf 15369674885)) (node (lf 7584211053) (lf 7305604284502109274124) (lf 7584211053) (lf 7584211053)) (node (lf 3359031) (lf 8781641067768174051376) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 9445624781828193304636) (lf 155653)) (node (lf 2751782921) (lf 8855148807692109463576) (lf 2751782921) (lf 2751782921)) (node (lf 15302557828) (lf 806234502379896840) (lf 15302557828) (lf 15302557828)) (node (lf 7584211025) (lf 9445426597056309575692) (lf 7584211025) (lf 7584211025))) (node (node (lf 900803497552822404) (lf 3424627) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176731410598) (lf 8855193845887406506012) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5839052823) (lf 12013748250) (lf 5839052823) (lf 5839052823)) (node (lf 2023543) (lf 990869989521358862) (lf 2023543) (lf 2023543))) (node (node (lf 3825475609) (lf 1117015862219309152) (lf 3825475609) (lf 3825475609)) (node (lf 2023615) (lf 1035937876733116456) (lf 2023615) (lf 2023615)) (node (lf 139653010899102) (lf 1062958375723958342) (lf 139653010899102) (lf 139653010899102)) (node (lf 139104664395965) (lf 7674638252865355120666) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12819095695) (lf 131952938975276) (lf 12819095695) (lf 12819095695)) (node (lf 106115557138589) (lf 1008916279774150708) (lf 106115557138589) (lf 106115557138589)) (node (lf 1925227) (lf 1062924286098145288) (lf 1925227) (lf 1925227)) (node (lf 9482770504547611443392) (lf 103365099356196) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1335431) (lf 3260743) (lf 9445804943405474496604) (lf 1335431)) (node (lf 6789194545579406164104) (lf 9150359763266782461976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399305) (lf 1153057303420731400) (lf 14027399305) (lf 14027399305)) (node (lf 132507192107217) (lf 8707601870102859120652) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 95118293049477) (lf 3277185) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124835161333678124) (lf 7084387479601361141788) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1549304248956272664) (lf 108863664209952) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1153058410315284664) (lf 114358739402766) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 102814874558611) (lf 117657945423896) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526441) (lf 8855464068462118993960) (lf 12953526441) (lf 12953526441)) (node (lf 17248821457) (lf 1153035862407045200) (lf 17248821457) (lf 17248821457)) (node (lf 17249067199) (lf 8707854079378573721626) (lf 17249067199) (lf 17249067199))) (node (node (lf 10625756967207516209176) (lf 138550545711156) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523358271) (lf 9371954901322555981888) (lf 8523358271) (lf 8523358271)) (node (lf 13429788193594314408036) (lf 129751499767816) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293453) (lf 8781541981979301953572) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1155205) (lf 3227993) (lf 1155205) (lf 1155205)) (node (lf 59927477723149) (lf 1080973871933161496) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449731087) (lf 891811141905858572) (lf 7449731087) (lf 7449731087)) (node (lf 111830139851395718072385586) (lf 9445525676248111906828) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 188435) (lf 15436177510) (lf 188435) (lf 188435)) (node (lf 1080969475564880040) (lf 8855473069064303984668) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16846119067) (lf 1062947929356861476) (lf 16846119067) (lf 16846119067)) (node (lf 17114816699) (lf 9445624756539425865742) (lf 17114816699) (lf 17114816699))) (node (node (lf 51131384569883) (lf 116558702215196) (lf 51131384569883) (lf 51131384569883)) (node (lf 1126004372998078618) (lf 9297996777246626889772) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307497681061) (lf 8117197971152999383048) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889590849) (lf 12616957984) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88255274414894044227608580) (lf 16913072252) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325151) (lf 1080990367828803686) (lf 17114325151) (lf 17114325151)) (node (lf 1080994218402152620) (lf 8117504215927661133832) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3440927) (lf 120958896275516) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3342697) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 8855446045267516456984) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102157552558725185994768402) (lf 806234502782550030) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056518695862450) (lf 8781713105571002810380) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5838725143) (lf 963856091493089308) (lf 5838725143) (lf 5838725143)) (node (lf 134702859460773) (lf 8412499016312405999656) (lf 134702859460773) (lf 134702859460773)) (node (lf 1135030266232520916) (lf 15973376110) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672121417788) (lf 90170288537626) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120956816408716) (lf 13423149096) (lf 120956816408716) (lf 120956816408716)) (node (lf 68723839311917) (lf 9150620983040286703660) (lf 68723839311917) (lf 68723839311917)) (node (lf 1108016365720617126) (lf 84671522357256) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 141304358904033) (lf 936857579513495584) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8412526040113556504708) (lf 139654083887216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545776) (lf 9150666049822886068324) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140203907735727) (lf 7305550241306580729868) (lf 140203907735727) (lf 140203907735727)) (node (lf 3506479) (lf 130857722298476) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155655) (lf 3326269) (lf 8781587036667273412678) (lf 155655)) (node (lf 3825541157) (lf 7822176175558769311768) (lf 3825541157) (lf 3825541157)) (node (lf 12027664488512300269574) (lf 1112485874110955528) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129856716849) (lf 846753699786391564) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 900812294652502148) (lf 3187075) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071961176664227982) (lf 7084324429206577840156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510272597) (lf 1112497969947000858) (lf 6510272597) (lf 6510272597)) (node (lf 974935) (lf 90169483231246) (lf 974935) (lf 974935))) (node (node (lf 101165338640520) (lf 1135043454868357240) (lf 101165338640520) (lf 101165338640520)) (node (lf 9076653869361316282518) (lf 7896161319033439420456) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510321745) (lf 1153030368271532102) (lf 6510321745) (lf 6510321745)) (node (lf 9445872513900345000124) (lf 7305757414586021543962) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 53328528793629) (lf 105564793733166) (lf 53328528793629) (lf 53328528793629)) (node (lf 103915996946589) (lf 8855473082258443518004) (lf 103915996946589) (lf 103915996946589)) (node (lf 16040960235) (lf 6493992579054663139336) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 129753378816036) (lf 3547567) (lf 3547567)))) (node (node (node (lf 729663413244969092) (lf 3195211) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 828759099802173576) (lf 8412526029114077249560) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 647179) (lf 1112467182681440268) (lf 647179) (lf 647179)) (node (lf 132507191877809) (lf 103363488743436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 94568470126730) (lf 10604339230) (lf 94568470126730) (lf 94568470126730)) (node (lf 132503030849709) (lf 7896071240443822080028) (lf 132503030849709) (lf 132503030849709)) (node (lf 8255152219) (lf 129754385448992) (lf 8255152219) (lf 8255152219)) (node (lf 8389615723) (lf 140747018862606) (lf 8389615723) (lf 8389615723))) (node (node (lf 8043618171440365453450) (lf 131951596797976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622825) (lf 9150620980841263448104) (lf 16711622825) (lf 16711622825)) (node (lf 15504023779) (lf 1153042462899437660) (lf 15504023779) (lf 15504023779)) (node (lf 2105473) (lf 9445795899922336022554) (lf 2105473) (lf 2105473))) (node (node (lf 15235080355) (lf 13423345728) (lf 15235080355) (lf 15235080355)) (node (lf 4228243487) (lf 9150666030031676768320) (lf 4228243487) (lf 4228243487)) (node (lf 13429788193594314358828) (lf 7674638242969750470664) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3244303) (lf 9445669804630327558180) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543577607) (lf 3178845) (lf 1543577607) (lf 1543577607)) (node (lf 103915728511117) (lf 8265096191712208519192) (lf 103915728511117) (lf 103915728511117)) (node (lf 184725470322766) (lf 990890333708189708) (lf 184725470322766) (lf 184725470322766)) (node (lf 2007251) (lf 7674737324360576057356) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 17046790270) (lf 10403111059) (lf 10403111059)) (node (lf 417827) (lf 7084324435803647606824) (lf 417827) (lf 417827)) (node (lf 12839492374438441861148) (lf 16577331248) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2072701) (lf 9445669792535699652622) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477261) (lf 126454307012636) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026781) (lf 1035937877001551916) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676901) (lf 639585916024897544) (lf 15906676901) (lf 15906676901)) (node (lf 70926621089857) (lf 15838576672) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 125905692565667) (lf 126458199326806) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862567457) (lf 8265105231896812109908) (lf 70922862567457) (lf 70922862567457)) (node (lf 1957999) (lf 8707854069482969071624) (lf 1957999) (lf 1957999)) (node (lf 3244321) (lf 114362497499206) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 9298185917435860516888) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 891811142040076302) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 84671925010446) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429659287) (lf 1008893187278503966) (lf 14429659287) (lf 14429659287)) (node (lf 1098981675319574692) (lf 7084360464600666636328) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101288663) (lf 1112497971423395888) (lf 15101288663) (lf 15101288663)) (node (lf 141304224768189) (lf 7674584209669826576410) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 120958896808076) (lf 125355600674856) (lf 120958896808076) (lf 120958896808076)) (node (lf 68723570810909) (lf 9372026947921477763116) (lf 68723570810909) (lf 68723570810909)) (node (lf 6913040425) (lf 7674539163777948139528) (lf 6913040425) (lf 6913040425)) (node (lf 141304224751841) (lf 1153030364848504864) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 88859811084653856798556166) (lf 5829873772398985314328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1153027620096901296) (lf 9372063014101892137072) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140203773452463) (lf 8781289767206029213708) (lf 140203773452463) (lf 140203773452463)) (node (lf 3260721) (lf 8117459201921619902512) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548883) (lf 3440961) (lf 9445723866517553774662) (lf 548883)) (node (lf 3825541129) (lf 8486258962213521129496) (lf 3825541129) (lf 3825541129)) (node (lf 126458200129735) (lf 1112497968739041288) (lf 126458200129735) (lf 126458200129735)) (node (lf 70926084186193) (lf 1062926485121400844) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1155211) (lf 3416479) (lf 1155211) (lf 1155211)) (node (lf 62125695688749) (lf 8855211860285916020764) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510272537) (lf 1071955127940530202) (lf 6510272537) (lf 6510272537)) (node (lf 2023639) (lf 7674584203072756809742) (lf 2023639) (lf 2023639))) (node (node (lf 32437673631771) (lf 92369177608216) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543145) (lf 8265105207707556298792) (lf 4362543145) (lf 4362543145)) (node (lf 53332555735073) (lf 1062963868517138483) (lf 53332555735073) (lf 53332555735073)) (node (lf 2089087) (lf 8117459189826991996954) (lf 2089087) (lf 2089087))) (node (node (lf 35736342732825) (lf 126455514972206) (lf 35736342732825) (lf 35736342732825)) (node (lf 7084401006900703232156) (lf 1135017069743407162) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16846282987) (lf 8117306057544056471560) (lf 16846282987) (lf 16846282987)) (node (lf 3227913) (lf 8117360116132747804708) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 8265006119719660945432) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794187) (lf 135799081533452) (lf 1794187) (lf 1794187)) (node (lf 141303419117745) (lf 129751768203276) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9961593105863866925062) (lf 12080734260) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106114751766697) (lf 1035937875927810076) (lf 106114751766697) (lf 106114751766697)) (node (lf 1810651) (lf 140754065293344) (lf 1810651) (lf 1810651)) (node (lf 8523833403) (lf 8707655914397899292686) (lf 8523833403) (lf 8523833403))) (node (node (lf 18143888236557) (lf 86871887822876) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751533025091634) (lf 9298239969427482083368) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15504007331) (lf 5682227753418909384712) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841345) (lf 846766893925957664) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 55528357437477) (lf 136352327729216) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575599) (lf 9372062987713613070400) (lf 12953575599) (lf 12953575599)) (node (lf 139104127639781) (lf 7305757404690416893960) (lf 139104127639781) (lf 139104127639781)) (node (lf 3195157) (lf 108863462883376) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3293533) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884133) (lf 9371900836136794882072) (lf 130304812884133) (lf 130304812884133)) (node (lf 132506252353737) (lf 1071933685114978316) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023635) (lf 9445624755439914237964) (lf 2023635) (lf 2023635))) (node (node (lf 10182836931263069306884) (lf 109961364463640) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1466531) (lf 8486276985408123666472) (lf 1466531) (lf 1466531)) (node (lf 123709890977949) (lf 13959299123) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889558109) (lf 8781713106670514438158) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6241361933) (lf 139648446742556) (lf 6241361933) (lf 6241361933)) (node (lf 68723570860085) (lf 8855446056262632734764) (lf 68723570860085) (lf 68723570860085)) (node (lf 6913024071) (lf 6936615357632695353352) (lf 6913024071) (lf 6913024071)) (node (lf 116061638510497148122693696) (lf 936845484885409824) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 125906229469349) (lf 136354475212896) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288241696) (lf 9150621011627589025888) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 110621361578709332567834702) (lf 9445795890026731372552) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3227941) (lf 140750776959046) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188963496369373188) (lf 3162479) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11142328850567594819598) (lf 9372026936926361485336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241820755) (lf 990890333842407438) (lf 6241820755) (lf 6241820755)) (node (lf 16712114389) (lf 7674539167076483022862) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429708439) (lf 1008911878976176192) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 8855274917277769089064) (lf 1515687) (lf 1515687)) (node (lf 15101255839) (lf 1062946277069520944) (lf 15101255839) (lf 15101255839)) (node (lf 141304224719085) (lf 96767358402586) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 18144022421519) (lf 138549740404776) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187757) (lf 1117002670428586030) (lf 106115557187757) (lf 106115557187757)) (node (lf 8121098341) (lf 9445426594857286320136) (lf 8121098341) (lf 8121098341)) (node (lf 141303956250849) (lf 1153035862406725664) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 11745419427) (lf 900805697581842456) (lf 11745419427) (lf 11745419427)) (node (lf 15369674953) (lf 1112466082901360648) (lf 15369674953) (lf 15369674953)) (node (lf 1144046262788341934) (lf 84671790792716) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3391797) (lf 8707800048277673082928) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 8781641085360360095824) (lf 1204357)) (node (lf 101716705222821) (lf 7822194189957278826520) (lf 101716705222821) (lf 101716705222821)) (node (lf 126458200121478) (lf 1062947927477813256) (lf 126458200121478) (lf 126458200121478)) (node (lf 8657969201) (lf 6493992581253686394892) (lf 8657969201) (lf 8657969201))) (node (node (lf 1206980094170578948) (lf 3408255) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 62126769446957) (lf 7084360458003596869660) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120868889) (lf 1466400) (lf 8120868889) (lf 8120868889)) (node (lf 991289) (lf 9445471634152094990350) (lf 991289) (lf 991289))) (node (node (lf 85232590957988797898440714) (lf 102264782405656) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526453) (lf 9150593959243499175976) (lf 12953526453) (lf 12953526453)) (node (lf 8657838113) (lf 1071971072536854608) (lf 8657838113) (lf 8657838113)) (node (lf 141304358985967) (lf 8117504225823265783834) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10625756950164884652056) (lf 102266661453876) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808193998979228) (lf 9298122889031309770816) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 68726792478765) (lf 103363220307976) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178765) (lf 8781496945983028166692) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 963880281621315608) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449747535) (lf 16577036300) (lf 7449747535) (lf 7449747535)) (node (lf 9445818464107209818288) (lf 7674638245168773726220) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 95667109314694) (lf 14228217940) (lf 95667109314694) (lf 95667109314694)) (node (lf 864788446912544936) (lf 8486511165991677591580) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1794259) (lf 891811143516471332) (lf 1794259) (lf 1794259)) (node (lf 16980599003) (lf 8781496933888400261134) (lf 16980599003) (lf 16980599003))) (node (node (lf 4093878299) (lf 98966515908636) (lf 4093878299) (lf 4093878299)) (node (lf 855787295844221082) (lf 6862999537914772619308) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7315693667) (lf 6493884492663606050824) (lf 7315693667) (lf 7315693667)) (node (lf 70927023743073) (lf 1062939679260966944) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 88255274414894044227608610) (lf 15302459492) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325087) (lf 1117015866312949856) (lf 12819325087) (lf 12819325087)) (node (lf 132507057823917) (lf 8117459179931387346952) (lf 132507057823917) (lf 132507057823917)) (node (lf 3326229) (lf 130853695766576) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9597689991) (lf 3195235) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877965025444) (lf 9298122867041077215256) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16107962577) (lf 806229005224329230) (lf 16107962577) (lf 16107962577)) (node (lf 2056371) (lf 9445669791436188024844) (lf 2056371) (lf 2056371))) (node (node (lf 10182981059645553131524) (lf 1134990678310223896) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 4094074917) (lf 9371720700947792756776) (lf 4094074917) (lf 4094074917)) (node (lf 139103322218709) (lf 14765416540) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727329366109) (lf 846761396367786010) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230797) (lf 95668786282536) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221977645) (lf 8855464070661142249516) (lf 35738221977645) (lf 35738221977645)) (node (lf 131407143297191) (lf 8707502788712033533960) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304359002353) (lf 891816085010481184) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 6641602578041397330052) (lf 131956831289446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197728441) (lf 9372063005305799114848) (lf 141300197728441) (lf 141300197728441)) (node (lf 140203907735787) (lf 6051171644292049518604) (lf 140203907735787) (lf 140203907735787)) (node (lf 3309863) (lf 140751448047696) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110511187370119) (lf 3309935) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403519221903) (lf 6346436651858344083484) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443482325) (lf 1112518859862933518) (lf 16443482325) (lf 16443482325)) (node (lf 16980549813) (lf 792711602964267022) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825475609) (lf 1144019867797536832) (lf 3825475609) (lf 3825475609)) (node (lf 1466535) (lf 8855301938875533361192) (lf 1466535) (lf 1466535)) (node (lf 17114554527) (lf 936857586157355078) (lf 17114554527) (lf 17114554527)) (node (lf 141304224653501) (lf 120956614574106) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 105014032031887) (lf 13423181868) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399599773) (lf 900822192135553076) (lf 103916399599773) (lf 103916399599773)) (node (lf 1621361844068073572) (lf 846751500763136008) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 9482770506747171700960) (lf 1071986461069115424) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 15503515783) (lf 9297861658262689251352) (lf 15503515783) (lf 15503515783)) (node (lf 15302557896) (lf 1112467182413004808) (lf 15302557896) (lf 15302557896)) (node (lf 70926084202605) (lf 7674539165976971395084) (lf 70926084202605) (lf 70926084202605)) (node (lf 3408183) (lf 8781713125362212110384) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3195197) (lf 8781641074365243818044) (lf 286725)) (node (lf 26940786647049) (lf 9297870665461944008728) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 12013600776) (lf 1630279) (lf 1630279)) (node (lf 7584210993) (lf 738667307118886924) (lf 7584210993) (lf 7584210993))) (node (node (lf 900812293645844612) (lf 3539315) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071953480082833550) (lf 9150341751067296202780) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430134471) (lf 792718200235491354) (lf 14430134471) (lf 14430134471)) (node (lf 991351) (lf 1062927584633028622) (lf 991351) (lf 991351))) (node (node (lf 101165338640520) (lf 1135030260728823904) (lf 101165338640520) (lf 101165338640520)) (node (lf 1368215) (lf 1080973873006903336) (lf 1368215) (lf 1368215)) (node (lf 139653010866334) (lf 1112518863621029958) (lf 139653010866334) (lf 139653010866334)) (node (lf 139104127525053) (lf 8117360110635189665818) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 855771350710796430) (lf 136350985551916) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139101174472885) (lf 1035937877538422836) (lf 139101174472885) (lf 139101174472885)) (node (lf 7449976939) (lf 1071931485487104008) (lf 7449976939) (lf 7449976939)) (node (lf 9482761497348356702400) (lf 108862657576996) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1204363) (lf 3293511) (lf 9445804952201567518828) (lf 1204363)) (node (lf 828759099802173604) (lf 9297933715856727310360) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114362699792520) (lf 639588116323221516) (lf 114362699792520) (lf 114362699792520)) (node (lf 132507192107185) (lf 8781388846397831544844) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 774704907278172292) (lf 3309953) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11216124835161333661736) (lf 900822190524940316) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1549304248956256280) (lf 135802974158880) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 136905708437688) (lf 120955809267726) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 120407194820755) (lf 123155503644696) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526425) (lf 9150611973642008690728) (lf 12953526425) (lf 12953526425)) (node (lf 141302345474257) (lf 1062970470351863900) (lf 141302345474257) (lf 141302345474257)) (node (lf 17114816751) (lf 8781641055673546145818) (lf 17114816751) (lf 17114816751))) (node (node (lf 1335331) (lf 105565599039546) (lf 1335331) (lf 1335331)) (node (lf 4228341807) (lf 8855473088855513284672) (lf 4228341807) (lf 4228341807)) (node (lf 13429734148749317144620) (lf 130851011411976) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3326221) (lf 9445624768634053771300) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1351813) (lf 3277145) (lf 1351813) (lf 1351813)) (node (lf 103915728511141) (lf 1117002668952191000) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 1112497969007476748) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 7305757406889440149516) (lf 2023669) (lf 2023669))) (node (node (lf 221203) (lf 16107266160) (lf 221203) (lf 221203)) (node (lf 1080969475564863656) (lf 9150620974244193681436) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1810525) (lf 1071955128611618852) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 8117504219226196017166) (lf 16846250171) (lf 16846250171))) (node (node (lf 2214830093) (lf 117658213859356) (lf 2214830093) (lf 2214830093)) (node (lf 1548349) (lf 8855301941074556616748) (lf 1548349) (lf 1548349)) (node (lf 15369789605) (lf 8707493781512778776584) (lf 15369789605) (lf 15369789605)) (node (lf 70926889525313) (lf 13288128544) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 95119098552483) (lf 17047289982) (lf 95119098552483) (lf 95119098552483)) (node (lf 1581121) (lf 1117019164847833190) (lf 1581121) (lf 1581121)) (node (lf 1135039063399415980) (lf 8707800026287440527368) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3490079) (lf 129754989428796) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3441003) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 9150593950447406153752) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 12013649934) (lf 14430150867) (lf 14430150867)) (node (lf 8389599349) (lf 9445795892225754628108) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893331) (lf 1116978478823964700) (lf 10268893331) (lf 10268893331)) (node (lf 846777897163571364) (lf 9150368779262130241576) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1008927827197329564) (lf 16577839214) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852565098911132447113276) (lf 6493992588950267789338) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 120958896808090) (lf 116559507521576) (lf 120958896808090) (lf 120958896808090)) (node (lf 68723839311901) (lf 9371981911925203976236) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076870067985174806694) (lf 6493947543058389352456) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304358904001) (lf 990900775847247904) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 8412526040113757855876) (lf 138555109113976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1153027620231151800) (lf 9150666050922397696102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140203773485287) (lf 7674485122781442850828) (lf 140203773485287) (lf 140203773485287)) (node (lf 3178801) (lf 140753327095916) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286727) (lf 3350935) (lf 9445669823322025230406) (lf 286727)) (node (lf 2751766537) (lf 7895963151853741735960) (lf 2751766537) (lf 2751766537)) (node (lf 12027736546106338197510) (lf 846751500763291656) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8657969261) (lf 891789696731185164) (lf 8657969261) (lf 8657969261))) (node (node (lf 106507) (lf 3219847) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 7822194192156302082076) (lf 1450033) (lf 1450033)) (node (lf 8120885333) (lf 1112503467505221658) (lf 8120885333) (lf 8120885333)) (node (lf 2040055) (lf 6493992582353198022670) (lf 2040055) (lf 2040055))) (node (node (lf 101165338640520) (lf 1144050654123114616) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362543157) (lf 8265096200508301541416) (lf 4362543157) (lf 4362543157)) (node (lf 8657838173) (lf 1153057307581481030) (lf 8657838173) (lf 8657838173)) (node (lf 9445872513899808129212) (lf 8117414153830718210074) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 35736342749209) (lf 13423198254) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100905971885) (lf 9150620987438333214772) (lf 139100905971885) (lf 139100905971885)) (node (lf 15906726115) (lf 6936714436824497684488) (lf 15906726115) (lf 15906726115)) (node (lf 3383707) (lf 130852890460196) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (node (lf 828759099802157192) (lf 8486313005409049673752) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 876635) (lf 806229005090111500) (lf 876635) (lf 876635)) (node (lf 141303419347153) (lf 108861046964236) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1171471) (lf 11275427880) (lf 1171471) (lf 1171471)) (node (lf 106114751783081) (lf 8486367050803601473564) (lf 106114751783081) (lf 106114751783081)) (node (lf 6241869851) (lf 130853897093152) (lf 6241869851) (lf 6241869851)) (node (lf 8389615707) (lf 7305703364793423233038) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618172539877081226) (lf 136349643374616) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622809) (lf 9298194933431208296488) (lf 16711622809) (lf 16711622809)) (node (lf 15772459235) (lf 1071986465699643500) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841401) (lf 9445804907121590779930) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1017911383462019235) (lf 116561118134336) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523341871) (lf 9298239982621621616704) (lf 8523341871) (lf 8523341871)) (node (lf 132507057873125) (lf 8117360100739585015816) (lf 132507057873125) (lf 132507057873125)) (node (lf 3260687) (lf 8707854084876131860516) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2617319431) (lf 3195229) (lf 2617319431) (lf 2617319431)) (node (lf 130304812916909) (lf 8486457120597125791768) (lf 130304812916909) (lf 130304812916909)) (node (lf 1513271053890756686) (lf 1062947927746248716) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007219) (lf 8117459182130410602508) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 702645114081869848) (lf 14161240211) (lf 14161240211)) (node (lf 417811) (lf 900814494748737576) (lf 417811) (lf 417811)) (node (lf 12839492372788973043740) (lf 12617932860) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889607261) (lf 8707854072781503954958) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 51129505521677) (lf 131951865233436) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311931) (lf 8265096202707324796972) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547813) (lf 6051171642093026263048) (lf 16443547813) (lf 16443547813)) (node (lf 70926620958785) (lf 15972810784) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 99517413531813) (lf 131955757547606) (lf 99517413531813) (lf 99517413531813)) (node (lf 35737953509409) (lf 9150548947436481200212) (lf 35737953509409) (lf 35737953509409)) (node (lf 62129856897071) (lf 8781641045777941495816) (lf 62129856897071) (lf 62129856897071)) (node (lf 3277089) (lf 120959567364166) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7305658333200028598407) (lf 3260781) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142112670088899641358) (lf 8855473066865280729112) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 981902380739747986) (lf 1112497969141694478) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7852564533) (lf 6493947546356924235790) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671546515) (lf 1134993976845107230) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123072213014) (lf 8855247895680004816936) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 17114603739) (lf 1112503468981616688) (lf 17114603739) (lf 17114603739)) (node (lf 139105067180253) (lf 8707601877799440515098) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1302559) (lf 126455112319016) (lf 1302559) (lf 1302559)) (node (lf 68723570745373) (lf 9372062976718496792620) (lf 68723570745373) (lf 68723570745373)) (node (lf 8121098343) (lf 8117261021547782684680) (lf 8121098343) (lf 8121098343)) (node (lf 141304224686305) (lf 990906273405468704) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11745435815) (lf 6346382606463792283672) (lf 11745435815) (lf 11745435815)) (node (lf 581699) (lf 9372081028500401651824) (lf 581699) (lf 581699)) (node (lf 1144046262788374758) (lf 9445372553860781031436) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3309873) (lf 8707755012281399296048) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 8781713137456840015942) (lf 77978150488493595035746308)) (node (lf 97318121824421) (lf 8855193843688383250456) (lf 97318121824421) (lf 97318121824421)) (node (lf 117661167575174) (lf 936847137911209992) (lf 117661167575174) (lf 117661167575174)) (node (lf 70926084186161) (lf 1071933684510359564) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1171595) (lf 3539325) (lf 1171595) (lf 1171595)) (node (lf 35737416622121) (lf 9150359765465805717532) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885273) (lf 1112519960179884058) (lf 8120885273) (lf 8120885273)) (node (lf 2039929) (lf 8117306060842591354894) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 94568200896536) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362543129) (lf 8486466136592473571368) (lf 4362543129) (lf 4362543129)) (node (lf 70925010313249) (lf 1062963873282097232) (lf 70925010313249) (lf 70925010313249)) (node (lf 115457138711704186634747966) (lf 8707755000186771390490) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 53328528777241) (lf 131953073193006) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298023808194401697964) (lf 8855473085556978401338) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1126030764565946594) (lf 8707601867903835865096) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3260681) (lf 8707655926492527198244) (lf 3260681) (lf 3260681)))) (node (node (node (lf 106501) (lf 3211601) (lf 106501) (lf 106501)) (node (lf 59926672416805) (lf 8855301930079440338968) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925259) (lf 806234502648332300) (lf 1925259) (lf 1925259)) (node (lf 1153054011731837136) (lf 130851279847436) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9961593105864873598986) (lf 12483387450) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 132503030833321) (lf 1080973872201596956) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832853203) (lf 12013830180) (lf 14832853203) (lf 14832853203)) (node (lf 8255266875) (lf 8781442890692871716878) (lf 8255266875) (lf 8255266875))) (node (node (lf 33537319477275) (lf 92369446043676) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665754) (lf 9298275998224501112872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15772442787) (lf 630578716770140168) (lf 15772442787) (lf 15772442787)) (node (lf 70927023808625) (lf 891802890870751264) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 55528894308389) (lf 138551351017536) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 1080980472224153684) (lf 12953575583) (lf 12953575583)) (node (lf 130307900350637) (lf 8117414143935113560072) (lf 130307900350637) (lf 130307900350637)) (node (lf 3227925) (lf 114361021104176) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764852231) (lf 3342685) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 8265105198911463276568) (lf 130303739076749) (lf 130303739076749)) (node (lf 131956429430984) (lf 1112519959240359948) (lf 131956429430984) (lf 131956429430984)) (node (lf 2023603) (lf 8117504218126684389388) (lf 2023603) (lf 2023603))) (node (node (lf 10182981046451145162756) (lf 1008889888743620632) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1466515) (lf 8855211866882985787432) (lf 1466515) (lf 1466515)) (node (lf 139103053766869) (lf 13960110160) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889492573) (lf 9445795893325266255886) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6241624093) (lf 98966650126366) (lf 6241624093) (lf 6241624093)) (node (lf 33539064438813) (lf 9150593961442522431532) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449927751) (lf 7305550239107557474312) (lf 7449927751) (lf 7449927751)) (node (lf 116061638510494949099438144) (lf 990888681219162144) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 125905424130181) (lf 138553498501216) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197744829) (lf 9150666047623862812768) (lf 141300197744829) (lf 141300197744829)) (node (lf 110620845065368920025317422) (lf 9445804897225986129928) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3260709) (lf 120960238452816) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1188972292462395396) (lf 3211631) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 97318524477583) (lf 9298275989428408090648) (lf 97318524477583) (lf 97318524477583)) (node (lf 761941) (lf 1062927584633184270) (lf 761941) (lf 761941)) (node (lf 16712114357) (lf 8781343811501069385742) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642887) (lf 1080969473014235200) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 9150422822457658785832) (lf 1515671) (lf 1515671)) (node (lf 17114603679) (lf 1112518862144634928) (lf 17114603679) (lf 17114603679)) (node (lf 141304224719069) (lf 103364428267546) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 34636831121423) (lf 95669054717996) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187741) (lf 8486529190285791756334) (lf 106115557187741) (lf 106115557187741)) (node (lf 7584129065) (lf 738665108095631368) (lf 7584129065) (lf 7584129065)) (node (lf 141303956250817) (lf 1062970465587003424) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 15503515811) (lf 7822122132363240767512) (lf 15503515811) (lf 15503515811)) (node (lf 14295834757) (lf 639585917299965960) (lf 14295834757) (lf 14295834757)) (node (lf 1144045712696983726) (lf 6493947545257412608012) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3424565) (lf 8781587024572645507120) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 9445723872015111913552) (lf 1335429)) (node (lf 97318121808009) (lf 8264916047727113371672) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027399367) (lf 1071955126732570632) (lf 14027399367) (lf 14027399367)) (node (lf 7583965233) (lf 6936714439023520940044) (lf 7583965233) (lf 7583965233))) (node (node (lf 1206988890263601156) (lf 3441023) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 62126769446953) (lf 900818891990007836) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967193) (lf 974880) (lf 8120967193) (lf 8120967193)) (node (lf 141303956283577) (lf 96766553096206) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 87421711769747) (lf 105563317338136) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622761) (lf 9298167911833444024360) (lf 12416622761) (lf 12416622761)) (node (lf 70925010214945) (lf 1112519963803762768) (lf 70925010214945) (lf 70925010214945)) (node (lf 17249067259) (lf 8707800036183045177370) (lf 17249067259) (lf 17249067259))) (node (node (lf 87046201075363972919820312) (lf 105565196386356) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4362592315) (lf 8855446067257749012544) (lf 4362592315) (lf 4362592315)) (node (lf 68727060930661) (lf 108860778528776) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195149) (lf 7674737337554715590692) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3342673) (lf 11074084997) (lf 11074084997)) (node (lf 33538124849165) (lf 1008916277895102488) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465167) (lf 792710503654096908) (lf 5436465167) (lf 5436465167)) (node (lf 1153054011731607728) (lf 8117360102938608271372) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 95668115988618) (lf 14362435670) (lf 95668115988618) (lf 95668115988618)) (node (lf 8855301943827497320616) (lf 8486529180390187106332) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 2056411) (lf 936847139790258212) (lf 2056411) (lf 2056411)) (node (lf 16980598971) (lf 8117459183229922230286) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241361947) (lf 102265050841116) (lf 6241361947) (lf 6241361947)) (node (lf 1126004373065261234) (lf 7084360466799689891884) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7852630117) (lf 6936606350433440595976) (lf 7852630117) (lf 7852630117)) (node (lf 70927023743041) (lf 1071946878649925664) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 88255274378863047984037892) (lf 15436677222) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 1035953272043389028) (lf 17114325179) (lf 17114325179)) (node (lf 139104396091565) (lf 8707754990291166740488) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162395) (lf 140749300564016) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 10134560903) (lf 10134560903)) (node (lf 1062946280693858444) (lf 9371909843336049639448) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131956429430984) (lf 98415820406798) (lf 131956429430984) (lf 131956429430984)) (node (lf 1859795) (lf 8707854071681992327180) (lf 1859795) (lf 1859795))) (node (node (lf 10182981059645553180676) (lf 810733704162213916) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 93091568025198314593337380) (lf 6641611585233067819048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709890928797) (lf 16577691740) (lf 123709890928797) (lf 123709890928797)) (node (lf 68726792364093) (lf 891797393312579610) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730843) (lf 98967321215016) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221977629) (lf 9150611975841031946284) (lf 35738221977629) (lf 35738221977629)) (node (lf 1108016365720846534) (lf 8781289765007005958152) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 141304359002337) (lf 990895278289027104) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8412526040113757855906) (lf 136354877866086) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197728433) (lf 9372081019704308629600) (lf 141300197728433) (lf 141300197728433)) (node (lf 132507192090799) (lf 78074720927756) (lf 132507192090799) (lf 132507192090799)) (node (lf 3408175) (lf 129757136912476) (lf 3408175) (lf 3408175)))) (node (node (node (lf 110512261111943) (lf 3482023) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403384938639) (lf 900812294920142876) (lf 131403384938639) (lf 131403384938639)) (node (lf 134155184283858) (lf 1071955127135223822) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443547861) (lf 846754799298019342) (lf 16443547861) (lf 16443547861))) (node (node (lf 270361) (lf 131954818244720) (lf 270361) (lf 270361)) (node (lf 1466519) (lf 9150449844055423057960) (lf 1466519) (lf 1466519)) (node (lf 17114521759) (lf 1112503470458011718) (lf 17114521759) (lf 17114521759)) (node (lf 141304224522429) (lf 129752707727386) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10671579279) (lf 117659287601196) (lf 10671579279) (lf 10671579279)) (node (lf 139100906021037) (lf 9297996781644673400884) (lf 139100906021037) (lf 139100906021037)) (node (lf 1621357445350457384) (lf 891787497707929608) (lf 1621357445350457384) (lf 1621357445350457384)) (node (lf 9482770506747171700928) (lf 1153051255569743904) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 8486285992611741450374) (lf 6641539518842936737816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14228717700) (lf 806229004821676040) (lf 14228717700) (lf 14228717700)) (node (lf 62129856946257) (lf 8117261023746805940236) (lf 62129856946257) (lf 62129856946257)) (node (lf 3424567) (lf 8117459208518689669180) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3277117) (lf 8117504250012521594950) (lf 548869)) (node (lf 3288670245) (lf 6346436649659320827928) (lf 3288670245) (lf 3288670245)) (node (lf 56630687948871) (lf 16577003528) (lf 56630687948871) (lf 56630687948871)) (node (lf 70926084202577) (lf 9395503116) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7379454317793297612932) (lf 3252619) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176731410574) (lf 6641602571436743295004) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14430036119) (lf 846775146571595802) (lf 14430036119) (lf 14430036119)) (node (lf 1040503) (lf 1071934784021987342) (lf 1040503) (lf 1040503))) (node (node (lf 10268885128) (lf 1144037459983581280) (lf 10268885128) (lf 10268885128)) (node (lf 2023591) (lf 1117002670025932840) (lf 2023591) (lf 2023591)) (node (lf 139652608213150) (lf 1071965574978715718) (lf 139652608213150) (lf 139652608213150)) (node (lf 9445872513900345131228) (lf 8707655920994969059354) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 18144022470681) (lf 138550008840236) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557073053) (lf 1135017069340753972) (lf 106115557073053) (lf 106115557073053)) (node (lf 8255283307) (lf 1152996279987732488) (lf 8255283307) (lf 8255283307)) (node (lf 3162371) (lf 114360215797796) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3342663) (lf 1335435) (lf 1335435)) (node (lf 792726454291169416) (lf 7822203197156533583896) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 745551) (lf 806222408020246540) (lf 745551) (lf 745551)) (node (lf 141303419363537) (lf 9445471633052583362572) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 85771370446980) (lf 10201686040) (lf 85771370446980) (lf 85771370446980)) (node (lf 97318524526761) (lf 9297996768450533867548) (lf 97318524526761) (lf 97318524526761)) (node (lf 1794139) (lf 114361222430752) (lf 1794139) (lf 1794139)) (node (lf 140754200477880) (lf 129751902421006) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 8043492070650799079562) (lf 125354526933016) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 9371972902526925963304) (lf 16711688377) (lf 16711688377)) (node (lf 140752589652176) (lf 1071977669606621276) (lf 140752589652176) (lf 140752589652176)) (node (lf 17114718399) (lf 9445723842328297963546) (lf 17114718399) (lf 17114718399))) (node (node (lf 11208532131) (lf 131953878499386) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 9150620994035402981440) (lf 4228341791) (lf 4228341791)) (node (lf 13429788193594314407980) (lf 140746616209416) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162383) (lf 8117504231320823922724) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3293529) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 1135017067461705752) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513271053890756686) (lf 936847138179645452) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056437) (lf 8117414146134136815628) (lf 2056437) (lf 2056437))) (node (node (lf 679955) (lf 16644137080) (lf 679955) (lf 679955)) (node (lf 434227) (lf 9150666010240467468316) (lf 434227) (lf 434227)) (node (lf 12839492374438441861204) (lf 1153019921904435236) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846119099) (lf 8707800029585975410702) (lf 16846119099) (lf 16846119099))) (node (node (lf 4093911069) (lf 123155772080156) (lf 4093911069) (lf 4093911069)) (node (lf 35738222026805) (lf 9150449846254446313516) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443613413) (lf 8781280757807751200776) (lf 16443613413) (lf 16443613413)) (node (lf 70926889394241) (lf 13959299104) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 125905424130211) (lf 131955623329876) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738221944865) (lf 1117024662405972080) (lf 35738221944865) (lf 35738221944865)) (node (lf 1135037413930598572) (lf 8781587002582412951560) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3178785) (lf 130854501072956) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 13355835527) (lf 13355835527)) (node (lf 26941189316623) (lf 8486529178191163850776) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698586323) (lf 16577052686) (lf 14698586323) (lf 14698586323)) (node (lf 8121131061) (lf 9445804899425009385484) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671562903) (lf 1134992877333479452) (lf 10671562903) (lf 10671562903)) (node (lf 1098981675520925874) (lf 9371729708147047514152) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1135030266232520860) (lf 17181335680) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792886373586534460) (lf 6936714446720102334490) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990895282651873420) (lf 117659019165736) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 33538661785629) (lf 9150666019036560490540) (lf 33538661785629) (lf 33538661785629)) (node (lf 7584145509) (lf 6936669400828223897608) (lf 7584145509) (lf 7584145509)) (node (lf 141304358772929) (lf 1062958370958917664) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3154452519) (lf 139654620758136) (lf 3154452519) (lf 3154452519)) (node (lf 1153027620231151792) (lf 9298240003512342544486) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131407411994799) (lf 8117206980551277395980) (lf 131407411994799) (lf 131407411994799)) (node (lf 3211569) (lf 8707709976285125509168) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548871) (lf 3375425) (lf 8707854103567829532742) (lf 548871)) (node (lf 3825606697) (lf 8264898033328603856920) (lf 3825606697) (lf 3825606697)) (node (lf 127008023060679) (lf 846775145363636232) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194641) (lf 936825693675978764) (lf 7584194641) (lf 7584194641))) (node (node (lf 122891) (lf 3375485) (lf 122891) (lf 122891)) (node (lf 26941189365801) (lf 7895981168451274506268) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167513) (lf 990890334647713818) (lf 5839167513) (lf 5839167513)) (node (lf 2089207) (lf 6936714440123032567822) (lf 2089207) (lf 2089207))) (node (node (lf 12349284488) (lf 1144052853146370172) (lf 12349284488) (lf 12349284488)) (node (lf 3825639465) (lf 8855392010868080934952) (lf 3825639465) (lf 3825639465)) (node (lf 6510321697) (lf 990906273405468723) (lf 6510321697) (lf 6510321697)) (node (lf 9335178535360133824700) (lf 8781496940485470027802) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 53328528793625) (lf 123156980039726) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100905971869) (lf 9298194940028278063156) (lf 139100905971869) (lf 139100905971869)) (node (lf 16846266603) (lf 7305649318299359805448) (lf 16846266603) (lf 16846266603)) (node (lf 3178761) (lf 7305703376888051138596) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3260747) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 8855247886883911794712) (lf 1417261) (lf 1417261)) (node (lf 12175328519692063621130) (lf 1112473779751305228) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 141303419347121) (lf 114358605185036) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 43433863667727) (lf 11543863340) (lf 43433863667727) (lf 43433863667727)) (node (lf 132503030849705) (lf 8855301932278463594524) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107586587) (lf 135805658841120) (lf 6107586587) (lf 6107586587)) (node (lf 8389615675) (lf 7674638246268285353998) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 138548666662936) (lf 1286173) (lf 1286173)) (node (lf 9150449853405299277976) (lf 9371981909726180720680) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15369789603) (lf 1153051258992459884) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841393) (lf 11006148640) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 9372026958916594040896) (lf 8523341855) (lf 8523341855)) (node (lf 139104396091627) (lf 8707655911099364409352) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326223) (lf 8781641061171104284708) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764803079) (lf 3244381) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577741) (lf 9150539907251877609496) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513271053890756686) (lf 1112518859728715788) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056439) (lf 8707754992490189996044) (lf 2056439) (lf 2056439))) (node (node (lf 945853788618670227) (lf 711652313336627224) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1482931) (lf 8264916056523206393896) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441811996) (lf 13289021510) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727732019293) (lf 8781641049076476379150) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51131384602653) (lf 136349911810076) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064504365) (lf 9150539918246993887276) (lf 33539064504365) (lf 33539064504365)) (node (lf 1099008066820260004) (lf 78074452492296) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926084087873) (lf 17180917792) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 95119098552453) (lf 125359358771296) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862469153) (lf 9150593983432754987092) (lf 70922862469153) (lf 70922862469153)) (node (lf 69826572574767) (lf 9445723832432693313544) (lf 69826572574767) (lf 69826572574767)) (node (lf 3326241) (lf 129755660517446) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (node (lf 11142328850567662002214) (lf 9150666008041444212760) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1744981) (lf 936847138313863182) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 6936669404126758780942) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642899) (lf 109962706640940) (lf 14429642899) (lf 14429642899)) (node (lf 1515699) (lf 9297969753449839362088) (lf 1515699) (lf 1515699)) (node (lf 15101288607) (lf 1062946276330856496) (lf 15101288607) (lf 15101288607)) (node (lf 139105067180221) (lf 8781388854094412939290) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 18144022454287) (lf 131952670539816) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899919622172) (lf 1026930677881012270) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7584145449) (lf 8707556831907562078216) (lf 7584145449) (lf 7584145449)) (node (lf 141304224686273) (lf 1062963868517138464) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 11342766215) (lf 6641530511643681980440) (lf 11342766215) (lf 11342766215)) (node (lf 680003) (lf 135803645329459) (lf 680003) (lf 680003)) (node (lf 1080995317913796782) (lf 693631310576697356) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3326257) (lf 8781541988576371720240) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 9445804931310846591046) (lf 1106053)) (node (lf 92919941079177) (lf 7084324427007554584600) (lf 92919941079177) (lf 92919941079177)) (node (lf 126457260597382) (lf 1112503466297262088) (lf 126457260597382) (lf 126457260597382)) (node (lf 62129722499121) (lf 1152998479010988044) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269899) (lf 3359103) (lf 1269899) (lf 1269899)) (node (lf 62126769446959) (lf 9297933718055750565916) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120967253) (lf 98417296834592) (lf 8120967253) (lf 8120967253)) (node (lf 991349) (lf 8707601871202370748430) (lf 991349) (lf 991349))) (node (node (lf 85232590831888008332066826) (lf 95667712540696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120705081) (lf 9150548923247225389096) (lf 8120705081) (lf 8120705081)) (node (lf 8657838161) (lf 1062963869255565392) (lf 8657838161) (lf 8657838161)) (node (lf 14093889002893577470014) (lf 8781541976481743814682) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 53330676293657) (lf 136351119769646) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808194401697948) (lf 1080973874617516096) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1941613) (lf 8781388844198808289288) (lf 1941613) (lf 1941613)) (node (lf 3293449) (lf 8781442902787499622436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350157) (lf 9150449835259330035736) (lf 33538393350157) (lf 33538393350157)) (node (lf 15705260170) (lf 9395658764) (lf 15705260170) (lf 15705260170)) (node (lf 1153054011731837104) (lf 140746884644876) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 96217938911367) (lf 12886040640) (lf 96217938911367) (lf 96217938911367)) (node (lf 132504104607917) (lf 1117002669220626460) (lf 132504104607917) (lf 132504104607917)) (node (lf 16846135515) (lf 806241101328810020) (lf 16846135515) (lf 16846135515)) (node (lf 17114833147) (lf 7305757407988951777294) (lf 17114833147) (lf 17114833147))) (node (node (lf 51129505521691) (lf 94568469331996) (lf 51129505521691) (lf 51129505521691)) (node (lf 105016045559963) (lf 9372080988917983051816) (lf 105016045559963) (lf 105016045559963)) (node (lf 1053968771944571042) (lf 6051162634893771505672) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 70927023808609) (lf 936838887815544864) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 55528894341157) (lf 139650862661696) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 1008923977697722454) (lf 17114341567) (lf 17114341567)) (node (lf 139104127639725) (lf 8781496930589865377800) (lf 139104127639725) (lf 139104127639725)) (node (lf 3277077) (lf 120958090969136) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (node (lf 130304812884109) (lf 8855401009271242670104) (lf 130304812884109) (lf 130304812884109)) (node (lf 15034097864) (lf 1153019920293822476) (lf 15034097864) (lf 15034097864)) (node (lf 2056419) (lf 8707800028486463782924) (lf 2056419) (lf 2056419))) (node (node (lf 10182981059645553180690) (lf 1035911486507892760) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1482805) (lf 9150359772062875484200) (lf 1482805) (lf 1482805)) (node (lf 121510733455517) (lf 13959618640) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889492541) (lf 9445804900524521013262) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51131384569869) (lf 105563719991326) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860077) (lf 9371954890327439704108) (lf 68723570860077) (lf 68723570860077)) (node (lf 6912794663) (lf 7674485120582419595272) (lf 6912794663) (lf 6912794663)) (node (lf 116061638501487749844697152) (lf 1062946276330831904) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 99517413499013) (lf 139653010145376) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744817) (lf 9372026976508780085344) (lf 141300197744817) (lf 141300197744817)) (node (lf 110621361578709332567638062) (lf 5682236762817187397644) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3309861) (lf 129756331606096) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740061028098481635332) (lf 3244399) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 105015240155279) (lf 9372062965723380514840) (lf 105015240155279) (lf 105015240155279)) (node (lf 7852499029) (lf 1062947927880466446) (lf 7852499029) (lf 7852499029)) (node (lf 16980549861) (lf 738668406630514702) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 1116998270033264704) (lf 1253401) (lf 1253401)) (node (lf 2023609) (lf 9297996775047603634216) (lf 2023609) (lf 2023609)) (node (lf 17114554583) (lf 1112519961656279088) (lf 17114554583) (lf 17114554583)) (node (lf 141304224719037) (lf 108861986488346) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10551816850933027127318) (lf 98967589650476) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 139101174472891) (lf 9150611976940543574062) (lf 139101174472891) (lf 139101174472891)) (node (lf 8120999977) (lf 9127067656) (lf 8120999977) (lf 8120999977)) (node (lf 141303956119745) (lf 1071977664975962144) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 11745419399) (lf 8264843990133075312664) (lf 11745419399) (lf 11745419399)) (node (lf 15369576581) (lf 806222407751811080) (lf 15369576581) (lf 15369576581)) (node (lf 1974385) (lf 6936669403027247153164) (lf 1974385) (lf 1974385)) (node (lf 3522869) (lf 8707854091473201627184) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 9445804936808404729936) (lf 1138823)) (node (lf 101716168319113) (lf 8412490000317058220056) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512009) (lf 1112519958971924488) (lf 13490512009) (lf 13490512009)) (node (lf 70926083956785) (lf 7305649320498383061004) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1206988891270258698) (lf 3473791) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11215908654132681343016) (lf 8855247889082935050268) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1549291054145634328) (lf 2023456) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 140754200477940) (lf 103363622961166) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 102815008792731) (lf 13423018008) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 9371954888128416448552) (lf 12416622745) (lf 12416622745)) (node (lf 15101305041) (lf 1153035862406725683) (lf 15101305041) (lf 15101305041)) (node (lf 17249067247) (lf 8781587012478017601562) (lf 17249067247) (lf 17249067247))) (node (node (lf 10625756967207516225564) (lf 123157382692916) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592303) (lf 9150593972437638709312) (lf 4362592303) (lf 4362592303)) (node (lf 62129722662957) (lf 114358336749576) (lf 62129722662957) (lf 62129722662957)) (node (lf 3244301) (lf 8117459195324550135844) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122437) (lf 3195219) (lf 1122437) (lf 1122437)) (node (lf 59927477723173) (lf 1026930676404617240) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449731143) (lf 792710508217499660) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011597390000) (lf 8707655913298387664908) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 783713206178758790) (lf 15033524320) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1080961229026328744) (lf 8855464061865049227292) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1794203) (lf 1112503468176310308) (lf 1794203) (lf 1794203)) (node (lf 17114816747) (lf 8707754993589701623822) (lf 17114816747) (lf 17114816747))) (node (node (lf 33537051025421) (lf 105563585773596) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150620029082) (lf 9297969755648862617644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693605) (lf 7305541231908302716936) (lf 7315693605) (lf 7315693605)) (node (lf 70927023611969) (lf 1153011673150554144) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 88255274414891845003001860) (lf 16107765872) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 1080989268317175908) (lf 12819226783) (lf 12819226783)) (node (lf 139104127590573) (lf 8781541966586139164680) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195163) (lf 108864268189756) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11208302727) (lf 3228009) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877965025420) (lf 8412724187497681911832) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1728595) (lf 135799215751182) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 8781641047976964751372) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 864776899690758172) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 900815594260381736) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103322218653) (lf 15839158380) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419772) (lf 936833390257373210) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719730829) (lf 102265856147496) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311925) (lf 9371972904725949218860) (lf 68723839311925) (lf 68723839311925)) (node (lf 1108016365720846502) (lf 9445372551661757775880) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141304359002305) (lf 1062952873400696864) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8412490009117514285188) (lf 136355548954736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197695665) (lf 8855473108646722584676) (lf 141300197695665) (lf 141300197695665)) (node (lf 140203907735783) (lf 6493893502061884063756) (lf 140203907735783) (lf 140203907735783)) (node (lf 3440943) (lf 130856648556636) (lf 3440943) (lf 3440943)))) (node (node (node (lf 110512261243017) (lf 3359091) (lf 110512261243017) (lf 110512261243017)) (node (lf 131404458745999) (lf 8412471988117571960860) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 1153019920428040206) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 891790796242812942) (lf 16443547829) (lf 16443547829))) (node (node (lf 204809) (lf 136352864755832) (lf 204809) (lf 204809)) (node (lf 1564839) (lf 9371810772940340330536) (lf 1564839) (lf 1564839)) (node (lf 139653010899158) (lf 990900781685899334) (lf 139653010899158) (lf 139653010899158)) (node (lf 139104664527069) (lf 130852219371546) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12819095707) (lf 123156845821996) (lf 12819095707) (lf 12819095707)) (node (lf 139100906021021) (lf 8486367063997741006900) (lf 139100906021021) (lf 139100906021021)) (node (lf 1621361844068073512) (lf 936823494652723208) (lf 1621361844068073512) (lf 1621361844068073512)) (node (lf 9482770506747171569856) (lf 1153052355081388064) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1384489) (lf 6862900447727854010392) (lf 1384489) (lf 1384489)) (node (lf 15302459524) (lf 135798813097992) (lf 15302459524) (lf 15302459524)) (node (lf 62129856946225) (lf 8707556834106585333772) (lf 62129856946225) (lf 62129856946225)) (node (lf 3359035) (lf 8707755018878469062716) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p38243 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23e4482819111b6430447648d189e213d40c688b6917b22f427a8113119243dc467d0d30a4d22f67de851b21ae23ca351c32d0d4522ee04b8095076a03cc0c248b3916623cc47588d4916722cc46788d09167065c47444f1a1ae22da1c1c3b70eca0fa2089c113117e0e0c27888b3114d13c61c1811309e122ce04a8097031e22ac1da818501e6124c45e44f1864a13c4084489789ce0eba278c0270032007c0758a548707044c45f88b721aa065c87288a70327039c08441138226064c45b4113912e044c0c984f121de0e0c85588a887070f9c87988a90706137445980d1117543be0c388a689e3044c87781131f7a0c9c19288c7114e1cb446584f11133125445e4897a1ea22aa089c193022622da1d7c097012643f46fa8335829a3c12089c7770ef21d9c39590f5012e024c45588cb118a231c34383af0d5219942908717112e226c44c8893111e200487c8167216622a445a83590592044c19a50f9868a1b8436f85a1115e0e1c1b988a9116a04dc1648334a1eb064c04b809509e643d445e88b7076a1ddc0c288c701ce125445350f583260c5445b50e5812e0254407c2f505e2061218ac097012a43920c9c1931f7a1ccc18a84f511950c5687c88aa83271cac87c90f5012e024c45584f511961a1c354910307461c5c453889703260c5444c88a9101e059c1a283d0a207025c04a910181ce061487fc2f1021143f609981371c7943ee44c8896a1f343d41e28097012605b40b181888fe71fcc1e850f788a622e287ad0f50a423ef40c687330e86232c463868f20fd43d627a85211f7a1ccc46550f3916e229c878c32521df40b4876c30107d143ae3cd90e991161ef4873c0c5022d43961da83e905ea0612871c11721c340dc3cd50df81e643762328488a1b70efc14083050309436641088870f55206640c881b1129435e04b80270032007c04a90d509fa0f0c0c28a55117e065c45350d59156064445f418d9156063445347f591121fd23ffc8990ffd233e0c888ce91d706340cb88ea91b724140cb88daa1a7137c0c4c8a9031222aa868c8b7118e1ce446550c78766431a85ad0b51151431e0f682ad05011a8634686a0a1871a3435149018cee16e438348f7878217ba47ac8f7120224243a688f491ef23dc861874911e5430e3a5874d1201241e33b90c2913f0c8c1db82b907c51fde44f90c7120d1e2e3c587f6a19322dc3a588c48313062445b50b5812e024c85a809701264322867c4dd02c542be26f90aea193051486450cd859e0e1418d867b05cd42be04b8093215d432e70390c99c6204dc6f9490791f61d3448348e9831e23a2175c2cf05d5431e39b873911e542ce04b82d12165431635b8708a18716e438450c181ce0f0c0c250b5a16a054c09e8deea17f066c85ec79d217722343e450b98cf61c2a85bc78b103142d604b80931c2204e477050b387620cea43fc68d0cea0c84350478d8f1a21fc32148118a5615823f9c81111261fca3fcc78d0ff20bb2858c1f90bc2158a857c38902cd42b635b8662a157025c049816291ef23dc3a7890285d30b3c174490d9f720904714490b9216243439988f6a153090c7d850a78d5e0cce1648332850f1adc3944285850a0bfc14350a59446125c50d50a3943a298c2cf8a5e83fb069c0fe50a190f21eda388c4b9024d0b9616782e48e1b1c44323870ca13f1a343388a58a13b19dc387909b8cae153a84cc2d10675425e3469096a08f19e43874b1785da411c4074aff8d1a2c5a1f5c69103ea14cc2af410f8c8e196423e4107821e0bd408343e787d60bc41f34afd95fe2be439b8afca12f0cac33986a497af2e8c5eb874b17b542565d58be90e662faa849c32904554246020906c90c30c9408643d787be0f5c18547898f122182054c09304aa0104054508f864608ac846c2ff07c51a9e19386a6a117010c1ff508985da421e3ef88890ff9420e3469082a10b024c02180a8a1070cac353489f921a240c39f88f690bb1604434888d10b91c6612380a884e31a1c1d6871904e221f644f87e190fa1f82840c71f0a4617c421884fe845b07c42b14227844e0bcc1164a5986561a9252ac0e701ca1404219802a949f29545278a590916299283fc32d0d4d2c5e19686a494ef29dc58b8b1b09162c4253bca77162612345864a778922125c5854a55949229542468a4a9493124424b8a4894bb29dc52e848d14a541f604a80baa0f707e4295855ea0f319c434f5077806e08cc83ac09d20e70a84838c79d111a1f9a837c095017202ec042808301e60efc194902ea0db024c054506b8f4241a643c8850a0cf19dc33150658066083403a50638b1610da830c63108b51f5e42b87d6a0bf12ec331505d8c46162c2e1505b80aa416613480b2a0af12fc21b5033806e40cc04ec08d0139415602780748d4719bc35140b3811e02ca829c329044941464498880903b222c40e504f8fa222343c8504d8bfe1692825c2dd20930bb43f8904791321fe2822c21d0109410e07c819aa0830154059503f8c46116281ec555169540ee3cd903991161e9a81bc88b0f7940d643788570f4540ce0de879f0fa7221c3e950318a7e1692817c69103e20c2a19fc3bd0d860cfa0eac1c703aa00aa816c325021140ae8158be50aea2caa815c5670ad62cc2814c1f10abd409e18682c7036e0d6c16e41cf886a07160e281cf0055) (ReplayFast.packedGroup 6 0x2bdc1a38aeea2830c941f051338856109c433886f1116215c3de87a3022e000c050510988ea1332882c03100e543a615187e7111a21a48a24fff812a3ffc874812f220a3d6c0538017026202e40be8f0aa20b43a4882813b028e3b72874cfbf1ffe10a4892910502da05f47a283c721d2453478a85a710d222343e49140a1d3449421491450856109c8748866a20b3ffc8929105078e4422892c22f046208e48488fa0a21310a48a28095226621a2882cfff013202b404a8f672212449411c8869017a223413287e704220a82857c52308b53ffe7ff90ab1eb6051472250ab82a2051c7064fff885610a48558fff1c8a08ec85750ab812a10a488c90ab078e44140b691531c9e169c434888d0f921f9c0cc82a304ca04048a88d3ea2a7446485583c7012a10ac214809f0f461e7442b888d10de1fb43e485a70546066413281011b7a454602d80baa20b4464882511b90da0dbc43c8806a23308e411b8e4ea20b02542158429220a22343f390ab078e0a8c13280bf00b6446469f90af1b794466716911b223142ae21591092156383288ac80d0f49400e801843d1d4143ae0b690eaa1f310ac88a5003a00605b489490f91ffe3d6c0be8f0b0852169c433888b0f7a04c4873c42b084e439a8a7c05b20f9450e43c87cca1f3450c894900302da05f47a283c7229a04d487c514d812a10a478a8d690b4e016c43480bb111a09948a5c7e7054543e621490f92289452644587e4a1f30f1c87c5147911a21328a1d003225210a48a191458b4e3f3a8a1c16d10d222343e48f45078e051c8a0c0f9033143e6434888d0f9243ae28c819ea00710f421d9129085243e48018ec11d7e3b0c75b912b0b4e3af4436887910a239fc2139140a00710ec89490f9085243ac8018fff2002169c895886d1ffa21e44288f5b084e144c89fc149099544ee0318488a2271a4c24450eb887a10ec89490f90852109c87580992222444c8928dbd225e169c89f8dbaa273146422851139e8a44ec2149129222644e42d35113a01e144c8895139878e44e28a0c513223d444e889900ea27f144c0a7913d90da41a4265513b9e8a10ec89490f91fa60f1c214912d0e3e40542d3913990d222343f3913784220a9289ac4b30a0543ae04a90eb078e4414899c88d0fce44c61518265017944be6df8dc1225712cc38f912aa1d710ec21584291ed63da4875871f1eca44b6259912b8a42140a894cfbf224f08e47e751259cfe38348888d7ca247147422851218cf21c22888c0932221447e0a784caa23b025488850f9885243e42d38869111a20d488b511b805e43da87ccfff079243e4395828d07ce3d9c28e89aea23302547ff828d1c9e441444687e705460a9413281ff017e008400b802300b636f40178205013a3e843d18857101244640978157027e403c3888f14a2330dc416b825f03b5445e28b8450a20b0254882911180b602e287ccfff0e560a3421585092226403c88883e71ece21bc87c88571c9e1e8c88ac14b013d444e7ff8155084e132c428887910721142888c5090852169c7ff872b051a10ac88483e721f2393c0a5809f221f1e94885c80d107a114287cc3c908524434885803b008243e2886c4df1369442e21e8ebf012a029a884c4291ece3d6c11c85a6a20f233c31d51058f3a21a421485a71b7a393c881c02f013943e61e7851d0c3e43e444688690b4e36f47d0820508a20a9487ec8f9107543e641a8450a1ef10a486450f58d261a3c28350f38d261a3c27f50f185f6197c2af50ef805e01d2875cf672182383276ec17d1db9439609990eb11d51f0643c87c0a1b718a42f846f78e3e140a375c6eb0dee198a86bc061083e105a86ac2810be9434e1039076a193243c04e50c18dba090c0ab90af8b4e42ae81a809ea0eb23544294a5585aa0b4c015490fa06a169a485c85710de169a482c02f042241d247dc6cb0b4d23e642b87ec91e720f442a844911db109c26448eb811a00d40a2809a91d3021404183290211239e01f83fe91bf144c22848db806a028481a85a491ab215c43748d188621402467c5db086d232e195822a8b9f1aa4343872f0b9e1c5245ec2cf063e0b9a19dc2d1067522ee313845a9157242c45588f90e5a23ea455c7390e86243a44cc0730f4f1e9c445878e912f38240a08f548ed701243b1c09d0ebb1e74446879100e51d6e04e86a788921a8e3d2880d10790cee1dd833a875f221c3c943158d1a1a9a0c4c699118d044e08988c9062a06241c486a307cd0c561d781890eb60c54351c6a303121d7c278475b8d46044c219889711cd1a8e08988c9075e06243b88315862a22aa1d7c1890d4622a40c58187075e22fc453852121e11a8e0c481130d4613c446483890ebe0f9a351c189022642bc46444f18866140c45d84fe83232234434418983220624278843309fe03cc87288bf116e065c08488a689e3044c46484f1031213cc87281910d463ef43b588c71132229a351c72b21864342278d1030311063604b809521b506260c88113012e024c0c484f1031a1d6c47c418d9f7a044c219850711961ce4349818d118e1a8c46444f1832210cc2814189832210cc28180970126062429081628323234408984f109ea0644464875d119d06462788523022623247de868f0d46064486488c68eb7233c28f83af02c6237a0c8c113012e025445e875b0ec6)) (q (ReplayFast.packedGroup 6 0x38ba8abd0f91bf604d487351339c1e3b7c09f91329fff10fc21c8f7121f2396207ac0af087e110421c86cb22be455c36580f5015d28ce29c85a481eb08e421f843909663ffc27384e31ee204bc0ad83c71e3e12cc21f8439051a28cc6e390ab02da010c23d847901e928ce8888a33229d455e36580af087e110421c915722bf31c476484b322bd455e05786cb047210fc21c84b309ce3ffc72c8f71078e43e43d188570fda0a8c132915722cd45de78c8076a2eb21e43ca517388ea13228b8c0e711d145be4d88453135545ae1089169820244ea8b2c0fd03454566264912fa28e20d2892c53908de100a88cc869111a20d280bc47f093d3ffe895818122d502be7df8fff015e405a86fc5231175405e7e686dd1f9d3dae19283e10602042a78cc7910f6722343d94793910e1e4c89d4f1386020f82686c3c701fe34161088079806201e41528c8b8f26221c3f44af788f611e48a4486181ce21823e7c7a12286068a3dbc04508051c8e271847b067b11e48b640af8f6e3ffc365851f0966139c0978af7015e056c19e8ebf1ece3c540b783c721ce1ef444587c701fa066219ec51f0d9612cc273815b09c604bc36b833d078e1c8c7618f1902de42ac8a68dc08e471b2c28f84b309c61c8c3dad12b0e3e13fc34990de8e471b2c28f84b309c6139c36b833d078e056c097828d1a0a010c23d847901fa03d40b68f1281eb43d4280848901d603bc07a453581fa035219ec4b30a3e3dac73f8ca508861f3c7b440af95ee3ffc3db91191f9e1b2c28f84b309c611bc273812f0dae322c0b0809708f611e421b845b015e3b0c6858d0d0886452480b40af8c4e025c1e3853521f200d407e87a30f3a1e7c42b888d110e1fb43e487b50546066406a816d015e03042818c6b025a1c74391833c916713fc34980f3091114d66f184431ca103d687a85010a06122438e872305ea0bf407a866307c222cc21b85350055322e365851f0966138c64584e69dbb221c3da4d059ce2110c78b4c8b9cfe328c6528161088611ec23c809722da3da257bc7b70a3e12cc7ff86cb09c63414897816d224a139c0ad812f19163d9c78a83c7215636f457b914e99171edc28f84b31ffe1b2c2718d0508ae44bc0c0816d08b64494273815b025e0a3436b91590b963b741e384790846041c31b8c8b1826122407e9164991742ac07c8c8b123a12243b284fea2cb13fc3b2891ca2bb07b41414edd82da3b7487387bd11161e3c2118d7d0422456e07f913b806201e2897c09521ea140489d80b89a0b44647ff86cb0f6e147c25984e309ce04bc215912f1ece393c1e3809f0f46215c3f682a304ca455c68280950966147c28080bf2277119489d512f9ffe1b2c3db851f0966139c8ab8fff0dae446404a87b70a3e1b2c25984e7025e138c146842b08521404281915d078e44748978e531b82027c3d1885710de1fb42d282a3054a14e413281ff040a02fc8ad8fa4a25f12cc87a828d22561c8c897516185a20cf2897c465012a44ba8aec51f09661404232850321ea02547b5912b0e4644be244830500c60a0c05f47b78f6e3f2a855c0f91e27439c0cc8ebd8f7a340644587c6946705b457b47cfa2561c7c8ae47b79ffe10f43db8ebd146605b40be8fcf0dba3d9478981350a321f3a519cfff087a1edc75e9169215644445198f67201e36f41e38513029e040489788de946710ec36e901120263d946dd871f078e28cc78984bf0a06051c8b04a339eca0f1c21d90110e3e0a3409a91610a06141425d8f651a02122428c810105ea0c0407583e11465442e02d803b01091f3e8b1910b0f9d4586284810108a244be0d19129907a31b640687ce8f6f10ec21e8fff0d9612cc3db8ebf18da3b0436b91608f6f10ec89490ab1ffe1b2c3db816d02fa06048979159a2ca45ac7b58f19078e04d48ac516da29210da8acd0e70f7a222c3f287c7054a06640ff80f701f245646e0516b8966148438f84e309fe437634990dca293164c2c8866295ef0994151914915ed45967b48f17078e04d487387bd11161f943e382a5033207fc07b80f91b7e456602d803b01011ede7ff86cb215644a43db912f8dae3f3a3dbd1590876444489784b30126405c7b48521078e139c271812f02b611bc78b80f9018a00c406a87b50f6e221c43c87e90f2a0a8c13280bf008e01ca855cfff085610a485591651f9a43047e751698dae1b648075167812a02f275ecebf0dba3af28b2ce4f0dba39328b1c3c7033d456e00b802304be077a8acd12b1fa542ae7e59119051a10f421d90ab22c63afc7b38e4f202a0f1c87c879d111a1f248ad91590a3a05b40cf5163887a10ec2598fff0d961b5c8ad8c6d1d824586761852122bf44ac38f84e322bb437c27f515ba15610ec88c8fff0d9602547a2915b078e43e43d1879d10ae22343f687c90546099487580bca2b712cc7298e510a4244ac8ab84e6a2b344ac1f3825f12f1455e0be8160a2ab097c54551538bc6097c5a24fff9ffe3efa8a8c0c501a54316259912b218a140a8a6c42308ad449e2ee8436a1d31c7c2f844d989b210da801c66f0e1d3ffe7ff81471e891af635e833c9fff449c7a283c71ffe400c21490e91f9e3f2c2d38869111a1f247508443015e3f440cf850908b6189c28d8fd2a1d30f1c874514581f201c2874c42921d12bde3de90e6900b1f9c446880495df) (q (ReplayFast.packedGroup 6 0x43e607f8072811709047c140898112005c04550c18cee1c2285dc52508b542ae02790eea10f040428781a2a0a3013c437501f85da190c82887fa83cb097c0eec1e5003a077205dc09500ca09f405d5003896a198a76fc167126d344e76f814b1a253b7e707813f1dbd3ffe30b8fce9db71e0480187828f7f22343df47cda2ea1f32426d0bb109921468ba88509d931f240d14b35812a12fc0be8b349bef3b247058df7026e391a764cec9026605347864ec99eba050476d4def847638aa691c7911a2f084489d4d118f221e76446879c9a1f07441134d0d82fa0592680c3cf1f9132a61e786d5136931c6018905498df00c44374c4984763f125d4c04507fd2e6e01780bc867f0b4419f4b378966139259ac127004202e2555c6dd0b4d2a460178211013a41c41524a79966a2c7439b8b3691031e74446879110df0404039486990d2052c09a814f1bf921a64348157028637ba434ce11027e3b820f3c429084e1b740f348598dba26d2403c6570b2615842fa47ef936e26bc39b89b28fdb145426547c58a3e22ea3dec10905e60a0a37bc3c70545122640687ee8857119433141e7a27a169a05ec21120a902be0578439017a3f0208cc8810c8502f605780bd189103d636c89b4817b03d405e80af088210e42148427047204641e381e702da10ac76286dd029e169c434886d111a21e43e4880710a20dc424484cc8857079c21c817d085604d40a78f1a8857079c0b68239087210a4213842b0b4e21a4436888d10f21f2440388511faa13341e38371091303440cc442b8dba3f520f3c44108723a8c8888239087210a4215911108721b740f38dc28857169c434888d0fce0f1c89b8d9e8633008c0ef41e78472343208cc239017a02bc21c84291eda1b742d3886d10f221440578439017a3db40aa80af087202f47b68427221103d605e80af088210e4215842901ea379476290c11d8d03d60578439088202f418c83c7087e079c0578439017a110418c843f085208e407a816d02fa046436e85a710ce21bc44588570f7a1e8c8ab41199a22343c72a81191e3503d60578439017a0c6411c87ed078e0a3412f80f509120f9c3868b490dae1b7480e448982d62a2c3bc8a92880f21643e240f5851a10e421f8319080e459c12f827f04721fb41e3848902ce12fc37b80f48fdb052c0a78e5489132a2c53c8a9107c2063c19289ec880f10ac214901b2182396218cc42b08523dbc7b690c11c1d02f605780bd0632142468b83c7080e051c22084391d8e31c46e2911102da05f46548f1c880f02bc22084391d4602bc68b8147015e02f418c8d01051a0f9c68b83c70966024c21f843918de12240b6817d09e61fb45578aab086e101c2ec8aac8fdb024c284843909be1fb436b8bad173610dc20385d917511fb66548f2089130f1c259828d07ce024c88890f50fda2abc21b91070bba164c28380bf00c6122432584650e1213a23f6c3c7020e1fb46e48d1f8202247268bc4391e8d340629080bc9953439c07e87bd1a020672638c04f0202068c3e688790f2a441218cc44108720a3429083e7063237947638e811d96052c1e3893f0fdb1b5c88643198a12148421c8319078e31c472b823702961fb487c4c71887210fc284852106320f1c2598441051a10a411c8ca902da05f463886d70b4e21a4437888d10ae1f243d190f922c6344e09a8dfa99530f9c8b38147012a31bc12f9127168931be80f863b0dae2abc26f8bac8fdb1e8c3ce8857111a1fb43e482a3033e0326132816d22cd02f605780bd019210e42208ea281930324624c4391fad03266248429047203241e38c6f0b4e219c434888b111a1ef43e487e7226205b40be8439215531be21c86d71fb5032611c8c49087210a47b986d70792169c433886910da222c44688790f7a1f9c4038c6f02da05f476f843919520a94151813b019131be88891371afd31262208439085231246f28ec71d023b2c11d86d7121e43e2624c43f088210e42598319078e03d40f3cd131a2e395c11b90f90f46215c3f682a304ca459c0b6817d02323c7207ac3c7087e110421c8429047231bc0b6817d18e21b5c2d3886710d221b4437888b111a21e442b87bd0fce201c3d190f9054a0a8c6248dfb026a03260f3843f088210ac213836f06e20b2418783a5022e032407a4c719cb6348c68f81191e4131be11c83c7051a10fc21c842922ce140c1328c6f0dae169c434888d229531be1f39153203d0c662148f6f1ee6383c11c86d70b4e21bc42b87a302a210ac04f40bd815e10e405e8fd6823304d41e3842b084e08dc87c87a30f361e7442b888b111a1fb43de87c905460a9408b81190332079c1d280c9063203d6176908704e502f6057843f088210e4214823901ea169c433886d111621e43de88071ffe024c05e8c7118de3b2474084b322560f1c0b6814721ce0dbc739833102b604ac27380cd0dea45b2898c093226102f621482390b4e21a444687e70f92219c44587bd087e10e489980bd225605b40be90ab828e0f1c1518265229e066487380f91ad502f61e382a304ca453c6e380bd02da05f478f8135215502f604980bca26710fc21c8f71225605b40be8edf0276439a7ffc429047203d42d3886f10ae1e8c057844108723ffc6f290f91d013ffe0578239085203d42d3886f10ae1e8c7ff8439225605b40be913321f2) (ReplayFast.packedGroup 6 0x8413b926102594a2e2a085470cc54a2623f92878e3e141a942c04f006245ec8e1886ea47b012491e5283844e244a940c031009221bc3c8878f0f7e40e491e5171a2e2020a93fc16f20dd49f607c8031113149ee0ad919c8e33010c38c4883882a220c20b52798bfe21ca826c585209949de915881ea4eb19dc2a75017a02e106a899c0b9226641f2939c7bb10a949c61dc9160a1e3016c878526f8302060c1855133877e44ca936c03d00b64112935c46b222549a60b680b8a4cf002c06a526584ca41f2931c16d110949863629160a4bf12cc271525d82da02fa92dc48508d94966017922d20a1495e07b819a861f1e3418787f105b9200e4018642a4ab069c18551ed828a47b4437525380c60194185517b887e45ea928c24903b9493e90a84369d7b12b40b781171d7a066a440c049110146ce256816f2366045a926c02303c1492e8a49236a493141c28092478e3e149a922c0c10a6b11d429a52438336450c3d6524180d60c2a91fc107122148f60b790e7016148ee06280d4a0770154220816f026602c481d809aa473162c91bc09720ad48d6274812b07761af2919c54b239d48c61069054a45f0404882522d8f2248ae3ce88eaa4530ebc43752278076029a912c25500820292911c24f0155488604d921fa1421e8290ec2330139486e2aa8b60a43310fc2aa8408a42f1e7404e52158b1e484e2c68662a42319fc175520f881a09942a885eea41b23e4150520ba006198c2c78436a4130c0414352078b86171c37c863ca40b089c4b152038052077a900c54b175147fe19082e6a3fb103486c9040a3f7440c68890eea3f3003481951f78b6610da8facd11013947ce2e086ff200610da8f8c3b90d7920364068b9aa3df04e48d8475d805e054c07f875d013547b6688809aa39f162c12491ce901b34448814589901a16228f5c79d014146ee01f91baa3d31be42e051e7883e152c47351e5840a03fc03b51e3863a478634082e6a3bf093c84251dd808a152c20151db8a56157a8ecc7590e15475e1138958a3ab1e7c8e9c3af22b547462c591cf8c4a170a8e6c03b20d946662219198823712b408d51cba22a026a45ec681117a02028e4c5470b8e19e420151c78afe06cc2bd51c58cf21c2a8e1c81d0f1d47062e384e1080546fe0208247014946f623480cea377107c0308082a3731c7c27f51b7818a04f408b40f1861603b4078802aa36b40e405851b38f821eb405851b1818a045a8d7c6cb0b5146b636a86150b5546ae1fe91a98cfa153a892c0390386449406d51a780c200aa8d2c0cf0055468e2fb85a4a3431b5430a85a6a33f20bc427519d8086029a8cdc717101a22728ccc04920b1465e13b9160a32b069c01548a1900622828c9c5a7232310b4265518f8a8a1534331518d8ce214ac2a750b7a16e190a8c5c71f0f01462643d85d4a30f00fc030841f0109004e81b84ad0026045a8c2c153013d460e176889ca30340dc256811b0027004c3ed517f88ea133a8bec4ad018a046a8bdc555081945e620691758baa457e43d8824a1e300f48785105809201ca878c21d010143964018332a1c700bc04d50b184f641f2837c0490161292611d910291b708ec36148a584f6459a451c0490165224e03380be91231e74361c03501390ef636183bd22c1223613490409117002c05845d78b0a09a42eb488984be24da10cc21904420c2a443c0550815221603380b89107016c83748078c9e201a43cc09121c921ce04688da90cb00d4871485f8872441242dc439089520ae11c8dee8e33024c38c481b893a292238bc6870e2d1c5634387148237024408d440987da1022206c3ed0819045e0488116816b023c05a42dd858e0b72058c08f0161102e1f6840a8137023404d409f811a027a050c08d01411af616886bc9007206c401480d911220aa176c88905d9202e406880a8fb320343ec47bb901a1eea3d7c80d0f5d14a6446852888c7223423147fd911a1ff23e8c88d0fa10466449811890af224c4484801912620020f5c85703d5211642b88a49013215c404484390f2228a41fc879108920c6443885e905f221c4214821910e20823edc88b0fb500564458014905b222c4394643910a190a415c8830c85162643285888a53216c2944463907e118a217c82f085d20a6416842e8ffb20ac21747fb906210ba3edc829085d0bb63fe82ec8f0f1fec17641eb8fb607aa00ac78700294106220808f20811dd63ba83148b9f0eb42e742878d1e0a1a83fc691216120463488810913f1d9444f4711812e1c4283dc68d20fd41e6346907894b31a3452c50278d2241ea116c691045904a604b81288257025c095412d812e04b205fc095017d0d0e168834286830b441a047298d1e1ca2093c097024d02ae04980aa814b024c05246a58d1a1a9234fc68d0d3d033e16a80ce85cf0b3c17345618d2215822b2c6910ac91576348855c8cdb19b481350298d2240a22afc6910abd158e3488562835b0b4c0d640b9812a02e2053c093014d195632a90f0a2af11bc27250e3811a04e406290e30141454e022847b229715342015003896e400a89ec69913bd44de13a81fca26709d4185487b90ae21ea898c42507fd449e13285d4a20b0234882510d8b0a175a884c5550af543e601890f8a20b00bc882510781fe20f40398799901a1e62882c09b0f4b1e94406883d0895)))) (q (q (ReplayFast.packedGroup 6 0x221e2208886a7ab146408092f4a7a710ec225489d913a1c5a907c0552072207490780b285c7077c0ee81a905c6198a9e8c3c7054945c602d917122394f3e2568137022d4f362d685b515a94f2e88c85a4a793145c224535f883a0fea443c81d2072015444380b108fe4d7a206c04f08194f1e28f8456a78b08ec04e53a5879e4e929e1c23b21ed4f06080891e91d310741fe40838106105407588e8a397132c8e58854a77f12fc24293bd819a11b29ddc5230c5a11529dcc67908f94ede2758456a76b1464080939f08a14ece37d85c8a7630f6410d82c4a59712cc29092caa6b34d6404f52418c3a2412034c06924813f9e01a809b0d46216a7afcfe71ebd4c260ad9308a75f05f409653ad8c3211429d5c04923d9113e28b844ea753010c20147f9809a1fe29d3c43f08152d365aa849b16993f9e1e58fe6a74b146c0d153a3a28620e42244fe787923d5a7afcf5f079e3f9a353c6a701354e8602490f893df0b6c4f7539fa5a644ea9cec067082925164a78943091a251297ac049087a4bd4039524d802e49329cdc43b2733182c2254763809200bc3b15397881a4b6c225539588724e4e28c8448a72300a40f0538f807e100a9c6c441110d4e2e1e389f0a71310f422453878dfe1bd47f25385847a02829c1c4db0cf21c1a9b7c15f01492cf620b911280ff01fc2124361a31e1eda1aec36106ce0d545bc435186ba0d2c543834715150d2e1ae834b06a22cf25a1c24316852c1e9b78b070ada2c0a5a0c249264d2cee02492ed00e90d765448b3b06ba2d025a4c23721523ee25a1c23d1f152cfe9c18b49167e0d1c5a15383a7062d041a98b3ca7070d341af8b3a902b08e411a8f828fc31f8440a40e98422083465c40e581d203940155381887a02ca44cc049113202ca9bfcc630092300a9bec83308954dee3e08838a6f3081c16d81c2977718849934bb980aa4ca25dbc571138125f6348868f0be90ba634082e8913725fc4be84911309215e3708857113528ee51d8bb7147a12445224bb7892a124c5dd4a3b976e28ec24e8bb897271e2c321436b86d60d445c95377887a112a9bac211040e3652512ca251442167450f5373886218842e053718f1622523ffc7ff111d4dbe2bc856f17892f462188bcf8d221a3c2f64bcd80aa01246d44bcb80662f060248074977f04fc04f443388660bf4527c06d14a9206e527881b177e124c2478bce977f2f3424c8bd09037126c40d849517952c065808bc1177e15dc5e34bc18aea15e45e04b01960a2c1c2b98b00a6db187442d536b8c4e11529b4c47526b54d9e2c2843b0fb54d9630b844c8b3316643ed51b5809246d43cd50db8e3e436a9b1c17d22394d8611d85ff0b4d4d7e0b68500a6bb05042568116a6b7054c99f9359a0d613229abc05508194d561df8282a6a7142c224528182624a029a8c1330476027a9a2c79d20724d1404d534f810602140f69052a69b450c0cd534b80764a529a4c15f049602aa487c90f0141220e01f841f110546de25691b6a68f1a8c2265345800202c29a1c83526831e7499fc03502a6026a99ec04f081548f607c8131018a03543d89039206e48f299dc1f90abd04a625f8128a67300ac52a81f306151aee35c86bb086d4cde00b802303c54cd684f909708014cce3c187810cde2962966c0370a7e4b32998c06720f94cbe1d083d2a65b233c3944bbd977a2c1c581856916012ef699685770ae22ef2996cbc50ad62f02995c61710b54ca621e844b25ca02ca993c58b0b894c962598436a26301148985323806e090404e53218c4a17ba98fc43b0c06112a414c3ed10514c762aa9316a6371c7c2f95319809e4c4e8bd860326254c5e2be93158f122092989d2db10b54b660a692d925bd4c462888607088d4c3e36584e2a61b234427f83c30e5148d691a8126a61710c42e15309897213928dcc52123714c1e9158834a60b146497a886ea60744544795301805e4bfe0a6809aa5fb0ebc82852fb80624be621c92f78a32414497ad2d308914bce36584e6a5e30ebc87c52ef809e43e2976d1b50f1d484e2e485c30d72484a975c6f90b914ba62038176a5cf163c2c6847b08f2198a883c031220d4b963d7883ca5c705b428152e182de02c296fc51308914b5630792d4905345ec2c28828a5bb20cc22352d5806648c442d92d38f3220f242fc43925aa217a8f6c02f23d94b2e37c84e2a4a3152c92851318a9644c290bc439005e4b2c90b92d2a5b7208441b52d98d46026a969c04f0f22207c96952d7a25e133a96ac04f01361e6c3cf881d075e4b4e206856f21554b460c885a4a59f00bc966c5a5206a0272965c02f2593216c963c6a301394b1625687fca45300c491452c38896224644888348fcb40e43f252c18a56105a95fc52109cd4af681c92aaa577008404351898b1617c23fdd1890ff54976132925ca573109484552b783fe0afa95ad1332567060405c52b18a56198a957c4bd09764a2a956c1f303594aae02a8441016120a64108828a553060c88852a784d202d2441c06111054a9601d9298a0b3110c82c52a38daa145426752a1860a0a0a94ed29d01a94a7e27384e50cf21ae4331529d801601ca94dc6c524e14a660ad80a6a52f05f48885295849e41b2949c83f10454a46232847ca51f1f340cd528d821e1652261c4c309824a2a930c09302fa12fc05c9167086e) (q (ReplayFast.packedGroup 6 0x556e16782d303c1556600193ceaaaf057c12d54b98c0652e2aaac44b21fa0a82a72d2a92566553a30fc61f29c9554e18282f3021155468958e64aa9f087c10b830a8def08e437b554d8c1e44e2aa5c3b9050500a601481daa2c704d48b15549830609fc449554787820ecc3bf4aab84722aaaa7dc17d29f604b28d8c131236154fe256953eaa8b068c42684ceaa87210c3ab511b8472185436b911b0b4d202e4058870aa8354c42d5553f826e1322065c0e701961c42a9ec27f030602faa9dc2d701b954e68958e52aa6f056c25c84e8aa6b056412d5533828e068aa98c2a503221f9aa97d29f086d4d564429355266154b61da83e0aa5705b44495529879e0a92a93c14b033d549604a805b007a2952160c27722ce0ed41604ee1827205140a98ee0a407006c9015523859e0b4c0f155218ada2762a8fc14b02ae3db2a8ec23d1f0d4ace03192b2aa3712b40a084caa2670194899551984ee459aa8bc6910d26019c20d4f5d82a605447ae46079ec2055c7bb444f8876181c22755159f1a08f47e3551382a23f0aa88c24d0e0a1722963d2c70895543e21d84391ed15436348841aaa170934a3255098b8210c427155078876180c223550583ba4cdc157907caa07013c8bd5501843653ca95ac05b256953fe16a82d1025553f60be80b8a9f7008405c54f98d321292a7bc67b05cd53d604e843b0f4945d62aa9174a9e70b7c0ee54f1a60e4c7aa77c69301e60c2aa76c395023e0e6aa68c2bf05820c8c114546f87b20b129bcc73128dd46ce01c9378a30304dc8d94ebd826e3af21aec0912301004e0488012862f1d0c18b434b86ba0d2a42fc02f10bd4b3612092cca62310ec98845d78bfe175aa36c03129a1510e30e9442a47b00c491e4bbf84862efa5a4c345169142a611d90a88117090c045443385f610ca85dc633217514a61f8852888c70fbc23150818c4e42029abc44126ad0ea61d4946ca9d719cc352517d827a45f24f4c04307f90ba618f82e893cf03ac86e49b793ce26dc3a189e8a9d312e421b54e780c2108482254e5879e0a8aa71c83529c314649c454df8e0a530aa6ec4212919536e0b6812c82370b34164811a91ef23dc2f654d98a5640a2a6bc60f0895535676e87caa9a71eec41e54d1859a0b1ca67c0f901a5533620f88e6a997108c47354c98a4a1152a63c6110b49531621c840ca98712e40ae84e8a983095c83654bfa22a4cfaa2dc51f08b5416e02a844128b6416a822c03d208952f6a1786a328a152ee21e9352a97315544ed54178a32505aa5bc165233952d612d9084a9674d9c96e54b188fe128a3c6c78d111e1b82a0dd41b0f3d52be0239268a95b09542e354ab91e61e643dd929ca47704c491d54a9893a249a4e4c925092a2722a53c6730d3d52968a38191099210b42d254a3a41e1e3aa50c7d30fd1527e23c84d122d9527621d85fd08954ade13292b6a93718ac22c4b9b805e2e6c68893c4a9331e5403b549789ea17caa4ac43929270ebc41b9352a5e34bc43cf5491a5a6456a981c50b267e054c23a9302a91f107422c548d8c621162a45c03f083e0ff2a44c20d00664fc2a43c02f245d521621e92dea90711bc9ad5481809250cea199058a8ff16142fc85a4a8fb183c42d48a18c561c5621184588d6708cc050437d86fa47c2199c3a90d660ccc4508714a32b01ac8ca547b81d604226fbc5e9086d21a64348df6a19f025c04990ce8fff1b7c3ff833290330a743a58fbc862f0c5c332834d0d5e0f4c40c86dea8f309047c354778cde1a7aa3ac09728cd51ce1dc8342a8e310f48dad1b521c551be35483a30fe243ec38b546d8d661c5a5a0c625168151ae2fb82bc864319d4190405385da2272028c05100a60bb2a34c3b507c90c8619086a4a41f110490747df85da1f7c13745c58c5e1bec2e2546787724262a32c7050b89518e3058450a8c326bc3ba89d2a0e30a94838809ea8bf19cc57f545d80aa516e86c917aa8b32704a2bd07b21060222a2ac38707cd514e8a384caa8a3053404f544f807a0b7c10f81daa89b0a8418982a2a89708c437b544982be509aa23c15b01495116285844ca43b00dc90e5443887a012410893eca8831c0c331543b896650eaa1fc13301351fe602587f8a87b019c015543b8a3e140aa1cc151014150de11893d0a86b466413487e4a8674bc43d547e58fca0a82a13c041284d50c68a49324a85f144c226542d878a0e52a15c04104a241b2a14c3c7029e421aa13c2510149509619183e8a84705248215421875e20dc89c541fa5a611429f7c04f27de216aa0ec31f05c9506e1d79168a8331464a05541781fa066aa0ac27b229d504e02a917aa8231464223540f88ea127a897d12f0995503613d9330a8174c1c22854098aaa2c0aa03c82f106d4bb6983844a82e701440b980b080e74bb40395405809231ba18cc0170631500e01183eb082d48c60199230a80310fc2065175887e45d420653ff8a36274a5e9c31f03b92e9e5d3873f17a54ff62108061082d4fee22989d2a7f314ac2ae53f780ee4fd678c80d2a7e7470c03b53f1887a012422593efa5a601d29f6c44b25a643ba9f5c85b25a642aa9f4c85b245348a441b53e7802e41b282ac04f20aa470c8bd53e5a6821ea29f1c31d05c94f862a485430cc54f7e9a3933ea7bb00fc20053db863e042a9ecc43b0bfa11329ebc61d08a1) (ReplayFast.packedGroup 6 0x1654323854e84eb08bca0a82750ac62602110d1710442386444182211c5a453c75c92c304421014a0a82750ac609dc2aa805b007e38cc95992b5043258ec040907b063e2e3434c8e3684430884afc95fb0876180c44192ed1e6957ee4418f9cabf30884afc8fe71e5d57e67c3822184423a0ca7888831e891a8e351931e9d07220c7e54221a5863ae41108e82889f125449442218c061554afc96211e9657fc11095fb1e9e1a642279641238d3a0e961914f047a3f042aa840500b6505413a82771d06158c01f92b3256a086404095fb063e0cb47ed8699171b2e340d88b2aa5874b0cb28805b2c4641f2b2ac0131095588e441941504ea158c71686032c454b0eb28843b0c064b0ab28ce2f1f0e3ae4b28914eaca708b42b1819381020bcc0c956519106505413a85631e8e220c7e582772c4617dc01b8fd7028a03f4050879b0f3e207476e917b00164acc95a964b043251bc7e056238aaa26064ed82ab13013ae602d8585110645c4b1196512caa10ec2fe8eb91c3e38142aa85192a0e20ec43d96529d7317f444185971d7257e47975655a8f23882b28c22f1106016c12085f90a7e5944b2a80bf1c5a10ec2aa8e07007e039c0ff857d0f12504641d941081cf020407382baacab17e412082652cae38b2b28ce2f22e300fc2119170ac47220c02d96232caa594470c56578aaa577ab2ace211e6e3e7401a814501421e8c43d85f90b0a10fc2aa9653a4ca1752b28c03529e9588eb1182212569588e01f805b010a107c83e853f0bf20994b1195b510ce2354416883b2b26541c2aa85191e89588e29f85f90b0a38bc01b85a510e24454b1180a0ac9f14fc5684abf957e2a0c0da8a9eac9b1964384562f8a7e58bab25c039028e0b6c06956498f3a20d4a0841c185b60702b06c79d2c1951be126946eac8f4c1c9c95645a23256d2b21c57d2c8320c441b4c2f985e30b4185563f987630e4185563d807a57dab1dc62f045e0b1461d8c3907ad58e62aa96378d3218045f24b59a83a0222568cb5915a215c45ae56358266053477d56338b1e1ca2afdc24d2bf53f9e0a286031fcd2ed65da8a4309362f1aafdc62f2bf558c638295acac5f0904b0ac5850bf221caa20c6fd2b591bc63789440819705740654eb99f9e09047c24e83a8f23f5a5a1c08b168516ce2d984e281cf039c8164c97ac2a3a0c0a58eb89787325c0a68cc0960f2c1c5e38bc30ae22c12b16c51729f12d0e5a18fc4ac571434a7c5629888601ca9e7c21b042a0c2a445c16f11164f3ab13c16d00e5589603084210829588e0a28f46ac433d0c11e8f2e83ef4ce40fb830aac3f366c11e8d88ac3b05140a88d7aac330bccb0c561b92f60adc4d555c58a3e5712b0cc2f10515585e28c85171b0d58560a681571cf9584e28f9060ac2309349d9560f886213a2b06c8352725582e440809a966f147c59b4195a9c6026a0c5c18b032a01ca95bd3770bee4adab04c7050b8d4ade5e092b71145581e13281ff05794f2641993c8ac0b364c0a08d60ac070cb408455798aa255e2b00c3b70be13426a0a8d09256957fe64f92b4a9c71e74a7155fd8a461172afdc3dd058957e60a28fe6abef0b3c16981daabeb090c6cd45cda08217349ab55f3829605346da55f1828a0282af7c523110d57b61208f2eabd70ebc917476b813a1e7441a879b207210f43b5906f031e4e228c5c521231557a640e879aabcf0f7415e55e5a60e52720c3c43d106a20cc41b879d20720ebc871906f030e4412af1c6d707960dc2af0c5191aed539628c8d848fdf1c4c3f787390e7e274a327c6450c9e1a3ca7246658cca1e328bac5f922e955a636b9568aa030914a8055dfab2621ec41d949cabbb09047c655db8daa55a2aecd0690999575e030841880d301a4243841aabab183c9bb55d38b0a17ec2d155d18b0a17e42d155cf82a23f02039c04900e5573634785f2ab971b5c75555c9859e0b441c955c7885a131aae2c4b3110d570e36b90c8aad317ecab455c1906a56fe0c895b6ab7b018482255bb85b63f02adcc43d258d1e1634a86cb0f0956de2c285fd0b4d56d62c285fd0b491c8613c87210be556ce179810aab6314949b555af829a1fb636a87ec8d0f1a1c34485d2ab5b12e40ae84e6a4bf147c92f55ab8272026aa7ac5fd29e9495e0b69256ab5304cc0cd55a784224152ad2c5f70b55568e1e781a2ab4306a4015559f8aee2afaacec1f90ac5566e25c812c8b3316642655073a0e64f12ac9c43b2b2556661198f8aab2f4cc40fc9354ab2b03fc09e80d4ab2716142ea52dd8bfa10ec96e5591a232111aac7c2390dba16aaac6c5550af9562e36e8143099556263af8286ab0f44642d5558587660f8a8a8c13501f20b6c8a8558387923dcaac0c6dd2a891f6e2c2843f0fb555fe2c2843f0ff955f61e3953381fa54caabdd1430fd523ee0ad84b9014a23ec274557984ca17caabbc6f5286155d63628340aae7156c20d48fb845e23eaab8c2db03714f4630b823927a155be0d48536aadb04d40d155618122558295fc50b08a1446e1e4911a86df12cc95f433186620dbaab5c6dd2ad316142d355678a42138aab2c2390dba464e0a791928d931c943645563808e31baa72c70f0ef91ef6a7287bd010155862569366a967024428584ad29654a8618092a0aabf0ed41c383e0aabb1c7c29087828f7b453c95992a90f79))) (q (ReplayFast.packedGroup 6 0x364446a8edd105e450c022810701fa06746e184750a1e0354060802b07d6405a0cec0e701fa01142fc8c15182e16142cb85cb110a05b40be8d6b018a035423792b50806142429084f50a7206746e4863514e61cccae8550994123f2c717950901f2051444280e7020e05f4ab3c1631221542671780f9028a23ac3d091432a12498aa9dc5310abd542628488850966172c2cb80f9028a23ac3d091430f3e3b741d7803102da05f40cc83c522764a740ff846f09c613940b086fd072218d416254d38b2a10daa0ec6590b29500633f8662a4c7498c0cd40538d62014a0dac1b5036256d29f9c53925714fa683584cea763129c21b5307805e53d23a9c6d907961d4a975c24129e92826504930725d642141278f4aa5d74c1c0738d7710624bac797930794124c1c94293e8a62f4ec4842530781ce282498392eb27e65004a0e843f1b424214117824b262e366aa0ed3491b3614fc11f9415ab6a235441d931ea82320d4a4e5401a7e6039c6c453f38bfa4c429f4d08501ce4ec61278da2a72b477c6ca534da3be3f7298cc24b21094c5e2fe85130dba57042235311809e4fa2983c0e71b3e3d1c975803101f21fec7c352eb8e322822928d1dd260e4942504ca0925d638ba987c17d017d4bae50480e71b3e4964975530788de54ea975ca091e8d3f9e25f817d0a0128a631792ea941328a420285cb01ce3f9c2aa86032262041c212851901fa28f45208a43045a4fe431a8773141228fc2bb8a449fcf3f9c07393191a694ad68a98045080614e42a285a320064c3a7f3cfe725694bde28993dea58700bc97b52b5a63249b26bac6f92a1128a60738a291aea3cdc6c892591c4135d621f80e7263235d4b238d3694532f4c5145127a6224464aed4e83a1f24b4ca4e4d438966559a258c14705b608fc36b84b099cb400c29084e30f0211e438e86629453339451480e71a8634d49818d809a873a0c20280e7020e449c6a1851301fa10943018a3d148618bc2935127887e00dc0a291269453339495a80e71a6a3a0c20285cb020e03f4514824d0e0a10942aa8a4127f215742c685c69453039c69a80fd020e3a0c2028d3d05b6109451452b599ca3f9c936c0e71aed449eb06809a9d073a0c0738d389d0710fc0738e8321e3591c6c14e83806e10fc2fe8241258d28a651482eb0a8e1a041fd4d09897e05f40934ce581ce367a4bbc977283a24525e9c03317a5335e319845a99a7013c414c43f10512f4e106905490ef1b54ae948318aaa17e4106853f262e5002405c24b02b202aa3fdc04f041a4fcc8bd44b1abc6202c2d544af82aa102636e84ce844314b42ca42198d7e16520d2c4751241039ea0a80e719ca039c10c926d043a43c402d9415012a0694110841f10c64054928831f1a11088611081a501ce08649369415083e1c647b48e5104eb183ca0c4221834a039c02d9415012a218c74141a581ce086410e90f100b6505404a81a510c61c6413a82211cc509d613a8219012a016c43181a501ce43c407b821d282a4ad405c831f02da49442588f7a84eb12bc0d2c0e7282a086438c8e35034a10e407394151e9a4c1ca6b41a581ce50548b88fd881cf039c17b83090432042487840e7834a086438c8e0701ce086438c809500b6218c0d2821d21e24ad418f92511c65039e10c926d034a107c38c8e2d043249b420f805b0812087401e827501ce10242aa85fd0876564c43d941084eb155402d907d0bfa09d2204c1a522e2086438c8e2e834b0864936841f081206947a24409843243c410e805b012a218c20481a5256a0c7c9288f4a8ccb4854b0441a5a9e20692258c145224e23aa204c4b1034a17f42c2843b043243c407b805b29fa155401a914f1db2099406281390baa21d443b887b0f66208441d80d50812122ca8344b1abca069610c926d083e06948b88fca834b45c47a381a5095f025402d886322e2086410e90f11fae088695a82490a962f4a0d2c555012a016c4319171087e0fb411085f90b0a165c046821900b65054117824319ae334c7e094fd256a5404a2793b1229e3be429c81a50c6a099439585d50ff621d443b84ad095e12c40c885291062168c332857a844317e42c28555087e2e548a782210f45039e13280e7017d2e5601a95f08aff1e242bf4219807e016c10c86530ca20c1c184809529fa06b48d2421980b602544318b95043250544418fd09d07220c8b8900a972b45c47418219282a3e349b18b950872505477f80c525864d2c8428fe31e9a092c3078fc70a3203f422394d32c954b0ea0a8e349d07086474151278f4214649a64e83a82a3d345ca8ba591d61e7441a9394972b50547ec421980b6025410c8863807e29523ecc57d0fb2218a5c6c0372709088643d912684332e34110934b1f162e344418f850442421412588830bf22e3401d805b282a155495994fd255244448a790990432594c15582a9172a02045d2941d17160d1c7c14b8da2e208845c6934b1d06220c7e74e8384422e348428883045e3d1429f85f90b0a3a0c28c85a52232541a75cc8670b492e36110803b2696016ca0a8405210a092c2aa8b8d256653f49549111229e086484c965305560aa4040941d1d722e545d28b8b068e3f1275cc6031fad2e362aa908504964674202803b2696016ca0a80950bf214fca7e9111229e0594b2982ab096610dc5ef89818a5a) (q (ReplayFast.packedGroup 6 0x4ade95b8cb4a4fb041493e52b7a56e326a9a2c61727dd4ade17e82ef020a062c17d828d0446301493ec20520df04044894d259936336c6418ccf18ca031421c9180998308bc8424c2d8062280630e821127dd26b60b780fd1401063e6668c2d0316326c14682f905de0f8432d864d05fa0b3c1e3818f233a26744d2870f09c226b408280d11239063e0c58c9b078e30b414682f905de0f8432d864d031e1c3c4d2c2d1059e255e4ce89a506a626d20c7c95500b6062c1e382f905de0bf416882cf2bf20614084919d133a26944ab891d06a6063c4da84df135d3246058816f1905321e60e8205198930be6088205197530b660c818b19360a3417c82ef07c20bec65a8ccd078e089410389609833010c12a9652831733246608c9b185e062a5fec0932cc92556049804314a9062e0c58c649267090466f418b887a24cc0c5816f0266538441a93451065062e499895507da01540c58c190ed62ff42cc8c1a9833062c49994e3185a027c09794fe8b3310f404782d105aa53fc097809f0f361e843ce903920d220d4058816d183204b42cc963c831724cc117818b19be08bc1208c052c1a32d20c5c43d005e061c95b84490316438a4aac93312aa321cab18bfc990f25544998c8729fd32260b694168b33129c2898599285d1dae017876a990f04bc60282d105aa59a4a384955926625543cd8c2d012e53fc097809b013e00b401b822f234e583465d4c2d99224c8c640960d048a08bc643814b013d306616882d52b35255681c843d05a20b5460c80b102da3224641806112a930660238863012e320a4aac09710c524ce49989550126349460c8c2d008e218a644d593191130b621e9039016205b4b318c829833349481c8c2d126610f4b108c1924fa41bab10c9551a4a024c21e82d305aa599cb3580472c4159ae81c82d105aa02c4b34c16d2b25599e4998bfd009248a4a424d25985a20cc21e948529ae34920e0c039038159861258164985b255449995f919052556499843d185a598404b94ff025e255481c80b120de011c4318bf092ab1f1ca0b4933887a25544998c4b191f323c419948492670be417e8111030a24cab32c03b234d24ce098816f022224cc98c816492ab0be417e8111030a597c9a4816f059e255438c8cb505b63332b2dd14318e704c4a0b4c2f9936330466482fb05f20bbc17e8c73185e58fc63281332cb6599411794e3013d5996099960d196a00dc0ca565b826605bca388c04991f40e481b888a985f31cc64d8cc1185e596cb3088eb0f3a20d4b328c8f290a316ab32c16d2cc70b4416a9592acc305b416882d52b2630b2b2dd65b2cbf0be417782fd2cbb0becb1f565b828a5972a7fc4bf29fd30be6608c9b18e60b4416a8c2f012e507425c812f025a05b4b2d8c272cbb23acb2e87a0acb70be417d82ef05fa596cb1f565da286505ab2dc43d11d651c43cd90390162011c4318c04985f0bec17c82ef05fa30bcb2b8c5aacb30924b065657a9c623aa95ed2bd0f35594e16982cf0a96078aab1c02f27a931ce6648c9b198231ca93ec16d2c7931ce9a5824f0126010c0558a55025e011c93e8427087a10ec5fb8c7d2466162c3128c63264a4c9c63986cb20ca144c42884caa4fb4d2c6028c65049e02ac93e906f24fe05b4ab183af106e5214b1e815b190558f616882d52b26323aab1c0430126558a93ec04301262954023927ca56f00bc21e879b0f3e1e7481c83af106a4adab06c21d2c7933066608c9aa3db08348ad4cc19992039cb068c05012a0b4c16a91ed00ce00ac0228cc12ca64c0c61a565381ce0bf4177809505a60b548f680670056041408096569983039c17e82ef012a0b4c16a91ed00ce00ac08280450202594c6609657808a0bec17782292ca1330661a8cc10966051428c90630d4e10ec6625653812a0b4c16a91ed00ce00ac08080e705fa0bbc082804505f608a4b288c3504ea330ab28c20d122557fe0a280f921c61e7c1d7800ea3db025416982d52ca257fc62188eb01f247b43cf8047075e00ac89d8045041a32eaaffd651088a282402792c318a231bc13d878f075e207441b95ff298a216c30985510bee4c6c62b52c388724b0ab28c0e717e22e94608563b8a9e100ab06ccc92c1a09ec99880e705de0bf40828c0501f21114b11c425123d583604a82d305aa58340339621808600aab06c44519c628246675563aac62952affc4451886313450494c518a21544afdc27b2643162c99046a7806a1a9a8d3c2d305aa469aafcc15b283957c621c804f24524b7aae9c03127a953ee25f94faab83016c4315593897e04b2558cab106a62a8aab4c15d2839542607e8918a963095c052541d897253fa947d2130dfe1722007c20d22750026004800f26cd46be29c91af09c5455e947913a8437019ca8b82150436455a204c14f0811455e93780b89b931b2c8644c17848655a20cecc17033a2824af28e2c9b7310941fe4c1781ce305c0ce95e51a71305e0ce95e51b72146460b8149026222140be8dfc9b73579403380f90b2e172c04a84b3086e14649ec8c17106e04bc0988885075e20bc0be818122b608346f880451b72370e20d83eb0a6200aca0e80ce9b7312cc23f84f322ae127a6c8c5510ae252c420d4c17a7b220f463680f924c5067650485cb01ce0254a848d411b7200d40a2806711d658bc3d1879f0f42) (ReplayFast.packedGroup 6 0x2fb63a18bec97431cb439b8ba0855b0ab419195848fcb1f94059567f904e1e6487c55ab8bce07e4a9d52c1a22a4bfa8f7d4cd083e018496094fea1c300d48f790e12b5559f607e967b828a42fc475522382b6488ab3cc539275159de9d480ab0b7e13a2b3ac03f11ce0ff433e96738a5a153ab38c5f50bde1c7c31f513f8b1e0184a45913f08ca1052b37c0012cdb05240058534acd705ac0945669812e10dab33c25726dd52ae23a94aa91171efc81c888aaccb4b9c21b4d1190de3444980566380c2105ca6c8084acbb005c03591db07fd596e21193c6ac93056459a554ba9fa05f4a7d80652a96459ab1ec5850bfe2aaab10c3cb0a3a54caae0c047216156f60be8502a56318aca474bbb897612f4218871f0c422eec2e185ed0de64ac2864c035219156ce04989e915ef2bdc99255658a26185ca178835228e0644ab255af84ae568e37d8bbaa34308eca2887a30f42235483491a1085a56baa95c52326d553fea6691a92915538e442845728e313cc9ce543d8c46116a9f7c14121c54f0e21d9352a6f300bc050535182b2509a299c05b017d07d60fa85330ac146460b792aa8b5346442d44aa38ce64a421a8c54b29950d2e1a8834b15462a641a48a9a95470d6c1a78aa28e9f4d443a78b9f0e7a2f6a5d9c23d1f611d3e39d874f17654d463a587490e6a2e8a29bc58d0a6d4b0e18295b2a4fb03b408e91bca27f4a2ca6647b589661ed2875d07d077e02e2695c4ed086d341e2a5804503bd324e37c8bba9923050404d4c878a2a568a235c46b01de033a62ec0372b71316e20f95bc9897183c01b8241259a10a49634c2f80ce105a451c43d11450e661068398981308449f84bc3840a41da4f1c09505a60b54a1e48918b164c920c7c2fb05de594c0c7824904550a2e14582ba8fff081c4b1461f8b7625ba1d2c22f2ca6062a1ccc2071811063e16982cf0a9607820c5ccc9046632d2003c2fb05de0bf40c5828d0732001c04a818f1956166460d83a514aa0114661822324f90e961cc818f000e166460d8cab0c3e019c9618d02831f001c2cc818b0c3e08ec448818b031e187c30b80072736114442d844b074a44e465143a5885208ec04a80672662221452a8265005a02749e187a311aa23e42d2944d05460a8433487ff074a106c4f185dd09f210da4f1c56b13b50e9616882cf0bc217ac4d389a113c60d1c1d247ff808a321a0c7c7ff000e063c0c5828d17864cc417781af05f6088c30f921d0f3a20d411d86170732216c6178c3584ba25625e1c599000d1ffe00385990316187c30b826520ee08146024599812a5702003c18f05f60be417782fd2c7e0e640c5800718ba31dc11d8599106a1e7404f9351025e53fc62d459983160e640038c770c2e44e462e400783160e6466f8617087a326cb24818b19360e6466f823b013a4d4400080070b32320a1d2d37905b90e660c59471073258841d28bc30f4623e43ff88df054226544ba85bb0caa26442b5899291bf338c1348c648fff2f0c3ce8835074a588430f839929c651c464d87ff11be55a461a844d0a3a339a61ac427087610e46838c932a56219246fc7ff17861e7441a83a52c420e6464d8c4b18691ffe3ff962117861e7441a8c9b11be336a3ffcbc30ffe538c37d8c9b0f42450c0c5828d05de0b44167836f025e32441ca83c5070643ac8964c9197861ffc2d88c81812a4c925e1c61f29c651c464d818b051a027c90e8bc3025e04ccab48c9104a632023ffc3a52c420e6464d879d106a1ffc66d942f189710ec21c93311a0d1ffe2909621193614644e843a58b2e538c1a283992c42312c39586fb0c420b4416789a7134226544f083a50d5e19ac3ff4c4ba9c6062c14682f905de0b4416783e918961c141cb812f19ce51c430f809f0f3a20d4b1091231935312e64d962117861e7441a818b1896237c6954c4b8f3a20d428e93d6986b1134a17851d1a552f0e30f94e328e22f0c0c5461f85f20bbc17e818f2cb90e66a7194711936063c0c582652c420e643658705186a147430f87e711f2451c41d93ef189650bc213913ea7df062c64d947104ca30d430f87e70f3a538c1cc870517870a3404f921d025e2f0c1298c90986b538c1cc87050df61b2cb1094711936063c62b8d2b0a260534a2887a10f3a41a441a84cb084e50ba1ccc2fb29c6062c14682f9050609940c782ef05a20b3c1cc862107d20e541298c35198e564c62b4c358316588413294712c7a326a1ccc3992c42062ca71818f27de0a3417d82ef044a30d4103896e8733538ca388c9b03160b44167965b013e487409781330732094c5e1941d1901596eb1082fb29c6062c14682f905020994a3882d1059e1e8c3ce88f9106a0a8c15083c5072a094c42d965b00ce0a3417d82f9050202541328207120a218c601565b840e32eab1ec51d0c3e43f422856218c3a062aac9c61d21a5538e0c58c9b199a0f1c14694e305f20bbc1f089a50b7a18744d854e3831651c464d828d05f20bbc1f08ccd078e25e2a38c18f031651c4b2f8237199951c60c782fb05f20bbc17e963f031608cc65a93ef808a094cb2952b780765302692c2311999324617c82ef05a20b3c1c983990df60fa23d6c6172621063e0c7942b256e326c5fe8ccf12aa016c023843918ca3494a7f8c9119061eb40b7965a9a4b255402d8bfd031e011c0ac815f1a49))))) (q (q (q (ReplayFast.packedGroup 6 0x197c3268c0f134a50ac2a78cb7073225ae29f896a934b3ef432d864d05f20bbc16882cf07c61c2467486d713462692607c2ef0c9a1a8417d822b0cb60be41678c6528560f8c3848c0f042225c44ae896112e60d7c915c7431f91319632f864d05f65c342a7896d0ac210744b14c35883a422a607cc212e12303a548d713135a1934330842313d25a3c23e49adae2618ac66486270bee26b40ff965f19ce326c1e782a524561f9a4d6cc350c56188c3138a9119be0bec17c82ef05a60bf4167971b007a076cb1f82ef05f20fa412f82f905de0bf46738c65193646841e78cdb2ad204240c289ad19055c6e3118a910c9a197cb8bc54f29954b4629c94ca9523189c2fb9717180a339c61c8a91079e326a214c7e5054210a496887e6980714e429f971118055c6629c853f2e22318a61acc352e265c5e3158cc8986b30d4b8ac6232e27001c66a5711808a556a4b6c97112da15a44b54c3585de0a3417d859904565c440228c34ae23166466f89e3180a30e45cd8cce986b5c3461a568fa44e4534211968eae1f001c60a862318355c36108820718055c2e020955aa59303fcb4f49a9806a4b224d1c9a3068e26a2b84c3c91349493e88c9364956f151c9274ab580be021253ecab714fa15e455a56738b5a59cab83c2ff044904e609c81451db15c16b079464ae070ecc15883e8ae0338c47db82331f11432e77090ca9c87390c36a8e3e8ca7194c23e4217807a085a3d8d0390f61243648682351c312b1601a8ac4abdb57b47a556ff876a0ecc299569f887a5a7a398c7410e622db221ac43500555bf625c84b5019d5bee01d936eab3356644864217842e5bba899c30722655be669d820d1c355bde09e81391cc1487e3a0894e958b054c99f921f01b92af6470802a95032a045628ac095032af453f856915012af62b8857715795bd63b883e69bdf3ec46f78fc496bf2b6c2bb8b5eab37566c55b56f38ac22ef2b78c1a90cc555ce0359572addf069c0ef56ed9a263f02b75c68d0d1e1deaacdca7d0ae22aca815c16b2b3605825f1c72d163d2f7e567857716a92b16562856b15092c965ef902b17c62c945f056e987624582b73c0650171565601884752b295b7e36a96deadcb010405356e3910e1e3ab70c85b25b64e32b6fc6991791061e0178186adbb107447484dd08ad22060178880adb7178c14145e98862141c46885e90782148c39452c18b2610da94dd4fb2536459a42ad2c110a95b662918636adaf013c88356d5a20e535a2d9d2e70b664ea26e4cdc924bd5b4e34c8be4ad7f01548bd86032d7d5b462c5827b22ce13d42f851fd80aa11048fe56cf8d3e41e433785c08f9f4c040a687cea5af188c22a5089a11209b21c4c09520c5070e28992d725bd06ee26f83890e1901c60198070800b070c00281baa137426c7c982111b25426e103820d1b593cce29f8f328c8f191c84d452f8a5e06b22d4d147032216a2aecd5d910d9296e53a8a51091a296a592c56f16492f7eb678bdf164615a45944bdf8aee15c45ef56cf8af215b42b98b20ad9b01bc086524fa55e493ab65c86b20991f3609b8ebd02de000c0cd87cd245d4c2e957930a991f10f464756c9a55e16d421b53678b5e10da96ed36725b95b1e211903ead7f4b6c9bb56a7818a12b401896bead4b4c043cf8edd075e03e40a2847525395176a2e9190ac8b59149ec55eb829252aa84ac55514d92fb64438431241d2df601895eb109d1b9e28f84548dc703f491d4641875e3b7494e436d8dc619043734367859e0c741854357874e429a1aac355069e0da41b38aa686ab0d5454c836d16f90d561ab835515412de61b4835716f124364868f8086930d241b1835b16f91cf639e909517da2eba5a1cb431c55594e2a0920a8aff15fc41254e9807e107c0308086a26f08441038d8c96932d24b53473d8e261cf25d0c7391741063e022818e976708cc5d94215842a44da1cec09729d10c5e1ce83168baf110c2eb45438a865a92b08c0452ca5220e2cc8882a4d718bcb0840ef81de49aa653c007194d34560038d14a7ef00c49fb529d80624a72171d55b05c54a7e218929ead8b1afc21b56c38f121e5a3c9c2110f254d662879358a8b31a64a2c56c181fa12923fdc0330ff522064409300ad7f11d48b992732b2945ce2859172ad7b091c8f756bba33a5ae609794aaad6f1e7441a93d6ad6b19f423e52f58062142c07f92f4ad671e3c87c56b180aa1c7c8fec5f10bda09942a891fcad5f0f3c30d916ead5b0fb43ed56ab88de23cab54c69915295a9e8548fc4a2b311342379158ac83182c103885b0a7e5904ac6488b906a222c41951e580664792b4cc2112d315a960d496a38ab214da5e5c20517955a861349328ad3f112c9699104ad3b041cb4dc0ff12295a6630e93b4a68b08149a254ab8062142c07f94aaad2f19742a75695846a06f222ec45d0b76422a9b0c58526c15a4e302826921a554a630d95288c931974324847cacff59fca8156918f4e345a953c443254d5a3e26e89e8ad1b1a64496568b8bc2409aaccc23b2b315a2634c8bc6971b055c5c650d9a1b24e32b43c23b1f655a1634c850d0ea1457ea09915f2d0717e42aa8585087e1752b40c5e307821ca200ec023003a0212ac2d0eb05052ec64db873d8e7a42545f695848e7b1cd439e872f17612fb63a5873917d9561639a872d1759) (q (ReplayFast.packedGroup 6 0x8342298afd165e1ce459544d996962d945b184530e6e2d421a5c197055e0d2c3188cde86970d2c0cb82af0216039c0c78d1486970d140cb82af000e042c07387e50852256432f82fb05de0d2c2b287312e2618c43ed8229198608342aa896b15a62cb415b89a486970d14157810b012a065c32d864d05a20b3c99882b105562cfc1a587db1a2a18bc2d784d90e151f6e32d864d0c6218cc3844731855e001c0cb8cfb0c62340a157c597055e065c085809512b2197c32d864d0cc21c648ce854f0b2a4ea421b84d708f90abe17c865b12b2065c4c686330e52042c15782ab26620ad432a84290b0a039c2fb873118863044685802f0fb60914ae18cf88fb7165c32f864d0a9e32ec29f820d03122c842e88b268e63065c15782ab0216263483e804705de193431986a1056a0adc4ac8655085216142cb80e70bee197c21f85550e62153c5de845322f6209443d85d30aaa1f6c29f883117c21a6461047db998e1a645d347318852155421f8197055e0aac085898d0c664cc42c2859701ce02544ac85f70cbe196c39885950a7210dc2538ce70fb6540c40f8825032221ec3c485ab0ba61cb4884498d8216065c15782ab2662001c4c68cfa913b067465342af800e065c085889d12b2195432682ef131a33ec4f19331185e011415783f7197a1a94b27498d832e042c0738c15085216142fb95031062207c65e819114661cc244ed0850216256432a84290b2e065c07380950bee197c32d864d113a14e42a7804511be57dc0ff8595086e129c4c687db8b0a2fc4608808d07da1f6c75c498d931a310c98e9502931b02346698cce913b0bbc32681970c661a8408589590caa039c17d82cf2a0a08a44c6889d2c9e331a4c6cb5d15ae15ac5b1489d832e042c07382fb05de0b3ca82822905f2196c4ac86330e522d7c0cb810b01ce0bec17782cf2a0a08a432686330d42256432a8737113a2ef42298bde913b0bbc32686a115a1042e0cb865f0c9a042cb898631113a5834b8b489dae26065c3188cdf032e5c4c085864d0c62197cb8b81972e26042c32686330c62196c12287090846339c66686d713850626177864d0d422b8c5bb857116e9042e0038cd5113a597c602819702161cc429c8429031216142fb92ce8313042c022819705de193431986a105f2196c4ac87290c6234bc4c682fb05fa1074036818914a92636b0d89c10e722712085c2fb032e0bbc11486310c9a197c2a786330d420be432d89590e5219544c68bbd05de198417e8453083a0fd4889810a931b193432f854f05fa0ffc2018453083a437421984fe913b065c32f864d05f60bf44aa806d0e325c4c20e908b0c62153a3f2cc150c62306a398c0452e220ad4a91442992b2338a0cbc19708522b84998419785f2256421482fb113a0be44ac842905f626341779713032e18b432686a112b2195466482fb04561f94b868acf0e6225b2567ccc92e26065c17782fb04561f94b86862d0c9a1a8456785bb15992b3e32f82fb2de51cc617782fb2e26065c11584530c9a18b435082f90cb6256439485bb0b722b3c56c873119cd1f963f2955a95c30bec17c8959050526b657e8a790e661d0c3a38bda933300bcad3419799be10a44ac82fb032e4d544cc8ae12cbe336c048842905f2256417d8283229e33242568ce3180a333c4d68a4895c310a416894fb1905266621489590cb6197c2ca8c80832f10a404a89590cbe196c4cc8595086e10a417c895905f60a0c8b384ef1936301421482f912b20bec141907d002e029c8b382ef20da557c66482fd045608444b08969032e0414489410b8216206a4ccc2fb05f22636141914e91bf1074617489d802e0a0c83e4429885233223f2c5bb2bed10a64ac97130852237c17d82f90512108c4c6442995d61f9417d82f912b20a24b89865b0c9a0bbc214899918ee2fdc31682110e521a8463f8ae915ce227457284530e6e2b824ccc7e505f60be44ac828913320844574895a933310a457582fb05f2256414497130cb619341778c1d183609a431687290d42308444e8453131e265c39b899888531f944ac85f708522bbc5788c1d18062fc42c285a510ce21c481c911520b2000404e4af1842201242eb8c5111be2412577cc7d17ee5c646138adfa20640d4826442992b21f9417d82f905125c4c2fb82fd15de5c2c29c8ae912aa011c036841d08522fdc1088ade88533014108842895df25642fb970d15de2bc429f8cc526fe175a578c9590b2e193432f854f2e1a237c5714aef8b2e193432f854f18fa2fdc6318831186a31aa575c9590ca92ba646f8cc8913b2dc459c8b730b7615a45b747e592b20bbc17d822505f20a243f28cc903a2256446f89748fcb5c4c17782fb299608aa2ebc26908861f921d1c43b0b0a219c416868710e2122481c82690bae4164151944d0746002402886b111391aa621d85850d0e40e413485d720b20a8ca2686a90746014444e4a91906a4f4a4d6d6ad0f35269616882cf15d60d4c578496b85a20b3c57782d1059e0d341af8ae892b35c54548864d05f60bbc4ac8d152e1e18ac313822b0d4234bc67882110d3225c24acc9590c565c4a4acca91180a26b454889a5199218fc17782fb04560b44167821112b225744af800712d609447e0834706a625843b7897292d7197c326854f12d632f24d2ca91135a189c17782fb0456) (ReplayFast.packedGroup 6 0x27a63ec13d1fd531deb62932c98d7494c05f4c658a1e14347b947b1a3221ec491d4c63901e54b20fcc5ed03f217c262fc54b0b85315e0fa802a988f10f4445844c9887188c2a74c21878e052c8384c1b921a56647194c159bde2d2411c8e28950f0d4c543490dab322432607c03f07f9300e288924f23592fc634c93fe97c3094c2e4466584a619924f2c9d513a61d0c4d749b38d3226dc4f2873313652f7e41a8bdd8a2e4f5a5edd079294e100a0fdc56320fe07ec83e4ba7a00654ba5d1c6930d22104a5bbc7050dfa18da5bac233258d2dce5ed8bdd0e862e8a5b8c625264d2dbe2ac956e867b400c19e4b65872a2cfc7d84b638e0a5c125afc241006e02743cf83af0a7e0834819800d21dd2d76957906296a312cc29087b509c52d2e18d832303c12ce621685a2965f081401987a6965b1aec8904b2b85fe0bc41154b278b16188cb674b21887a02c49729484960f093c0524afd80664be2578c4bf024d2bbe20e94e292b316144ac4aeb8476413443388712072445482c800127892ba601f966295cf1c8c242957695cb4b9c8f44ae3a5564b94a3e4ae1abda381a2d7c23b0b5e3d2a56ec48508352b6e62f95171949272e25d84368b5f16bc119854b1e5d16be11b8233045e272c7a48f430b5e4c0c7a345af9e5e41747a48adb0df63d3c1a88d770b5e3d34146821113323d14998935505e607e40f690c312d916be0178f4d0c120a3473c828504d2466445889950f5216bc3ce8437192212fc76c4adba6063d1c2e4862d1e9e143434c920123ba529c9fd49cb99363cbc7a18c9f13952b6620e920095af1814108943495a711e4b294ad1a0f21a64598406b80d6156c20b4acf8cf2119c23e47a780922f043d39058959703940844ac9a20e112a52ac0491d052776307948893b7137426b84e10e45272e8ee92e72c1127162c586252a15270e01b91f52461269684296612339263623d949e92d7532c29594fe92b317e496649338be223c6298856091db18c4b68906080eb013ca51807491bf1a64478459b8a224eb20a0c4ad0282142c04683ed089220d43ce91470ffa027c2cd951a918717dc228489d841a3cea3f2c58b0a4e1f6e31090e88e6341f403182bf05824f3a350c2c7074241243304675864e1a821dfc8912c6634aa078c3bf01e11986335835f05b9196e1c790b88cab19d48ff411f823e0cea326c465167907be0f781c48acb48942a591dd25ce1384a5644d988de59e2227d0852aae4672214c42108a90e660628ebc80db01b41a5d713020a1c5217cc4ad26b50b562569368856f0b4416a84bf275d0abe0178c910f3e3b74114c0c52b29042e07c82db123101b6085800700da3352112c66108f901b617d82fd020a523c036865f0ac2193417786a5044a295446288c30ada231a086c0490eb9042e66482af0216043413d819720fa4cc40238228821b09ec082865f05f610142b082fd05de043433091130c9a1a948b382b708b6109451d42b7820a525a085c2af012a33240cb81050c9a0bbc32a810b291e116c22c86a5031229540238229056e30742aa834b17ca180417c434b8d320be62918c2085a7277422789ca856f193417786a50caa041401782b705a6349a15bc655020a0adc9808cad0aaa148cb1b8cb085a7155482a89dd0af2276a15bc02f0f361e7c40e83af2a0621bc656422999fe3044651802f1a21042e0038655032e0264082864d05f60bbc68d8a09113a33ec68a89e3185e063c1fb822902150abe08282fb05de0bf4a2d82af13c601140038ca7021a08a465e8c1502025942157c10528b60bbc17e8425000e329c08693c11829089632f82fb0ac2193417786a5020a01141148b07031210920cbc007032e311c112864d05de1a9421182ae8313108c17d82ef008a0fdc1148188855f2fc408282ef05fa116c2918c571862043434c8101125908960038197188e041422c41b791da02c20cbc64d0cc2010c66a91df0e32029c0cb81b309ba11f20d9c10508b5065e32f864d2c75062e3068fbc8313041432f864d05f60bbc20e86a50ac22c92085c6a516490416085822f032e04140c496110315065e0828cc90312042c11d8cde83130bec17c82ef05fa0624b1f810b020a08bc17d82ef239a08ac1578cb48313001c0cb818919a9065e082810b1a4a33220c4c2ef032e18b417c8623020a042c11782fb050619540d7822505a20b3c1f483950b72062415b8ae883130b3c0c481b3036e2b7215bc1970c46195408282ef05f606bc112864d0c5a1a8417c8283229e0e644b6419799be04140858235199104160cb8c3902165c4c31889332e2618c466f97130c6618c432d864d056e1c1c15b810b045e32d4b0682af05725c4c3ed810b045e0b44167839309be5c4c315865b05de193431986a105f21ca417e8105180a339c64d80f90fde24c215bc197021608bc16882cf196a0abc15c83951872090c66642af85a60b3c02281da832f3304085c1970216039c15782b71a2a063c15b82af000e065c68a862f1a420bbc32686a105f2196c4ac87290caa0d2c7e0824d0216039c3f2842905f608a465e820d15a62b6c56b85d10e722b241588aca856f042c4ac8655056e237c39842b7832e0bbc32686330d420be432d89590e520d2c15786311f8a34bc32a80070216039c3f284290cbe155426c82b7056a09142a78cc3177a))) (q (ReplayFast.packedGroup 6 0x20d40c88f4315564e662c19236a6f701d473c40f180ea03c20e7ced90872073c256926d80aa10e41f68091088a18749b687fd97724e5c41a82650aa21ff43dec5832ce1073e2568e7d1d0a050c30b81ce8e7b0cb47de451180ea3d247a28ed91cf23d0c0a184ad0a223d3c196c58b0659144636c8511225e4e22196c62121dd073e36e844b106a142ca2940f1aa1e39e47a68f451e822234972939880eb01d493687bd2a0a073c8428007298a113c8a9919d02be4a94954805b229e444405d804301263d0464f8f4b13b6185c9d4854503960744801802b01e2020421b8df708d60cb48a085dd09fe557426f873d1e9d073ea82911102da467402181cf2982056476c8f451e823d247a584390c2e46dc9bd9444839f1ef4a82805b229e4444842919d0086024ca5b94b30242047412d8437086a073cad585dd03960204201945f1649556e5ae93a899cb14fc1038ce4a98b024c44854b3a2220e2409092268f7b5314a8795051e8a010c2cb94b3089e016c0038c9f0f7952ce7a08f4d26c6185c1f68ed929663d22a97c7b30fa24492a82c0751aed5316842822f00863d147a08f4b1e9a182c05494c11e5e3d0c103885b262620d400680010fa255c29f5d153012a0ffc1fe854506794f9e4278edd01ad01d67a2952f25aa01d29b7c6fd16a1485e34895cc94034f9c858485f84964dba03ad52f035e3d14a82885f00ea5414a978a011e8a53149f5955b0b161894a859217138608bc11e8c931f92545630c9488a42f39f411e9216a7d737649188bd30f1e385464bc58b0c4a483a03ad5052a5e06bc7a2807510bf384c570921680eb54bc5008f452abe162c31294c52a2a217c106807490bf083442f93eb192e18642e28e88aa2b376491894890c321e3c70b871f2a295316aaf952f14023d1402795fb0aa25314413879920c9557ea978f452ab72f4c7a65505aa0a3d2aa97cf452a5e555eb6b947caa5f3cbc037844522623d2aa96c4252b65491e9238506aa4710944f45515809e40e440e93812af25312a82d1df140151a6123827b0e6128067a08a0128d2538e30b8f4aa37312cc8dc4a0194023d02a4fc3c9054928067a28a01293d533e2a585c8a8d351a47a24a0180662802a4fcf45185a01bc22291311e6151a6027910710b54dc68e88209812a2d72100c6dd0b4e079cac840e1809210f401993f12d3e112c9948201041220cc81c80b101c24dc2a26c6032911501e0b6817d236e3b62672c5ab000a0d7c15248438c1e4b223f5ca091e891dee0ef81dd03521a0433142cb90861faa00ac2cb059a00520f8c1f110210f7e28480070c5e1be42a085472dd6400c271847925165bac67283df0e3a1a943bd51238c32448a8d5d1ab11cd10ae33e842aa7ff12b443c40dda7be109c9ad40d781ba000c06b518180aa11048c08003207544fe20f913f246d4f8612f8a1ca78b14fcb21947ca72f10e49cb53c1840e365a44bd4cb194e303a19ac89702660cd244bc8971db11f7e2208173255641040ba87dea75f30f49d6c60f15c65b845dc80e326e14dfe0c8947ea1130eb4844537d883a1054b2e8412a6e30eac3ef46df86be1b7a9a0c095050901d60178074a65b10e4443937ca61b07b42f752f9a5f23fdc3029020a5f318442fc8ff89e270bd47894cbd800e32f236fc66b0cc24dc436f52eb82b252c28ecc32319360744b834c83852e320a337c6b70cde47621f0c2f706060f82967d5151c694b362fe8e40a5831a34347877ca4c33ed41348ea2a4a750ac0b2524f85ea0c1411551ffa22603cc28151f588624c32034c2fd00d130661e096da8b8b09342e24565983215928d9c061082945e60738d9a96f30d8c5bc5151827a5a9a3b8c80b24c106ee3b881ba842b019410a4c0f8846303a1dbc3b72b1144860498c1aa1df1104b58406985ea01a2876c24f2d79117622e90848a6b052429a47b58a421ed2874c6032b19435601894cea18700dc975464f8d1a193a852c03322a142361f6957ea0e708c48d9507188a6149a1d9c3b32c0141261d98280850f0f0c1434f5d85e64232330c30d0cc13af61c183232e0617d275cc61718fd173681c881d0b99226601788989c8f1a041754def868e3f22697c69106060c1c34790d4988f144c6234d25911650ba690d20f1065345600881b89a2307fc07b80808f4f08443d3449b8932126c58d4d0b812a33fe25e92c083af08e47da41c98392075c0154cf985ea43b2678c03f0976239cb5a83fc956337ec09e8e54954f2ac41a3835f154d33a6234847c99cf025c25c906299c7192cb264cdf895a04f48b94cb78c5a42ba65ac6191f792db665b814719692dae0fc88110bd92d5e9a0881e8e7712f49f0473596d61cec5ab873516a91d267e482371f791cee39d874916d92dae5b38b6b0e6e2d4a66dc2ff0ac223da669cb5d07fd333e2b085630a62333639385f0998f17fc11d85d704d200048394cc58872127ca0384489987203ca344cbb887e45e21c1c32305720e0a1d1c5ff074656da65bcf5d196a05547084b4fa14a126424e8b4e843f3d542858f5283b7087c01e8089003a0c7c0ed4cb5996a05140a48e46996b3d747054cb1897e56f2656c41f0ac10ed61da83b322cd329e32491a8994b17749984ca389c2411a08fc37b023d326e19182b307c1320e1cf83d086370c6c1c083e089cf12cc2734c7f8f4a) (q (ReplayFast.packedGroup 6 0x4c446d64c8b8f5a0d5c66e89a51e091eb6202807506ae0a343d6840500ea0d5c66e8f231ada013c942821118de3c941d7883722463c9cad781651e1a48946455125a41a1e5a66ec40506ae001c03a80931b423f7466e8f19250a11bcaad8fdea1cb3edc6d096d726550d5e4d283568d6b45e46a943578d6a0d5cb1f8c2d1ac62ee692992268f7b0554a55435786ae1ad6b1f8ef288e7183c3018ffa86af0d5c239963f1dc64db420280750a26052435a861d1dfa39ac11a8d108d6b4db4419881d106a064430e844520b62ee49ab8efd1dfe09942a882350f7a073a321c51300e911ce9a28c2d1b124db441a87bf236e45f41d383ed087209bc35a813d02360314021883b0f121f443d991470c3a1014103912500ea144ca9f846f08e611dc9d485390b0215f4342855321ca190a1abd633185a0d5c6b156438072055411882db1a2a44921abcc2d1b124db441a87bf027a046c1f684390b2e20ec3c491470c3a101410380750a2654fc237847308ee4ea429c90e90b0215f4342855306ad449611882db224919fe33f93a8ac7f10e4aafd55f26a54d1677e8d63268a3b8a172c2f105c958eeaaf844aac6f162c67f85c7086e0e3c38084bb2de2078ab19c03b2982059405352e5a32218749724c8b8c3a3e246d09437009e322c83250fda1fa50dab0dc5130c1e5642b08c60f0c3a3fdab06cfdd1f12580696a8da0abef18744b755c7a44e4734097822f1a212aae36e95c7155557b625e8436abcf142c6d055cd87ce4dec4d550fda1fa44e278cc04f006203e478c8c6e972f0f9c5cb55c3910e41049ab852704ca154498dc6292635492625f9248ab7b146425255b3a622358a688c83d18da20ec47c8d10ab4f1464abe47ad9f6e1eb46d0559981ce3a92acac475223d3c6678c923aab232ce4ac6c4d908112fb625586de96731b7459c8bec900314644008448ab130c24181818521e9561e04a8890aaff4b2c73355798b1647a2abbcf19214955c694c8d62aadb1464b225453a8a65382a9ac0fd2c9554162cb828d089d53be073844ea68b00cc9a254e38f66592a972d2e52271534e03a8445020e0404b115453a5ca4642a22c60b0fc70f1c3f18450a7c71ecc85253c9812612cc29092cb21e611e455b92b8a6f71d547de83cb1f614d3e01d80932552016c8a7828322ba0bcc0f98acb01014ba60499324a59b5bfc64d52c58c2e4b324d4c9a90a0d4aee0608534a0bf04bc82f526d81ce489ca9a91cca3271b74289942f106a451c0c891929a2300ec02d914f222209940b682a11a22066a914c14920bd447e41a883d228e1ecc63684cf01ae0d7c0d1511b907a31b4a0b505f85b61eea818c72b0dae0f9c3868bac9a4300440e048f382b246723ddc51308ea03f447987bb01ad3406087864929a5326613d921697db1b7488f4bd1820e03f44954bbf97a243ca57ac50329de13fa572c3c72ad9237600d92ba849f093c5004801809e48a22e6cc6f0b9a1e3a3f1c83d18da54ca3f0c2db08ea03f406b47dd80721b8a3aac3c71a011d4601d805b269e453a355d05f086d162611882db0db20dc21abd147026e12b413784cb0d561622137c091258905de16d88dc80eb01d47a241418c4a40c208ac03f043a3482071c3f315c901d63f0828d00ea541401f80e717da08747038115246639e40a0911b28fa20ec42288350f3a015430793970aae2b8cb7080e30d1611fc99483ab02da172c1378c99275a1f743f184b322561a6c40084070a02141c7a78bdb02ee142438987250e4e04445df87510eaa0d0c1ab831315e9446e3f0950517da039c08a92331e95050602a85cb051a3d2c3078ae326525b849cb80e30aae3d241d5843904de1f8c0a092e891a3491c4684d21849247742a5847925ce171c376877a993f0914af34bed80ea381c5f6911b1e7651f441a879d2bda1b0a5f6c0750fc254147038d2101ce162c3128e79193e542c93680371e8608f45f6526d8b1610e4196920f27923cfa64fc7e12a0a039c69086251cf2162c64f8f48a237312c7a55031849a1bbc9934d2181ce045608a8e78993f3484a5d4bed887202743ad879b0a122fb24d4c71f0a4e221a19bc33702591f8664f8f410c3a26a2139c3d30fc209ca4d4c5af13513b7e11d8f40993f01d47034b5984b2170a58bd3e316b114464348ede839f183c81840f183ea17d203ac075039e03c47a28043210a08bc94a919d1e9639e408a8093000e327c992858313b62c5c9d4411580aa4c4c7a640f19e8a03c40e7804325323b648ce815f025e4dec2888f410b2e3d0c9368ae3085a04540b6911b22563d3a288d4c51e950c4630596a0839f3d14a8281cf06223d24842824b0e3208bc7a18f2f0dba4f2a188c03b252a3d2a0e7cf45210a4dec0e7825701e20c447a041cfa6f601d4078851128a63d247a081cf0c2e5112a29c51101e201d47ba8f57039e538ca29451181e2162c91b8510962f183c58b947ca46b056c0669234a797183ca3e853f2b0d4cbea978834993b160c2d24b178a724f2a3fec64908050c467a4843d00aa3d2c30b8345193a32643fe8ed902b24d440558f2f045e2b8ca3e96e117724e5c2ab853f040e0eac41a883b01c6300c3e888f90f120014152858106222c5c99747fd8c2e12b402a83ed087a023c22287fd28f9557e41a950fa28e337aa29cf4926f63d2ca22c43d0896) (ReplayFast.packedGroup 6 0x36d241cc0db080a01d4b4c8fb68f5708c416d9437028e1f9c3e88d152a5d070606d8f8881f72ee49eb40db811e10143d5883901b6202c03a80fb2696489c82f8fc481f710e4202807525be20dc1d79231262d036e41c87ab002a023c21c840501b601d496f88350f661f4407d9297011e010c975840500ea07049148fb08383023c02192eb0872101403a92df107623e430e8207286e3a7a07dd26d00863acc103964315c9036e41c87ab0086023c21c8445080a01d428992df106a20ec41b87b30fa223e41d792311b464bac57e8fb1029e0b6c01c92391b6203ec3018555001a002c06d846f275214e49fc854703820bac5c58b890c7a16e43bc8b8f06c62dfa57ec04325d6187410394371b3520e6047801510724a5c7454839880a01d4af88d888f570054047840528fa183c41a9147032201d428995910f564b5416c8839101645e474f4839a5aa165c6cc926d1d390b6629f851328fa20d4307823502920b623d5c0150b2e023c3d5926d28fa20d40c88405011e01d4289860f228e56444798e8e8f57101403a88391b111d4e3de8fb0837f18643a94015802a101403a8055011e010c3d58afd16423f745cb880b26962c1c09781bf262637320dfc03900aa4a14a0280f9041a40143c882db0f661f449fb80d7002211bcb3c81be972f101403a80150f562c847ee8afd00aa4c4c7fc861d185a4db41038dcd10764adc47c943720092c8604780150f5648e47ee4afd8f5600542028075011e3eb491c8faf20b64a147c9934b1b251eae00a840500ea0154047843916424b7c989816d106620749c687ab15fa2e5c4058c8b24523f149a58db69917202c20280750f5648a491c8fc4972f101403a883b0f5623e402a93130086322c6b08b971ff5358602a93130086187410394371fc64bac7e34c8b88fe11149244b97a4524bac7d84ae591e63f123d5c05526263e3491c8f8a802b101402a860f272e155cb70847f28fa20ec3c488350fa21ecc03a8ae302da20cc989808f088a1eac572801524923eba00ac28d00292b96047880b051a015430793970aae51f441d8789106a1f443d98191228e5b8441993132c3600547c147ab8f56101402a860f272e155ca3e883b0f1220d43e887b3032201d4b7088332626023c7c48ae5046a0052572d399039d1eaea3e88350322451c2028075011e586c8ce81591f6248dc7c188150897160c0e742d988ea529207dd3131b61023e07d8b972aae1eb43d5808f08962e5c16c8d6301ce39aa16cc597080a39b403a883929de3592047c08f01f71c64572408f80aa2e5c3d5844b080a023c03a947d0c1e4c4c41a883b10665b849cb8eef0f661f443c485570029023e5728055172e1eac22587ad080a172c03a947d0c1e2b8c41a883b106620f4b70939702da1ecc3e8878918da155c021885f002a3b9c89596211de10056345903900aa023c1f680390a7e00543ef80fb05b2082c0df85810022123406c4b9795ca1eac8ef8efc95cb112c77987ab8fc64bec3d548398c1e4c423d5c7ad15ca4d2457288390fc61eac38c947d106a1ecc5cb80e7018a3a2ca9a8e9e972f51f441a87bf032211146a78b97181728246d24b97914a42c40b68017236241b46c4842d045e073a572c44b10722b946cc934f1d392b9622587e30f5620e400387ad088a10145728e9d222205b4a3e8b85a25231ca572cc0b2a5920e6a2987e2904312cc8798af68f571eb43f1883915ca2e140738ea723221eac81c88211066504c9c691231fc63f9423f91b8970b1f8c5728445080a368c78c846f2a452b968ef883988963ee402187e308961eb404980a92cce3ec457294531916031474680fd0a32592c85088911072541c75a4ae58896010c3d696671f621f8c0548445080a4ae42a382eb298a2b940278c6f250a1e449f18f9695cb10149fc84451b1636c416d8555084a2e123f1c40500e9112e3d68b9728922b9477a87ad0fc610e430b844b080a01d45728b971ade512441d88f90dee0994737914f1ac139be3f186170872112c41d88f9080a01d411c93d10f5a20d40c88833103a024c9ab856b0b4a160c9924d6f8c2e1014ad98074972f1eb4a8287e295cb1f8c30b840500ea10e4225883d18da165c14687ad2a0a5124098844501fa146463981a302da4dec290912b0c7227423f1cc2d0fc5187e30f90848fc7101403a87ad15ca51240548fc50c3a1f8a572cae5080a01d43d6861d172e35bc7768207227220ec47c94371f8a34460af9226972f101430e804300ea0a343d69667172e34446458d618fc639ba688c61d080a01d43d6809320b6224478787e38a321f8a5dcd1292af92e5e30e8445257235846b38539040e41cca50943695cb101403a87ad172e02a4a248fc5087203f428c93a315c92e5e2028075051a1eb4972844f0f5a2ee41468b97191753149a74b978086599c6cd8405088a001c95c85470086599c30e8075051a0f1c9749673084a4f245cb4bb9880a01d43d680432cce04c4062861d1d163a7c103823105b64cbc89c47ad86ae26947db83571df61eb45dc840500ea322ca3e88332072464409887ad134a0d5c78691cd045e187428c8d109e1b51f441d88f9106a06442cb861d088a3a5411a9641040e4f140e782a11d9e15442c182652ce1337641784a499171eb41ab96331fb91eb6202807506ae1eb4645860f134a)))) (q (q (ReplayFast.packedGroup 6 0x1fe07184390a161124419881d207213141368007107200542228405073e082c820938d26ae06fc132847f0fca22fc4dc89d10c4201fc4b482070ad631045ae89ce80ff01fc84189c913a5082e07184390a1611242028075073e082c41a826d000e20e400a83ed1bba48e404a8df3187609ba1cfc40500ea20e400a839f1c6909be8a3826f2a7e160c2378437255e4e3a1cfc0e30872142c22488350f660b1eb3793128417038c21c826d1072005410582c71a8e48e4aaf8d32858f10e428584491066207441c8015088a504c5048d308417005441c8405088a109469d82270ffd06fe30e86190e79038e0718839037d038e13682c7107200547188839002a038c1058619065a38da105c39f01c61894462889081c70e7c0038839002a101407185f70c06186462a8e6700ea146429092cb08f64b9c2e291e91c920bac1f982db1705038e1cf828d000e20e400a8405007e01d428c8451107620cc41b878920722074417941326ae3384629855701fa038c733962d08de100c29c820b0fbd038e290862f0df24b2c4df96eb01c50e7e41c8015073e180c30e86190e7a39021cfc405073e01d428c8451106640e48c88839002a48e46f9439f9072005420280750a321144419881d282638d2163c26d0d1220e400a82c70c06187471e8ddf2b0e3902163c839002a101403a82c7012a0e7c2c583ab264a38f21d5c40500ea0e7c04a801510721464228883b11f2081c448970105420a9413283cf0f5639821cfc095000e20e400a8445080a0e7c71e8c411c82155401f84b3086e1634973855d25963ef431e8bdb2da50e7e28c845110761e2441c80151c6238d41038095000e43a429c938f05b312cc21b8c3b25cd0b1e41c88ee84db09b423842738a0e10c42fa426d88c620e400a860f28fa14fc41d88330f1220741058273051a09b43c64273a8fa20ec3c4860f0a7e082c2318833103a20e400a858704e65b849ab868b0aae4ebca3e8833103a4d5c2a9860f2dc21204345805526522b8c1d5883b0f1214fc10588f9106a1f440c88439040e08d416c8c0319ca16049e582a5000a1a5c36783d3058e42da139d47d10761e24307853f0416118c41c80150b0e38a4307853f28fa20d40c8883b11f21f4421c8207046a0b646018ce5278a0a841528557073e09ca333cd4701ce37aa136d47d1066207441d887b106a064430784390aaa504c2c293132ba221dcb4185d300b21b3c1d6871710fa09b22c3c839002a590461e8c3f0b0d118e41c801508c6199c6a28e5d01ce37a439386030c32398c7328857a25646e40b6847f21b24aaa393c839002a039c6f488571cc6005441c84b3080a216cb70932d106611fc290903900ea399495591910d3205b46ff803f17b6141c04b872718ee277a42bc0151072039cb5f8de88ccf199c307853f28fa20ec3c4820b106620741468839002a1e363c696e126ae1a2c2ab8c3727591e3641c80151a721a2641c80151711082e105869b0b01199ea3e883b0f1221ec41a8191106614fc30784390aaa1614989947f2ba25a0c88485d3001208fc34c86970d620eb442b871688c720e400a84631c51161e307853f28fa20cc40e883b0f1221ec21c85552826161498990e92d06174c02c805704164222231c46308e320e400a8e3288c7081c30e947d0a7e08d49e593c5106a20ec344855303221f4447c878919ca16940028581085a161c16386670d321e342408471018e118a616d20f2d6526a640e938d08fe40e4955816d13512ee693a938e974b18941ef957896c71c1431783dd0b8a2d8c96092e6971f08bc11e8b8e972f18849d94b8f8b16324ca858fc8971712b48704b75806e18745ba4b8981ce37725bfc6cb27d120e62028838964308f474f4afda6ba05b4282497785b625da572c68108f923be00a8ddc91a3591c03a4839974a01d23edd12104ba23ba3d6c0151c311eae2c587da838308ec75c41bf802a34e206dc42527d5023e10893c0802b005493d808e802b005405481bf01b63f720dfc0150e32036c7db81bf0f5a00549a881c1080a51f441d88f901b6165cb0880751d4a3f0c37b835784ca453a0e0c40528fa20cc40e80db0b2e584403a87ad002a111402a8ae326525b84a09935702da099423f855126a207047fc8fb1097e59c4283871f0bb63ef49bd903083831014a3e8833103a4d5c2a880db0b2e584402a932904ca504c03a883b11f220d40c887ad088a07047ef823927a259c42b58c9c837f439406dc0150e32101406d87ab087201d42898449107a31b400a8357037e02a49a88fc50292144c41c8c89222120e6abe8eb2837f02a421c8513089220cc40e941326a23f147f184390a261124419881d271a11fc81c8055016205b441e8c6d10762114abe84bf0a0e1c4c38f81bf1f791eae06d8015080a01d405495f11b45036e00a8719080a005406d947d106a451c03a81912c360d5c9a88fb1038251f420280750c1e144cae3840500ea51f441a91470322586c9a88e9e838300549a8947d1066207481c860f0b2e10e42228055016202ccb709357282605b4132847f0aa23f1c25f88d12ce1036e202947d106a451c03a81912c3600541ab93512be2366a00ac01501b60704acc81c101b6010c94a960c8383023c00a80db1d4a4a5c0218405011e036c0e080752136580441c8dad1b96187401c92eb0f56) (q (ReplayFast.packedGroup 6 0x188c1c489a9059e417412c86230b1645c41c489a9059e170438086fb20ba0e341c882d12472432a168c22705a21cc453f8a830ae61a7c54242d19a7634dc4778d48859f162c3118bcf22e20e244d48227012a10145b5873d059e05ac5b68259264e2a4c53d866f0af22a52167c623080a162c5b586c124720d0c31184050b162dac16885bf02c61c7c5ae82cf05de0fa41cb42d1a64e1bec5ae9239059e0b44177816307d20e4a4d4c54b23ba23de56785c091df186c55f48bf802a38ba43ec9c127f6277a42dc71f0a46140a41cc2311f0d1ffe108820d1f211cc610896f88d6308bc00a86b10e621ffc40090851bd120068ef8ddc8fff065c84280e704f61f8c72b862b017653423f1d5fb0d224dc2398c01524661f8c91990850e611f8e38c8de88e6309ec72b8c4d189e18ac39846b18d621f8c11790851bb91f8e11790850fc6306a3f2cb5d20b91f8e1178015210a162c04a822f1c5e188c82e8bcf18722d723efc09320c633fc25d8b5d0cc61eb632493a88d631ac411787ad21221c5c72e8e3f006202f43ca914300de3d2c07c8149190e39943138107210e143c291829b14c51eb61178015210a38ba39ec2ff102223da358c22f002a1ac439e87ad0e2e356a3d6c351239a37a239ec22f210a3792358c22f0d6242448b88d450e2f152c82e46b1845e199e02c90851cad016602291dd0b16472402c457b9a562daa294c619204910e62c5825318bd0f4e3ce933f1b410f362a58716873f08ec6cc42d985b236621abc79d28210b6611b8d9a858f054ca894015880a10e44688014845b05340a590048207561483e40e38b82171c2fb822f18fd016623e84670711015e01a92d8802b005402a931305b1005600a83cd045a37ac163949d106e20bc419881d10761e2443d88350fc614642c285fd184a30a4071804508721554b4193132432174c1d6800d00b2015c00484810d620d5c29c853b0a7a100c0df810286af15ec29481be845b08b41e687e3002a10e422288010ccd08b61ab8015079a37ac22282c7258a165c0718045080a18e439e93132972011c2b1822d2aa602021abc015079a0b1c96282d9080a11142cb86390e7a527441d887b06ae5a0a16cc3cd073d0b1e16380e322a60f343f18007002a111420282d9185637ac6f4854b081a19946f087ad07a6377a3d6c51928890b6600a8e3301c6477404a82c7000e005416c47178e0a2f8228ec47f0f190f3616380e322a6147438b87e3000e00542598857079a1eb457196e102da05bc23f90f51be61e36259878c8f5b0b1c28e88570966038c8a987170fc6001c00a8c4f1cca448c4199039103a46449c68dff08fe1e3604b924b15ee4ef228ec0151bba147407380e3058e001c00a8445080a30ec34dc04501b5147638b80150d3600546ee80150a3a38a400a8717058e097c0719153012a001c3c681610f5a12cc8dc85210d262bdc27247ad90b620f46368717088a1f8c00a863f26f60f9c3d6882b16891e366858095096605f489590f522ce1c2457b943104fe13a40669161205514760718717088a02541638007002a1eec31f851d18823ef457b87b720f244f228ec007058e02543dd80e322a61e3428e47bb896646e429086fd0d261c8a28ec85b107a31b43f180151be6147471b47ad8fc600547328dff0a3b14741e7813122c91e3604a84b302fa057487a8711019a50c238bc0e324661f8c38b82c701c6215c448847126f61e1e1f388b688e3162c2384717802a038c3f18717058d1c9e12996088e2f162c259889124720e246eb813111520584238c70504a6152c2e342c7858e015400a8471262638d2238c2c70fc6005422284710e4e3974a3e8ae3106605bc38b8dfc8e4f1f8c163843925be20cc6478015088a26a425f8df28e2f12fc4d44471802a11c471842c78fc6005421c87171bce4b7c41a87b30e4e0b1c6f54727802a1c5c6f387271bd21f8c21c92df107a31b441b882f106a451c28c8015029203f423a941722e64a8c24f816d094e4a246f647278fc6005438b8de70b2e10e496f883d18da20dc4178835228e146407181af029203f423a87bb22e6068c0e1962d17d91c5e00a8e310e2e1c9a39ec425137d1c9e3f1843925be20d43d98015058e38d2333ca090ccd1c5e21c87e325be20dc4178835228e144c00a84752a7e37cc07e84bf02fa58b466292891c6d1a6e307861d1c7d0f3630786191cc9083e10783cd05491a5e1298b968d131884abc458f8e4a47f22c3c6d91f8911c600a84392472557c6f94463895a562a206c47923b90f4e08a9130875712ccb32426f80364e42105c58f2bd9038e03f88390f5901fe41c8015080a01fc96a8bd324620ebc41b80e307a609bc7318e5d10ae082a137c26f00fe48c43c7903901c641041328439103a10342a8932107550f4e03f949524610eae41c807f17a60e7e00a8e3481c701fc21c92310f1e207499e847f081a15441d7883725aa20e400a80e326a609b4137839f2bf639748dc8e64873f379c8dc8dec84df01fc0378405088a1094106920484db186488b420b80ea448c73240e380fe48c421c83af106e4b540038bd3107200542028e6318aa37ac04a93531cbe12cc21b807525ce448cabf407f887209b4071850b089220cc03f839f0b161894907820a823311d4b604103823211bc3c38103094906fe34d8697203d) (ReplayFast.packedGroup 6 0x2f47e580bd1f0a01d436080bd135202f4360923900ea065404988911392187410389d31ffa311c78549d3887a50dc47c883b285e3f324e4cfeb191e3c020cac0bd0d82270c91c807504b2065464983e726f625e24e1cf851f7e08c47d949a99d5a3adc30e820721f925cea5d93d71fd51b0605e934b24721b044e28fcb032b01d44b989a9006e58d40ca8ea093533a447748c8f1f3d25ce6f18df9191e3932360c0bd1f9601d405e934b247238b40a28161051a01b401f86c111522242360c6250eae1b024afc4bf20c521167c288451c5923deb5b921c917f187465a4845847a3efa41cc41f00c2522ca6684150a8e4a42400c0bd1f951ffe1198fb28fbf02f47164787883e46ec8c3806b20a51d5e0b4886911511b062c58bcf086e2d74360473d8cb2033a393c58b177610da360c4bb0e7a100a358c2eb0d02151c9c7457b84a653ca0cfc6bb217102f60cf80930b164c9405e419f833e162c312857b2a1602f22bdc0bd19ce02f42c59325002a3f0468984cd82c222a20cfc0bd0b16067c97488be865b00d4a1c419f817a067c00a840504e7162c99291dd0a961ed439382cf0f0d067e04c819f017a0054202858b264a00643f288af04b21c145a88bdb118e005434c8fda841352ccb1940bd817a1ffa064cc9125fe3b6205ec0c9017a08240cf933f192e1e6a104c0bd0b1600541048625246609cc8ef8e211a82528c9184273802a4d2c71742098192067e00a8fb4817b165c05e801504e63f040cf92330af6082400a8e93065a355a104c19f0c4a165c05e801504e63f040ab80c900da162c3f18389045e129c04f87a120d208242e086cb099a11bc201801721610826312858b179e08222bdc19f002a039c751432d847a270a151c58b2392170c2e386210d81067e06480151d5e0e242538597017a09cc7e08157267e1e7c3d083af20d2067c6d592311f22152c8ee846f099a1b2c36c93731f79067e06480151d5e0e242538597017a02642c59369033e3ef431082a30af62d62139c0c900da165c05e858b002a09cc31285c5049a4c9c3f18ecb0d964cfc3d09069247239cc17cc50d2a3509ce06480150b2e02f499f879f075e09cc9778daa84e7032400a8eaf0712129c2cb80bd0b164da40cf8fbd0c421bec15185c0833f14547a940c9802a3f5417c8273033e00543ab86b11f8220e400a80c9065a3f6a358c0430b16095c8e4801519aa33643ef42f9833e22fc00a8475065a48e47ed8ef90a1a0be2139c0a9033e005445f88011f8208dc0ab809f0f461e6c4229039103a4104955938d26ae09940b6847f0aa20cb41398fdb0e261b643584801917e152c2c5801504a6568c2e386cb23ba11bc7ed850d02a64fa499f47ff802a3f520cfc015033e3a8a14fc61b2279067e14f8597017a15ec40080150b2e02f414f857b0fca0264146858b0546170c2e082590df63f5402d8f471fb6143c30d819e8af7162c4d483888547162c1c48599179e4aba0cfc14d28a21e8c3d088f922860f3c151925d033d0a7e3108597017a00542bd8ec51d96143414f457b8af6165c05e801510023f5431085f70ffe016c7d5926521a520160a693588fff162c04a8437094e14349b4457b8b2e02f43ff857a853f4da4256829e8fff1884146858b002a025421b91dd294e129c29387ff100a3db480e83cf0a361a645aa8b9f11df094c1f3480598ca520c8ee47ffa3ba11bc3ff4801802a1f9400a880d1b3d1ffe2d78fdb1faa14549ad47e584663e1a2f1c5e309f614ca3abc0151f0d1d4606793388d63186cb424589887247148ee44c18e62081c69b42cb915a231414e88b681eb186c1e486d90a1a1a6407a82cb0ead0326103815501ea0f244028588817b032475380bd019215ecb6380430b16024c21b84050866188c5e786b104ae52dc0498437098204849d4873da7721702358c58b0c462f3c04987e48ccf095438b457b802a3a8a1cbc50f01fa052434c8c870cce046214fd2391ce502f606488011bce377c14f8d31006202f43c887b3247208a46eb429f802a37946f38c2b184e162c6ec81490846532c60785470242058c23e846711c210da090c097098610da064c121019209ec83e9167002e0a7c83680a70496343214fc27b20fa011c8b380e71cba351401880ff08ea43e43c8817d0f66384c91d8dfe8193048435883971c6615ec8ce9085019250ac1c390df044e0a7c3379375041a3e52337c10701fe244a14fcdaf1b06374c6ca8207079e2582064d0850192467207ac61b293d03267e2812f01ea372c7fb8f75009e03e46378211078e1e5c3ca88f922860a7c064819881eb437c07a4667905e1f2a07ad4550e1a03d43338f7c81eb3f147af80f48ccf3f149bd89b50db2041c68f8dd28af7473421194cb0ea207448854397802a3f5a1c9d1371f610b3e7e0937b2b063d4a127c1e103ea2c92090c121049e23b445f41218b161ac420282cf07120484311873d287a162c31180950af5048600a8393072e19bc1c48121044e00542c582d10cce1cf647b93a88e172a0c53f85731509199e20290850b1600547e085470b7e2dac17583bd0cce25ca360c6bb0e1519be1c48121080a42142dd92b88ccf25741a9895e872f0954333439384ae47342029131044e00541c987ff084a2b321c9c0151b3d0486888922702420592168c7ff1b3d0b3e2c586b1117e))) (q (ReplayFast.packedGroup 6 0x24fa4cdca7917c62c6a4afc4850976106c2ef85068a2f3f047e4851712bd1b2625e86c889ef177c27b841a89fb177c27e48f78fc623da4afcb7317422f643998b9e92af1a4ca8648f791c63f22472d5171a5d238e3f789b6918323044628573118d23360fc82810be1230e232841a8fc7255c4d1834d06be266a0abd24f02ae08aa09fc13f1f91055e817930c827f04fc3f18e60827f055c09f8f26917319e485648638a9603221aac355152e2a1c54448018e9e2f5c5ea873917391f8e0a18e028e171c2c3f185792b3d1f8e563857515811f7e47288e3092a23321a7c15102aa39821a4c349167e2de45c0834f17210d261e28349167d1e1e91980c882ef4a0477440c98192024c44881768ed71b1c8b047318062230a0bbc0c9069605da2f7d49108a111b634c8fbc8697095c8424177819205dca5b414182822be20bbc0c90126257a064c1771f0e05dc4008177019238ba0a0cb1d0e662c7a064c14102ee11b4064834a88db08cc7da40c9819205040bb82d108d9156e00691e488db00dc8ea809c85f31b6417c414182ee38bc0bb80c91b3e05dc2c58625179e0a34036855b045e08f47e091d102822d74957928b004a007c242841507e611b22adc177006e02743cf83af0f461f5c1069065001a40cc0dc853923a20934add434b8192367c0bbc0bd0696156c70f80c91b1e05dc2f78f8f2886561c74845ef9c3e00bc4e2884522061e7441a95871d2256e49c48619174a3e922adc34b1c320d2c0648d89069605dc064858b0bde089cac3855b0bee1884398822f1122006445682111f7a472434c869f118d1cc601791032b721e747468bdf1d35156e003858b179e1c9c7468731045e324c2e188bf0a8223142ad47318ed63cc2393c2112bed0d2e0648727017a0d2c6ce455b8b16418c8f9854720050d2e393834b02ee339c393800701921f8c3988227112212cc45c88632b12156c2fb87870fbe31722adc70511220094259858b0ab651941f985470a8213a4266837b0d91218e5d98259115d1f7e1198d988e6305dc2f7c0070c4a27142c58bcf112212cc2ad85ef004a51d42a38541099a1bb436447278e4e1f7c3f1872702ee032447b82270e62218a47bc0070c4a08346ee843d009200cc5e0878f207202cc13285ee9187187460448a3a2b64b4c136472782ee03244518727006605dc05e89c5108a440c3cf83af2b0e08345e08ea08e4f05dc39380c91147089c1068863915a22423f1d58702ed1c9e003940d0c4a156c29c89c50c4a08343938b8f2a2a2c82393d1f923f517be2ad8891004a162c5e791890bde1c942ac85470999156e4488027004a162c5e785c10dfe1bb4b5184cd8966198c242847908d905de06481771b1205dc7c481772606162c91b91511be105de06487271b421c9c266803702ee162c10687e3009252245e091fb0bee1e3c1179039114609942f7855b2e020324a6847e3899a1c9c0bb80c90fc6083411388631d62187447b896f0c42145c7684863899a1c9c0bb933104ca564c7db47e3a81a3a923c3cd51243a081c30e879d12de20d43108bdd1abd1c9e98184cc89fb13f420d44cd9c62142c26680950b1605dc064834b041a503411384372a2e019c0038b5d266209943c3861d27ae20ec47c82a1045e08c42e187270b8e38ac2f08e370e02106c34c869f09d62c6a3c3d23922a237d22cdc837075e47b2266c34b099a48e48a88dd6899b0834019843d29262f021a5c0c91a7105de0bb80bd1f9905de3ef80c902ee13341a580950c8600dc47b8007017a162c675843716ba48e42538f0118fa4fbc8e5879d0d9620d446185c0869702f46d4921d0f3a20d41a5859b1b811336266820d000e1f8c11795c123f5133605e8d9c898713ec8b3434b8f560994ac94335887a4d4c9698bca82ef02f47e680c9017a4c0c0bb4209809241920bbcd3f1bc64bd472640c982ee220c05e8fcb02ee220c05e8f8502ee0324a628208819303244418176819305dc07380752472025405e834b006e298c4488075000e33ac7f58335007e2d7428980c908064454b55434b800e039c04a858b188a38e46fc803f086e187444884bb156e39342018513227211bc41a91472a7d05de1a594c502ed065634c8e5a82ef05dc0ca834b19ce2a1426196ec82ef2b8c1a58a8502ee32f42668e2082ef06541a584c3150a3f041a5889119ce1ac40b08176898727143c3434b832a0d2c5fe8ace8697130c542834b19aa2a0a1a5c1952916018420f841508ca2e8ca66886902ce0d2c4548ab68987162c0ca809700c2218c261843695c73d1c542ca85000e0654567c0930076107c5d18cd28987533420f8ba3098513366738891150605142664a85832a2a14448841f11712a160038a831509015e21e8056959b03f424f4a85832a001c5424abf877a59aa542c58b007e107c91b8ba310d2059c4548cd295070654030948b299a107c2a0841500d62e8c21581412376414c8c34a7fa8aa25324e9c50f12e703f41cc47ffa6f624fa360c43d1fd634947804195817a3f2c05e8f85017a3a8436081950ffe25cc05e92b713a525ce03a80bd022622444e447ff832a1b0405e8f85017a26a403a87ff12e63ab46f18a638a3223da3ffc7ff1c5925ce4d480bd12e6274e21e8b751c5925ce03a8097017a224428c89731fd620d43ce94511c7226a601f92ea832b) (q (ReplayFast.packedGroup 6 0x17fc35442738b2e3052127c5971219085e11b8c2083f30c3435041f5812a276a0eec4310b65067e02c9670827f0164903412585fe333a078c521077d038e1f98ae8819325ac9fe40bd860a44ca03ec30706060a0490b40598192038c02c862110c602f416580f10b161bcc37c91dd2402317c03e88c119d20712078c0bd01c601643798a58817b03c406480590c42218c09280e30df61be405e91dd240200f4592824f0c9253dc1798cac81e3218c09280e300b21bec31080c90b161d6405e803d0bda07d432a81e0817b049402c862110c61094238405980b2049407180c90b164774022854b017a02541c486bb09aa16248e2819f0b7a0e140f181f51d7902f6064923300b2038c05e870507cd02f606492330a96011402c80bd024a04fc07182910b7a07e40ee821704e60e141c180f083bb152c02290cd03ba078c19181cd249e2cac92a4291a466162421c86570d6e3d742b0833e833f16f40ee8385033d09ce2de82ad113e201c85c80f080b3032405480e3019209cc04a8d0b112216242de805884e703248ee94a7246602f409280e304e61c1444884db062e0a442de88ae852323d47e942738b1603249198d2f017a04948ee94a710c604fc07182950b7a09cc1518fd284e7032405e8125027e038c4319233008a48e414a85bd0bee162c69783bd04e642d414842a3808a0a8c01390d103c61c9432d42a3808a58dc1514295a466162c2c486570d6e336c46642918b1610dc25d820b247216f438096370cc655bc83f90cb126e24fc148893884e70c5c28841f98b1607740ef867b1a5e009c0d4820b0d55073617b8307045505a62338436827f001c67d40e3824a032405e858b01c605a431087ab0e3e0ecc1328b6b03f217b4a5686890d2e04fc2e481f50ac208bc32b916119360c6c0f0816b007a10941ac829482d3038c064858b1682218c47785c6827f189412485c881c704942c580e30c421c7c5b585c081c703242c582cb10c652b427b80e3012a016c448953d0a4e04fc84192390b8e342c1c4834304a607342f1816710d2145a071c4f70c4a03242c58863295a049405e813f14f248e42e382532106038c4488273116e4dec03a40e3a0e2038c0b38869063a279209fc0c910c6162c2e3825323ba529c165803d024a05a400f8027117a0782071d00d1d86394c09f843d01c505a62c585c704a648e48ee803d295a224421b84bb04de05a4572924c82d3315c4348169150109be572826e89ef162c27b44fd80ea3d8a27bc8630b81133684c87e288e326ec4b18575137d0ef67f48ead0d823d42078c58b03c6431c0784317862e3efa1c7c985130e1cb44c44317862e3eca19fd0490be50c5e11b8e2c859704942128a78852b3f047228fb1248236ca092ca872e260a540928891071e007c4ab80250192150c2c5833f08e242cc36484cd0a921a241f34295871e049444882cb067e0a54310918a852b04940649153071e0c5c0928891116e4dec06482cb067e007c4ab8027004a339c2a1858b099a1b2484c8b2b0d3e0a5468342cb85de0bec082806d04560b2a19fc1251122007c4ab80250192150c37f833e871f0494448801f12ae00940648543051a473c5a0806d0a920cfe37684cc862f049423880c8852b03240928ce7071e150c801831720c60cfca3a88ab116222b445b82951f790c5e06481250a86165c801869f20c6231c45a88ad116e206418b88c50b7a23221c7c3030b160c1ca8b8bcf12fa189414041258192479c092434f969a28720f7c29b1f790496064812504a6150c2c58787071e218c34b832b0b86171c08287010dde0ef41a781ee877b0ef424284bb2ae610dc1158a8283df162c06482530b8e1bbc38085c3020a48e42a182f705be198c99b84bb12be10dc0f784f521a10e3e3c380c9024a094c2a1858b10c6170c2e381050e021bbc1c783bd91ca198a1c7c4850976140421b84ff003e13f21b1c4bb0e750d3e191857a865721fc84181dc83df162c06482530b8e568c21b8019004e024c0f181ef071e22a218ed21f12a107beb7b81391c05049606480a90249063e38f877c824b03242a581248053006c014415794f62a4c14e8a8a824b2a1c2c58a8902ae1e1c49a8757024a418c19585bd01921aec85c933709ee420c847818f247221a449f894f0e72254a0c7cfc9069e24fc49d835b126d055e0b589350f0e2cac09286bd126a162c3c380c9031e2cac0ab831d0656420c847923910d2253449f894f127624f43a58dee824b25243c3832b126a420c84787570192165c0f789b3077a049443487ff134507be7e4834f03de24fc4a881cd06be24ea092c125025107be7e4834f127e25441b18936824b03242c585c7211e073483187e3024a13ec7e481ef119626ca49ac7870656032449a8a62929348e40b44757812e1d5a49ac3e716da05ac49f8935129222a49bd8a97033e25441af893b0caa26da0cfc5bd033e077254bcfb1042235ea544d23702d1298e5b6816b14c52a1e8f380c8950b3c4c816432b8192479c31087870192162c5b6816b031e25244a68a851656055c1958573129d2a163108a63929a25242ba89348a2f298c28b4a838032009c0ef4a79a40203221b5c46b00550d6653c836b16f60d645c34a7995722a941a98a9c94c72a9c54c8aa1069a2a6a4e2c295126926de2bb894e934724f44a78951062e) (ReplayFast.packedGroup 6 0x20bc41a914704d6311c07e847503461294b1684cf078a1a546b986cb10c505ce21e8da507a6183c0b9850b089a20d441b883d228e06444178c6d07e235ec23a80fd2546133c0d184a51f921b2c1e2869510c718a40c743f1ab2235da1e9c44500b2368a02bc05107e2218c1e9860f00ad27362ce84ce80af356c02b8d8287a7353c21e84c51aee0f4c41a942e90c70fc46a38d311a8a218c69a843d285e20d48a38d3502921e1c23a86291399218e3078d449027090c63f43f1888a01646d24051952e4c64028426b99be3b62028ca9723be014413543d1ab222a62135d085045e180c21d850b089a20d48a3826b19be359a135c835032255ac6d14051952e477c21d850b02e6180c2268051106a354c6ad83f11a9505ce0aa81491af5014691b85830876113441a883b106620f48a387b310f640e4636868710c630346bd8fc5087605cc07e8475282e035c0d192a302ea0c341e8881300a20bb4135938090c710ec22688350322451c54d959110c6565254dcd830dba45fa54cc4631db12a5e9818d3895271714935854724292a26010841a939b4a8c6a446c7820e03f448846c5974604821f7c3ef13991a8e36286c687df1a8c1f795eb110a4f0c41a87bf280d2a1e07f89109503040470941218a8e0482531c833107a004c6368ed90a26410a1d9d1610d8a0eca1f7ca631502092c1f74a83a4e654fa540d2f52bd61ef473e4a7ba232168a531d30314c52746293863513a129e608089c694c74bd46ee46f7a3da376a351c4450d46298c842822f0ded298e2228a790d46067403a46f78c864fccb2246a38dee1a8a23bc0f9138e11da351c6a314c529e653c801514aa3a8253cc6a314f11bde28586f694f30054531cfcf23be38b2090d21502411a8e351933e939b2734af58f4c939b2734a068a4e94b31a6470b4a4fabd601d251cc6dd0401287635d8ca3213a4ea24f7c01b07fd273697a96bb139927961218ddc939b52ac0a981491bb1200ea9f927324751b6e76080591d7d10260a493e708110fc68a381912b210fbeb5c80aa86bb1614256843b27b24b7441a883307e20fbc8a3835d0996429c36d8802938f4c7c969800e90071b3c401470f847e464a23bc14908ed0ce623a8a3880532bc409480cd0052480c19c94008def540c96d95068403183c10046a7887a1a9a23bc0f90a264c7c41a8837107a1ecc1d78c6d253a31bc89d9423034611dc005804d0096084c1d0904b21a91b1e36384368103016c966870f010112262ff963d04d221c424486f6937f08dc11c8e5693774a5cb1949b796a62a4c5a281bb16d1268e103853f2a81067e1328551033d268602c91ee93134fe42b18c5708060c148de4985802a39324bed27d0055193620f80612bae1934a45496b8a7e41ca4afc62111b5254e01e954f0101254636b86d91fed253e21d8eb4929316c421b493d846e312249dc46509c524d6015865d0359243611d8621013902d605a88f584d238d2415c82b169238ca31fc63f00b218f2310c6210f4523be21d8b7491cb4f9444648cd802a3f323a6c54d0e0d1d0611d8982840308040f3842d225e111a39ac03704824c8c87b9346876f2d9c284874d0e821cd45a283b716d1232e00a8ea0919309a47ef40dd8c2e11d428580dc86d71054a01836a918f46bc20148c5802a3f4224ac92b139a125424789df212e271a3fed3f90ffa1572359c0370d65230695e809e8ae715cc08c48bda5ea3a7245cc0151f6522de00a8e3888331a4420c462190f6188245ac0151bc5194e09780a685fb184432942fb85fa0bec52740fb80ea512407d8fc4915f393c5ba8fa0915b005480748ab802a3f3a44fc39d0b2212e4049944922a645b419e832a90ff03fc431c0fd1b052066abe8eb68ca708e467246458c8a194a403d57d1f7d20068ac93a886cb0d941af8a9e8fd314fc74a4335866a3e3226cd58f09b22aaa3d5c2070a7e5a523c3cbd11a691df610294908ed700547164759aafa00d48f587c88eaf08448ea93788e6f1cdc50a474f95da2bcc1a38afa8b8708442e1473f807e27a432491aa8e774ea439cc64b2d2d1cde58780d115d91c862aa8b288e1f5bfc8a0470182021d8a379c81103e22ad2377c4dd23391bb63d983af25391b260a389ee8d83097448a46bd887a012456446b791aa0ebc76e92b508de4a72355d1d514911aa68a48b6e8d4305bc8b14083807e018420f80828d2f043c1564689a54231aa140c83b050220ca32dd44b2af655f232ac1070c4b03fc49543a39a42592a140c3a311f221ec14046218bfe1614134844315d6331c2b585d48c0f08ec12e89828bc70c8484b81e08b870a848e987e88b6711bc01a86e28b131c3c823914a8af70a34036824922a6152c20692128a935334071948a8a87151c2e04517828a052472f413d8272397c09e8e008a230a144ca434f969e0d3a27bc74f100213dc3a6873f17d513de400874f175e1cdc5d5442b917e10aa238c0151f7d10e612494ce8857180430d8ff4877f11bc8ee43b38ed659a484c4383870627821c2d4a723b90e0e4d8835f134107be3a281ee86b309fc66641198a1e046208ad65902290cfea6294ee865712d491a42b38566476218ec4b319e108b61168606863741e419542cb8d1e22e2156c69308550a8e5938058817b0bec05e42958976496a148c6290e4101fe0d7807e8503)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132e30794191cf10f461e8844500b214a20c3c02f088a01640c38ecd27aa3dd20c3c60f1d4a061c7a444199fca03fcb13912a87a3183c20c42bb8092441caea414380a202c40a1940d0ed50606452827b012a10dc27d85f48287111402c81810286086c45a843d002a00c407f969f00e6184c0b69538828701b40c083d10c1e041c35e8c2b1bb214640808143114e24ac8a9932528622bdc2ec82ba87a3111402c8de9087a029407f8031075e01cc41b816d04da55420c0cde7009210f422280592daa3972058c0b103020f4403a84cb088a44c400a94f12bfe3e8a265c075002a53c413a901487a30f44222913100ea005470f8a791ca1103e30184ca87a3111403a80151c9e067472842b99c9e2f4c711421b802a393a0c0c0b100a201b410d818105710d8608084ca85730ae415f8095096610dc0338f4b0a32040408388eb2cf6502c3cf816d07a20ebc41788930a4245a4ad588bc85730ae415fc095096610dca8b92e70b1a12cca8b8067012a4cc444295ab08361214279920b0dfe138a15cc095096610dc2c180671cc6384c540843b0c061464228883b106e20f443d83af105e31b489d8d910baa0994449816d02fa066c0988dfe842b50840074181843601b415c859700ce02542598437057e0114442818102fa0dac6e1817d22a60114259951700ce025424284f3081e11ac1b082152b420fcc9378ba72a02058215fc2bf2bba14bc881879d106a5532297cc4b1e79127e3788160874f067471a42b98b2e545c0338095096610dc2c183a7008a0ae47a685190202183c2288835106e0644417849f08fe14ba24fc4a3093e1a642378e670a424ad2297c41b07d656aca9d85310056224c182859502fa1cf21b0c3610d76138a1d3c3a71c4a3d3428c81010c1e132ea0f800e874f11140ce949d0b36381215fc02f0b2e111421d819d0bfa2b8496342b9888a0674703421b80da0ae4718951700ce02541d3821b057e132c81042bf808a082c15f44cb8876591c7ba43a79c623f7c21d83a72c8e3ce21d3ca791e910afe12491dd0a96341c3bd83eb15b90ae67ef8445033a3d22058c0b11196005415c8fd1002a111415f91311f9d0afe00a944d1f090ae600a8a551fa102c6028806d057202c415f8ea51d5212cc017843b1d4e0e9c117852f008a454c2a5840d0996485421b9237238204e445443a7a58e1d6c17183a68a5f3a2c07f89c6857f014415c8505005e0afa294d5631e95141601786032591061e0c3937681630ae40588ea90876591c73c44cb880a255c56d8047260902c615c802f099602c415fd3d51e990aee2428a89052902c62fe8049087a165c0178445293a53d49f89329106608bc0ff826520720aec15f80b10c6a05b43b2912c899729547ef42b99bba01b415c8a551c690ae671884cb1c6612cc124854b1452041c18d854b049228a420691dd22a6381c28c8101124a229c26d843708720b8497383190d1e316415c89b2899738d470385190c06050a217c24104863e6a20cc02f25910f7e349841887a3180c294421fa5e2087a1d4c6031da50e9e30186191dad0b8e28486f90c5e0f7c8f496eb25ce35d2170c5c712ae4852164c4b9012e599210fc13921c504ee062813b05b64fda0a1c451106e0ebc87c80490ded02969d08de880a301446cc80a5149d000e001800b26090296028842f0286111402c821f147203fc052816d02fa1d4c170860f08a220d441b883d0f7e0ebc636800f0592509c097819b280d0b268a88ee48407010c04a80a7017650ac1e8802b019e49f439d40a581fe28e40a18d0b0086087c22280592a2e0254262806d11261ef47d882e10c1e114441b83af014a44ec12881ff01be12ec2428df70a0d037e8c782e2814b224c13e8067020e342c0218095044e0f4401580a50836179c2f085eb246e10dc28294730976149c067872b01be295c5188a1514e6280c34582c9074e0ea4109820323050b86af58f56814b224c13e95492a2e0254243848508d60c2c25f924b02b237dc17080a5025232c41b985270d3a0cba23bca7b08a10f460d6852f0f59050e222826b043e28e437684730c72041c43a80ff08762364223883b106621ec0a1834507a21614ab08a9687a33d5c6798cef08ed050e2628fb102ca050a1b2c1011ead050e0a184450c7211cc021821f014a114441a883d228e064463683d11eae3c1c7fd9087020212b44e3843b1002132c7ca81d906c91bb651c804304d6087c43a80ff0dda5ae4a584a978d0e3b6464284768ddb10ec0219517012a13140368fb102ca055405296c908924ea441a883708de1bb20a1c14f02863b6251cc26b098a253e0b190cb020e2a1a45ecd9114c1087e2628445043d21d68a88f0890c72cac8ae47c197623ef210fc513043d10be02888bc87df10f44a7405187de01441f6c0151b390b561f684ad011a161421787c1211a21d440f8555105248642e9800b08fe1c4c57e405187de014416a90850086477c117824b014e45e4097850b1472368a16ac3ef00a2503416a418f8d3a063a1e9c79d0f7e556497f42d587de01441e9888502da0b546a38b8b1ae10b561f8850b2cfa0b521f8c43b1a66180cb1d42d585aa3b621e9c3ef00a209ae0be888482e706746bb405782fa4aec578405180a2015c6a78da507a605cc12588f3015604bc307850b087a113441e8c6d106e) (ReplayFast.packedGroup 6 0x9b67fc8213002a3faca4e883d18da20dc41783af0c06019c7aa8519020244ec6c895df04ca224c0b6817d03363c140978135284e3ec2109cff91f2629e47aa4029805200140b980b1117201b410a844500b2306c1094215a2a6037a109c05904ba5a7206fd51700ce025499293312862179c56e4029800a22e400281730162084c01480de81db545c0339153008a02548ee840d25ce482c21b95a12dfa0bd418080ed0d11037ea8b806722a6025403684b3266210dcad5841b090a485471f8ffb0876591c7ab4029800a02c4109817300ce02542599331086e56ac20d848510c608547dd9517008a01b49838357045e42a487180df025e04e432b817d0051084e0588173000a22e4109806d057e093e7ca80ff138e3fea109c015049e084c71c424f812a12cc99884372b56089c2cb84450c7211cc127825d13022b545b0856b16b505ce002817301623a74222827500b201b415d8cf504da3e5444f8f0725023d5a136c049087a00cc106906516760ebc0b6883704da44ac7de42c580b2113a13ace9d04ea0b140548fb8858b024c25984371f7201b47dd8ccb1f02077407f8509081d09d602483ef0b2e11cc5644173800a05cc74e844500b20aec71f802f27aa3d5a10ac0051c51084e7f790c31f1d05ce0028e9d000a38a42828fba816301440028fb68013302c6ce4005800a0fb40028051088a01b40b98da1001201646d18043042a46fc6bb8247288e454c058860f042502c60588d62842b50346bb804310be047c08382150d6a07e46a64215808655c4058c43d02de02c2004c17300a200146d08719001235dc021885f023e041c10a8db703f2365a10ac04310be047c083821503f24e5210ac04310be1ad47e292230c0614646b3845102de2e120fcc2db2a1107d65178a35068e28c2004cd770086217c6c4853f1b4a36246cd8519001106060b78c7282e700140b9940d088a016469c81811ab609d46a54181887a591c6bb417380da01440028da1030205cc15f8d4e82e734e40b98dd1087643c20b9cd390c1e07d40b994191b0907d66ae94f11a9505ce2228172830f090c196418180da00140288da1030234e421e90f1030e1a9c1719616830f58740a2813917fe48dc97394de8303001469c860f087a4bb46bb40b1970a535a039d3cf0589001602880b1000a01cc0c088cd0e32111495c801500b201b4750919d2a4607d432891a880e7001405880510086061c0fc82152532111402c940d062646fc0978ea7088a016407f843d1e960ea4018940500e60ebc0b688372256448c79543a9887a146407043139d2e3cec9408eec842b010c42f940d088a016494c8ea7006606bc07f843d009201cc026816f1df901360268ed883f3111402c8fdc830f061c0fc940d05761c6474542138086217ca068e9f0126319c28c89db264a50c422893a90b06121441a853923720644ae585a283f3010c42f940d13ba39e40809299001e3a7cabb8e6a830f4214a0682470062061c4218e94830f27747524005800a534a08fc2eb08f619fa002c0b1000a221499890850e32477c8ce822f04960aa408f82ab054e012c083818701fe3f1448e8913123622741a68347079624bc48c938705d5061e0c381010c1e24aa0c3cf4d0bfa4f4ca0a89a7136220d4799834d2b7d012e3b889a4800b02c4028800500861114466885f00ea00540258187202a40047609131244604040248fa302763c5a0c3c075002a11140c38ebf22621464080840f1d21061e00a818724463f3a0c3c075002a111494080f91e2a44c428c840f1dd1012e03a80150086217c0c08ec11d6e10ec28c810100064e4c41a883d0062051c0c887b318da012a0c0d5d300e900160588051000903860b7924324fd012e0698181034500160368005269a012c38c804310be03845839223025e061c08082130a3207e2109cebb1d3239d4abb800e83f3103c74541879cfa39dc76c803101fe0b6c06293f5001d03861d48e8501fe085474b404b809610f4021818724460404070803100e605bc77f4187887a03fc018807302de038494c8f2881c300c428c804910de0ebc41b950680970124021885f0096056c76c80e1195e3dec7b080ff0aca3cf409dc20d02750386021815b10be1c6476c8049009a012404984b3086e56240ee85090c06114441b83af20ca3cba026cfc501fe227409d8f3a80972c1c7a54009847e5912002c09301c212cc21b8187000a0024ae98ea8801312cc8df812f035e061c04984370b0610ec2fe949d107621ec343883d18da20dc1d788350f66064428c81010006066c89d81a307420c4c741946d21aa013402587f903f21fc4adb866d0b450016021885f001200c49ea8e991d760b6c106853f047e456c82780048013160c021885f293a20dc1d794050011014e11f81ce801310ec2fe949d107621ec343883d18da20dc41783af10661464080913b18de011c026804b001208341098d911f0631842e985d52a660eb41e58052830f061c15d8e86830f295473c418186be0d6cadb40e18c1e42141178247030233847678d2901c23eba0c0d49d106a0644ada8a550fd1050e3078450816302c40a1806d00a21114a0684252162005c05d940d002a23341fe83ff08f611e4408818119a245220a1c0510162050c2228059030e0f442658e8502023a1428c8107124a502c29086191da9)) (q (ReplayFast.packedGroup 6 0xd5eb4c8002866b156c0de432d81fe281a0b4c10f08fa16540b44313802a569c8004311a3c2493210ac00f0006185c9b28835228e064426c41c5aaca3efa09fc6211491003e00a813f001e367209fc015001e3f3c00a800f088a01647e88003027e005400780a9042904fe00781c50006003c2229131027d08567c2877d263d07162228059118904fe00a8e2d11de3e12076c2850c722652051d5ab086d003e07680a3001e04fc22280591b4a02a46c480031a9e09a4222805900060a341428207042906d62d88974827f001c00780a3036a1114001828d00b212cc14281c523ba04fc6d28d4f04d222c44ca84370c7a4b9c29090f2838b111402c8da5000607142228059051a0a14259860b1a9e09a44588995129225d20dac1b50152028c00781b5088a016402194c1027e369421d80031a9e09a40018d891b36081c1189554836b003c6d0844500b2369469c81b500050afe001844d28c607d621e8d5c8147028c076c00f1b45028e0768007088a0164001828d2a2e02548ce90852d92028c9d4417399be358a076c00f000e368c04a806702e6111402c804523ba152c001828d01da4cc443186492676106c242826f232a4d520b9c2bf02e5071613a8d3882e7111402c813f00060a34998826502e609ac0fa9701038a09d61198d8883eb000c0fa8d37040e55520facc7f258e00dcb0241c587e2351a0b9c13f000610ec6a38d97011e41da09fc61d0005003e0018173027e003c75381c5087a084401888a308310716a408fe2801f04fc0b9800303ea07142e5844525ea003a0e2c049038a000a0fac1f51d9907161888fe2827f05cc001828d088a0164142813f0152084411381c512b609a4b4c8f4c842b000c14680a9044e256a09fc27500060a340b9844500b20a1400383130c3a07141088215027d07160018173068d04fe90091dd0a96000c14684451162256c0e6924f212e4b9c173813f082210dcb7e81c484eb05cc0018275065a4894097873129563a92196c27500060a34113821102e611140498059050a18748ce90850c3e25bc4ad812f275216c4237832d1d4a142c95f8835228e4ec4264432d919209a419a4275888a000c146817300b20a14189854b23ba18741088275212e0cb41738215068f5a6473c432da3ba111402c8649205109d6222805904e90c4e0018211051a089c33742e79322265c2b4899284eb47742a580450c9209b44b683211546493420d4215887a01249f688f482e708541738275000e545c18980952892454c0b98003051a1114a1880ff020e12148dc863f0c3a03647a5431382e6085417382752a2e000c146822704220254003844525d212cc57b8591275249d4391852101fe041c31f861d14290b9e0b9800301fe1874108939f276a4afc7ba42e3851a306c12e8211044e2b5210ac1730006001c13a82bb042a09ac4a742c5a196559a15dc28d1836097410891d684eb000c998817300ce0a3422290eb22ba18e4393426d87d640a42af81e103be0bcc340825305cd0346489896501a22572127c00303eb084430e850b0bdd05ce0b980a902e6010c22280592a2e001c001828d0422089c0fa824f0c3a09b4974966703ba4b9c08f81070a4218f439b426da76a3dda127c2110086111402c8095051a182c12792e90966599c0ee92e7023e14849d4863d17b60f9c8fb93cd16622bb457d8b3306d248aa127c60b04274ed47a441f5800607d4108844500b218749da8f4c83eb05cc00182110c1607d4449939b106a1efc9da940683eb084413290850c1610ec117955482e70254105844500b2019ca8b8003000e0a34998826502e60114076854b23ba218c324933b083612143bd822f0c3a170a0dad343273505ce22280032662099402c8007057e05cc0da8e5f2b263eba0dac00702e6111402c93031c6905ce15f80032662099430581731c622f0c7c441738876111402c8067012a000c14684c50172565c135816d08364e6c27c84370b06432c53140dba88e11aa058c28d0422089c4b740a380ce545c04a80a3266222149aa90eb256649f4179933880a31ebc97040298126082c0be964929f649c48b3400f9fba01647ef4005a4d2066a001c0051b320014222806d02e600a402180030162003c00a8ceb01b61114162400f888a0164036800f22a6512402883651eae545c033809525d250c42428107083646e42ec88bf01b1014600794491f62454ca8b8067088a016404a806d25d2342ca18848501fe041c20d91b90bb23ef430787090dae29c2007d517088a016404a806d00a20d947ca8f57001e14641d7883708a222fc8dc852109662b9a028c44500b2545c04a806d09664ba457b8591275249d439184e90a42041c07f815f1f7a18fc3078a710dae3ec2001c02902e600140288003015211cc22286390ca903661f3937b1469000e00a81f51fde00547c780750086000c7f696671f62047c08381f88007161408080330876005402185fd293a000c41a883703221ecc1d7913b036a435406c813108de23ec78041f58426010ca8b844500da12cc974824f2cce07749738fb1023e03fc08385212cee18f445f83e702b655d40fa42138b2e11cc1098f591f2e14641b04213888a165c2398639044e4ba4a4e80ff020e20dc50a882f13024ea4534846f041a15dcade8f3080a300a40b9800500a2084c13680a91fed) (q (ReplayFast.packedGroup 6 0x70603a88eb1c71067e06f8013089e037c06e843b033e22bc7f6419f80ea53c40cf853f1c3d067e03a95e51c3e38e411a956c82e3024c93d836a823702541b240df81ba01d406e8fcf01ba004c06f871901c753c471640df8006039ca7880df254a421411785fd27a620d441e819118da073c74881811dd1037e6f194e101be20d2009c01501ba3f3400a80dd1fa20054071843b01ba000c00980e700ea180c08d819f1c59046e001811b1376004a08dc0dd0006004c073860301c610ec03a8171062e52f408d417181ba000c00980e70c06038c21d864300ea166401f9085233a020412d812f088e20f463684450006039c31c805b13a24aa495980b90c9e495c4a9411b80ea38e472295651c9d038e00a80dd01c6180c21d864327bd038e06e80e31c5a50ac7c240e3800600fc07194c101ba38b2071c0dd0c0610ec3218e2d210a08bc22388350322073c7e7401381ba23340b8801301ba046c07188ca833f0c5ca5e40e380ea10ec301942f01c6190c0a48833207203f423a81c1223e00040cf41f59f663efc134944a838305244199039106a1ecc07e84750a6a447c005819fa0b23ec2071c64300ea10ec07180150c064bdc0018ead1bc6518c4d488352a1e39c2071c0750876180c071807508760054301942f106640e441a87b3000611144d4819f0779046e06e801300ea000c9a5843b0ed6180c97b401381ba004c03a40df8f3a005406f8f848027037400a8fd1002a046c28980dd00263fb475f9463106a20cc3d99039033f59bc82c40138876005408d851301ba4f642c285fd106a20ec419914703221efc43d8687033e56440e08ead1d6e0da4748942726a204bc0098e70838317f428993d9106a06448a395910876005444581c103cf3efc9a88ef68383144c9ec8835032210ec44580151f0a073c11781c10155073e2c281ce8383270c0ac8ef6833f046c2fe843b002a03743b596872979046e08d817181ba231208dc11b0bfa0374455411b81ba046c00a9085049608bc38c8fcf0876144c22688350322451c00a95912c8a14fc7cc411b81ba10ec071c51327be1daa06fcfcf264638b206ec5490005036620f908b01c627a2057d2450055024628585191c21003e20f8061082a121484596b513d1000e1098445002a046c0b8843d01b2355406e8dbb001e35f428c8002801f304c608869a800703641098003012200546088171088a003c30b8597015e10f46aa8095023603746dd87bb1b8235f41e78099051a12cc11d8d8f04ba1cd43a089790d96233c1da83e9064e0e3a06cc0d902e210f40cf81c10236001c048809900060a3400786170b2e025499880df264a454c2ee86068383084c6d080dd8006024406e800e833f084c28c8d4a82e3000c00786170f4a000c04888db001d046e10981c1023610ec0fa411b81b205c408d80d90a12000c048800f0c2e079c097819e83cf161411d84e70d9643220cfc19f012107060e0843b02e1070606c80150426070428c8d7c838302441358139033f000c0e0800e82e30d1c06cc0030122003c11d86c30006003c30b910e8123024400a82131b39024604882131a7205c40498213001e000c2cb81e70966036428490f32a0a50ac8a98c05065903660b881e70426003c0018617051a165c222819f2856085406c843d26ca20f4636957d1aed03668a9942b01262fdc5fd832d1a96041c29080fd0c7e03620f3c2132bce093ca158215050205540f34281842636820f3c00f000608e430b81e6849f05c410995e7033f084c001800f049e10f49b28d89106a20ec0c888f90f12067a127c2131a9d08561098d9a82e714fc6c64171801e000c146859702e6113c0d7817082e7000c1468445233a04bc842822f0426003c30b85970c7205cca158285132a093c140850b03cf079c10a428191923562127cd5304d236da0b9c445001e165c001828d0c72421411782130c2e089c4b7909b011e081c28591271a9a300414082be8123084c69c951700ce0254109800f0006185c2cb8955012205cc9928af70b064ea429c824f0a124f5c23b88350d960644b0785a502be08e46cd424f812a545c033895515ee4ea4259872309ca19dc0af832c82e70244001811b27ae20d40c8883b11f21e240cf914704263684109800f0006185c26c824f02e64d446cd424f842636220cfc00f0006185c1468445046a14fc103824f0afa0a842c1819e8237084caf3409181224ba42c1811b106a06441278171842657840b84347842653920b8c11b107a31b410980031aee3624a24957d1b35046e109800f0006185c98f94e508a102461098da10006142c9eb83471069004e21d85850122046c1ae817100250d1e001800f0c2e084c2859147032213646d28d9b0b0a093c6c4935102e5093e0018369001d084e0018211001e1aac10980032d32381a109c445042600541ab84fc8427084c21e80490006003c30b8ac88427084c1a380028427000c108949106c2545c03389550426093c00794490006454c049859727ae1424196c4b328621c8c24291b919c5093e001824f020e0844001828d044e003c2cb881504b60cb2127c21300ce25540838003051a089c10883610126003c30b844501fe28543dd863e8427000c108800f0c2e093c1094369846a073a1b2cc2f06d6409c9874361820e1114007859700060a3431c86170c49) (ReplayFast.packedGroup 6 0x13473f82131d09013676c804d1afa3d6c09d8f34809b084c02a804d1b0503ae9fe94cd29b214ac07594e88627013cb3f40db80c200ec04994cd083e07042a281d103aa40a406d95d68543000c6cf40fb8bae0a8400680fb0fcd0bf6a478105057f30d49be804311d20a463248696827703fc024813a8517000c7ea428780865b748ce428180063d1a13cc28709fd085634c8214849f489c607842309ba117210dc4230e7d0856106853f00ee5b0c2c042139aee20c47974201800638ba0e1c7790c7d03de07b80dc8303053c3f041439f6225447de41258332535406940fb8fa21eaa03fc0fd0745014e23a84ae802b09e409282908027091410e80e705e60bc41ec828a800f08fc5a1400380064c0c029400380a613140a184450006004c02c8015000e220c02d8e4f252e489c88892b300eb080c0b24053830201fc029801500ea004c0a1844500b23fb47ff941880a7000c00a80071106070c03a814300fe111400980591fda393c807851901f5001e0a18053088a000c003801300b2172c6f4819f0db5070e0a184450026016400181c31106393c19f900e8387050c02980130b9611140e186da80eb050c02984450006001c00980591d0a01d47ba81c580c2107c1ef803f27d647ba0a1c003010601d40a181c50a32185ca05414382861dac03a86170402146400195c72271080602988ca83cf05f49238fe6839f4c9457b858314664e3a0a1c00300fe01d428c8053039e00547569227222204bc0b6911b0285073e03f88b680a7000c0418052833f435c2ac8061083e1054049908b13d233fc156405380a6111400a801300b23f3a029c0532cae067a029c0530303020c0014053833e005421e807f0a32014c1a281810ed64d44a24821326ca20d48a381e719be3f320c0c0530ed6067c28c8015087a06040e2861726ca311c41a81911f0a3bdc91b858306d1071600a807f1f6506060cf8519002a3f3421e818126ca20d40c88093002a000cb7d9325045e112c7c2418181260054222800300fe001c009805919d63fac0af84b3264a2bdc27485911771014e21e8053039e535c41e8c6d106a06448a3819f002a10f47df81812aca08020c0c19f0302067c28c8015100d06060098093002a01fc0038ceb1fd62bdc8a99431065606047804053839e067c0298015087a01fc0e28fb2842700544e4420180fe586c7d84053833e146400a843d00fe112441a883b03221f4447c80531fd63e7c17e8ffc80a7067c28c8093087a112441a8191002a4c942c18f8500a63efa0e7c19f0a32005421e807f1c724d9441e8c6d039d067e001808300e901fe0018013088a01640cf807f115503760b795a880ff0374307807f283201d206ec0dd0025070e0018013088a268203fc01300fe037600190d70ab2018420f844500b24114a7f409188ea2b3203fc07f26321daa03fc00300fe1c6410e801301ba111407380590122070c72e8de90436107c030841529d211fc07b82012975070e001807f0e320374048821d01ce38c43b5841f00c21054a74847f01ee070c6f08e0b29c2080641b882f281d070e00180e701ba01fc38c8e310122381c36e814f0386279410041c3800601fc38c80dd1c62381c3b5841f012210f40a786dd000652140e1883508de451c0c893dd0a72183c59c407f81ba01fc0019227025e4214222801300b243b403a82131f8a22b412780151f4252ec10a8834849f000c07384450026016475342158f661f82109c003210a43b4466864308e21b740019085045e489c097820080ff111400980591c66000c06e84450026016406f807e83eb11d416d80fd081101fe00180e700ea261403f80151bc6387c21e860f0e1d01fe70e807f1c89067e62d80dfa1ae1564a7f40dd8006037c62d80dc81bf11140098059000647bc06ec00301ce1114009805900ea005471692a51f9e183c7508519087a113441e8c6d03023bda009c19f01be004c00a80dd00ea3fbc30e9418802703740fa800301be004c00a8d111ca107d606e8015033e037c03a8fef0c3a0c4c8949138833f037c00180e7033e03749a58075002a084a0cfc003007e004c0fa885f01be0054073819f043a070403a82139d82595c72841f58006037c00a81f501b23f420fac0df002a000c073819f043a070403a8ec1202a3944800814b087a183c40941c1a99a53a42a280ea833f037c00191ef202a39446258fa281bf005406f419380b602e40c1907d22ba064c1414115a71e4b9c2e340e3a4220bac23d938e81bf037c06e81150c06004c0cf80e3015201d421d851908a220d441e879d18da0704b2381cfaafa3912071c0030026037c06e811501c6067c35880750c0600fc28c81cf244e473404081f50b7616fc1c18fbe83eb03740018013271e138426e899f13aa26bc1af8fbe839f01d428c860300ea114441d883d11f231b40e781f51f09073e40c8eac833f000c01f966701c5045600180df2696037421d8013033e04544688c44833f037c00980dd039e180c0cf41cf80ea10ec301851900064d2c0738451106e20f44178c6d2c8e378c0e7818129be37e20e7c46f00064d2c0038c4525ce03f42e2962d1ca5067e001934b152221143ce86c31c5903ae20f91b328f603ac179855f0c99037e009819f039e512406f80dd00ea180c9e9883d18da3ecc28c8806839f0374071c0e300e9)))) (q (q (ReplayFast.packedGroup 6 0x3faa383c9d92952273a33fc6bb0e0d078ea5390790f6d077e0ef91e303c5190e11d85d482ef190c14081770cfe1c3c7a4473b883a523c39ad6d908ad1c3e0868d768cff19fc37b96931e811bde37888968d933d9437b8f788cff532c29c84230b96152422b84591e6a148c2fb867f0d323cfa321c28102ee1ba470286431c1209a430286c9165e34d2364c423299614e436493bb1c2e1a6433f88391c191b2670980c922be3832321c6c91a6a08343218e130c621c3c70b86010d321cd4706841d160a420c5e34735a82615fe2aa857e8e1f4eec20e8bd31c19190e10688310a7e190c7068e17083a18ccafe46c98b96108c2a494cb08ae116470685390a4617dc52c867e898f12b41149273098d04fe84d85cb25f204fc01b86c90e1e08cca1a470f92b23fda364cdad121a372a09fcfad1f2604fc6c946b58d324fea340c9df28ee278233dc6012d11190e2fc869910ba21da266c6010d32471a1aed62f0ba90cb66d4890d1b790bae82d8dbc849f25646d141d98c8622620bbc1771e5e0a046bb8bd30d4e3d120bbd65b050105c6af49412823f090c05040fb82b6185c07d86c88217013406c86e881f70bac33d86812a6d03b61ec92810895036606c80fb0216172c38c80db01da04ec6a78211020244ec3c7881d2a063a82085c5cb0e32036c076813b1d5a4a146a840fb8e32036cb2d80ed8b960cb4302864301d9036e06d85cb01f60a34134860501da04ec82d868b1b3903b605480ec81f7036c2e580fb0e3204ec38c8d99250a3eca07dc0db0b9603ec1ec8101050a190c083891681f7036c8df815b0e39036e2e580db01f6596c35a40fba8921c647d880410126112491391cd254a108c60794cb03b213840e881cb010a022402e8acb205a0bc426640d981b203ec2e5810b049e04ec08f8d4f17a63a8208fc10b0b960d746a68e8d027604041088e912276470ca8140fb81b201462e5817101f6093c09d817700a2416c5978d9c80a305dc02196671f621c3c6d48101020e014408f815b0d91093e11385cb05a20a14321895a81f705c42e5824f027605dc39a80fb20b62cbc6de473582ee010c94c80508e1f2f4c6cc4051979a01446d492811e0101462218bd328263594028882682ef010c0bb9447045e1c3c398cf8f0626362a387d05b15ae363a0bbc70f20b605dc6c7470f9dca4a046c5424f844e010c2e582d10c7225bc94c85f90e1d05c6227824f0086172c3988061083e05c2398c4490d6b416c223435782de11321a3c3ef01f617820fcc3d120b6104206cd1df01b2010c42f8e8b02160d1c1438107023e07e408087fb1d4107e60fc86b4868f3a2c085835702020d1c021885f0c2e08fc106853f22764dfc3c8410bacb610f206cc0d90e4e4d240838287023e421439887351f8a042c6d147358bf21cdc39a8d9a8e6f0404106892b056a244a39ac53f0b96367407e82db0aaa28ac9fc8a2c8e6336249428f848e4f010c94c871d85424a04265470f8bce4a0423b40d980764a6442f965b0b96185c06c83a3088e132ca0980fd018a538c40f46ff808a4df420e88e9090a5ad45d446f78d3219fa378c42329191ba671886e904011bbe3cc929c8ddb146ca7c46e98d4e1ba2034c06906151ba6b2d8d39062638b210cc21922691b6e29294408d8718dc32bc525096643cc2118ba9181e11e48c7871d0cae13fa35ec25d18362452358c41d0dcd1aae31994c88d4f10749e34215806608522ebd5c50f1e48ba07dc2070c0a08d407d80010bad03ee10382690c0a08d407d469d8a3e139a34bc617078e2a144c5468ba3320404b4846898c02442233fd109262a504a336c51f166e2cb42734657a1ba03cca1d4655a0f228ea327c6ef13d109e613c85008007000c4df42d180060b42167c003059d065600181948c9b000c3f24643800649820ebc00303ad18f60018ab08c6b000cae7462f800651e2312c0032a3d1886001951c8c3f000c689461d8006323230cc0031a31185e0018fc08c27000c72c460f8006395a305c0031ee1181e0018d1a8c07000c6a045fd8006383a2fac0031bf517be0018e5a8bd7000c68e45e7800637122f0c003201117560018fd68b8f000c7b745c580063fca2cdc0031fe915a60018ff08abf000c676455b80063952298c003203114be001901c8a53000c6e345198006406a289c0031ea5142e0018f728a0b000c5f744d980063362265c0031df111de0018f1c88e7000c78f447180063baa235c0031e3511760018f2088a3000c6b5444d80063c42225c0031e0511260018fb4888f000c7e5444580063f6a21ec0031d4510ee0018fd88833000c805441180063e72207c0031c950fc6001900687df000c7f443ed800633f21f5c0031afd0f660018daa87a3000c7c843bd80063eaa1d4c0031e6d0e8e0018f86871f000c7d34383800638821b5c0031f510da60018cbe86cb000c71d436180063a021aec0031d250d5e0018d56868f000c763432d80063aba026c04d1e910cae195905b06263562195c3131b590c5ea65842327f226f2026c281009a0a1c703413b812630d4021937d083a23a433e869308f2147c99286e70b5a59cc29681050c6e51248c7929f0e3a1ba40ad943b101e318c352877e809b596c7038317009a04ea18bce7f0626352a09dc13b1afa52047a8413ba0b60c4c6bc404d80861c6442f92952532) (q (ReplayFast.packedGroup 6 0x1bc00985cb19923edc2878107057e201c2fc87d10e610f363458121002638a218bc01704250b2e056810b898a042a10cd48103b3004c224412184320764090802f020248bc3c78443113209a400993c72b8a10747d941d98092004c0ec94330a2507660098443015a04040ec42b9850a245a090c121043300bc00987a71e81048600984430202220444c82691f6d02ce39a845880271b24200812105720a340368317002609242a591dd081a18c41e68c5f087228a4947858d09b60b2c0f18c2305ee0c0c10c4013857210046d183170d92100415c80b3002617e408380fd11d6201c3cd851b103a369ca098d9d083a1aaa364c6c9062e100409082b90166004c2e586ff0de2504c5ab8da08de305146de8dbb0c62143c99f847516fe10e2364c31708020ae400985f91b4214be287810709ef03f4403431788020c5a266c41d090a20aa200c40101650486059812108034eac00943f98202143c3e743e5aa06403a1c1c51b0a1e14ba15cc06f057204821aed03528fd0c5e09082a105730c5c2e58089a9ce0874a6584230a9a022457f82b8862f08742e581c1088e02cc009824fa4ee504a0b8c7a122860372090c24f002602cc2e5812102e20c5c318841d26fa0a3403680990426051400b841705224d7c2a394d923b60bcc3528a7d02c6121436243178242093c31886b102e3048412780b300261bc40a28d89006e026c0b88d9c858f0a2c265850f192241aca9f4121849e04842e58549054104860098121020e03f4b114121816600d409084470166004ca09881f0f3a4bfc1454121807e02cc01a828d00da172c1d1835d07fa239c23c93f9058e0c5c1f68120862f0a3403680b30aaa504c40f88250f3a1e2418b824d02ba40f45b184cd08890d761d180b3006a0b1c223828d00da02cca09881f0f3a0c5c126870529be13641f98114862f185c31a9384858f111c009945d09950a461fc8649154640a4580424f852202cc161824f1b110b0eb2d88968573108c4b18bb7062d04de81494d9026d0a460598013028a0d741d14213883a23a414883fe826f19242004013816602640bb828100260124109863105721d7409b42b98872152c8ee82490af6544451484db05ee0c0c346868f196608661f284f6842702cc04c81770502004c109810d026d084e0598281002601bc083809902ee00bc2e5821301fe1074b148ba911a64c9428f816d0a8a0862109c3131e8904de2e586ff06263d92070c3511aed004e2e580b3013205dc14080e1098a35dc37f80450ffa026410e8c0f084600748228089003e517c5658013058e05acacd40e1850235dc0598099015a05dc02285cb043a539ca658423011200748228539003e2b2c1929619058617dc319965b0d9102ce05991df01c102ce0708213026e0404374850f040218c405992010872107437484c500de041c3fc88070df618041c140b39c32084c070820108861ba409b814908ea01bc0838631098a0404490891102d6093405986cb0b920fcca4640b38a1e040402484750292551426783c51096213c81c83af0166581c038413781c2477c70340e1826e084c0cb80e105721cdc26287190b960afc3de4737815a042c7ee42b984260ae4419810100de041c2878925210a092c38c835b1f061fc42fd87369067084c38c8197015a042c2e582bf1f1220c47e642b9832e084c056804d0e3213142e582bf1e5e20c47a240e18baa084c140813701c20ae240ac61706b7143c5be805281c30384479861702020d6a070c4430202143c07084ca857302b4085828a826f084c37484c5057204dc40a8e129057463c5d448158c1e172c37f92851c9d04de1098137102a1ba4287810100de041c40cc5f9100d205622182130dd204dc080850f01c217d408084c500de172c08384751242204e324810f0b2a48da09bc2b90bf2084c2fe80450dd2131403785cb020e1bfc23a80ff1c1a1ff4a098555104629b441f86332c56385a070c13701c1173651f859d148d0e0e02485cd1ca50ae6109806f020e1ba40bb850f02020e0c40382b9083a247a15cc5f90571201e4958801923e114c49247f982d62db4488438380de041c1c1860f0a7e11d4493892107e6247a3f8c5231f911fa64e58ab68def04dc0b796552a7d10262aa8ab28427084c37b84090e3234e42e584c529ce087401e87192996108c2a686f3208a022400e8aff003e2b2c009816b16da566a204c7e704250d6e0a484750a1e161436e8053081217e4aa2885306b6242a3f3c71904011bde38c86e884271f9c3f486f7032e34e48ef9085049613142e582bf0426362428787f1103e504c6de81f51b651fc63d981811b35084e6c182131af91bde26286f68fd31f9c15087e9269608023f4c2012632185c14083a30a1e07d42ea47e7815a1ba4085828b1b42086e9a5821a8fcb21b483480528fc358f436e95d88fa32f4c7f647bd9f9e2f4c7c547bb81262872040c387010102c603780b08f5f08d44d14589808a16220e2c599038902462878090833f2ff40cf47ad851a20aa3d2d6c700b1199e33380588e2f1c5c02c40bd85e602f23bec8ed00b11dee82e80588ef34b5c02c4771a87a01623b5d03f00b1188e31180588eb71dfc47b41bf8d0a06fa19ec47b06791d4e02293ea84df11a41374741a0b634fa16ac5f905a91cf66cc905b065b00d4196432b8656) (ReplayFast.packedGroup 6 0x112c041803520760fba066cc5b006a0334223406180d604fc036800f01ba01842cd855f0ad2020c475915307de1e6c40e851d27190186475879b00c2037c00984b922a640e440e8447255605b49c6847f21ea1e3206fc00f03b21462030c21d012e107c03083df03820a2c8a984b9083e018420a948b08ca45b206ec06b015f06bc03fc14d0a1e03f44758475158a1e848a190690346066c02992a3099e0c3433081750fe501ae224813f007e00d4035807f23de02bc066d03b099502be47587a122861e7c76e87a311aa03f4208844d07e209040b787dd01ba12cc43c846f0a1210b4463407f827e01ac287807f015e03348c0936908e2129c120822480ff107c86b80df098a00fc09b807e819b143c4b9844c80ff003c07b847280d700d409f806d012e01ac8f7801300fe18bc04e879b0f3e40e40ec8edd02ba111c955816d0e22030406680fd028a0354237938f298649d433b8651286101fe8f78013012e00d404c86170c6a090c08f87a30f361e7c46a87d71dba01fc460816d03b209841278369039e44ac30683bc849f03f44bb407f882214fc03f406b827e01ac057862f049e111a057c03525fe1e7c4178edd0f3620740a6850f001e0dac20c80fd08ea0354120853f094a00449ab8571206501ae01a92ff0f3e3b740a68097007e107c03090d7015e01ac2ac81ad257600aa057d403015d093e25f8225829a1314a2888c10f3605b440e8887271a4a2429341d9903a40e41f884bf2b8503de0b7800f0a1e46041e984190f9203dca74417788e640ec20c413fa7560a82090c2410d81038629a80c100a31314287816b03360deca6d40138876003e009800f015a0384026809902ee04fc1a8824e8027004c090800f015a03840268099044a07642e594cb0a7203ac0288aeb20b63d9a070c0e1027e093c91384c504d200eca608165239a024ca6585b520ad09a626285cb01c204fc0da824f801e0a0209fc00f024235da070c00f02ee04fc0708280827f003c090828100a204fc70342259af234d44af8d8283b317f4289895f0b8d0386007812101c104fe6bb8f4b25a22baa028c00f00263d02007c13f001e076402880dba39a532c21185bb08b1014609f81210026172c056805101b2036c10c840080a3041c287805101fa18144034219808630d415f88e90a8e0892028c50f098a041c09f80430242004c2e580ad1992014407e84751b521ff4a09855510462904530883f08a642bc0fcc6ed1f790766007813f0b9602b40ec800f03f204fc2e580ad043203641278510843304fc00781f90242172c262824f05d6143c07e81070432003a127c043186a0afc37f88e90cbe46a20fcc13f0b9602b41d281d981b206d660794cb0cfa05a6049810b8c9205a206dc0d91b59014609d82be801f04fc04c80130b9602b400781d904d20ae408580a900a20b9c07e850f073209a482d8411089a181432d89a90c2d003e09f80ad03b20b2c00780db01b20b9a06dc50f08ea036c82d84430bc2161424486f70c2e4d4422640db8026416c1a3400f815a47bc06d800e821702b40858838827f04fc0da86e9098a0a140fc8839065907e614281b50dd213140fc80130242172c083824f01fa1bfc1138d37040e244a142c1b5027e07e400981211992044c6208d3b2996108c2a387e927761a7c2d6867b1f7906d60fc813f06ae06d41a883cd05090d5e14282cb84d202b4009868a850b06d409f81f90026044c1d294cb08460d4418e84370b5a1b9c7d98035028a0a143cd933f2e020282142c81d282506d6056813f03f2004c09085cb083a4df45d18485059609a4075841d24024df41ab948f08ae13ac21b828504ea06d2165d3bb1992044c7de8ab729960fec08394a701fa5a32127c1210e8104fe0fc824f027e532c607867d05961ba4262847d08ca5894196d05b1c590b2e0fc813f299614e412780130b962bac16580eb0586416c211900f1a061a5a165d4cb0a722bac607867d098a11f4232962511ca3f3a09fc1f90242004c16586e90e7a172c20e93c70dfe04fa165c1070026093c0fc81210b96143c1658d450bfe03f43c396d912490b2e09080130b96416c39d832c849f004c0898cc903f2172c16586e9074a108c18e84372cea03ac12786978d861b9a127c013049e3faa1d2c01302423662165c013022607e42e584c505960caea658c0f112e15342a281688597143c0fc8121002636bc08380fd103107e600985cb015a0764134832b0d9200fc2a481f90dd20b9c01a80fd028a0a1448b89390d2e057416587a90f3a02841d2864d0a9619968a9840d09b21992173d05b07e107e61958013015a172c0ec82690d92152401f84c50a1e07e43fe854b050a263c29386f10df6094c2e4877305cd1bc6262814902d624e2364c0ad0d17172c15cc10701fa0ae2144d553051218e618090fe8657004c0ec85cb015a09a419545118242100682d8dba879b416cb498f8486af4d0445841f98026416c0fc9693081d0d1e1a381f8865718e43028510859722341ab92a68243520400981211e8108662ff88068243520419583cd015208641e68121059601bc0098227199204042e58107057e5944398432b84320f342009481015a036c03780130b961a2c37f832a8d1702b406d810100de004c2e5850f020e1bfc40385f906263fb2200c3cd04320484165868b0202))) (q (ReplayFast.packedGroup 6 0x9a635d8588814b03f40838113001e02946d89281029211d4784905706b63ec40ac80dd13e908760218c35194e23a2104c06100a2082471f421b8c1a168a104c00f1c8202960d290df1f7901860288061014a0a2c00780c91142397a052c06100a2003c05285d50192228473140a580c2014405282092632185c38c850f03ea0e8a104c05100c202940c041f9a71a4a4c04841c1a4864aaa0d2c475029203f40e0418180a20802052c0a501931c6410d40a5801e2284a65842308b218cc83c8e670daa1a645e488ff0d762402030c0611fba018402880a50c1e179c080850f0f9a11dc4058617029e11d4a0287910f2a451c3d99143099e060406b90870da21b6436f40a580c2029443f81070e3242141258da31f8a46740978031220a1e543dd9143125e421c1a6835f1236246417283b2814b0184028806b8a1e351408087cd1bfe025c0078e63015a041c0528807029211d43c88795228e450c41f8cff20ae133ca119087012205b43a2847f0bd24204732406180c20144064862b00d6069438c8043020e029c836845b025e092c3dd8da10a120404018892b125e44142ce8795124e450c90881a312321d141af87f0834b0144718806b80a20324315850f00d61c64a4d8043020e029c836845b025e092c3dd80fd08ea05c45388a51099e0fcc4278a6b105e15ca035c05100d606920e7cbe9121219fa0d2c0fd020e03243fc819703490706b15919f2545069623a80fd17e6143c3158399100e34cc04b84bf20ae16440d28d490e3e148c1ee878109fe292c23286ea834b11d40a480fd0a1e1b549519545109e1d2c66e406b80a2032408081070ff20694122804502020124287862b00d6070420e88e92a56043c0e741c18202143c0e084750a4654ac52583f3214501ae122862b088207640e7871f0a460f74877878308621a5427f847f00d507662c9858e839f201c48a859f0b42249c3a6892e834b0144064850f0202041c31581a5083a1154a95880711a633fc0e785910ab234ac2f641cf883a0ce49c191a90b99069601881010a1e1f348828795228606946fc81c1284612fc38f852325c506960188101220a1e3c40e90390a1e201c315920f20824d5c21885930b2209942a88887263606949c191a9125e167449341c19ca6052423a940510a24a8a0b8c6dd0daa1fc2064c00f027e032472f413f81261c6402180a720da092c0b2811fa0ae037407bc98127510326287800f1a8e0404083814908ea48f4700809720ae0324a028801100e1e443ca860d228e20fc73384cf0232148c1ee8784819305242878e4902d61b740fa89fb1c4a1ae42c4406180a20184150828b0a1e04040838925123e052423a94050a4e24843c8862907e6451c49589cd124d018600785290c2614642878101001e01843e6847280c3202c40a405180a201847dc4089ac4a1334064406180c20224b2d808901ee0184028811f024318aca2d411f801e374480a802f0bad03de044806100a21074083887f0d564ac400790250a36147c51e408980a2018404488a1001e4084211850f1372148ca2c902481c33b748a180e0811301447ee80511102368a028c061011203dc030808900a2047c0b7813f024200d49ff903b1b5a1a9c6d4413f80c20144044811f0c56048409f86e7083a00d481d8d9c827f18ac0908171083a04fa0b8c16f006a4ffc81d8dba827f115428480fd02e223aa08fc13f028a047c6b2413f827e18ac0e088eb0f361b9c20e95c51ad1070609c811e827f041c04c81632196047c6b6850f08ea03f447589f70f42148c83492a31ae502260288061001e04fc607846f038203ac07e803501123c243d88fee83830184161813f801e02bc099816f027e46d46d240afa45a02ba09fc42710f104de79292811b99049e7928dcd024304cc08fc02f2c1502be00794871ae101460308051015e03de6078423114211bc07e88eb0f3e20bca9581f8815f0144030800f181e02bc07588eb0f36204c04495c51fdd033606e9056815f018421180972cea415a03fc4c5112d0146028807f020e018403693ab015e03f4066862b0c4e36b47de81e30a3e2fc2066c8eb0f361e8c46a8045012e033420e80f7097210dc2c185910a3e022c5df95f5067a231a07bcdbb097e221c2848523100e18346e740cd91d61e848a1879f1dba051401a804507fa1154237850901aa066c060816d1b421374388407f801e4eac6d24051819a01440368061020e026403f80f71b1603f409040f7844e0404489909b0a3e437c492851b1f7901fe07e862b275601fc6d0808b812e057428f8b37177e2bda03fc1070132022c130891480a3041c04c805101fa1af2028c06100fe03f431581070a1e053406f816d28a21e8483491430f3e3b7404b8099006a11d49b48535099e129c06086cb086e049c0288a250b2246a450d407f848201fa066c061001e03f408380cd01ee04dc0ae95dd028a027c3cd811f13e504de0078faf1b9a09043b140f7801e10bc0a2809f0f3e0ebc07b879b0132047c1308a18823f10743b195c51b7d03de0078faf0412373206fd0bf013d033600780fd020e025c04c84c50a1e053406687a12286066c0b684bf20ae57744c080dd0806006c4408af11b2e014429f8a1e81bb192494640cda646365c9808fae80c301842ea406b8816208c41f84a280c301ac09f8061019a) (q (ReplayFast.packedGroup 6 0x67e28d850f1b9d06564a38453129903ce8a386dd2b1a16a2041c6110f5d01f64bc897f2dea261a035c463109a1a8202ac3732dd10146021809309665a3c28f90f300a9005600380fd002a014403e806b0106143c0ca810721be201c30d8fe48107014400a8fdc80d701f4028801501fa001c7ee814901e6437c0418c8700d622046e940f38292108ca958083190e3f92041c7c90f3a4cfc719407d8baa014600a80fd000e01440418195020e067c0d080fd21be01f4284851b1b9e404c018928120a203cc793407d80fa3f820d0c043012603f420e8c3511d254ac33e846f08fa119c23289cb0826105410e90790bca011c51d85070a1205b40d087c90f8e06b48a39039029206da0d0c19b034204bca138754835b1f2c1d794051b410656146842321be225ca1595cc8107014400a80fd000e06540838083033f143c0c040e184761e7c3d080e11229065e20e948f020a17642098317082d020e0ca90df020e03f404181451cc2184428d8806832b03f4a658c0f084614e433e846f2a5611f42329625032a143c0a480610292143c07e8e371fa6236c11d93690f361e842169039228621cc82082970345065604181451c61020e07e8e311fc2236c85e93a480fb18544034051802a03f4003807d00a24674097828b0a1e11d4076861711e61c72028c05100fb005407e800700fa0a2c287814908ea0e64076861711e6132a03ec0fd001e020c145850f029211d4076861700fa249448885270e561c7c498833312360dec0a1c91501c708ec100407d8516143c07e839908ea0524056807d02c617d48808943128e4da44f38527094e4a1a03ec28b097e111c100823b04490056071807d002a041c07e851f21be249428d8fe481c701f400a8007051a02b40a180930966147c879804300ab49ec0c58af70e464ea433b8093264a164467f851f0966015486280e30e11062e08286b105f5061630885c283031844403414380fa005408380fd000e147c86f89250a3638dc6d3814501f708ec3ab407d80fa0054393407d802a014615093ab04010056028968f00a203f4003828d015a12cc28f90f32996303c21184790dce041457b801500f61c948c787da80a301442ea407b8a3e12cc459943a80a3014407e80ad0966147c87980152996303c211867d08f21b9c0828af72496234c4f391010a01005628f93fd084200542149325246e177c46991012875014607e8007051a02b407d819f00a2132c223816f0262215c0e0851b0889014604993250b2233fcafc805100f62bdc31f807c81f700fc041844701fa215c5ed80fb028a236c3d0844522864e9207dc28d0c7e065430889de81e712fcb7140ed878e560203dc5210f6a4c22030c3cf0daa551200ad3fd0bb210a2003c061000e005403d800f01ca36c467b859b0226332401892811e12056c28f9057166e11e494f852d186a175c7f740e5801e596c2cd407b815a0184003801500f6044c992859119fe12cc664927b2b1203b419e851f2752497c02a90c10cee4314071c62718c6203c352955c80f7018400a968f000e112202ac15f289249d42744051a752056c98495370a4249d4a1390c0802b001c089806100a2003c1b28e41002a34ec08093250a3e437ca2d8fbd0bee176c28d88072876275c83d88610fdd005602880071882003c7208365022633240308af7181d001e0308007002a024c259805500f61c6428f945b01fa041c85d8437008642145ed8981056a1c1c4968577122501ee02a804310be003c2948101020e4a04239815b237e03ec1b54055801e596c21d4015800e0184028800f0c26596c6a381070062003c309965b1a8e040428f922f0f1e5714728841d147a1aac28d8e66800f0184003805500da050c38c934901c600ec83690ed254a489c04980ad096633fc99280152b12276c1a085912cea2f6c9d490c10e72138c07e80f32aa601ec0d680e5234903ce30b80ad01e605bc0c08cc309e613d452d8a5d088a1ccc3968a36830327f4502835313fd03ce079847682870154003872700c103ce22e86d7050901560908060800f001c4508180802b18a48dc936f22562d44079818522260054671400780c201440038d450c1e18ac30794050f1e1b9cae2841d1c9d001e028820100a2041c030862b000e1ac43158051020e01840a1805502c2147c59b84e708f61ed40ec8708828734fc9408df880ab10149b795c50f1e50146a480fd00a9022e5ed851b0d322992003c62b0116001c3588e2c80ab146c3068806800f025c25c8055086e164c315851f177e065c57b88572b8a1c8c3c78709218251dc8a9840304c200b41a7886f000e34da045c62b2ad2022a052c6990d010186028800f00c2044c05285691ff238f40c58c0f0846453486f8cff270611b4a2b8bc9028650ac44b418b814a01846d6810100a238f40218569001e3fe47fb8cc9020e4a0478284bf280a1e3c0c588871fd630d420e821326d619520c5c5090a46062c40340a580c211240308209014a003c60794cb0cfa11f4324810f08de14e421191cd045e489c09781131396453422c85830a464e0c2fb90791f7a0ae47fd8c4328561a640a18bc88573169483a92a2814b018410480a51b5e04040078ffb0a1e044c23a83991e0e415c67f94050f2a450c41f9423012258ac0b6847f1f7a17a484042158c1a0852142c69914e9) (ReplayFast.packedGroup 6 0x4c08f815b01fa041c003841d2776025c82b800f26fa12140168c1d021a349a016d37d08fe10745d1800f028a163410986c5242a005c016935f0ce6105c23790290302143c97f879f0f4220bc8a190690942068c2678743021a37520c0d0231602146c400415b801e38d208fc00f0196005400986130a52043428c4013897e003c00a80cb000e025c05681070026415c28f9631278e107408f818905f5047e28f90f325ce047c92f92cb259e16dca3b834e823f59948ee40cb800e005404b80cb023e532c21190570b5a116208fc00f19c217ac30386130a3244fc20c80ed829a143c07e933f26d207e40e0879b0f3e12ac254848302ea207441793570232155c075c553037d032e00380970026532c21190570b5a1b9a009c015002501f69dc854308f901aea658c0f0a8e11f200ad239000f03ac03e806b0196082400a8007051a003c0568165244e03f408380ed078e051c4f883e718c6148c4f589f702de143c79240ed801e40144e98f0e81d7001c00a807d01d6047c00780fd01da40846e8813d83b250a2076c0eb000e005403e811f097e082400780fd078e01ac06580ed1b9a00c40078dcd020e0a3448e83e70a4642bc3b282fd0a064044108816d08822cea08fc07d041201ac00a81b481d7032c00a80ea80fb001c14682090196005408f813d02b60f1c07e8107015a516c48e807d0c6d056e0078db725023c3a09ec11f041201ac04980cb002a001c14684b902b61a7433680fd020e03ac1e380fb028e27c207dcb370a3e3c4c3af876f09fe1b9c20e90dc81d7003c7e340b581fa247203ecc630eca50ea035c06b000e005406580b5127a003c3808da480d701f40658015000e03ac035407d800e02d40658015001e03ec03e813d078e060481083f91ba106060038015019602d407d807d027a0f1c007893d0302143c3808dcc830308b404f87a122861e8c40481a32a4e04040b682251b9904f60079005110236da03ec007051a02d40658015001e398c72f8d471c92143c36e810128520f1c11c814f00fa55143e4826308de16a429c87b681f7001c05a80cb04120054075893d01f6052c9e3800f013e1c043cd95c5083a36fa07dc93d001e1c046db40eb800e02d40658209002a003c7318d471c9204041e3823928b617dc68240b581d602d407d406b801e398c72f8e011c92143c03540b581d6032c1048015000e0a3400780ad02c22cdc23780b5028a04f41e3818103423ca407e816f13d6318c4f841a1800e005410480cb01d602d449e814502c21a74365809f0f462354a6584230a725694373418182c20a3454281a0827b3c3c7e2812b81fa236c01a879f1dba48ea05ac00f1c920f1c05a40eb8196082400a8007001e04ac075813d127a06048108fc50a1e514485e957c83032db40b5809f0f42450c0c083c701fa27b44f881992996108c159816d11ba2bc2112c6dd066259aa0c0d0050a1e468407e87f113ed04f67318e5f01da3922075c0070196003c00a8209025603ac49e809720ae147c25f8145027a34b47e280fd006a0f1c05087a1228606640b6943b0a021afca658c0f0a5a0ab209ec00f019600540038209025603ac0a2893d012e415c2c1809f0f462354a6584230a72468c37340eb812e415c62880fd027a146c73380eb0846195cb3a413d9cc6392411c851f051a4f82095c12b0a1e13140658209000e0a34542814902d6251c49f85230ea904ae0658015000e0a340078a85023e40140b58b6d078e24fa08fd65b0411037e0078fde819b053406f40cb8196033407d8209002a001c00780fd023e06d409b850f13a60604794411f8412032c06680fb01260054195810681f70054007813d02c6082405680fd247e038421189f281c304f40b1923f2202532c60784230cfa043c18e847d08ca141c28085230c721ca2066c0cb002a025c0669351023d033606680cb04120054003800f01fa145c07083c5025648fc1c3891501f6143c23a89250346148c3e4879d267e398c0308e6681f7408411d8e5e81c3003c00a80cb0a2e03f406684bf0412001c095923f123a0f3c07d850f124a148c6ea8e67204a00c4070930081f7408472f80fb1b99033600a8107012e032c06682088257025c066c0cd181d032e10480cb02be0054003828d015a12cc28f869d166e1bf413c8465027612cc28f827900f6482486e40cb8256082400a800f0196398c79480350509032e00780150256098407e80cb078a001c05a88db0f42450c0cc816f051104ae0658209002a001c14686db19f21b6c0ae84b92ad2025c28f90570d3a2cdc87982790e060ddc23290dd174e04ac20e852d13dd032e1048015000e003c0658e63006a08947948285a0761a9c80a42259cc6051436d8225079e4092065c0cb000e082400a82848513003c77f428581fa003ca2d85f7050a08ec47580350e021e7c76e828902de219491d842d08de3722144d65b1ae10a160078e012502596c6a340b5801e098407e8e0102de06643e487c70f7e40e487380b484c305140988e008197082400a8007001e02b407e8261079e1b6c733814502ba0a3448880cb0512042449c83291389098600a800701fa08940a2828d015a247414488f5131508960ae893e81db053c28780fd08ea03b210ec9d308e5082600a801283b31e4c3e541b782e2161a0d6c5d9086d068614687ad22a9))))) (q (q (q (ReplayFast.packedGroup 6 0x14c42988d5026e473411785f90b4d04de08680f30b8a185c289850f08ea03f40fa83d10dba02541ec8107098e112c25f8269086e037452840f3821a015c30b81370a1e0554079813da44e4a5c0b240f38c2e03f4079813d0bcd03ce1e3814f0a1e08e40798ec882ab183c30987e52c7904de2fe860b0b8e04dc2ff886710da11d40aa9037103a20b483487e100a6109c25685091db2501c65892971fce1c4c1f5847f221a0994449933d09f904362248057050204344dd8617078e053c287861302d611d407e816f0c9220e42ae840f0c0a15540ad416f93ea2a14554410d8502043408380fd226205ba086c0670502185c0a780fd021a041c1e3850f03461f2c417804302de152c8ee846f0c9209b480b416f85a24a0a0adcac3155a070c55d41378c1658f42e34057813205ac09b8513006a143c47593690f3e12b476e8057089504de30b82370c4a027c3d09143026e0a0209dc107122203f407f83ea826f143cabe4127858e0a02090c20500660ebc3e98334823f17fcb1e83c72a61043630b816b078e24fc7b5891081eb21647e4407d8fda10b403e40e589825be2041c3c70dba020a030c51500c1037e9bd89b4815f1b5400f40ada94e41e49d440519e2a3244807404992d225c424b8491093a25944b389e7122500b6157844c803f054c23a93e92309003e1ce85910679001e003800f1e9a007c07280af01be0124311858b00a2001c01680ad20ca1e3c9078f44815b0144057801f01ca001c06f8667005a0124311858b185a3cd2016c58b012610dc0218623005a23a200fc0071e96037c0248007003e039405780511e8a03d408680ad1e823cbc29f9065046a1e443c78191298e46b42c18f4f0c4e483a086c62b210a116c12585091e923cbc7a1820d08ea12bc4288c7081eb001c02880af01ca037c7a4810d042218440499085285608bc7a182690dba03d44f086271e9d043600380e50e323d02076d3fb1791037e00380df1aed039606f80ad000e03b4703401f815e007c02880e5020a30d420e89e90cfa010c049847d0426119c0d68412803f02bc20e801f07fe005c00c8415082e11642ec93b7086d007e0578051000e007c57080e50c4e18ac83c825d032e48dc0b190cb2d523d3a00fc0af00a201142a680e5020a23a420e847d0426065c20a801f139503b6003870e81cb02bc20e8459015d037e3d280af0846014406f873f015e108c06f84590bee54ac8a68509239a08bc6079227025e532c2378539000e094405680e5099e214c46a85ab1e9503960db81711ef9037e06f8007015e108c31394591e9d037e05794cb0a72108c02880071e92381c06f80e501da2dac7a584550c2223f469540ed8b5e160c07694c71e9503b6a5f887081cb108c01f80e51956469c30888fc81bf02bc45080de81cb00fc109962481c303fc6c340df800e3d02065c6d51c2d02b600380511e9101f636a821a80a3003c0038f4d00fa024c4488007015a0a040908050812f233c03d84ff19c6119492f407d801e001c7a680cb00fa037c05793c70a3e516c86f841d0ee2038408284b30a3e43cc04b8af70e46233c59b807b02ba338a070c049043d037e0038d768197001c05680cb015e532c2118c0f114219f4ad88479294e12cc28f95890dce1de408294311e9e037c392918f04ba2b8446f40df89e21fda065c097097202bc2118c0f0a3e1b9c879810515ed02be003828080fb001c70340138026059a012c01f004a2af200ac6230b1613bc27a8437031a4622009c6230b161dec1c885c0800f004c003801500fa032c070810701fa037c057816504ae086404980ad00860bec00791df026e143c4e98c951ae23c2478b8d17072e20043c78f2d261657ba057c013002a032c07080df0126001c056804323be04ec17d80ae81c3032c03e8013000e038495b816481c3032c003934b012601f409780150026057c07280e1239a12cc4a4945a81c3003c2f584730c2e03f40b780c5078e06643e487b32c9615941b540cb80fa00540098007015a058c0b087050196041c07e80df09664f1c92f958907ea229c21b818b25cd037e0078473250214a2065c01300fa058cb2d8013002a003c3098549006a05da03ed19d00f902be259851f2b12077421b407d801e005406f801304c2032c03e80e113a602ba070c00f024d037e0098015001e098406580df015a108c13080fd01c227ca06fc00f043a1462065c6c70196001ca6584230d3a16e437340cb802a004c007861304c203f401a81770a9248fa03ec00f1c02274c72f4015800e02b400a806b80861e942c58059012610dc3118bcf096600b49d488e908662d72016c46700f900560038013002a058c865806b020e00b415180df01961dc206fc6230b1601f423287df139501ae02c858b00d6108c47089ca819722a42c5843709d62512016d0df00b1005600380590c46516a009c0070026010c9758015001e00b406580fd1b4a037c00794051f8e03ae287847502921e443ca91470f66450c26780d706be421a065c02d000e004c02192eb002a025c9a588390196532c8e6806b0b6a272a065c00f19c2146430b859b083203f40a484750a1e0f1c0fc81c103465514241848102ea1f1c3e586d120722074417904126ae129413380ea805b49ec009c013002a032c0ad802d01be22040078ce101da36fa016c0150196) (q (ReplayFast.packedGroup 6 0x53c1f9816f054204bc00186170012057403a81b50b32138423780fd006a064c0d4923b21421e84050822f09b204520d4c15d0995064e07e818d806a01d423781b501ce0204050879f1dba48ec265414f8542239c150816f025e00240c6807508f206d42cc867d09ae02540a78436831b239c29c81b501ce020422485d50876161493c416f8542000c30b816f00123444100416f8542000c30b816f040206d402c9227067e05640c6416f8006185ca1582008103190c22440718cfa2b4a01ec5c902de2d1201dc75322a6025423c833d07e61aa434d4003854200ec1a281b500ea039c03883a32a4a00f404081ad078e064c00181b90402052c0e282310eb211e404a85091902055412f8595231e06a40ef42318d0617ac30c8505036e04f20e2c075036a039c0e2830905ee0f84084825f01fa285a0e2c03d2a4a02540738753067a0fcc0d4825f03bd06e602d81c5299a107c08d4193874606d4a92807509b2051e9738c80827b545c1f64081807a06d407380750326489c26e9525012a2082038c071068a02040a3816b036a039c1a28197111102060da8345027901c60da80e7045e4214029c053040100ee1a281af00760a8400481b500ea039c02d8059021e391c823825b21d642148b0814702d60d5201dc2a1036a01d40738071254a489c01d84e120da02041a281af00ea391c0da87e30676519c2994071836a039c0388345035e09641a281af049d053e26c9214828f052c0a7855a80e30d145d9823106c900e616d8147007208c410280f900e2035c0dc90a1001a5262038c0f90faa1f5c85087972c96002c0384271897e05f404a8159253610da003c00704e10cc60038c78865b001c63a432b800e31ea194c0071ab50c5e0038d5c82f3001c0bc42fd800e3afa17dc0071d650bae0038e8485cf001c6a842e5800e31a2168c0071ce90b2e0038e68858f001c74f42c3800e355215cc0071d190ad60038d588567001c6a942af800e2fe2152c0071d150a460038d4c8513001c6a54285800e3a2213cc0071cf509de0038ddc84db001c76b4267800e3aa2131c00706c109860038e7884a3001c7504243800e3ab2120c0071cfd08de0038eaa845b001c6a74225800e39da10ec0071d21086e0038ed48433001c7534209800e357a093c00717e90476103860505490026003800880eb06d402d8095007e082403a8127244e4ea484291112856072c015811d02c9049e104828b04120864100803508ea049a10cd363036907e61b280e30c1d06b60d681b480eb00fc03a83fc810f00fc99a867115fe021a03ac1f9036a05f400381b501ce082410c81f90012016403a8c1b04ba107c01f805b012a02ec10d813102c62a3c546848f091a27b4b018a9480eb016c913926d00e9086e07789352225086695981b4841300fc9c781b501ce016c10482190e5618fc5ed81f5017206d4073872b07ce0b3c5d58b990436125c5ce421b836a039c39583e7012a13d42598bb10d7619dc8fb8708843308240da844503f200fca45938f01ce02540be84b30a424b2c21b84e309ca14b437a854f043203bc0b091b9269d086602d80950056072c8e681608413082422286fd1a8508260da80e70e5607d434c820883eb10ac02c81f4841300fc3958bdb036a039c395863f13bd07e688e81b483eb186c30685c4826304c409c85fc826304c409c85f483bb143c07e8039038711d440141c1878e058449f41bf8af204620dbc1870f3620743d1887b11aa00d40a88243011a1614b41843f0aaa305c2fc96ad28fe486448785d30d5a118429d853d075a466a0dac007087906b6073844880af4c043d0914300ad068605d827b2636503447890da832f001c02c8008831b001c02d91112566080c004418b94e21cb453740f3847603ca0c4c0071d3906066d080070b9600248b88177800e3a920bac22f0a6208ec842855a82b7056c21b416f8df20f9a0add1f5028613fa07ac597051a131438683e726f632a407a41558cb212f40a191ff09fd050e25e96c4827719742ca89ca826f34d4a818e0c81e7027c81a936080a708dc2244019a6fa121420e828d00da084c00b8487167a00645d18631156e0a449af402d848214fc1ae80a0801310f4002c28b00a6012c029802d026e00140798009005e4c043cf83af20a210640ce85e0826f17f41d3860e800b019c029802d0502143c0a6813701fa001209bc0e70bce0674294402d805a04ec00496a501e500b6016828d00da019ca8b81430bfa03f423a814902aa4c3c91b8277026d050e073814305410556073810700ce05ac4fa810f02fa4c3c8cb966a82870a0407e814d0a1e019c002d3010f42450c0024137826e149c54995ab11864efa09bc0950416545c7f38cb1090a2a4c394402d826e03cc004802d0277184c504840e8013039c004402d805e4c043cf92fd005904de86580e7026e17f430180fd0bea143c23a8031100504de073813707d6114423a80fd006a143c4014137826e143c98081010f42450c9314137855e3b62079c7eb0c15015e287904280a70a2c22480f300ae014c083828101fa175409b88f30502143c15084cb08ea2a0c1144137858a2cd4086814280af014c02b834b040104361bd94fb02c5015e02b80f3807e064a02bc281029a026409d954b02c5014e30b8057021a03cc2cd83650a26171428786dd0b0a) (ReplayFast.packedGroup 6 0x1f1412b96e528564244a2a87550169095e0ee8d8884ab35dc0078001051a024c021824f083a4a6412a804720fa43ac08192b30a3e055418382f302761d4212ac0931b4a35dc007841d1b3a1814007843f0aaa45ec412887b1b4616142e987130a3e055409d807a83bb0a340d78003089e0772127c64f1aee115c00741dd9b4235dc127919d02b207746b1424f800606bc123c28d296908e610682111e61036610682111f1d006611a84c501b208e400c82c28473131400494dd04a103662628009046a091c12782c315b2036411c424f84a2131441c424785ce20e41214235846a01bc2628009048e2b6400c82b9041a08e200cc0190011091e0198277005e0904980879f075e3b74b36886e846b01bc019828d042209dc2628009047208d4120423995b210749024235a8364c020dbd0df0411061e21f82d4824f061c3d187d712d60a4446a82af024e06dc82682c30a7210745d44231883a07e6259815b02aa04ec0fc4213896643cc59b8465253d07e6889807b06021ca20efcce31275073e19183670691071609c863c810302040fc41bd87620dd41d940e180de040407041b9801e142a000c1bd00020c5a0a0c00f0b2e115c00781c52402089c316814105ce0a441048699040e0f3c4b8831512c105060e2876b001e358c0019201278e01ac0dc81fb0282089c6a38d3f01ca50220a0c4ad0281071600784570a4636bc6e983cf0d3226ac18a89c08287025421885e90286141a0dec033065106e6a388884835b146c5ce41ab877e20120d4c3e70ffd064e13a8d98831302549b384e2823f025423d847900e2482c08f8536830316cc92f417584761e740c880a126c204bc979416f860a018c08141698306546208ac2ab049604520a7c4bf02fa216a0a3c72b0daa183434c869f039d035606a854d01d90506284936881631ca40c180b0827f3604b578dce82372f4c112411180462d2c1f1822b06320e04926408b8ea6084a03ac41d00ce011408d8ba88073022c7de401f80de041a001c11100b2002400184d90ac9000e014811100b2002403a847b08f211bc8ef800302220a02001c01f000600e422440758222016400480330086024c9d4807507fa15042a384252a2e278c80184370b6a4212095d5172cc904460218033014e09c408893a9210a010c0538029068a024c09585b1086e135c0b2412b8086029c08893a900520d1422d84dd02c9047e01181ab020504460148345012642142da84370b76116c02180a709a6059401980db808609c405340298086530430b80db005232dc7e440298066185c054804323be0e4c113872b014e00a41f38111022b516c0b241118e5600cc0568093041642142d885bd0b7610dc8458453135a5a042614109a8e60d0c1dd80be81630f048b3407f933619d40a0406b83023732019c06b04ce477c01940418a5e0a22019d085036a00cc130842304aa0a940da803304aa095c58b93bb04ae0f9c9bd899d05b60b1a019c255054a095c163818900660814116403384aa095c0da8261045a0f1c11389610c0a0f9c31680b0801b06d4000c261008206bc03f82350002042401982050222413443583af0fa606f40069144822314e4845407f80820134262807f0b9604541738cc91062044208ac5cb009a13142cb813e821301fc116404184c2013403f8041021217fc130804d00fe14ba084c4c5022a172c0368109250a044208ac80b1349010602684c50b2e172c0208115027e0ae208ac7190311044615f824282130b9c38c8290808301fc1168261009a0b1c108804081b3081c148404d8132013406c817680ff02640888109009a06d48e682470b2e01fa088c1b50846172c2cb80b2821301bc08481b5084613144f4908b0cfa165c2e58168821303640c040018002107421182c3043a08d429f81212d95021628784f6808308e408f4001800245ec4138799008214e404281b5299631c411640858422422c0da8423045901062aa85850bfe000465d917b104a1e2440f81910afa0a3c82640018aaa17fc023804f00820a94000800d040e14fc3ec87aa808301040da822d239a532c21181d1010903b6076867f11fe114c48140d58f6e2ea40848453120603545ec410992122f545f486bb2705035633c867e819b529ca3b925e810f18cc857401f86d232f490a92e8801f0a840da809500ea05bc043859901aa007c26c800e803f0a2c02c81ad028a04543d091430f3e3b7401a80750c92035408881b5007e11bc04a805b0baa08ec07e850f0a6a2b1406681a3003e0304061816d074205e401591670f864ab43fa81af0cc103560d6805900ea11bc08480d5013204c40da805900ea11bc02d80fd006a04543cf8edd247611dc235823b0a1e49a40664115813e4cfc0ba41098c3204ac30e40d5836a166404a8af700e9021e0b78145021205bc0a38087022a0a8403a846f036a03f401a814f0f3e3b7406a80c11a11053e01a8643014104260b78145087606d407e8115029e1a4418482f7027a04240c6c55513f1053e1508087001201d408a941d0591051e0d682a0810f0a840b78099026203f40c682a1028e239c0da80e702de045407e803f013204c402d92010236021c9fc959b13e6554c8294147854206d40b78115001200fc04c8131012a016c20f81931312252c22382a100ea06d42cc85550bd6051a08ac2a100ea))) (q (ReplayFast.packedGroup 6 0x1e84834879f1dba21ecb0a853b01e619a43658d6300e60d1400780b5030201aa05acd77012625642c280c68107024c6bb89590bfe16140398345001e020c3d1879f0f42235447c887b1dba41a42d385a5041e1b2c334853b016a01ac063c6cf006a0534287853508ea03f426482cd018e2b1421382dd0d0e2e4a05ac51f2b59020e46d809280e701cc6bb8093001e147c29180f500d501ce6bb8093001e01cc03594510f461e6c46a881d01064134b1e8539056605cc5d4841d1b66061c90c8d6308fe3f9a041cd7700d651443d1880911aa57cc049802d002600046db86110106085c1e386dd06e2563c6cb81ff05ae14e40f240a59aee516c00740739aee051401680130002097c0398161126d01ce0498d77001e00b40398317024e0aca050c2f506020c1463b8af48127004c6d1408f8a361ad2039c51f28b605f465896e71832459a020c0bd0c5609ec22d9167292e13d4499403d8d460d0a01bd0bb007900b600982a1045a02540168da1217600dc01ed45b0a3e18ac0fc403785422bbc116402d854208b40ab802d04f6459ca06862b017a116c27780a9292e16442b0402d800234e401e8d89006e004c6d1802d1b4900f60008d391aee05342878da5098a0a840098da30bf200f43198da70daa1a64020831b1b4e1a64150801301a901060098da30daa08bc12295db1b3621b41e59542807b004c6d18da50bf2131411682a1017a025401e82451b361b74134948f1b3a158c2aa8be6807b004c6d18da50bf2143c11680bd180e3014160803d25660f5c039403d845a0b046038c050026368c6d3831b0daa1a645ea8be9158e06ec95980728027004c6c480011a7208b46028c070082320401e92e7259500f66bb800f0126010428f90611b3636641e382d90296369c1f3808f0d3200f2020cd770126366c0a580a11b4e0f2c052804107ce0b644bc40a59aee003c1248140814335dc007822d02f601ac04980010a46335c05082d91ac612b40d540939aee003c12980930c5a1beca674093845a02946bb800f0a3e12cc640870509c643cc04940a584a635dc007822d02f601ac0208d99072e369a050c17d157e32c2020cd77001e18c41468041012a05ec83080bd0416148c16092b306362bbc2b1806d087247742a591c52a020c2c6118c1f2c72304a020d2330082082418b8d77001e18c456c80450ffa041c07e82c30c024252020cd77056a143c00786310a461c5c0ee854b008a01043fe810701fa297c2b38a60807b0c6c5a34013802632dc1504013800234e411680130b960a840d7803d1b3218c405e92b302d22bbc2b1806d0142587c6ce8c071b4e155434c830b0c022f94841946e81430a8401e8d99017a004c3188aef035202841268d9a8143172c2b18da71b3a180490d403d807a004c6d081531aee08cc12386b2811f35dc6cc80b50281004e6bb80131b3200dc01e81a903260acc15a8209062e09345b886cb10aa1454a8d92391ac5004e01b803d054206bc1468233002601ac6ea808f014a02843d188f92a5235da052c14d1aed00f611682a1007a18b429286f92dd60254052843723d212d425b8c052515029621884e301273014973403d835e08f41138d99054235dc01e8093046603dc10380a4848f1e8c47c80b5023903de6bb8d990b6202d40a0839d0271029607e8107140d00f611e8d99054208b40bd80f7035e089c0d48001014a00f412380e500022b446a44247847a06bc1138d990466081c56a403d9aee00042e487051a7a0b649bd803c847b584c150419383260a820d4c1a90541077620e8454835308b4049834502f606a483081692c26148c1d9806b29f62e346b187a120d20be46d341a9812600dc6bb823d0296366405087a311f20f1c08e81939b4a05ee3be80128283369c05285b1028232041164141814a35dc2d892370282114c009806b0a2a26bca2a8946814b029422d40f78c3618146ea40b5879e369a052cd7700263664000851f00d602946a4861b0d320f3c0ab80b501ed055e0a48d7681ef2eaca2a8ac6814b004c28f806b1aee36640a68da7079e186c05240b5862a45ba052ca7f22dd005635d90668027188c6cc90df054602d4311858b002600542e04013800248e486f8d990c46162c36580f7014a32040098015812a162c3118771002a34ac4428b6a814b082430d80a481ef48e4049813921be366431180f70412186c4a640f781ee48e4049813921be188c2c58bcf07120d640bd85bf02ae0fa417792ae82af48e409c86230b162f3c6cc95c906c6089c0c9815682f70a8c311877b04a6089c38540f79aee48e4049813921be06a205ac29f041102a604a84368127000469c404b876605ec1dc9166800300040018da2800300046cc8093009608b2049c00100da010c11680931aee003c14380a9017a02d4315827b114a116c90b9497131a204420140b59aee003c05487190086029c2cb8093016a116c26e84d301ee10da05acd77001e093c05490bb01260a1c2cb845303f102a61168d77001e041c0218287000236a407e851f28b600e43e281fb1b6215544944001800202a412b40019aee003c12a81dd016a091cb72816501b6437c0004247848e07760ee825884ab077412a8259a856362212ac0b51aee0a343aa94b707ce421412d8d77020e078c07e8a370d32036c10440b59aee003c146810704aa) (q (ReplayFast.packedGroup 6 0xecc1bd810700c22454497891d03de24aa030c1010001017e135800c80970064006805504fe009c9b18001029e48e401084bf02fa02a46fb85dd028603bc684812d004a06f41d9815906f6012c08392b32226192c34f8bb101c2245202ed2b322250156006817d22cd012e7a5803f9dbe381a013c00d004e003401f9297097e079c0be804b017e224c031842521ba27a2025c021247200fc025822f0156056430b81d70ba9012e0068265007e4a5c00092390042012c2e381850a25012e010923901fa012c22486110ba9012e0068019097e00fc6fb8cb10a4e10dc2ee95ab04fa09fc94b817d020e342c0f390f5056e28845218271084a04a4242806922da0df402a818e807f003401f9239004205f48b383650bfa183c13280e3001e1844108912522d500fe00684bf03ce48e4010817d0132459c13f8081007e4acca7d8885166a444c212865912f60dec8b0403f80de00ce0078280804b0dfc8f84021801a00cc010800502fa2292010c00d003205f48b3827b004a018c00b84bf21ea008415b816903ee036c684812d00ce011c073800101521a8c04383b30bd21ca41bf837506f211fc88990dd020e192c09d91dd08061a7cb39832f176207fc070803f005e01dc3c7881d1fa64e9c92c8f7e807f394c71387fb1ccd00ce0068027a9f62cd4091800d1a1205740be84bf009604b2012d4fd0019007600c86590275006604a800c802308ec56f400d812609840088001036a003438a401181f2006403781b5020e021400890a10f661e5442081bf2275004628780f9029211d432087cb2846421c1d0803128da08a429a929d01ae004400580c30f2e1e54075830d02f220fc3e184070232205c34285790ada320c0f582ec803303e40a484750dda210442487b30ddd003600e81b5003200343138285000217dc08380ff0a1a201a00ec1b500320034315801d0c4e3ef431181a505f500760a48019000203e400c8001036a00343118627003a086c0ec8c86803b00640da800d0c4e08dc8d08061190e09dc23787c92752451c0c8806a80330984082801d036a18c4311862d004a00cc03e8423181e532c2d6923702c6006417281130fd10066237803304ee4cfc3d187a111f241a4900803304ee006420293f9004e102413640278a2a0f3ca9f82d101060b2a00ec01d036a148c8a64025825e0534047401d836a108c0448c0f294e01f408794cb1202009c44b801d0049009eb6f8284803b071c00e402581fa06d4211831d181e00fc048807d2996043c22b8025086e160c33e847d08d2240444b8645011214e42fb843500ba017c013809704ee4734064942b28aa05c406f4097820a17dc04c887302d6058c117944f061605fc19b4027a44e09dc439822f03b62b2c4f94025804e433c0124089836a303ca65867d0a7211bc01f8423020a17dc03e82eb06560cb4198821b012214540878897294e11f404480fd0d3206bc22f82fd023203b43798841108e1b3436986d9178a1ecc3c4855301ae0c3c2c0409380fa05da048c12f02a6023e9138276811b013c10f40838466047203ec083036a01f4211810704c2000408081b50a3e12cc879945b21be24944538105019a2bdc49684971241020e0da965b001901f69e381b4809b516c28f84b31176025a01ac50f038500360068267006a013413b4035801a00d40bb407b805e00b201ac00104ce06d428f84b321e600d403e807b005e00b4128407b85d609044cc8bd304f20894318857a806b00d4146806d04ce06d4000807d062601ea03ec6a7036901ee4ac85f90b0a147c25990f304820874080814511d61e8c35b879e806b06d42cb84b30a3e000401782670166107401a8241048604040ba8d22806b00bc5cd8279005b540c8e19050801b00d403d82250002098c0068277005a01141338597011a131437f81070ffa03fc23a8241009e20a42aa84a711ae3404526407b898a0024133802d0bf214ba035c53900f900d60068277005a2564133402d8432003413b8267000208d44cc9503103e209c3ce87b30f324c0413c811b005e054c07f8c7103fe4942006c267001a00cc10c4013a1d64ce483e4001800234e40168093073e004c01a80931aee003c01690df033e01ac6d68dcf0c220f3c34c807b027e0c5443e407ba8c2116a035cd77001e004c01a90df033e01ac0498001029a01ec30880f5011e0654041810d12fd020e0478d77001e114c041408f812635dc0a6807b0026003c01a90df00d603d4000897b021a2502041c07b002635dc007803521be024c308814d01ea01ac0008983021a253203dcd77001e004c01a90df033e024c01680af1f7901ae0098035012635dc007802d05ce0ad48d081b6802700d46bb800f00d6033400993c70412023ca2d4013806a35dc007851f1902004c65281dc802700d46bb800f1902164404a806b019a12cc28f8013014a041446780a109fe01ec10990dd03be041c039c51f24be0e441a7406b9aee1f140074035805a024c0358db10bf216141738d77001e00d40a2962f172a03f44398d8b0f361e7c29c8075103a3b743db8da908de499c8bd406b80e6020c6bb800f01260c5c07e803511b605143cf87a11dba20bc8a193a51baa02446b180c50dc614d4237806b0dfa497a048cd77001e148c7f386db08fe024403540839aee024c2ff80830272027c3d188f9041e) (ReplayFast.packedGroup 6 0xe540b682d720861f243e587b3075e002c069402d801a0064003877d001200ec30b80e7084a0004002804101fe0144048828d00da0eac259870509c614241268099004204c408392cb005a32042c6802f08062f6c55b85ad090a0a5420d8a5b018254ecad5902905fe02fc15e80f102da0f1452e9157024a06c41de872f0315014600c800d000e1df40048091051a01b41d580e7002e019c6dc404180320034003877d01ce000407f800901220a3403683ab096600ec30b870509c614240028099004204c4105805126f21e848a1819b02da015c02094730212224c00b8db880af003400280e700020264010813126f21e7c1d7800b801643e2028c019001a001c3be80090076185c12680e7020e0244146806d07564b2c01680010752142c1068699140e420c511404180320034003877d01ce000407f800901220a3403683ab096600ec30b870509c61424126800501320084098802f26f21e7c3d08edd2286034c0d182d7285900ee00c800d01ce041c01680070efa0244004828d00da0eac64084b3000a02640108001068a187c310816109d203fc2db89ec806f003400c939d185e4cc444284f9014500b600c800d000e1df4004828d00da039c89891dd081a152c8a9824900ce04ac26a82e0800f021c140802d001a021c00380050132067421d402d810e0104223800d01ce00040808087000a001c13d802f005a04cc04d87a12286224c0b680570336066428483c500760e0c31480970e3e00dc9998edb193e0e3a01dc00d0032001400380e7000200bc016813301361e848a1810104f6224c0b6819b0a12021c3d188d5008204f4146806d0132008401d805109664c9457b808d0e4613942c8801b052a127a046c01909664c9457b8583118d014604380070c5e001201dc00d000a04cc00380e7000200bc04d87a1228604040cc83c50336142413d879f075e1e6c81b87a311aa0a34043806d008a00ec8a987b710de45a42a2800b03fe400c08b842d118e4ad4117946a8083003400280e7000200840464037801a00140738b5f000100b601080870995001e00380890ba9001e2ea800d01ce00b413d862b22ce516c003402d801a00b40738001000a00bc020879b0f3e20741d78051026600dc02b94af10dd0106006802d01ce0004002802f008250fc0284037801a00640738001006e024a04ac0190a3e12cc0ad4051801a039c0008f7b2a063d9a020c8270f323d2c006801901ce0004002802f0042414401b8050805b003401084771e2a039c0008005005e010476c802d1e51024e1f29020800b00140498003010f021c03b4093812638cc002961300c5024e049800528b6006400280930a3e18cc9e3862b0b2e08c2049c09300c60012049c005004226942cb8086800b028400287e70402024c01089a481270e8c0068095087628240494095801a4d2430b85d50bee039c314940d088a4fcc2588280812742141559331088d00160508201001a029404980050c2d024e38c80a50baa02ac1d1800d012a10ec04983c5001a4cc40108169068a426407380010bf214fc1069085054e2c8c908874e812717e400680bd2566024c146806d088a0f5c4d840ab801a02942ea802102d20d1405e8093051a01b4959830b0e561b5c140843b09960e8c09a83cb141217ec11f8447266202ac5d68aaf0e1a137c0d640ab85520c9c1db89b6814b175400680212162005c05e8093051a01b413d9469014a185c32981a1140208bc22280e700020a0426583a3214a0b6c3dc88092bc5029600680e704965342050c003040100169a48004813f003415893308123024400640978e36164c2f84095887628242234093801a04f45048c990bd5024609e8a090bd5023e048808f142615d4533409194da28542b58a68811f159c2b78a1081132bbc006408780320034577803681075b9400680db24a501f602a816280ef0184023c00d008e01540318001000e459c05c801720da029c0b2811501fe50ac083803100fa01dc77980351f6d01f67718031006a3e2203bc001040a4a0a023c00d00aa018c000800722ce02e400b906d014e059408a80ff2856011c76c8f2f00623d247a08229040a45da003c00101fe018c8ce800d0306041c0008063256601540b28345285600a44d28aef210a0e441c5838700ee116c113807d27521ce4889881b015a19c48c6872b21be1d8435282f30506001c0418211141e02162458a0c8107000423a8ff91fee3fac4188f92800f294c5058a4d144e08440f485d1000d01f600c800d08b64acc86e807d09f6233c06e80a880fb0034322810509fe12ec23e8673065e1dfc93780bb0c6d01de006805502ca018c842838707222bbc4d28345005250ac08392b30a4613d427780a900ee192406e80bb0ac2080c8d480b72116114c2f94077a10a27a49d484531a1e02b43e0806b9256247414e8912807b00f41ca406380ee01ac07f806280ef0184083406b80aa0b12034c2111c11017e02a805f00c70184000405f81fe01bc083805f0132058c770806300d23d542d7875680d3003405e8aef1eca01047bb85630319018e02f8ee11db200bc910822880c345c4006405f80aa00348b88ee10132058c3634055804a012e010954b0019009e5a482731c650096006802700aa017c025827f26c6053c01084bf02fa02a42ee814301de34240968025037a)))) (q (q (ReplayFast.packedGroup 6 0x2c4424d87fa8077001401380610002005420e80111c1a3824113800b002600ec9fc8e150c0a1c8201dc019186230cc5ae4027800a005403080010022382470282270016384c30882e300c20004008841d1c1a20c470a804f00260fcc22986271c2e41e434c821509362c4200ac0610002004400a80431c0d00560028061000200440098015044e07448428e06802b003422b8459002a019c0098065102200ec1fe867d0a9600fc013864f0105009e03080010022009a01dc3fd001a115c009867d08b259cc05484d100ed0056006801307fa19f422b845901720054b3984ef01510056006845907fa0054009907d2d1602e433e845700c20004008854b007600fc013cc33004d00fe00c876d09b619fa01dc019210a46740e5897c804f0034009854b185e04140308001002238340108e1316122c0c2aa8e150ea6189c0658e10802b00340028019017243ac009867d020a01840008011039a015c11381d103a6493c11581d50a8a4214191846924fa198c00a839b0d46073c7054011811200ec00985390022152c2d79103101a00fc3cf40119e96004401d8a490f3e0ebc2d780130a7208448558027007f048479a4011802200ec01f8041801a0114a8b841d273a278c045403f8b5e20347a24011802614e401d80110b5e20340138f68807b006400680050026115c1f990790b2e2bbc02684b309ca041c01f8072807700147a0402b8d321a22013c00d083a4e7401780130a72184404e87a3120a235413294c71126160c27c80a880430014034401b891e2c4a009c00d000a004c00d8ba908a60084577802b008a1edc01d94cb164a015c8498b250f6e009c16984950ace548201dc321212e023200dc00d000a00eca65822700422bbc015801b000100ee00680052996089c0108aef0056004c22983fb0076529c5de403b800a114c113802b0ee62ef200dc107003500ae006959d0ac6019483e4013800a0084a65800108ae1074009868d039a00ec0158049000a33ac67b8cb9106233d2015c00d000a00ec22b94cb00260734010845b083a07ec2fb8001008233ac67b80e9005500ee00680052996004c0e6868f0d1a0c1c181845b0042011401e872b0c6e040c0318111007500f6002800d08ae532c00981cd0d1a0c24349802108b610740fd8001007a3ef46758cf70c5a155467a858522ea099483e924d27b60b4a01ec005001a115ca658013039a1a34010845b083a07ec000821112d900ae349803d0aaa2c642488b1480270034002802108b6004ca658457083a18b403d802b008201fc1c2804503f60004108896d1656015c02f836702224cdc2de825307661d6a020c00d000a18b40fd8001044e08444b68321294e41ec068402b800a008422b841d08b6004c316807b1f7a0104015407b803200340aa80b08083006400680050026115c010845b083a07ec08287b7023e18b41c2804529960104046826f00c607242de806511c60ed40884063801a00140434041800a008422d801300fe18b41c2804529962cac02b805f06ce044499b803b8b7a238a015c0130006115c20e8021299600ec015403d8afe540a01dc0050002039410680d91f2e01ec005402b800a532c113866f0001009e00692b321b9005e00b8a0e804712642498b0a802f02145054013801a001422b94cb0026008422d86370046005c02183f521d602e40818c1b04ba4b0c1a787750ed2009c190803c804f0ecc01d4023800a008403f84572996004c22d8637083a100c86e802304b64214013802b05e20ecc44d803b800a009c12d800106421dd43b482bb16c900aea75889a804700640068005004201fc22b841d080643740098023017241f408181f305e600aca75927d014e0102011c00d000a0084009845b0c6e532c000806500760bc41ed828322ce008c0318c1b04ba00f4174969a80c700142278076807b0064a76803c8077001403f845b0c6e0414a75830b004600341da80908047001400c8b770cf2042a009c005001a008422d8637020a01143db8063004601fc01d94eb011a023c009806506320c2c1c0838d0123551c3bf83c322cd004e00680190025023e13784690db6033a046c00d000a078492681a7020500ee006800505e60b7c92681028047003400280630f6e011422b802108b610740fd8105004601fc01d80a704be021eb778319020500ee006803b062243aa03fc00d000a05ba01dc00d00320c2c03296e703fa49f499c4023801a001403187b7008a008422b841d2996000417a82f321ba040c011924d0bc60c7c01d4063800a1edc22b841d2996493c84b90dd00ae424ca658001007703fc01d405f800a003402b80210205015e006806503da41f2024c21100910146006800511c601fc1da94248083097460d889a807724b4492849112450086010802d8a3e01da010d4cb00421edc9d4810700c600640028025166e497c44881610dfa51dc1c88c1b069d008600c807703662082005c0050471001e12e80058016001cb09800b00be001200dc0ff011d002e00d800b0501006e0068019000e1df4004843b1412039c0838091051a01b41d592cb19020ff41fd801b156e16b483c8295176a18047e9400b803200340738001000a001c3be80ff0012082c010805102120244146806d075612cc01d86170e0a138c284824d013204c40178425005a0fdca88809f110a) (q (ReplayFast.packedGroup 5 0x40401587fb011a009c291854b003900be03b80130032000c044851f001a02ac1104019811200bc001919d00ee057c00c402f8026008c036800500ca024c00580610002040401783f721be010428f81070071010600980050046002c0308001020201a40448015009e023410a80270a9a146c34c907900c6051c04880ec805f002c030800100460404009952b011a41e434c81071489008e030810700c2000400581010026008c84f8089123e24b40f883f3125224842b68497100d008e0308001001604041088912803b02ac00e918e800b002c030800124b20184000800b2d4a001402080f9028a0134108806d0026152c2a2854d005e011c03380432006026c3d1879f11aa1904237805f0b06002c0308107000201341088005008a147c92f8039118e1bf40514005800a01340308001042201b4009820d00f601dc038800b00c2000407c80130a8e15040369003020e025c04784e30046142429288070c020232002c04d00c20004108806d0016004c3239259000a107404580850a560ab493a925f00ed013600580610002506c0264041808201d2026c8eb0015006600c804c800b001406c4039800a00e2029c00500a50036640800c80eb01d40064071803201c2056c189001902ae00c81548103001404040a9800a03ea053c00503e9029600282ce8147001485440a1800a3c4a04fc00522b9027600287488133001467c4097803247da049c01916b902460028e42811f0e24006408d800a3ef2045cc2f0019021e875800c810b4e740064083803237da03fd331001901ee00280e880e72cd40064069800a38fa033c0051fd901960028c4080c7001471e405f803210da02ec0050c75016e002828280af00141f34051800a097a024c0050891011e0028fea80870014675403f800a088a01ec05b001900b60028226804f001470d4023800a3e5a010d1670019006e05c800c802f00147204015800a38e2008c0670019002e03080010022004c29c8015083a00b422d85f7002e0084706800b1c2a4c7409b400b8032002c009802d08b6041403080010022005c6198015083a05548c784bb0a96384c010854d0c4e00f446781e31c2e19fc708850d00a1005e00c8005002601848428d0f001650ac8ce802d08b604142a585450a9a00541f9841d0002055400b84bb003a233c31381e3120e51544718f4e802f001401d8663002e0844650400b800a005400983f300c200040058227083a009c00187390076005c28f8046802f29dc3388aff002e008c00d8b0c807701740064027800a018411380010016004c00a83f3083a00447028e0d004e00ec229862d0c46385c83c8e150d32) (ReplayFast.packedGroup 4 0xf54395805900921c142cb84c50202007c497892b06da223c87d80212c6204c44888387122a0a4c14c801680431ddc3b3892d126215e42e780179226027c48b400b801600ac00280490c2e0f1c0018059009604c40b0836f00ae24fa005c6f900ae002c00186f90c2e51dc00b81b90bde0274010401780920f2400b86991755002e22d84df0df2147c0068057014a000c30b85b700a6002c31a8a8a804317bc0a880208047008c015c0050501008e00285d5000a003c024803d008200c430880150086185c015944926a2008c145402b801e00ac0078015003e41ba021c3c700f10106080800e806b026401a403f801e007c68f403d998200f2011c023099500f60028080801701540058005009217f430b861f0381002e01e80a1006a002c30b861f01fe0584488400b8016058402b8521096602a4273400b8016028401f803502ce21a4543403f80ee00e2005c00b007b001401cc00f0bf9002e00f816710d2002c00285fd0c2e03fc9c54035864a5b32017c2f305e2016a016c06f007d00ae037802c8003107c0004027807a0002011c0fd006900863ab800a803b005482a40198c9a012200bc72b014d0056108800a802713b427a80830041002e024800580c200040028023011200bc00a8019002e540c412878900ca01b400580130a72))) (q (ReplayFast.packedGroup 3 0xc00580ff003e24440398130801700040114003800a00ca000c0050002000c008801f0016188c07f8105001a012c2d685b10262245448880190cca0582000c015000200da00ac027001600cc316800b0c46006c00a8094802300140084015801613cc259803b08ca02b2008c039002a005c008800b0c4601fc04380ff003e027c48940178062002c31180050c260074207400b800a002c222805900160124140843b001e0f3c07c8609136200d4495400b8502005c0058049001e016401f8101003e0084495825305362452010c049001e00fc080801f00d624ac14b8917005e07b401640178502002c1a28029001e) (q (ReplayFast.packedGroup 2 0x140cb8023000200ac002800f0012040400f807d004a07144884001800a000c000801f01fe001c01e8914800f000c00580ff0002007c02484c5001a001c0d78051068a0e441c3837b071624bc48e891b123219ac35786610f16225437086e50e5618543998747125624c4492801300b9001e0008006801b) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38243 : (runProg 6 (evenMask 217) (s38243,get4 s38243 0) p38243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h52 h72 h74 h80 h85 h98 h102 h103 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s38243 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,Z7703,(R u1 Z3 1)⟩,⟨Z992,Z4926,Z992,Z992⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5973,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u52 Z2864 52),Z6930,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R Z188 u72 72),Z3835,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1195 u85 85),Z5083,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2172 44),Z6238,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2982 121),(R Z7074 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4658,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1388 91),(R Z5376 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u111 (R Z2430 u103 103) 111),Z6580,(R u111 (R Z2430 u103 103) 111),(R u111 (R Z2430 u103 103) 111)⟩,⟨Z3202,Z7334,Z3202,Z3202⟩⟩,⟨⟨(R u111 Z768 111),(R (R Z4808 u8 8) u72 72),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1537,Z5606,Z1537,Z1537⟩,⟨(R u52 (R Z2673 u36 36) 52),(R Z6787 u80 80),(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,⟨Z3314,(R (R Z7489 u21 21) u85 85),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3645,Z7840,(R u65 Z25 65)⟩,⟨Z1032,Z4962,Z1032,Z1032⟩,⟨Z1851,Z6026,Z1851,Z1851⟩,⟨Z2887,Z6951,Z2887,Z2887⟩⟩,⟨⟨(R Z272 u38 38),Z3886,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1224 u8 8),Z5125,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2246 44),(R Z6304 u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3100 u116 116),(R (R Z7098 u21 21) u85 85),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z648,(R (R Z4742 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1424 91),Z5403,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u111 Z2464 111),Z6626,(R u111 Z2464 111),(R u111 Z2464 111)⟩,⟨Z3246,Z7376,Z3246,Z3246⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4834 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1559 27),Z5736,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2768,(R (R Z6812 u21 21) u85 85),Z2768,Z2768⟩,⟨Z3376,Z7536,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3726,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z5016 u36 36),Z1114,Z1114⟩,⟨(R u37 Z1971 37),Z6056,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2915 57),Z6980,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z406,(R (R Z4026 u8 8) u72 72),Z406,Z406⟩,⟨(R Z1251 u72 72),Z5180,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2320 101),Z6378,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3143 121),Z7143,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z680,(R (R (R Z4758 u8 8) u36 36) u72 72),Z680,Z680⟩,⟨(R Z1498 u85 85),Z5443,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u98 Z2573 98),Z6723,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3276,(R (R (R Z7411 u21 21) u80 80) u85 85),Z3276,Z3276⟩⟩,⟨⟨Z908,(R (R (R Z4865 u8 8) u36 36) u72 72),Z908,Z908⟩,⟨(R u91 Z1597 91),(R Z5776 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2800 u102 102),Z6855,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3446,(R (R Z7580 u21 21) u85 85),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1146 u85 85),Z5037,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u57 Z2076 57),Z6113,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2944 121),Z7026,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4150 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1346,Z5333,Z1346,Z1346⟩,⟨Z2374,(R (R Z6441 u21 21) u85 85),Z2374,Z2374⟩,⟨Z3181,(R Z7301 u80 80),Z3181,Z3181⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z4788 u8 8) u72 72),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1514,Z5499,Z1514,Z1514⟩,⟨(R Z2644 u116 116),Z6765,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3295,(R Z7442 u80 80),Z3295,Z3295⟩⟩,⟨⟨Z933,(R (R Z4899 u8 8) u72 72),Z933,Z933⟩,⟨(R Z1653 u80 80),Z5854,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2839,Z6890,Z2839,Z2839⟩,⟨Z3540,(R (R Z7622 u21 21) u85 85),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3603,Z7773,(R u1 Z8 1)⟩,⟨Z1003,(R Z4942 u36 36),Z1003,Z1003⟩,⟨(R Z1786 u36 36),Z5982,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2868,(R Z6934 u80 80),Z2868,Z2868⟩⟩,⟨⟨(R Z192 u72 72),Z3861,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1199,Z5090,Z1199,Z1199⟩,⟨(R Z2220 u108 108),Z6258,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7081 u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4710,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1392 91),(R Z5380 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2435,Z6596,Z2435,Z2435⟩,⟨Z3206,Z7341,Z3206,Z3206⟩⟩,⟨⟨Z780,(R (R Z4812 u8 8) u72 72),Z780,Z780⟩,⟨Z1542,Z5633,Z1542,Z1542⟩,⟨(R Z2722 u21 21),(R (R Z6793 u21 21) u85 85),(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3326,(R (R Z7495 u21 21) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1039 u116 116),(R Z4981 u36 36),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1880 37),Z6031,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2894,(R (R Z6959 u21 21) u85 85),Z2894,Z2894⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z3978 u8 8) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1229,Z5139,Z1229,Z1229⟩,⟨(R u37 Z2281 37),(R Z6319 u80 80),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3106 57),(R (R Z7105 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z668,(R (R Z4746 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1428 91),Z5408,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2511,Z6667,Z2511,Z2511⟩,⟨Z3259,Z7395,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4847 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1566 27),Z5745,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2778 u38 38),Z6820,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3384,Z7544,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3732,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1134,Z5021,Z1134,Z1134⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6071,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2932 121),Z6990,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4042 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5313,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2351 u38 38),(R (R Z6402 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3155,Z7150,Z3155,Z3155⟩⟩,⟨⟨(R u10 Z684 10),(R (R Z4762 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1502,Z5462,Z1502,Z1502⟩,⟨Z2585,Z6730,Z2585,Z2585⟩,⟨Z3281,(R (R (R Z7417 u21 21) u80 80) u85 85),Z3281,Z3281⟩⟩,⟨⟨Z914,(R (R Z4876 u8 8) u72 72),Z914,Z914⟩,⟨Z1621,(R Z5786 u36 36),Z1621,Z1621⟩,⟨(R Z2805 u102 102),Z6862,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3470,(R (R Z7587 u21 21) u85 85),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1158,Z5043,Z1158,Z1158⟩,⟨(R u121 Z2100 121),Z6124,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2951 57),Z7054,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4210,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1357 u74 74),Z5340,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2380 u102 102),Z6450,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3187,Z7311,Z3187,Z3187⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4792 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1518,Z5504,Z1518,Z1518⟩,⟨(R u52 Z2649 52),Z6770,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3301,(R Z7459 u80 80),Z3301,Z3301⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4903 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1657 u80 80),Z5869,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2847,Z6898,Z2847,Z2847⟩,⟨Z3547,Z7652,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,Z7785,(R u1 Z15 1)⟩,⟨(R u52 Z1008 52),Z4946,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1801,Z5994,Z1801,Z1801⟩,⟨(R u52 Z2872 52),(R Z6940 u80 80),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3874,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1203,Z5095,Z1203,Z1203⟩,⟨(R u44 Z2229 44),Z6282,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7086,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z618,(R (R Z4733 u8 8) u72 72),Z618,Z618⟩,⟨(R u27 Z1398 27),Z5387,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2449,Z6607,Z2449,Z2449⟩,⟨Z3210,Z7362,Z3210,Z3210⟩⟩,⟨⟨Z787,(R (R Z4820 u8 8) u72 72),Z787,Z787⟩,⟨Z1546,Z5661,Z1546,Z1546⟩,⟨(R u101 Z2738 101),Z6798,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3352,Z7504,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3668,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1106,Z4998,Z1106,Z1106⟩,⟨(R u101 Z1901 101),(R Z6042 u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2901,(R (R Z6965 u21 21) u85 85),Z2901,Z2901⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z3994 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1236,Z5146,Z1236,Z1236⟩,⟨(R u37 Z2296 37),(R Z6346 u80 80),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3117 57),Z7112,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4750 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1447,Z5412,Z1447,Z1447⟩,⟨(R u121 Z2525 121),Z6713,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3267,(R Z7399 u80 80),Z3267,Z3267⟩⟩,⟨⟨Z894,(R (R Z4855 u8 8) u72 72),Z894,Z894⟩,⟨(R u91 Z1580 91),Z5750,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2783,Z6827,Z2783,Z2783⟩,⟨Z3412,(R (R Z7567 u21 21) u85 85),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3746,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1138,Z5027,Z1138,Z1138⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6094,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2936 121),Z7007,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z475 10),Z4078,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5321,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2356,(R (R Z6416 u21 21) u85 85),Z2356,Z2356⟩,⟨Z3168,Z7162,Z3168,Z3168⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z4766 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1506,Z5489,Z1506,Z1506⟩,⟨Z2594,Z6736,Z2594,Z2594⟩,⟨Z3285,(R Z7425 u80 80),Z3285,Z3285⟩⟩,⟨⟨Z922,(R (R Z4885 u8 8) u72 72),Z922,Z922⟩,⟨Z1628,Z5820,Z1628,Z1628⟩,⟨Z2824,Z6881,Z2824,Z2824⟩,⟨Z3489,(R (R Z7603 u21 21) u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3817,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1173,Z5052,Z1173,Z1173⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6140,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R u121 Z2974 121),Z7059,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4358,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),Z5352,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u111 Z2414 111),Z6482,(R u111 Z2414 111),(R u111 Z2414 111)⟩,⟨Z3194,Z7319,Z3194,Z3194⟩⟩,⟨⟨Z727,(R (R Z4796 u8 8) u72 72),Z727,Z727⟩,⟨Z1526,(R Z5546 u36 36),Z1526,Z1526⟩,⟨(R u52 Z2656 52),Z6777,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3306,(R Z7466 u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u91 Z971 91),Z4910,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5954,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2856 u103 103),Z6918,(R Z2856 u103 103),(R Z2856 u103 103)⟩,⟨Z3563,Z7661,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,Z7805,(R u65 Z20 65)⟩,⟨Z1021,(R Z4956 u36 36),Z1021,Z1021⟩,⟨(R Z1815 u97 97),Z6006,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u52 Z2876 52),(R (R Z6946 u21 21) u85 85),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1214,Z5115,Z1214,Z1214⟩,⟨(R u44 Z2236 44),(R (R (R Z6297 u21 21) u80 80) u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u52 (R u44 Z3069 44) 52),Z7093,(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨Z642,(R (R Z4738 u8 8) u72 72),Z642,Z642⟩,⟨(R u27 Z1402 27),Z5398,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2453 44),Z6620,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R Z3236 u47 47),Z7369,(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4825 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1551,Z5721,Z1551,Z1551⟩,⟨Z2755,(R (R Z6806 u21 21) u85 85),Z2755,Z2755⟩,⟨Z3359,Z7513,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3692,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1110,(R Z5012 u36 36),Z1110,Z1110⟩,⟨(R u37 Z1959 37),(R (R Z6050 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2908 u116 116),Z6973,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4010 u8 8) u36 36) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1245,(R Z5155 u36 36),Z1245,Z1245⟩,⟨(R u101 Z2311 101),Z6356,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3136 121),Z7122,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z4754 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1483,(R Z5421 u36 36),Z1483,Z1483⟩,⟨Z2541,(R (R Z6718 u21 21) u85 85),Z2541,Z2541⟩,⟨Z3271,(R Z7405 u80 80),Z3271,Z3271⟩⟩,⟨⟨Z904,(R (R (R Z4861 u8 8) u36 36) u72 72),Z904,Z904⟩,⟨(R u91 Z1590 91),(R Z5765 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2790,Z6848,Z2790,Z2790⟩,⟨Z3418,(R (R Z7575 u21 21) u85 85),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1142 u85 85),Z5033,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6100,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2940 121),Z7014,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z483 10),Z4107,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u10 Z1321 10),Z5325,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2365,(R (R Z6420 u21 21) u85 85),Z2365,Z2365⟩,⟨Z3174,(R (R (R Z7294 u21 21) u80 80) u85 85),Z3174,Z3174⟩⟩,⟨⟨Z705,(R (R Z4784 u8 8) u72 72),Z705,Z705⟩,⟨Z1510,Z5494,Z1510,Z1510⟩,⟨Z2632,Z6742,Z2632,Z2632⟩,⟨Z3291,(R Z7432 u80 80),Z3291,Z3291⟩⟩,⟨⟨Z927,(R (R Z4891 u8 8) u72 72),Z927,Z927⟩,⟨Z1643,Z5850,Z1643,Z1643⟩,⟨Z2833,(R Z6886 u80 80),Z2833,Z2833⟩,⟨Z3496,(R (R Z7610 u21 21) u85 85),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3823,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1183,Z5058,Z1183,Z1183⟩,⟨(R u98 Z2148 98),Z6159,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2978 121),(R (R (R Z7069 u21 21) u80 80) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 Z576 10),Z4546,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1383 91),Z5366,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u111 Z2421 111),Z6498,(R u111 Z2421 111),(R u111 Z2421 111)⟩,⟨Z3198,(R (R Z7324 u21 21) u85 85),Z3198,Z3198⟩⟩,⟨⟨(R Z750 u47 47),(R (R Z4802 u8 8) u72 72),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1532,Z5587,Z1532,Z1532⟩,⟨(R u52 Z2665 52),(R Z6781 u80 80),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3310,(R Z7478 u80 80),Z3310,Z3310⟩⟩,⟨⟨(R u91 Z980 91),Z4916,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 Z1758 98),Z5959,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u52 Z2860 52),Z6923,(R u52 Z2860 52),(R u52 Z2860 52)⟩,⟨Z3572,Z7676,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,Z7704,(R u1 Z5 1)⟩,⟨(R u52 Z999 52),Z4933,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5974,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u52 Z2865 52),Z6931,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R Z189 u72 72),Z3837,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1196 u85 85),Z5084,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2179 44),(R (R Z6242 u21 21) u85 85),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2999,(R Z7076 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u44 Z584 44),Z4662,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1389 91),(R Z5377 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u111 (R Z2432 u103 103) 111),Z6590,(R u111 (R Z2432 u103 103) 111),(R u111 (R Z2432 u103 103) 111)⟩,⟨Z3203,Z7335,Z3203,Z3203⟩⟩,⟨⟨(R u111 Z770 111),(R (R Z4809 u8 8) u72 72),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1538,(R Z5610 u36 36),Z1538,Z1538⟩,⟨Z2700,(R Z6790 u80 80),Z2700,Z2700⟩,⟨Z3315,(R (R Z7490 u21 21) u85 85),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,Z7842,(R u65 Z26 65)⟩,⟨Z1036,Z4963,Z1036,Z1036⟩,⟨(R u98 Z1857 98),Z6028,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2888,Z6956,Z2888,Z2888⟩⟩,⟨⟨Z290,Z3890,Z290,Z290⟩,⟨(R Z1225 u8 8),Z5127,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6314 u80 80),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R Z3101 u108 108),(R (R Z7099 u21 21) u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z650,(R (R Z4743 u8 8) u72 72),Z650,Z650⟩,⟨(R u91 Z1425 91),Z5404,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u111 Z2469 111),Z6627,(R u111 Z2469 111),(R u111 Z2469 111)⟩,⟨(R u111 Z3247 111),Z7385,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4836 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1560 27),Z5737,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2774 u38 38),(R (R Z6815 u21 21) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3378,Z7537,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3727,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1115,(R Z5017 u36 36),Z1115,Z1115⟩,⟨(R u37 Z1974 37),Z6066,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2929 57),Z6981,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4030 u8 8) u72 72),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R Z1252 u72 72),Z5183,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2322 101),Z6390,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3144 121),Z7144,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z681,(R (R Z4759 u8 8) u72 72),Z681,Z681⟩,⟨(R Z1499 u85 85),Z5452,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2574,Z6725,Z2574,Z2574⟩,⟨Z3277,(R (R (R Z7412 u21 21) u80 80) u85 85),Z3277,Z3277⟩⟩,⟨⟨Z909,(R (R (R Z4866 u8 8) u36 36) u72 72),Z909,Z909⟩,⟨(R u91 Z1598 91),(R Z5779 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2802 u102 102),Z6857,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3463,(R (R Z7582 u21 21) u85 85),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1147,Z5038,Z1147,Z1147⟩,⟨Z2086,Z6114,Z2086,Z2086⟩,⟨(R u121 Z2945 121),Z7034,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4158,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1351,Z5334,Z1351,Z1351⟩,⟨(R Z2376 u102 102),(R (R Z6442 u21 21) u85 85),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3182,(R (R Z7307 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1515,Z5500,Z1515,Z1515⟩,⟨(R Z2645 u116 116),(R (R Z6766 u21 21) u85 85),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3298,(R Z7453 u80 80),Z3298,Z3298⟩⟩,⟨⟨Z934,(R (R Z4900 u8 8) u72 72),Z934,Z934⟩,⟨Z1654,Z5857,Z1654,Z1654⟩,⟨Z2841,Z6892,Z2841,Z2841⟩,⟨Z3542,(R (R Z7630 u21 21) u85 85),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3604,Z7774,(R u1 Z9 1)⟩,⟨(R u52 Z1004 52),Z4943,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R Z1787 u36 36),Z5984,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2869,(R Z6935 u80 80),Z2869,Z2869⟩⟩,⟨⟨(R Z193 u72 72),Z3866,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1200 u85 85),Z5091,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2224 44),Z6260,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7082 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4722,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1393 91),Z5382,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2446 44),Z6598,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3207,Z7344,Z3207,Z3207⟩⟩,⟨⟨Z781,(R (R Z4815 u8 8) u72 72),Z781,Z781⟩,⟨Z1543,Z5643,Z1543,Z1543⟩,⟨(R u101 Z2729 101),Z6794,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3339,(R (R Z7498 u21 21) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3663,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1040 u116 116),Z4985,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1881 37),Z6032,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2895,(R (R Z6960 u21 21) u85 85),Z2895,Z2895⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z3982 u8 8) u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1231,Z5140,Z1231,Z1231⟩,⟨(R u37 Z2284 37),(R Z6338 u80 80),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3110 57),(R (R Z7106 u21 21) u85 85),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z669,(R (R Z4747 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1429 91),Z5409,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2516 121),Z6670,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3264,Z7396,Z3264,Z3264⟩⟩,⟨⟨(R u65 Z872 65),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1570 27),Z5747,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2779 u38 38),Z6821,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3385,Z7545,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3742,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1135,Z5022,Z1135,Z1135⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6078,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2933 121),Z7001,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4046 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5316,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2353 u38 38),(R (R Z6404 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3158,Z7151,Z3158,Z3158⟩⟩,⟨⟨Z685,(R (R Z4763 u8 8) u72 72),Z685,Z685⟩,⟨Z1503,(R Z5468 u36 36),Z1503,Z1503⟩,⟨(R u98 Z2586 98),(R Z6733 u80 80),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3282,(R (R (R Z7420 u21 21) u80 80) u85 85),Z3282,Z3282⟩⟩,⟨⟨Z916,(R (R Z4878 u8 8) u72 72),Z916,Z916⟩,⟨Z1622,Z5789,Z1622,Z1622⟩,⟨Z2806,Z6871,Z2806,Z2806⟩,⟨Z3471,(R (R Z7597 u21 21) u85 85),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,Z5045,Z1167,Z1167⟩,⟨(R u121 Z2106 121),Z6134,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2953 57),(R (R Z7055 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4226,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1358 u74 74),Z5341,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u111 Z2409 111),Z6460,(R u111 Z2409 111),(R u111 Z2409 111)⟩,⟨Z3188,Z7312,Z3188,Z3188⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z4793 u8 8) u72 72),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1519,Z5505,Z1519,Z1519⟩,⟨(R u52 Z2651 52),Z6771,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3302,(R Z7460 u80 80),Z3302,Z3302⟩⟩,⟨⟨Z959,Z4904,Z959,Z959⟩,⟨(R Z1658 u80 80),Z5870,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2850,Z6899,Z2850,Z2850⟩,⟨Z3548,Z7654,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,Z7786,(R u1 Z16 1)⟩,⟨(R u52 Z1009 52),Z4947,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5996,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2873,(R Z6943 u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3875,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1205,Z5098,Z1205,Z1205⟩,⟨(R u44 Z2230 44),Z6286,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7087,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z621,(R (R Z4735 u8 8) u72 72),Z621,Z621⟩,⟨(R u27 Z1399 27),Z5390,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2450,Z6617,Z2450,Z2450⟩,⟨Z3211,Z7364,Z3211,Z3211⟩⟩,⟨⟨Z789,(R (R Z4821 u8 8) u72 72),Z789,Z789⟩,⟨Z1547,(R Z5670 u36 36),Z1547,Z1547⟩,⟨(R u101 Z2740 101),Z6800,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3353,Z7506,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,Z5005,Z1107,Z1107⟩,⟨(R u101 Z1902 101),(R Z6044 u80 80),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2905,(R (R Z6968 u21 21) u85 85),Z2905,Z2905⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z3998 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1238,(R Z5152 u36 36),Z1238,Z1238⟩,⟨(R u111 (R u101 Z2304 101) 111),(R Z6348 u80 80),(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,⟨(R u57 Z3118 57),Z7115,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z673,(R (R Z4751 u8 8) u72 72),Z673,Z673⟩,⟨(R Z1469 u21 21),Z5413,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u121 Z2529 121),Z6715,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3268,(R Z7400 u80 80),Z3268,Z3268⟩⟩,⟨⟨Z896,(R (R Z4856 u8 8) u72 72),Z896,Z896⟩,⟨(R u91 Z1584 91),Z5751,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2784,Z6830,Z2784,Z2784⟩,⟨Z3413,(R (R Z7569 u21 21) u85 85),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3747,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1139,Z5028,Z1139,Z1139⟩,⟨Z2054,Z6095,Z2054,Z2054⟩,⟨(R u121 Z2937 121),Z7008,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 Z480 10),(R Z4082 u36 36),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5322,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2359,(R (R Z6417 u21 21) u85 85),Z2359,Z2359⟩,⟨Z3170,Z7170,Z3170,Z3170⟩⟩,⟨⟨(R u10 Z689 10),(R (R Z4767 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1507,Z5490,Z1507,Z1507⟩,⟨(R u52 Z2597 52),Z6737,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3288,(R Z7426 u80 80),Z3288,Z3288⟩⟩,⟨⟨Z924,(R (R Z4886 u8 8) u72 72),Z924,Z924⟩,⟨Z1629,Z5844,Z1629,Z1629⟩,⟨Z2827,Z6882,Z2827,Z2827⟩,⟨Z3491,(R (R Z7604 u21 21) u85 85),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3818,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1174 u21 21),Z5053,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u10 Z2124 10),Z6146,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2975 121),Z7060,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4526,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),Z5359,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u111 Z2415 111),Z6483,(R u111 Z2415 111),(R u111 Z2415 111)⟩,⟨Z3195,(R (R Z7320 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨Z729,(R (R Z4797 u8 8) u72 72),Z729,Z729⟩,⟨Z1528,(R Z5548 u36 36),Z1528,Z1528⟩,⟨(R u52 Z2658 52),Z6778,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3307,(R Z7467 u80 80),Z3307,Z3307⟩⟩,⟨⟨(R u91 Z973 91),(R Z4911 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 Z1752 98),Z5956,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2857 u103 103),(R (R Z6919 u21 21) u85 85),(R Z2857 u103 103),(R Z2857 u103 103)⟩,⟨Z3564,Z7664,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7806,(R u65 Z21 65)⟩,⟨Z1026,Z4957,Z1026,Z1026⟩,⟨(R (R Z1817 u97 97) u103 103),Z6018,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u52 Z2877 52),Z6947,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3882,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1216,Z5116,Z1216,Z1216⟩,⟨(R u44 Z2239 44),(R (R (R Z6298 u21 21) u80 80) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u52 (R u44 Z3072 44) 52),Z7094,(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩,⟨⟨Z643,(R (R Z4739 u8 8) u72 72),Z643,Z643⟩,⟨(R u91 Z1421 91),Z5400,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2454 44),Z6622,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3239,Z7371,Z3239,Z3239⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4826 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1552,Z5730,Z1552,Z1552⟩,⟨Z2762,(R (R Z6807 u21 21) u85 85),Z2762,Z2762⟩,⟨Z3372,Z7520,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1111,(R Z5013 u36 36),Z1111,Z1111⟩,⟨(R u37 Z1961 37),(R (R Z6052 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2909,Z6974,Z2909,Z2909⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4014 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1248 u72 72),Z5173,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u111 (R u101 Z2313 101) 111),Z6366,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,⟨(R u121 Z3137 121),Z7126,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u10 Z677 10),(R (R Z4755 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1494 u85 85),Z5431,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u52 Z2542 52),Z6719,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3272,(R Z7408 u80 80),Z3272,Z3272⟩⟩,⟨⟨Z905,(R (R (R Z4862 u8 8) u36 36) u72 72),Z905,Z905⟩,⟨(R u91 Z1591 91),(R Z5771 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2792,Z6850,Z2792,Z2792⟩,⟨Z3420,(R (R Z7576 u21 21) u85 85),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1143 u85 85),Z5034,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6106,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2941 121),Z7015,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z484 10),Z4114,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u10 Z1324 10),Z5326,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2367,(R (R Z6426 u21 21) u85 85),Z2367,Z2367⟩,⟨Z3175,(R Z7296 u80 80),Z3175,Z3175⟩⟩,⟨⟨Z706,(R (R Z4785 u8 8) u72 72),Z706,Z706⟩,⟨Z1511,Z5495,Z1511,Z1511⟩,⟨Z2639,Z6745,Z2639,Z2639⟩,⟨Z3292,(R Z7435 u80 80),Z3292,Z3292⟩⟩,⟨⟨Z930,(R (R Z4894 u8 8) u72 72),Z930,Z930⟩,⟨Z1645,Z5851,Z1645,Z1645⟩,⟨Z2834,Z6887,Z2834,Z2834⟩,⟨Z3505,(R (R Z7611 u21 21) u85 85),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z176,Z3824,Z176,Z176⟩,⟨Z1184,Z5073,Z1184,Z1184⟩,⟨(R u98 Z2160 98),Z6160,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2979 121),(R Z7070 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z577 10),Z4550,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u91 Z1384 91),Z5369,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 Z2424 111),Z6570,(R u111 Z2424 111),(R u111 Z2424 111)⟩,⟨Z3199,(R (R Z7326 u21 21) u85 85),Z3199,Z3199⟩⟩,⟨⟨Z764,(R (R (R Z4803 u8 8) u36 36) u72 72),Z764,Z764⟩,⟨Z1534,(R Z5588 u36 36),Z1534,Z1534⟩,⟨(R u52 (R Z2668 u36 36) 52),(R Z6782 u80 80),(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,⟨Z3311,(R Z7486 u80 80),Z3311,Z3311⟩⟩,⟨⟨(R u91 Z982 91),Z4919,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5960,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2861,Z6924,Z2861,Z2861⟩,⟨Z3574,Z7685,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3599,Z7721,(R u1 Z6 1)⟩,⟨Z1001,Z4935,Z1001,Z1001⟩,⟨Z1765,(R (R Z5978 u21 21) u85 85),Z1765,Z1765⟩,⟨(R u52 Z2866 52),(R Z6932 u80 80),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R Z190 u72 72),Z3841,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1197 u85 85),Z5085,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u111 Z2207 111),Z6245,(R u111 Z2207 111),(R u111 Z2207 111)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7079 u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4666,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1390 91),(R Z5378 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u111 (R Z2433 u103 103) 111),Z6592,(R u111 (R Z2433 u103 103) 111),(R u111 (R Z2433 u103 103) 111)⟩,⟨Z3204,Z7337,Z3204,Z3204⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4810 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1539,(R Z5612 u36 36),Z1539,Z1539⟩,⟨(R u37 Z2703 37),(R Z6791 u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3316,(R (R Z7492 u21 21) u85 85),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,Z7852,(R u65 Z28 65)⟩,⟨(R Z1037 u116 116),Z4964,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6029,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2889,Z6957,Z2889,Z2889⟩⟩,⟨⟨(R Z294 u72 72),Z3891,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1227 u8 8),(R Z5128 u36 36),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6316 u80 80),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R (R Z3102 u108 108) u116 116),(R (R Z7101 u21 21) u85 85),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z657,(R (R Z4744 u8 8) u72 72),Z657,Z657⟩,⟨(R u91 Z1426 91),Z5405,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2475,Z6662,Z2475,Z2475⟩,⟨(R u111 Z3251 111),Z7386,(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩,⟨⟨Z830,(R (R Z4838 u8 8) u72 72),Z830,Z830⟩,⟨(R u27 Z1564 27),Z5743,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2776 u38 38),(R (R Z6816 u21 21) u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3380,Z7538,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3729,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1132,(R Z5018 u36 36),Z1132,Z1132⟩,⟨Z2011,Z6068,Z2011,Z2011⟩,⟨(R u121 Z2930 121),Z6983,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4034 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1253 u72 72),Z5184,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2329,Z6394,Z2329,Z2329⟩,⟨(R u121 Z3149 121),Z7146,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u10 Z682 10),(R (R Z4760 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1500,Z5460,Z1500,Z1500⟩,⟨(R u98 Z2577 98),Z6728,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3279,(R (R (R Z7414 u21 21) u80 80) u85 85),Z3279,Z3279⟩⟩,⟨⟨Z910,(R (R (R Z4867 u8 8) u36 36) u72 72),Z910,Z910⟩,⟨Z1606,(R Z5780 u36 36),Z1606,Z1606⟩,⟨(R Z2803 u102 102),Z6860,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3465,(R (R Z7585 u21 21) u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3805,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,Z5039,Z1148,Z1148⟩,⟨(R u121 Z2093 121),(R (R Z6118 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2947 57),Z7035,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4178,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1354 u74 74),Z5337,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2377 u102 102),(R (R Z6444 u21 21) u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3183,Z7308,Z3183,Z3183⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z4790 u8 8) u72 72),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1516,Z5502,Z1516,Z1516⟩,⟨Z2646,Z6767,Z2646,Z2646⟩,⟨Z3299,(R Z7455 u80 80),Z3299,Z3299⟩⟩,⟨⟨Z935,(R (R Z4901 u8 8) u72 72),Z935,Z935⟩,⟨(R Z1655 u80 80),Z5863,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2843,Z6893,Z2843,Z2843⟩,⟨Z3545,(R (R Z7631 u21 21) u85 85),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3613,Z7775,(R u1 Z10 1)⟩,⟨(R u52 Z1005 52),Z4944,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1788 u36 36),Z5985,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u52 Z2870 52),(R Z6937 u80 80),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3868,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1201,Z5093,Z1201,Z1201⟩,⟨(R u44 Z2226 44),Z6264,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7083,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4726,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u27 Z1395 27),Z5383,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2447 44),Z6600,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3208,Z7347,Z3208,Z3208⟩⟩,⟨⟨Z783,(R (R (R Z4816 u8 8) u36 36) u72 72),Z783,Z783⟩,⟨Z1544,Z5644,Z1544,Z1544⟩,⟨(R u101 Z2732 101),Z6795,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3341,(R (R Z7499 u21 21) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3665,Z35,Z35⟩,⟨(R Z1041 u116 116),Z4986,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1885 37),Z6038,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2899,(R (R Z6962 u21 21) u85 85),Z2899,Z2899⟩⟩,⟨⟨Z300,(R (R Z3986 u8 8) u72 72),Z300,Z300⟩,⟨Z1232,Z5143,Z1232,Z1232⟩,⟨(R u37 Z2285 37),(R Z6342 u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3111 57),Z7109,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z670,(R (R Z4748 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1430 91),Z5410,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2519 121),Z6702,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3265,Z7397,Z3265,Z3265⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4850 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1571 27),Z5748,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2780,Z6823,Z2780,Z2780⟩,⟨Z3386,Z7554,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3743,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1136,Z5024,Z1136,Z1136⟩,⟨(R (R Z2035 u8 8) u38 38),Z6090,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2934 121),Z7003,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4050,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5317 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2354 u38 38),(R (R Z6406 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3161,Z7160,Z3161,Z3161⟩⟩,⟨⟨Z686,(R (R Z4764 u8 8) u72 72),Z686,Z686⟩,⟨Z1504,Z5474,Z1504,Z1504⟩,⟨(R u98 Z2587 98),Z6734,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3283,(R (R (R Z7421 u21 21) u80 80) u85 85),Z3283,Z3283⟩⟩,⟨⟨Z920,(R (R Z4879 u8 8) u72 72),Z920,Z920⟩,⟨Z1623,Z5793,Z1623,Z1623⟩,⟨Z2813,Z6872,Z2813,Z2813⟩,⟨Z3472,(R (R Z7599 u21 21) u85 85),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z139,Z3814,Z139,Z139⟩,⟨(R Z1169 u21 21),Z5047,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2112 u97 97),Z6136,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2955 57),Z7056,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4246,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1377 27),Z5348,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u111 Z2411 111),Z6464,(R u111 Z2411 111),(R u111 Z2411 111)⟩,⟨Z3192,Z7317,Z3192,Z3192⟩⟩,⟨⟨Z724,(R (R Z4794 u8 8) u72 72),Z724,Z724⟩,⟨Z1520,Z5507,Z1520,Z1520⟩,⟨(R u52 Z2652 52),Z6773,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3304,(R Z7462 u80 80),Z3304,Z3304⟩⟩,⟨⟨(R u91 Z967 91),Z4906,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5871,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2853 u103 103),Z6900,(R Z2853 u103 103),(R Z2853 u103 103)⟩,⟨Z3550,Z7657,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,Z7794,(R u1 Z18 1)⟩,⟨Z1016,Z4948,Z1016,Z1016⟩,⟨(R (R Z1813 u97 97) u103 103),Z5998,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2874,(R Z6944 u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3879,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1206,Z5099,Z1206,Z1206⟩,⟨(R u44 Z2233 44),Z6288,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3052,Z7089,Z3052,Z3052⟩⟩,⟨⟨Z634,(R (R Z4736 u8 8) u72 72),Z634,Z634⟩,⟨(R u27 Z1400 27),Z5392,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2451,Z6618,Z2451,Z2451⟩,⟨Z3233,Z7367,Z3233,Z3233⟩⟩,⟨⟨Z790,(R (R Z4822 u8 8) u72 72),Z790,Z790⟩,⟨Z1548,Z5698,Z1548,Z1548⟩,⟨(R Z2748 u85 85),Z6803,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3355,Z7509,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3690,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1108,Z5008,Z1108,Z1108⟩,⟨(R u101 Z1903 101),Z6046,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2906 u116 116),(R (R Z6969 u21 21) u85 85),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4002 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1240,(R Z5153 u36 36),Z1240,Z1240⟩,⟨(R u101 Z2307 101),(R (R Z6350 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3123 57),Z7116,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z674,(R (R Z4752 u8 8) u72 72),Z674,Z674⟩,⟨Z1470,Z5415,Z1470,Z1470⟩,⟨(R u121 Z2532 121),(R Z6716 u80 80),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3269,(R Z7402 u80 80),Z3269,Z3269⟩⟩,⟨⟨Z898,(R (R Z4857 u8 8) u72 72),Z898,Z898⟩,⟨(R u91 Z1585 91),(R Z5757 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2786,Z6833,Z2786,Z2786⟩,⟨Z3415,(R (R Z7570 u21 21) u85 85),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3749,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,Z5029,Z1140,Z1140⟩,⟨(R (R Z2058 u102 102) u103 103),Z6096,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨(R u121 Z2938 121),Z7010,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 Z481 10),Z4094,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5323,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2361,(R (R Z6418 u21 21) u85 85),Z2361,Z2361⟩,⟨Z3172,Z7171,Z3172,Z3172⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z4771 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1508,Z5491,Z1508,Z1508⟩,⟨(R u52 Z2600 52),Z6739,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3289,(R Z7428 u80 80),Z3289,Z3289⟩⟩,⟨⟨Z925,(R (R Z4887 u8 8) u72 72),Z925,Z925⟩,⟨Z1636,Z5847,Z1636,Z1636⟩,⟨Z2829,Z6883,Z2829,Z2829⟩,⟨Z3493,(R (R Z7606 u21 21) u85 85),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3820,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1180,Z5054,Z1180,Z1180⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6157,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2976 121),Z7066,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4538,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),Z5360,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u111 Z2418 111),Z6484,(R u111 Z2418 111),(R u111 Z2418 111)⟩,⟨Z3196,(R (R Z7321 u21 21) u85 85),Z3196,Z3196⟩⟩,⟨⟨Z732,(R (R Z4799 u8 8) u72 72),Z732,Z732⟩,⟨Z1529,Z5572,Z1529,Z1529⟩,⟨(R u52 Z2660 52),(R Z6779 u80 80),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3308,(R Z7476 u80 80),Z3308,Z3308⟩⟩,⟨⟨(R u91 Z977 91),Z4912,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z1753 98),Z5957,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2858 u103 103),Z6920,(R Z2858 u103 103),(R Z2858 u103 103)⟩,⟨Z3566,Z7665,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,Z7807,(R u65 Z22 65)⟩,⟨Z1027,Z4959,Z1027,Z1027⟩,⟨(R u98 Z1845 98),Z6022,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u52 Z2878 52),Z6948,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3883,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1219,(R Z5117 u36 36),Z1219,Z1219⟩,⟨(R u44 Z2242 44),(R (R (R Z6299 u21 21) u80 80) u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3091,(R (R Z7095 u21 21) u85 85),Z3091,Z3091⟩⟩,⟨⟨Z645,(R (R Z4740 u8 8) u72 72),Z645,Z645⟩,⟨(R u91 Z1422 91),Z5401,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2455,Z6624,Z2455,Z2455⟩,⟨(R u111 Z3240 111),Z7374,(R u111 Z3240 111),(R u111 Z3240 111)⟩⟩,⟨⟨Z800,(R (R Z4827 u8 8) u72 72),Z800,Z800⟩,⟨(R u27 Z1554 27),Z5734,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2764,(R (R Z6809 u21 21) u85 85),Z2764,Z2764⟩,⟨Z3373,Z7531,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3696,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1112,(R Z5014 u36 36),Z1112,Z1112⟩,⟨(R u37 Z1962 37),Z6053,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2910 u116 116),Z6976,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4018 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1249,Z5178,Z1249,Z1249⟩,⟨(R u111 (R u101 Z2316 101) 111),Z6370,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,⟨(R u121 Z3138 121),Z7139,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z678 10),(R (R Z4756 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R Z1495 u85 85),Z5432,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u52 Z2552 52),Z6720,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3273,(R Z7409 u80 80),Z3273,Z3273⟩⟩,⟨⟨Z906,(R (R (R Z4863 u8 8) u36 36) u72 72),Z906,Z906⟩,⟨(R u91 Z1592 91),(R Z5774 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2794,Z6853,Z2794,Z2794⟩,⟨Z3441,(R (R Z7577 u21 21) u85 85),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1144 u85 85),Z5035,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2063 u72 72) u102 102),(R Z6110 u80 80),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u121 Z2942 121),Z7024,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z485 10),Z4138,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1329,Z5327,Z1329,Z1329⟩,⟨Z2368,(R (R Z6428 u21 21) u85 85),Z2368,Z2368⟩,⟨Z3178,(R Z7298 u80 80),Z3178,Z3178⟩⟩,⟨⟨Z707,(R (R Z4786 u8 8) u72 72),Z707,Z707⟩,⟨Z1512,Z5496,Z1512,Z1512⟩,⟨(R Z2641 u116 116),Z6746,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3293,(R Z7438 u80 80),Z3293,Z3293⟩⟩,⟨⟨Z931,(R (R Z4895 u8 8) u72 72),Z931,Z931⟩,⟨Z1647,Z5852,Z1647,Z1647⟩,⟨Z2836,(R (R Z6888 u21 21) u85 85),Z2836,Z2836⟩,⟨Z3538,(R (R Z7620 u21 21) u85 85),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z177,Z3830,Z177,Z177⟩,⟨Z1193,(R Z5078 u36 36),Z1193,Z1193⟩,⟨(R (R Z2166 u74 74) u108 108),Z6162,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2980 121),(R Z7071 u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z4574 u36 36),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1385 91),Z5370,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 Z2427 111),Z6572,(R u111 Z2427 111),(R u111 Z2427 111)⟩,⟨Z3200,(R (R Z7329 u21 21) u85 85),Z3200,Z3200⟩⟩,⟨⟨(R u111 Z765 111),(R (R Z4805 u8 8) u72 72),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1535,Z5596,Z1535,Z1535⟩,⟨(R u52 (R Z2670 u36 36) 52),(R Z6784 u80 80),(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,⟨Z3312,(R Z7487 u80 80),Z3312,Z3312⟩⟩,⟨⟨Z985,Z4924,Z985,Z985⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5966,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2862,Z6926,Z2862,Z2862⟩,⟨Z3575,Z7699,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3602,Z7770,(R u1 Z7 1)⟩,⟨(R u52 Z1002 52),Z4937,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1782,(R (R Z5980 u21 21) u85 85),Z1782,Z1782⟩,⟨Z2867,(R (R (R Z6933 u21 21) u80 80) u85 85),Z2867,Z2867⟩⟩,⟨⟨Z191,Z3854,Z191,Z191⟩,⟨(R Z1198 u85 85),Z5089,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u111 Z2214 111),Z6250,(R u111 Z2214 111),(R u111 Z2214 111)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7080 u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4670,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1391 91),(R Z5379 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u111 (R Z2434 u103 103) 111),Z6594,(R u111 (R Z2434 u103 103) 111),(R u111 (R Z2434 u103 103) 111)⟩,⟨Z3205,Z7340,Z3205,Z3205⟩⟩,⟨⟨Z778,(R (R Z4811 u8 8) u72 72),Z778,Z778⟩,⟨Z1540,(R Z5615 u36 36),Z1540,Z1540⟩,⟨(R u37 Z2708 37),(R Z6792 u80 80),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3317,(R (R Z7493 u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1038 u116 116),Z4970,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1879 37),Z6030,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2893,Z6958,Z2893,Z2893⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z3974 u8 8) u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1228,Z5136,Z1228,Z1228⟩,⟨Z2276,(R Z6318 u80 80),Z2276,Z2276⟩,⟨(R (R Z3103 u108 108) u116 116),(R (R Z7104 u21 21) u85 85),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z666,(R (R Z4745 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1427 91),Z5407,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6666,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨(R u111 Z3257 111),Z7387,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4845 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1565 27),Z5744,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2777 u38 38),(R (R Z6817 u21 21) u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3382,Z7540,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3730,Z88,Z88⟩,⟨Z1133,(R Z5019 u36 36),Z1133,Z1133⟩,⟨(R (R Z2032 u36 36) u38 38),Z6070,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u121 Z2931 121),Z6986,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4038 u8 8) u72 72),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5187,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2350 u38 38),Z6398,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3150 121),Z7149,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u10 Z683 10),(R (R Z4761 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1501,Z5461,Z1501,Z1501⟩,⟨(R u98 Z2584 98),Z6729,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3280,(R (R (R Z7415 u21 21) u80 80) u85 85),Z3280,Z3280⟩⟩,⟨⟨Z913,(R (R Z4872 u8 8) u72 72),Z913,Z913⟩,⟨Z1620,(R Z5783 u36 36),Z1620,Z1620⟩,⟨(R Z2804 u102 102),Z6861,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3469,(R (R Z7586 u21 21) u85 85),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1154,Z5042,Z1154,Z1154⟩,⟨(R u121 Z2096 121),(R (R Z6120 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2950 57),Z7036,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4182,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1356 u74 74),Z5339,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2379 u102 102),(R (R Z6446 u21 21) u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3184,Z7309,Z3184,Z3184⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4791 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1517,Z5503,Z1517,Z1517⟩,⟨(R u52 Z2648 52),Z6768,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3300,(R Z7458 u80 80),Z3300,Z3300⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4902 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1656 u80 80),Z5864,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2845,Z6895,Z2845,Z2845⟩,⟨Z3546,Z7640,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3614,Z7784,(R u1 Z11 1)⟩,⟨(R u52 Z1007 52),Z4945,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1799,Z5986,Z1799,Z1799⟩,⟨(R u52 Z2871 52),(R Z6938 u80 80),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3873,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1202,Z5094,Z1202,Z1202⟩,⟨(R u44 Z2227 44),Z6270,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7084,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4730,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u27 Z1396 27),Z5386,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2448 44),Z6605,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3209,Z7351,Z3209,Z3209⟩⟩,⟨⟨Z784,(R (R Z4819 u8 8) u72 72),Z784,Z784⟩,⟨Z1545,Z5645,Z1545,Z1545⟩,⟨(R u101 Z2734 101),Z6797,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3351,Z7503,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z4987,Z1095,Z1095⟩,⟨(R (R u37 Z1888 37) u38 38),Z6040,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2900,(R (R Z6963 u21 21) u85 85),Z2900,Z2900⟩⟩,⟨⟨Z320,(R (R Z3990 u8 8) u72 72),Z320,Z320⟩,⟨Z1234,Z5144,Z1234,Z1234⟩,⟨(R u37 Z2294 37),(R Z6344 u80 80),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3112 57),Z7110,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z671,(R (R Z4749 u8 8) u72 72),Z671,Z671⟩,⟨Z1446,Z5411,Z1446,Z1446⟩,⟨(R u121 Z2523 121),Z6706,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3266,(R (R (R Z7398 u21 21) u80 80) u85 85),Z3266,Z3266⟩⟩,⟨⟨Z883,(R (R Z4852 u8 8) u72 72),Z883,Z883⟩,⟨(R u27 Z1572 27),Z5749,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2781,Z6826,Z2781,Z2781⟩,⟨Z3390,Z7555,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3745,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1137,Z5026,Z1137,Z1137⟩,⟨(R (R Z2036 u8 8) u36 36),Z6092,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u121 Z2935 121),Z7006,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4054,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5320,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2355 u38 38),(R (R Z6414 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3166,Z7161,Z3166,Z3166⟩⟩,⟨⟨Z687,(R (R Z4765 u8 8) u72 72),Z687,Z687⟩,⟨Z1505,Z5478,Z1505,Z1505⟩,⟨(R Z2589 u116 116),(R (R Z6735 u21 21) u85 85),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3284,(R (R (R Z7422 u21 21) u80 80) u85 85),Z3284,Z3284⟩⟩,⟨⟨Z921,(R (R Z4883 u8 8) u72 72),Z921,Z921⟩,⟨Z1626,Z5799,Z1626,Z1626⟩,⟨Z2815,Z6873,Z2815,Z2815⟩,⟨Z3475,(R (R Z7602 u21 21) u85 85),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,⟨(R Z1170 u21 21),Z5051,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2117,Z6138,Z2117,Z2117⟩,⟨(R u121 Z2973 121),Z7057,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4330 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1378 91),Z5350,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u111 Z2412 111),Z6481,(R u111 Z2412 111),(R u111 Z2412 111)⟩,⟨Z3193,Z7318,Z3193,Z3193⟩⟩,⟨⟨Z726,(R (R Z4795 u8 8) u72 72),Z726,Z726⟩,⟨Z1524,(R Z5545 u36 36),Z1524,Z1524⟩,⟨(R u52 Z2654 52),Z6776,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3305,(R Z7465 u80 80),Z3305,Z3305⟩⟩,⟨⟨(R u91 Z970 91),Z4908,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5922,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2855 u103 103),(R Z6917 u80 80),(R Z2855 u103 103),(R Z2855 u103 103)⟩,⟨Z3551,Z7658,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,Z7796,(R u65 Z19 65)⟩,⟨Z1018,Z4955,Z1018,Z1018⟩,⟨(R (R Z1814 u97 97) u103 103),Z6000,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2875,(R Z6945 u80 80),Z2875,Z2875⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3880,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1210,Z5100,Z1210,Z1210⟩,⟨(R u44 Z2235 44),(R Z6294 u80 80),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u52 (R u44 Z3066 44) 52),Z7092,(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩,⟨⟨Z640,(R (R Z4737 u8 8) u72 72),Z640,Z640⟩,⟨(R u27 Z1401 27),Z5394,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2452 44),Z6619,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R Z3234 u47 47),Z7368,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z796,(R (R Z4823 u8 8) u72 72),Z796,Z796⟩,⟨Z1549,(R Z5713 u36 36),Z1549,Z1549⟩,⟨Z2753,Z6804,Z2753,Z2753⟩,⟨Z3357,Z7510,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1109,Z5009,Z1109,Z1109⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R Z6049 u21 21) u85 85),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,⟨(R Z2907 u116 116),(R (R Z6970 u21 21) u85 85),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z343,(R (R Z4006 u8 8) u72 72),Z343,Z343⟩,⟨Z1242,(R Z5154 u36 36),Z1242,Z1242⟩,⟨(R u101 Z2310 101),Z6354,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3132 121),Z7119,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z675,(R (R Z4753 u8 8) u72 72),Z675,Z675⟩,⟨Z1476,Z5417,Z1476,Z1476⟩,⟨(R Z2537 u97 97),Z6717,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3270,(R Z7403 u80 80),Z3270,Z3270⟩⟩,⟨⟨Z901,(R (R Z4858 u8 8) u72 72),Z901,Z901⟩,⟨(R u91 Z1586 91),(R Z5761 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2788,Z6837,Z2788,Z2788⟩,⟨Z3417,(R (R Z7572 u21 21) u85 85),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1141,Z5032,Z1141,Z1141⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6098,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2939 121),Z7013,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z482 10),Z4102,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1307,Z5324,Z1307,Z1307⟩,⟨Z2362,(R (R Z6419 u21 21) u85 85),Z2362,Z2362⟩,⟨Z3173,Z7172,Z3173,Z3173⟩⟩,⟨⟨Z691,(R (R Z4773 u8 8) u72 72),Z691,Z691⟩,⟨Z1509,Z5493,Z1509,Z1509⟩,⟨(R u52 Z2604 52),Z6740,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3290,(R Z7431 u80 80),Z3290,Z3290⟩⟩,⟨⟨Z926,(R (R Z4888 u8 8) u72 72),Z926,Z926⟩,⟨Z1641,Z5849,Z1641,Z1641⟩,⟨Z2830,Z6885,Z2830,Z2830⟩,⟨Z3495,(R (R Z7609 u21 21) u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3821,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1182,Z5055,Z1182,Z1182⟩,⟨(R u10 Z2136 10),Z6158,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2977 121),(R Z7068 u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z565,Z4542,Z565,Z565⟩,⟨(R u91 Z1382 91),Z5361,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u111 Z2420 111),Z6488,(R u111 Z2420 111),(R u111 Z2420 111)⟩,⟨Z3197,(R (R Z7323 u21 21) u85 85),Z3197,Z3197⟩⟩,⟨⟨(R Z747 u47 47),(R (R Z4800 u8 8) u72 72),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1530,Z5574,Z1530,Z1530⟩,⟨(R u52 Z2662 52),(R (R (R Z6780 u21 21) u80 80) u85 85),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3309,(R Z7477 u80 80),Z3309,Z3309⟩⟩,⟨⟨(R u91 Z979 91),Z4914,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 Z1754 98),Z5958,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2859,Z6921,Z2859,Z2859⟩,⟨Z3570,Z7675,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,Z7817,(R u65 Z24 65)⟩,⟨Z1029,Z4960,Z1029,Z1029⟩,⟨(R u98 Z1848 98),Z6024,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2879,Z6950,Z2879,Z2879⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3884,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1222 u8 8),Z5123,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R (R Z6300 u21 21) u80 80) u85 85),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z7096 u21 21) u85 85),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z647,(R (R (R Z4741 u8 8) u36 36) u72 72),Z647,Z647⟩,⟨(R u91 Z1423 91),Z5402,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u111 Z2463 111),Z6625,(R u111 Z2463 111),(R u111 Z2463 111)⟩,⟨(R u111 Z3245 111),Z7375,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4831 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1558 27),Z5735,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2766,(R (R Z6810 u21 21) u85 85),Z2766,Z2766⟩,⟨Z3375,Z7533,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3699,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1113,(R Z5015 u36 36),Z1113,Z1113⟩,⟨(R u37 Z1970 37),Z6055,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2911 u116 116),Z6979,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4022 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1250 u72 72),Z5179,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u111 (R u101 Z2317 101) 111),Z6372,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,⟨(R u121 Z3142 121),Z7142,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z679,(R (R Z4757 u8 8) u72 72),Z679,Z679⟩,⟨Z1496,Z5441,Z1496,Z1496⟩,⟨(R u52 Z2554 52),Z6722,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3274,(R Z7410 u80 80),Z3274,Z3274⟩⟩,⟨⟨Z907,(R (R (R Z4864 u8 8) u36 36) u72 72),Z907,Z907⟩,⟨(R u91 Z1596 91),(R Z5775 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2797,Z6854,Z2797,Z2797⟩,⟨Z3443,(R (R Z7579 u21 21) u85 85),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3795,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1145 u85 85),Z5036,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2064,(R Z6112 u80 80),Z2064,Z2064⟩,⟨(R u121 Z2943 121),Z7025,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z512,Z4146,Z512,Z512⟩,⟨Z1344,(R Z5330 u36 36),Z1344,Z1344⟩,⟨Z2371,(R (R Z6438 u21 21) u85 85),Z2371,Z2371⟩,⟨Z3180,(R Z7299 u80 80),Z3180,Z3180⟩⟩,⟨⟨Z717,(R (R Z4787 u8 8) u72 72),Z717,Z717⟩,⟨Z1513,Z5498,Z1513,Z1513⟩,⟨(R Z2642 u116 116),Z6747,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3294,(R Z7441 u80 80),Z3294,Z3294⟩⟩,⟨⟨Z932,(R (R Z4898 u8 8) u72 72),Z932,Z932⟩,⟨Z1650,Z5853,Z1650,Z1650⟩,⟨Z2837,Z6889,Z2837,Z2837⟩,⟨Z3539,(R (R Z7621 u21 21) u85 85),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z187,Z3833,Z187,Z187⟩,⟨Z1194,Z5082,Z1194,Z1194⟩,⟨Z2170,Z6166,Z2170,Z2170⟩,⟨(R u121 Z2981 121),(R Z7073 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z4578 u36 36),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1387 91),Z5372,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 (R Z2429 u103 103) 111),Z6578,(R u111 (R Z2429 u103 103) 111),(R u111 (R Z2429 u103 103) 111)⟩,⟨Z3201,(R (R Z7330 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R u111 Z766 111),(R (R Z4806 u8 8) u72 72),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1536,Z5603,Z1536,Z1536⟩,⟨(R u52 (R Z2672 u36 36) 52),(R Z6785 u80 80),(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,⟨Z3313,(R Z7488 u80 80),Z3313,Z3313⟩⟩,⟨⟨Z989,Z4925,Z989,Z989⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z5972 u80 80),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2863,Z6929,Z2863,Z2863⟩,⟨Z3589,Z7702,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38243 ok38243)
