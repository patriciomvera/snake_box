import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s29130 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 131403384938639) (lf 1144039662764933220) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 1135023665873649748) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 9445615749340171108366) (lf 16980549861) (lf 16980549861))) (node (node (lf 1712271) (lf 1116999920441557020) (lf 1712271) (lf 1712271)) (node (lf 12416622745) (lf 810740302372831260) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057749) (lf 7822320312737077985344) (lf 68725987057749) (lf 68725987057749)) (lf 9335178535360133824700)) (node (node (lf 10404224882845128286226) (lf 125357413204068) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4228341807) (lf 1116985077168799774) (lf 4228341807) (lf 4228341807)) (node (lf 130307497435301) (lf 16577495108) (lf 130307497435301) (lf 130307497435301)) (lf 3162383)) (node (node (lf 11208532131) (lf 131954281373760) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 1135009371954053178) (lf 5436416071) (lf 5436416071)) (node (lf 9298226494919463764140) (lf 130851816718356) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3162439))) (node (node (node (lf 1138823) (lf 711652313336627224) (lf 1138823) (lf 1138823)) (node (lf 1482931) (lf 1144050657881211000) (lf 1482931) (lf 1482931)) (node (lf 134705007206597) (lf 1080969475362652206) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710259515448) (lf 8117459186528457113620) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 29139004465171) (lf 107212987695134) (lf 29139004465171) (lf 29139004465171)) (node (lf 855787295844221082) (lf 1116987276057837596) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1135028616360984732) (lf 9371900862525073948744) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 140203773386943)) (node (node (lf 51129237069845) (lf 107214061436974) (lf 51129237069845) (lf 51129237069845)) (node (lf 9371810785588751483038) (lf 837756398552432670) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1108016365720846534) (lf 16577839214) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490077)) (node (node (lf 125905424130181) (lf 131954818703432) (lf 125905424130181) (lf 125905424130181)) (node (lf 876635) (lf 126455112319072) (lf 876635) (lf 876635)) (node (lf 1144046262788374758) (lf 122056797306916) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3342673))) (node (node (node (lf 4630683653) (lf 1035911486507892760) (lf 4630683653) (lf 4630683653)) (node (lf 134702859460757) (lf 94568201322520) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150809) (lf 900818887963639860) (lf 14430150809) (lf 14430150809)) (node (lf 17114816699) (lf 8707755018878469062716) (lf 17114816699) (lf 17114816699))) (node (node (lf 117110136283269) (lf 105564391694400) (lf 117110136283269) (lf 117110136283269)) (node (lf 11658900736126696767516) (lf 9297996768450533867548) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1144036915530088606) (lf 1135039061720793172) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70926620958785)) (node (node (lf 990895282651873428) (lf 131954483036212) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1728707) (lf 102266125484090) (lf 1728707) (lf 1728707)) (node (lf 909419) (lf 1112519962998456388) (lf 909419) (lf 909419)) (lf 3244337)) (node (node (lf 15503532199) (lf 117660831187030) (lf 15503532199) (lf 15503532199)) (node (lf 15906480325) (lf 1144050656069271672) (lf 15906480325) (lf 15906480325)) (node (lf 1007699) (lf 129755526299716) (lf 1007699) (lf 1007699)) (lf 3408225))) (node (node (node (lf 13356032135) (lf 878304192388087836) (lf 13356032135) (lf 13356032135)) (node (lf 1466519) (lf 9371846792941266337816) (lf 1466519) (lf 1466519)) (node (lf 6241869907) (lf 8412616119798322495546) (lf 6241869907) (lf 6241869907)) (node (lf 139105067180253) (lf 8781650087062056714310) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642899) (lf 16107724968) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472861) (lf 1116978477548699676) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876069) (lf 12013649934) (lf 1876069) (lf 1876069)) (lf 1157564759124345024)) (node (node (lf 122606218076303) (lf 131953878720570) (lf 122606218076303) (lf 122606218076303)) (node (lf 8412670172895966150788) (lf 131953073651758) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127639781) (lf 108861181181966) (lf 139104127639781) (lf 139104127639781)) (lf 3440955)) (node (node (lf 163834346455074) (lf 136348770959456) (lf 163834346455074) (lf 163834346455074)) (node (lf 1513262256791076936) (lf 900825490133680192) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9224480056518695862450) (lf 130856648556636) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3285391)))) (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 130853629116558) (lf 1135033559263707238) (lf 130853629116558) (lf 130853629116558)) (node (lf 12544308438262509764628) (lf 136350985551968) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16443547829) (lf 9445723835731228196878) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812111379) (lf 92369581072414) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 92369446502428) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861204) (lf 9371846814931498893376) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023726687)) (node (node (lf 102815008792731) (lf 16107724972) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341871) (lf 963864888861179934) (lf 8523341871) (lf 8523341871)) (node (lf 1062975421309026468) (lf 16577511494) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3326223)) (node (node (lf 1315079680977813508) (lf 1135012668542779456) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 598085) (lf 1135012670488936512) (lf 598085) (lf 598085)) (node (lf 13503584176538450182222) (lf 107762474844186) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3342663))) (node (node (node (lf 1204363) (lf 878297595049787416) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 702645111196188696) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 7379535397975390371892) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410315284664) (lf 8781641052375011262484) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46732801155093) (lf 1116999920575774750) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004372998078618) (lf 6862999529118679597084) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701855) (lf 1135017065582428232) (lf 69825498701855) (lf 69825498701855)) (lf 9445881518900173848766)) (node (node (lf 1279072875734867994) (lf 1135014320159031342) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 11806492703664705601592) (lf 7379562407478526738462) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870067985174806694) (lf 936847138716516372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490079)) (node (node (lf 125906229436549) (lf 1135017070347386952) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925325) (lf 139649252048992) (lf 1925325) (lf 1925325)) (node (lf 1144045712696983726) (lf 107764756545596) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3408215))) (node (node (node (lf 13221798021) (lf 1134990678310223896) (lf 13221798021) (lf 13221798021)) (node (lf 9002857885867424759956) (lf 810731502253277208) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711852233) (lf 954862083492184116) (lf 16711852233) (lf 16711852233)) (node (lf 2072701) (lf 9445624786226239815748) (lf 2072701) (lf 2072701))) (node (node (lf 7822230218758660702340) (lf 109964250382408) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115557187757) (lf 1080969474154692636) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010313297) (lf 138554572243040) (lf 70925010313297) (lf 70925010313297)) (lf 141304359002353)) (node (node (lf 10551960965571011592206) (lf 1135014320561684532) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11953868501719538221060) (lf 125355869667428) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16846266603) (lf 1153057307581481030) (lf 16846266603) (lf 16846266603)) (lf 3375413)) (node (node (lf 15503581351) (lf 1117010364661170262) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 900818893063913524) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 120959567364166) (lf 2007267) (lf 2007267)) (lf 3539297))) (node (node (node (lf 145140366901254) (lf 954848892238331932) (lf 145140366901254) (lf 145140366901254)) (node (lf 1368215) (lf 1116976278525444120) (lf 1368215) (lf 1368215)) (node (lf 6376087579) (lf 8412670162993851039802) (lf 6376087579) (lf 6376087579)) (node (lf 141304224719037) (lf 9445804936808404729936) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7895918115861830975622) (lf 138551552704636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139100905906333) (lf 1135039057962696732) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852630117) (lf 9933086740) (lf 7852630117) (lf 7852630117)) (lf 3227907)) (node (node (lf 1302685) (lf 1135009370007896122) (lf 1302685) (lf 1302685)) (node (lf 98531217785703672605851654) (lf 837768498012176436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507057823917) (lf 129751902421006) (lf 132507057823917) (lf 132507057823917)) (lf 3350935)) (node (node (lf 12617883812) (lf 138551552344160) (lf 12617883812) (lf 12617883812)) (node (lf 132505178579145) (lf 1116998272247857216) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121131093) (lf 140752387571806) (lf 8121131093) (lf 8121131093)) (lf 3506547)))) (node (node (node (node (lf 548883) (lf 3506559) (lf 548883) (lf 548883)) (node (lf 20401618990) (lf 136355549569144) (lf 20401618990) (lf 20401618990)) (node (lf 121510330785989) (lf 138554572636284) (lf 121510330785989) (lf 121510330785989)) (node (lf 1040503) (lf 7231817312605183361044) (lf 1040503) (lf 1040503))) (node (node (lf 14161191059) (lf 810734803673841694) (lf 14161191059) (lf 14161191059)) (node (lf 9150449853405299277976) (lf 1116985077034582044) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492372788973043740) (lf 1135012667535917120) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 115457138711701987074490430)) (node (node (lf 120409073901723) (lf 138551552737404) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575583) (lf 1144008873956327454) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 16577593424) (lf 1892455) (lf 1892455)) (lf 3424537)) (node (node (lf 99517413499043) (lf 954873085252239432) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399367) (lf 1035937876733116488) (lf 14027399367) (lf 14027399367)) (node (lf 132507192090855) (lf 122056126218266) (lf 132507192090855) (lf 132507192090855)) (lf 3260747))) (node (node (node (lf 1597587) (lf 878307490654584856) (lf 1597587) (lf 1597587)) (node (lf 93091568025198314593337364) (lf 94569275523096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038151) (lf 8412553066105004310580) (lf 14967038151) (lf 14967038151)) (node (lf 8523833403) (lf 8117504225823265783834) (lf 8523833403) (lf 8523833403))) (node (node (lf 99516339626131) (lf 1144021518340046878) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723839311931) (lf 1080962877084827676) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424664121374) (lf 1080990367828721736) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023841377)) (node (node (lf 14832345243) (lf 900827139937992756) (lf 14832345243) (lf 14832345243)) (node (lf 17248559293) (lf 954849988864278558) (lf 17248559293) (lf 17248559293)) (node (lf 8121000009) (lf 936847139119169562) (lf 8121000009) (lf 8121000009)) (lf 3326245)) (node (node (lf 8412526037914533249156) (lf 116561319559252) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925339) (lf 1135032461698236516) (lf 1925339) (lf 1925339)) (node (lf 141303419347153) (lf 122058407919676) (lf 141303419347153) (lf 141303419347153)) (lf 3178845))) (node (node (node (lf 188423) (lf 92369446854684) (lf 188423) (lf 188423)) (node (lf 93696104730989123072213014) (lf 837753100017549336) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 136353804878024) (lf 1135006070466150452) (lf 136353804878024) (lf 136353804878024)) (node (lf 70926889361469) (lf 8707854102468317904964) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 2080579607) (lf 11275427936) (lf 2080579607) (lf 2080579607)) (node (lf 103916399599773) (lf 1080973872201269276) (lf 103916399599773) (lf 103916399599773)) (node (lf 1585337444088905808) (lf 1144052852273938528) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 141304358904001)) (node (node (lf 10671579279) (lf 900822189384204346) (lf 10671579279) (lf 10671579279)) (node (lf 125908377215173) (lf 810743601713020974) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941613) (lf 1153035865829670992) (lf 1941613) (lf 1941613)) (lf 3522869)) (node (node (lf 101166412513444) (lf 1144031966183538774) (lf 101166412513444) (lf 101166412513444)) (node (lf 7449731143) (lf 1116991675178090548) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 140750776959046) (lf 2023635) (lf 2023635)) (lf 3309929))) (node (node (node (lf 1171471) (lf 1026906486276390940) (lf 1171471) (lf 1171471)) (node (lf 4362543157) (lf 756691609286066204) (lf 4362543157) (lf 4362543157)) (node (lf 14832853147) (lf 1116994970223116346) (lf 14832853147) (lf 14832853147)) (lf 139104664527069)) (node (node (lf 1253527) (lf 102266125246522) (lf 1253527) (lf 1253527)) (node (lf 9298023808194401632412) (lf 9372080982320913285148) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6778560549) (lf 12013830180) (lf 6778560549) (lf 6778560549)) (lf 3514795)) (node (node (lf 1581215) (lf 954870336271843392) (lf 1581215) (lf 1581215)) (node (lf 1035945575462789314) (lf 1116991674909655092) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104127590605) (lf 90169885884436) (lf 139104127590605) (lf 139104127590605)) (lf 3522881)) (node (node (lf 129754989961380) (lf 1035953271707844708) (lf 129754989961380) (lf 129754989961380)) (node (lf 5839167571) (lf 1026930677746794568) (lf 5839167571) (lf 5839167571)) (node (lf 8389566517) (lf 5682263785514463297550) (lf 8389566517) (lf 8389566517)) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 3309953) (lf 1138821) (lf 1138821)) (node (lf 20401618990) (lf 139654084452478) (lf 20401618990) (lf 20401618990)) (node (lf 14832803989) (lf 1144052855360962684) (lf 14832803989) (lf 14832803989)) (node (lf 2089207) (lf 8117306064141126238228) (lf 2089207) (lf 2089207))) (node (node (lf 7748434236364146507923) (lf 900806796221415454) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559963) (lf 864785696924631068) (lf 105016045559963) (lf 105016045559963)) (node (lf 995415378645057692) (lf 1135039060378615872) (lf 995415378645057692) (lf 995415378645057692)) (lf 141304358887615)) (node (node (lf 8043618171440365453450) (lf 864786795295408174) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325179) (lf 810734800788160542) (lf 17114325179) (lf 17114325179)) (node (lf 131407143526599) (lf 16577708126) (lf 131407143526599) (lf 131407143526599)) (lf 3277083)) (node (node (lf 95119098552453) (lf 1026930675532202056) (lf 95119098552453) (lf 95119098552453)) (node (lf 745551) (lf 1144024267790205000) (lf 745551) (lf 745551)) (node (lf 140203907735727) (lf 107763145932836) (lf 140203907735727) (lf 140203907735727)) (lf 3211601))) (node (node (node (lf 172037) (lf 954870333587488792) (lf 172037) (lf 172037)) (node (lf 101716973625493) (lf 92369178066968) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 9297996781644673400884) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 7305793462074738245692) (lf 16980599003) (lf 16980599003))) (node (node (lf 117108525703317) (lf 95668787044398) (lf 117108525703317) (lf 117108525703317)) (node (lf 35738221977629) (lf 7379535384781250838556) (lf 35738221977629) (lf 35738221977629)) (node (lf 139652943790294) (lf 9372062992111659581512) (lf 139652943790294) (lf 139652943790294)) (lf 70927023611969)) (node (node (lf 12684861589) (lf 107214464090164) (lf 12684861589) (lf 12684861589)) (node (lf 565315) (lf 1116979577060327454) (lf 565315) (lf 565315)) (node (lf 197920146882632) (lf 1112497972765573188) (lf 197920146882632) (lf 197920146882632)) (lf 3309867)) (node (node (lf 6912598055) (lf 1117009268907638868) (lf 6912598055) (lf 6912598055)) (node (lf 14027432133) (lf 136355549347960) (lf 14027432133) (lf 14027432133)) (node (lf 140753663541456) (lf 108864805060676) (lf 140753663541456) (lf 140753663541456)) (lf 3342685))) (node (node (node (lf 10134610055) (lf 783712106397941788) (lf 10134610055) (lf 10134610055)) (node (lf 1515671) (lf 7379562404179991855128) (lf 1515671) (lf 1515671)) (node (lf 136353804779672) (lf 1135039059573309492) (lf 136353804779672) (lf 136353804779672)) (node (lf 114852565098911132447113276) (lf 8781587036667273412678) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10671562903) (lf 126455112622182) (lf 10671562903) (lf 10671562903)) (node (lf 106115557138589) (lf 963856088607408156) (lf 106115557138589) (lf 106115557138589)) (node (lf 15369789603) (lf 1117024664419237990) (lf 15369789603) (lf 15369789603)) (lf 141303956250817)) (node (node (lf 14966579351) (lf 107214866743354) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167502018) (lf 954858789789138990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1639378441399517284) (lf 84671925010446) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3506487)) (node (node (lf 3959808035) (lf 126456924258400) (lf 3959808035) (lf 3959808035)) (node (lf 7449731087) (lf 900822191598796858) (lf 7449731087) (lf 7449731087)) (node (lf 2056371) (lf 130855843250256) (lf 2056371) (lf 2056371)) (lf 3260781))) (node (node (node (lf 1216014783430770703) (lf 131951865454620) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120705081) (lf 711654509474201628) (lf 8120705081) (lf 8120705081)) (node (lf 14698569883) (lf 9150620990736868098106) (lf 14698569883) (lf 14698569883)) (lf 9445872513900345131228)) (node (node (lf 1515673) (lf 109964250415176) (lf 1515673) (lf 1515673)) (node (lf 4362592315) (lf 92369580720158) (lf 4362592315) (lf 4362592315)) (node (lf 130307497681061) (lf 12617932860) (lf 130307497681061) (lf 130307497681061)) (lf 3211529)) (node (node (lf 1581209) (lf 1026926277485690944) (lf 1581209) (lf 1581209)) (node (lf 1646665) (lf 1026922980896964666) (lf 1646665) (lf 1646665)) (node (lf 9298240007368016167116) (lf 114359142055956) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3227973)) (node (node (lf 385039) (lf 1117018065000661092) (lf 385039) (lf 385039)) (node (lf 14698602707) (lf 1135017068803883080) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 8191201123528620867598) (lf 16980582645) (lf 16980582645)) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 131404458745999) (lf 131956831969382) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132995625029) (lf 117659287683158) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549845) (lf 9445624756539425865742) (lf 16980549845) (lf 16980549845))) (node (node (lf 1704078) (lf 1134992877333479452) (lf 1704078) (lf 1704078)) (node (lf 16711622837) (lf 837761900137103388) (lf 16711622837) (lf 16711622837)) (node (lf 53332555767837) (lf 1080973874617188416) (lf 53332555767837) (lf 53332555767837)) (lf 9445872510601273245884)) (node (node (lf 10404368998033204142098) (lf 126456924831846) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228341791) (lf 1134999475678314526) (lf 4228341791) (lf 4228341791)) (node (lf 134705543946405) (lf 13288128563) (lf 134705543946405) (lf 134705543946405)) (lf 3211535)) (node (node (lf 15235063971) (lf 131954483134528) (lf 15235063971) (lf 15235063971)) (node (lf 598087) (lf 900825489865244736) (lf 598087) (lf 598087)) (node (lf 9298240007367613317292) (lf 140747421515796) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3211591))) (node (node (node (lf 1204359) (lf 878288798956634136) (lf 1204359) (lf 1204359)) (node (lf 1532083) (lf 1144052856904466556) (lf 1532083) (lf 1532083)) (node (lf 121510330671253) (lf 9371846805035894243374) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018101) (lf 8191291198819703324692) (lf 17249018101) (lf 17249018101))) (node (node (lf 46732801122323) (lf 1026907585788018718) (lf 46732801122323) (lf 46732801122323)) (node (lf 1126004373065261234) (lf 1135001674567352348) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1826911) (lf 9371909869724328706120) (lf 1826911) (lf 1826911)) (lf 9445881521099734106334)) (node (node (lf 51131384569883) (lf 1026916381881040942) (lf 51131384569883) (lf 51131384569883)) (node (lf 1581121) (lf 8486340030305348829214) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846502) (lf 1062947927880466446) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359007)) (node (node (lf 99517413499013) (lf 1117002668079775816) (lf 99517413499013) (lf 99517413499013)) (node (lf 1486246157188972610) (lf 16107503712) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1080995317913796782) (lf 129753378816036) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3391829))) (node (node (node (lf 4630814725) (lf 131954482806808) (lf 4630814725) (lf 4630814725)) (node (lf 134702322458773) (lf 1135001674298916888) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711868617) (lf 1080973873811882036) (lf 16711868617) (lf 16711868617)) (node (lf 16846250171) (lf 7674737355146901635140) (lf 16846250171) (lf 16846250171))) (node (node (lf 6641530511650192507012) (lf 107215269986368) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11658900734477227950108) (lf 7379562406379015110684) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 53332690051153) (lf 1144046260975550548) (lf 53332690051153) (lf 53332690051153)) (lf 14167680482238421467200)) (node (node (lf 1302559) (lf 1116991672963498036) (lf 1302559) (lf 1302559)) (node (lf 1859779) (lf 109962706878536) (lf 1859779) (lf 1859779)) (node (lf 1007723) (lf 936857586157355078) (lf 1007723) (lf 1007723)) (lf 3260721)) (node (node (lf 11745419427) (lf 1026938372113596502) (lf 11745419427) (lf 11745419427)) (node (lf 15906611405) (lf 1144052855092527228) (lf 15906611405) (lf 15906611405)) (node (lf 111830139851395718072385586) (lf 130855037943876) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3440993))) (node (node (node (lf 891803995751956615) (lf 878307490923020316) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1564839) (lf 9298113859841822457880) (lf 1564839) (lf 1564839)) (node (lf 8255152219) (lf 1080973874214535226) (lf 8255152219) (lf 8255152219)) (node (lf 139105067180221) (lf 9445732873716808532038) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10671546503) (lf 136350717272184) (lf 10671546503) (lf 10671546503)) (node (lf 103915996946589) (lf 1134992876326617116) (lf 103915996946589) (lf 103915996946589)) (node (lf 6778806341) (lf 16577052686) (lf 6778806341) (lf 6778806341)) (lf 1157564758855909568)) (node (node (lf 122608365592719) (lf 131954483085370) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630279) (lf 1116988376374771758) (lf 1630279) (lf 1630279)) (node (lf 139104127639725) (lf 114358739402766) (lf 139104127639725) (lf 139104127639725)) (lf 3506491)) (node (node (lf 163834346553390) (lf 136352529055840) (lf 163834346553390) (lf 163834346553390)) (node (lf 184723389923400) (lf 954868685662224448) (lf 184723389923400) (lf 184723389923400)) (node (lf 2007157) (lf 140752253354076) (lf 2007157) (lf 2007157)) (lf 3309935)))) (node (node (node (node (lf 286727) (lf 3383707) (lf 286727) (lf 286727)) (node (lf 130854635823246) (lf 1135033563021803622) (lf 130854635823246) (lf 130854635823246)) (node (lf 14832804051) (lf 138550008840288) (lf 14832804051) (lf 14832804051)) (node (lf 16443416757) (lf 8707863079980758712334) (lf 16443416757) (lf 16443416757))) (node (node (lf 5570207763) (lf 107213927727134) (lf 5570207763) (lf 5570207763)) (node (lf 12416524441) (lf 1026913084487008284) (lf 12416524441) (lf 12416524441)) (node (lf 12839366271999406669852) (lf 1080980471687053376) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 115457138711704186634747998)) (node (node (lf 102814874558611) (lf 136350985707640) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341855) (lf 94568603975710) (lf 8523341855) (lf 8523341855)) (node (lf 1099004218327990436) (lf 13959299123) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3277077)) (node (node (lf 1315106069256880132) (lf 1135014321366990912) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 663625) (lf 954873083440300104) (lf 663625) (lf 663625)) (node (lf 13503516619794991923246) (lf 108861986488346) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3162443))) (node (node (node (lf 1335435) (lf 878300893584719896) (lf 1335435) (lf 1335435)) (node (lf 31339638464533) (lf 1080949682676662296) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248573974) (lf 7822257255745224917044) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 9445723839029763080212) (lf 2056315) (lf 2056315))) (node (node (lf 46732801187861) (lf 1134993976845107230) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548349) (lf 7084360458003596869660) (lf 1548349) (lf 1548349)) (node (lf 69825364418591) (lf 1144024264971386952) (lf 69825364418591) (lf 69825364418591)) (lf 9408965512754617893054)) (node (node (lf 1279072875734867988) (lf 837768496066019380) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12953575613) (lf 1080969474288910366) (lf 12953575613) (lf 12953575613)) (node (lf 8121016421) (lf 990873289868673044) (lf 8121016421) (lf 8121016421)) (lf 3195173)) (node (node (lf 6641602578041397330052) (lf 1144024265844047944) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679499) (lf 1035953269895905380) (lf 1679499) (lf 1679499)) (node (lf 141303419363565) (lf 108864268189756) (lf 141303419363565) (lf 141303419363565)) (lf 3424599))) (node (node (node (lf 107763146588293) (lf 1135014318682636312) (lf 107763146588293) (lf 107763146588293)) (node (lf 9002839869819446395028) (lf 7379535382582227583000) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295834777) (lf 1080980470881746996) (lf 14295834777) (lf 14295834777)) (node (lf 70926889607261) (lf 8191291225207982391364) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 7822230220957683957892) (lf 116559507972180) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 139101174472891) (lf 9298023790048298139676) (lf 139101174472891) (lf 139101174472891)) (node (lf 1585320401457348688) (lf 139654083887200) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304359002305)) (node (node (lf 10551960982613777399830) (lf 1144021519816441908) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940559313576148996) (lf 16107536552) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943843) (lf 990906279244038224) (lf 16040943843) (lf 16040943843)) (lf 3391797)) (node (node (lf 15503515783) (lf 1117010368419266646) (lf 15503515783) (lf 15503515783)) (node (lf 7449747535) (lf 954862088592457780) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 122059079008326) (lf 2007251) (lf 2007251)) (lf 3539301))) (node (node (node (lf 145140366901252) (lf 954870333855924252) (lf 145140366901252) (lf 145140366901252)) (node (lf 2023591) (lf 1134990677303361560) (lf 2023591) (lf 2023591)) (node (lf 14967087323) (lf 8486457139288823463994) (lf 14967087323) (lf 14967087323)) (node (lf 141304224653533) (lf 8707863122861712195676) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1253401) (lf 139649252155518) (lf 1253401) (lf 1253401)) (node (lf 7084401006900703232156) (lf 1144046257217454108) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7315693637) (lf 16577101844) (lf 7315693637) (lf 7315693637)) (lf 3318163)) (node (node (lf 12953313437) (lf 1135014320964337722) (lf 12953313437) (lf 12953313437)) (node (lf 98531217821732469624815622) (lf 900818892795478068) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091597) (lf 130851414065166) (lf 139104396091597) (lf 139104396091597)) (lf 3375425)) (node (node (lf 15839109284) (lf 139647305891936) (lf 15839109284) (lf 15839109284)) (node (lf 16174948557) (lf 1135012670757371968) (lf 16174948557) (lf 16174948557)) (node (lf 8121131061) (lf 130857722298476) (lf 8121131061) (lf 8121131061)) (lf 3539315)))) (node (node (node (node (lf 548899) (lf 3539327) (lf 548899) (lf 548899)) (node (lf 20401618990) (lf 138554572365948) (lf 20401618990) (lf 20401618990)) (node (lf 121510330785941) (lf 139654084264062) (lf 121510330785941) (lf 121510330785941)) (node (lf 974951) (lf 8117261028144852451348) (lf 974951) (lf 974951))) (node (node (lf 10403111059) (lf 878300893987373086) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 1134999475544096796) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 1144019866924875840) (lf 139103053766869) (lf 139103053766869)) (lf 141304358985967)) (node (node (lf 6862900449933387776138) (lf 139649520590974) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114341567) (lf 783713203023888414) (lf 17114341567) (lf 17114341567)) (node (lf 6913024071) (lf 14765416540) (lf 6913024071) (lf 6913024071)) (lf 3490073)) (node (node (lf 125905692565667) (lf 963880284506996808) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399365) (lf 131954818482248) (lf 14027399365) (lf 14027399365)) (node (lf 140203907735787) (lf 129752707727386) (lf 140203907735787) (lf 140203907735787)) (lf 3293515))) (node (node (node (lf 1597603) (lf 900803497686532120) (lf 1597603) (lf 1597603)) (node (lf 93091568007182266614972436) (lf 783718704340123672) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967038103) (lf 8486340042399976734772) (lf 14967038103) (lf 14967038103)) (node (lf 8255266875) (lf 8191291202118238208026) (lf 8255266875) (lf 8255266875))) (node (node (lf 117108525670547) (lf 11544101003) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064504349) (lf 9150395794262824747036) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424395685918) (lf 1117024662405972040) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023841345)) (node (node (lf 103914386186389) (lf 954862086377865268) (lf 103914386186389) (lf 103914386186389)) (node (lf 17248559289) (lf 963857188119035934) (lf 17248559289) (lf 17248559289)) (node (lf 197920146899044) (lf 936847139790258212) (lf 197920146899044) (lf 197920146899044)) (lf 3162411)) (node (node (lf 8412526040113556504708) (lf 1026937272601968724) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794187) (lf 1144039660952993892) (lf 1794187) (lf 1794187)) (node (lf 140753663541484) (lf 129754989428796) (lf 140753663541484) (lf 140753663541484)) (lf 3195229))) (node (node (node (lf 319495) (lf 107213659275292) (lf 319495) (lf 319495)) (node (lf 1515699) (lf 8486340027006813945880) (lf 1515699) (lf 1515699)) (node (lf 117661972889752) (lf 1080989266974900276) (lf 117661972889752) (lf 117661972889752)) (node (lf 68726792364093) (lf 9445732872617296904260) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838675991) (lf 13087604832) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021037) (lf 9298059818845317169180) (lf 139100906021037) (lf 139100906021037)) (node (lf 6913040483) (lf 1080990369707769956) (lf 6913040483) (lf 6913040483)) (lf 141304224751857)) (node (node (lf 12819095707) (lf 900827140340645946) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 837765199477293102) (lf 125908377247941) (lf 125908377247941)) (node (lf 1639378441399517284) (lf 1071978769118249054) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3359031)) (node (node (lf 11342758052) (lf 125353654517856) (lf 11342758052) (lf 11342758052)) (node (lf 5302181903) (lf 1135006073687605300) (lf 5302181903) (lf 5302181903)) (node (lf 2023603) (lf 120960238452816) (lf 2023603) (lf 2023603)) (lf 3178861))) (node (node (node (lf 1215997190170861574) (lf 1026927927893983260) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 3825639449) (lf 774706007795548188) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 1135009369001033786) (lf 14967070931) (lf 14967070931)) (lf 139104664527037)) (node (node (lf 12416393365) (lf 107214867365946) (lf 12416393365) (lf 12416393365)) (node (lf 9298010295745849426076) (lf 94569275572254) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 64328208785445) (lf 11006828580) (lf 64328208785445) (lf 64328208785445)) (lf 3547567)) (node (node (lf 1286297) (lf 963877535526600768) (lf 1286297) (lf 1286297)) (node (lf 963880284776317062) (lf 900822191330361402) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104127590573) (lf 103364025614356) (lf 139104127590573) (lf 139104127590573)) (lf 3547567)) (node (node (lf 1433647) (lf 131956697292900) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 1035937877001551944) (lf 14430150867) (lf 14430150867)) (node (lf 7852564565) (lf 8117234003248553295886) (lf 7852564565) (lf 7852564565)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 3342721) (lf 1204357) (lf 1204357)) (node (lf 2490432) (lf 1135043454868357240) (lf 2490432) (lf 2490432)) (node (lf 16443416773) (lf 9297969756748374245422) (lf 16443416773) (lf 16443416773)) (node (lf 2023655) (lf 7231970434992514236436) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 900827138461597726) (lf 1220629) (lf 1220629)) (node (lf 138001528627387) (lf 900814493943660572) (lf 138001528627387) (lf 138001528627387)) (node (lf 1135028616763703452) (lf 1144046259633373248) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304358756543)) (node (node (lf 8043618172539877081226) (lf 900815592314437678) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819226783) (lf 1080962877219045406) (lf 12819226783) (lf 12819226783)) (node (lf 131407143526567) (lf 15839158380) (lf 131407143526567) (lf 131407143526567)) (lf 3293467)) (node (node (lf 125905692598437) (lf 1026930679290298440) (lf 125905692598437) (lf 125905692598437)) (node (lf 876623) (lf 116559507619924) (lf 876623) (lf 876623)) (node (lf 131407411994799) (lf 108862657576996) (lf 131407411994799) (lf 131407411994799)) (lf 3244369))) (node (node (node (lf 303109) (lf 83572212629528) (lf 303109) (lf 303109)) (node (lf 134702591025317) (lf 1035920283473330200) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 7822284277342989189172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 8117450201319434911804) (lf 16980598971) (lf 16980598971))) (node (node (lf 99516071190661) (lf 98967321927732) (lf 99516071190661) (lf 99516071190661)) (node (lf 68723839311925) (lf 837755299040804892) (lf 68723839311925) (lf 68723839311925)) (node (lf 122610177982622) (lf 9372081006510169096264) (lf 122610177982622) (lf 122610177982622)) (lf 70926889590881)) (node (node (lf 14832345237) (lf 1026919680415924276) (lf 14832345237) (lf 14832345237)) (node (lf 581699) (lf 1134993975838244894) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 936856486645727300) (lf 1925227) (lf 1925227)) (lf 3326251)) (node (node (lf 11342766243) (lf 1135023663659057236) (lf 11342766243) (lf 11342766243)) (node (lf 14832771277) (lf 138554572603516) (lf 14832771277) (lf 14832771277)) (node (lf 140753663525072) (lf 114362363281476) (lf 140753663525072) (lf 140753663525072)) (lf 3162463))) (node (node (node (lf 11208351879) (lf 878297595318222876) (lf 11208351879) (lf 11208351879)) (node (lf 2023609) (lf 7822284261949826400280) (lf 2023609) (lf 2023609)) (node (lf 136353670561944) (lf 1144046258828066868) (lf 136353670561944) (lf 136353670561944)) (node (lf 141304224768237) (lf 9445669823322025230406) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10268893319) (lf 126456924799078) (lf 10268893319) (lf 10268893319)) (node (lf 139101174472885) (lf 9371909845535072895004) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772475619) (lf 1135043461646352504) (lf 15772475619) (lf 15772475619)) (lf 1157564759124410608)) (node (node (lf 12819095695) (lf 1026922978950807610) (lf 12819095695) (lf 12819095695)) (node (lf 7822338331541218279556) (lf 95668786692142) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 200119438647396) (lf 90169483231246) (lf 200119438647396) (lf 200119438647396)) (lf 3522871)) (node (node (lf 7181033507) (lf 16107266144) (lf 7181033507) (lf 7181033507)) (node (lf 1712209) (lf 102266124894266) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 140751448047696) (lf 1859795) (lf 1859795)) (lf 3309933))) (node (node (node (lf 11745222791) (lf 131951864864796) (lf 11745222791) (lf 11745222791)) (node (lf 8120639513) (lf 1080950782456741916) (lf 8120639513) (lf 8120639513)) (node (lf 16846119067) (lf 1117024661466447930) (lf 16846119067) (lf 16846119067)) (lf 9445872513900345131196)) (node (node (lf 1269787) (lf 11543863392) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 1026913084621226014) (lf 4362592303) (lf 4362592303)) (node (lf 125909316706469) (lf 13153894451) (lf 125909316706469) (lf 125909316706469)) (lf 3227913)) (node (node (lf 105563720745112) (lf 1026927930309902400) (lf 105563720745112) (lf 105563720745112)) (node (lf 4899528773) (lf 1035930180151722042) (lf 4899528773) (lf 4899528773)) (node (lf 9298240007368016167084) (lf 120956211920916) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3260741)) (node (node (lf 909359) (lf 1135032459752079460) (lf 909359) (lf 909359)) (node (lf 14430134419) (lf 1144024268058640456) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 7305793436785970806798) (lf 16712114405) (lf 16712114405)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 286725) (lf 286725)) (node (lf 104465350049934) (lf 1117019160754192486) (lf 104465350049934) (lf 104465350049934)) (node (lf 51132995510293) (lf 1144031964640034902) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549813) (lf 8191345238716696985614) (lf 16980549813) (lf 16980549813))) (node (node (lf 1204243) (lf 1135014318951071772) (lf 1204243) (lf 1204243)) (node (lf 12953526441) (lf 900812294920405020) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057693) (lf 9150485886046581620800) (lf 68725987057693) (lf 68725987057693)) (lf 2089087)) (node (node (lf 10404369013426366930962) (lf 16107536523) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8523341883) (lf 810742501530304542) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820260036) (lf 13289021510) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244303)) (node (node (lf 1017911383462019235) (lf 1116998270033264704) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 5436416069) (lf 105564391342144) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 90170288537626) (lf 1957999) (lf 1957999)) (lf 3227975))) (node (node (node (lf 1335431) (lf 92369178419224) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 6862891440528599253016) (lf 1466531) (lf 1466531)) (node (lf 9003002017000365523092) (lf 131953073061934) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114361) (lf 8191345242015231868948) (lf 16712114361) (lf 16712114361))) (node (node (lf 29139004497941) (lf 1035914785042776094) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029082) (lf 1144008873822109724) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 131954817892424) (lf 69825498701911) (lf 69825498701911)) (lf 9445881521099734106302)) (node (node (lf 51131384569877) (lf 131954482987054) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362592317) (lf 9150422816960100646942) (lf 4362592317) (lf 4362592317)) (node (lf 1108012517094375590) (lf 1071955127135223822) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408159)) (node (node (lf 125906229502117) (lf 1117002671837872200) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679555) (lf 136350717116512) (lf 1679555) (lf 1679555)) (node (lf 1144046262788374702) (lf 130852890460196) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3490133))) (node (node (node (lf 11074183301) (lf 1116976279800709144) (lf 11074183301) (lf 11074183301)) (node (lf 6936804533563976614036) (lf 6862999526919656341528) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430052505) (lf 9298059832039456702516) (lf 14430052505) (lf 14430052505)) (node (lf 16846119099) (lf 8117459212916736180292) (lf 16846119099) (lf 16846119099))) (node (node (lf 7822122132367603810436) (lf 109962438205512) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11658900736126696718364) (lf 7822284264148849655836) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 70925010329693) (lf 131955757416534) (lf 70925010329693) (lf 70925010329693)) (lf 14167680482238421270592)) (node (node (lf 52228882915343) (lf 1116999922052169780) (lf 52228882915343) (lf 52228882915343)) (node (lf 1613893) (lf 116559776645204) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 1112503470458011718) (lf 16040960235) (lf 16040960235)) (lf 3309873)) (node (node (lf 15503515811) (lf 1035945575126450262) (lf 15503515811) (lf 15503515811)) (node (lf 1062970472298815684) (lf 837768498280611892) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 2023669) (lf 140750642741316) (lf 2023669) (lf 2023669)) (lf 3490145))) (node (node (node (lf 145137145528324) (lf 900805696709787676) (lf 145137145528324) (lf 145137145528324)) (node (lf 1564823) (lf 9298122867041077215256) (lf 1564823) (lf 1564823)) (node (lf 6241869851) (lf 9298059835337991585850) (lf 6241869851) (lf 6241869851)) (node (lf 139105067049149) (lf 8191345275000580702288) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429708439) (lf 136352529449080) (lf 14429708439) (lf 14429708439)) (node (lf 139100905971885) (lf 1144000075715575836) (lf 139100905971885) (lf 139100905971885)) (node (lf 6778806309) (lf 9932529684) (lf 6778806309) (lf 6778806309)) (lf 1157563659344281792)) (node (node (lf 8191210140077751713934) (lf 1116994971498381370) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 56630687899719) (lf 1135002774884286510) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104396091621) (lf 120955809267726) (lf 139104396091621) (lf 139104396091621)) (lf 3195197)) (node (node (lf 163834346553378) (lf 138547794247776) (lf 163834346553378) (lf 163834346553378)) (node (lf 184724396580942) (lf 105564659777600) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389599349) (lf 129757271130206) (lf 8389599349) (lf 8389599349)) (lf 3342703)))) (node (node (node (node (lf 548871) (lf 3408255) (lf 548871) (lf 548871)) (node (lf 1071961176664227982) (lf 1144040762276560998) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916741) (lf 139649520484448) (lf 14295916741) (lf 14295916741)) (node (lf 9298276040562678857908) (lf 9445732842930482954254) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10134659219) (lf 783713205909569566) (lf 10134659219) (lf 10134659219)) (node (lf 16711622825) (lf 1035920283741765660) (lf 16711622825) (lf 16711622825)) (node (lf 105181121531399715726983196) (lf 131954281021504) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 115457138711704186634747966)) (node (node (lf 120407060603027) (lf 136352529481848) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575611) (lf 131952939352094) (lf 12953575611) (lf 12953575611)) (node (lf 9003074083391570215076) (lf 13960110160) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375385)) (node (node (lf 95119098552483) (lf 1144019867797536832) (lf 95119098552483) (lf 95119098552483)) (node (lf 114912455614661) (lf 109962437853256) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503584176538449985582) (lf 114359544709146) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3195211))) (node (node (node (lf 1597579) (lf 837753102903230488) (lf 1597579) (lf 1597579)) (node (lf 33538661720085) (lf 6862900447727854010392) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038163) (lf 7896044232040197341236) (lf 14967038163) (lf 14967038163)) (node (lf 8523849851) (lf 7674584209669826576410) (lf 8523849851) (lf 8523849851))) (node (node (lf 83418980840616371454885892) (lf 1135014319085289502) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026805) (lf 7379508363183486566428) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664186958) (lf 1080989268317077576) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 2105473)) (node (node (lf 10537361557) (lf 878307492533633076) (lf 10537361557) (lf 10537361557)) (node (lf 17248559295) (lf 900806793335734302) (lf 17248559295) (lf 17248559295)) (node (lf 6913040457) (lf 882803943590625306) (lf 6913040457) (lf 6913040457)) (lf 3227941)) (node (node (lf 8412526040113757855906) (lf 1144024269602144328) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1794243) (lf 131956697530468) (lf 1794243) (lf 1794243)) (node (lf 132507192107217) (lf 114361826410556) (lf 132507192107217) (lf 132507192107217)) (lf 3490135))) (node (node (node (lf 1105927) (lf 711654512359882780) (lf 1105927) (lf 1105927)) (node (lf 9002857884217955877012) (lf 7822257240352062128152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711852185) (lf 9298122882434240004148) (lf 16711852185) (lf 16711852185)) (node (lf 70926889492573) (lf 9445669822222513602628) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 7822230220957885309060) (lf 116561320149076) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103916399665325) (lf 7822320292945868685340) (lf 103916399665325) (lf 103916399665325)) (node (lf 1585337444088922204) (lf 1135043453861691488) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 141304358969585)) (node (node (lf 10551960982613777367054) (lf 864793392365174842) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11953940565910645915652) (lf 138550009200764) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846282987) (lf 1062963873282097232) (lf 16846282987) (lf 16846282987)) (lf 3424565)) (node (node (lf 8486285992611741450374) (lf 1135024763170685014) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465167) (lf 98967590010932) (lf 5436465167) (lf 5436465167)) (node (lf 2007219) (lf 129755660517446) (lf 2007219) (lf 2007219)) (lf 3178857))) (node (node (node (lf 1171595) (lf 85771235885084) (lf 1171595) (lf 1171595)) (node (lf 9076653869361316282518) (lf 9298194924635115274264) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853203) (lf 963872581281824826) (lf 14832853203) (lf 14832853203)) (node (lf 141304224653501) (lf 8781713150650979549278) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1261038683667218452) (lf 139651064332414) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9298023808194401697964) (lf 9298275991627431346204) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7315693605) (lf 12013748250) (lf 7315693605) (lf 7315693605)) (lf 3326211)) (node (node (lf 1302681) (lf 1144021520219095098) (lf 1302681) (lf 1302681)) (node (lf 98531217821735768159698950) (lf 1035926881616838708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091565) (lf 140747018862606) (lf 139104396091565) (lf 139104396091565)) (lf 3408193)) (node (node (lf 15839232173) (lf 139651063988320) (lf 15839232173) (lf 15839232173)) (node (lf 16174948553) (lf 1144019870012129344) (lf 16174948553) (lf 16174948553)) (node (lf 8389566565) (lf 140753327095916) (lf 8389566565) (lf 8389566565)) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211649) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2490414) (lf 138554572824700) (lf 2490414) (lf 2490414)) (node (lf 14832804037) (lf 1135043457082949752) (lf 14832804037) (lf 14832804037)) (node (lf 974935) (lf 9445426601454356086804) (lf 974935) (lf 974935))) (node (node (lf 14161207443) (lf 837756401438113822) (lf 14161207443) (lf 14161207443)) (node (lf 4094124059) (lf 810742501396086812) (lf 4094124059) (lf 4094124059)) (node (lf 139103053717661) (lf 1080990367291850816) (lf 139103053717661) (lf 139103053717661)) (lf 141304358985951)) (node (node (lf 8043492070650799079562) (lf 139651064365182) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 6862999530218191224862) (lf 12819325103) (lf 12819325103)) (node (lf 7449927751) (lf 16577691740) (lf 7449927751) (lf 7449927751)) (lf 3162395)) (node (node (lf 125906229436579) (lf 109960491696200) (lf 125906229436579) (lf 125906229436579)) (node (lf 114362699792580) (lf 1117002670025932872) (lf 114362699792580) (lf 114362699792580)) (node (lf 140203907735783) (lf 130852219371546) (lf 140203907735783) (lf 140203907735783)) (lf 3342667))) (node (node (node (lf 7158066364012550996100) (lf 900827138058944536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103916265447589) (lf 810740302104395800) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430036119) (lf 1080966177230372916) (lf 14430036119) (lf 14430036119)) (node (lf 17114833147) (lf 9445669799132769419290) (lf 17114833147) (lf 17114833147))) (node (node (lf 117110136283283) (lf 11544100931) (lf 117110136283283) (lf 117110136283283)) (node (lf 68723570860085) (lf 9297969746852769595420) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612375) (lf 1135039060915486792) (lf 140202699612375) (lf 140202699612375)) (lf 70927023808609)) (node (node (lf 121506572230805) (lf 954870335466537012) (lf 121506572230805) (lf 121506572230805)) (node (lf 1153027620231151800) (lf 1026907583170740254) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 197918938923080) (lf 882808893070671932) (lf 197918938923080) (lf 197918938923080)) (lf 3195179)) (node (node (lf 8412526040113757855876) (lf 131955624009812) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925259) (lf 131956831748198) (lf 1925259) (lf 1925259)) (node (lf 132507124990160) (lf 130854501072956) (lf 132507124990160) (lf 132507124990160)) (lf 3277149))) (node (node (node (lf 581639) (lf 94568470110236) (lf 581639) (lf 581639)) (node (lf 1564857) (lf 9150422813661565763608) (lf 1564857) (lf 1564857)) (node (lf 136353804877976) (lf 9298194940028278063156) (lf 136353804877976) (lf 136353804877976)) (node (lf 114852675792889672658419772) (lf 8117504250012521594950) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838725143) (lf 125355600994404) (lf 5838725143) (lf 5838725143)) (node (lf 139100906021021) (lf 9371846795140289593372) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504023779) (lf 1117024664285020260) (lf 15504023779) (lf 15504023779)) (lf 141304224751809)) (node (node (lf 14966579355) (lf 954865384912748602) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 864786797241565230) (lf 117111747289221) (lf 117111747289221)) (node (lf 200118431989860) (lf 1153043562411065438) (lf 200118431989860) (lf 200118431989860)) (lf 3408183)) (node (node (lf 12349415590) (lf 125357412614240) (lf 12349415590) (lf 12349415590)) (node (lf 7449862223) (lf 1144013272942362676) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 122059750096976) (lf 2056419) (lf 2056419)) (lf 3195245))) (node (node (node (lf 1216014782356905990) (lf 1035913685531148316) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 8120639541) (lf 6862900449926877265948) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 1144016568389992506) (lf 16846151899) (lf 16846151899)) (lf 139104664395965)) (node (node (lf 1253525) (lf 105564660129856) (lf 1253525) (lf 1253525)) (node (lf 9298023808193998979228) (lf 810740302507048990) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 107598678076771388835266596) (lf 16577232932) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3383707)) (node (node (lf 12953297049) (lf 105562445185088) (lf 12953297049) (lf 12953297049)) (node (lf 1035937878814244998) (lf 963872586113663034) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307497500845) (lf 107762072190996) (lf 130307497500845) (lf 130307497500845)) (lf 3178821)) (node (node (lf 385063) (lf 131956697751652) (lf 385063) (lf 385063)) (node (lf 14698586323) (lf 131954818515016) (lf 14698586323) (lf 14698586323)) (node (lf 7852564533) (lf 8117261024846317568014) (lf 7852564533) (lf 7852564533)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 702645114081869848) (lf 1335429) (lf 1335429)) (node (lf 434227) (lf 1135043458626453624) (lf 434227) (lf 434227)) (node (lf 14295802005) (lf 8412553062806469427246) (lf 14295802005) (lf 14295802005)) (node (lf 2023639) (lf 8117450179329202356244) (lf 2023639) (lf 2023639))) (node (node (lf 29138736029715) (lf 954870333990141982) (lf 29138736029715) (lf 29138736029715)) (node (lf 138001394393243) (lf 94568469757980) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135028616763637916) (lf 954873078608461896) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 140204578824415)) (node (node (lf 1286173) (lf 900827139535339566) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 7379535385880762466334) (lf 17114325167) (lf 17114325167)) (node (lf 127008828350631) (lf 16577822828) (lf 127008828350631) (lf 127008828350631)) (lf 3326235)) (node (node (lf 99517145063557) (lf 1035937878545055816) (lf 99517145063557) (lf 99517145063557)) (node (lf 745539) (lf 1135023665605214292) (lf 745539) (lf 745539)) (node (lf 140203773485231) (lf 114360215797796) (lf 140203773485231) (lf 140203773485231)) (lf 3260753))) (node (node (node (lf 565253) (lf 107212585041944) (lf 565253) (lf 565253)) (node (lf 103915996881045) (lf 131952670867480) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150857) (lf 864790090944610356) (lf 14430150857) (lf 14430150857)) (node (lf 17114816747) (lf 8781532987974186729532) (lf 17114816747) (lf 17114816747))) (node (node (lf 117110136316053) (lf 107214464679988) (lf 117110136316053) (lf 117110136316053)) (node (lf 68723839311901) (lf 8486340029205837201436) (lf 68723839311901) (lf 68723839311901)) (node (lf 139652943790238) (lf 131955623198804) (lf 139652943790238) (lf 139652943790238)) (lf 70926889590849)) (node (node (lf 14832607389) (lf 1026927929504596020) (lf 14832607389) (lf 14832607389)) (node (lf 1614019) (lf 95669055717422) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 1112511166905303108) (lf 7449976939) (lf 7449976939)) (lf 3178801)) (node (node (lf 11745435815) (lf 1135023667417153620) (lf 11745435815) (lf 11745435815)) (node (lf 15906513101) (lf 139654084231294) (lf 15906513101) (lf 15906513101)) (node (lf 1007733) (lf 120959433146436) (lf 1007733) (lf 1007733)) (lf 3318163))) (node (node (node (lf 13355835527) (lf 810733704162213916) (lf 13355835527) (lf 13355835527)) (node (lf 1564851) (lf 900803494800850968) (lf 1564851) (lf 1564851)) (node (lf 1794139) (lf 9298276004821570879540) (lf 1794139) (lf 1794139)) (node (lf 141304224768221) (lf 8191345269503022563398) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 14429659287) (lf 16107503755) (lf 14429659287) (lf 14429659287)) (node (lf 106115557073053) (lf 1035913683048071196) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504007331) (lf 1144050660901109880) (lf 15504007331) (lf 15504007331)) (lf 9482770506747171700928)) (node (node (lf 14966579343) (lf 1035930178205564986) (lf 14966579343) (lf 14966579343)) (node (lf 8412634141899923931268) (lf 1026916383827197998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507057873125) (lf 103363622961166) (lf 132507057873125) (lf 132507057873125)) (lf 3359035)) (node (node (lf 7181131823) (lf 16106913859) (lf 7181131823) (lf 7181131823)) (node (lf 53331750412361) (lf 131953878990906) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859763) (lf 122060555403356) (lf 1859763) (lf 1859763)) (lf 3342701))) (node (node (node (lf 11745353871) (lf 131954482839580) (lf 11745353871) (lf 11745353871)) (node (lf 12953526453) (lf 9371657643955939688476) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029675162) (lf 1135039059975962682) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513900345000124)) (node (node (lf 32437673631771) (lf 13087637600) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592287) (lf 1035920283875983390) (lf 4362592287) (lf 4362592287)) (node (lf 134706081079493) (lf 13154803780) (lf 134706081079493) (lf 134706081079493)) (lf 3293449)) (node (node (lf 1335331) (lf 1035933476740448320) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 131953878958138) (lf 4899528773) (lf 4899528773)) (node (lf 8855504637150434525356) (lf 122055723565076) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3293509)) (node (node (lf 7449468943) (lf 1135032463510175844) (lf 7449468943) (lf 7449468943)) (node (lf 14698569875) (lf 116559776055380) (lf 14698569875) (lf 14698569875)) (node (lf 16712114389) (lf 8117450176030667472910) (lf 16712114389) (lf 16712114389)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 548869) (lf 548869)) (node (lf 130854635823270) (lf 1117019164512288870) (lf 130854635823270) (lf 130854635823270)) (node (lf 12544308438262509879316) (lf 16107536480) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443547861) (lf 8781641049076476379150) (lf 16443547861) (lf 16443547861))) (node (node (lf 1543675923) (lf 1144021518205829148) (lf 1543675923) (lf 1543675923)) (node (lf 12953526425) (lf 954855490448949276) (lf 12953526425) (lf 12953526425)) (node (lf 68725718556701) (lf 9298059838636526469184) (lf 68725718556701) (lf 68725718556701)) (lf 70927023824991)) (node (node (lf 10404369013426501148690) (lf 16107536451) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4228243487) (lf 864785697058848798) (lf 4228243487) (lf 4228243487)) (node (lf 1099008066820260004) (lf 13288529990) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293455)) (node (node (lf 1351717) (lf 1116999922857476160) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 131954281611328) (lf 5436416069) (lf 5436416069)) (node (lf 69826438291503) (lf 103364428267546) (lf 69826438291503) (lf 69826438291503)) (lf 3293511))) (node (node (node (lf 1597575) (lf 107213659242520) (lf 1597575) (lf 1597575)) (node (lf 1466515) (lf 7084252369413516525592) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 1144046258425413678) (lf 1761367) (lf 1761367)) (node (lf 17249018041) (lf 8707854076080038838292) (lf 17249018041) (lf 17249018041))) (node (node (lf 46731190542357) (lf 1116979578335592478) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126003273486450842) (lf 783712103512260636) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690001951) (lf 1117002666804510792) (lf 53332690001951) (lf 53332690001951)) (lf 9445881521099733975230)) (node (node (lf 10478164998020038606868) (lf 1116988374428614702) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8657575997) (lf 9297996769550045495326) (lf 8657575997) (lf 8657575997)) (node (lf 1108016365720617126) (lf 1152999578523328526) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440927)) (node (node (lf 125905692565637) (lf 1135017066589290568) (lf 125905692565637) (lf 125905692565637)) (node (lf 1794253) (lf 138549740404832) (lf 1794253) (lf 1794253)) (node (lf 1144046262788341934) (lf 140748495257636) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 1116999920173121560) (lf 13221666949) (lf 13221666949)) (node (lf 9002857885867424759972) (lf 7084360455804573614104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711868569) (lf 9371846808334429126708) (lf 16711868569) (lf 16711868569)) (node (lf 9372081034554964132026) (lf 8781541999571487998020) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7822230220957885309074) (lf 109962437656643) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115557187765) (lf 864776896805077020) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329681) (lf 136355548954720) (lf 70925010329681) (lf 70925010329681)) (lf 141304359002361)) (node (node (lf 10551816850382935736334) (lf 1135006071473012788) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 55531042054213) (lf 11544100960) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906726115) (lf 1112510067527876678) (lf 15906726115) (lf 15906726115)) (lf 3326257)) (node (node (lf 11745419399) (lf 131955758227542) (lf 11745419399) (lf 11745419399)) (node (lf 5436465223) (lf 864790096044884020) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 114362497499206) (lf 2056437) (lf 2056437)) (lf 3514795))) (node (node (node (lf 145140366753796) (lf 900827138327379996) (lf 145140366753796) (lf 145140366753796)) (node (lf 2023615) (lf 131951596666904) (lf 2023615) (lf 2023615)) (node (lf 8255168603) (lf 9371846811632964010042) (lf 8255168603) (lf 8255168603)) (node (lf 141304224719085) (lf 8781650092559614853200) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642887) (lf 138549740527740) (lf 14429642887) (lf 14429642887)) (node (lf 139100905971869) (lf 1117024659453181980) (lf 139100905971869) (lf 139100905971869)) (node (lf 55531981545509) (lf 12013699092) (lf 55531981545509) (lf 55531981545509)) (lf 3195139)) (node (node (lf 10671595673) (lf 1116999922454822970) (lf 10671595673) (lf 10671595673)) (node (lf 98530627489893313900199942) (lf 1144009974139043886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507057823949) (lf 122055320911886) (lf 132507057823949) (lf 132507057823949)) (lf 3326269)) (node (node (lf 130304812884133) (lf 138546787385411) (lf 130304812884133) (lf 130304812884133)) (node (lf 184724396580936) (lf 131954281644096) (lf 184724396580936) (lf 184724396580936)) (node (lf 8121131109) (lf 130856782774366) (lf 8121131109) (lf 8121131109)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 1071961176664227982) (lf 136355549110392) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916693) (lf 136355549380728) (lf 14295916693) (lf 14295916693)) (node (lf 991351) (lf 9445804900524521013262) (lf 991351) (lf 991351))) (node (node (lf 10403094675) (lf 878297595452440606) (lf 10403094675) (lf 10403094675)) (node (lf 16711622809) (lf 131952670900252) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441861148) (lf 1116998268757999680) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 115457138711704186634616894)) (node (node (lf 120409073885339) (lf 138550008963196) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575599) (lf 1135001674701570078) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820014244) (lf 13959618640) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408153)) (node (node (lf 99517145063587) (lf 1144021520621748288) (lf 99517145063587) (lf 99517145063587)) (node (lf 13490512069) (lf 1026930677478359112) (lf 13490512069) (lf 13490512069)) (node (lf 13503584176538181550126) (lf 120956614574106) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3244363))) (node (node (node (lf 1335443) (lf 878304192119652376) (lf 1335443) (lf 1335443)) (node (lf 93091568025198314593337380) (lf 711652310450946072) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134471) (lf 837768493180338228) (lf 14430134471) (lf 14430134471)) (node (lf 8389615675) (lf 8191201130125690634266) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516071190675) (lf 1144001176099864606) (lf 99516071190675) (lf 99516071190675)) (node (lf 35738222026781) (lf 810733701276532764) (lf 35738222026781) (lf 35738222026781)) (node (lf 105784551419033653416149022) (lf 9371972920119112007752) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023841401)) (node (node (lf 12684861595) (lf 900818890849321012) (lf 12684861595) (lf 12684861595)) (node (lf 12953559225) (lf 9371846796239801221150) (lf 12953559225) (lf 12953559225)) (node (lf 8121016393) (lf 1112496870435356698) (lf 8121016393) (lf 8121016393)) (lf 3309861)) (node (node (lf 8412490009117514285188) (lf 116557561462868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925315) (lf 1117018063188721764) (lf 1925315) (lf 1925315)) (node (lf 141303419363537) (lf 120958896275516) (lf 141303419363537) (lf 141303419363537)) (lf 3539287))) (node (node (node (lf 122887) (lf 878288799225069596) (lf 122887) (lf 122887)) (node (lf 466967) (lf 7896044216647034552344) (lf 466967) (lf 466967)) (node (lf 16711753881) (lf 131953475715124) (lf 16711753881) (lf 16711753881)) (node (lf 70926889492541) (lf 8191345268403510935620) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1237015) (lf 117659019599958) (lf 1237015) (lf 1237015)) (node (lf 139100906021045) (lf 900805693824106524) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585337444088922192) (lf 1144050653250650208) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 141304358969537)) (node (node (lf 10671579287) (lf 878307492936286266) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 139649520828542) (lf 125907840344261) (lf 125907840344261)) (node (lf 1126030764565946594) (lf 1071971072536854608) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3506485)) (node (node (lf 101166412513444) (lf 1135024766928781398) (lf 101166412513444) (lf 101166412513444)) (node (lf 6375989319) (lf 131953476337716) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 130855172161606) (lf 2056439) (lf 2056439)) (lf 3211625))) (node (node (node (lf 1269899) (lf 107212853477404) (lf 1269899) (lf 1269899)) (node (lf 1515577) (lf 9298275989428408090648) (lf 1515577) (lf 1515577)) (node (lf 16846135515) (lf 131953878368314) (lf 16846135515) (lf 16846135515)) (lf 141304224522429)) (node (node (lf 10268893333) (lf 107214464712756) (lf 10268893333) (lf 10268893333)) (node (lf 9298023808194401697948) (lf 9372062967922403770396) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7852564517) (lf 11006271524) (lf 7852564517) (lf 7852564517)) (lf 3416479)) (node (node (lf 12953313433) (lf 900827140743299136) (lf 12953313433) (lf 12953313433)) (node (lf 127008023060679) (lf 131953476304948) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057627309) (lf 84672327663636) (lf 132507057627309) (lf 132507057627309)) (lf 3440961)) (node (node (lf 129754989961380) (lf 1035953267949748324) (lf 129754989961380) (lf 129754989961380)) (node (lf 131955422757064) (lf 109962706288712) (lf 131955422757064) (lf 131955422757064)) (node (lf 8389566549) (lf 140753461313646) (lf 8389566549) (lf 8389566549)) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 3277185) (lf 1106053) (lf 1106053)) (node (lf 20401618990) (lf 139654083993726) (lf 20401618990) (lf 20401618990)) (node (lf 16443482325) (lf 1144050656337707128) (lf 16443482325) (lf 16443482325)) (node (lf 2040055) (lf 7231862348601457147924) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 878307491057238046) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 837764099160358940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135028616763703500) (lf 1117024661869101120) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 141304358887647)) (node (node (lf 8043618172539944263818) (lf 837765197531136046) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 7379508364282998194206) (lf 12819325087) (lf 12819325087)) (node (lf 6912794663) (lf 14899634270) (lf 6912794663) (lf 6912794663)) (lf 3195163)) (node (node (lf 99517413531813) (lf 109964249792584) (lf 99517413531813) (lf 99517413531813)) (node (lf 647235) (lf 1135017068535447624) (lf 647235) (lf 647235)) (node (lf 132507192058031) (lf 140747824168986) (lf 132507192058031) (lf 132507192058031)) (lf 3178833))) (node (node (node (lf 1089541) (lf 954846693215076376) (lf 1089541) (lf 1089541)) (node (lf 103916265447573) (lf 837761899868667928) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631495) (lf 9150422829054728552500) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980599019) (lf 8117504231320823922724) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516339658901) (lf 13087637672) (lf 99516339658901) (lf 99516339658901)) (node (lf 68723570860061) (lf 7084387479601361141788) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699579551) (lf 1144046260170244168) (lf 140202699579551) (lf 140202699579551)) (lf 70927023808577)) (node (node (lf 121508719730843) (lf 98965375418420) (lf 121508719730843) (lf 121508719730843)) (node (lf 1597507) (lf 131951999320094) (lf 1597507) (lf 1597507)) (node (lf 197920146899016) (lf 1112496872717058108) (lf 197920146899016) (lf 197920146899016)) (lf 3244331)) (node (node (lf 1368103) (lf 1117009265149542484) (lf 1368103) (lf 1368103)) (node (lf 1053962173263921290) (lf 1117019162700349542) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 1153054011731837136) (lf 140750105870396) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3293533))) (node (node (node (lf 4764852231) (lf 107213927710748) (lf 4764852231) (lf 4764852231)) (node (lf 1515687) (lf 9297996766251510611992) (lf 1515687) (lf 1515687)) (node (lf 1117010369560772760) (lf 1117024661063794740) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 114852675792889672658288700) (lf 8191291226307494019142) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893331) (lf 125357413171300) (lf 10268893331) (lf 10268893331)) (node (lf 106115557138605) (lf 1080980469271134236) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772459235) (lf 1135039062794535012) (lf 15772459235) (lf 15772459235)) (lf 141304224686273)) (node (node (lf 10671546511) (lf 102263910301754) (lf 10671546511) (lf 10671546511)) (node (lf 125908377182341) (lf 900815594260594734) (lf 125908377182341) (lf 125908377182341)) (node (lf 200119438647402) (lf 81373390077966) (lf 200119438647402) (lf 200119438647402)) (lf 3424567)) (node (node (lf 12349415588) (lf 126453166162016) (lf 12349415588) (lf 12349415588)) (node (lf 6375989263) (lf 864793394579767354) (lf 6375989263) (lf 6375989263)) (node (lf 2056403) (lf 129756331606096) (lf 2056403) (lf 2056403)) (lf 3244397))) (node (node (node (lf 1216014783430647814) (lf 1035935127148740636) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4362543129) (lf 7895918118056491204636) (lf 4362543129) (lf 4362543129)) (node (lf 14967070875) (lf 1080989267377553466) (lf 14967070875) (lf 14967070875)) (lf 139104127525053)) (node (node (lf 12416393365) (lf 107215270019136) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 837761900271321118) (lf 1564735) (lf 1564735)) (node (lf 130307497681093) (lf 12616958003) (lf 130307497681093) (lf 130307497681093)) (lf 3178761)) (node (node (lf 1581213) (lf 107215269396544) (lf 1581213) (lf 1581213)) (node (lf 1035945575395639430) (lf 102265856458810) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127393965) (lf 108861583835156) (lf 139104127393965) (lf 139104127393965)) (lf 3195205)) (node (node (lf 516143) (lf 1117018061242564708) (lf 516143) (lf 516143)) (node (lf 14295916691) (lf 1117002670294368328) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 9445426598155821203470) (lf 7852433461) (lf 7852433461)) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 878287699444989976) (lf 1597573) (lf 1597573)) (node (lf 483379) (lf 1144050654123114616) (lf 483379) (lf 483379)) (node (lf 16443416725) (lf 9150422825756193669166) (lf 16443416725) (lf 16443416725)) (node (lf 2039929) (lf 8707745989688981749780) (lf 2039929) (lf 2039929))) (node (node (lf 46730922074131) (lf 86870747512862) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001528610971) (lf 131952939335708) (lf 138001528610971) (lf 138001528610971)) (node (lf 9298154428528259072156) (lf 9298113886230101524552) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 140204578824383)) (node (node (lf 33537051025429) (lf 95666840535086) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325151) (lf 7822257243650597011486) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 15973376110) (lf 131407143297191) (lf 131407143297191)) (lf 3440925)) (node (node (lf 125906229469349) (lf 131954817695811) (lf 125906229469349) (lf 125906229469349)) (node (lf 876611) (lf 125355600674912) (lf 876611) (lf 876611)) (node (lf 140203773452463) (lf 120957285662756) (lf 140203773452463) (lf 140203773452463)) (lf 3293521))) (node (node (node (lf 2483200005) (lf 1026904287253135384) (lf 2483200005) (lf 2483200005)) (node (lf 134702859460773) (lf 1116985076766146584) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711868629) (lf 7822320306140008218676) (lf 16711868629) (lf 16711868629)) (node (lf 17114816731) (lf 9445615774628938547260) (lf 17114816731) (lf 17114816731))) (node (node (lf 117110136348821) (lf 102265856811066) (lf 117110136348821) (lf 117110136348821)) (node (lf 68723570810909) (lf 9150422815860589019164) (lf 68723570810909) (lf 68723570810909)) (node (lf 139652943757470) (lf 1135023662652194900) (lf 139652943757470) (lf 139652943757470)) (lf 70926889394241)) (node (node (lf 121508719730837) (lf 1035935128759353396) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630403) (lf 98967590600756) (lf 1630403) (lf 1630403)) (node (lf 893035) (lf 1062957276212330564) (lf 893035) (lf 893035)) (lf 3211569)) (node (node (lf 11342766215) (lf 1144030866671910996) (lf 11342766215) (lf 11342766215)) (node (lf 14832738501) (lf 1135043456814514296) (lf 14832738501) (lf 14832738501)) (node (lf 958547) (lf 122058944790596) (lf 958547) (lf 958547)) (lf 3375457))) (node (node (node (lf 13355901063) (lf 878300893853155356) (lf 13355901063) (lf 13355901063)) (node (lf 1466535) (lf 9298059816646293913624) (lf 1466535) (lf 1466535)) (node (lf 6376104027) (lf 864793389479493690) (lf 6376104027) (lf 6376104027)) (node (lf 141304224768189) (lf 9445723866517553774662) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10671546515) (lf 16107503683) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472877) (lf 131951865102364) (lf 139101174472877) (lf 139101174472877)) (node (lf 8634112179769926238370) (lf 1144052859924365436) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1157564759124410560)) (node (node (lf 14966841503) (lf 1035935129162006586) (lf 14966841503) (lf 14966841503)) (node (lf 8412670170696942895236) (lf 1035923583081955374) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507057873069) (lf 107761669537806) (lf 132507057873069) (lf 132507057873069)) (lf 3391803)) (node (node (lf 163831125229602) (lf 16107724896) (lf 163831125229602) (lf 163831125229602)) (node (lf 1513262256791076936) (lf 1135009372222488634) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1728691) (lf 129757136912476) (lf 1728691) (lf 1728691)) (lf 3211631))) (node (node (node (lf 783713206178758790) (lf 1116978478823964700) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12416622761) (lf 94569275555868) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 9298276008120105762874) (lf 1810525) (lf 1810525)) (lf 9445872513899808129212)) (node (node (lf 50031738724379) (lf 125355869429860) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523358271) (lf 131952670916638) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079461) (lf 13154312260) (lf 134706081079461) (lf 134706081079461)) (lf 3326217)) (node (node (lf 303139) (lf 1035935129564659776) (lf 303139) (lf 303139)) (node (lf 5436416071) (lf 1116994973444538426) (lf 5436416071) (lf 5436416071)) (node (lf 9298240007368015970476) (lf 129752305074196) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3342661)) (node (node (lf 7449468943) (lf 1144039659006836836) (lf 7449468943) (lf 7449468943)) (node (lf 8043744303020015894674) (lf 1117009267364134996) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114357) (lf 8781532962685419290638) (lf 16712114357) (lf 16712114357)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p29130 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6f410741ef83de238c0e681ef044209fc302824907660eac12386351e2219f247dc965129a1b044ab424783de0734110827f0c0a091c0cb891312161ad447d4f1188323c1e09d849883df07340f78eb38c2e0a3477b49db863a168a0f7c1cd03de26041428a0f1182285a4c0c9db141e1b044c04e2f8c023c420f7c1cd03de284e131825503a907be0e68a130c6a07bc1d983ab0056006471784990cfa1a0c300856d0366074a717ca130c6a186435286a703de05cc22d845508623c1c78e4a13839a3aec4bac9751d6507be0e6802b0032180c0f784950cfa1a0c2e7863514263cb44ba8285142e15942b681b3066a098c0e84a1793b61ad450b4a139c5e07320f7c60300de3b540e681ef142618d433d8f2b1e5b283c2b6890a9e5718647174a13839a284c7598f298c2e38be1468628942707341428a13143f185c3144a13850a0ecc03789e112ca250c43f8a1f05660cd418888a7097a12a407e8e2e90f303d406141ef8c0621e433e86830c6a07ba43cc8790c6a198450981ed11f5284e35a81ed122521e630188790cf63ca40f7c1ef0d6a284a794c1cd1d6f0a14460c313066921e64ba86350cf621e40f7c9db0ada23ea0e6c8d1039a1b040f788c093d7052c1288eb70e4d25d64ba89ea83df05e40f74f27824a363a3a8c3191e3d1bce3798750846308741184f258c3218d435147a390061e8a791c22105b609f430282489e43186c4624f1f80de23761118641055119fe0f6802b003215a40d881e883df23440f781cd0d7619fc47388b311ba0b7c2b68682939b034c06889cd1dda22aa78dc6790b5a020a4c6c0ab090603f4709467f839a1b0435a81ef0c3e3c2447a8981131a15b431a867f0cf20ba430184551dda05ea4f5c98d0d8227aa78bc76f1e1b1fd43f9485580da3c620f7c1cd10aa0eac1d9849709323c340bb81ef1e2e23ea0f7c02b00321b0443c88f50c0a180433881b103dd3c3617082e91e193c2e38987f6849b08841264855839a106420b88551e163c6c46886c1118125d635a86b712e93c761f685ba9e370b7c4594f198b320822789c6350cf5215642a88fb1e263c2478bcf1513b53c4e0158019131207a40f681b10ad2276a42ac3b307561aec35a88791312215408e849d142618d433d88b3005600640f485730361284e50b8f1512252626110827d049121e6789898890ab284c24a887910aa3c562b681ec942700ac00c890f142607a40f6856903613c4e35a86c1131a23d44c086350ada19ea788c5650cf53c3e16d82e51e1b23d436088fa9e17234435d88e69e1326244f286bd12e9262635d86c113113c1e1d5802d003215942d6836107293c16174890a9ddb0c7c7764f038d7e2782780c6050cf93bfe37987709dfb0b944854efb89aa1412388c7f50e213bb6037806d01ca3bb2771c27d06693a2e03683ed010523ae30b85fb118a095c31448e38c2e17fc141862891b302a407647a78f4e1bd4467c70d01d9232e3d6870e918b135429248bb8b2a149a3d6c8030e951d6632086a68de31bd43a9825086cb1d2c377870f01d9073603788e30c2e237446881cd11823b8c35c85f911d618a431a825304aa09bc14782830d4e1a9415488251176128c2cc8595117e087445c88d905f2184c0dc8365119e10fc25b88cb111202a406880ed08570944745870c86cb184c06982510eb21bc43d68e7b0856232c1b284491189073646888dd0c2e01bc0158021051218a42e385cd0bc617ec2fc85fd0bfe235447388cb11761ac410e88eb06261a9c35282a9094616642ca88bf11b20734317861309a609b40678433119e3a4e1f88e931cf53be60e485970a4d3bde2fc86289deb17641364ef38c6a1782778c60904953bbe1d9816d088e12ea389c6f10e253bb625b81649dd727841d989851d661afc30c8eea9cef088c73b4eeb943618d435186a5063e12ea774c2230c3219042f04ee785d20502772c221048d092e110824a9dc7239c46086bf11a139de3208e769dc31afc50d4edf80da020a76ec53f0aad3b6e40587a6841718d435242098412098c1054ed983020732385c7e10e153b5e2388114848b088412246838d06171c33f4ed5844618ec1534ed38baa141a768c22305413b3e30186808a1f186c0e284dd0a45142628485c90a1d3b3664b8cdb0d663372765c13b08461262764c6070a093b1e5f286b718193b1614581d49d8710c41b94ec19d5613ac3e8c77d0a6a1bae37587d09d7f1f5c75ec7ed0ef13aee14281d51d73098c19a4eb78fea1d5a75ac33f06e93ace50f89e10d722612758c7d50ffa1f3a0e9c1d304ae075a757c1c909aa148a74cc3831d313ab63fd87329d570ce4275803d06953aa63f087b49d4f0fd42f04ea58076019a39cc6eb0e713a8e2a283b68e5f1df43de872e9d4311cc2f04e9f8b5a15142be47358ffa1cd274ec1fd00ed39fe73f87349d3711dc1db4e9980aa019a74bc54103f6078274ac04309e2062a749c5c30f523a4640187e68f031fec3c04e8f8a7e1552746c2510e923a2e40587529d13015c03b4e8780ee3a161cd81e08e031fec3804e838ff61c52740c7171cff1ff4381472d8fda1cb273ec4810bde195a3e2c7c70f8939ee1f884289cf3186c0e0826c9cef0c641544e75863219041524cb38a5a32ca739c1c10a45037621d80dd08b539c60e0836f0a4939be0c681990069) (q (ReplayFast.packedGroup 6 0x349a6fcc4bd0d2e373a693c9d71b9d283e0ae80828e331f8438c49d782ba26de34b84bc8cd30a6c4db83cb079a275c507465f8cbe19a42f04d25840a16a250bc18703d5283e1d38431097612e434b815d1bfe0efc70349d787960f341ed83a7074a11fc1e28431071e12e41b883730c321a5c34d81cb00ba017c692826d01f22726313845886eb0724103429b936e0f1c1e483dd07960f341ed89d70536372c02e8d6686ab03d420e80c48537372c1df83a5071e0dcc1ba861d085e10d414d8355087e107420d8de70a32147c50785e10d260cb436f86e30b2e359c1d5807f02a205a44e4432d865a0ccc1364a0f874a0eac4f0c227044a00d24e4c3a50756176432f8099006a37746be8db1024a2a1454d818d03a50a6e6f383a5071e0dcc21a842f0c3a0dd41df85190a3e345c1d589e1141e189c31189c904da1784702832d05361b8432f81ed17e90a6e70583a9074e1b4c323829b1bf207b43298bf8941f116c07c826d065a1b8c2cb8083141325f403f49e18d261a642f0826d0c4603e422d49c987520eac313826d0d32080c03f85a507520e9c36986270c4609b42f083170c8d26de1e483c11b7e26dc1e083c7079a0ea41d389c913c216ac34b84bd0b4a01f42188dfa936f0f0c1e083c707920f341d389ef140a37f44db8e44940b0f1c1e683a7099238044db8e4893df394c2648e4e93d7189c22a47458f7a1d124f0c3c7079610c472349d7879236fa4e4c3c107960f341d384bb09721a5c0ae8dfe936f10c44d1c15d0975261602383bf08460d6a4bec15702b609b23edc7bd0fb525a6024835e92bb0ec425d49578b260eda3acc61906321d62353c6190d4d255614681d492a3088405b82810491253603782a184460a82468c8d11e123b844f0494384b209540b247958f2a0e8a499c7770f310a8618b82a0925f238c061492b80ce249e3f686fa921f1ff43ea490b8d5a075a478c5fd1e510a5e10f80fd052d22be10f8296912b0be417f88950ea222ba473c80b101123467848984917711a40a281029113022408147778ffa1dda41bc7810fa520ce20c8498904b1e143f687048f8304f424e47578f761fec3cb420f841e073442a88e70ea2242c3ab88b88ee30f6c041475780da22fc10f82b10f82222441980fd10a205cc412827706521dbc3fa875703ea07e4693877104a120ce037806d03f237da3e0c3b3075601b40b4849d10a2234424281f91c111dc606880fd104a05cc42846298ee21dcc403420f9d163b7c1078619051a18a42fe85fb117600b41d5801906c2171c2f188e30ea20ecc015802100520f6c24b81d303aa061c0d9826303821a9c352837509463bbc2d680c903da0aac41989af12aa20dc49984cf043e09dc3e0474d8fea1d32419c90f124e26544d3883311e224ba493c34707063922487c9d313f620fc49d88f1890202a471548bb841e3b7c1f68619051a18a42fd81d5038222ec4ca89d70a5a274a45dc6bf134e27ec2968a088fe702a4118420f8fe6286c781820e8ebb202c3ae420f80da083c49388bb03f6383c2ca8083005a008403683ed13460dd41c18e02917701b410781f9124d1fce13c860f0ea201b4107890b11763b7c1f688f112d2269c48783290ede1fd43f986210a6217ac0e989fb033e251a487c2ab055a251c48b890e91e309e430785e50c421fcc3fa876f06520aac15882bb125623c448bc19703d1242e17c82fb122d22ee1918f08914b0c6c10242cf859e3b5244cc52f0a6227ba420c1c10a491d2e187894c8ddf1bbc3a58230848f02940f7c3650461075e0e681d703de3acc4c041ef83ae073414281ef0c02287c5078a17050a0ed403686190626082c4a685a3038207520f7c1ef03ae073416f801905b600ac0d98285048e074237ac6171ded091e1da826304d606f40e085a30416285c77b8a0e83af07bc0e6802b0032091c14282df05b61bd42d985650366075a37ac1ef048e0b6c16f81cd050a0ed41d9802d0056006437a86630ce615940d981d104be098c13581bd038216a426f86a70bc210b40b884ba8deb07bc12382e10596073414286f5076a16ec19581d5036e09ac0de81c10b5218d435384a307da21023e0c22f0f5a1f02420c17902e2226442088750a5e219244cc9510a5e2572420c841108a22942978898908b087c18180fd10892106419852f10812116307827b01a227aa123c6f5039a3acc0f78975048e098c18f8f0f108a18641d9859511763c94453c4310975091e0e68eb312ea18d430c86f503de0ed41d983ab00da00b401586a50b2a211430282e7114e091c78d48459d6625d43a8863512160bac2b681eb03362112485c13d11f62112453c6350c32088430288a70bc2159426f48a78c6a1864110860505ce178433c84df093210540cf8508908b211436089790a5625f2422c9d30a56275a3a9c40b0bc11bd60e68eb303de3bf40e68eb3121626140368975041e249c17d863503de0aac4a1821d04e23c144538eed063e3bac4e48f1f0b2a18541758a050ada07ac0dc8187033627dc2fa822f0e921bd43a9825101a605b442248fb8c02159433c48a7914e250c4ba861913c207341d983ab00de21fc489817b0516075412f826305521a9c47d84bb088212644c689b69217073475981ef05be242a4a6c1bd0409244e014801910f1091e1d983ab08161262107c31d0b32) (ReplayFast.packedGroup 6 0xeda3eac33d00920d721cbce3b0c9a38fa0ebc0691ec6075c1e783d31acd0c960378e0483af01a41e983d11ec60c946b587790736075c1cb87d51ad11d1e1118e74872f01a41e987791ec60c941e88d6b03ae1a5c2d7881107de0de47ab832302e226dc25f83b1084e3cac2d081f30a220e5c10b87470ed21e2402a836a902316bc34b83a7075228144db8f2b0b4205c40e48e4483af04741dd846b10223cdc24c81710c063d0433d854d0d3a12e421f8d6d064e075c1db880992ee263c35a89868f6b1ed43f0877a8e2b11ac24c432580d20f4c7b18d690ef201a41e983d11ec635ac1e783c7064a20240a1815502d238241cd83bb08d63cdc24c86490aae1f4c3fd8715083235644448d5690130f1c1e783d307a20c9440488111c131a0c7048ae907da0e0c5694811877611ac7a18f3690130e6c40487d59c12155c3ea87fd0e7e383c6b6480987360e6409d81311ada35646ab864f0112155c3e987fb0e2a3cba192c6ad0d2e16bc408817102d22b245758adf064a1844348880910161efc26748118b5e1a5c3568f0f02ee05e45758a7b1456184418580d10d2220440a64f659bba048c6c84e2b82a238aa7b1c0810ef13d8631f86a69ebf194c2ab4bbf977e2e9c35a8bc29ebb1a0c7adc1ed18213d6634c82030b490a96111831705493d5e2d786970dc21b8c2fc868108ea110c25c4e5387360e643298e529eab088c1524f5383da391e14a8bdc9c8b1b8437185f90d0217542924e098c9e194c70448c5845203223bcc069078e36b403483d3078e1de46b147cf8faa1ff4723477980d20f3c1e3877902ba37523bcc0691ea601b41e783c70ef21f3c6ea811d1ba6048c0928d8d1c0a35e23e7c7cf1baa375c7228ddb0736193c4624e0784361da43a347cf864e37547aa8dd31bb6048c4eb84771b191de603483c71bae01a43bc87cf073623141e386531ba51f3e1e383cf1baa0f1c7a98e451bae0e6c3e788c58aae381c3ea47cf878e193c6ed477980d20f1c1e78dd500d23d4c1e38f57064e0c8c7ac8dd700d20f1c1cd83990aae1f543eb87d90ffa1fb43f086f90f9e1de43da8dd3092210046ed869713ae0eb41d38475118a1a0430083831d563a646dd803706c1231636f861f07063aac74c85391b7600dc4624f59878e3d643298dd69eb30f1c6e94f57879e0f1c6ea8327078e3d567228dda9ea70f441e38dd89ea30fcc2f04e539ca6155a3f3c7e70b853d3e082800f03c938d614a8e349e9300940d7481190221ca63e387289e8712643018efc9e73009c1db4f2d891637e63d9879887bb1f543fe879880d301a46d5406b877e3d0a034c3dd1bf23cb2000c06b000201a237dc6fb0fda1d026fccdf91e723d227a6c5af1e8d3d2e02780669e9335841eb8dca9e870cf47a184969e8f0e4c1f74f45882a125a7a1c42108223cd27a0c5af0d2e0fbc21e84b89bf33ce41ee8df91b9a0eec324846b093a05a4235864f1ba226dc6e783d91ac13cfe04481049e7b3c343e147f58e2a1fec3ba47ab8fea1eaa79dc1bd040d3ce60408df88547088c1514f3788d6127279ac3b71e6715342a585e09bf30f746fc8f2c9e630e2c0334f2d9b9a194c6e44df987ba37e47964f2f852a04126fccdc7079a35841e58df90c9e37326fcc15d08d637e2796cdc70792372a78dc017004a3c6a6fccdf91ba13c6e0f681ae9e0706c411c826c9caf398472c83d51cad39861e583c91cc10f761ee8daa9dfb11ac7228f1309793b5e01883b69c071a8425e43dd9dae380c3fe873f1e060f7476b8dc71ac23bf41eb8dcb07b2373c1918327055e37442d78f0f02be05540f68ed117b93bf676b8e030ffa1cfc77e8f1b1e053cae2d786970b493c7e427817110c53c6e1ee8ed71b8e35841ec8dcf064e37442d78f1183da2a7a77ec17702d23bf2787c5af0d2e391478786e09dfb0f7476b8dc71ac20f5c6e583d91b9e380c3fe873f03da3bf410b83271ba216bc34b8e4518223c3e25e86e30c7217e43404ecb877e3b2a784c63b05453c161a185e09e07085c77ec1f91ac13bde39f87658ffa1d92777c4c5091d3bb621180c49dd70a1419a4ee184720322444c39911113b5e1ee80811b8d3a2e20084909c8f1cfc10a43dd87ba0f346b04e0b882a12621eec3dd079205746e547338e661fec39e47b38ffa1eca1eec3cd07ba3582462c4e106c10f766d583c9118a0f746e548c59c1637421eec3cb0792382c74583cb1b9e1a5c25e84bf075a0e9c1d884770c3a3734036839b0732155c3e987d70fb237246c587fb0fda1f8409187330ef21ed4248848f08020f74723807f0b52005c02d88c51d560d846dc4e8b9b9e37447228dca9ca71f64754848e9c8f0e6c0f9829503c5391623589b69c8311ac25e4e2b811e3b5a705c39b1c16155c3ea87fd0e7e36ac707c3270435382e72083271c06381e3fe873f0435381604784770229380e3ea839b0aae3732700c3e71bfb086c6fdc7450f3d28161d389ef8c3a186425c47d184be177429146698fa20d2a14dc9ef077e0a6c1e68d65140a27bc334805d074a349a502c9ef077e0a6c1e48ddc93df19a41e483cd1b7e0e9c21884bb02ba357a14dc66905360f241e6847f099237ec50289ee9bf70e946b6805d1bd2349e1c78ec28cd30a6c1e3866909923742334c3c71b720f1c1df8dc885370f1c1e6829b0cd235841e383cb074e))) (q (q (ReplayFast.packedGroup 6 0x10c2788e950e5e0d2a824c5450b490c960b08324a073182481c504782fe062a822c08d04d9410e0c5800b00cd3be629f8ef89eab18ec7aa4fc982fe010c7e44fdf87a23f7a820c6ff00cd40fe23a8473205140f637f8794a077015c1e980748f1b1e143c65039834a3b9280fc41d203d40de0fc90358a7e078274ec3d91d393f267e4872f1d2940ce218852306ed40c6044902f82fe0052816c31702313f060208fc0a05711ec23c902989ee13f42f050278dee1e047b850258b16408e3f18706a043105480fc38f06b5407629e8554a0371804283501987aa1b9a80bc28104914056100820304d9404e1db81190c860a8a808c46b092d403e0ca8034a01b1d24117500b830209b2770c469020503de07b8ee0a01310d4136500780b2401602d826ca00701241d3847b08f23de41b047a99fe20eda3d1c3f10852101c3d187a8a0030f0420e835a9fff00940d84ffd867e3a8a7fdc06104d93fe621683fe9fef151474dc06f1d353fd67ef87029d0f131424446e983f205fc743409d82fe062404e86e880f30f5c0a280789fe7030c30580c49fe315247f7c5470bc10936304824c9fdb06ac0d784ff04913fae1b481f31fd314442d141ff8a8205fc0ff4fe7812217827f2ce3f0bc215241db4fe3951614c45484fe1867a0f041db4fdf8a821e2a7edc3c11fb53f3e1eb8fce9fbb00bc0d74fdb8a021f52066c369104a3a22063c0cd0036031a7ecc15100fd3f5e23c85e0902319c43308e3f102217827eac1511efd3f4e02281af005e03127e8c3150f8d0d5602383549f9f051403a4fcd809214047ab4fcb86ba0d6c1db84f709fa0fd423a85e09f930dec7e14fc78cce17827e2c66b0af13f0e278834a9f8310141a44fbf880a013c01c8fb09f7b012428083609f7718d43554fb982d201fa7dbc4d50a453dc61e88f709f6b10741b04fb38c921242784c3d91e111bb619c805506fa1bb43bf83489f630e240338f6706913ebe2a485471f5b103420d85e09f571e043ba4fa9886a03a27d3c4f107120d2a7d2c3c109fa160430183609f47180c33e4fa1801601ca1fbc3f701313e7e34b84b89f3b02240908102854b191415240e381be038c01a4f9b8e0201d27ccc1f904293e5e30384249f2b19342ad4f9382fe07827c8c64d0aad3e3e22083729f1b013c7c44f8b88620dc27c4c1f91f121c0c03b4f898e6a14fc0fc878b002607827c3c53f0f153e167b3834a9f071b9c3e94f819f020782748ce910e0d3e0639d87949eff04b47b641ff83fe07821b6c42706d93df60c080349ef7011c1b04e3b825a38ea7bcc4fb0a0617827bbc40506993dd62fd84d50a0d3da60228f689ee7119479f4f718a2a0da27b7c58b0fc61e1a7b6c08f02293c3e1df804708460d82079c04f00e903be07780f304d93c260278e9c9d8307ec748c745042939ee31486569cc3017403f4e3b811e0312715c46d08de13ec2f04cb380e2020a18cc64106320a8a504c1fd1d11206601780c2902f01fc405c1f30429200e0fc8e88900307e403b4669867219a23fec06d1411037630e80dc8ff70f1c74847ed87123b021a4c33906910d3619c834c86970ce41a544298c2a10a23f5c6151cf5188630786208d1f184434746918c221a42345c6110d151a36308868c86db0cec1b6436b86760daa1b4c33b06d11fa62958cb2845f08741174233843a08ca1b3c33b06cd1f9e0968e2a8f8f088c78447699c760f1c73046ed8ed21bb23b3c7690ecd1cee3b4873a8e631da4398471d8ed21c72384c7690e111e2e3fe878a802b1ff400a472b8ffa1caa3d2c7c70f491c863e387208fc3200c3f347bd900620023afc8030ebd1c8e40587228f771ef440c47938fc2205a374c7ed0dd11e163f687848dcf1fec37347918ff61eea2e1c7eb0b851e3e3f485c287471e441d1478d8f1e0e8a3c5c78d07451d563c983a28dcf1e2c1d142518eaa094200ac6e700291bb637680148dd31ba400a4ef986720e24275803d1e1d3a261e98e889083186c420420b8c32082a4b4c33d12d13ade30d8ef89d5f1b4475b4eab8c363aba08bc06f022d044e0378112823301bc08c411b80de046a739c3891d550dde19f837686e30cfc1b8407f80da01fa351c6190d450aa611182a8854f088c15346ab8c321aaa352c6190d490456037811487ff0d041ff435b867a0d6a354c6190d51026611380988493088412445258c361492294c61b0a51148630d85209ce3186c73945238c36148a293c61b0a4d0dce19f837289bf0d0c26f4359867a0d621b0c33d06c10d7e19e835e86bb0cf41ae4185844a06123e8c61d1ce110ee30e843a88430cf421045d38ba61f427b5c6d31d65225617e8894839b1ab40e64f6984da03cc11c80c29ecf1ddc37c442180920efc210850306c138fe2378e3e930b0cfc1c789849c170efc7054f6388d6229a715c06d1c551f8e3de87e29eaf0efc19e841506c13d0e344858c9e8311ac4d14f2f88d612ea787c34b1d7e155237fc7690dfd3a461c083e29ceb180433d4e57867a0efc20a804906b506d612885c31d221d520d6c1b5003a06b2143c27d050e030a722c3f508f938fe23685e09c77395c1e783d11ccd1dce39c871a8eb709443b9875a9c132a8c0bb8bea8e2f1ff438b4e05805e03224dbc40f083e17820ebc33d07720d6a034c06907a6075c7b18d5c9113066c0e948118682) (ReplayFast.packedGroup 6 0xca4314c6290ca945a62f5822ea2cf09f48b2c6051dc9453609e914c9ff717ac7fd51638e9a08c2441c06f1105458607e814512b61d4416989ff22ba27ea8afc31d0d514576359915b8c5a1a3a8acc3150551455e18a85a4a2ab1f6c76e4ed580de0b4c76a515385fe1eb43b68328820b3ab474181e303be0e840078104a2a3188432b87bd0fe144961ec91249e2f179478b514f8cbe1b7a8a6c66f09393bb600c80291dd9452e318868ea29309fc304819f0495246648c817710b1451e141824893cb0a0c2ff8ee48e330f4c38c49af83ce1602434c86913ca121c4d7514587660eac24c49bb924e0192441c3151da121a64348483090a26ea434c8690902220a460c2890d9e23028a1c41908a5450634d815f097944fe2fd8f28a243119414a91210ee64292841c1f9210544f619386510d89420e84187faa27705fc74b51398cea178289bc15d00fd44d602e8034a26710d428f826c9d233c240fe8e9081e70f5c079513183f244be7488800a25b0e2c1f1512b875e16a20f2c32703c942962a090a48ddf17d4377512982fe085439f87450e6a1e7c0f0839b07c5163e02e879f0b1e1f8c1d08588a24b449403b50f9886243e26fcc4652241123e6fc848ea24f0ebc01a5061a0c20f7a642c6b919093d2600b8f48a24b1c1c3f1858ca24700942878eb4a04f00ec74c4f6f87a23dbc1b447e58e761f9239cc4d50a411c6e1c5839d879a013c1f186ff00cd0b0602a8383204e3a620f2c651058100461ce8011073e448414a871b0e720792890c2950246041288fc093029e045288ec23d03550c960998324a23704e419882f4a23313fc27c85e08b1f1e7c3cb87e30f2212c42568143084e01fc1bb81f30a22163a88bc15d086201fc1bb84bf03e61444342858ea22b130c1e483e485370f8c14d83e6a2270cc42dc5071874e41c283dc3cb1f8224cc83d511183023da2348c30b0d21443602e85191d693fae01e90569daf01bc23d829d1dad1f561e9910c8eab0ee43ea471980ae1c043c08feb00ed0e8e29f829507461d5438c8739020a003c859510f807a0e1c1a4510d8f021c0402b836700ea109c85b510b87760fba1b4c05506d1442674690a0a20f3aac1ac510587720e341ad5103877a16c41f74d27867e349a761c33f1d854406336857aa1ff11ac829c3c320a5236613988d8a1fb03543f54409890217bc204468b8c5a1a2a7fdc2750c41017e02f8ffaa1f709a40ea50f988d612e2702c0dd08a130ee017801d01912b160228e050365291e1f884068f3b1e741f04a27958a289c05380a51875289e5238a2694b70cfc1db4a47948e02ac52d50f780ba0dca76bced7023143d61c78358a1e70e1c1f04fff802e3ffa878c1ed178943be1df83609f4f010c7d350ed808a0324875c02f036143a61e98366a1cf0e141f14ac5944e2aac0548ac481e7051407950e5877e0d62871c13f018d17a62f48620a1c33de47cdc04906c12f165e28f9b152a0ab454c4f9b978a0abc1598bc697af013c7cd8066978b2a5c5e282b917ad437e09e82f097bf437c5f58bd3055a2f7a86fd0df17ae0ad45e350df85620aec5e240db894e1e8a06bc0db01ae00d286ec13b0846011c0654e438716390a86dc13d21b319bc24d50d78b56423a86ace731ecf3d9c74c50d381c200d2868c3b1219f186c30c85a88b871bcc2e150cd894a1faa865c8e70f7d390e1c483831c85319615f82b318c943261f18041215d43068608b92a18f0ec41d385ab0af143161d890c38c3618642d04fb180be3ad266bc045018531de01e8fb098a7335c63b82b518a53a0603c88bb9d0222ea822c045018e03141109044a1832ee42988baca17f10ec1b7845aa17b16bc1f750bb8a7a0f2c37350b98286109c25950b7828612ea85ac7771f813e8622f83c90f15128621f83728937126c1d384a09f3b07e410b873f0e7a1cd43808fa120690d9e02b8366892311dc0aa84ba815b3dcc05682b509211ee62328f9c8f6b1ed424847678ece1ee211bc237018542ce29f81e4a16301541b350af92660d222c1c8e3035515ee2bd83a90b0542b62cb90ab8392148a854c477022d070e01a89e1038609b231bc6370c720eda800c047071e4002184c3090d19429e00b8025036542960fd81e2a1470cf41df83b6a14317bc13b82bb0fe5427e359909d85fe0ca284dc5950d51426617e8328a12f255c352495185ce25425cac0d111b12e465ca8b910a562e3a84ac2fd1e2f1af413c86211e2e0ca2849c79b07c542461e683e320c601da847c5450afd423631a86a6a1170ef41f74eef88be3bba844c46b076d421e71f8661092d42161e583e28f1b0cec3c65083a0c63a22840c4c307bd41f628a907ca0ff01548278f70a0fb14d43758786a09f413c3fd507b89920f7a83cc649092d41de37390758fa6155a839c95d09720c7c352502da05a3db2838c3b10af941be0988471093141b61d88498a0d7102c20b8ff081e303e4078826c9f373e6c37b50698746419e7548488a0cb04b40aa8f6c9fdf160c2be86371fdd104620885e0a0c71c243d050618dce1e5a82fc53f09da155482387318e621f723c6cf710a7a1e3282ec03b20b11bfe37f87a0a0b71a5c25f50598ff6415e3cd9055924e3a62829c66b092d41463e3811aa09f1e143cd504d88ca1e2a825c15d09793cd6380873c9d2b0cfc79a472f82fe)) (q (ReplayFast.packedGroup 6 0x3ee2770cee1018e08f46d950939bca057403f91b51b9a10c425f837721ce167c3cf8deb0fc6445a04fcef9013e1e1602e91b51b99027e3c28de507920f8c3cc8777013e46ac6d1409f8f0a37941e483e30f321ddc88784010e2e1e5c19c809f1afe1f9c09d80f521c6364c6d9917b08d23b842a08dea9dc3031c11c8045018a3474770820304024112770c08500fe050c14a8106813f1e146f283c907c61e643bb910f0f36249c3cf87450e2e0004053809f102e050c0a88ee11b251e167a08427086237341e390b10f0a424a8f0c46523bf27dc1f151dd8d96082a8edc30f0669476630b8458a3af459406351d5861e081a8e9c3130d5147462328f86a38b103c8e250e38832438a8e7c45f1f0d473661d81aaa397190c15351c98a3e0dda8e3c11f1e7d47160488ff8a3871be43bb8fa69fd33fa41b451c18306137a8dfc5111d6946f602e843106ed46ee3cc8777235546e634e8646a36f00bc0d951b59fd61fea8d9c2e3036146c61108225036109160cb827f05c609128d7c6970dc546b61f18dfb9bf608528d5c0431f8546a611082250b9a177428281b084a307d40fb8250a34f13847474f938a7e3e4a8d2c7e32321468e23281230745468618a8206a32315048c8519f805e06aa871c23d21c546761018e60a31f0e148c745598a7e411c3988558a33707ec2c651998a7a41da0b1c20302c601fa8cbd0bb0f2d4656049811aa327023c0998cd6a32307ec2c5518f86f6371a859c295216519d68c684990cea38fa8c6c49d0936105c71f500f8352403a7eec01b1fb9462e30c861d02ba13028c4c3a7076215fa8c3c61b0c3a01741bb518582a2045a8c1cfc10fea1ee28c0c61b06ed3f961e18fe4a2ff0f0c2bc83b1092d45f61e890b0a2f711a4373501988be150480c4e3388ca117c71951738442088c17940df844e088c08c40d981be036466b43e1898e0f8209bc1370cee0f0c8b951798b4a1a1425851778f2212b28bac677077a04dc8b9c47109393f5e23d8fd6926724cc1f3516b874e0ec42c051698f3244523d0c73b0f41459e11a81aca2c3171c2ea850aa2bb1874072826ca2a719b48464ed589e23b528a5c3c30cee04f479b4f4387aa3d0a88ec6010a1542561a59087926627ca840c23d035918a63598628a0ff1ac48a946ed807a1bb23a5c5f70e95419635e916a972b09cc5ca50418bca4252810c38b20fd0d9e1e9836690d304744344011802600427bbc0411eed407e13a9168a02f0bfc8ae4305860a452a7fcc4731ff13f46023901e9ee704847b94fbd82c60c7403f4fb585b6459a4a8c60512a13df678283e29e2b0dec7b84f0592660d2a771c4710262127276ac385069624cc8424e7188be12ba706c12d02a61ffc186817a8c13182428249db93b61682705c4d51ce108de07782369bef011488e4a4781de335a4ffc3c707020da24fdc15508ee04bc08a436d8a220db425d46698a2a19a239bc72d0e6d27de7c38798815f02bc01a49f3879242024e9c3411e09270e1c4877f1ce526ce003800d00cd266601d905e92f31c6437b495b842a1cb43a0494d80ba349a3c6c3830f1924ee27083589247011c7da491788ee41923cec4710262382a245c48b07923aa43ce48ffa10e40a246ac3c11f79228e1c5803b07390a961df902082230444152436786fa0d9a44cc43108a51ba637b87010df21cd4374477fa0821dfa441c3831ee121c61698fd08fff023c089476d867e01847be476b886612ea1a9c3530a0a0f0c212459d8b3a0eda314c62d0c52427a2fac5f504611d4625390fc8e9702ac2418a468d1b182c05e9016841f23fc3a589fb041e0aac78a420f841e1ffc4bc86ad00da1d444ad82f90eda1dac473887113fe18c43468585041207ec49148718e9627ec10786c913e520fe20c82488fff083c3a589fb0dae27ca3b6c2f90e9627ec10786ad065209e44fb86d313e51d463a589fb1daa23fa3a5c20f0e961d444bc86d113e51d463a5820f0ea21b344f947518e961d444ad82f905623c5c4fb474b8e9625e446a876d10e223fa3b6c20f0e96192436f89d312f227fc31686ad0eda093c13b883f089a111c4d989c31cfa433476d87fe8edb1db43a58979213e27fa3b6c20f0e96192436f89d313fe25e417f876b0eda239c4d9915d087e12944e1487185560aec48b893a8edb27fc3a5897905fe18b410786ad0ed61db447387bd22ba39f425482ab0562228c4a6895a8e97083c8ba8923066627fc4f9862d041e1b644fb85e511aa083c36c89f713a61ab40fd8309101e3c343d58621049e09ec41f81d5038222644cc844b088a26cc86689c2841f220c48589fb041e27fc35889d2841f220c48581cd00da1d444ad820f0e9621c44914df583f237ca438c9fb07660eac037806d02ee05c443888a313a6127407e8895890a07e46fa420f9106242c4bc820f13e5220e1d9806f00da22541558883124607e46fb829512b61d444a689ff1146274c25e84a91c19220e47f8895055607a4015801900da220c4ad916112f21d2c1878ee30361458615582b113f63c5678a89f2912b01b46b68db711fe01bc03681f9124645cc451808307b6274c8ba8979112a365c0a284cf0f7e1f244738eff22c24264438827105c624ea8bac06d0e9623528b9c06d114a06f446a5171889a030a8b7c75d0e9145b62f88230a2d709e42f282b10c5e) (ReplayFast.packedGroup 6 0x4a3635786b519214a2e14291daa5132f9c60886b318254a1e2768d98900313ac2788da2842307e41088800a50b0e4c20e81d6a507018426d528188e204d424c459b8b36072426d527f8cd6127293ec43b08a941ae20a906b09fa13dc71f905289af135c283527b8b52168c34b85baa4eb027c0414fcb867a005c0108fcaa357108c9205183802e01847db835ca1af14f47af504f9a4e005c152416182c212f27a7c66d21ad13760e284dd0a493ce611881270e421d3a76ac6d9143d08ce13980a90465361e022823d036535ce6d78d730242361a75ec54709bd128622484a09d0b0cf41df90889aab140402481ae8e770f0c33590d681c30fec07080988e3b1c7439d8f4e9aa71c5c39a83990f1527fe82789fe99f3017475a439b827603d467c404b80960e6c67e4d2380da3ce403f48798442089c43c4d13844e478a67cc419018d33b623b8223044e49d2673c25f1887094c0ea45df8cee47da025cd230736177c0254bb3844a088402281b08bbf1dc412f825303aa0e141ed8225044608842ef8045035606c489a81e70ad215cc1ca8c4318c632d415a8cf88bbf17742e6850b19e2097c12981d5070a0f6c2ec825d008646ac2788ed50efa3af4375879b07c60f9c1e48bad171e14e41ca805d1aa616ac84986a71aaa1ad45d9404b9a460e6c01e838504be094c0ea8ce720b20e746828ce1226a017402585df03e63a122efc22300fe3ee40a1815119da460c689927b19f2079c2ef527b852a047c5414e85842a1cfc3a087450e6a249c3cf806707c6002c742513580da0894113833f2269498e09892629a7f15141e190889a470e6c69f803d070e0f6c04f839d1a4549e603b92778e0a249c7a5512d809e0f3440087010f2e44b2933c25f04a6075493350318a4a168a1cdc771073640c468d5267844a088428081b0a06340c4112825f04a60884678850124cd40c61e0833d044a089c036803500ba0134682838100760cec0bf80670df21cac0c49047206213844918ce6a06308b467c9271206233b2935c25f04a60894935439b87361dc293ac155023549ce1c58ea4a4e3088c1138151025e044a2efc223044219dc09e82f287370e6c0238ce68737346c024825f04a649c468f81cf073633c411081e919f208b459f439b802e151400c8fe10bb2177c1118221073607cc89b807f1f7205440b882ef0cee11f21cdc04919e205fc9398ead03c20e6c10a87450f3e44b2939c73d042949c6678926f82fe3a5e74b81fb0e660852936c1e705d93cd629285a884233cd4108526b844207540d54f939cfe3e4a934c03920b1499e0ea81b0986b0aec1588c34a0670f0c7fe4d538bba097c8198d52a4cb1a5c3704ab795960ad455b526388e2037a930c00d2175497e02482a489b7136c291525d863e39822c4c5890f0d37de28083c11245206640c8df69eaf01247ab507988ee058425d4ff9812e3fe22a9c3bf0842012487784e109f6154c71f9078a0d719ac1e1917f20d615e2441c0551105496e23280550f1b0f443c64fab80760b0278ac0551e2a3eac7394f718c9a488241bc927204d155602a853d070613b47b888370aa9496639885548ee71dcc79f454f89ae153c2e38506a4af175c33d44b38eae12ca88ec343074a0ebc2bf911d0af919a62788668a4ab0f2c1e48de6a4a7187422a45898fc61622928c41920a544e608d8115025e0a8a332c6652271493e5638ae30d662b9277ac5cf1de9493615d8aa2a49704e411e82ea8827104c04880c49e0f0f0c7835249827219dc901524785c6032209fc419027d491604b8118838f070c0e3826ca487023c0968118803b00bc00e8c3b02e6032a1ccc39907363d3a920c46b1e0d48fe3288eeea47b023c09680c2926724cc1a5523b8cee0f0c2c05239862616927b6c1331ed948de15482eca46b050c81d52338232025c2f04f03808a46c401280591e0548c61c8910aa45f0e441f7522d82a2046a90fc12d243d48ae60986b7181d48a61c88eb4a3eb47d43f1879f2109489e47181b0a44b0ffc0118372a4470eec24e52218a7a154a244c45f0911465e8cb9084a3af03d409d841923ae480a90fc08f1ed1487623587d4a437185c30c86e2a4331b9437086270d32017c899c37322663ad290bc05f1d85485622486e4a4273f5c08d5211880242be85783e2a41f1f1c18c86e0a41b03d440c520b828601ca3a9c4170ea5464e11e91929a8f461c6a3520987764042903c295020943660de8954827f04fc86c5205866204bc0bd52038832126a900c13b09353ed607a813b093605ec7da80c6a3c703d420c91e281ef011407b51ff8686060c01a51fd8392149a8fdc6010a191a3e34790cb099947d61e591f4a3f325f473051f7827a126a8bdc42508ad39b61e48e6ca14b0f548bd4f81852a429277cc00f1f01027e04f8ef91bad435601e90d4a3eb14f42c551f3884e050c73851f18472031a8f7c3dd07bd47b630e8619097d47ae329855a813f0e1404f51e98f161f7a8f3c4691f0d424e02e9092a3cb3c8c0d851e3827603123c2c2030ff9027e04f8ef90f09445e07a8ee1827208f406347859bbe1e1477083cb078e0f246f58dcd1bca424e218815d097e0ddc2cf807e9dc33b843978da29dc30ce4849845f13e61e643cf87970e2e1ddc3a2910f1f8210046bf8ee1203237aa770c0f5008a38ec6c98ee11016)))) (q (q (ReplayFast.packedGroup 6 0x3d2a3ecc45f1f2a193426290670fb14bbe29f8f5ea4ef0e1c39748259e122094441522d80aa25e403351b189920f9a347c4810d621a3a785c0a501da3c2c7fd515184f617948a851a984f242628a3cb9511961fca897c289143d434e1898f609cf7121473d909e9eab17c415d822e9d1f08cc46588d88b8311d425c44078b7a17042034e8b85ce3c0273fc5ff228d354608482a0849717fc141824a81cf039c86942d585aa3d520dfc1bf1cdd34ce2f782310e9e1bcc3d28807080e170432b4d1ba58e3c942bf4ce7871642125b3c2e10cf92d961be83688f2b15041e8879496bf1bdc7a54b5d8c923a2a2eec223044e48b21dac25f04a607548d442258a0e177412f822504c2089c2928063076a168a5acc03d16ab0e24519d2771e1119560ae8e408bb30e3c67c41ff83fe39fc78445078bb202042838ce1009e195468f473388820d6a32ac1fd07b244ba2eccce70a0e176402585510b69084e89d87330425176628385b50a0e353c2ec85070ba61544356825f04ba088c11081fb040e2d445a98b3d16be15b42b48b6516ba17b415a862f0a5a14ac32a8b5716c6201436c844f08921d345aa8a3321422d622ecc5070bb2097c12e82530d4a16dc2a8804b1a9e354410381fb16ce2cf469981e7066a346c6d64b678a0e097c12e81fb2276081c59e8b671d5a15b439e8b650d66084a68dc32716a9141e68d85071a1a44b46704d1b8b5a141c68d825304be07548d88ce10f9f07e43e78e8ea363138427684eb236233c2283c5070aa216b4976c04b1a19141e97680810bba173497784e10a0a141c02491351a1a34141eece8f07ba1fea977c25304be075404f92ef236346c40248cfca5df094c12f81d503d62d242768cf0a5db02046a652eb8a5e27e2974c3c9098e0f943ab84ae9f2707e47c98802a5cf12dc18f80e50d4e175c21d4307860e034437847a989fa1ea2972c4b51ec14b8e2d186a498e31abc6654b3998e203f459c4f2786820cf41d2849d0849157656f8f2715cd135e2ae84d6993f191c4e94c9d867a0e942bf850c973b0c4c353475f9b1236f40908d748e4b0354253814b0e4e1c943d5875f0852170414b4acd959a2e74243848319512e7664f848519392e6e40092871b812a1e5ce8b9b090a12045434b9d973a2e9c2418a92a24f1aec3588c1697372e6c54443b5876a449a970c3b3075a00d296fc3c923754b766f181211b054b6e1d283af0b014b661e08360a5af045c07052d587560e940dd468f8c5a12a4185868e852f0c0c14b52d389520c2c8ad4f3d9e7a1332433c873041e00d2432c86510ce00d2968ca91151614ac5464f7b87823dea182c8e706094b3e35d86b115dd3f8e7f18a84995b14945c847e98fd232b25cdcb9b090e2e9a966c3a709793d967b28db0a57f36dc6d884c71b592bc635a8af0a3932b8457186af15c943f603091c89e4f1aec5744d73874a0eb424c4cd399a635ca728c4ab21f9193e32783971b65193e328864f1ca12b365668ad309022b3a66cc33d0a092ed65dc8b930a5e2ed266ac76d0a4532c625f80bb1b612af655c852f15792b6e19f85248fd31fa456d8cb099a7334c6b781231af5334e08f8f26975f1abc5d44b9197222ebc2968531176d2ebe5d5852f175d32b66568cd30a5e335256dc53119b12b6695f8bb894fb121c24289b094ef0c3415140bb817629dc56c84ab15c929de25484a715b502ee53c8a77094a29f2057c0bb015d06ee0df81ba841b06f403e820ca597166410350b78a9a0eda03ac7010dce01d422e90b6a1d30f4c87480cd084e0ec47cf50358e6a3e1c0fd8013206945960cb9164837706ec01a52c9856602942fa52c78c7a1a8a7e5c5b1245d136e693838f1f96018426d8f8aa0330ce480c52c58b5a422a751c06d1d4541b6335849a9da70ea483640658076019226cc5c71da5061626c8184992331441568c90a587176c2ea847ca58300ec82352bf975a14ac5da52bd84c609540e74f8d88be0f5c7c652bb828a2f5a95cc04f138700f44e14f6f8a823dba3eec71d0fb91cc682387311d1d1ea619e903f0f51490620c9240a52715147f04e859e663a12948c41720214a3e101807ea387470c7a5516584fe45927ddc1bd251d20fe141883e981b088413f826c980b0c747dd4c03832e2792588c6cd25292c265848c03161612ac6064b09980a2c242528b10980b129c2548c049d9b4a4c766929119354ade02e9136a3570efc8d552938d0a4a4a946c6b7251949fe1e1927ea4cf0124933511d867a44727dac4191f69419617c90649fbf0cec7ef52a389f24a8a76ac2891da940b6047902c846717dc11952038276480a6a6c04b1a99404e03790128b1f0f542c752b58c7a0eda959c3931cad4ac61eb804f22614abe20092ad809e31da740c08902423a02955c04701ea107471d52a9894e36c2066c0570d2e16942d081f30a2203328d2d1a50f3d46ee1c291bb21cd4a9e021838509e224ca952c7170f714a8e0c185191d7940761c58dac9f0714f47c1901ca543176c2834f6f8a2a07ec7b7529f93b6081294ec5a113b63d8294dc37d12f14a661be8718a50b011c9424cc38aca406a660ccc119161acc66152979dea1a9a2c5c5150a7a0f442c551b3a36606ba94ac599063a1a92949cecd25224a4a106c31b04194a4635b9290a5271abc64c52918d7a337a947c31b22b9) (q (ReplayFast.packedGroup 6 0x9cc8b68e291c261d3c37980ff042e1f14403873d099642ec32c47438906263407e882b014e384a33fc89d107203f433f460f874a127400f80310186009c08b91370e86183c44e4657903e3c7c42f888510d609cc5ca80a9119645b2294c3a5093a007c01880c3004e045c10f85950b3201fc29486570e8621dc40f8f1f10be216c30981b906060344139842b17291d0e24187430f4702ac053882a8e87384c6f980fd03f2223a32bc529003e00c40618657115a213c411889d0c5e3c9c51c85fd1151195e00f80310186183c43b886b1e4e17f430388810a5621ca307c3a5093a007c01880c301fa183c32b884b112a20a232bc0a5129224d43178f27147217f44a2460f9c2637c424281f9125114a610f883d13b2228449c886f13d22484068861303720c0c13980a51d1a45b21b2c3eb037f15bc2dd412b82e20acc16f82dd05920aac18986d1263e183c0df812b186e259c5928abf18fe259410e8273014a45b43a483650baa18fc31e85f5183e0c1c63c909b0a524bfc0e59137010517d6368859914690d9694a86a5183e165463c83078c260c1a095c1bf06261b4415982df05ba0b24155931f0cae1d0c2f185c70bfa17ec3539295094604ac0688365155230e46178c311856121405387a3185a110c2968c2886cb034415982c9055617d415982dd05921b441b245f584e608743098c69183a1fcc0dc8a3e86cb0aac29685f514760d92095c5fd0bc62c545908a75164e2c7c1398485014a1fcc3a7872102551d0e368912e86cb09cc55c836518c117d61398a8316f20d9605283650be9195e3688313225e178c2e385fd0d4a16546198b2318d609cc8a341bf8da20acc16481790c1e29540df84a3173a171c7948a36837f0acc16483130da205e498f8a45145a183c52a82dd144a0b7c52b85f10512294424286570c321b0c52b8a2514a21214416882f148a141c24d80c7149a02ac7128453215210cc070826d146e06fc0e946c38bfa3b5232bc4430892293c52680d5094e02ac3d1460f86261b440bc82b305be0b74164931f0cae1a9c94a86a5094616543078a530a5e292c51d8a368c1f0aac13d860f14762af436180d1164614bc58e46c384f6091c61c8c2f0bca1aec2428f3d0c41183e5b48a830bd6087430780a504621d245bd8af716a60c1e0dc83068caf0acc16483130da24c7c32b827504f6291232bc2b305560b2416e82df06261b4498f86c30cae30bc55d8b210e86294251dc1d303ce3c7232bc2ab0cae2aa456086bb1ff61fc43d6901f030e074a32bc62b1476291452b85eb0d76121432b88051e1a3fea51fc3070e9128ee51c8b2718721d0e06882478bd6091a361c62b05660b7c16e82c905560c4c368931f15ee1d0c5418a3701a21b0c61c8a398d7612148a8474385660b245bb46c39e161aec5c0467f81a21ca2159c3130da23abc98f867f066a0acc31f863d0c6a171c0bb817904b223043a18a3907d61b0a51cc3b70062007c0618f2708b60fb42dc47438c6a18f431f85c70bae1d0c34e83b714b600c400f843b01863c9c22a45298b2a14a419f8a35876e4bfc361c56f0b6d0ace18986d1263e3abc0bb817902e20c6419a826f11820c8c35285950d862dec51d84e117422db45db82b315191b0e3688eaf063223043618a350ad23c745b9852f16fd28d65bf852b16f11b0e18986d1263e3abc0bb817902e24a5435384a3066a09bc460868506461b0c538479399a64b423a1c56f03d91b0e181821f0c261d0c361852b15222d8c51f81b901a23a349644743950228d45b88a9316a11b0e1598db704361d0c51c879315222e9451f86c301fa121479c4a39951a2a2451c8b5b152706e442242b385660ad45498e2f15152a366db86bb04361cfc487855b1b6615b42b48bb094e329c45808af515f20acc6db86bb0a562c0c7178afa94771a942ca8b7b15fa2a345b68a3b1756029496480d106c94c7e13e82d706693ce605285f1057e3ce298ec61b039209b298dc5a10392169298cc3c10a0215f2631cc83196a0ac4631531789ba14941a1803490670eec41950259e1207f41ec9024860b0c143df4c19856a2a525f5cbeb18314c5625e843a91e3114c4788458a3b318748ec53138a8a0f0c86189d31c7e3a8a88dc66d047a079c88d4ecb83ce15ea715cf0f1d961084715531188de18dc24f530f82ba05ea986ccc719921af4646530b882a47da697c5950dbd34b619892648b1314542c488828ceb34b4697840ba31a19d4205866499a3187430d8370999f48448fb4c93999e334435e8c92a52702ac1184c1585160a3422c45618ac215c41db4beb982a2fac3578be8982b1adc3598c14983330645f686bd182d491e92380c4a07f40fc949530983ce361a983c65b0cce274a754c6630ce6274a743c45f0c9a3a1a3bdc60504911c2e01d8a32815b022423284051f821dd43bd8e830e163aa40564729860622bc0a587290ec53c5e17d8f16a60b0ee41ac448b8986117c245493b880224ea3d0c7a121094c0e81d90630ff54c063178296839f06f40e752ff87d60eda78cc07d1e311fd67b987f51eed4bf62f0809724254bee23983b695df095413181d51e912b961c98fda95c32b9457786b915c12b9635b86c115c94be63d98eeea5ef130c5d14e9f877a3a7a97ac3d322614bce030851f1d694bc679683dea53713841ee5067a536) (ReplayFast.packedGroup 6 0x32ac6448cb901821fe477f86c104f206ec1558ee50c16116a0ddc32905f6073c61140c1991232ac3608279135a26ac2f48ca10c42179c6578b99229209fc0cf80b5018206ec0e8422f9972322465583070bd61b0413c8ffb0fe21eb4117818703a62e62183c6c105560ae415d82ad17f62b5465d8c670c763fec3f887ad196e15b40f8818702e629841198ca1092a3b3a172c0d31d1d0426084831705a909d61729164848f0b446a8412b81aa129c36091a904f21dbc78687ab025506fe2fd8ed48297105424d40bb82ee05c405d412b885216fc310409b82560acc197809b0da218fc0b892950296020a0a3c05f06ed04ae368809b21a612d40bc83ed08b2114c07fc5fd225d026e04d8855066d026e36882b306264c7c15582c905ba0b7c095817101fe033c04d832f02f2052c04183eb0cae488c0148147112222ac4468821014a12146fa402980520064061414b862618642838300828f033c09580fd01360c4c368931f05660aac16482dd05be05c407f8117065e05e46c78483090a09d40a3814b0c56049c06880d514c610fc532414b8c32141c35386a50b260c0425d8083087e21a497f41478da205c415982dd0592045c04d80cf025603f46c78275090a0c0c189817905be0aac98f8147037e29bc62e80d104e60294093814b0b7a458c39341bf8136033c0b882b305ba0b2408b812b01fa363c242832f06261b440bc82df05564c7c0df824714da03f46c784850906298c181872514ca10f42978a5e848f0c4c368931f05660aac16482dd05be04ac0b880ff0b2a1a9431e92ff222506fe07e8d8f04ea1214181827b01a221143928247189a06fc60d4275898a365a0dfc6190a0e06dc0dc826d18aa10cc84d4147928e21244e68a1b04e6091a093c0fd0e51033e18986d1263e0acc15582c905ba0b7c095817101fe0cbc0bc8323024e16542cc8593028e171c3538275019e20740df40cf8a0e18642cc83010bc6164c2ca821f04e6020c2d692ff1232213406788748603401c03f42758b2616642ca885d037f4bfc4ab856f24f5051e18986d1263e0acc15582c905ba0b7c095817101fe049c2cc8595028e06fc4ab83eb0b7506fe0b8812b043e0c4c368817905660b7c16e82ab263e0c8c40e885d1232213443a81eb04e606fc0c383072019051e2ca86d10ad215bc4ab912f041e21d4295887e824f0c4c368931f05660aac16482dd05be04ac0b880ff02f21a9431e8147103a049a0a3c3130da21a9431e931f05660aac16482dd05be04ac0b880ff028e217409341478da20c4c98f82b305ba0aac16482df025605c407f86a50b8e18f413a8301037e051a180c859024d09d618986d1263e0acc15582c905ba0b7c095817101fe21542fa41bf8be217ac76a8aec828f09cc18986d10d4a18f48e984a3263e0acc15582c905ba0b7c095817101fe049c42680d1028e1d24117818703a621420a3c3010e4607e40a64127a5fe16e204dc2b305ba026c4368337154e0b7c57183130da24c7c55785f102f228a415582c9025605c407f821f024e1a9431e8a34824f09cc53c886d0b2a255c56e856f019f0c1c3a48a17045d026e159817102560c4c368817905be0b7416482ab263e033c04d80c7024e227c5178b1916760cdc13981290c5e2c4c3a4874f06021d7438984ca824f0c4c3688179263e0acc16e80cf018e100404d812b05be0aac18180fd037e29ac62889e701a209d438f87270ec2049c0a3814b052e0f5c22f863320d109d6139871101d906fe09580fd06261b440bc931f05660b7406780c701360aac98087610ec61d34390812708fe06fc524916d04ea1b0c53441bf8e9a04ac31783130da205e498f82b305ba031c04d82ab05920b7c0b880ff01a21ca425191d3025224dc4ab83eb0ade10741e2412984e645b2067c12b05660b7c15583130da24c7c0678529025206fc6248cbf04e602942f8930122de08c2094c12b0a5203f418986d1263e0acc15582c905ba0b7c0b880ff022e05e453593010ec61c8433f81290c1e0d9233fc83b0da20c4c32bd2b5212d0d962b78d92837f04ac29480fd06261b4498f82b305560b2416e82df02e203fc08b80d1037e0d9432b91d30d4a128c31587288caf16642c983b71a46247c0fc8df0837f1b44189931f05660aac16e82df025605c416481170a5206fc06880fd014a314449b862f26021ca43b184a30e422e7409485d70b8e18f42128fe11b26183e3268d96837f488c0df849c8a53033c18986d1263e0acc15582c905be04ac0b88179113e28bc58c8b3b166209cc052862f22da1d243a7875d0e260cdc5898301099722bc07680d3166610fc21e8b39165a14c459a888915f10cde18986d1263e0acc15582c905ba0b7c095817101fe132a067c3130da24c7c15982ab05920b7416f812b02e203fc08b832f02f21a14191840109360cdc44f8a2f16322cec05382730bee18bc243916d0f5a1bcc4038659019e2c4c265d2950c7a17d2067cd2b043e186428381f31f3a09446f980cf200a01fa19bc0fd066e292453580ab090e384a19bc0a71c26385424386c51c0e206a07fc11706261b440bc83230062007c1d280c3093a14a48e986a50b8e18ac79380ff107a228443789e91362029c07e8a7d1c2503fe25183a5093a007c01880c3066e045c32b860f03e619fc2418743115a208c44985f1014e))) (q (q (ReplayFast.packedGroup 6 0x12743af83ad10fa21bc44280cf0d62221a33ac82d10ae00c41d68115067a19d43af482d803e1ebc01880c305b6238c4164675874a00c41d6811506860cf424e82cb111623cc07e86749093212444789ed0d5e27a2447c6b50d76288a446c0d1037521fe3018424905320a451186b913d1201e4038877943a1b044f4420b863e082a2dec1fb0b79216e0258d3a904f1aec4bb48078d7a1afc4f144f582e201fa0e8c4f5100e209c2b681d11219186e4ce88411191074627a88270aca15b428381d1075e0e941a18033003e00b419f861b0c3218d44088ea91e0206cc42d88758b2a148242dc1d311b5186e28387af10b61adc35a87f313b20d0c19f861b0a4a3aa4439c2571d71216e1a1833f141a210447647f386860cfc3f9897e904f201c27a81d10f5e209c5038a0b0d762762413c343067e209c290485386860cfc4f8884111ad209e1a1833f1082165447288e90d5e23b2403c4f50f5e0ebc1d28343067a007c018833f11c6201c29088410a4a1654475825704c61bd450f85810bfa209c41d833505ba032c45e88cd10a602ac6ba483b9316263c3588976904f209c3d748298d7e1acc4f6482791d21acc476480789ea0744403856d1205201e0e887af1416201c50686b113b1201e0e88a0b09ea0ebc1d2880712fe06fc04d8580900f1ebc35f89d889eb1ebc41481d106860cfc501852504be095c1318823100e260c19a8ea91031074627a882710b620ec27a882710b6238428889f51422260c14288730f5e0ebc1d2833d0afe28540cd86af22c2074450c8263037a4b8a414c3af218620a2439c5731211216e41182891305209e27a885b104e2382434ca1510bb1afc4ef485b89ea201a41dc52b1421201e4038a10904f0a3441148078f5e1b044ef47cb8c3218d44e944f59076209c27a92db1d6620ac379c3ed108913d641d87af0ada21a441d880709ea211441544f590b615b441d87af09ea178e4fe86bf13a913d64138f290bc6216c403885d032e15b40c3883b0aa214b426984f50f961bcc422886d126221c61388f5490b71444413885d03ce201c2dc8871032e061c41d898712f614b4269885a90e34a2c757912a90b715441d78f290bc617f427a87cb0de6216c460928b0b51216e496896f12e208cc2278830900f21740f3882710761ebc2d68583064e201c75d885a90db27f429689a8900f0de475d880690d314ac4ea86bb13f921760e98826905720ac975899a905714b4415485b92f614b44b74827907622dc2b68033003e235c296852b1192239422488e3036222f446688e9075a0e9419e801f0062113c24b88d306ca209c24080a91c3920ee2b4883b116d21560548e1690a33abc426c17705e5212650e8a210d62278a40ec81d11f1211619e833f072920ee89f85650ad220b43d7482f867a0cfc69c85151a8120b6488890d0d7623f240dc81b11d1160e19e833f1c72145471e450b86860cf4019801f0b0617ec285482b8a562692414c33f0686148419e8d391a8214545014823875e0e9437a8a1f0bf615e2410c2530b9a287a40ec90d0a5e240a40dc8c30d7a239240cc9df142a1aec508480787da25ba3f9c84111851fc647b82ad11dd1ed630d826704d6186469247af867e1ebc3da8ddb236a37423d7c7b5067e00f43f887af1bdd1fc61608dd08f6b0cf46e247af875e0cfc0408d6d1ba20df401e90d51bda16b483347ad80aa31da056c11f008202b23d4c6010a091e960368475216d1d8e1e087a88ec30e248e147518322068c01a474f9b923e4c6cf474b9b1a35e40908dd28e872adc15682bb15811ca654a924d15311c9e1df841521e91c96037847120651c862e592568e3f011411e81e702722062388d13f0b051b5601e838721291b0e113809722311a060a7919487c30f241f0467fa6363c842d0463381aa3a3a294c61b0a5118ae1c58b928c1f1ed47bb45f5802e10bc1b945ef88e644622dfc475223116f60fc8dfe8b27185c22845298c2e2ed2287cc0f18261ad460344cb88860ffa214cc97191a1ad464d440999a62a3a0d0c5730aca06845a54407a07e0f041ae43eb8a1e3edc0d843658192491c4f2433787ae117c7c443078c6a17e4363867a85fb12547d14275815204a2122c63b0d0108be2fd850482c311dc0b041ef81a20bf437841cf8bca1aec31041bb84e602942f882bf03dd059e36a912e81b717fc62385fd194217e465d862301b6059c644822f05560ad4633830d1dd62e620b3c5ff188e036c53082730bfa328405485f919760aec65584810d7e34ca06dc6230bfe311c2fe8ca10bf232ec2238cab1946059c59787510f5e3bfc06d8c8904e20bf415d81bb0651036e2fe8ca10bfe311c0b38b2f0bf232ec6558481088e328c2f181cf01b602ac0ba8ad482cf059c0b78c8882cf17f465082450bf232ec2ff8c470bc609c415d929302cd09162238ca3195617fc623874f0f4a1d2c0b3c16715a908be2ff8c470bf632bc65d85ef14c202a413982310e9e1bcc3d2880719561204204840709d619620e7c0d101aa29842238ca283770a3c37a8cab0d7e32ea060cc89045e311c0dd8bfb0182073c65d82bd15aa02dc1228b98839f09d45cc41bb83762e62060ccab191232e41178c4701821fe477f86c104f20ca417d82f91846319c5fd82cd10e21b7c6db41bb845e311c0dd819717f506ee1178c4704fe) (ReplayFast.packedGroup 6 0x20f406991088a17178c3d786bf1242228428688d2890f121c285450d85f61ebc35f80cf06860cfc89f88e31e5221044ea89390bfa276410e82711362184c0dc8347132e113c41e90a101a23a32285d13f0a15121e2b4822e872f0cf419f8e4285df0d0c19f861a85c71e8c49a80a5107103f64da80ab1281033e3d780cf05de03f408cc829107503f61cb82ef0a1a185c171811d019e1ebc1d68343067a0d0401885f901fa121c4e986650c7604640e8464f912a260a243c507112a22aa0e8cd751b52047c6c440fd867a0b8c08e850d0bf20e5c06788070682109417787af01fa05b40e8848712e2289c2418e1c83a325dc44a8f6b11a503f619e83410a1a17e41cb842503a219e431d83af074a0b8c08e86831dae201c3278959127226c445080ab01fa3842327c33d068214342fc8397084a074433c863b075e0e94171811d0d063b5c40380cf090e253c4968971131a225a243c3970f5e1ae43af4397900e1434171811d003e00c41b242ef8a1a238c28682e3023a007c01882ef06cb45c406542ef819e20241cb892d13161434171811d03a21ebc1a1833d0682224c32782ef1dd217f44b8848706c9202628685f9093f20843e543978a1a0b8c08e81d1075a0e9419e801f0062201c404844d093e032c1cb82e3023a007c40380310a1a202422680cb074a0eb424f833d129226f40558e1d090627a2404c80905c60474403801f0062030c44981d1067a0e5e6e082e3057a0cf4431839690130b8c08e8807003e00c406180cf074a0cf44258949014a0ae470d82ef0eb227ec79b8854900f238c286c7af1012201c40482e3103614343d7481b9012209c41f881a904f178c404c0cf0f5e261c41380cf130e202445587cb0c0225ec29587f2907f0b8c08e801f006220fc45748098f5e033c43b8808904f209c4c5483f819e1ebc11086050f9622f441f48cb8a7e41da45ec2210c0a1f2c43b48af81961064171811d003e00c40658603019e07443d786790c6a21dc41fc83f12ed22ae283898290371ebc1a1833d06821b0435b875f0c06109443b89df0c3218d428387528ebf206c3af486385c604741d6803110aa046442ec9fb0eb11d7e171833d0ebe074434182e3023a0eb4018811905320b4c4fd908d1229215619e875e90370b8c08e8d728a1b04741d683a5067a007c018887713c6186431a88cb0a0e274c30186050932032c4dc894509060d960558e1c85c7074419e87af06ca0b8c1a185050c0223ba171c2e30a1a00cc00f81b310c6074440d82e903d9206e1b288f68bc7201c3d742e386ca0b8c43180cf03a21ebc2f18855103518261a1833d0c1121560e887af06ca218c17185e30a1a065c42a891086cb14340e88033003e0d94913822f86860cf411743658f5e0d9417188ab0a1a217445e436586ca0eb41d28f6b115d178e3d782e70c0a3c4c43b450d8bc6143447bc7af11df201c171450d8bc60b8c3d7850d119b277c465c6c1142114363d782e30bc60d9443b86190a1a07441a183410a0e199446586c103e22432465c9e311a60d0c19f88410a56276243bc87713da1adc4f148778d821ae451045e385c607443d785e30bf221dc1838f2911a61ae447648ab9d66238244aca190d72277a43bc61706ca0d0c1a088210cc9178e28685e311d221dc4d48343067e2104465487786ca0eb41d28449092d178e17187af0d7e0d9446983ad074a22ba286c2e306ca07443d78877112a14342f14895867a14244fe86bd13f121de1a1833d10ee47ec4ea86c113f121de1a183410c2e14344ea86b913ea2254500483f8d6a263a171c0cf11ee0b8c0e881ea85c7218c0198877003e20fc8d980cf06ca0eb41d282e303660ba44558987115f3ca42fe849685c70b8c47b483f819e21dc47b883f130e22ac0cb88c2915725ec1a18033003e0cfc0d88841115520fe457887706ca0eb41d28033003e125c2fe883f1e5206c2457c877019e25dc4c180cf12f600cc00f88af130e3acc91348af819e1ebc35a898f0cea22ae295897e90ef0d940e88343067a1ea40e8833d075a0e941a18ec9092d0d964318365019e21dc4c581d10d060ba447b48778f5e074419e887686cb0cf43d781d106ca21de6e0864d1b79215635e890c86cb218c1b2885503a21a0c17487af121a1b0447e485586ca21dc3d7436590c622ac45788bd06ca0b8c4f24365917a25244748f2903a214344fe833d003e00c42fe89bd119a212c42a8365015213b470f48cd86860cfc22788411352232e2968a0a90ab212c19e801f006226f41b288548a1b0d0c19e850c917b07441a1833d045e00cc00f88e303620d0c19f8a151082282c0e88f1d10d922be45589108a1b17ec28648ab90c6074434182e91212227e7b588b6913b0d0c66c4863819e07443d78863113a227c440886f0d7e1ae444288870bf218d433c47b7a2aa1eda44fc0cf10c6227c3d7489d819e218c3d7889d1102227e360886e913b033c431889303a21ebc1a183410c2e21bc35c887d110e22562838665060d224e1d683a50939224635a8a10911f0eb42fe8f2691171ebc00f80310186032c2268818861f0c3c91c4875861e081242bc0d11d1d20b644288810d7621ba33ac343067e21d2067c0cf0cea07440f64675916e033c75d45bd8b7a2492067c7af075a0e9419e801f006205dc0b88179022a19d416b82df0186)) (q (ReplayFast.packedGroup 6 0x1fc447942af908a04aa13dc5f90d8e127a127c609067a00cc00f824e84f318bc50c40bd872e02f2127c1ab0a11091e4208a02841b0cc437241cf875a181c793412b871202f2084c507025502f64d08507017a02e4084812b8d9a18840dc4109817a268405c896f132e269436082790f5e1b244d481090256073c3fc8eff041a226c84c82ab05761a34498420d817a268405c816d021104ae4d289a912de09e44cb86c1132212042f487f70f8a265c1a0833f099a128c702410988b625bc4cb89a50d821ebc36489a906860d0408482bb056224c44a9860b1dd104264cb89a512de1b043d786c91352410478b889b1e32247205cc50712de265c1a1833d135a1ae417f87af041a269436f82790172042441a845b0c060ca43b791d91e1a4c1c13d85e70a0a266a084c997135a04244c88441132604ac0b6889a821309e435c85e90ff23bfc84e40b9932e26b410689a504f21ae428383ad06820cfc12380b9132217a43f78edb049e254449882ad12a6042425e889b01ba39444c9424f85560eb41d28033003e009c018886509320ae4157893111f2254c302856d048902e61558033003e009c01880b90d1a219415c8930848f0d0c019801f0682009c018845b0c0647642f0863b12a60ab41578931092a2192106c6b90f5e00cc00f802700621b4c4d4820d05560af415d82b111f2219449889531cfe02fc4c8868f048e226a106c6b90f5e1b4c4d4820d10263bfc40687bd0c5a39f44c8909f04ee113441a420da02e0d1c25184a5113614344c940bd817a08340bc89a10a0e1f2c30185f908b5083605e8997135a268436b87af0d6a059c4d240bd93520b7405e86cf134a1794356820d02f220d413d87ef0eba0eb4019801f004e00c40b881771136219408a83110e8e254a106c9a906620b7205ec8c9135226b431682dd0d5a265c14289a10a0e1b6417789a50bca02f410687ef11ce0c241a3891d1f76226a106c27b02f220d205ec9a50bca0b743568993094a08344078f0d0f56073c7fd827b049e20ac4988835219a452405e8990841b18b416e86ad06120c2c345891d11361614106430b861612ac8ad472d8c0a178233ac61724a5125605f84948ccb23344c14659803e00c443580c519a50a1e00f8031050d18be44889de8c4317e43e540b98172180c24ac33d06821254212461b86860cfc01685208bdb09ac12f93068bc70ebc1d28579207215fa016c3af003e00b40138031067e4c6c98b85a08b87185c30c86dc8b0f2844501852b13e914c61a18ada8a5f096487d450d86820cfc072843a84f709ec310450b9056214c4ce8531140d0c262c38308837306e416e898a82330b7408c8a2289c70ec48394487863a4b2a215c34125f50fc619d879486cb0e0c7b74353877a3f2a1a3c6b125a50c4615b930085cb0eec38a41678bf2059a171c31323b90b7632480fc857f486c90c409d8e5a0272066c3d3019909d602d8f02843b181c1a9417586860cfc42041298a5e236a07ec12911c606e409480fd130605d4243897b019e11344b88347089e25ba0bac92d1306121c4bd80cf106205d44b8834712de110c4b984f105c905d62fe8f29118503f60948119075a0d0419f80fd04ca09741898311061a087419589ed12da22c425e85ff0876252c4e882b5255103f60948289066a007c01880fd02ea0b7498f836505ba04a444780310592121c15f82ab0232033c019801f004e0fc42a881e708560b8c42f886710c221ac2f8862f09020d1c32c8865100a113c3a68275103d0b8e24282e30136186a171c33f089e0b8c7108fc91c3110ae08c809b13d90fc62438289068600cc00f833f03d606c442085b303aa06f404d912a857f0eb41d287c082eb05dc08c812902ea238c17941758062245442e817481fb24240948289066a0eb41d282dd263e1274445888f0512033c89788230bf621f407e89f514fa13ac71341298f5e04a435d81b912ee1ebc09486bb1092206404d88fc846715a40ddc19b0a1105be186827d058e0cd2094c1190372261c510831302524c7c4864129928a06e44c38129057e08ca094c1b9130e25140b781bb108e04a4052823382ee22020ddc1b902f2261a0bac31311b905be0dc89870232288418983ad00621d243ae81bb108e05bc0ba88a9022a220498088dd12cd06ee08c8a21067e06ec06880d311524b9c4e541bb8372261c4a281770376220208cc7af0d0a0464424421d875e0eb4133830d193d04663d78119142a1ac44ef41198232087422784491096110c4f488e3137a273c4a484a501a602a413987a70fd5087624381190a1a26a208cc4870f5e1ac44ea862d0f5e1ac430880cf0bda04642278449107a110c47189b11382087449c41198f5e1ac408c823301fe26c2119c7af0d62033c1a38996843b0fc410e84f109c6170c11941198d0a04643d741b98f5e0c8c0dc8685023106e62f1850b0372121c50a41b98f5e21a42858a230cea282c30988e312920874138850d135211244de88e91e52110c22785c7139e212c58880d31252236417d81b9085514364fe80cf068e26f42fe8f2911d1142e3d786bf0bc6142c4148869252a171c79488d28a17178c286850a8c3726b45008347137d14363d786bf019e0d0c19f882912424b9c17d89c10c2a234c89f88e31e5221044ea89390bfa276410e8271136206e41a38997089e) (ReplayFast.packedGroup 6 0x195a1f6c01f25fd038e00f80e2838f007c0e340e7803e039a06bc01f01ad02be00f80ae876f007c75143af803e3fda1d6c01f1a7d0e9600f900e873f007c7f24397803e16721a1c01f13c10d0600f8636867f007c84441c3803e070a19ec01f20250ca600f8e9a8623007c4ab430b803e0eda184c01f1cdd00d600f8034844b007c2c0863704490c1e04a911885ff144440585a2845f07a42be41e391763f3a007c1f9001d01e61bf822e801f0a54234814500f21c0c38b8735001e041a0efc1e307423cfa0c5c32717c9004e009839f24b2062a008c54103f6448423280111df1003e00781de85f3191415342ef8022468a171c0430cd10b763ef919085a3150423282950e3a0fc2166c03b0ec10abe18986cb21190a5e2358f9e850f16ac835427b8dfe27ca13cc6530aae394c8f742718b9611f2127d1b1064e37f2123c45b03721162119c00b1d2d08be1f18799121e4bba112c1af035a060c30585e08447167c602421f825a1ffa0f7c54103f647a47a141cf83823c820e5c60b13110716037847b1d2906ee1fc83fb1ffa33520dcc6071ea106de29e902482eb007c0e281cb006904a600f831d038d03f600f8f61256a1a9a067c27703de233a05ec38b07cd02e68608f21176900ce1dc8f4c806334bc372402d87720e341b9918306e1009e1f685b4803f0cf419f801f072a0fb404088e1003e0cf419f8395004e0fb401980fd075e43642d185bc804f009c05c801f01fa033c19e833f039e1b92013c0b90062009c01680bd12fe04a41108223127e0ab44af4129804e02f44ec803101fa033c33383ad067a4c1c3e5861d13de28344e284a51a7902f601880fd019e17b429840b981fa033c05c86d7006603f406780b90dae009c50140b9806203f406783af074a02e4368857f025215e205cc287003e03f406783ed0db500c605e8031049e009c1a1833f048d00c6018803382ea2382018c0330b0d009e01380fd067a02e46e04027803e1bcc01880270253222447041098196112c06140b9817202f6379801e817300c42a889090067238419e81ba8063144400f86f30b0d00b607e80cf0cda0cf469a8d37260d009e07e80cf075e0e941a1833d068223842bf911d0c0219b40cf8027218600b498386cb1dd20bbc69a402781fa033c2f6882f18864c1a00fc0fd019e0d0c19e833f04f602f42d78521003e04a428582331039007e13d80bd01fa033c36c8109017216c4117801f006200cc296802711ae0aac6018900806703f4067827b0da60ebc1d686d90212141c30b801f006217fc4e98647017a0d0c19f85af0a42236c48182cd1805009e07e80cf04f61b4c1d783ad0db2042428386170bfe274c32380bd017216c411785af0a5a160c1668900803f09ec07e80cf0db202f42d8822f021202e401380330c2e141c15d801f0c46274a019c27b01fa033c05e85b1045e1b4c1a1833f0b5e14844368a0a806309ec05e80fd019e1b6408480b90b6208bc1a1833f0b5e148449e852d127d007e13d80fd019e1b6405e85b1045e042405c802704e2007a013c7f30a5a25ea00fc5f104f603f406786d902120d0c19f80bd0b5e148405c85b1045e0a5c31686d3075e0eb432386ad0066007c0138031036e14b42c189d512f60abc43382d1120106de13d80fd019e1b640848343067e02f42d78521017216c41178297067a37044ec87f313e241fc27688708253232409488e4825718742c940fd825609ec16e812b044a03f40dc86e5108a112422182ff06861b841a086231dd20f6c22786ad04f226d4240884305f209dc4aa84d1036e271c17189630f921854069821f0eb50bfe09589de85f304ac07e898285c70d0c1a082ff05f22864774896285bb04ac47042af857a39ea14bca010a5a2832095c6f302550a1e19e833f072a02f207ec33d067e03f409581cf87da0e5207ec17701fa09ec225822506860cf400f8031052e181c0e780c3050e0abc2f18ec8855f0ebc1a182d7047a327214bc27b052e112407e427b874a0fbc05e427982561bcc1128a14849f093c14b4119837a168a07ec225075a0e9400f803102f205dc24b80c501fa0cc416e89bd109622144f480a7090635ea07ec177075a00c40b88115003e05e40628225074a125c08c80fd19a620b43d786d110f903f60bb83ad006205c408a8747003e05e406286cf1cfe03f41d68031022a0e9424b89bd110a25ac4f488ad131a252208cc225075a0e9424b8119075a007c0188179066205dc0b880c5022a334c32c884f10de221c3478884844b09e4157812b07da089413d829786860cfc2c3884111c109ee1a1833d0f5109e60b3827b04f21ebc32782790f5e3dac47688d30d72230a13cc2790c2e0d0c1a086d30cbe097c14b4279861217e411282af074a0c1c13c86d307de22742248443089e286430d861113be258c4fa89b51086271c501821f0c6217cc26980d3094a3a4a13cc2250f5e0c1c3278f6b03da22da112c27904f60c2c3d782790c320abc09583ed0cca0c4c17182251d523bac4704225803e0cfc12f8081040a0892185c2790c321b242f6831084f30abc13c85b10bda0c2c188d307052f094c14b430b84b60a5e0ea88e084f30abc3d7829702560fb413c42978f5e0abc14b908b0ada227a14bc3ed052d0c26111863b06110a5e0b3864e846308c48b782968613185c2fc89d285df))))) (q (q (q (ReplayFast.packedGroup 6 0x3fa217fc1b109ba2b62128c0031b5a36ec2d58ddb064e00f410d86fb1d3108ae11e8363000636ec8c780550a8631dc2708401003a4c22051c3410cf9028601a808b87fa0262043cbf70a562fca020c0810a8a01b40018d791ba601041e08fe108ba17946ce90270dee1e0437e87450df21cac3d9838300aa00fc0018d0f1a16151419d817f2582179c0c484e509de021c0458089045602840518d8d075e37541e7836905fe08542d582511bb61f84262864b09191796036854500823f8422e80031ba634346888d790a022354200822503ce36b409280391d321be437e87b30e8a3ecc8638e0f1bb5089603685451fc223541fa80490a020f042c08225068214bc50985e51f5901060018d791b7601041b1918f1ba63d9c7e0460789e20d2a2f7c3b7092a17ba1a5c03d0efe0d2a2f2c18309be146c60681b28b83357c6ab85391ac9164e1318f2113b5150e01e8f851d3114e62028c768847375c3168dda882704ec07a8049077e108c2098eed0cea113c87045178a8a079c98c410381ea040a289cfd50ca20e9c80183f51ef2248a274c501078d134e94e83b6838f071c1804489847a04e466b4467827a0cac0bd446395c22b1a230c65d092d0f1e33b8eca8703079c91d428788ce134a06acfad0d3a1702001c381078e1fec3cb87812162109c3cd892701aa000c1c083db06c60e549348001050e03ac8a14411878616ac2a143dd8faa0dfe37b8e9883ef108402490ef2382104206ac1f7000603540248415253643ba0fbc04b000603547e68d1d1c5649a46bf41b589861222001d083000501e634e904a800703541e383db0676000c2a88381036a164c04f8dbd19fe1fec93489ff0f321e7c3cb879b1aea145c3a28781124e03d4858800101a601e48c9853f209a36220dac00301aa01240da87fb24d241643cc8d7b000a1cd407a841d020638ec6d790b31b1d06d61c083c70ff61e5c3c090b10f36249c3cf874513fe184c3cc80d5067649a42898517000203ac06980790206339410a821b07ba477c23181f704ee13a423081b4820710747704079878e085410d82fb04ee03b438686f100f233da001c0d5078e0f6c19d81031bbe182c1bf87fb1b821e643cd8049124e49a482c80011afe000c075841d1c76364c77085e48207012c08185930a7246d46de4593a36a357a29cc04b24d20a1c07a83db06c60e541c080d5078e41643fd91b513fe000c3cc879f0f2e340428887450dd61e0485884270cb2164c27091190a72103c30345939a02142c4db85928cb31c5c3288d891bf2086c6d4832303ce08f409c866305e9194623d8fd48b2703d42294287a36a35d2081c0d507821404491810324d2355a081c0d511aa106c20683c10a02248c1c082870a8a0f1c1db845d24d233a46758ce520b21fec4ff80030f321e7c3cb879b0a22145c38b87450f02249c285821b216200042f080d30c7211ec06785811ade040c0f38cd2850f40843fd87970e020a1c4018d6a850f40841ed828701aa027c2c98de11b86348468f8e2b24d236022c9d021050e0f6c04f8dc301aa012414390211bd60dfc1e3833b24d2360407a841d1c7647846ca429d825e0a7408b4561803643aa28ac5490ac1142e2a391c0898306cc2978c0c850f408406a91b524d2370c6fb8d8081e715048cd40d5a0ba03cc6d187fb0f36249c3cb87810f3e1eec3cc8cef19e60dfc1e38055204227fc8588da50a22145c21382871b42142c6ad93032122050c06a81f31e5e13046cf86850d2e369c264864d0d8a0e740008039019d142e6d183c706763d046cf92691ae2245c8e88d84850f417407991b51b321fec3cc8da3078e0cec1438d9f0f3a479c6c242878946368c1e3833b0a1503ce82e85931ab614546cf837f236a36640798da108d646ac3ea8d710dee00e47a540f3a0ba46d46cc85931ab640846d285151b3e33d4678837f050e1e746d38d8507c2418c0794593a0ba40846d285151b3e01b41d68da107860edc236846f19ea33c41bf91b51b32105414390291b4e4b641f0803720ad145682e85150ca236843b88cf519e201b48da92691b3235c41e085928caf05d498b4651a0ba0f1c1bf89f31fd636641e087970f0242c4213879b124e1e7c3758e99000200e40758d71083a248c27084550c3e14e228ad05d06fe0f1c6d28515234a421214bcd671aca0a5c6b6446388c6134a327c143102d143610a81f30a1a01fa31dd02906b118de1d6890b202118be27092d8898313041d885a88bc70f0c20c92810bc518b62d591008c431064836461b863e4a3a30ad0291245102e09e840a86db0db42d146118d0a4122305c09f1ad108be2a2822e8c133e848b446078c3e115a2f9c45f0986123c88a45f18a961d4a2f6cf330615179623287171f0e17922f4d2a50f31179e01f902e8bcb37e46d941e380ae078a2f1d2411f6a250c8eb45bd8eea3f022cec6f90e564b022c9d03f1245161e8f890448b073c04063457fa23e487a2b0c47506150b4609182d08aaf079c840454d88ea153418545438a8a3f12298c43b08a514b61ca8452899b133475245218ce24a42286c14322f1142e8e78da0867b023c816833c8a0b43144f744d38a861e2a268c3410949133637f83e6894b430c750830a858b08b432882c4893f0e147e1401f803e1d4224ac01f0f49120e00f8560889f007c98843f1803e) (q (ReplayFast.packedGroup 6 0x366c029822f03a6033c6cc808319ea0f0c2a8804b00ef0edc237846d00ed033e1c583c3007a1c6c6ad806d076e0eb422e8da10792439c7be879f0f2e13843a286eb0f2210440678da7098e14da067c3c30a8a033a1e6c327098e3802117c083045e010402992771b720e2c68483c30aa2012c2a2806d076e0eb422e846f08da372c81483c903a610446e883e1098e1e7c3cb84cd0e8a1bac3c8804d0de508be1c5808300a6461c2a8804b07860edc237846d00ee014c11783cd07860edc0e9845d00ba0f242a28407093e37141f084c70f3e1e5c3a286eb0f22085428681f30961127e33b85ab172647dc1989214880f127c3a2879f07c2101a24fcda91c1e101e3328dc4879b4b7c117c08300a60f0c2a8804b00da461c1db83ad08de11b493b80771b7d033e2bc8677078608ba03bd0290e4d014e03b8d9f0106010403b8d9b07160f3426181d300a613cc6cc405380ee01046cd838b079a130c22f89f30f36249c00087970f221e7c37587450f321ddc0e983c900ba33bc679803d1f82019c0288053080e16ac6d384b103e6165c10c8377019e109c97444078082366c6778cf30c1e01f457f80cf04350f3603b80411b36424c6d0428783a62e4a13dc4b706ed01de13d849f080e35943088ddd009e0f3401d8d150aa2012c2a2838b24e62f5c37c86f7124e05143bb87010f36363c7d3807707c201bc6de81f31bc63f841e083990b56431c23d8479050d18460278d150aa2012c93986f90eee3e9c1948dbc880f101c1e4827b093e0e2c30884c71bc616ac0e991bb17260e3c6de4611893e0e2c13d81d3254e13cc6de4407893e377413d838b080d183e3088e6089cf18942f0449f84f60e2c0e984e7098613cc24f44ad884e12b224fc38b09ce27cc3cb87910f3e1bac3a2803b093e117c26183c904f6020c0e9805d0a8a14342d58dc50a6f202c258c5ab00ba15147308537028605c42b584b1170a1acc5d344e784f6020c0e9838b00ba49dc273860f0992349c6f4838f0b562e4a307c08304f60e2c0e9927709ce0e2c279c38f1719139e6df8407a56e07cc8944403a0523dea194cd27071e005c0108406850f199c2f085190b4509ee020860f1b9209ec6e5838b03a60a1c6dc8395254e2e4c26485ab1ba10a1e020838b1b9234240368551009615141e0903f0652248c6c58d7702420a1c2d58dd1099246c426687990f3e013438b87450c9e1ee2143c5790afa3b9c547427b808200ec6838d030792130c13d8db906720e1c36a90f309e6139c3cc879b0e561ddc493910f1d4a0004201800b00a20624143878f0e26236213dc3c108be130c1e480410a8a09ec1c580bd03a601343cf87970e8a1bac3c88ba30b563744379c80b0a6f128c036807f0286056c0b884b101fa2e142d486b70a6d183e02088a31ac109ee939838b04f5127e1c29087093d13c6202860e8087010c27883851e0a0f8236cd0fd04d914de28885368c6f100431b46d38986117c7969114814701b40f480a28c6f0f0c31b41b58f321ecc0da46c988be049497846c58cee4c2a346d1610b261a9c33f468b83ce459a33ac57706d30d0478041df8af641c48284107878611c41db4041820e077c03783ad0081077e0018d8d03be041c1b4804089cb03d432e4369878649020efc107000615140208d7907860cfc0368d63100607e438187170e6a077c8a58dac83bf047c14a81de83cb048c6c64107820e01020f1d23f0ece0792083c0031baa041c1b18614820f000c1b480411af200e40f18d63020e36342388131026e49fc6d684e51bb5078e1e180031a1a34441b48545076e19a4236846f1bb63a6488c86fd07021d147078dac820f015c1e7800308d202240a28fcf03c61c0c08f87171b5a041c33b81e70526437c191821086d3010400183c309de0da423883b71ac50da6001833b1b3a363402a803b1d321be40bf801506d202246bc466987860edc23784110b5613e427f93128ccb07a439d461587861064901839b01ea3c1c33a86610cd6088423688e308b618541ca465d83ce12240178d868cb305440bd465182be380a252c54d0949192e2628dda8c23050c03e86110961028e1e085451f4a15f42c085ab014518b61ca8a9a808313bc02046139fb6390a305c0a9146101062a8804089cb0c9c27245e78a2e3e8c46a45e58b4606f416145c192160734444908e8b3b0244047847c8a8701bc0478034858b049470783271dee0b12277c05725e9139602b83d304210b0e94f85a2808301041618d68891b164c7b04271868209c433e42c3808212346b280031ac64a141c180550006358c1de85ad0a8a357c2a1803d18ee13842788e9908023a7c2bc8d5b0df2079c32480450e2e1d946ae80f51c7635640918df9052a021446282c2891b01040018d6300aa17041c992c4873301bc815830a820b25543714041808202040018dd68083041402042bd97062e5c15e8a84820b0414040836980063674001836306d236ec1e0892300aa0e0c75284e10b390da68c7872e85ff0fd41fc8450820b0204082425183060114036827523fe06c405780b1016a161a115c06d06823c047d1867d0b9217e417f8a131082168c2d0820125ca3b1422a41059bee000c6e980450a8a0d8c6dd918f045636b41288055007a31dc74c84010df21bdc38b87350f0203d471d8d8d052a048c082839903e6) (ReplayFast.packedGroup 6 0x1b940bd807d0b46147c97687ab8c4e25f23c2c74315522ad41588aaa818b36b41c58ad0803b03d400e40b7810605b48ce401d816e0074062856b0b563c0476f8340818b02dc00e80530472031405886648e27302c60486bd17c919960b48507010601748c387aa89672efc5d78ba483cb31d459084ab18d90316041918700ba01b4029801d047202dc2838045018a02d43b687850e25031605b801d0f6a45ac7ea854500a6461c2d588e30472090c28380452546031422a8fd3011a02442138a131d76303480a85e11da205ec97992b70c8e050c1bc868509664afc33281e515421fbc36086bb15951fbe71a8a968ccb19947b284c70edd199655086650d762a8a332c6651bd112ce54e87a71eca0f9c1e484b28f6b461c02e806d0b56238c02982390486141c95185450ade007c1db808d012202d480a85e108aa4adc31f90bf0b511e563ef87b48ebb47249678af115d91b4e6f486d31bc500763ca805314263ffc05b80450eba06c43f7801c8fe711d48dc47958fe61d7402980b7010605cc02e8fb90b2e1e54041805d1f7243642cc859703e601b42d58ebb025a014c2b68309010a46f43fb87df0ff7192c3fcc4c7099237723fbcdb7042a1cfc38b8de31bf2365a3f9c75d00a601142a287af016e141c0d88fff030203bc3f790ec8fe3165497283768fdf020c7dc8597099909ee2ca827a8f2b1334562475d80a601143ae8a130f291d763ae854500a601143d780b70b56141c3c781b11d76020c3f0c5071cc20804077817a8ebb1d740ad80828ebb014c06c8545008a1ebc05b85ab0a0e1f8476887eb036606c42b7856d1d76118c79480f50e3b107c063446380a6141c06c87e10b56154438e808300da057407e87df08c61e9c2638f6488c71d7423147eb805e44423f0c04500de023c3b6921e8fbf324c9468ccd0d66323a3e0c61d23011ed63278db688c7118c6d647afa30e1ed23bfc77f192231ca3bfc77f05760ad462f477f985e0ac461e452b98ae336c15a8c7a84a736b46d886d31b5d02de2a287a900a6094c3bf854521861f042958239016202dc02f87ae8fa315e42bd83ab003d1ebe2a290c301061eae3dd8fb88a57014c1298545008a03d43e5852b12aa1eac876452b80a60114129877f025a3b4407a87c10a5602cc3d747cb84ae060408c81b08f5f014c2a290c3010605dc036805d1f7200d4266859f0f9606343d747cb80ba0a443ddcfa920291ebe37187af179e2f741568be68f5f143c6db44cd80ba133467c452b80a601143bf812d04a603d406490ed00460234048854502320a1402992a301063ee422a852b0b4242fc3e888988a573b442a290c300a64a8c3d7859f237a42343dd8dad0a56376a3ddc7670f76314a129c25f04a51f2698d82050b491f163b38dac8f8305a43bf47bda17e1152295cc53064e14aa3ddc52b0f6730d462c82ad18f914ae64b852b19291d9e3b38db08f5f1b943498fc684a7094c0ea8bb28f5725547ff84a08eff1dfc2a287a98636467404147a783ca36b23bfc0530efe08e411080830f47151486180530e26023413690150a3e168a389c06d008a1db44be8712823314bc08c81d48eff014c3d180530a8a430c3d3852f0efe36b402292a30aa221e407a923d0052335c06381e5004600bc04884a11da206cc3b2875d0aee180c1a085e08f4f014c02287948eff014c3d1877e8f4b3b3438ecdb70e3a1d723d1c25504c601140ea8795a41a06c218dc31f063616923c7c02f0302291a3bfc0530aa2012c2a2804501ea48f466b80c71da2008c017808d012206c43b287618ec205ea3b7c71d1b6d1d8625087608ecb430c7758333065a046673c81188ec3154402585452186014c951808302e201f40ae90490ec21b943af8f650ece1d9438ec71d1bc51d9e3728db70ecb131c98647618c063bca3afc6e50aba36dc3aec74315662aac55a9065155104966e981251af107960f28dd28c97374c3258dd48eb7103c88c475180be0de4899474da0120dca3a4caa318322a5a39dcccb198e1adc646471d8246365a231cdb11b6e131c23146ff808a46dc37f4713808a1db4136805f086a03bc07446ff808a335c85380cb088204241b946fb9b0604946f146f38c224c34375cde91b8a378c01e90948c23184426386658986378a308c6111bb9193e5e68c0b05762f92308c4c91bd1183e8ae805f06e514de1c481f909e514361c480ac89e7013c1eb9278899b10f41bb44b18ce61602203c645054506d60da89f287c30c648ab82a2858b057c35084be845f101c5c24077864e0842029c0531b3a014c02080771b8d028e7eb8ffc80ef014c06780a31b76020c0298d111a1a0f0c03b40a38106033c0298dbb03a6028c11782c507c225342d58ddb00ba374c6ea84c515122d1c0bb8fb90ada2e142cc8407974e1acc5d442c5845e0b141f0d0010e950b1602e8a8f1f7207cc16282e916950b161e085450af213844ad92c0845f343411740a38106014c6d68dd300ba028c6c6812307c205a416243e19b1a36b494783e0858b07a453f40a380a636b41e08d111ba634342a28399014607a4023857d1af216ac1628dda846f04e411b422f880e08ba24fc05d1fb1101e02e8fd90b2e17621f0c29503d23b445a0422f871e0f042a290c300de0e647f0857906ba0d6400b86031d6a14647eb40cf87121cba029c041045e))) (q (q (ReplayFast.packedGroup 6 0x25f20b5c06d0a8a430c27f92a31fae05448c28483223e045418c816b003600bc0f28e7f13123b3436e829f153d07960d5828d050a3b3436e829f0e5236da061c54501060a84029805d015a430c02288790f4603d412c8239247a030c06387eb012e02440d58285178a1d846d640ad8a8a014c951801d09fe430c2ba85510a024bb405180970ae6069c0d281930336020c036805d05420edc2f7803507fa11f431f85a500fa079407080991f2e0dcc12c8379015a287c19a87a4815b334c28086e1017632c40568a871c9d02b66c88ddd015a35f20f2c0830a8a00742ba83b700a6064c03681a700ba00d41fe92a309fe430c2a8850125da028c2f7847d0c7e169403e85a126360a8404b8573034a066c3d180f50b0e1284148833307ce143415a836f0c1e15743d38f650ff2079415b8cc88c1f1dbc05d8de88a1b1fbc2ae838b0f4d0f9e6db92bf101231c466340a380de028a1b4c1251b590bf64aa90fd08864bca14fc6fb1b6d077e2b6856b06d206b20b5c3e10c820a7c98d8ef4821f1b9436d816b0632046c8ca822706590436979860e803b0074086808b8a0e020c05b816d230e022a086c5452186007404180b7081205b4045ce61040203c200fc08302da017473086e10dca167c2238376803b00740298545003e022c0a0817700de1434086856d0ad60ebc52d8341021e3a2c17e88d50106127c0f9859719f20de40ef83e70c961fe410a873f1b06378c85a8dc487cf2f6c5e682ad17c9077e95f83e6821b1514861850d003a022c0b48141003e014c041849f00ba0a8410087c70c9e14bc606810d03be006c8db410d80de15142bb810d0611193e02984090a8a430c03792a30c9e181433a8fdd2425193e02984090a8a430c95181ad0ac215dc909811b075e172c30185f9253a115421a90be8a1b0074045801f0cce196c0bb85ab243605a40a080532546151404182a1241e4bf4204c55125d9022e00f8409011615ac2d580831d7601b41db817b02ba0544138408b803e10243278eb3003a014c2a285510106284c2978ebb00ba1f1c3b28cd301164c64286811904fe2f146db8ac915ce1adc849908d15d51d9675d865887cf37ec1f3464f803e196c33385452186102400e8053254615440418a130a5e01743e3864f19a6022c98c90710a1a275c2f0811904fe0a145e28253051a1d92045c06d0aee022c184464f8c9e054411381128813007c02984090b5615b42b581ad1e020d0400c802b035d193e2a290c30cce196c7eb83e1246510262a290c3003e007402992a301060a843e3864f08110f9e1f38dac8ecb10bc20084548e5b1544333872d24ce3a9c46a472d8a1a1784347c3f907ea1152327c151230a044c23c8639044e1cb42b042bb8eca0aec95f8a41179a2c2c42b8bfc8577193c15d8b0717c61a3c5f6476597a6290c6008857161d0aee15d8bd5160a1a3c5e5410d821a296a3a1c0e100691b4e3de85a8856b0ad46328c29056e31122eecc41165a2b3c654888d14b9133665e8c4f166e215c53342a18636467204bc31922ae3b4200fc083012e16ac2838053230e017400e92a3099a39fc0ab801f02823ee40f985970b3233e41bb91bd06f210d480a823b1fae17741db415784fa05c48ed8e60803f007473f8083012e014c02e855102f605440ab8cd3054214ac036856f003e022e04583b68a572a8c54b8aa120ca2a62266c083012e16ac2838053230e017400e92a30a5605040bb8fb903e6165c2cc8cf906ee46f42668379088610bc30685e1038a17762b78beb023a08546ed87450f3e1b4c14d8d83080a378a295c083012e16ac2838053230e0074951816f02e23aec73081ad0b2e476c2b784cd05120edc3068fd70f2505be036817b02ba056c0a88cd305421e146db92bf249e03f42b78a9c812f014c041918700ba01b400e92a30a8a15e42bd83a70a56088473f801f032e1d0c0b781411f72024c0858097202a08ec2f086470b3e2b620b7ce7f0bba15746698151230a05bc0bd47439cfe1b9436d8177039605c418c92d708a917766db86fb151d14ae2bd85450af20e9c041805d00da007402992a30eca1d0c0a0817702d23ee42ee87bb061243640858097100a3b342cf91bd0a5620243fd877e8a574c3495f86bb0a5520160a0811d230e36dc3bf88050b3e058432385e11bb6183420086d2900b46f43088dda8f7701747dc928f0a8a15e41d3801d028217741e08053030e15442b0811b22720c642eb85c70b42058421287bb143e09bc4038cc10ffe17dc402880d19be1ae464c480d94d6215c59d4809a57e3322402c8050c534afc64686291995201e6db87ff1776201615d8c9b191a2cac3478c8a8fff316458d8c4b18b61a3c62747f794b22ca442b8c808f971f2c62247ef87160e2472647cb988e2c5c620868f187d1eee1488fa926391d0e3b285450af20e9c029801d0e8605c475d8561022a10223a1c08302f605740a88cd305421d0c3dad2bf15bd1d0e3a18ab08ecb15142bc83a700a6020c02e801d1eb21d940a0817702d23ee4372920f21b2158408d47658a8a020c7ac857b00a6017403687b5061214bc0cc82270f961d944aa86e48f6b014c00e80830a8a15e41d383c1230e01742a887b502e20ccc7308561022a14343dd42b595a62ae415a8aac8a1b012c42d8d311a5236b42868d4a8f6b151404191870aa2) (ReplayFast.packedGroup 6 0x2ce04a85ab018600740298235047e159c28380b103ce4a8c05986190b3216543ac82f1022a067450981d5028e4b5409780e0822b18647a48ed906ee10d4217826d0d3e1782059c053003a079c04a85ab0186238c2a28507046a037c5f585671e921f047ee80b1074e154408482f10526020c09987510166054408a4133862e4672084c1730cc903a62618de8818702542b385ab0a0e014c00e81e70a8a06b4061828501be1d6442840df942614bc0ea8e79037a16a2061c01d00a6079c17a80950b56159c0d682fd214e02c40418fb90b2e33e41bc805303ce0bd41768759025e0a4c2a88beb0167108c05b80b30f3102de1f183c91bd102ce38b8de31b2e3dcc6c1409581620e9c1d58053003a079c9518545218615ec27f80b3044208d40ca81a9016e0b1c16c830f02f2017c01a80c3012a2e7489785d7043a115406cc0e102e2045a061c54521864c6c323830704d902de029801d03ce15ec05981a9032a08d411084e10a8a430c1e083ab016e030c04ac6930d32446402f8035012a0fec36c40c38a8a007402981e7078202c42bd84e1016608d40ca81a9016e0884951875911c60bc409790c30f520eac02f86a7006a175c070821d0132035c22a40b78dc2238c05b40bba5ba365a059c053003a079c2bd84e10a8a0f0420480b3015a284c08c82ed051a02dc3728758816f1b7406140b380a600740f380bb08121514059832b065e0cc405b8759109902de861931b0b4209b402f80b506de03c40b880e88167014c00e81e7017615ec27f83a725460bb405980b7242a1b8437284cb1dd102de1e080b3003a014c0f382ed0eb20de42bd84e12512043a059c01d00a6079c17a812f05da02cc73b86e081674bcc00e805303ce0bd409782ed016215ec2a290c307821d642d28315016e02ca061cecd018502de7cb85d7055102ce0f382ed062a1d6417a84090af613840c380f1016605a405b40cb999633243598c8c81674a2405940b78f96043c3fb8ca50d7e32d205ac05f0e9902c600e813900a600741d583a7016a08f40f380b705e60bd418680b10ace155c6c382a90a5e0a140c08ef4816302c405bc01d00a608f40f385710dfd02c62a2801d00a608f40f3917305ea02b405840b5847a011404781331eda40b43b6810901be03646688f68815f2f7c6db92bf0e25028e7118e6509e2392a050c59924ba3d82045cbe117920ab45ec401f92160d0200ec053003a13fc9518545003e141c2b380af0f5e028c0a08cd3011626242d581bf00a64a8c27f85670a0e028c2b28569010605c402e83b70bde4a3c3f88ed10e9236dc95f91c8811702bc00e801f0ace014c27f808b049206540d48259010601b402e80a1076d022e057801d003e15942d58083011605ba057c01f0b5602bc00e856900a605dc75d80b4816302ec05840b5810605e40ab80bb19ad02be00e801f015e15942b385690b56141c0298083025a01748c38fb9076e17bc17c85970b3233e41bb8443086a405411c8bdf257e1e52058c0450196042466b92f31d8a06ac0128f8e815f007400f85670b56141c0298545010601b402e9187076e17bc058802f012202342ce863f016e08e447180af016a405436940b780a6007400f85070ace020c1db80b1254613fc8c380a305f215942b485ab0176284c89f84630fc102c6041918700ba01b402283a525c2335c05b878e803f007c0bb80b0821f1bac6ed410b887203a2061cddb07161baa059c38b1bb502c600f85452186014c00e84ff0a021384951808300da01747dc8201016210240a08fd7090602cc73f83a5021e042c36187f30c8e167c67c83790de6376c325930c81670074041806d00a64a8c2a290c30162102427f801f02823f5c24180a3054205cc0b480b3030e030c5ef831907c2483c96685d7043a0aea061c01d010601b402992a30a8a430c058840909fe007c0a08fd70906028c150805d1f7205a4059811d0aa236b4061831907c2483c96685d707ce094c10e8a1f0ffe202413785f70c51030e27f8fd70a8a484c34086c3017640543f9828d0ecd02c6041805d00da007c00e8053018602c41d240c38a8a014c041801f025a025c059804524d601b40b9801d02d62f7c061416b80a601142a290c309fe4a8c2b8848309a20d042ce875b0191030e6d6854500a6020c00f812d012e02cc022926b054205cc861801d018630ec06481ab0122046414691190fe61d9a061c053003a151400f812d012e02cc022926b023a430c200875b0fe6094a059c01f02ee007c02992a3003a13fc2a290c30aa24bb42ba80a3012e05042b981a7034a064c0cd8187010605a40b9806d00ba0edc2f780350b3a02cc31f86e101861ecc5c340c3a57e133205dc01b233d02b650982850231007e0568053003a13fc2a28551010601b402e80c3081205ac04b8cd3003e39fc1248989074a096404c83fd090614aa00fc0c300a600740568083081205ac6698545012e01b486184ff2546007c0bc80bb0ae2120c268816706821cb413840bb8a8a430c02984ff23121d2405d8db7225e157205dc1711cc2080402e89d7065a36c421a83770b3e02ea00fc0c300a600740568083081205ac6698545012e0a8403690c3254615445e2901d15a2424c00f857109060d041389119085e43f4078872d0f5605ea00fc08321261ed4041801f0ebe05ec313844321fa)) (q (ReplayFast.packedGroup 6 0x2be0ab87590c32014c06c808300fa00742bd85950b3206a40578b91142609fc18092e702da23c20d4d26d046a0bc40b48fb915de0c020cec2bd1b55063e13f80de82d73adc5c8415780a601f400e8115008202ce06e8dd080fb0074029807d072a112446a407d91c6014c00e8115008201f4897817702e205e42fe85dd159a395472e84c71cbd01f602980d90106238c03e80b31ec2284c101831f1ffe01fa059c0530166020c1db856f11c61d64936801d022a01040ab40b391c602cc0d685c714261a9a03ec01d008237442a2805301b2020c0ca818f11c6079c00e8111018a15bc1db8115008201f42e585c70bfa036c0b5847c832b0a3406f416b810605440c38561022605cc3e58dab0efe1ae43fb407d80a6151406c8083031e238c0f3801d022203142b783b71e523ffc03e91c125863adc7ec407d943e0a3c12b8f2900a6151406c8083031e238c0f3801d022203142b783b70c2e01042928fd70b5201f40bd811d028243b420082530efe1fe46e340c580a615140418617003a04542bc85a1263616941d3852512aa01f410182510ac2046c0a08cd3056a0312088c1e702d615bc1db864502220a8c5098fff251d063e47180b3035a189406f416b8a8a15ec2d0931b03ce14942ea83e0822b0de430940dd818205bc9468c8481b303742b485670082007427080530a02045406c8e43072a020c1db816b21a605bc8938bf882df32ac65486af194d05ae00e8053010603742b383b7008213842808d090ad2045406c839517d618fc17f9118822b396c72f8e490daa398a06ec01d00a6140406c83950a8a020c03685930cfe1a9c07e85d70aea045405680b910e614041ca81790e3e3e5c06e4115803a15142c9867f0d4e175c3ac804100a6140406c83951c8604540abcc631b55045692582f11f2e05cc06ec0dd08a903660ab85690ace014c27f912f0c2e007427c804101060edc7eb80d905f204546d54157803a23ac2a281570aea134c041415780a613fc89788e3003a01042a2867f0eb204541768daa81cf039c21d411591c644bc5ef410b80da07e46b64109861e1f2200ec01d0786014c085816b04aa097413287250a8a055c95181150b9619c42bc9203231a0264084416b8aa24bb400e810b00a61c942a2815707864a8c08a8671082e15e4901918d02b2017c0418fb90212165c070814682b3189411d860c822b014c08a815784ce055a085c05309fe00741e192a30a8a154497687af0215055e2a2826b230e0814867411587864a8c085ce3f0161025611f86730c19007604a8053003a079c9518545021604542be85810a0e19cc33181570f5e17820abc43708e612ec52d84b9004209ea08ac10b012a1514204815902ae1ebc02981330ca204520abc0530a8a430c0ab415980a6096c0abc5ef010504ce23985be821f0a14345410b812a0e9c085810f0105045602f8431097609ec25c410fa096166495b410b80a600740858409012a28141d381e7254615ec33986630bc210dc50784ba8217014c00e8409012a28141d3810b0d421a7488c843721fa12ec0ac826d065e007402980950812042c3508a050d3a446421b90fd074e12ec0ac826d046a12442b881e7246d042e2b383a70a8a4c6c96685a520962292077d2f30187334405a40a1977e1ac435d8bc0812b0284029801d03ce02547a785450812030c2c0866305b62e7405181ac8187014c00e84090142079c04a8f4f2546151427f912f0186198c0d0856505b62e74861830f015a06ac98d85a10bc21f2401581bb076e0fd407884548187014c00e8409012a02840f3908f0106461c195832f02e239842cb9015086a051a051c28501bd028604a80a300a600740f38f4f0a8a02842be85810a0e19cc33180b3016211f42e883f921fa1a3c762868b1e920ddc2cb91f901050286029801d03ce025405180a11e9e14043f784e1021d02c61db80828147014c00e81e7254615140378ffd0f5e11e423d84091fae446425840a180a600740f380951e9e1514050857d0b0219cc33180b301463ff423e83f921fa1a3c7628f4906ee165c041816d1cc1028e00c802b12ea06bc509908c8143014c00e81e7012a3d3c2a284e10a02028432486630342159493590c30b8244647fe83fd07f20fd422e876d0106017415083a522a60aa42d282eb014603bc0b540a383ce49ac0c3811d01e201f405886111612028a050c09500a600740f38f4f211e030c7fe84ff010602845f580d991c6287c17682550c8a0aa2061c01900561c4446840b1998a299c59b8c4f0c6632f204ac053003a079c2a280950cc615c42b5866d01620b6c5ce81ad263602de14281d48163007404a866d0ad6151405887a9211902ce4718f29035902c600e80950ce615142b590c30cc6014c95184090bc216942b883a703ce02c406f81ad1fba3d24173842f06e60ffc225817b00fa020a058c0950ae2014c00e81e70a8a15ac98d868b1d8a19b475986732186198c95184090bc20f042a8842f182a11541bc84010a1e108c05b87990eee443c6e2409581620e9c1d58053003a079c9518545012a141c2b380c3047e08d405982c705b21ebc08585990b2a0c4c08a814700be063c0ce80d90069042e2a2809500a6007406180b3058e1ebc11a823f0ace141c1d381e72546037c3238fdd1e9217842838179010605c4730810b2029) (ReplayFast.packedGroup 6 0x5ac19386190b2a23d48e08810820f1544020801d013601f401580c100a6151408381e70ada15dc0cc808304560eda083c5510082007404d807d0056014c6e88eb3022a0e545098bf717c2423435b8bfa805703042a88041003a026c03e80530a8a041c2b681ad02ae355426e802b0cc219dc78781f704b61dea015c0530aa2010400e809b00fa041c2b681571aaa00ac7ed88d5018206b42b58083076e0d041fa8e8b08fa112c32c416b864e2fa435a8bec82af014c06085510082007404d807d020e15b40d688e31ba204541ca8bef17ee1b045f04107820e1544020801d013601f402983c111aa020c03683b70682124c2f3410781820074083810f872a4302083c0c10aa2010400e809b00fa014c47186f50bf206b412c868b051e15dc6e8890b01060edc1a083950cfa11b4249853081831544020801d013601f4029854509f213fc2b28571020e129403680c1039e1792060c0530aa2010400e809b00fa06842b985450aca15c427c84ff020e129401581ab11c626046e8408b811636aa059c0c101661cea083c01d0aa2010404d807d0aca15c404180c58a8a0edc246867e81671ae4641409b8096350a03ec01d0a8a01f4059809b0b561a5c187867f218e275c3e4409b80a6007408a80b300fa01042a2810f075e020c0368495075a041c2bc858103ce3aec0ab815d23da026c1ca88d5009237dc7d681cb030606c204dc1e71d7604540bb809b018a1dbc7f140c5818a05ba083c06d075a0074029804109c21404083415790e644bc46082890b92476c79a410f816601f40298545010605ac142810f0ace15bc06f815d02ad05ae04183a7016601f4029816b0ace15bc0ae8157209505ae041801d07820e5402980b300fa1514187816b0af6079c19a8289218105ae2a290c3003a0e9c029867f0d3a4464088c42d1345043e2a280ac816701f405985ab24c903166e384c91b9102ce03e801d00a61514041806d075a02cc1ca83c111aa14046fb83af0b02112c0f38141261d02ce08781111426031403e808302d615bc05983b702ba18642cc84b5182a0c02059c041003a014c08a854502220654059416b80fa0574509854522d6462c0b5818f04fe1664180416ba2d6014c85391370b32412a088c07d021e020c06281110ade0ebc02981e7092a0a9c1db806d075a007408a804102ba0674471816b226e43440dd8275035106ee3508320835305046d58cd315722b4c1588ac2833b020c03e815d021e0314088856f076e11cc1d7805303ce1254153854500da0eb400e811500823ffc89b8eb723da36ac8e082b50bc205cc0a090ed0bfa2e42088c053003a06b47a488e302d644da087c0c500fa020c020801d00a604542a2857b03ce15e41d38dab033a412a062c0531fb601f4041806d075a007408a804109c203142b381078bde34e46a28d471a9200f42648932818b020c2a2805309f201b403e84ff094a15d400e811517e9023697083fe80fb01f42d58545011a284c0568119051a1b92046c053003a045408381e700fa16ac0208545018a043c2bc83c1072a36ac04185450b560c3c86190c7066605dc0b8830100f6405488f8ed1056a1f440468e7f2181043e0628053003a041c03e85ab0a8a13e428084ff034e15d41ca808300da19a41db90c30cfe18fc7eb847d07fa1b3c5da81750171031603e85ab00a6041c087808303ce031437285ab0a8a3d642e185ff1cfe0a0c370827502221a4c7f387d0818b16ac3728053008200740f385ab0a8a15e41e08dab022a0e540418411018a067618c8c628223470428d859f0ff9031600e85450af20f041ca805303ce0444062410f820e15d4058805300fa16ac2e1801d0a8a19fc3499119020e069c0c983fd01064b8402d8f2100f6168a083c01d00fa16ac2a28053263204541ca8bf4812302447f640dd801e362a06dc6190c7e17841fc83f508ad036643a85a6815f372c2458dc880fb0074029807d1f9a0e541e18545015e15e404180d900da0edc30c859501fa11b48e0826314260c7c947839f195a17fc7ff40d98a8a014c03e801d022a3f341ca80af07020f0c0418107076e0be402080d902ee126c6d582b50c2a072a06cc05300fa007408a8fcd072a02bc0208dd101ba151402983810786007408a8fcd072a020c08383b705f211b4036804111c606547ff819d1f72374430b83c30af20e047e68395022a3adc6d591c10efe0e7c06d86b10d72321a057c053003a01f4020808309fe13e41e183b71a1238fa03ec01d015e014c1ca88d501b215141e085810af2103420d8df700fa020c1db810f0c32165431f91c10bc1043e0298083008200740f38dd1021e072c75d817702e204442b0875d0226334a087cdd10fbe372c2638dc6815f02bc029807d01b2020c0b8810f0626055c0f382b31dd643020abc3130c3215ec2cc807f06020a147a4410f815e014c06c817902e2020c036807d003a043c0f38ebb10e62e448608cad09ba3adc2ed845900fe005c073410f815e014c06c8171010601f42bd810f1d7606b47a4827d251e0cd2087c1710106014c00e8545021e037c7a4816b00fd02be029807d01b2055c05781a9032e2e442ca90c08353014c2a2808300da00740d4805b00f63ffc50980fd0d4e15bc2ea90308353014c0f38759010601b400e8115035215bc2cc80fd063e01fa0d4cc630f89)))) (q (q (q (ReplayFast.packedGroup 6 0x17ac11841159d662e8a079c7e301e5037e2638043003a0f043568cc9022e037c357868502e2331c08a80ff225e110c27e8358831b03fc89784fd22fd045e356811681bf1ab406f80ca82eb36046f081211b2905be01e83871ef905ae96386a30c7e0c2a09bc05d0d120f24263879702de163c3c881f30a22398485c8376822f332c8e98f2501bf031498640438086375406f83c30086020c00e81170fce49546df8d7d070e41bc20090c8822f037c021801d022e36fc6d88de71b223e041c387a0822f49546df8de7007a0e1c9378f7d1b4213841e340df808637540418117008636fc00e8de71bba132492a80df08ba3f546be838720f5045e0218dd5008600746ee8d9124aa36fc6f384c908ca037e19c8541070a4182021c117031a010c06f86890d5a007409b8164822f010c06f86890d5a007408b81659b5a0c9c0fd816522be05d208bc18f067206341e180df00860f5434486ad003a07ec0b58117023211a40f38e2c832b055c71b418f81be36ea0c6c0df0086374c6dd818b88be0ce40b54175993621cc0fd91d5184d05ae1ea81ee81bf010c356801d098e037c8af816a82df017426383d50d121e7c3cb858f0fc61e442888f4306ee0e84256416b83f6309206fc043098e1a246654043808600746ec4043810600740218dc30792131c6da832721e6000c3cf8dcf0e8a017410b81f309ea3232021c01d01be010c6e140df8aa2012c00e816b078619dc09e8da51a42037a0b5c01d1b8636946f083c9007a0e1c36a90af09c210142728d8081bf037c24e4165984e474c610415783f6045e2a081172275046668d8c12822f1f942c6411599962cdc2558cc4821f28ac53d8ad710ae2ac2083c73b08521b0435c8cdc81cf04bc92240e3825e045a06fc3c3076211bc23691190af103662038ed100de0c2a062c6a90d4609542e38a1e812f472c04b40b187a2162204ac4ff012901e623a8078815f11bc23040a38c3a06e204ec3c30a41026e27c850a81230f0c408408b8652136a043c03f013901f600e927a80a701bc7eb830a8083038c0b2402b814636aa00ec5510082007404d80530a8a01f401585ab010e1b2c04580490a0216846fb84dd015a4792045c01d00561544020809b00fa021c36585450b5619fc0b380b0810f02442a28053005616ac2a88041003a026c03e865b0cd604540b58a13018a020c03681190516021c46a8fe108023eb4371869725860544057817a810f02442a88041003a026c01585ab00fa03148d7801d072a02442a28a130aa2010404d802b0b56020c08c828b04fe01f43368053010e196c1f080c5022a199c335808b0aee06640c683b7072a01b43f488410bb64b0c0738395247a45ea062ca130a5e1b1c14689551cf206f42d34091808200742a8809b00fa00ac336854500a616ac04380830cb60f84861806d012219ac08a80c511aa3f842008fad0dc6470434b859f25863f640a88023022602be08e80af1b8d031600e802b0b56021c048810e8147048c6c540918aa2010400e809b00fa00ac36386170a8a014c2d580870cda19ac324811501063d6498d85a10f8e13742928dab04a239fc0d68561036215dc02483b7072a02440b0814119a62ae455682ad158502469618151022604746e38dc90be6372a043c545003a00ac2d585510082026c03e857300a614043368087033e020c7ac87c7022a0e5404540878a8a007401585ab00a61544020809b00fa06842b985010cb619b41ca808300da0244363867e805700ac2a88041003a026c03e8053010e0f0446a80a300da0edc1a08493018a179a051c053010e3f34020801d00a6021c0158551013601f405180c58ada14040248df71e4606b40d9828502d614bc509900a8147179c28b85d50c6a21cc29280d8810f1544020801d013601f40158053010e19dc051856d022a0e5475d8b4281630e5406f40a38aa2010400e809b00fa021c33b802b02ce21cc1ca8ebb0171024629480b9176a446412b8181012205d2043c0530aa2010400e809b00fa020c03680a3016200ac0b38545022a0e5406f856d0ad6041c1db849502d614bc509808708e6055a051c01d0aa2010404d807d01060314029802b00da059c2a2839501be15ac1db90d30146041e2b681ad05b6077a06fc0ad218103162b28571018902c62a284f909fe15942b884a4805700ac2a88041003a026c03e805301620f04041806d092a0eb42f3856d00a61544020801d0136342411240b180561544020801d013601f405883ad12163742060c5c90baa19f2058c02b01821544020801d013601f40298545022a0e54041806d0162037c2b6856b0a2a0c2c23981070a5e284c0b58157010f15b42e48841010e2fc20b5c25b04d607520abc5e12382146c75b8c0d214e44da083c39517223d2475b913681bf014c2a88041003a026c03e80c1005602c42a290c321821fa42978a130382210460685c90baa19f40f39071214e44dc2cf904a8163238c37a8eb30bf21a2c0d6867d0aee1252015c053020e3f34029810711aa0f042a88041003a026c03e802b03ce3e8c31c80b08057041c015808300a61544020801d013601f42a28a13044a423412d80de820f1544020801d013601f40158eb30182014c0838dd102ae15b47598115072a284c84680b282af0f0c2a2857d00a61544020801d013601f433b8dab0316) (ReplayFast.packedGroup 6 0x2407581f303123ee47308fd9045202a415c82ad0286031c0808d6e84eb06f4180426f803a057421889a3097e09bc23a8fbd0cda1a92139d2b702ba10c425f83771f7a0dd209ac471026a0cf2138c66b24224802135c46b078643e47b19251083209aa137c01d08624adc45391bd097e0e9c0e484871f6e166c2bc426b8416404211dc783216104a630c8128826308ec0984265827a1c52130c1730295097e1e1806d08d61454185854708621d4c87f84e284bb0f2c7364117871e045a129c2a5071e1c9c2fa812b89ee13f420a83c1025623fa128c04921c23de421e835c849308142ca8627229d091e1e085491f5e18ea11fc3c100ba3f640a8812f0bb23aac0e491a10226006c1c7835c80830c6c02040d581aa08fa11dccd1047508d63ab823484830f04883423b878213f411d40d98546190c06c423f871e349c2188f8b19a2005c0308fb70a460d742ea83a7114e12e40af86a5242e03c44e4408b87820e3c045423b9fe20e6211ac3c9098639c20f2c65303c9022e668808a81ab03541c78cd081ab0e3c97984311f160b1428c80f101aa22620f2c38b03c908c62c0866d040908ae6f3913b1b41089639c85270cae4b6413483f681b7047c7c0846901b5088e3849234801f003c6c440e9899203a210ec32d0dbd085e1a08030841b1ab410241578d12055a102c5bb003a16e2101c37b05c507de099848283df13242638e6a83cb09e472983a1091e0f7a0e8c4ed1f2906a626383e4832f19344654165865e0cac136413186e6448c3a140df84821c7206dc2950ee502d626186c8815f02bc93a8dc1016a49d406d80af0106037c6e290db0366000c6dc805d0941037e06f80af24ea02d40b283c901b636a46c48469032e370c098811d03c9065e6c48da9012e3d4a098cd8908d20f2409881d124060e6c3249199120e07c40cb88de82633624234887b0716465a06fc08302ca036c2388131230a05440f683190352037a0f2c1ed120e0e8a0efc38917ad06ee130825f00c60d0a06dc0af01b649d46e041958a7a49840dd806681b749d405a8165015e036c6de40b5815e020c04f8dba815f065405a80af0397000c6e64195832a0a9420a8727071e01240418cf909aa3dd480d845b02e6126a0cac083015e05941e481cb07ca1e5c3c8879f0e8a0e3c0ca80b51bbd06564058194839702bc05a81650986377a0ddc0070c1106e61c589b2816b02bc0b280b5037206ea0dfc4ed208506ee6d3803b000637441c781bb1bc61c9c27087308377000c6e883c9098644543cf87970e8a1e4410a81f3032a020a0dcc0af016a05940018dd100920a946f1845f071e0f241c5899f23bd065687b91f31cc1054e816857e81bf07b460340b5815e059406f80b503a6054c00181d325ee37220c7c13906a9037e0b280af016a037a0a9c41521b607c45a540df871e074c31540b5816a01240a983bf0f3a395c20a80df1f360de4270818f1a26104a0c7c3c900060f8c3cc879f121e1c5c3a28d771b56362c234811f1e7e086c158855a831b0e2c65241538006372406dc3c90986117c88a89dd13ed02d60418049054a0e3c8c3805d226a33e406d83a702a602d407a841d12d2382c7558fb9018e06945a5415399f243dc0a9818c81b701b41c7804906ba0d6c28180da831b10d489a9187031a127c0e4832d031e189c4aa8e7f202a0faa0c7c6e504461b8a0c6c14119a63c420a9d0f7086a10bc67c91350662063404c8151093e48140a980f92639063687b842f19f244d402e918700da1db48ff81b90a4502d61c78fd1083a03d497983a908b63d6431380b4815f02bc6eb410596de2df41568b8681b7461c89a80da815f063c082818d1a1a376c6e384131af200e46888d0d077e012420a80af21de4384270846d092e19242ad90550fad06360828125a4be063a082c165031e06540c68ddb0106374c6d6838f21ee33e421a8511020a107407a896908b6138430f91eb1d6214ca082c05d1b5a374c3298d111a1a04940f68b4b153e30440e08fb904460cb4082418d80920e3c6e9808308be461c89a90f719f210bc2888ddb0662067c0c68dd88373197c15f419f87aa40d416e419582ca063c0ca8dd308be371c0418dad1ba634446868779033e144c1778d8c833f0cec0cf8d78832b040c6e9845f1b8e35e41e783830072015419d819500cd063e0e9818e836719bc10641b18b964a820a9c1530532038a0d6cc0703532c342548c1281b7017487b8cf90942110426a80db048d067e01c819d832a3a620ccc4ed175906567c386f882cb020c0b280710229063e0f58b4a82cb020c0b28dd5000601b468c8de91a2e372c1c7805d21ee33e41c58bf5172607b450981c10612040c07880e102a248120c6c2bf221a197a0b2cdd503a605941c7862a82cb000c6e541178e4e3aac67c41159b7e027c6b340db86821b6c31e80db0615037e337930a814b010c356801d014a045434480df1e4a3f340e98bbc81bf0074356811700860f0406f86a30c7e3d1208cc6b5170e059c5dc40a5803a029408a868907aa045c26286ad003a010c1e081190d5a00740b281e70329045600e80a51bb1037e3568cdf0d7e1aec64d818d19b9029600e84c7022e1a1c35680df1e4a02943568115020e3aec5d140a58d5a04541558cc7020e0b8416d82cb02e205e456f8c4f18de2cdc53380a504e6)) (q (ReplayFast.packedGroup 6 0x3a60008e5881a700046e340c78002367205ec0011b7502ce0008d10815b00046b140a999563c9465440839b8a0c9c6d44051841612e2025c631024d00269668008801b3de42b04009897a12fc2398050800716d405740018012000c0068db9001a0024000912d1abd000600680090716012c0008083015236fc1e483e30f36249c8d681f3093e362423481b923bd02a695b91bd0b3e43e2041c00d00120e2c025855107b616d46e18083015236fa041c083009500060068009071633ec67f8dbd015a36fc1e491150986117c3cc879f0f2e1e6c38b87450f22249c00091ad043607cc17d82771cc2127c0a18d89095e1ee406980ed0e1a07d437840ad801a00246de80ad1b86012c95b91bd03e6165c10a853f0e7e243c7af8f911dba36a46e286491a5902b6038800d0716012c2a883db015a0454041d2b7237a07cc28891f480a311d4128400d801a0144001912d1ac100361c580510006012c0418dcb07920f8c3cc810d121e366c00691a71ead00361c5804b000601440418dcb07920f8c3cd8927021a366c6e484c308be02cc6bb80391e6200348ef40b39b92040c9558dab00560792056c45f0716012c1e483e30f36249c0ca87968107000c028838b00da012c2a883db010637241df841508d61264851853b015a0f8c09e8778815b34146848799021a243c2a98d9a8107000c0288d051a120e2c0418dcf00f205740568d9b01661e7c3cd8745124e08540f991370046013402c805b00ce00e46bb8103238a10746d580f721c2093c13692cd0d323742059c009000601440418dcf015a366c0ae80791a0a34241c5829b236237444eb905b08e60942056c9990095020e001838b009642143cc87970f36243c49390d7018e36ac6c583251aee00e41198f3080a30f6c041838b009615441ed8051209e0e3c72b90f719f205bc21a813680a30e2c025855107b625341c790f719f210d409b910d25e605bc024913500a242b42cd859f015e2e4c0568955016501461ed804b071e15441c5894d19f243dc21a813702de012489a92f3085e109c8c3805d00da398424f84f51f72050c0ad816d22ba04940288ddd1b1e35ec1e4846900720f8c8ef879b001a24aa028c38b00a202f46c885e91af902f6024838b001202f414d80e906ba189c10b8f7882df4bcc88690f7085e10d467c918703a60a1c28382050b2e0cb4730815b22ba09240f88b42826f16d42e980af17261ab45098e790d520a1414680b2824b10742c3410d8f36249c3cc872b007606fa054c0a9015d031e1e5804b0a7a11948269261000e3cc205ac017226d02a61e581370351012e05481cb07b6007400180a91b9e012c05480c71f9a0432025c3db003a02a40b78769018e04947ed837911aa100428083c10006012c6fb8dc91a12372c6bb8faf036a02d432489af1b5505be1ed801d000602a46e780c7024a3f6c1bc88d500920f041ed801d000602a40258df7087a34246bb8ce700720e743cd8d61124e01b483c8f310a2a01347d68225013504961ed801d000602a46e780a9021b000c080d26f1b3503ae23b830a81531dc406380a924be0492054c0c700ba02a408080eb230e012c1ed838f19f243dc88692f3086a10bc0868a1303aa30347628955050a05bc102859700623ee422d82490c0609148788db282df0f6c05781ef03190436063838f21ee10bc21a80a925e6443467c812500ba03ac080918700960f6c0ba80af040a165c1968e611f72127c0ad816d021a05bc12481ed19a629fa0bac38f03de0e2c5c6416f8092040c20e823903da4732092c0c7020207ac0e9838f031102a608080eb018e0f6c2da8125015104c60e98b4a81530f6c2da80af04ba07bc05483e48203031c1ed801d00960404024813082030f6c00e80c7009604041298de124de367a080c1d301d6031c1e083db003a01748c3806d009611fc0b7838f200204c467c90f7085e091c080830b09420d5c0ee8fb9093e05d47f141dd99f20f6c00e847f21564b0c11f81e903130e2c5a1416f83a603ac06383db003a0e3c1c59085171a1e642618735045504c61c790f7085e40041e0805d00da04c41ae4101878201b412083591f7240a41a08a8681d72534063c0091b8200241ed801d1b860e2c06340a99bca0f6c2da8deb026e02ba004c00907b649d2028c23513e50026004838707b6007400180c71b9d002602880eb015200241ed801d24aa19dc01e8387199d03ae8c380090aa2012c1ed801d04bd02a68c380090aa2012c1ed801d0152097c92a40a981d60f6c00e8db50012461c01e83870aa2012c19c90af07c610043cc87970152360412f8de702020f346f741018e2e414c836845d08e204743c58d95240e077479f40a9870e0f8c3cf874501d60f6c00e8db50152383c6f740a9801200f41c3827080130024028c0eb007a0f6c00e871b1ad5002600480eb00ba0f6c00e8de100a209bc92a405187b6007401e82ab070e0f8c0b790af0f321e7c3cd84e1080a1cac3a289271b0201442728da4801303ac080805d07b600746da800904e64952004c3db003a00f41c383e3215e1e643cf879b0802101438b872b0e8a249c6c080a901ea36940228e3b1b2a37e40048f3082030f6c00e8de081d70e1c063d0851d821e7a028cea50002086c005805104ee03b40c486ef0e1d02a6200805d1d4a000410d91ad0016) (ReplayFast.packedGroup 6 0x4ac46ee40379966003c1dc839307de00cc9428415256643940eb81d309c200dc027807702fe35c203bc241082a439426c80771c5e07c4126849b168a2cfc0b9860a80ef105487284e104824c2c09e864903d6156c5a28a7f0fae029c4dd40758c9a093a02fc14503bd015e931829a8083042445286e30886416a015c3050311003e08f80f51966003c8e2802b0722334444c8f8b0a32107c02083a708ea0fbc28385e080830e447618017004603d42188459114e3e7c0b4892e805700ac659800f008208d4120837900be00f47a586f90dee1ddc02b8fa71b35017e659804104820de40078235009e00ac6cc8db905263a92020c041005607c40e9850917362d22020c02b023e32cc007804101ea04e406f80dd0b5e142402f827d070636e202fc1d310020a3c13c820f15162e7c1be8485171e2ec41f480d68057003c659811f01ea00ac11a85af00be0e4421888991f163b0c22c88f1083e3bec4718ffe80bf32cc01585af046a047c0078041122e017c03a8dc11b7236f419d83d3046501d613c83d3009e4ae46f680771b65017e0158235023e003c07280f50912021488b8401009e0ce401e827906fa1bb41a487750f020d9c21383d30e023a240ed80748057047c022800f196603d4282802b072210c444c92f31f16090476182c508b2107c77d83b500be485c1468f1a8057003c6598505023e013c06e824106f204b4015803d1b720f4c0668083042100ae48b804104820de409a8dc91b56362c015823716bd04d6120837900ae2d7a096c0450272079c11e84e510f2086c48981f681bb32cc00780dd01cb13bc6dc40dd84f200f414c404182761064172400f9966010400780dd1b8236642a28235077a090401d922f06f23d2c4bc8db881bb003c65980dd0a8a08d41de8241245e0de4027803d1e961bdc94c86071b3503760078041059a368a007c0411966047c07a807101ba37046df8235077a48bc09a8da9011e003a06ec11f008a010465980e5046a0ef49178135046a151407a8071007a0374047c04500de06ec04740dd81ba4a641bf408f846a15148618045025a023c7068153247a3fcc06c825d047240e47eb821f03223af428d814f243d04d6272911b04ed039607a8de507ae00f41c48bd7028a364c9578e3a8083154407292b9008207c428481d3250e2d22020c11f19664ae407280710aa209c402280f502760e6c20c83bb026a480c8f182431da64514227867b005e16bc143804102f503962a88cb3023e4ae46df813f01ca06646de413f823e4ae407a90e304e1039609c80f5073610644198fb5027e238c236845508b603941c8843a82a7430c0a9924306324c6a14ec4e10f9d0a3e95c8dde84f34ae46e6411f851e00741de823507de0de4917811f051e08d42a28d751b7200e4916411f851e09e408f801d077a08d4917803d1aee0a661498e98823f0a3c13c804f003a0ef411a83ef245e0de414c801d046a0ef41f78379245e08fc01e846b22960a746c58dab03f2047c7a592070ded0a7601e82a084f309e401e828f003a0ef411a8545048248bc6bb8379245909e601e804f051e00741de8235048248bc1bc827905330a6429c8dc8853300f414c4279803a0ef42a282790532372c6c583d725750a6611a854524590a4e37b80578532015c1d88292851f0a7414780bd1a0233f414f84ef1b720e4421890fd245e3b0c7c582c501e2030c01085910a3211642a6842b09cd0a7e147829d009e0e9c14f42a187060f7214fc1f9226208541e9873d1b721c0490588a6853b0a3c9588dbe84e309cc6de41999b324a1c0e98509173e06642628270851f4ae46bf829f053a4ae401e8389051e3efc6ef428f851e373490e837e853f4ae401e85371bc90a7695c81b885370eec0378ee320de09e41a085f085331f541bc805685270de438c405787de0e9c1d480568523189c22d405780ae0f4c380878120763a240a181f306d90a3e1c88ec300420eec91890f908d60c42145c67f0b2603f2143c2af02110a0e935911884ff048c11bc1f9240d017e00b8023046e017a13ecdc11b324a1c28481d303322e3c2d78f1c81bb372c06e8daa84f70eec19f417f82fe411c39b9036819b16bc34b80cc84f301bc238830a84ef08d42a282770d1a079c10d42778cfe164c8464135877604d2032c04f00c909ce7c68dbe84e316bc6e240658dd20192111c2c914ed033606690e907621e2411184bc84df00ec01c8d7084bf153c1ae425d88f211ec88c907084a73de43aa406380de018c2a140bf817e2f7a128d0190ee9093e276803b0ab1092630e8250838b175c0e240a589460292073c47901cd044623981108437086c84742459d3e0072120d2c5003908fe10d83ae846b16b400e4153825a054a0e2c5cf038908ce6d491a31b11035e1a0867880c7035c031401388f60a72003c4ed1f06001c009422987720fbc4ca8ca9068223ec33c86032609089609e8a8484370ef400e421784d2148c7d8420b83fa2824811858a80a3014425d400180021e9a0fac00106d107be0008e3283cb00043a541dd800236b20e5c0011a1906fe0008dd8837300046eb41b58002350a0d4c0011a9d06560008d8c831b00046ed41898002133a0bac0011ba505be0008d4a826f0004732412780023752092c0011af104560008e66821b000473440f7800234c2076c0011c61))) (q (q (ReplayFast.packedGroup 6 0x1c9c032801706e648a421a8f7509aa42fc80d826080eb001c056838d022a090406b4007823e055c056808b025a001c0198075027d001e056814501d204ac22f83d5000d022e056811501160d4c095813f098a06c40a2868901b906c6056838d2589066609f80ad0b5e422c85e812d0332067e4e190d50fda01348df814e83330ee409a4191a0be06e20bfc06d067d05ee29f92ef08ca1f720b6ce430c59003e007829682bf003c6ab4149801e05220a6c00f0299055e0078d6482ab003c6ac4153801e35720a7c00f1ac105160078d6a827f003c6b64139801e338a09ac00f1abd04b60078d688257003c6b3411f801e356a056c00f015904560078ce082170f540ab410181a60b440ca40ff8a060d3c2f640a78b9615841218098812319148ac40838076013e16081be803314440cf400f810600649588ddd02ea013c0078de1036e144407f820b1b91020e027808325720452041d2b1001e020c0938de7256607fc6d04083801e01dc827812d037d01c6275906f1dc61004324834d1d7e020a033d2b3082a0e4c12590e508b60a04778405fa31a158c048404f821632cc033807122ea1b148a5800f009e029c6ca8de71b8600ec1eb805e814f07f4659804f030e074c0338071027a0ef433b849d0766177c8a5800f0e163c241bc870722061d14080816b0432029c19186bf045d01c6007804f003207fc6f04067809e061c038800f03a607e410481e91679013e659812b009e00646ef92b3023d013e00c8ae5009e36f4007801916b23782027cae5001e3a446e18389007a0ef4027800f00ce1bdc38081f9100613cc6e78de7010f0e44043412b818e368c00c8d9f00e204ac92485e2825709bc0078da50032367c6788a3305822d641bc8d9b1b32035e393802d085e04aa058c53d0161033631e830a81770e2405d4019819a4ae400c80cd01ae09ca066c0d7019a047e0078deb16b2370206bc0cd01ae042e0078e911bd5035e06b8019001e013c19b8de681af006406b804f08be0f647c440df8f621f4c7b8893b1d0d035e06b820b1b95035e6598d191a2e14f41c983b9019a003c91781ff036e047c6d085110d0a0394024837124523ec42d991050042018421f83410439033600780d70032033478487030e6a32cc5ac8dbf15ca08aa06bc0d71966037c57280cd0a822d646e28689023d035e65980df15ca03341a980d706ca36e206fccb3019a01c40fe80df0b62074c1048b6081bf128c06680df020349bc6d340df8d12131406ec1d31752031479291d3174a2e9c35e8b8481af117c066804f06720f647fa8e9c819b00649588de6817740642de408583ba040c063408389d64882039ccd1242d006600c803d16aa006401e804f001e01cc6f58389255a0b341a58f4b080a369427086f71b02139448b8db504fe3652039d2b90033045406b80df0a0e035400c8187001e01cc0808dce80e7200c41b87048033003c08a80d700360e4c06f850701aa013c06683b9250a11fc04180850286057c0b6817102d2037405d84b700e6075c982845b003201242fd84d7061501ce0078071087e08240fc850707724a14007847f00e61c0c38b810b15ca03942ea85b30dbe197c1a08cd310b1042e6c287b91ae102ee007807108b212e4366820911e20fc40e680bb0216216206ec40d085a114a041c0df0a0e0e4c942800f08ea020a042c0df0a0e03541c980cd001e12f404280df0a0e0e4c94285b30d2a020e0418da504de0b046cd408581be141c1c980cd001e2b940428da48037037c2838393019a0ee4037847702aa037418582470035035e08a84a31d22003c27780d6825b2094069411f809e07f48924115801e3a446e140ff87223e2a014c139047a00a432e8515223103ae20e840281d310c401640879d86008404340e58726020a06fc3b91e8d01de1c98076813b02747f840dd881a3fe206bc0e9022a06a406a40879f163b0c941833e810b3f6c0e9800f00e212ec2168209048e3f840fe88b880370ee41f7850701aa0334037849108ee03ac2168433262a18f404185b32282021400d9138810b0ee412f40838092094c20681d680ef442c23583bb082a4acc87281d72022006430084d707d90196217846d244900de93780c6801701b40e340058016001474b400b83f6085474b8741001624aa007c00f19660e4c120803700ee4a140f581d31afe368c45a804f1f320194043874080ef003c65983930092075c206875509f6140c01b83b907de141c12092851afe34742f0803903f201dc6f280d508ea0a846e64077801e32cc1c98241006e4a146bf803900ee0ee41f785071d0213cc6c98383038a373203bccb3001e0e4c04281d3006e09040198ddf0f3a10540418d9300ee37940a2816d03d62bca042c0371966003c1c982412566377a041c39304820ee420a92090e2a0994872860102d23bf201bccb3001e0e4c041824103d6074c1dc83ef0a0e00dc06a803311662d1c06b80850e9d035e1c9827b082a4824872854b198503368ec816d23d901de1c981d7260a116c2298017036217ec50f8f7504b248a421d40379966003c1c98241006600dc04181d300ed029e5df8bc3174e03fc35c8b8880ef0ee41c983ef03d601dc4598b47010b021420d87cf014e193406b8b4c814f13b46d34085a60a2d1426c848111f62d32041c00f19660e4c14e875480ef) (ReplayFast.packedGroup 6 0x5742c28081003a47b40208163226e0804078803300f2014c036803500ae07b40818061074e0ec423b836101c23eb425f859f238101860ae91ed09761dac0708165025e4c3a017c4a302ba1614040801d23da01040b19137040203c4019811100f2014c0f9806d005e05f40c18fad0bc23e6c1d392cd0ed604a40ac8649037214fc0f08ead20e9015e26081ae80a700742c284a3009200ce0f58032809b01040ae91ed022201b42358e41077e01341cb80b4809b01b423584151d0a01ac30090ee802b0074088815d23da01e40208585129a128c00a81dd03da0a9c14a8033152e3de47ab8140802b016402d804d02ba47b40b2930f027a034c0ba84650a7e0cec092803901123a6437c86fd1aa600543a281d90429010601081ca807f016400b802302ba47b407c803f0396002a01fc6a1058a4b3422287328067074c5798b471462034401681890f7e239c3918691029a05245a7830301f62d0417b88dc805b1ab41028b4a80430204003401f852a05ea00dc31d01f90066118857c801f0e240024007815a006400f8145000e053c1e8833b007e04b429e800f02ae220c78a8783026a413400d81548033003c0ab812b08be001c0a78055003e051401f878d0259001e01f812d003e051429e800f02ae001c08a8139015a00640208135077201241c691050eaa00b427084fb0146085c074843f025600cc22f83d50042018491485111c1614d446386e70f99010601f812d015a0e440cf40338256007c0a2803f025a003c0ab813f0c9a1a2426280a8803302b400f8019005a00ca00cc379003e051401f812d001e055c0568427086204ac22f83d500660ee40208019027e1a248bb80de803302b401983b9000e0124882801f028a00fc096843f0272045407283790eaa003c0ab84310256117c21a8018808302b401983b9000e0124882843f06f2007c09c811501ca1d540078157086204ac22f8435028a00fc09684c5027e00660108061003248a2010cfb7065a48a401083410dbe18fc0664033871204d200fc0ad003e04d401986ad03320e440a7803f21aa04b2019c03f025a007c09a8e730efa1f6c275800f02ae3e5409f401f815a00fc096800f02ae001c08a81390772012401980e5072604fc3aa835b003e138420080410706053c06a87d90255010601f812d001e055c09f864d015a0ee411489a7098a1534095403f807e05142a28235015a0ef40038053048a079c0a9805702aa025c14a804112c20c2a020c007007e0514029824503ce054c007815700ae05540918235015a0ef403380970a8a15e4020806300e605dc5474063807e051411a8545015a0ef42bc86390766001c12281e702a6055409c8115012e178425283f902560a54007815702462ddc5418b7502d2129c57b40418a8a08d41de809b0a3603049618f2b217a1a5c0204057800e00fc0a28053048a079c11a8545015a0ef42bc8139022a019c02b8135001e055c037823f06160d0414383e100e63f5c33e92a30306026c28d8071080a057c0228063011d01ce003803f028a09140f38153046a151405683bd0af218140824053807e05142a280ad077a001c08a813909f213fc029800709fe13e42708139022a02b41de803f028a003c0ab8057026a151411a815500e6086c0f381a7034a064c0a9809702460a543fa815f12c20c2c252812b03c604fc03a90bd06f21b84372869306964464722859d009a110c046407582121a4c0bc8e450b3a0322039c0ad077a00fc0a28545046a15cc0398905061501ce007815700ae04d40aa846509c2192403a815f0ae6001c0d08139022a00fc0a282350c7244641fc8073047a0b3c723815280e7001c056803f028a019c2a28235035600940c082c31e420e441b94067807e051405682350a8a17940398007077a003c91781c1077a019c11a8841039e176c12281e7018202dc2978ec512aa46bc93e4075824213c2039c007015a0ef401f814500ce015c2a28235001e045409c840100e204fc00f890b00be0c2c1fa806480e3015c09a80ad06a61eb40a740678a8a08d410d819b0af101967cb887f0af1017e20f840f22323fbc2f0857903ce030202bc0ad15ca001a01fc0ad000e2b9409a8585001e055c08a838906ca053c1c88353027e08240fd8b571426062c0958431182a01ca007c007015a003c0a292b3026a0ce41dd803d007e04b429e8e731e2a01c43ba814f02aa021c852812a807f001c056800f028a4acc09a8389077600fc2d8813f00ae053c043839102561a2410481fb123605ac6114057801e0d940a2403f801e0514056923106ca053a007c47f000e02b401f814f070601549598135007a3a6486a86f7025a1e0402b851116ca0dac1e7842718ee04ac31b800e80af001c05692b3026a00fc032814f21aa04b42a2803d1d321bdc09c805702aa0eec08a809b0b42168c205874703e6054c1618295037a481c45f8b41023a017a032c0ad046a04b401f814f00aa001c95989c3026900fe0568007256648c41c88135046a067c096400780ea04d401f8157082a02b49428067023e057c1c98007029e074c1c18b6b171608b4055822502a500fe056811f00ea04d4942815f007e0e4c003814f1f563a640a286f904820664487806480eb047c0038fc9029d01960e8812c800f047c00380cf0269001e03a8007015a0e3403b8415054a)) (q (ReplayFast.packedGroup 6 0x5c035404b80fe001a01fc05b000d00be02c800680570544003402982b6001a013c05d000d009683e8882803f07bc09b846901d9006698680190d7e1aec64b401999321b0466d401780da001a00ac38f0a3e030c0788290801713a402140098246007a000c00701020004005801880030054000800902ba00a2005c009002a00ac000800b0c7a01b423a8fe10b6e18d44a6815d01a606340dc804d0c9a004c7ad400b802a2534000811100121864013815d00da1a941318fbd002e0094005802f074e0f044d185b7007e012a026c33b037e06540c681b907a211940cb404b84c6284c29384df1f5a0d7c2218ad8807f3de4033402f8a4e00bc7bc876300cd00be017836080170ea44ae8249001500ae000861900120054036802b02ea11ac851863d0d4a3ef400b83bf08d601b485180270012044420a9011013a0d841328e74805705d40008685002a3d040df80bd084e00ac06983d106fa45f4079878680570004004801500da01747de809f0d4a0f0c28a402980ba3ef43528475114d0006004820500561954825847502ba12fc08892cd004e09241d891ed0012014c09980010af215f4174867d0bf205dc02640018052000432a904b08ea057425f8111259a009c1248187076247b4004813300ca15e42be81e70cfa3c042fc810f02f20132014c655209611d40ae84bf02224b340138249076247b400480f500a604cc02f80290b0615e2000c655209611d40ae84bf02224b34013824902c247b400081e501ea00a4029402b82ba12fc21984310056047401f804b04c6013c22284470171013e08e865502ba12fc219816123da009c98781650001012e015804f0caa057425f8433023a00fc0b0904b23da009c2518301012200040f282ab01ea28f457f8bbd16fa0344025404f823a19540b080f9261e0cbc000403f82ba47b401392bd007e03e4142930e805719540ae84bf0866412c23a816123da009c00484a300564af401f828d050a0136083818c80572bfc5d18a8f177a01045dd8e8b16de01340c4802b0f862df478682d51ff6095437a8bb8809b1ad435c8bb9170e17e45b340418d620d1c8658188807f09d41364033809e034a004c03308620022019c01502ba12fc34d80091cc201741bb90ab0a3a081a017c4df1f59002600a80810012002e0698083018d0026040800b0012006600a81bf017a034c01e82c0801710c400540098032105400c800b002a10f47ed841b08620fcc0ae91ed0066002434a869b04923de42f083a9238247f4293825706010066005815d23da005400c88d5086200bc01980090d0a00d60dc80d3016206fa019cced035203dc0b781b524b63532017c01902ba044402491ed1c8243bc34a81cb1ef1006602990ff00320174011800b084e005401980bd005e05d2019c15d08ee058408d89fb063100be0df819501a60f44232837d1fbe08ea00cc1cb0016005405e809f21fe10cc2188111226e05748f6802f074e4b348a0869500660064103403382ba47b405e809f022200bc9668695223244dc1d3815d1efe4b3434a9141002a3cec0378fdd0ac2079c2b785771cfe0a8c019402f8016005405e809f21fe10cc2188111226e05748f6806d0a2a44640178477061645047f88f3b00de188c3338fdd012a157c06c80338dca05dc854402f8032081c18e85270136178431186670439006688c806d037a07240c0809b0bc2188c33380a7012a183401a80010346090c0a0816c801705748f6801509223cbc25d84bf074e11d4239869b0032009c870800b226e0204017804503ca081c0e483771c860e54229845102e62c44568402f82ba47b425d83a7097e1a6c00c8491004e11cc23a90e10016020489b806d005e09a412b81c903860ddc04c80f50a5900be00a815d23da12fc34d8019004e002c10391368017008c00b805b00b2002c07889ea804f02040e5401982ba12ec2398f2f00da009c00c85cd068601240228424803300540ae8f2f004e020489b84bf0d3612ec2398475074e257424891ed005e006493a80bd1ef23eb44a691fd238100660f39119003100be0ee81bf02ea081c12b81c9028e0402013c15d09760e9c25f869b00b2016c02e801708e611d44ae91ed002a0204017802703ce0a0c00c402783960cc413680f10c4e11640139215072a149c32f8351238100be0ae84bf0d3612448f68f2f097611d446e808100b2016c0ee81cb065a03c4017930f03da3b3c05f8140805f057479784bb097e1a6c02c805b00ba11cc23a849123da0cb413680f1261e189c0a0845901d60e5200ac04102ba47b40308081005e008c01980090d3a1a840378081003a06e40308081009a015c0f2802f007e00540ca403380660074033c1eb00cd01be23b913880cf0814098403380c200bc2c2815d0946020434b801d23da010401f80090065015e03383a7231601841e083b9005e016c0128017004616140ae84a3022201e402080f5031e194401981ed1ef2015a033c0610b0a0574251849501020074033918b0222010420e80f521c200ca033c3b100c200bc02d805d12463c8403d807c809b01b41d68081013e013405e40638bf219e2017c02f00c3020400e8053813e02f2017c15d23da01e40888081003a44dc10081630b0a128c02080f1005e014c7bc8032805f01040ae91ed00f2044489b8201005e3de40c240538946) (ReplayFast.packedGroup 6 0x108001000e000c0028fdb001e00740df8055018d0016001801d06f200140df4007801a000e0058007001e02bc102800306621b5c368817702e200240f68e09153a2a9453984a90081003e0108323000600740df8001001e00347ed8036801f001c19180030036007401c8033037e00040938175071e02ec05e400d800e02f400e81bf02ea049c05d801a8007002c003800124ea02bc0018507040a05d400d8127037202f422f8039001a003c069833b079e0672007c0070002049c0ba845f0166006c013805700ba050c0148025032a1ee4741838f01de1ec40308627002a2d74018400d800e006c01c817508be49d405e81b90b2e14fc039801101a5002e010800700161ab400686830c9200740ee81750012000400b8127008e44f497c8814801b001c00586490d5a003c00f8049004600040108045039605d401e80250026003403186790c061814801801905a600ea011c02100160b7c0058001055e1ab40b382050a1d007e35680010042049c10280a4801f0084007401980322fb460b86c11d8d006600f86b717fe00645e8401f978e2f8c00cc0ab0035003e00c801d001d0066010801903a61ab4102802d0015006600586ad00023c92005c01902e2002c00f803f037a012a00fc019016e002a00cc02300421ab4102800b0002007c00c402380421ab402c401f851a3ca40ea85c704c61a9a00bc0070042000409384c502e900360158001025e004c00b400b801a001c010800100161ab408e8009004a00ac009804d002f1d6435186a70226008c033400d80421ab4102800b003205dc2ae400b800e002c01086ad02d200ac0128205151d002e01086ad00160004006801d01890036356800b000200bc18e86a70b8e44bc003802102ea001c005800d005e166400086ad002e008401a8f5d007a047400f402f8d5a0084000800b00960814027803f005e0a241899296801b1ab400080c50017000401086ad040a001c01080510016185c0bb8043024e029402981ad0012009416b82c903d6017c00980e7001a044a021c04300890146034800b000e01a40108617051205dc0288009004a0cac02f801300ca016c049811304462d2a028c17700a201a6010820c80b3081400540538d5a16dc028cadf15d21ac4575404f80d22e8a026c0a10965012600385c50b9e19e2023c1270d1206fa01ec1b9024e1edc777401f800e00f4000801f078202bc1d380470092009457486bf15bd012600080af00a61d640054047800e00f4000801f078202bc1d38047153e009402980130eb2018c9154047807a000400f83c1074e0b4c01d8007004a02bc023908d04c609540ea8a8e808f2bac35c8ade807b001c1d38be7007a0ba41698ac90076009201ec001003e0f040578c99006b001c0ba864d0371007e003801f0789002e00580cb0d7e1ae466f402d977a2e8c35c81188017032c64d86b11931001e010800724ea0004016800b0d5a049c0df8051017a1a2402482a5006900b6010802d000e0112016c1cb082a0efc000800b0d5a081401680491f360a94037803d1da6096c13386170c3204f419a8106807b10541df8f9b09f6395c210800b0d5a001c71f840b009a1c84038402d800e002c007c1d303d600b2005c0070042002c00080468017008400380010006001c0058021000202bc2838415001e01641c78061002b0054014806a801f002c010841521b607743ce800101a6006c0938195007201d2005c077000f00840058007046a003c0df400b8016008405e8007040a19ac11a802700da013c0a5400b801600e4010801a8017001c11a80210065001e010803d003a001c000818d001601460c68127037e042c063403d803a001c33b83c300a200040d990db229a113423786e1007a1aaa028c331000f001c0108001024d001e0108007078600740ee81bf00363b8c06d8194800f0084335818d014a007433583c3039602cc093800708d60144216809c80ef008402240759d3211a414a86f90e2e471a039c33b079e40f474c4069970e1afc5dd405583f6084a022d275017900f60148466807700ac0714009801207d2012c00903c9004e0158012803700240924011871e0182004c01124ea00940dc8175017a4aac0ca899900120212008c01b002240040694011817a0e24008872f018d00460008127004a05d400e81bf07aa00ec07a8045222e38ec0ee8011032900ee20080250002007405e81bf024e05d401e838904a20d22012c0250036034a012c985083202f493a801d04d604ec8368205003f010c0c6401b807602f4012801b00020cec1b18df72556040c00f81dd02ea06e432980691195011e10280ae80770d1493a803d007603d40129275003a006c022911b03ba011c71d8175032a0b440df404780aa100463b4025803604ec01280bd24ea18840234025804a104a023c34524ea00f401dc01d0002081402182c102190096113822121b9006e00d80bd24ea00740638203037d006e063803b008e107400d81bf003a064200dc3830aaa06e43178024802f005c00d400782fe001a038c01701fd01be00b828a80db045c003406ba33a001a033c61b000d0196180800680c333e4003405fa4e2001a02ecfd9000d016e80a800680b3461c00340579cc2001a029d185000d013e7dc8006809b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29130 : (runProg 6 (evenMask 217) (s29130,get4 s29130 0) p29130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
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
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h4 h6 h8 h21 h22 h24 h38 h52 h56 h68 h70 h72 h80 h85 h103 h108 h112
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u52 (R u24 (R u4 Z1008 4) 24) 52)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s29130 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1193,Z4692,Z1193,Z1193⟩,⟨Z2117,(R Z5479 u22 22),Z2117,Z2117⟩,⟨(R u121 Z2977 121),Z7136,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4180,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1423 91),(R Z5075 u20 20),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2341,Z5708,Z2341,Z2341⟩,Z3209⟩,⟨⟨(R Z639 u5 5),(R Z4348 u22 22),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1564 27),(R Z5205 u20 20),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2586,(R (R Z6064 u6 6) u70 70),Z2586,Z2586⟩,Z3382⟩,⟨⟨(R u65 Z859 65),(R Z4538 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u4 Z1825 4),(R Z5361 u20 20),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2804,(R (R Z6915 u6 6) u70 70),Z2804,Z2804⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4054,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4728,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2160,(R Z5538 u56 56),Z2160,Z2160⟩,⟨(R Z3075 u44 44),Z7259,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z465,(R Z4228 u112 112),Z465,Z465⟩,⟨(R Z1494 u85 85),(R Z5099 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2381 u112 112),Z5760,(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3257⟩,⟨⟨Z678,(R Z4396 u112 112),Z678,Z678⟩,⟨Z1603,(R Z5251 u112 112),Z1603,Z1603⟩,⟨(R Z2641 u116 116),(R (R Z6096 u6 6) u70 70),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3456⟩,⟨⟨Z925,(R Z4576 u56 56),Z925,Z925⟩,⟨(R u37 Z1885 37),(R (R Z5398 u20 20) u112 112),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2853 u103 103),(R (R Z6954 u6 6) u70 70),(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4102,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1352,(R (R Z4959 u22 22) u112 112),Z1352,Z1352⟩,⟨(R u108 Z2253 108),(R Z5610 u112 112),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3144 121),Z7702,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z505,(R Z4270 u20 20),Z505,Z505⟩,⟨(R Z1524 u22 22),Z5136,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R Z2434 u103 103),(R Z5812 u56 56),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3283⟩,⟨⟨(R Z722 u70 70),(R Z4456 u56 56),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5315 u20 20) u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6564,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3547⟩,⟨⟨(R u91 Z971 91),(R Z4624 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1937 101),(R Z5416 u20 20),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2924 57),(R (R Z6998 u6 6) u70 70),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4144,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1385 91),Z5020,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2281 37),Z5666,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3192,Z7789,Z3192,Z3192⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4300 u20 20) u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1542,(R Z5175 u112 112),Z1542,Z1542⟩,⟨Z2541,(R (R Z6030 u6 6) u70 70),Z2541,Z2541⟩,(R Z3314 u112 112)⟩,⟨⟨Z765,(R Z4498 u56 56),Z765,Z765⟩,⟨Z1763,(R (R Z5336 u20 20) u56 56),Z1763,Z1763⟩,⟨Z2784,(R (R Z6892 u6 6) u70 70),Z2784,Z2784⟩,Z3593⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z4662 u112 112),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5454 u22 22),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2945 121),(R (R Z7025 u6 6) u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4702,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2143 u44 44),(R (R Z5491 u22 22) u112 112),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2981 121),Z7162,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4190 u20 20),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1427 91),(R (R Z5081 u20 20) u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2350 u38 38),Z5716,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3219⟩,⟨⟨Z647,(R (R Z4356 u22 22) u56 56),Z647,Z647⟩,⟨(R u27 Z1571 27),(R Z5214 u22 22),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2590 u116 116),(R (R Z6068 u6 6) u70 70),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3390⟩,⟨⟨(R (R Z904 u20 20) u22 22),Z4546,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z5371 u20 20),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R Z2827 u56 56),(R (R Z6922 u6 6) u70 70),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4068,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1307,(R Z4914 u112 112),Z1307,Z1307⟩,⟨(R Z2193 u44 44),Z5588,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z3100 u116 116),Z7281,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z475,Z4244,Z475,Z475⟩,⟨(R Z1499 u85 85),Z5115,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2392,(R Z5772 u112 112),Z2392,Z2392⟩,Z3262⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z4416,(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨(R Z1629 u16 16),Z5258,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2646,Z6202,Z2646,Z2646⟩,Z3465⟩,⟨⟨Z929,Z4584,Z929,Z929⟩,⟨(R u101 Z1892 101),(R (R Z5402 u20 20) u112 112),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2858 u103 103),(R (R Z6982 u6 6) u70 70),(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1356,(R Z4984 u112 112),Z1356,Z1356⟩,⟨(R u108 Z2263 108),(R Z5618 u112 112),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3158,Z7740,Z3158,Z3158⟩⟩,⟨⟨Z509,(R Z4276 u20 20),Z509,Z509⟩,⟨Z1528,(R Z5144 u56 56),Z1528,Z1528⟩,⟨Z2449,(R (R Z5848 u56 56) u112 112),Z2449,Z2449⟩,Z3292⟩,⟨⟨(R Z746 u16 16),Z4464,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1734 u38 38),(R (R Z5321 u20 20) u22 22),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2734 101),Z6600,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3563⟩,⟨⟨(R u91 Z980 91),Z4638,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1960 37),(R Z5433 u22 22),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2932 121),(R (R Z7003 u6 6) u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3764⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u8 8) u20 20),Z4154,(R (R (R u4 Z166 4) u8 8) u20 20),(R (R (R u4 Z166 4) u8 8) u20 20)⟩,⟨(R u91 Z1390 91),(R Z5039 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2291 37),Z5674,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3197,Z7817,Z3197,Z3197⟩⟩,⟨⟨Z560,(R Z4308 u20 20),Z560,Z560⟩,⟨Z1546,(R Z5188 u56 56),Z1546,Z1546⟩,⟨(R u52 Z2552 52),(R (R Z6035 u6 6) u70 70),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3321⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4506,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1788,(R Z5340 u20 20),Z1788,Z1788⟩,⟨Z2792,(R (R Z6898 u6 6) u70 70),Z2792,Z2792⟩,Z3613⟩,⟨⟨(R (R (R Z1142 u70 70) u85 85) u88 88),(R Z4668 u112 112),(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨Z2049,(R Z5461 u22 22),Z2049,Z2049⟩,⟨(R u57 Z2949 57),(R (R Z7030 u6 6) u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 (R (R (R Z1222 u8 8) u20 20) u22 22) 24),(R Z4712 u56 56),(R u24 (R (R (R Z1222 u8 8) u20 20) u22 22) 24),(R u24 (R (R (R Z1222 u8 8) u20 20) u22 22) 24)⟩,⟨Z2148,(R (R Z5504 u22 22) u56 56),Z2148,Z2148⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7178,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4202,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1446,(R Z5085 u20 20),Z1446,Z1446⟩,⟨(R Z2354 u38 38),(R Z5736 u112 112),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3236⟩,⟨⟨Z660,(R Z4364 u22 22),Z660,Z660⟩,⟨(R u91 Z1585 91),(R Z5221 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2594,(R (R Z6072 u6 6) u70 70),Z2594,Z2594⟩,Z3434⟩,⟨⟨Z914,Z4556,Z914,Z914⟩,⟨(R u108 Z1849 108),(R Z5377 u20 20),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2833,(R (R Z6927 u6 6) u70 70),Z2833,Z2833⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4080,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1330,(R (R Z4937 u20 20) u22 22),Z1330,Z1330⟩,⟨(R u108 Z2201 108),Z5592,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z3118 57),Z7371,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z491,Z4252,Z491,Z491⟩,⟨Z1504,(R Z5123 u56 56),Z1504,Z1504⟩,⟨Z2406,(R Z5779 u56 56),Z2406,Z2406⟩,Z3267⟩,⟨⟨(R u80 Z701 80),Z4432,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u80 Z1648 80),(R Z5278 u112 112),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u52 Z2661 52),Z6262,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3496⟩,⟨⟨Z933,(R Z4596 u112 112),Z933,Z933⟩,⟨(R u101 Z1901 101),(R Z5406 u20 20),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2899,(R (R Z6987 u6 6) u70 70),Z2899,Z2899⟩,Z3742⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4126 u20 20),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u27 Z1377 27),(R Z4995 u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z5636 u112 112),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3174,Z7756,Z3174,Z3174⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4286 u20 20) u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1534,(R Z5153 u56 56),Z1534,Z1534⟩,⟨(R (R Z2461 u16 16) u44 44),(R Z5852 u112 112),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3299⟩,⟨⟨(R u80 Z752 80),Z4474,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1752,(R Z5327 u20 20),Z1752,Z1752⟩,⟨Z2753,Z6626,Z2753,Z2753⟩,Z3570⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z4648,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u37 Z1970 37),(R Z5440 u22 22),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2937 121),(R (R Z7008 u6 6) u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3799⟩⟩,⟨⟨⟨Z300,Z4166,Z300,Z300⟩,⟨(R u27 Z1395 27),(R Z5057 u20 20),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2311 101),(R Z5690 u112 112),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3201⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4322 u22 22),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1550,Z5192,Z1550,Z1550⟩,⟨(R u52 Z2557 52),(R (R Z6046 u6 6) u70 70),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3337⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4520,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1812 u103 103),(R Z5349 u20 20),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2796,(R (R Z6903 u6 6) u70 70),Z2796,Z2796⟩,Z3619⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z4676,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u57 Z2067 57),(R Z5467 u22 22),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2953 57),Z7037,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3891,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R Z4720 u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨(R u108 Z2156 108),(R Z5508 u22 22),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7209,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z455,Z4214,Z455,Z455⟩,⟨Z1476,(R Z5091 u22 22),Z1476,Z1476⟩,⟨(R Z2377 u112 112),(R Z5748 u56 56),(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3246⟩,⟨⟨Z669,Z4378,Z669,Z669⟩,⟨(R u91 Z1592 91),(R Z5240 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2632,(R (R Z6084 u6 6) u70 70),Z2632,Z2632⟩,Z3446⟩,⟨⟨Z921,Z4566,Z921,Z921⟩,⟨(R u37 Z1879 37),(R Z5381 u20 20),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2841,(R (R Z6949 u6 6) u70 70),Z2841,Z2841⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4088,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1347,(R (R Z4945 u20 20) u112 112),Z1347,Z1347⟩,⟨Z2211,Z5596,Z2211,Z2211⟩,⟨(R u121 Z3137 121),Z7688,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z498,(R Z4258 u20 20),Z498,Z498⟩,⟨Z1512,Z5128,Z1512,Z1512⟩,⟨(R (R Z2429 u103 103) u112 112),Z5787,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,Z3274⟩,⟨⟨(R u80 Z709 80),(R Z4444 u112 112),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5295 u112 112),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R u52 (R Z2673 u20 20) 52) u56 56),Z6536,(R (R u52 (R Z2673 u20 20) 52) u56 56),(R (R u52 (R Z2673 u20 20) 52) u56 56)⟩,Z3524⟩,⟨⟨(R u27 Z954 27),Z4612,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1932 101),(R (R Z5412 u20 20) u56 56),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z6992 u6 6) u70 70),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4134,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1381 91),Z5002,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R u108 Z2274 108) u112 112),(R Z5648 u56 56),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3183,Z7774,Z3183,Z3183⟩⟩,⟨⟨(R u91 Z544 91),(R Z4294 u20 20),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1538,(R Z5165 u112 112),Z1538,Z1538⟩,⟨(R u121 Z2523 121),(R Z5863 u56 56),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3308⟩,⟨⟨(R u80 Z757 80),(R Z4488 u112 112),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1759,(R Z5331 u20 20),Z1759,Z1759⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6885 u6 6) u70 70),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3578⟩,⟨⟨(R u21 Z1053 21),(R Z4656 u112 112),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u37 Z1974 37),(R Z5444 u22 22),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2941 121),(R (R Z7014 u6 6) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3814⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z4174 u56 56),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1401 27),(R Z5066 u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2320 101),Z5699,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3205⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4332 u22 22),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1554 27),(R (R Z5201 u20 20) u112 112),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2574,(R (R Z6058 u6 6) u70 70),Z2574,Z2574⟩,Z3352⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4530,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1818,(R Z5357 u20 20),Z1818,Z1818⟩,⟨Z2800,(R (R Z6909 u6 6) u70 70),Z2800,Z2800⟩,Z3635⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),Z4684,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u121 Z2102 121),(R Z5471 u22 22),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2973 121),Z7123,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1194,(R Z4696 u56 56),Z1194,Z1194⟩,⟨Z2122,(R (R Z5481 u22 22) u112 112),Z2122,Z2122⟩,⟨(R u121 Z2978 121),Z7144,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R u72 (R (R Z402 u68 68) u70 70) 72) u88 88),Z4182,(R (R u72 (R (R Z402 u68 68) u70 70) 72) u88 88),(R (R u72 (R (R Z402 u68 68) u70 70) 72) u88 88)⟩,⟨(R u91 Z1424 91),(R Z5076 u20 20),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2342,(R Z5713 u56 56),Z2342,Z2342⟩,Z3210⟩,⟨⟨(R Z640 u5 5),(R Z4352 u22 22),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1565 27),(R Z5206 u20 20),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2587,(R (R Z6065 u6 6) u70 70),Z2587,Z2587⟩,Z3384⟩,⟨⟨(R u65 Z866 65),(R Z4540 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5363 u20 20),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨Z2805,(R (R Z6916 u6 6) u70 70),Z2805,Z2805⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4732,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2161,Z5550,Z2161,Z2161⟩,⟨(R u108 Z3090 108),Z7267,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z469,Z4230,Z469,Z469⟩,⟨(R Z1495 u85 85),(R Z5100 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2382,Z5767,Z2382,Z2382⟩,Z3258⟩,⟨⟨Z681,Z4398,Z681,Z681⟩,⟨Z1606,Z5253,Z1606,Z1606⟩,⟨(R Z2642 u116 116),Z6158,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3460⟩,⟨⟨Z926,Z4578,Z926,Z926⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R (R Z5399 u20 20) u56 56) u112 112),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2855 u103 103),(R (R Z6956 u6 6) u70 70),(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4108 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1353,(R Z4964 u22 22),Z1353,Z1353⟩,⟨(R u108 Z2257 108),(R Z5613 u56 56),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3149 121),Z7733,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z506,(R Z4272 u20 20),Z506,Z506⟩,⟨(R Z1525 u22 22),Z5138,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2437,(R Z5813 u56 56),Z2437,Z2437⟩,(R Z3286 u56 56)⟩,⟨⟨Z724,Z4458,Z724,Z724⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5317 u20 20) u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6570,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3548⟩,⟨⟨(R u91 Z973 91),Z4626,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1939 101),(R Z5417 u20 20),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2929 57),(R (R Z6999 u6 6) u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3760⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4148,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u91 Z1387 91),Z5027,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2284 37),(R Z5668 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3193,Z7790,Z3193,Z3193⟩⟩,⟨⟨(R u91 Z555 91),(R Z4302 u20 20),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1543,(R Z5176 u112 112),Z1543,Z1543⟩,⟨(R u52 Z2544 52),(R (R Z6032 u6 6) u70 70),(R u52 Z2544 52),(R u52 Z2544 52)⟩,(R Z3315 u112 112)⟩,⟨⟨Z770,(R Z4500 u56 56),Z770,Z770⟩,⟨Z1765,(R Z5337 u20 20),Z1765,Z1765⟩,⟨Z2788,(R (R Z6893 u6 6) u70 70),Z2788,Z2788⟩,Z3595⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z4664 u112 112),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5455 u22 22),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2946,(R (R Z7026 u6 6) u70 70),Z2946,Z2946⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3881,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4704,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u108 Z2144 108),(R (R Z5492 u22 22) u112 112),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2982 121),Z7164,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4196 u22 22),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1428 91),(R Z5082 u20 20),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2351 u38 38),(R Z5721 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3232⟩,⟨⟨Z650,(R Z4358 u22 22),Z650,Z650⟩,⟨(R u27 Z1572 27),(R (R Z5215 u22 22) u112 112),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2591 u116 116),(R (R Z6069 u6 6) u70 70),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3417⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4548,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z5373 u20 20),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R Z2829 u56 56),(R (R Z6923 u6 6) u70 70),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4072,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1321,(R Z4917 u56 56),Z1321,Z1321⟩,⟨(R Z2195 u44 44),Z5589,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3105,Z7282,Z3105,Z3105⟩⟩,⟨⟨Z478,Z4246,Z478,Z478⟩,⟨Z1500,Z5116,Z1500,Z1500⟩,⟨Z2401,(R Z5773 u112 112),Z2401,Z2401⟩,Z3263⟩,⟨⟨(R (R Z697 u6 6) u16 16),Z4422,(R (R Z697 u6 6) u16 16),(R (R Z697 u6 6) u16 16)⟩,⟨(R u80 Z1635 80),(R Z5264 u56 56),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u52 Z2649 52),Z6211,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3489⟩,⟨⟨Z930,Z4586,Z930,Z930⟩,⟨(R u101 Z1893 101),(R Z5403 u20 20),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2887,(R (R Z6983 u6 6) u70 70),Z2887,Z2887⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4116,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1357,Z4992,Z1357,Z1357⟩,⟨(R u108 Z2264 108),(R Z5621 u56 56),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3161,Z7743,Z3161,Z3161⟩⟩,⟨⟨Z510,(R Z4278 u20 20),Z510,Z510⟩,⟨Z1530,Z5146,Z1530,Z1530⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z5849 u56 56) u112 112),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3294⟩,⟨⟨(R Z747 u16 16),Z4468,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1735 u38 38),(R (R (R Z5323 u20 20) u22 22) u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2738 101),Z6606,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3564⟩,⟨⟨(R u91 Z982 91),Z4640,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1961 37),(R Z5434 u22 22),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2933 121),(R (R Z7004 u6 6) u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3783⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u8 8) u20 20),Z4156,(R (R (R u4 Z167 4) u8 8) u20 20),(R (R (R u4 Z167 4) u8 8) u20 20)⟩,⟨(R u91 Z1391 91),(R Z5040 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2304 101),Z5675,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3198,Z7834,Z3198,Z3198⟩⟩,⟨⟨Z565,(R Z4310 u20 20),Z565,Z565⟩,⟨Z1547,(R Z5189 u56 56),Z1547,Z1547⟩,⟨(R u52 Z2553 52),(R (R Z6036 u6 6) u70 70),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3326⟩,⟨⟨(R u80 Z806 80),Z4508,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1789,(R Z5342 u20 20),Z1789,Z1789⟩,⟨Z2793,(R (R Z6899 u6 6) u70 70),Z2793,Z2793⟩,Z3614⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u88 88),(R Z4670 u112 112),(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u72 Z2053 72),(R Z5462 u22 22),(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R u57 Z2950 57),(R (R Z7034 u6 6) u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u24 (R (R Z1223 u20 20) u22 22) 24) u56 56),(R Z4714 u56 56),(R (R u24 (R (R Z1223 u20 20) u22 22) 24) u56 56),(R (R u24 (R (R Z1223 u20 20) u22 22) 24) u56 56)⟩,⟨Z2150,(R (R Z5505 u22 22) u56 56),Z2150,Z2150⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7182,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4204,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1447,(R Z5086 u20 20),Z1447,Z1447⟩,⟨Z2361,(R Z5737 u112 112),Z2361,Z2361⟩,Z3239⟩,⟨⟨Z665,(R Z4366 u22 22),Z665,Z665⟩,⟨(R u91 Z1586 91),(R Z5228 u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2597 52),(R (R Z6078 u6 6) u70 70),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3437⟩,⟨⟨Z916,Z4560,Z916,Z916⟩,⟨(R u108 Z1855 108),(R (R Z5378 u20 20) u56 56),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2834,(R (R Z6929 u6 6) u70 70),Z2834,Z2834⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4082,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1331,(R Z4938 u20 20),Z1331,Z1331⟩,⟨(R u108 Z2203 108),Z5593,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z3123 57),Z7372,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z492,(R (R Z4254 u20 20) u22 22),Z492,Z492⟩,⟨Z1506,Z5124,Z1506,Z1506⟩,⟨Z2407,(R Z5783 u56 56),Z2407,Z2407⟩,Z3268⟩,⟨⟨Z703,Z4434,Z703,Z703⟩,⟨(R u80 Z1651 80),(R Z5285 u112 112),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R u52 (R Z2669 u20 20) 52) u56 56),Z6370,(R (R u52 (R Z2669 u20 20) 52) u56 56),(R (R u52 (R Z2669 u20 20) 52) u56 56)⟩,Z3517⟩,⟨⟨Z934,Z4598,Z934,Z934⟩,⟨(R u101 Z1902 101),(R Z5407 u20 20),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6989 u6 6) u70 70),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3743⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4128 u20 20),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z1378 91),Z4997,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z5639 u56 56),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3178,Z7762,Z3178,Z3178⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4288 u20 20) u112 112),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1535,Z5155,Z1535,Z1535⟩,⟨(R u57 Z2490 57),(R Z5853 u56 56),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3301⟩,⟨⟨(R u80 Z753 80),Z4476,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1755,(R Z5328 u20 20),Z1755,Z1755⟩,⟨(R (R Z2774 u38 38) u56 56),Z6682,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3572⟩,⟨⟨(R (R (R Z1038 u68 68) u88 88) u116 116),(R Z4650 u112 112),(R (R (R Z1038 u68 68) u88 88) u116 116),(R (R (R Z1038 u68 68) u88 88) u116 116)⟩,⟨(R u37 Z1971 37),(R Z5441 u22 22),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2938 121),(R (R Z7010 u6 6) u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z4168,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1397 27),(R Z5058 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),(R Z5691 u112 112),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3202⟩,⟨⟨(R u80 Z603 80),(R Z4324 u22 22),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1551,(R (R Z5193 u20 20) u22 22),Z1551,Z1551⟩,⟨Z2561,(R (R Z6047 u6 6) u70 70),Z2561,Z2561⟩,Z3339⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4524,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R Z1813 u103 103),(R Z5353 u20 20),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2797,(R (R Z6906 u6 6) u70 70),Z2797,Z2797⟩,Z3620⟩,⟨⟨Z1148,(R Z4678 u56 56),Z1148,Z1148⟩,⟨(R u121 Z2093 121),(R Z5468 u22 22),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2954 57),Z7047,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3892,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u24 (R (R (R Z1227 u8 8) u20 20) u22 22) 24) u56 56),Z4722,(R (R u24 (R (R (R Z1227 u8 8) u20 20) u22 22) 24) u56 56),(R (R u24 (R (R (R Z1227 u8 8) u20 20) u22 22) 24) u56 56)⟩,⟨(R u108 Z2157 108),Z5519,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7238,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z459,Z4216,Z459,Z459⟩,⟨Z1477,(R Z5092 u22 22),Z1477,Z1477⟩,⟨(R Z2378 u112 112),(R Z5749 u56 56),(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3247⟩,⟨⟨Z670,Z4382,Z670,Z670⟩,⟨(R u91 Z1596 91),(R Z5243 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2633,(R (R Z6090 u6 6) u70 70),Z2633,Z2633⟩,Z3447⟩,⟨⟨Z922,Z4568,Z922,Z922⟩,⟨(R u37 Z1880 37),(R (R Z5383 u20 20) u112 112),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2845,(R (R Z6950 u6 6) u70 70),Z2845,Z2845⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4094 u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1348,(R Z4947 u20 20),Z1348,Z1348⟩,⟨Z2222,Z5599,Z2222,Z2222⟩,⟨(R u121 Z3138 121),Z7691,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z499,(R Z4262 u20 20),Z499,Z499⟩,⟨Z1513,(R Z5131 u112 112),Z1513,Z1513⟩,⟨(R (R Z2430 u103 103) u112 112),Z5788,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,Z3276⟩,⟨⟨(R u80 Z710 80),Z4446,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5296 u112 112),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2700,Z6538,Z2700,Z2700⟩,Z3525⟩,⟨⟨(R u91 Z964 91),Z4614,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1933 101),(R (R Z5413 u20 20) u56 56),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R (R Z2911 u88 88) u116 116),(R (R Z6993 u6 6) u70 70),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4136,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1382 91),Z5003,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z5649 u56 56),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3186,Z7775,Z3186,Z3186⟩⟩,⟨⟨(R u91 Z546 91),(R Z4296 u20 20),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1539,Z5171,Z1539,Z1539⟩,⟨(R u121 Z2525 121),(R Z5869 u56 56),(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3311 u112 112)⟩,⟨⟨(R u80 Z758 80),Z4490,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1760,(R (R Z5333 u20 20) u112 112),Z1760,Z1760⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z6887 u6 6) u70 70),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3579⟩,⟨⟨(R u21 Z1055 21),(R (R Z4658 u56 56) u112 112),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z2011,(R (R Z5447 u22 22) u112 112),Z2011,Z2011⟩,⟨(R u121 Z2942 121),(R (R Z7015 u6 6) u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3816⟩⟩,⟨⟨⟨(R u72 Z332 72),(R Z4175 u56 56),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1404 27),(R Z5069 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2322 101),(R Z5702 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3206⟩,⟨⟨Z618,(R (R Z4342 u22 22) u112 112),Z618,Z618⟩,⟨(R u27 Z1558 27),(R Z5202 u20 20),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2577,(R (R Z6061 u6 6) u70 70),Z2577,Z2577⟩,Z3353⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4532,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u52 Z1821 52),(R Z5358 u20 20),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2801,(R (R Z6911 u6 6) u70 70),Z2801,Z2801⟩,Z3637⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),Z4686,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u121 Z2106 121),(R Z5472 u22 22),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2974 121),Z7128,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4698,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2135,(R Z5487 u22 22),Z2135,Z2135⟩,⟨(R u121 Z2979 121),Z7158,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z406,Z4184,Z406,Z406⟩,⟨(R u91 Z1425 91),(R Z5078 u20 20),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2345,Z5714,Z2345,Z2345⟩,Z3211⟩,⟨⟨(R Z643 u5 5),(R (R Z4354 u22 22) u56 56),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1566 27),(R Z5209 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2588 u116 116),(R (R Z6066 u6 6) u70 70),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3385⟩,⟨⟨(R Z878 u85 85),Z4542,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u52 Z1830 52),(R (R Z5366 u20 20) u112 112),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2806,(R (R Z6918 u6 6) u70 70),Z2806,Z2806⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4058 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4909,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2168,(R (R Z5568 u56 56) u112 112),Z2168,Z2168⟩,⟨(R u108 Z3094 108),Z7278,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z471,Z4234,Z471,Z471⟩,⟨Z1496,(R Z5101 u22 22),Z1496,Z1496⟩,⟨Z2388,(R (R Z5770 u56 56) u112 112),Z2388,Z2388⟩,Z3259⟩,⟨⟨Z690,(R Z4408 u56 56),Z690,Z690⟩,⟨(R u24 Z1608 24),Z5255,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R Z2644 u116 116),Z6162,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3462⟩,⟨⟨Z927,Z4580,Z927,Z927⟩,⟨(R u101 Z1890 101),(R (R Z5400 u20 20) u112 112),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2856 u103 103),(R (R Z6957 u6 6) u70 70),(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4110,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1354,Z4979,Z1354,Z1354⟩,⟨(R u108 Z2258 108),Z5615,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3150 121),Z7735,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z507,(R Z4274 u20 20),Z507,Z507⟩,⟨(R Z1526 u22 22),Z5139,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2438,(R (R Z5819 u56 56) u112 112),Z2438,Z2438⟩,(R Z3288 u56 56)⟩,⟨⟨Z739,Z4460,Z739,Z739⟩,⟨Z1712,(R (R Z5318 u20 20) u22 22),Z1712,Z1712⟩,⟨(R u101 Z2729 101),Z6572,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3550⟩,⟨⟨(R u91 Z977 91),Z4632,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1957 u70 70),(R Z5431 u22 22),(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨(R u121 Z2930 121),(R (R Z7000 u6 6) u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3762⟩⟩,⟨⟨⟨(R (R (R u4 Z162 4) u8 8) u20 20),Z4150,(R (R (R u4 Z162 4) u8 8) u20 20),(R (R (R u4 Z162 4) u8 8) u20 20)⟩,⟨(R u91 Z1388 91),Z5034,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2285 37),Z5670,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3194,Z7803,Z3194,Z3194⟩⟩,⟨⟨(R u91 Z557 91),(R Z4304 u20 20),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1544,(R Z5177 u112 112),Z1544,Z1544⟩,⟨(R u52 Z2545 52),(R (R Z6033 u6 6) u70 70),(R u52 Z2545 52),(R u52 Z2545 52)⟩,(R Z3316 u112 112)⟩,⟨⟨Z776,Z4502,Z776,Z776⟩,⟨Z1773,(R Z5338 u20 20),Z1773,Z1773⟩,⟨Z2790,(R (R Z6895 u6 6) u70 70),Z2790,Z2790⟩,Z3599⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z4666 u112 112),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z5457 u22 22) u112 112),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2947 57),(R (R Z7028 u6 6) u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3882,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1199 u88 88),Z4708,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2145 108),(R (R Z5493 u22 22) u112 112),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2998,Z7166,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z434 65),Z4198,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1429 91),(R Z5083 u20 20),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2352,(R (R Z5734 u56 56) u112 112),Z2352,Z2352⟩,Z3233⟩,⟨⟨Z651,(R Z4360 u22 22),Z651,Z651⟩,⟨(R u91 Z1580 91),(R (R Z5218 u22 22) u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2592,(R (R Z6070 u6 6) u70 70),Z2592,Z2592⟩,Z3432⟩,⟨⟨Z910,Z4550,Z910,Z910⟩,⟨Z1845,(R (R Z5375 u20 20) u112 112),Z1845,Z1845⟩,⟨(R Z2830 u56 56),(R (R Z6924 u6 6) u70 70),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4074,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1324,Z4925,Z1324,Z1324⟩,⟨(R u108 Z2197 108),Z5590,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3106 57),Z7312,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z484,Z4248,Z484,Z484⟩,⟨Z1501,Z5117,Z1501,Z1501⟩,⟨Z2403,(R Z5775 u56 56),Z2403,Z2403⟩,Z3264⟩,⟨⟨(R u80 Z698 80),Z4428,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u80 Z1642 80),(R Z5270 u112 112),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u52 Z2650 52),Z6254,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3491⟩,⟨⟨Z931,Z4588,Z931,Z931⟩,⟨(R u101 Z1898 101),(R (R Z5404 u20 20) u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2888,(R (R Z6984 u6 6) u70 70),Z2888,Z2888⟩,Z3722⟩⟩,⟨⟨⟨Z88,Z4122,Z88,Z88⟩,⟨Z1358,Z4993,Z1358,Z1358⟩,⟨(R u108 Z2265 108),Z5630,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3172,Z7747,Z3172,Z3172⟩⟩,⟨⟨Z511,(R Z4280 u20 20),Z511,Z511⟩,⟨Z1531,Z5148,Z1531,Z1531⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z5850 u112 112),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3295⟩,⟨⟨(R Z749 u16 16),Z4470,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1737 u38 38),(R (R Z5325 u20 20) u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2740 101),Z6618,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3566⟩,⟨⟨Z985,Z4642,Z985,Z985⟩,⟨(R u37 Z1962 37),(R (R Z5436 u22 22) u112 112),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2934 121),(R (R Z7006 u6 6) u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3793⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4162 u112 112),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1393 91),Z5049,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2307 101),(R Z5680 u112 112),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3199,Z7846,Z3199,Z3199⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4312 u20 20),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1548,Z5190,Z1548,Z1548⟩,⟨(R u52 Z2554 52),(R (R Z6038 u6 6) u70 70),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3327⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4512,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1791,(R Z5347 u20 20),Z1791,Z1791⟩,⟨Z2794,(R (R Z6900 u6 6) u70 70),Z2794,Z2794⟩,Z3615⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R Z4672 u112 112),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u72 Z2056 72),(R Z5463 u22 22),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u57 Z2951 57),(R (R Z7035 u6 6) u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3888,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R u24 (R (R (R Z1224 u8 8) u20 20) u22 22) 24) u56 56),(R Z4716 u56 56),(R (R u24 (R (R (R Z1224 u8 8) u20 20) u22 22) 24) u56 56),(R (R u24 (R (R (R Z1224 u8 8) u20 20) u22 22) 24) u56 56)⟩,⟨(R u108 Z2154 108),(R Z5506 u22 22),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7187,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4206,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1455 21),(R Z5089 u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2374,(R Z5743 u56 56),Z2374,Z2374⟩,Z3240⟩,⟨⟨Z666,(R Z4368 u22 22),Z666,Z666⟩,⟨(R u91 Z1590 91),Z5235,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2600 52),(R (R Z6080 u6 6) u70 70),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3441⟩,⟨⟨Z918,(R Z4562 u112 112),Z918,Z918⟩,⟨(R (R Z1867 u68 68) u116 116),(R Z5379 u20 20),(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨Z2837,(R (R Z6930 u6 6) u70 70),Z2837,Z2837⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4084,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1344,(R Z4939 u20 20),Z1344,Z1344⟩,⟨(R u108 Z2205 108),(R Z5594 u56 56),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3132 121),Z7376,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z495,(R (R Z4255 u20 20) u22 22),Z495,Z495⟩,⟨Z1507,Z5125,Z1507,Z1507⟩,⟨Z2420,(R Z5784 u56 56),Z2420,Z2420⟩,Z3270⟩,⟨⟨Z704,Z4436,Z704,Z704⟩,⟨(R Z1654 u88 88),(R Z5292 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R u52 (R Z2670 u20 20) 52) u56 56),Z6494,(R (R u52 (R Z2670 u20 20) 52) u56 56),(R (R u52 (R Z2670 u20 20) 52) u56 56)⟩,Z3519⟩,⟨⟨Z935,(R Z4608 u56 56),Z935,Z935⟩,⟨(R u101 Z1903 101),(R (R Z5408 u20 20) u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2908 u88 88) u116 116),(R (R Z6990 u6 6) u70 70),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3746⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4130 u22 22),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z1379 91),Z4999,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u108 Z2272 108) u112 112),Z5645,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3180,Z7770,Z3180,Z3180⟩⟩,⟨⟨(R u27 Z531 27),(R Z4290 u20 20),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1536,Z5156,Z1536,Z1536⟩,⟨(R u121 Z2516 121),(R Z5857 u56 56),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3303⟩,⟨⟨(R u80 Z754 80),Z4478,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1756,(R Z5329 u20 20),Z1756,Z1756⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6686,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3574⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u116 116),(R Z4652 u112 112),(R (R (R Z1040 u68 68) u88 88) u116 116),(R (R (R Z1040 u68 68) u88 88) u116 116)⟩,⟨(R u37 Z1972 37),(R Z5442 u22 22),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2939 121),(R (R Z7011 u6 6) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4170,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1398 27),Z5061,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),(R Z5692 u112 112),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3203⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z4326 u22 22),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1552,(R Z5195 u20 20),Z1552,Z1552⟩,⟨Z2566,(R (R Z6048 u6 6) u70 70),Z2566,Z2566⟩,Z3341⟩,⟨⟨(R u80 Z815 80),(R Z4526 u112 112),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1814 u103 103),(R Z5355 u20 20),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2798,(R (R Z6907 u6 6) u70 70),Z2798,Z2798⟩,Z3632⟩,⟨⟨(R u24 (R u21 Z1149 21) 24),(R Z4680 u56 56),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u121 Z2096 121),(R (R Z5469 u22 22) u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2955 57),Z7062,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4050,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4724,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2158 108),Z5526,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7251,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z462,Z4220,Z462,Z462⟩,⟨Z1483,(R (R Z5095 u22 22) u112 112),Z1483,Z1483⟩,⟨(R Z2379 u112 112),(R Z5754 u112 112),(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3251⟩,⟨⟨Z671,Z4384,Z671,Z671⟩,⟨(R u91 Z1597 91),Z5248,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2636,(R (R Z6092 u6 6) u70 70),Z2636,Z2636⟩,Z3449⟩,⟨⟨Z923,Z4572,Z923,Z923⟩,⟨(R u37 Z1882 37),(R Z5388 u20 20),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2847,(R (R Z6951 u6 6) u70 70),Z2847,Z2847⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4096 u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1350,(R (R Z4948 u20 20) u56 56),Z1350,Z1350⟩,⟨(R u108 Z2251 108),(R Z5601 u112 112),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3142 121),Z7695,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z501,(R Z4264 u20 20),Z501,Z501⟩,⟨Z1516,Z5133,Z1516,Z1516⟩,⟨(R (R Z2432 u103 103) u112 112),(R (R Z5798 u56 56) u112 112),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,Z3277⟩,⟨⟨(R u80 Z713 80),Z4448,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5313 u20 20) u22 22),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2703 37),Z6552,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3545⟩,⟨⟨(R u91 Z967 91),Z4616,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1934 101),(R (R Z5414 u20 20) u56 56),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2915 57),(R (R Z6995 u6 6) u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4138,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1383 91),(R Z5014 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2276,Z5650,Z2276,Z2276⟩,⟨Z3187,Z7782,Z3187,Z3187⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4298 u20 20) u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1540,(R Z5173 u112 112),Z1540,Z1540⟩,⟨(R u121 Z2529 121),(R Z5870 u56 56),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3312⟩,⟨⟨(R u80 Z759 80),Z4494,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1761,(R Z5334 u20 20),Z1761,Z1761⟩,⟨Z2780,(R (R Z6890 u6 6) u70 70),Z2780,Z2780⟩,Z3589⟩,⟨⟨(R u21 Z1057 21),(R (R Z4659 u56 56) u112 112),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z2016,(R (R Z5450 u22 22) u56 56),Z2016,Z2016⟩,⟨(R u121 Z2943 121),(R (R Z7022 u6 6) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3817⟩⟩,⟨⟨⟨(R u72 Z334 72),(R Z4176 u56 56),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1421 91),Z5072,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2325,(R Z5703 u56 56),Z2325,Z2325⟩,Z3207⟩,⟨⟨Z621,(R (R Z4344 u22 22) u112 112),Z621,Z621⟩,⟨(R u27 Z1559 27),(R Z5203 u20 20),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2584,(R (R Z6062 u6 6) u70 70),Z2584,Z2584⟩,Z3357⟩,⟨⟨Z830,Z4534,Z830,Z830⟩,⟨(R u4 Z1822 4),(R (R Z5359 u20 20) u56 56),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2802,(R (R Z6912 u6 6) u70 70),Z2802,Z2802⟩,Z3639⟩,⟨⟨(R u24 Z1158 24),Z4688,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u121 Z2109 121),(R (R Z5474 u22 22) u112 112),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2975 121),Z7131,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4700,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2140 u44 44),(R (R (R Z5490 u22 22) u56 56) u112 112),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2980 121),Z7161,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u1 Z408 1),Z4188,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1426 91),(R Z5079 u20 20),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2348,Z5715,Z2348,Z2348⟩,Z3214⟩,⟨⟨(R Z644 u5 5),(R (R Z4355 u22 22) u56 56),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1570 27),(R Z5211 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2589 u116 116),(R (R Z6067 u6 6) u70 70),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3388⟩,⟨⟨Z883,Z4544,Z883,Z883⟩,⟨(R u4 Z1831 4),(R (R Z5369 u20 20) u56 56),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2824,(R (R Z6921 u6 6) u70 70),Z2824,Z2824⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4060 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4910,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2170,(R Z5583 u56 56),Z2170,Z2170⟩,⟨(R u108 Z3097 108),Z7280,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z472,Z4242,Z472,Z472⟩,⟨(R Z1498 u85 85),(R Z5108 u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2389,(R Z5771 u112 112),Z2389,Z2389⟩,Z3260⟩,⟨⟨(R Z694 u16 16),Z4410,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u24 Z1621 24),Z5256,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R Z2645 u116 116),Z6167,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3463⟩,⟨⟨Z928,Z4582,Z928,Z928⟩,⟨(R u101 Z1891 101),(R (R Z5401 u20 20) u112 112),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2857 u103 103),(R (R Z6958 u6 6) u70 70),(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4112,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1355,Z4980,Z1355,Z1355⟩,⟨(R u108 Z2259 108),Z5616,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3155,Z7739,Z3155,Z3155⟩⟩,⟨⟨Z508,(R Z4275 u20 20),Z508,Z508⟩,⟨Z1527,(R Z5141 u112 112),Z1527,Z1527⟩,⟨Z2443,(R (R Z5847 u56 56) u112 112),Z2443,Z2443⟩,Z3291⟩,⟨⟨(R Z745 u16 16),Z4462,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1726,(R (R (R Z5320 u20 20) u22 22) u112 112),Z1726,Z1726⟩,⟨(R u101 Z2732 101),Z6580,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3551⟩,⟨⟨(R u91 Z979 91),(R Z4636 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1959 37),(R Z5432 u22 22),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2931 121),(R (R Z7001 u6 6) u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u20 20),Z4152,(R (R (R u4 Z164 4) u8 8) u20 20),(R (R (R u4 Z164 4) u8 8) u20 20)⟩,⟨(R u91 Z1389 91),(R (R Z5038 u56 56) u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2290 37),Z5671,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3195,Z7810,Z3195,Z3195⟩⟩,⟨⟨(R u91 Z558 91),(R Z4306 u20 20),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1545,(R Z5187 u56 56),Z1545,Z1545⟩,⟨Z2551,(R (R Z6034 u6 6) u70 70),Z2551,Z2551⟩,Z3319⟩,⟨⟨(R u80 Z804 80),Z4504,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1787,(R Z5339 u20 20),Z1787,Z1787⟩,⟨Z2791,(R (R Z6896 u6 6) u70 70),Z2791,Z2791⟩,Z3604⟩,⟨⟨Z1139,(R Z4667 u112 112),Z1139,Z1139⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z5460 u22 22) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2948 57),(R (R Z7029 u6 6) u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1200 u85 85),(R Z4710 u56 56),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2147 108),(R (R Z5503 u22 22) u56 56),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7172,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4200,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1430 91),(R (R Z5084 u20 20) u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2353 u38 38),(R Z5735 u112 112),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3234⟩,⟨⟨Z654,(R Z4362 u22 22),Z654,Z654⟩,⟨(R u91 Z1584 91),(R Z5220 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2593 u116 116),(R (R Z6071 u6 6) u70 70),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3433⟩,⟨⟨Z911,Z4552,Z911,Z911⟩,⟨(R u108 Z1846 108),(R Z5376 u20 20),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2831 u56 56),(R (R Z6926 u6 6) u70 70),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4076,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1329,(R Z4930 u112 112),Z1329,Z1329⟩,⟨(R u108 Z2198 108),(R Z5591 u112 112),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z3112 57),Z7348,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z488,Z4250,Z488,Z488⟩,⟨Z1503,(R Z5120 u112 112),Z1503,Z1503⟩,⟨Z2404,Z5778,Z2404,Z2404⟩,Z3265⟩,⟨⟨(R u80 Z700 80),Z4430,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u80 Z1644 80),Z5276,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u52 Z2655 52),Z6256,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3495⟩,⟨⟨Z932,(R Z4594 u112 112),Z932,Z932⟩,⟨(R u101 Z1899 101),(R Z5405 u20 20),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2893,(R (R Z6986 u6 6) u70 70),Z2893,Z2893⟩,Z3724⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4124,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u27 Z1365 27),Z4994,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2269 108),(R (R Z5634 u56 56) u112 112),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3173,Z7754,Z3173,Z3173⟩⟩,⟨⟨Z512,(R Z4282 u20 20),Z512,Z512⟩,⟨Z1533,(R Z5150 u112 112),Z1533,Z1533⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z5851 u112 112),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3297⟩,⟨⟨(R u80 Z751 80),Z4472,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1750,(R (R Z5326 u20 20) u22 22),Z1750,Z1750⟩,⟨(R Z2748 u85 85),Z6622,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3569⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z4644,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u37 Z1969 37),(R (R Z5439 u22 22) u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2935 121),(R (R Z7007 u6 6) u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3794⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4164 u112 112),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1394,Z5054,Z1394,Z1394⟩,⟨(R u101 Z2310 101),(R (R Z5689 u56 56) u112 112),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3200⟩,⟨⟨(R u80 Z592 80),(R Z4320 u22 22),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1549,Z5191,Z1549,Z1549⟩,⟨(R u52 Z2556 52),(R (R Z6045 u6 6) u70 70),(R u52 Z2556 52),(R u52 Z2556 52)⟩,Z3331⟩,⟨⟨(R u80 Z809 80),Z4516,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1799,(R (R Z5348 u20 20) u56 56),Z1799,Z1799⟩,⟨Z2795,(R (R Z6901 u6 6) u70 70),Z2795,Z2795⟩,Z3616⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z4674,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R (R Z2058 u103 103) u112 112),(R (R Z5466 u22 22) u112 112),(R (R Z2058 u103 103) u112 112),(R (R Z2058 u103 103) u112 112)⟩,⟨(R u57 Z2952 57),(R (R Z7036 u6 6) u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3890,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R Z4718 u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u108 Z2155 108),(R Z5507 u22 22),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7205,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4212,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,(R Z5090 u22 22),Z1470,Z1470⟩,⟨(R Z2376 u112 112),(R Z5747 u56 56),(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3245⟩,⟨⟨Z668,Z4374,Z668,Z668⟩,⟨(R u91 Z1591 91),Z5237,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2604 52),(R (R Z6082 u6 6) u70 70),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3443⟩,⟨⟨Z920,(R Z4564 u112 112),Z920,Z920⟩,⟨(R u37 Z1878 37),(R Z5380 u20 20),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2839,(R (R Z6931 u6 6) u70 70),Z2839,Z2839⟩,Z3689⟩⟩,⟨⟨⟨Z35,Z4086,Z35,Z35⟩,⟨Z1345,(R Z4940 u20 20),Z1345,Z1345⟩,⟨Z2207,Z5595,Z2207,Z2207⟩,⟨(R u121 Z3136 121),Z7540,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z497,(R (R Z4256 u20 20) u22 22),Z497,Z497⟩,⟨Z1510,Z5127,Z1510,Z1510⟩,⟨Z2427,(R Z5785 u56 56),Z2427,Z2427⟩,Z3271⟩,⟨⟨Z707,(R Z4442 u112 112),Z707,Z707⟩,⟨Z1659,(R (R Z5294 u56 56) u112 112),Z1659,Z1659⟩,⟨(R (R u52 (R Z2672 u20 20) 52) u56 56),Z6496,(R (R u52 (R Z2672 u20 20) 52) u56 56),(R (R u52 (R Z2672 u20 20) 52) u56 56)⟩,Z3521⟩,⟨⟨Z936,Z4610,Z936,Z936⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5409 u20 20),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R Z2909 u88 88),(R (R Z6991 u6 6) u70 70),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4132 u22 22),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1380 91),Z5000,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2273 108),(R Z5647 u56 56),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3181,Z7771,Z3181,Z3181⟩⟩,⟨⟨(R u91 Z541 91),(R Z4292 u20 20),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1537,(R Z5161 u56 56),Z1537,Z1537⟩,⟨(R u121 Z2519 121),(R Z5858 u56 56),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3305⟩,⟨⟨(R u80 Z755 80),(R Z4486 u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1758,(R Z5330 u20 20),Z1758,Z1758⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z6884 u6 6) u70 70),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3575⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u116 116),(R Z4654 u112 112),(R (R (R Z1041 u68 68) u88 88) u116 116),(R (R (R Z1041 u68 68) u88 88) u116 116)⟩,⟨(R u37 Z1973 37),(R Z5443 u22 22),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2940 121),(R (R Z7013 u6 6) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z4172,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1400 27),Z5065,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2317 101),(R Z5694 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3204⟩,⟨⟨(R u108 Z607 108),(R Z4328 u22 22),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1553,(R Z5196 u20 20),Z1553,Z1553⟩,⟨Z2573,(R (R Z6057 u6 6) u70 70),Z2573,Z2573⟩,Z3351⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4528 u112 112),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1817 u103 103),(R (R Z5356 u20 20) u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2799,(R (R Z6908 u6 6) u70 70),Z2799,Z2799⟩,Z3633⟩,⟨⟨(R u24 (R u21 Z1150 21) 24),Z4682,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u121 Z2100 121),(R Z5470 u22 22),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2956 57),Z7067,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4052,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4726,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2159 108),Z5529,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3052,Z7254,Z3052,Z3052⟩⟩,⟨⟨Z463,(R Z4226 u112 112),Z463,Z463⟩,⟨Z1489,(R (R Z5098 u22 22) u56 56),Z1489,Z1489⟩,⟨Z2380,Z5759,Z2380,Z2380⟩,Z3252⟩,⟨⟨Z677,(R Z4394 u112 112),Z677,Z677⟩,⟨(R u91 Z1598 91),Z5249,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2639,(R (R Z6094 u6 6) u70 70),Z2639,Z2639⟩,Z3454⟩,⟨⟨Z924,(R Z4575 u56 56),Z924,Z924⟩,⟨(R u37 Z1883 37),(R (R Z5397 u20 20) u112 112),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2850,(R (R Z6953 u6 6) u70 70),Z2850,Z2850⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4098,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1351,(R Z4949 u20 20),Z1351,Z1351⟩,⟨(R u108 Z2252 108),Z5608,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3143 121),Z7696,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z504,(R Z4266 u20 20),Z504,Z504⟩,⟨Z1519,Z5135,Z1519,Z1519⟩,⟨(R (R Z2433 u103 103) u112 112),(R Z5800 u112 112),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,Z3280⟩,⟨⟨Z716,Z4452,Z716,Z716⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5314 u20 20) u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6558,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3546⟩,⟨⟨(R u91 Z970 91),Z4620,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1936 101),(R Z5415 u20 20),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2917 57),(R (R Z6996 u6 6) u70 70),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4140,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1384 91),Z5019,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2278 37),(R Z5656 u112 112),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3188,Z7786,Z3188,Z3188⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4299 u20 20) u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1541,(R (R Z5174 u56 56) u112 112),Z1541,Z1541⟩,⟨Z2537,(R Z5871 u56 56),Z2537,Z2537⟩,(R Z3313 u112 112)⟩,⟨⟨(R u80 Z760 80),Z4496,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1762,(R Z5335 u20 20),Z1762,Z1762⟩,⟨Z2783,(R (R Z6891 u6 6) u70 70),Z2783,Z2783⟩,Z3591⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z4660 u56 56) u112 112),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5452 u22 22),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2944 121),(R (R Z7024 u6 6) u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3820⟩⟩,⟨⟨⟨(R Z352 u103 103),Z4178,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1422 91),(R (R Z5073 u20 20) u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2329,Z5705,Z2329,Z2329⟩,Z3208⟩,⟨⟨Z628,(R Z4346 u22 22),Z628,Z628⟩,⟨(R u27 Z1560 27),(R (R Z5204 u20 20) u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2585,(R (R Z6063 u6 6) u70 70),Z2585,Z2585⟩,Z3359⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4536,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u52 Z1824 52),(R Z5360 u20 20),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2803,(R (R Z6914 u6 6) u70 70),Z2803,Z2803⟩,Z3641⟩,⟨⟨(R u21 Z1164 21),Z4690,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2112,(R Z5478 u22 22),Z2112,Z2112⟩,⟨(R u121 Z2976 121),Z7135,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29130 ok29130)
