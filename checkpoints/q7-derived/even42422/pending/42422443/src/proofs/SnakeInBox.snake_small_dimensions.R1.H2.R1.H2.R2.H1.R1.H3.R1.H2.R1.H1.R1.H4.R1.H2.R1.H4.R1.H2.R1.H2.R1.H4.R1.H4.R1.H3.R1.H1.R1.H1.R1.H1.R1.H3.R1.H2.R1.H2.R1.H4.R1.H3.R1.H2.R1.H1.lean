import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s37779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 57349) (lf 57349)) (node (lf 10773348921001831055364) (lf 954857689203769368) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115557171377) (lf 1071944679626792992) (lf 106115557171377) (lf 106115557171377)) (node (lf 1117019166727536808) (lf 8781496940485470027802) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 7379454317793297612932) (lf 3318163) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12617908397) (lf 9371756729744811786280) (lf 12617908397) (lf 12617908397)) (node (lf 14832771277) (lf 1153035862406725683) (lf 14832771277) (lf 14832771277)) (node (lf 2056439) (lf 8781587024572645507120) (lf 2056439) (lf 2056439))) (node (node (lf 101715631349897) (lf 15301640259) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916265447589) (lf 9298240000213807661152) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120868889) (lf 8781541966586139164680) (lf 8120868889) (lf 8120868889)) (lf 8389566557)) (node (node (lf 17044242358287) (lf 11678351406) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723839311901) (lf 120954265763852) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555735073) (lf 6493947546356924235790) (lf 53332555735073) (lf 53332555735073)) (lf 9482770506747171700960))) (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 3154436103) (lf 9150666008041444212760) (lf 3154436103) (lf 3154436103)) (node (lf 680003) (lf 990882085961695268) (lf 680003) (lf 680003)) (node (lf 13503584177088541540398) (lf 8781388857392947822624) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1216014783430770703) (lf 3244399) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 7449600047) (lf 8486457129393218813992) (lf 7449600047) (lf 7449600047)) (node (lf 1958095) (lf 1071931485486940168) (lf 1958095) (lf 1958095)) (node (lf 8389566517) (lf 8781587036667273412678) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404224882845128286226) (lf 864783491928686632) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1466519) (lf 1112485874110955528) (lf 1466519) (lf 1466519)) (node (lf 2056411) (lf 1071934784021839884) (lf 2056411) (lf 2056411)) (lf 2089087)) (node (node (lf 10671546511) (lf 123156980039726) (lf 10671546511) (lf 10671546511)) (node (lf 103915996946589) (lf 846775145766289422) (lf 103915996946589) (lf 103915996946589)) (node (lf 1153045214430625952) (lf 7305649321597894688782) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3211529))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1006706695) (lf 1006706695)) (node (lf 31338833158153) (lf 109962706780188) (lf 31338833158153) (lf 31338833158153)) (node (lf 118210990497927) (lf 1153018270220443696) (lf 118210990497927) (lf 118210990497927)) (node (lf 9372026984762366017742) (lf 9445624766435030515744) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5704687641) (lf 3187075) (lf 5704687641) (lf 5704687641)) (node (lf 8781505959783715618958) (lf 1135006073687605300) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107619411) (lf 7305604282303086018568) (lf 6107619411) (lf 6107619411)) (lf 974935)) (node (node (lf 51129505521691) (lf 98966247473176) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526453) (lf 1152996279987888136) (lf 12953526453) (lf 12953526453)) (node (lf 121510733455517) (lf 1071944679626637324) (lf 121510733455517) (lf 121510733455517)) (lf 70927023841377)) (node (node (lf 10625756967207516225564) (lf 139650862661696) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228243487) (lf 720660606197432346) (lf 4228243487) (lf 4228243487)) (node (lf 1876133) (lf 7674737325460087685134) (lf 1876133) (lf 1876133)) (lf 3178773))) (node (node (node (lf 13355901063) (lf 3342667) (lf 13355901063) (lf 13355901063)) (node (lf 101716168319113) (lf 810742502201393192) (lf 101716168319113) (lf 101716168319113)) (node (lf 647235) (lf 936857579513495603) (lf 647235) (lf 647235)) (node (lf 16175194321) (lf 8781541981979301953572) (lf 16175194321) (lf 16175194321))) (node (node (lf 14429708439) (lf 10201686040) (lf 14429708439) (lf 14429708439)) (node (lf 1080961229026328744) (lf 139651399909502) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16443482325) (lf 8117306057544056471560) (lf 16443482325) (lf 16443482325)) (lf 17114833147)) (node (node (lf 51131384569869) (lf 105563585773596) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001528627387) (lf 135800692178956) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101255839) (lf 936852081955274764) (lf 15101255839) (lf 15101255839)) (lf 141304359002353)) (node (node (lf 1008911880453062808) (lf 139654889193596) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738221944865) (lf 990890334647713818) (lf 35738221944865) (lf 35738221944865)) (node (lf 16711999717) (lf 8781370839695903424538) (lf 16711999717) (lf 16711999717)) (lf 3211553)))) (node (node (node (node (lf 155655) (lf 3440943) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 1080958478770372632) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197728417) (lf 1153057305031344160) (lf 141300197728417) (lf 141300197728417)) (node (lf 16846282987) (lf 8781541976481743814682) (lf 16846282987) (lf 16846282987))) (node (node (lf 1269899) (lf 3408231) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 9297996775047603634216) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 1112519964609069148) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 9445804919216218685488) (lf 2056403) (lf 2056403))) (node (node (lf 101165338640520) (lf 17046790270) (lf 101165338640520) (lf 101165338640520)) (node (lf 1098981675520925874) (lf 74770213339144) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1549304248956256280) (lf 9445669789237164769288) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 141304224768221)) (node (node (lf 10551816850382935736334) (lf 1638572) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11658900734477227950108) (lf 130849870561292) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 8657838113) (lf 8117261024846317568014) (lf 8657838113) (lf 8657838113)) (lf 9482770504547611443392))) (node (node (node (lf 729663413244969092) (lf 3506487) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 15503532199) (lf 774711505353768988) (lf 15503532199) (lf 15503532199)) (node (lf 15369674957) (lf 891811144321777712) (lf 15369674957) (lf 15369674957)) (node (lf 132507192090855) (lf 7674638256163890004000) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 927837190347636870) (lf 3482023) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 91277957943850287122137102) (lf 9150548923247225389096) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513271053890756686) (lf 6051171642093026263048) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712114405) (lf 9445804931310846591046) (lf 16712114405) (lf 16712114405))) (node (node (lf 10404369013426501148690) (lf 13423181963) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1368215) (lf 936823494652878856) (lf 1368215) (lf 1368215)) (node (lf 1810525) (lf 792718200033984524) (lf 1810525) (lf 1810525)) (lf 14093889002893308969022)) (node (node (lf 18144022470681) (lf 139649654702126) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808194401697948) (lf 1112497969141694478) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772459235) (lf 9445471634152094990350) (lf 15772459235) (lf 15772459235)) (lf 3178765))) (node (node (node (lf 1543626759) (lf 3506497) (lf 1543626759) (lf 1543626759)) (node (lf 10920724715757726105608) (lf 900815593455075356) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1035945575462789254) (lf 891816085010481203) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9372022478413690945710) (lf 8781641058972081029152) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10182981059645284696068) (lf 3416479) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 62125695688745) (lf 1135009372222488634) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698586323) (lf 9445426594857286320136) (lf 14698586323) (lf 14698586323)) (lf 2023639)) (node (node (lf 33537051025421) (lf 116558433779736) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526441) (lf 98415820259340) (lf 12953526441) (lf 12953526441)) (node (lf 123709890863261) (lf 891802890870751244) (lf 123709890863261) (lf 123709890863261)) (lf 70927023611969)) (node (node (lf 106113677910173) (lf 15436677222) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575599) (lf 806234503587856410) (lf 12953575599) (lf 12953575599)) (node (lf 61029808365607) (lf 8117504219226196017166) (lf 61029808365607) (lf 61029808365607)) (lf 3293461))) (node (node (node (lf 22541666164743) (lf 3293521) (lf 22541666164743) (lf 22541666164743)) (node (lf 12416589993) (lf 1008900885806055464) (lf 12416589993) (lf 12416589993)) (node (lf 1695949) (lf 990900775847247923) (lf 1695949) (lf 1695949)) (node (lf 132507191877809) (lf 9445669804630327558180) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910025) (lf 1409163) (lf 1677910025) (lf 1677910025)) (node (lf 434227) (lf 1117010366875762774) (lf 434227) (lf 434227)) (node (lf 5839052823) (lf 7305703361494888349704) (lf 5839052823) (lf 5839052823)) (lf 17114816747)) (node (node (lf 121508719763613) (lf 131951865233436) (lf 121508719763613) (lf 121508719763613)) (node (lf 9224227824150620029082) (lf 135801497583628) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114521759) (lf 936857579513495564) (lf 17114521759) (lf 17114521759)) (lf 141304358904033)) (node (node (lf 319523) (lf 7822122132363240767512) (lf 319523) (lf 319523)) (node (lf 70922862534705) (lf 1153057304628690970) (lf 70922862534705) (lf 70922862534705)) (node (lf 16175128777) (lf 7674584209669826576410) (lf 16175128777) (lf 16175128777)) (lf 3326241)))) (node (node (node (node (lf 548883) (lf 3244337) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 8855247886883911794712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197630113) (lf 1112485875990003748) (lf 141300197630113) (lf 141300197630113)) (node (lf 24428544100) (lf 9445669799132769419290) (lf 24428544100) (lf 24428544100))) (node (node (lf 147336437276676) (lf 3178861) (lf 147336437276676) (lf 147336437276676)) (node (lf 26941189316623) (lf 8265006128515753967656) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449731087) (lf 693629111150673928) (lf 7449731087) (lf 7449731087)) (node (lf 1728691) (lf 9445624781828193304636) (lf 1728691) (lf 1728691))) (node (node (lf 32437673631771) (lf 864776899690758172) (lf 32437673631771) (lf 32437673631771)) (node (lf 466983) (lf 806222407751811080) (lf 466983) (lf 466983)) (node (lf 6241869851) (lf 693632409685573644) (lf 6241869851) (lf 6241869851)) (lf 141304224719037)) (node (node (lf 10805829787) (lf 16107536496) (lf 10805829787) (lf 10805829787)) (node (lf 139101174472891) (lf 140746079264780) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101304993) (lf 6493974567954688507918) (lf 15101304993) (lf 15101304993)) (lf 3227907))) (node (node (node (lf 2483101701) (lf 3506491) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 8264898035527627112476) (lf 15503581351) (lf 15503581351)) (node (lf 125358017413252) (lf 936845487502917680) (lf 125358017413252) (lf 125358017413252)) (node (lf 140203907735759) (lf 7305757417884556427296) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 188435) (lf 3473779) (lf 188435) (lf 188435)) (node (lf 131404458762415) (lf 9372062974519473537064) (lf 131404458762415) (lf 131404458762415)) (node (lf 184725470445649) (lf 7674485120582419595272) (lf 184725470445649) (lf 184725470445649)) (node (lf 16980549845) (lf 9445804943405474496604) (lf 16980549845) (lf 16980549845))) (node (node (lf 8043492070650799079562) (lf 123158725222496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543157) (lf 990866690986631176) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057749) (lf 990876586591076364) (lf 68725987057749) (lf 68725987057749)) (lf 17249067247)) (node (node (lf 53328528793625) (lf 123157785346106) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564735) (lf 1112503466699915278) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 8117360104038119899150) (lf 1876069) (lf 1876069)) (lf 3293453))) (node (node (node (lf 4765048839) (lf 3211591) (lf 4765048839) (lf 4765048839)) (node (lf 92919941079177) (lf 8855301932278463594524) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512009) (lf 936852088599216188) (lf 13490512009) (lf 13490512009)) (node (lf 7584210993) (lf 7674638258362913259556) (lf 7584210993) (lf 7584210993))) (node (node (lf 5838675991) (lf 3383707) (lf 5838675991) (lf 5838675991)) (node (lf 1369155863667154990) (lf 1080969475228827712) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 981902380739747986) (lf 7305631303900850290696) (lf 981902380739747986) (lf 981902380739747986)) (lf 17249018041)) (node (node (lf 4093911069) (lf 136349643374616) (lf 4093911069) (lf 4093911069)) (node (lf 16711622809) (lf 135800021008396) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344076) (lf 1153011673150554124) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889525313)) (node (node (lf 106113677893785) (lf 125359358771296) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325087) (lf 1112492472388780058) (lf 12819325087) (lf 12819325087)) (node (lf 13208400242012120989734) (lf 9445723835731228196878) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3277083))) (node (node (node (lf 1188972292462395396) (lf 3342681) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 163831125229602) (lf 6862972514117985091624) (lf 163831125229602) (lf 163831125229602)) (node (lf 1794255) (lf 1153030368271532102) (lf 1794255) (lf 1794255)) (node (lf 141303419117745) (lf 7674692308155511570480) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214797321) (lf 12483387450) (lf 2214797321) (lf 2214797321)) (node (lf 1482931) (lf 8855301942174068244526) (lf 1482931) (lf 1482931)) (node (lf 6510272597) (lf 9445525674049088651272) (lf 6510272597) (lf 6510272597)) (lf 2072701)) (node (node (lf 120958896808090) (lf 102265185058846) (lf 120958896808090) (lf 120958896808090)) (node (lf 35738222026805) (lf 108859637678092) (lf 35738222026805) (lf 35738222026805)) (node (lf 1144037465285836958) (lf 990906273405468684) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 141304224751841)) (node (node (lf 1017911383462019235) (lf 6198817661073102192664) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96718788228421268288241696) (lf 891811143248035872) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175112393) (lf 7305703371390492999706) (lf 16175112393) (lf 16175112393)) (lf 3326245)))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 1138821) (lf 1138821)) (node (lf 3154452519) (lf 1135017067461705752) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595480224) (lf 936847139790258212) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1957999) (lf 6493992592248802672672) (lf 1957999) (lf 1957999))) (node (node (lf 43433863667727) (lf 3309933) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026184060943) (lf 1080973873006903336) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027448463) (lf 846751500762972168) (lf 14027448463) (lf 14027448463)) (node (lf 8121131109) (lf 8781641074365243818044) (lf 8121131109) (lf 8121131109))) (node (node (lf 32437673615379) (lf 954849991749959710) (lf 32437673615379) (lf 32437673615379)) (node (lf 1515687) (lf 806234502379896840) (lf 1515687) (lf 1515687)) (node (lf 14832853203) (lf 846754799297871884) (lf 14832853203) (lf 14832853203)) (lf 1153060609606975676)) (node (node (lf 10805829775) (lf 98967723868206) (lf 10805829775) (lf 10805829775)) (node (lf 106115557138589) (lf 806232303759261710) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345474257) (lf 8117288046444081840142) (lf 141302345474257) (lf 141302345474257)) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3244349) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 9371702679952213475356) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027664488512300269574) (lf 990888683031461936) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140203773485231) (lf 9445579730438756728864) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (node (lf 855780697969049742) (lf 864790096044884020) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1080978823360118984) (lf 5903651732698609958920) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16443416757)) (node (node (lf 1286173) (lf 86871619387416) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 1071931485487259656) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861148) (lf 846764694902669324) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17114718399)) (node (node (lf 53330676293657) (lf 123158187999296) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523358271) (lf 1112519959374577678) (lf 8523358271) (lf 8523358271)) (node (lf 1876195) (lf 7674692289463813898254) (lf 1876195) (lf 1876195)) (lf 3244303))) (node (node (node (lf 13355786375) (lf 3162443) (lf 13355786375) (lf 13355786375)) (node (lf 11342766217) (lf 8855446047466539712540) (lf 11342766217) (lf 11342766217)) (node (lf 1712329) (lf 1112510066856788028) (lf 1712329) (lf 1712329)) (node (lf 8657969201) (lf 7674692301558441803812) (lf 8657969201) (lf 8657969201))) (node (node (lf 10671562903) (lf 3539327) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607919) (lf 125357748748388) (lf 132504104607919) (lf 132504104607919)) (node (lf 6241820755) (lf 9445453616455050592264) (lf 6241820755) (lf 6241820755)) (lf 8389615675)) (node (node (lf 51131384602653) (lf 92369446043676) (lf 51131384602653) (lf 51131384602653)) (node (lf 4228341787) (lf 135800423710732) (lf 4228341787) (lf 4228341787)) (node (lf 9298154428528259072156) (lf 990888681219162124) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 116061638510497148659695712)) (node (node (lf 1008894837821505688) (lf 131956831289446) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325151) (lf 936847139119169562) (lf 17114325151) (lf 17114325151)) (node (lf 16040911015) (lf 6936696432321592819738) (lf 16040911015) (lf 16040911015)) (lf 3440927))) (node (node (node (lf 92919001325701) (lf 3244381) (lf 92919001325701) (lf 92919001325701)) (node (lf 163831125229602) (lf 7084360464600666636328) (lf 163831125229602) (lf 163831125229602)) (node (lf 1794187) (lf 990906275217506384) (lf 1794187) (lf 1794187)) (node (lf 2056437) (lf 8117459201921619902512) (lf 2056437) (lf 2056437))) (node (node (lf 31338296188937) (lf 14228217940) (lf 31338296188937) (lf 31338296188937)) (node (lf 1482805) (lf 9298239982621621616704) (lf 1482805) (lf 1482805)) (node (lf 6510272537) (lf 8781496930589865377800) (lf 6510272537) (lf 6510272537)) (lf 8658067573)) (node (node (lf 18144022454287) (lf 123156577386536) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860085) (lf 114357195898892) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321745) (lf 1153042459476590604) (lf 6510321745) (lf 6510321745)) (lf 141303956250849)) (node (node (lf 55528894275619) (lf 810742501127651352) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691421873) (lf 936847139521822752) (lf 106115691421873) (lf 106115691421873)) (node (lf 16174882985) (lf 9445525683944693301274) (lf 16174882985) (lf 16174882985)) (lf 3424553))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 155653) (lf 155653)) (node (lf 10773348927598900822020) (lf 963864888458526744) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197728441) (lf 1071955128343183392) (lf 141300197728441) (lf 141300197728441)) (node (lf 1117024664419893416) (lf 9445579727140221845530) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 900812294652502150) (lf 3514795) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12617883812) (lf 7084387486198430908456) (lf 12617883812) (lf 12617883812)) (node (lf 1810637) (lf 1153035865829670992) (lf 1810637) (lf 1810637)) (node (lf 2023651) (lf 9445669811227397324848) (lf 2023651) (lf 2023651))) (node (node (lf 828750302635278472) (lf 16107266160) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 134702859460773) (lf 12013461516) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967193) (lf 9445624753240890982408) (lf 8120967193) (lf 8120967193)) (lf 8389566525)) (node (node (lf 34636696870927) (lf 12081004596) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570810909) (lf 135804450734092) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010313249) (lf 6936669404126758780942) (lf 70925010313249) (lf 70925010313249)) (lf 9482770506747171700928))) (node (node (node (lf 1335431) (lf 3408183) (lf 1335431) (lf 1335431)) (node (lf 6912598055) (lf 9298239960631389061144) (lf 6912598055) (lf 6912598055)) (node (lf 811075) (lf 1071955128611618852) (lf 811075) (lf 811075)) (node (lf 13503521126143398363182) (lf 9445471644047699640352) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 9961593105864873598982) (lf 3285391) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 7449468943) (lf 9150539916047970631720) (lf 7449468943) (lf 7449468943)) (node (lf 1695887) (lf 1152996279987568648) (lf 1695887) (lf 1695887)) (node (lf 7852564565) (lf 9445669823322025230406) (lf 7852564565) (lf 7852564565))) (node (node (lf 10404368998033204142098) (lf 954855485616971816) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1564839) (lf 846775145363636232) (lf 1564839) (lf 1564839)) (node (lf 1794203) (lf 1152999578522468364) (lf 1794203) (lf 1794203)) (lf 14093889002893577470062)) (node (node (lf 12819095695) (lf 131953073193006) (lf 12819095695) (lf 12819095695)) (node (lf 139100905906333) (lf 891790796242968590) (lf 139100905906333) (lf 139100905906333)) (node (lf 6913040483) (lf 7674584203072756809742) (lf 6913040483) (lf 6913040483)) (lf 3227913))) (node (node (node (lf 1543577607) (lf 3375425) (lf 1543577607) (lf 1543577607)) (node (lf 31339370061833) (lf 1008900885000749084) (lf 31339370061833) (lf 31339370061833)) (node (lf 1035945575865450695) (lf 1153019922709741616) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8855513644349823500462) (lf 8117504229121800667168) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182836931263069306884) (lf 3219847) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1071961176664227982) (lf 864793394579767354) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6107586579) (lf 7674539163777948139528) (lf 6107586579) (lf 6107586579)) (lf 2040055)) (node (node (lf 1946378253) (lf 102264782405656) (lf 1946378253) (lf 1946378253)) (node (lf 12416622761) (lf 1153019920025387016) (lf 12416622761) (lf 12416622761)) (node (lf 123709890928845) (lf 1153009474127265804) (lf 123709890928845) (lf 123709890928845)) (lf 70927023841345)) (node (node (lf 10625756967207516225560) (lf 14362935382) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523341871) (lf 806232304564568090) (lf 8523341871) (lf 8523341871)) (node (lf 16443547813) (lf 8117459183229922230286) (lf 16443547813) (lf 16443547813)) (lf 3195157))) (node (node (node (lf 13356032135) (lf 3178833) (lf 13356032135) (lf 13356032135)) (node (lf 12416524453) (lf 837764099965665320) (lf 12416524453) (lf 12416524453)) (node (lf 745551) (lf 936857586157355078) (lf 745551) (lf 745551)) (node (lf 16175194289) (lf 9445624768634053771300) (lf 16175194289) (lf 16175194289))) (node (node (lf 14429642887) (lf 10201096216) (lf 14429642887) (lf 14429642887)) (node (lf 1080969475564880040) (lf 963886880033259604) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 134155184283858) (lf 8781388844198808289288) (lf 134155184283858) (lf 134155184283858)) (lf 16980599019)) (node (node (lf 103914654638235) (lf 13423050780) (lf 103914654638235) (lf 103914654638235)) (node (lf 138001394393243) (lf 96760446189580) (lf 138001394393243) (lf 138001394393243)) (node (lf 17114603679) (lf 990895278289027084) (lf 17114603679) (lf 17114603679)) (lf 141304359002337)) (node (node (lf 1335331) (lf 774704908015468568) (lf 1335331) (lf 1335331)) (node (lf 70922862567473) (lf 1112510064575086618) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504023753) (lf 9445453626350655242266) (lf 15504023753) (lf 15504023753)) (lf 3244321)))) (node (node (node (node (lf 286727) (lf 3457327) (lf 286727) (lf 286727)) (node (lf 8412526040113757855906) (lf 1116987275789402136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115288670369) (lf 792723697793630244) (lf 106115288670369) (lf 106115288670369)) (node (lf 137454927306978) (lf 9445624763136495632410) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 147336437276676) (lf 3424615) (lf 147336437276676) (lf 147336437276676)) (node (lf 4228259887) (lf 9371783751342576058408) (lf 4228259887) (lf 4228259887)) (node (lf 5436465167) (lf 1153042462899437660) (lf 5436465167) (lf 5436465167)) (node (lf 2056371) (lf 7674737350748855124028) (lf 2056371) (lf 2056371))) (node (node (lf 828750302635278472) (lf 711652313336627224) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1098979476296319140) (lf 98415417589768) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1794139) (lf 8781641045777941495816) (lf 1794139) (lf 1794139)) (lf 141304224768189)) (node (node (lf 88521357615255) (lf 14228488276) (lf 88521357615255) (lf 88521357615255)) (node (lf 11658900736126696718364) (lf 135805658841100) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 70925010214945) (lf 8781343811501069385742) (lf 70925010214945) (lf 70925010214945)) (lf 9482761497348356702400))) (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 11745419427) (lf 6641584557038233780252) (lf 11745419427) (lf 11745419427)) (node (lf 15369609349) (lf 1112497971423395888) (lf 15369609349) (lf 15369609349)) (node (lf 140203907735787) (lf 8117360113933724549152) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 927837191354310794) (lf 3359091) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 97318524477583) (lf 9150593959243499175976) (lf 97318524477583) (lf 97318524477583)) (node (lf 184724396580942) (lf 6493893499862860808200) (lf 184724396580942) (lf 184724396580942)) (node (lf 16712114389) (lf 8781641085360360095824) (lf 16712114389) (lf 16712114389))) (node (node (lf 102815008792731) (lf 1008911878976176192) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023591) (lf 936847137911209992) (lf 2023591) (lf 2023591)) (node (lf 68725987057755) (lf 846761396367736844) (lf 68725987057755) (lf 68725987057755)) (lf 14093884496544902529086)) (node (node (lf 35736342749213) (lf 13423247412) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401632412) (lf 936826793187762190) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15369789603) (lf 6936768483318561112078) (lf 15369789603) (lf 15369789603)) (lf 3195149))) (node (node (node (lf 2617368583) (lf 3522881) (lf 2617368583) (lf 2617368583)) (node (lf 10920724719606218145800) (lf 8855220867485170778140) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1035945575865442438) (lf 891816088298897468) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1974385) (lf 9445723845626832846880) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645553131524) (lf 3441021) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1369129474381430824) (lf 109964049088576) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14295916691) (lf 6051252706886319079432) (lf 14295916691) (lf 14295916691)) (lf 2039929)) (node (node (lf 51129237069837) (lf 123155503644696) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526425) (lf 78073311641612) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 936838887815544844) (lf 139103322218653) (lf 139103322218653)) (lf 70926889590881)) (node (node (lf 123705863954589) (lf 16107765872) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575583) (lf 806241100657721370) (lf 12953575583) (lf 12953575583)) (node (lf 13208400242012121219142) (lf 8781587005880947834894) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3326229))) (node (node (node (lf 22541666164741) (lf 3342673) (lf 22541666164741) (lf 22541666164741)) (node (lf 11879653513) (lf 1135001675372658728) (lf 11879653513) (lf 11879653513)) (node (lf 1794253) (lf 990900777659367494) (lf 1794253) (lf 1794253)) (node (lf 17248952529) (lf 8781641061171104284708) (lf 17248952529) (lf 17248952529))) (node (node (lf 204823) (lf 1409091) (lf 204823) (lf 204823)) (node (lf 483379) (lf 1026943871886327904) (lf 483379) (lf 483379)) (node (lf 14430134471) (lf 7674638242969750470664) (lf 14430134471) (lf 14430134471)) (lf 17114816699)) (node (node (lf 103364831715482) (lf 138548935098396) (lf 103364831715482) (lf 103364831715482)) (node (lf 1126003273486450842) (lf 103366105989132) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1144037465285902542) (lf 990900775847247884) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 141304358904001)) (node (node (lf 811043) (lf 8264843990133075312664) (lf 811043) (lf 811043)) (node (lf 70922862534689) (lf 806234503990509600) (lf 70922862534689) (lf 70922862534689)) (node (lf 16175128745) (lf 8117306067439661121562) (lf 16175128745) (lf 16175128745)) (lf 3195173)))) (node (node (node (node (lf 548899) (lf 3309873) (lf 548899) (lf 548899)) (node (lf 8412526040113757855876) (lf 7084387477402337886232) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7121298999747529801888) (lf 846775147242684452) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 24428642416) (lf 8781641055673546145818) (lf 24428642416) (lf 24428642416))) (node (node (lf 1171471) (lf 3195245) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 9150449844055423057960) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027448519) (lf 720650709317550088) (lf 14027448519) (lf 14027448519)) (node (lf 9224480056518695862450) (lf 8117504244514963456060) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50029859676187) (lf 1134992877333479452) (lf 50029859676187) (lf 50029859676187)) (node (lf 93696104730989123072213014) (lf 806229004821676040) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6107586587) (lf 720654007852449804) (lf 6107586587) (lf 6107586587)) (lf 141304224522429)) (node (node (lf 88521357582479) (lf 16644407416) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399599773) (lf 140754065293324) (lf 103916399599773) (lf 103916399599773)) (node (lf 17248821457) (lf 6936696425724523053070) (lf 17248821457) (lf 17248821457)) (lf 3260675))) (node (node (node (lf 106501) (lf 3522875) (lf 106501) (lf 106501)) (node (lf 8486285992611741450374) (lf 8855193845887406506012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125358554284164) (lf 1112503468981616688) (lf 125358554284164) (lf 125358554284164)) (node (lf 140203907735727) (lf 7674692299359418548256) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 221203) (lf 3506547) (lf 221203) (lf 221203)) (node (lf 131403519221903) (lf 9372080988917983051816) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353737) (lf 8117206978352254140424) (lf 132506252353737) (lf 132506252353737)) (lf 16980549813)) (node (node (lf 8043618172539944263818) (lf 1080987063388209219) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825639465) (lf 990890333439754248) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057693) (lf 1071941381091704844) (lf 68725987057693) (lf 68725987057693)) (lf 141304358887615)) (node (node (lf 53330676293663) (lf 131953878499386) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592315) (lf 990890333842407438) (lf 4362592315) (lf 4362592315)) (node (lf 6778806309) (lf 8781442890692871716878) (lf 6778806309) (lf 6778806309)) (lf 3326221))) (node (node (node (lf 9597689991) (lf 3227975) (lf 9597689991) (lf 9597689991)) (node (lf 11342766245) (lf 9298023790048298139676) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 936852084572684348) (lf 14027399367) (lf 14027399367)) (node (lf 70926084202577) (lf 8117360116132747804708) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 2080563219) (lf 3408255) (lf 2080563219) (lf 2080563219)) (node (lf 1369155863667154984) (lf 1135012670757371968) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1744981) (lf 7674566185375712411656) (lf 1744981) (lf 1744981)) (lf 1153058410315284664)) (node (node (lf 6241394717) (lf 138548666662936) (lf 6241394717) (lf 6241394717)) (node (lf 9150449853405299277976) (lf 87964353036300) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8265136760400524181660) (lf 846773490995822604) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926889394241)) (node (node (lf 123705863938201) (lf 136354475212896) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325179) (lf 891811142845382682) (lf 17114325179) (lf 17114325179)) (node (lf 16040911075) (lf 9445804900524521013262) (lf 16040911075) (lf 16040911075)) (lf 3293467))) (node (node (node (lf 9740061028098481635332) (lf 3490139) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 19998818338) (lf 7084333443002902364200) (lf 19998818338) (lf 19998818338)) (node (lf 1925327) (lf 1153030364848906310) (lf 1925327) (lf 1925327)) (node (lf 1153054011731607728) (lf 8117414165925346115632) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 3825475609) (lf 12886040640) (lf 3825475609) (lf 3825475609)) (node (lf 1532083) (lf 1080973873409556526) (lf 1532083) (lf 1532083)) (node (lf 8120885333) (lf 7305757404690416893960) (lf 8120885333) (lf 8120885333)) (lf 8658067579)) (node (node (lf 120958896832669) (lf 11544100904) (lf 120958896832669) (lf 120958896832669)) (node (lf 35738222026781) (lf 135802974158860) (lf 35738222026781) (lf 35738222026781)) (node (lf 1144037465017401502) (lf 1071971067906097164) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 141304224686305)) (node (node (lf 1351717) (lf 6641584554839210524696) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288176160) (lf 891800695136108576) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16175112361) (lf 7674638252865355120666) (lf 16175112361) (lf 16175112361)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 2751782919) (lf 8265096191712208519192) (lf 2751782919) (lf 2751782919)) (node (lf 9445602264933327044768) (lf 936838890433151012) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 62129856897071) (lf 7305649331493499338784) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1215997190170861574) (lf 3342701) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 3154436111) (lf 1117002670025932840) (lf 3154436111) (lf 3154436111)) (node (lf 1695943) (lf 891787497707765768) (lf 1695943) (lf 1695943)) (node (lf 8121131061) (lf 9445723861019995635772) (lf 8121131061) (lf 8121131061))) (node (node (lf 50029859659795) (lf 1008893187278503966) (lf 50029859659795) (lf 50029859659795)) (node (lf 1515671) (lf 738665113665699848) (lf 1515671) (lf 1515671)) (node (lf 16846135515) (lf 891790796242665484) (lf 16846135515) (lf 16846135515)) (lf 1153060609606779068)) (node (node (lf 12819112095) (lf 102266258800686) (lf 12819112095) (lf 12819112095)) (node (lf 106115557073053) (lf 720654013691068430) (lf 106115557073053) (lf 106115557073053)) (node (lf 123709890896033) (lf 8781370833098833657870) (lf 123709890896033) (lf 123709890896033)) (lf 3547567))) (node (node (node (lf 1122437) (lf 3277117) (lf 1122437) (lf 1122437)) (node (lf 26940786663433) (lf 810742501396086812) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027736546106338197510) (lf 1112510066051481648) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140203773452463) (lf 7674737335355692335136) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161240211) (lf 3408249) (lf 14161240211) (lf 14161240211)) (node (lf 1071961176731410598) (lf 109963243782196) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1080987069898670284) (lf 6051225685288554807304) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 991351)) (node (node (lf 2214830107) (lf 92369177608216) (lf 2214830107) (lf 2214830107)) (node (lf 4362543129) (lf 1071955126732570632) (lf 4362543129) (lf 4362543129)) (node (lf 12839492372788973043740) (lf 891800691847462924) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445881521099734106302)) (node (node (lf 10625612834976808796184) (lf 131954281152576) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228341807) (lf 1152999578522771470) (lf 4228341807) (lf 4228341807)) (node (lf 15369789605) (lf 8117414147233648443406) (lf 15369789605) (lf 15369789605)) (lf 3260687))) (node (node (node (lf 10134610055) (lf 3195211) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222821) (lf 9298167905236374257692) (lf 101716705222821) (lf 101716705222821)) (node (lf 14027399305) (lf 1071960077420576828) (lf 14027399305) (lf 14027399305)) (node (lf 7583965233) (lf 9445579732637779984420) (lf 7583965233) (lf 7583965233))) (node (node (lf 10268893319) (lf 3309953) (lf 10268893319) (lf 10268893319)) (node (lf 132503030833321) (lf 131954818515056) (lf 132503030833321) (lf 132503030833321)) (node (lf 7852499029) (lf 6493992579054663139336) (lf 7852499029) (lf 7852499029)) (lf 8523833435)) (node (node (lf 4093878285) (lf 11544002588) (lf 4093878285) (lf 4093878285)) (node (lf 8254873627) (lf 90163376324620) (lf 8254873627) (lf 8254873627)) (node (lf 9298167940976408625308) (lf 1071953475719790604) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 116061638510497148122693696)) (node (node (lf 8265006124671624773784) (lf 138553901154406) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1581121) (lf 936833392875012122) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 7305631313796454940698) (lf 15503777959) (lf 15503777959)) (lf 3490079))) (node (node (node (lf 756688309476966532) (lf 3277149) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103915728511141) (lf 8264952085320225423400) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925259) (lf 1112510068198965328) (lf 1925259) (lf 1925259)) (node (lf 2007267) (lf 8781541988576371720240) (lf 2007267) (lf 2007267))) (node (node (lf 2214797321) (lf 14362435670) (lf 2214797321) (lf 2214797321)) (node (lf 3825639461) (lf 1035951073020133472) (lf 3825639461) (lf 3825639461)) (node (lf 8120885273) (lf 9445579717244617195528) (lf 8120885273) (lf 8120885273)) (lf 8658067549)) (node (node (lf 34636831121435) (lf 131952670539816) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570860061) (lf 135803645329420) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838173) (lf 1153052355081388044) (lf 8657838173) (lf 8657838173)) (lf 141303956250817)) (node (node (lf 55528894308389) (lf 837764098891923480) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691323553) (lf 936836691409895456) (lf 106115691323553) (lf 106115691323553)) (node (lf 1117024664420122824) (lf 7305757414586021543962) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3457321))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 286725) (lf 286725)) (node (lf 10773348927599102173188) (lf 1008900884732313624) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 106115557105825) (lf 1071944680231256096) (lf 106115557105825) (lf 106115557105825)) (node (lf 1117024664285675688) (lf 7674737332057157451802) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 900812294652502148) (lf 3391845) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 103365905588388) (lf 8264979106917989695528) (lf 103365905588388) (lf 103365905588388)) (node (lf 1695823) (lf 1153035862407045200) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 8781641067768174051376) (lf 2023635) (lf 2023635))) (node (node (lf 87971199107208) (lf 16644137080) (lf 87971199107208) (lf 87971199107208)) (node (lf 846777897163571364) (lf 98415821119502) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1549291054145634328) (lf 8117504215927661133832) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8389369917)) (node (node (lf 10551816850933027127318) (lf 12483657786) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 11658630518499585720348) (lf 130849266098188) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 8657838161) (lf 7305604285601620901902) (lf 8657838161) (lf 8657838161)) (lf 9482770506747171569856))) (node (node (node (lf 1335435) (lf 3424567) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 9372026936926361485336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295867593) (lf 1153019921904435236) (lf 14295867593) (lf 14295867593)) (node (lf 13503584177088541343790) (lf 6936768493214165762080) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 783713206178758790) (lf 3309935) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026049777679) (lf 9371900844932887904296) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040714383) (lf 5682236760618164142088) (lf 16040714383) (lf 16040714383)) (node (lf 7852564533) (lf 8781641079862801956934) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404369013426501156891) (lf 1134999473396146216) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564823) (lf 891811141637423112) (lf 1564823) (lf 1564823)) (node (lf 14698569883) (lf 720660604922314764) (lf 14698569883) (lf 14698569883)) (lf 115457138711704186634747966)) (node (node (lf 7010483411371519295630) (lf 136351119769646) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7084401006900703232156) (lf 891811142040076302) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6778806307) (lf 8117306060842591354894) (lf 6778806307) (lf 6778806307)) (lf 3260681))) (node (node (node (lf 2617319431) (lf 3408193) (lf 2617319431) (lf 2617319431)) (node (lf 10920724719606218145828) (lf 1080958479038808092) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 963883583378350214) (lf 1153018270221000752) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 9372026984762365821102) (lf 8781587015776552484896) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10182981046451145162756) (lf 3375485) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1450033) (lf 109963646435386) (lf 1450033) (lf 1450033)) (node (lf 102157552558725185994768402) (lf 8117261021547782684680) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2089207)) (node (node (lf 4093878299) (lf 105563317338136) (lf 4093878299) (lf 4093878299)) (node (lf 12416622745) (lf 1152996279988445192) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218709) (lf 792723697592205324) (lf 139103322218709) (lf 139103322218709)) (lf 70927023808609)) (node (node (lf 10625756967207516209176) (lf 15034024032) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341855) (lf 720660610760835098) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 8781541969884674048014) (lf 1892455) (lf 1892455)) (lf 3227925))) (node (node (node (lf 7305658333200028598407) (lf 3211601) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342749833) (lf 864785697729937448) (lf 11342749833) (lf 11342749833)) (node (lf 745539) (lf 936857582130823238) (lf 745539) (lf 745539)) (node (lf 141303419363537) (lf 8117504231320823922724) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1253401) (lf 10470121500) (lf 1253401) (lf 1253401)) (node (lf 1080969475564863656) (lf 1008922876307046484) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1761367) (lf 9445471630853560107016) (lf 1761367) (lf 1761367)) (lf 16980599003)) (node (node (lf 121506840682651) (lf 116558702215196) (lf 121506840682651) (lf 121506840682651)) (node (lf 855787295844221082) (lf 98418102239244) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17114554583) (lf 1071960072789655564) (lf 17114554583) (lf 17114554583)) (lf 141304359002305)) (node (node (lf 303139) (lf 6862891440528599253016) (lf 303139) (lf 303139)) (node (lf 70922862567457) (lf 1071955127940530202) (lf 70922862567457) (lf 70922862567457)) (node (lf 15504023721) (lf 6493992588950267789338) (lf 15504023721) (lf 15504023721)) (lf 3277089)))) (node (node (node (node (lf 548871) (lf 3178801) (lf 548871) (lf 548871)) (node (lf 8412490009117514285188) (lf 1135001674298916888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197695665) (lf 806241101328810020) (lf 141300197695665) (lf 141300197695665)) (node (lf 8389533797) (lf 8117504225823265783834) (lf 8389533797) (lf 8389533797))) (node (node (lf 17985282052) (lf 3457383) (lf 17985282052) (lf 17985282052)) (node (lf 3288719375) (lf 900825489865179176) (lf 3288719375) (lf 3288719375)) (node (lf 7449731143) (lf 1153052358504087662) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 8117459208518689669180) (lf 1859795) (lf 1859795))) (node (node (lf 101165808427144) (lf 1134990678310223896) (lf 101165808427144) (lf 101165808427144)) (node (lf 1098981675319574692) (lf 74774776741896) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241869907) (lf 9445723832432693313544) (lf 6241869907) (lf 6241869907)) (lf 139105067049149)) (node (node (lf 88521357615247) (lf 15033794656) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187757) (lf 140746078707724) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101305041) (lf 9445426598155821203470) (lf 15101305041) (lf 15101305041)) (lf 3162371))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 6862945485923151052828) (lf 15503515811) (lf 15503515811)) (node (lf 125358554317000) (lf 936845484885434416) (lf 125358554317000) (lf 125358554317000)) (node (lf 132507192090799) (lf 8781442900588476366880) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7600842271574514024582) (lf 3391859) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403519221927) (lf 9298167911833444024360) (lf 131403519221927) (lf 131403519221927)) (node (lf 184725470322766) (lf 6936615357632695353352) (lf 184725470322766) (lf 184725470322766)) (node (lf 16712114357) (lf 9445723872015111913552) (lf 16712114357) (lf 16712114357))) (node (node (lf 102814874558611) (lf 1080969471201927232) (lf 102814874558611) (lf 102814874558611)) (node (lf 2023575) (lf 936823497270362120) (lf 2023575) (lf 2023575)) (node (lf 53332555816989) (lf 891797393312530444) (lf 53332555816989) (lf 53332555816989)) (lf 141304358985967)) (node (node (lf 53328528793629) (lf 123157382692916) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298010295745849426076) (lf 936847138313863182) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504007331) (lf 7305703364793423233038) (lf 15504007331) (lf 15504007331)) (lf 3244301))) (node (node (node (lf 4764852231) (lf 3547567) (lf 4764852231) (lf 4764852231)) (node (lf 10920724719606218129416) (lf 9297942725255005323292) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399367) (lf 1112497972228702268) (lf 14027399367) (lf 14027399367)) (node (lf 8657969263) (lf 9445804910420125663264) (lf 8657969263) (lf 8657969263))) (node (node (lf 10182981059645553180676) (lf 3539325) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 11216124835161333678120) (lf 1008911881190768704) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14430134419) (lf 6493974564656153624584) (lf 14430134419) (lf 14430134419)) (lf 13872528070710259515448)) (node (node (lf 51131384569883) (lf 125354526933016) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711688377) (lf 135799215603724) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 990882084149297164) (lf 139103053717661) (lf 139103053717661)) (lf 70926889590849)) (node (node (lf 106113677910169) (lf 16644636792) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114341567) (lf 1112485875318915098) (lf 17114341567) (lf 17114341567)) (node (lf 13208400242012121219110) (lf 9445669792535699652622) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3162395))) (node (node (node (lf 9740061028098481635332) (lf 3277139) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12416524425) (lf 1144008874627416104) (lf 12416524425) (lf 12416524425)) (node (lf 1925325) (lf 1071965574978715718) (lf 1925325) (lf 1925325)) (node (lf 17248952497) (lf 9445804912619148918820) (lf 17248952497) (lf 17248952497))) (node (node (lf 18143619768329) (lf 11678081070) (lf 18143619768329) (lf 18143619768329)) (node (lf 417827) (lf 1080987067414872160) (lf 417827) (lf 417827)) (node (lf 14430036119) (lf 8117360100739585015816) (lf 14430036119) (lf 14430036119)) (lf 16846250171)) (node (node (lf 120957017759898) (lf 11544018974) (lf 120957017759898) (lf 120957017759898)) (node (lf 1126004372998078618) (lf 108856349188108) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008926177661403294) (lf 1071965570347876364) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 141304358772929)) (node (node (lf 11208532131) (lf 8855139800492854706200) (lf 11208532131) (lf 11208532131)) (node (lf 70922862469153) (lf 806241101060374560) (lf 70922862469153) (lf 70922862469153)) (node (lf 16711999657) (lf 8781388854094412939290) (lf 16711999657) (lf 16711999657)) (lf 3227941)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326257) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 1008916277895102488) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 891811143516471332) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 24428642404) (lf 9445723842328297963546) (lf 24428642404) (lf 24428642404))) (node (node (lf 25840603750407) (lf 3244397) (lf 25840603750407) (lf 25840603750407)) (node (lf 34637904994319) (lf 9298023796645367906344) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712335) (lf 738665108095467528) (lf 1712335) (lf 1712335)) (node (lf 2007157) (lf 8781587031169715273788) (lf 2007157) (lf 2007157))) (node (node (lf 32437539397651) (lf 1144000075715338268) (lf 32437539397651) (lf 32437539397651)) (node (lf 1515699) (lf 806232303356608520) (lf 1515699) (lf 1515699)) (node (lf 12765696388745191374874) (lf 738668406630367244) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 139104664395965)) (node (node (lf 10805829783) (lf 16912842876) (lf 10805829783) (lf 10805829783)) (node (lf 139100906021037) (lf 806229005224329230) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101206689) (lf 7305631307199385174030) (lf 15101206689) (lf 15101206689)) (lf 3293443))) (node (node (node (lf 2483134469) (lf 3178813) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 9150341751067296202780) (lf 1384489) (lf 1384489)) (node (lf 125358554316932) (lf 990888681219186736) (lf 125358554316932) (lf 125358554316932)) (node (lf 140203773485287) (lf 8117414157129253093408) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 679955) (lf 3539315) (lf 679955) (lf 679955)) (node (lf 131403384938639) (lf 864786797510000686) (lf 131403384938639) (lf 131403384938639)) (node (lf 8855446076609906966728) (lf 8781289765007005958152) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16443547861)) (node (node (lf 8043618171440365453450) (lf 1135030260728823904) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3825639449) (lf 990866692798906376) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861204) (lf 738678302235164684) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17249067199)) (node (node (lf 35736342732825) (lf 138550948364346) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592303) (lf 1071955127135223822) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 9445525677347623534606) (lf 7852564517) (lf 7852564517)) (lf 3162383))) (node (node (node (lf 10134560903) (lf 3293511) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824393) (lf 1080973872201596956) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614601) (lf 1112503469786923068) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856716849) (lf 8781442902787499622436) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5838725143) (lf 3441023) (lf 5838725143) (lf 5838725143)) (node (lf 132503030849709) (lf 1144019870012129344) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241820755) (lf 8117288043145546956808) (lf 6241820755) (lf 6241820755)) (lf 8523849851)) (node (node (lf 33537319477261) (lf 139648178307096) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 98417028366348) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 891809487940616204) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926621089857)) (node (node (lf 123708011454621) (lf 138553498501216) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819226783) (lf 1112497969947000858) (lf 12819226783) (lf 12819226783)) (node (lf 15504007367) (lf 6051252716781923729434) (lf 15504007367) (lf 15504007367)) (lf 3326235))) (node (node (node (lf 1188972293469052932) (lf 3178845) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 19998916654) (lf 9297942731852075089960) (lf 19998916654) (lf 19998916654)) (node (lf 1695883) (lf 990906273405468723) (lf 1695883) (lf 1695883)) (node (lf 111830139851395718072385586) (lf 9445579739234849751088) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 270361) (lf 12885450816) (lf 270361) (lf 270361)) (node (lf 1466531) (lf 1008916279774150708) (lf 1466531) (lf 1466531)) (node (lf 5839167513) (lf 7674692286165279014920) (lf 5839167513) (lf 5839167513)) (lf 70926889607261)) (node (node (lf 1302559) (lf 98967321215016) (lf 1302559) (lf 1302559)) (node (lf 68723839311931) (lf 114354578415628) (lf 68723839311931) (lf 68723839311931)) (node (lf 1144034166482518174) (lf 1153035862406725644) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 141304224686273)) (node (node (lf 29139809902627) (lf 6862945483724127797272) (lf 29139809902627) (lf 29139809902627)) (node (lf 96718788228421268019740704) (lf 1112497970349654048) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16711983273) (lf 8117360110635189665818) (lf 16711983273) (lf 16711983273)) (lf 3375401)))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 1335429) (lf 1335429)) (node (lf 6912548903) (lf 8855446045267516456984) (lf 6912548903) (lf 6912548903)) (node (lf 9445602263833815416992) (lf 1112503468176310308) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 69826438291535) (lf 7674584212968361459744) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1216014782356905990) (lf 3162479) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7449468967) (lf 7896161319033439420456) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 936823494652559368) (lf 16040714439) (lf 16040714439)) (node (lf 8389566565) (lf 9445804925813288452156) (lf 8389566565) (lf 8389566565))) (node (node (lf 50031738740763) (lf 1080950779504255006) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564851) (lf 1112479277041090568) (lf 1564851) (lf 1564851)) (node (lf 14832853147) (lf 936826793187459084) (lf 14832853147) (lf 14832853147)) (lf 1139548161054572732)) (node (node (lf 105014032031887) (lf 105564793733166) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472877) (lf 806234502782550030) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345474209) (lf 9445453619753585475598) (lf 141302345474209) (lf 141302345474209)) (lf 3383707))) (node (node (node (lf 1351813) (lf 3309885) (lf 1351813) (lf 1351813)) (node (lf 31339370061861) (lf 837764099160358940) (lf 31339370061861) (lf 31339370061861)) (node (lf 12027736550504384708614) (lf 1071955129416925232) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407143362735) (lf 8117459193125526880288) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 945853788618670227) (lf 3424633) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1071953480082833550) (lf 1008905284121002036) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1080987069898670280) (lf 6493947543058389352456) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1040503)) (node (node (lf 18143888236557) (lf 11543969816) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705081) (lf 1071931486091722760) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441811996) (lf 936836688792256524) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 2105473)) (node (node (lf 10625756950164884652056) (lf 136352327729216) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228341791) (lf 1153019920428040206) (lf 4228341791) (lf 4228341791)) (node (lf 15369789605) (lf 8781496933888400261134) (lf 15369789605) (lf 15369789605)) (lf 3293455))) (node (node (node (lf 11208351879) (lf 3260747) (lf 11208351879) (lf 11208351879)) (node (lf 97318121808009) (lf 9298239962830412316700) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646729) (lf 1153024870713393212) (lf 1646729) (lf 1646729)) (node (lf 70926083956785) (lf 7674737337554715590692) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 14429659287) (lf 3342721) (lf 14429659287) (lf 14429659287)) (node (lf 864788446912544936) (lf 136352865026168) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 761941) (lf 7305649318299359805448) (lf 761941) (lf 761941)) (lf 8523833403)) (node (node (lf 6241361933) (lf 95667980976156) (lf 6241361933) (lf 6241361933)) (node (lf 94905178124558541550665754) (lf 98417296834572) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114603739) (lf 1153018270220419084) (lf 17114603739) (lf 17114603739)) (lf 116061638501487749844697152)) (node (node (lf 1008911880453079196) (lf 138554572243056) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35738356162593) (lf 1112503467505221658) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870067985174806694) (lf 7674566195271317061658) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522847))) (node (node (node (lf 900803497552822404) (lf 3293533) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103365905588388) (lf 9150395800859894513704) (lf 103365905588388) (lf 103365905588388)) (node (lf 1053962173398220938) (lf 1071971072536854608) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 2007251) (lf 9445624775231123537968) (lf 2007251) (lf 2007251))) (node (node (lf 3825410057) (lf 15033524320) (lf 3825410057) (lf 3825410057)) (node (lf 4094074917) (lf 1080987069293920352) (lf 4094074917) (lf 4094074917)) (node (lf 8120967253) (lf 7674737322161552801800) (lf 8120967253) (lf 8120967253)) (lf 8658067517)) (node (node (lf 18144022421519) (lf 136350717116456) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738221977629) (lf 120952453488652) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321697) (lf 5903651735997144842254) (lf 6510321697) (lf 6510321697)) (lf 141303956119745)) (node (node (lf 10773132748219717271556) (lf 864785696656195608) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 141300197744817) (lf 1112503467907874848) (lf 141300197744817) (lf 141300197744817)) (node (lf 1117024664420122792) (lf 7674692296060883664922) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3162411))))) (node (node (node (node (node (lf 548869) (lf 3326251) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 1026915283241828376) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728433) (lf 1153019921635999776) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040943843) (lf 8117459189826991996954) (lf 16040943843) (lf 16040943843))) (node (node (lf 1171595) (lf 3457381) (lf 1171595) (lf 1171595)) (node (lf 1433647) (lf 9150422822457658785832) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 1071977669606621276) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 9445723854422925869104) (lf 2023603) (lf 2023603))) (node (node (lf 101165808427158) (lf 16912572540) (lf 101165808427158) (lf 101165808427158)) (node (lf 9002857885867424759972) (lf 98418102820912) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900407449786155032) (lf 8781587002582412951560) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 114852675792889672658288700)) (node (node (lf 10551816850933027094542) (lf 12886310976) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 11658900736126696767516) (lf 130853897093132) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 6510223393) (lf 7674539167076483022862) (lf 6510223393) (lf 6510223393)) (lf 9482770506746634698944))) (node (node (node (lf 1335443) (lf 3473719) (lf 1335443) (lf 1335443)) (node (lf 11745435815) (lf 774706007795548188) (lf 11745435815) (lf 11745435815)) (node (lf 15369674953) (lf 846775148047990832) (lf 15369674953) (lf 15369674953)) (node (lf 13503584176538181550126) (lf 7305703374689027883040) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 927828394254614662) (lf 3342703) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 61027123585039) (lf 8265105207707556298792) (lf 61027123585039) (lf 61027123585039)) (node (lf 1712209) (lf 5903597689503081414664) (lf 1712209) (lf 1712209)) (node (lf 16980582645) (lf 9445723866517553774662) (lf 16980582645) (lf 16980582645))) (node (node (lf 10404369013426366930962) (lf 98967590363188) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 2023615) (lf 1112497968739041288) (lf 2023615) (lf 2023615)) (node (lf 16846119067) (lf 738675003700232204) (lf 16846119067) (lf 16846119067)) (lf 14093889002893577470014)) (node (node (lf 1318945) (lf 138550143057966) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697964) (lf 891790799531458574) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504023779) (lf 8781388847497343172622) (lf 15504023779) (lf 15504023779)) (lf 3326217))) (node (node (node (lf 4764803079) (lf 3440961) (lf 4764803079) (lf 4764803079)) (node (lf 10920688686960707141640) (lf 1135001674567352348) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1035941177416278150) (lf 1153057306105086000) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9372026984762097385646) (lf 9445669802431304302624) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10182981059645553180690) (lf 3391869) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 35737416622121) (lf 1080966176693944378) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430150867) (lf 8781343808202534502408) (lf 14430150867) (lf 14430150867)) (lf 2023655)) (node (node (lf 6241361947) (lf 13423018008) (lf 6241361947) (lf 6241361947)) (node (lf 16711622837) (lf 78068748238860) (lf 16711622837) (lf 16711622837)) (node (lf 123709890928797) (lf 846766893925957644) (lf 123709890928797) (lf 123709890928797)) (lf 70927023808577)) (node (node (lf 88521357631641) (lf 15302459492) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575611) (lf 1112477079225761818) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365639) (lf 9445624756539425865742) (lf 61029808365639) (lf 61029808365639)) (lf 3277077))) (node (node (node (lf 1122313) (lf 3244369) (lf 1122313) (lf 1122313)) (node (lf 101716705222793) (lf 109962706878504) (lf 101716705222793) (lf 101716705222793)) (node (lf 181425459019842) (lf 1112503470458011718) (lf 181425459019842) (lf 181425459019842)) (node (lf 141303419363505) (lf 8781587017975575740452) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2214797335) (lf 10604339230) (lf 2214797335) (lf 2214797335)) (node (lf 1466419) (lf 1117009267364134996) (lf 1466419) (lf 1466419)) (node (lf 5839151175) (lf 6936768480020026228744) (lf 5839151175) (lf 5839151175)) (lf 16980598971)) (node (node (lf 121508719730843) (lf 123155772080156) (lf 121508719730843) (lf 121508719730843)) (node (lf 1126004373065261234) (lf 96765009592332) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14698602655) (lf 1153024867290284044) (lf 14698602655) (lf 14698602655)) (lf 141304358969585)) (node (node (lf 6644080675) (lf 900805697581842456) (lf 6644080675) (lf 6644080675)) (node (lf 35737953509409) (lf 1112519960179884058) (lf 35737953509409) (lf 35737953509409)) (node (lf 16712081639) (lf 7305649328194964455450) (lf 16712081639) (lf 16712081639)) (lf 3293473)))) (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 7084360455804573614104) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197695649) (lf 792723702357032996) (lf 141300197695649) (lf 141300197695649)) (node (lf 200119438671972) (lf 8781587012478017601562) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 17985404941) (lf 3539303) (lf 17985404941) (lf 17985404941)) (node (lf 7449485359) (lf 7822284270745919422504) (lf 7449485359) (lf 7449485359)) (node (lf 5302181903) (lf 639585914816921608) (lf 5302181903) (lf 5302181903)) (node (lf 1859763) (lf 8781541995173441486908) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 94568469520412) (lf 1269787) (lf 1269787)) (node (lf 516153) (lf 135798812934152) (lf 516153) (lf 516153)) (node (lf 8255152219) (lf 9445804897225986129928) (lf 8255152219) (lf 8255152219)) (lf 141304224719069)) (node (node (lf 105014166282395) (lf 15302230116) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187741) (lf 140749501890572) (lf 106115557187741) (lf 106115557187741)) (node (lf 17248821469) (lf 6051252710184853962766) (lf 17248821469) (lf 17248821469)) (lf 3195139))) (node (node (node (lf 73733) (lf 3391803) (lf 73733) (lf 73733)) (node (lf 11745419399) (lf 7084306414808068325404) (lf 11745419399) (lf 11745419399)) (node (lf 116561924391044) (lf 936847140595564592) (lf 116561924391044) (lf 116561924391044)) (node (lf 132507192058031) (lf 9445525687243228184608) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (node (lf 105015240155279) (lf 9298275998224501112872) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513271053890756686) (lf 7305550239107557474312) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980549861) (lf 9445804936808404729936) (lf 16980549861) (lf 16980549861))) (node (node (lf 6862900449933387776138) (lf 1135012668542779456) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653869361316282518) (lf 1112503466297262088) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718605853) (lf 936833390257324044) (lf 68725718605853) (lf 68725718605853)) (lf 17249067259)) (node (node (lf 35736342749209) (lf 131953475846196) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808193998979228) (lf 936826795805245454) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1053968771944571042) (lf 7674638246268285353998) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3260685))) (node (node (node (lf 4764917767) (lf 3162439) (lf 4764917767) (lf 4764917767)) (node (lf 97318121824421) (lf 9297969746852769595420) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646791) (lf 936852081955274803) (lf 1646791) (lf 1646791)) (node (lf 7584211025) (lf 7305703376888051138596) (lf 7584211025) (lf 7584211025))) (node (node (lf 2080579607) (lf 3359103) (lf 2080579607) (lf 2080579607)) (node (lf 1369155862660497448) (lf 1035933478955040832) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14698569875) (lf 6936696422425988169736) (lf 14698569875) (lf 14698569875)) (lf 17249018101)) (node (node (lf 2214830093) (lf 131951596797976) (lf 2214830093) (lf 2214830093)) (node (lf 12416524441) (lf 98416625664012) (lf 12416524441) (lf 12416524441)) (node (lf 139103053652125) (lf 1071946878649925644) (lf 139103053652125) (lf 139103053652125)) (lf 70926889525345)) (node (node (lf 123705863954585) (lf 16913072252) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325103) (lf 846775146571595802) (lf 12819325103) (lf 12819325103)) (node (lf 13208400238163494748198) (lf 8781641049076476379150) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3195163))) (node (node (node (lf 1188963496369373188) (lf 3227993) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 6789194545579406164104) (lf 6641611585233067819048) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679499) (lf 1112519963132674118) (lf 1679499) (lf 1679499)) (node (lf 16174948529) (lf 7305757426680649449520) (lf 16174948529) (lf 16174948529))) (node (node (lf 1677910025) (lf 12080734260) (lf 1677910025) (lf 1677910025)) (node (lf 417811) (lf 1117015864433901664) (lf 417811) (lf 417811)) (node (lf 1108003719927611542) (lf 8781442887394336833544) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16846119099)) (node (node (lf 990895282853224602) (lf 95668115193886) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548349) (lf 108863664209932) (lf 1548349) (lf 1548349)) (node (lf 1144037465285902494) (lf 1153030364848504844) (lf 1144037465285902494) (lf 1144037465285902494)) (lf 141304224751857)) (node (node (lf 15235063971) (lf 9297861658262689251352) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288241712) (lf 891800691847618592) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16712081637) (lf 6936768489915630878746) (lf 16712081637) (lf 16712081637)) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 1106053) (lf 1106053)) (node (lf 2751782947) (lf 1080973871933161496) (lf 2751782947) (lf 2751782947)) (node (lf 9445602264933595545760) (lf 936838887815667748) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 200119438671972) (lf 9445804907121590779930) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 43432789794823) (lf 3260781) (lf 43432789794823) (lf 43432789794823)) (node (lf 61027123601455) (lf 9371810772940340330536) (lf 61027123601455) (lf 61027123601455)) (node (lf 16040730831) (lf 792708304429219848) (lf 16040730831) (lf 16040730831)) (node (lf 8389599349) (lf 9445669817824467091516) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738724379) (lf 810734803673841694) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564857) (lf 738665109102297096) (lf 1564857) (lf 1564857)) (node (lf 1810651) (lf 792711602964119564) (lf 1810651) (lf 1810651)) (lf 1153060609606975708)) (node (node (lf 105014166282383) (lf 17047060606) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021021) (lf 1112473779885522958) (lf 139100906021021) (lf 139100906021021)) (node (lf 17248821409) (lf 7674566188674247294990) (lf 17248821409) (lf 17248821409)) (lf 3318163))) (node (node (node (lf 303109) (lf 3195197) (lf 303109) (lf 303109)) (node (lf 26940786663461) (lf 9297915703657241051164) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 990890336124108848) (lf 1630279) (lf 1630279)) (node (lf 131407411994799) (lf 8781496943784004911136) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1812127763) (lf 3252619) (lf 1812127763) (lf 1812127763)) (node (lf 131404458745999) (lf 837768498280611892) (lf 131404458745999) (lf 131404458745999)) (node (lf 1008921229322191048) (lf 9445372551661757775880) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16443547829)) (node (node (lf 8043618172539877081226) (lf 85772107743256) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639541) (lf 1112510063367127048) (lf 8120639541) (lf 8120639541)) (node (lf 12839366271999406669852) (lf 792721498568917004) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17114816751)) (node (node (lf 53330676293661) (lf 13423345728) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592287) (lf 1071934784626606094) (lf 4362592287) (lf 4362592287)) (node (lf 1603345245797105700) (lf 7305757407988951777294) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3211535))) (node (node (node (lf 11208302727) (lf 3342663) (lf 11208302727) (lf 11208302727)) (node (lf 11879653543) (lf 8855392004271011168284) (lf 11879653543) (lf 11879653543)) (node (lf 13490512009) (lf 990895284127760444) (lf 13490512009) (lf 13490512009)) (node (lf 8657969233) (lf 7305757420083579682852) (lf 8657969233) (lf 8657969233))) (node (node (lf 10268893331) (lf 3473791) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849705) (lf 123158725492832) (lf 132503030849705) (lf 132503030849705)) (node (lf 696403) (lf 8781370829800298774536) (lf 696403) (lf 696403)) (lf 8389615707)) (node (node (lf 51129505521677) (lf 86871887822876) (lf 51129505521677) (lf 51129505521677)) (node (lf 4094124059) (lf 87968916439052) (lf 4094124059) (lf 4094124059)) (node (lf 9298167940976811278492) (lf 936845484885409804) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70926620958785)) (node (node (lf 123708011454617) (lf 139653010145376) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325167) (lf 936833390257528858) (lf 17114325167) (lf 17114325167)) (node (lf 16040911047) (lf 6493974574551758274586) (lf 16040911047) (lf 16040911047)) (lf 3359007))) (node (node (node (lf 92919001325703) (lf 3195229) (lf 92919001325703) (lf 92919001325703)) (node (lf 19998916642) (lf 6862999535715749363752) (lf 19998916642) (lf 19998916642)) (node (lf 1925339) (lf 990906279244038224) (lf 1925339) (lf 1925339)) (node (lf 2023669) (lf 7674737344151785357360) (lf 2023669) (lf 2023669))) (node (node (lf 204809) (lf 1638539) (lf 204809) (lf 204809)) (node (lf 1466515) (lf 1080973873812209716) (lf 1466515) (lf 1466515)) (node (lf 8120967255) (lf 8117414143935113560072) (lf 8120967255) (lf 8120967255)) (lf 8389615709)) (node (node (lf 18144022454295) (lf 13423149096) (lf 18144022454295) (lf 18144022454295)) (node (lf 33539064504349) (lf 114361222430732) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 1071977664975962124) (lf 1843297) (lf 1843297)) (lf 141304224555201)) (node (node (lf 55528088969251) (lf 900812294651707416) (lf 55528088969251) (lf 55528088969251)) (node (lf 96718788228420168508112928) (lf 936836688792412192) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16712081609) (lf 8781442897289941483546) (lf 16712081609) (lf 16712081609)) (lf 3408169)))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 1138823) (lf 1138823)) (node (lf 3154436131) (lf 9298167903037351002136) (lf 3154436131) (lf 3154436131)) (node (lf 581699) (lf 990882084149420068) (lf 581699) (lf 581699)) (node (lf 13503584177088541540430) (lf 8117306070738196004896) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1216014783430647814) (lf 3211631) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4228243471) (lf 8265096200508301541416) (lf 4228243471) (lf 4228243471)) (node (lf 13893165199) (lf 990866690986311688) (lf 13893165199) (lf 13893165199)) (node (lf 8389566549) (lf 8117504250012521594950) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738707987) (lf 1134993976845107230) (lf 50031738707987) (lf 50031738707987)) (node (lf 1466535) (lf 806241099449761800) (lf 1466535) (lf 1466535)) (node (lf 1794259) (lf 990869989521211404) (lf 1794259) (lf 1794259)) (lf 1153060609204125884)) (node (node (lf 10671579279) (lf 13423198254) (lf 10671579279) (lf 10671579279)) (node (lf 139101174472861) (lf 806241099852414990) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345375905) (lf 6493992582353198022670) (lf 141302345375905) (lf 141302345375905)) (lf 3178761))) (node (node (node (lf 1105927) (lf 3326269) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 864785696924631068) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821735768159698950) (lf 1112519961656279088) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773255855) (lf 8781541979780278698016) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5704687635) (lf 3449251) (lf 5704687635) (lf 5704687635)) (node (lf 1071961176731410574) (lf 1116991675178090548) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1080987069898653896) (lf 6936669400828223897608) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 974951)) (node (node (lf 33537319477275) (lf 95667712540696) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825541145) (lf 1112519958971924488) (lf 3825541145) (lf 3825541145)) (node (lf 123709890978005) (lf 990879885126008844) (lf 123709890978005) (lf 123709890978005)) (lf 70927023841401)) (node (node (lf 87046201075363972919820312) (lf 138551351017536) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8523341883) (lf 1152999578523328526) (lf 8523341883) (lf 8523341883)) (node (lf 2007269) (lf 9445579720543152078862) (lf 2007269) (lf 2007269)) (lf 3326223))) (node (node (node (lf 13355835527) (lf 3293515) (lf 13355835527) (lf 13355835527)) (node (lf 11879653541) (lf 783720904437121064) (lf 11879653541) (lf 11879653541)) (node (lf 14027399305) (lf 1153057306910392380) (lf 14027399305) (lf 14027399305)) (node (lf 17248952559) (lf 8117459195324550135844) (lf 17248952559) (lf 17248952559))) (node (node (lf 14429642899) (lf 1138755) (lf 14429642899) (lf 14429642899)) (node (lf 8855301943827497320616) (lf 138551888281724) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832804051) (lf 7674584199774221926408) (lf 14832804051) (lf 14832804051)) (lf 8255135803)) (node (node (lf 6241624093) (lf 98966515908636) (lf 6241624093) (lf 6241624093)) (node (lf 105016045559963) (lf 90167939727372) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114603735) (lf 891816085010481164) (lf 17114603735) (lf 17114603735)) (lf 141304359002361)) (node (node (lf 1008911880453079192) (lf 139654083887216) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862583841) (lf 990876586591281178) (lf 70922862583841) (lf 70922862583841)) (node (lf 16175128805) (lf 8117288053041151606810) (lf 16175128805) (lf 16175128805)) (lf 3178785))) (node (node (node (lf 900812293645844612) (lf 3342685) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11812577444) (lf 9297969753449839362088) (lf 11812577444) (lf 11812577444)) (node (lf 1712333) (lf 1112519963803762768) (lf 1712333) (lf 1712333)) (node (lf 2007219) (lf 8117504237917893689392) (lf 2007219) (lf 2007219))) (node (node (lf 88520954929289) (lf 15301959780) (lf 88520954929289) (lf 88520954929289)) (node (lf 93091568025198314593337380) (lf 1135030264822464608) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510256153) (lf 8117459179931387346952) (lf 6510256153) (lf 6510256153)) (lf 70926889361469)) (node (node (lf 34636831121423) (lf 138549740404776) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311925) (lf 120958292295692) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010313297) (lf 6051225688587089690638) (lf 70925010313297) (lf 70925010313297)) (lf 141303419248833)) (node (node (lf 10773348927599102173218) (lf 109962706747416) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 141300197744801) (lf 990890335050367008) (lf 141300197744801) (lf 141300197744801)) (node (lf 1080990369708572840) (lf 8117414153830718210074) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3195179))))))
set_option maxRecDepth 524288 in
private def p37779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24d40d9890d1e6e247a3bec35d0ac63d44479474d8efa158c00c89070e9a23be0d38f4f0b411df60e385891eaa24aa1e6c3511dd50e660448087079603840d2435d9eaa23ca0dac3cd0ed6106a00cc1b511fa0d7400c839911c100661ae81b5034e00621ccc087034e02240d888e70796069407084f911f500661a58019020d00962ab876c8033009400c801f08ea0374553435d836a069c47e88f31ea606e439188e106b7036408341b586b606d4479435b8efa0d740da81a711e23d841ad8f2511c90d6e20c835b11ca0e642a388ef018223e27b0c1a911c123c61ae81a711e23ae620d8325020d0d6e1ad88e491e30d740e3834d06962414470873f1212157c46fc4fb11f51df646f88e686bb06d41ae88f28edb022475c8d29071b055c6fa435d8efa1db439e88df034e02244738909120a1af41e286d50d2e163c39388cf11a6234446488c5105e0e340b7836511ca23c41bd82eb02220d721c6c36f0e0e23a41cd838d11ca23c40a08f5b85d60d7246fc1b5034e0224043856111be23ec47983cb0efa069448280d909f6238246fc1a7036a17a447947238112021c18d8317034917a604480870e4506d60da81c70e8617a42b189088bd3237c47341b58e7a237c2f481a70112239c2b189090d7a1b547ab83b90e4e238446781b506762344472884302de0dbc1f74f578112069c0438f3d81b20694796c317020d3ae609e81411ab1240e42188ed91a2233a46fc5e907b6069c044817502da06aa40fcf2d07dd1d3625988f68bd3163c0e387510e9a240c48285f711ed0d6e0b488f311c20d2c75c8215864a106a0eac7a911821f340e5c0b30245071e0ea88e7038e021c6da81cb11da0a8c744847b08ea158c32486450bd223da0e5c1d511ce071c0448df91aba021c1ea82b9065206940e585911eae23920eac0891bf2021c6da81791c5e06040c18c451aba31041ad85911d0e052c47281d303aa2384479833b07ea211c42188bf11a220944678313042a0a6c47682bd057218641eb872912110d6e46f80891bf2021c6da81791c5e05d46ae847908de11d47ad8f610ae223f440f88f106ae39d40b48e870066022c3d9884110c23d944768f3d09760d6a7b2c099023a119a1adc5791d05071e0438089038e0d6c47987238796106c18d81a486b73d6c0438db5038e38bc4728089188a37e423c84751eaa24242b583b901c206941e883d511e223b41ad835705461c8c73a88e9119e0e8446888ef10863ad20e3cf61038e3d927b4c1231ecf3b243d44f65988e23f447084f909fe23ec47c80e1098e13bc22788f69ec703847af4f619eb623927afc4c709dd3d76019808a9eb702246fc81431ab93d6642988b70f713d5e0a58e869e7b021c79e484b909621344664f55834e02240128019003e11d40438f530ad20f640d28aa711fa06e44704f5391ce06cc47e4f5191ce06bc470481b917e206a416c8d11059243649a81b912193d3e2a581ab91ca06ac4734f4d91e624143a389089e971abc38b4f4987ae190a76dc24506263b6c3fa4f4182be34c240fc3d31e811e6e3cd881e9e8f23cc3aa8902835706ac4794f458a8e05b2794c54b03aa02247944f4391a222e23fdc8a90ff53d0604482f30dd60db279fc847117b22fc45e430d85e20c3279ec63305790d9604482f306c93cee370871886830bc41a083089e73206445d4f3781b20f640d24f35828e3492799c1bd1e631eac797c8c30fc122ae3cd884a86cb0f1c1b2488d915222323cec79d115619d2796c8451033232440c48218f3a20841894f2b908e1fe645f87f89e530e7c0b74f278d6e0c2a792c08902d93c8e17986c50dd61a4a183c2f1060d0c2e178830a864705a438c42bf8dc21cea15ec2bd06460afa790c0d702113c7e50584fd14013c7606e81089e3707b411947c791461f1a78cc51d02611c7e0c7818b026a0bcc1b38681065d0c1617883048e371c7c33c871a9e2f28bc53c837715053c5617983649e271ac438e4aa9876a0fd446bc3131db6210a20ec6790d12138a086c41d1ba215e46e64105821a0c6c082441d8b0a15ec6e44419883a0c5c20c4809881a0ff419742a985520c4c40488bf10490d261a4834f03bd202e35e83c30e520aa446b88a910152a9e06c80d70ada11e40144a9d953a2aa455584f115452a7654e8aa709e62a7a54ec4f709fa2a72788c08701513c3e2ca85729e1b00d4785c08d1e130b3c783c7ab1186203a114c087014e02a403f807d01c20f541a782289e0b23043fe4f038f5e3c06451887a8f2f1e5c40247ef91021fba3ffc8c30ffd3bfe0268efd8532027a77dc09f1d8f3b1c3ff4ef9893212e277bc52308f93b0e01a8ec301193bd624b866109713bce38286149de308fc777c04700e13bb614782729dd71a9c3694ee980460074773c26b00fd3b9646488ac9dc723044274ee18ca2184276fc2ff1dbb0c4c40b8edb91a2208276cc0f103793b5e3fe88c10f513b56026809e9da7099403f4ed1892e12e2767c7a91d9b23043da4ecb81fe0cba764c8c10f993b1e46187b69d8b226444087b09d870804760c7ad0fdb22dc3f644bf893202a225ec4bd08d212fa75fc5310d3e1c1a323c4a10c8d08a63638229065d3af61e986eb06d13aee25280ac9d730d2c0e881069d6f1b1431d82698462177212bc26904ae0cba75ac33106e20fba759c5a30b99) (ReplayFast.packedGroup 6 0xd9a7f5c2d1101e3fa64618f8e9fcf0a1c1394fe59e9e35a27f1ce3b027e38127f0c35504e93f7e0078eec9fbb19ac2c984ba881f103c7ec8e31029e357a7ecc15b02a234ea207c40f1e9e357a207c0870e52103c1f08fd902ea3d3c6b486131126230c3f0880f03760b4414380fb1936014c25f4fd9881e0f8404384851f1e3f64461880f05a20a1c05680211e9e34b429181370c260d5444b83871fb7228c41d4fd9881e0f84309889711463f5e41d8fd386ae0e1a207c613081e34ea4f0c8410f651ca6245872913c236dc309889111821f342458fd31b2a06446c28145091606446c2817508c63dca7eac149011d3f4e0a883e11126230c3f089dd82ea27724f0c72903321ca40ba89e11c62067c6fd8613112223043e6813b1f97118c0e54fb980a63c427d2c65f0e5a19123f2c8a30fc927867d2872902ea067c7dc83e113c2021c2428cc10c26014c44980a911860a1c7e4c80f05a13f0e3fe88c110193ee639484850c2633447bf889100a623043fe8fb91e213ef646188769f4b1ca430981751122224c46088c30fc204a41f081511f3f03c40dd41298f9a05d42318f7f06ae02cc0944c73802e008c7cf49e18c260f8409f889311861f844eec58703811ca62458489090a118c7d287291b8a371c6db8fad0e62184c6e18897114621ec4ee8d950b2e15c42918d85029a15e429c49dd88c63f0a394c4891f4a121404387291d223a3c6268f910c263eb444b8e8d114621ec4f08e310b2e27724f0c4630b02054c29c4729810e12247d284851f7a3e6c3948d01164e340c2cb873113bb15c42b7851f014e276e02d84ee8e533f242448fa51f96021c2428ea918e61c6c30988930156277446182870c5e18cc40789db13c20b44167821d0ba20ee4394888b911622fc46a4fc99f7a165c7e44fd18ade3f3e28f8fcd8d9213ba7e4c489090a3f24398857108ee148c24286131f42224469688c10ffa3eea7e5c4851f923eb47d08d6e9f933e846b64fc7802e029a7decfbd0c26224c46188651f8b161c2584fc38b023ea27e0c8971e0214e27dfc5bb0c153ef62448fa5090a39043098e3f0e62224444988c111861ff44328fbd0ae215dc2584fbd890a122471f873108ee148c6ed8fbb9f72197c3224fb9850e3ede1ab82749f6b145c2b84fb39a02340c7d6c5170e623eb27d8c489090a390471f8f810e6238f47d7c5171f5b163c2b84fab8b1612c27d4c1590a713e9e35785fc9f37021c7cd4fa58c26224c4618fa390ca3e727d0c02d1ea53e7e1c582f9050208227cec58509613e6e02980a69f3305540474f97811e3e563d9884110d612c27c9c54b137d3e4674887311d1d3e3e44986129f1b00b40464f8b8d921b142ba4f8988d611a47c1c6c90d8a15aa7abc6630c8504362c384831eae122c253810d090615e47c18f5708de11a402f8f610b0a392a7c3c16903c13e0e2bc8f829f0b0be41074f839eae121c24185851d4d3df601680709eaf3d5c7be4f819ea234ea7bec5791ef93dfe0cc819f1bb53df624184870912122c2bb846b08d23a946e187310ae206642c38e3c83ab04f40ea892a8fa3228c3e84f7b8cce19127bcc08f1eef1ea47bac8c10f9a3dce1ab81249ecb1cc42b84f578912122c2bc8f651eae1cc47b6471180760202385c70b0e221a4a7b8c0591ed711442234f659eca017c7b54f6f83e609fa7b6c46d08d2197c2eb86409ed711a47924f6580be12242bc846f08d2120c2c38e491ec306640534f578906373a7aac23105753d4e7a1808c85bb09ec16e4f518e0a05847a7c613081f3b1404743ff87fe103c1974f4d88de3d1e17b82f500513d0e76286129e6f08fc0fe4f29820201f2792c5d7089e111a775c6f10c253ae61ab8984954f22044094935833215b2497c86b10fe12ac2318536925700cc0a7808a923f01fc03e834f020d244e0c98197065d244601d8430921b0874759490980660244483cec50c21241644088988ae700f4219456f8ae611c42b7463188e611dc2b6462b8c6218ac23e48fd85e20d1418448fb8cca12ea47cc16909c523ce460879f00dd23c60f28ec291df1ed446fc8c10f3d233e33584ba90c334dc0a58e2a8efb16442ab476d80821d9604687ab11861e84037476390c2119a2f4c08d08eb12ac1ccc7b3108221aa0d6c6c30da506ae04687ad00e206a645b87a2804b134c2a840198032241c01281ab034e0e7c1cc8418804b06a40d581a7004a06b41ccc4750356069c3b28398804b11d400c847908de009448944758032241c0d481ab034e1ddc0d6c5e911cd06a60d581a708ea23940d681a90eda23f4470858f06963ae223ac1ab003211d40d38399120e0e7c3b2841888eb06ac00c8f29120d0e6623c84750ae20e642b5474d9e86233a391c7b706bb230c44941ab86ba06ac3a681a708f211d42b580e10e4623f447981b9020e23823a6c019120e1d340d581a70ac21c8c1ae8763038e1dc448288df11c11d8e39e8f4d0d863baa3a6cf5703570d7400c81a7011206ac3a6876311e224ba3b1c1c7003211e423a857512121d1c3648f51120a0f34483474d86ba11e423a857083570d7423c84750ae2069c04481ab0b1e05b21aec77d00320d742b1874d120e1d8c477474d86ba164c00c8907038e1b141e6874d1e8e2412478c8ef0b1a1db40b689108e9b00640d38089010e1d343b08769125e)) (q (ReplayFast.packedGroup 6 0x1cac6b984851c8a0f847cc87b11102204c1688287206a3f6204cc7311569025e20781290c523ecc04b80991d19312e398866508d611b47f2901d0c82065411883fe81331bec748859f20c9025e7d986290252103c378907f1d221be46af859b09023124625846120f636dc28b877d0aa204e40b284d3011e37ec3d887a90f5a00cc48480b31102230445b88130f1a1f343e28fcb018a032c04c80970306060419a82cf002a07ec10b8edea077166c240903aa0ff166c240848520f636dc2488e8f0cca1cc47d6877d03921e1a83dc59b0902121481dc517207615427d9c6290252103c7d98e8d1abe38c42318157011e1ecc420887f20f615dc83ec4dd0a6d41ee37d90651d2141e639b8692a0ef036448f4fb38252103c3788fb30c51416e240905aa0eb03ec03a507381ea00bc0624fb38b1a120428b8557027238c46af808f0f56230c3f08fb31d223fde1f6858901ea07127d9c58d20c93e5e29b8f919f7a2192566c8931186219255ac7870f020d3420981a3056e15c423b86448c5304a420786291d1a1bec7488e8b1abe2b342cb8ab4959b04a47458d5f0912103c3148e8d0df63e44748848b1b6e3a3c3788485159a06648058f9b08ee33cc016808d0f6222044098ad58cbe2b3e3c38ff70c892b366af8e8d156b38c4445c58102ae3e5a395cfad03423eca314c1291d16145c2458db7010e12247478c4b081e0b142428acd0b1e16447488e3108321bcc1f69031090611f4315862d0c520a0455a8acf15aa0a2414585d111161caa566c1291d16357c2458db709123a3c20786f1090a41c47488acd03323e6c679802d011a1ecc420886b1f39414e2419052959b3a4474582c51c6210641f6858b05022b32838c4851f5a06842418fb2a0df164c47d506b85a2203c46187ab20cf056c047504188b212e2094c129081e41048359066a0db0d2c2098325021141ae38286fd0b263a9a3e1c8c30f8541a645b87a300e9419e20790410dfa1c14753812920cb1214831c66b20c311fc25d505f864a104a82ec4e109be3e0282dc48511f5416607a90578f5e1f940e25055807a10d2829c55109c2137c7dd505181ea06ea827c7310ad63d8e3648f62a09b03d4062504b8cc212d2824c56b0d92411e07084eea08b22dc3e250438166049a820c48502521634240903f88b212da81ec227057501d6017807493b7021c4ed503b810e145c2c6819913b73e2c2b680a7098e276a80fc735203d40a61798366a03f131c04384ef0652016c15d80aca00f19ac25a4ff18f9a23043ef477d8a2e1df23f4c8410fd13eee7c0847c9f67145c2c787310aa23ec62b58f5f8d923d7a7c0c6090c0e1a4a094c40f090a04a47d89007091612247c08fb31fe21bf481481990e62402c7cd84770a46407c016808d0f6222044028f51090a3eec703500b83323f92803c7051d3d3e0620781291f621214231848b1f020f840aa8f990f621ea43d588811182230c40987cd0fc20b441438fb31fb205d40cf8e0b0b023dcc7034fd9810e02aa7d9c7051b853ec63828d6a9f033e0471e4e0b87c20702094c40f0252120c37884630a2e16442ab8551027205942698e0b1ad23ec47024e0b8a2e121424584891c16346c6e28d850dfa023c6e387a91fca23040ba90069c17122437e8e0a9f63023c01980b30f521eb446088b70f9a1f147ec4e0b890a06647cd851708c63ec47d9808f005a1ea43d688c1116e1f343e2903b1f5a402c705503b88c63824805c0b31fb3049c1bc80ca9fab0ffc19786d10f153e7e00b80231f3d3ec66b78fe51ad93e7e140820c9eff0a1c13a4129890a04a46b48e3b1f3205541f087b10f56220446188130fc20b44143900b1c76021c78880ab00a605d47cf8cfc8253122c24485170906103c37884850dfa04a45d48dc51b8e163c4eecfad0e6215447b1856a82533f64244840f0de2121404381291efe0f847cc87b10f56220446188130fc20b4414389dd01553dfe28b8d6f1ada163c7d690350aad04a67d88d3b1efe3f543d488c1025140e620c90378502261a81ac19f02d540ce319903185022b427fac28f05a1103e2078ff4a05f2244309502d81e200bc05980c29e77145c7d68f3b0ae140ae044847ca04715ec29a50218902166c25b4fe58b2e3d92394c7390ae1103e394840f1fca40842429022a05335bc7a88ea6a04f116c25b5023858a0a044748991132a408c332871b051a145c2408981204b18b423e5023858a0af41468980a0433fbc68d501f99363d4467f4ac785023c54563501d8cca406e3988644a033199480bc2811489405633287311f5a404e3c385710f121b94808c6a70e393f966b4815b1fc9403e3738366a01b15f429c500b851a3702804c0f100d9401e3e68fcaa00b3ffc3094837918620da46fc8df0ff9400e1a58412a003118c4488899118222043e687b10246000c0484fff9e0a22427fec8a310f63fee26e853a881f103c7facd5f1fdf00cc7a9440f881e1ca47f781391fe93fe633084ba9feb021c24281991f1e3e6c461880f1fea165405581dd1fef0a1c1ed82d09feb35a47d08cfc9fe70a044c84ff19ada3d447524fef881e1ca47f28087090a06642ca8f8f0156230c143880f05a20f6c1f181dd1fde12ec309889911021ec4047866b1add3fbe0438199014e0084055859508d612042b883d702e204dc1798fed8dd6) (q (ReplayFast.packedGroup 6 0x8fc0568f9f1cd5224e3b082be9077121428b81290b1a15c42408097091a123c162883b1a42366c1f0808f0f621eb444088b71132204c3e286130c220b4c37886fd0aa2155c6e984d30e6a1cbc0b580891a4200cc11a85b1176a0a041b381370036009c057820d019607ec6d3483b890a3e6c0438097091a278c3098893112e230c451880f10763d3c6a08ca107c20e2c16882d305f20a1c11a823f015a37ec6a749e3890a04a428b8f8b0b1a15c42b68481012e123416286f10dfa15444f1901f1af5278e24281290b1a145c2b684810de2154437e8f9b1f1615c404b848d058a278c80f8d0e93c71214094858d0a2e15b424086f10aa21bf40438571012e1234162808f0f62220444c88130c2216c44f18e4d07c20b441698287046a08fc0568f9f1cd9278e28b8f8b058a407a094c097090e04a44f18edf1ac2121c242848f1b7206647cd8cf51f421bc451f815d1d253b7e04b848713c604a476f8d609fa315ec29c4fc783323dca76fc487090a123c6dc81991f3633d42468e951f42023c37887b11102204c76f8e930df63a5c2cb873120162b5623b8ad49dbf1bc451fc487090a123c6dc8087091a3a5462a8c510b22145c82949e38252025c2478487147e278c0c88d87028a3b7a7e0c4ef0e6e15aa76fc487091e06446c381751dbe34724f1c097091e121c51f89e302b634724f1c097091e121c51f848d1b96278c68e443d8b8a10f24f1c9e3090a3eb46398dcc9ef31bf43828ead1ee7021c053805b0b2e1cc47e8900a947f04a40cc8a3e9dbf118c7bc4a3f812e04a476f8487090a3e6c51f8fb31ee6056c64e4fb382b6057c6b84f739ee6121428b8fad1f66121437e86131f42226c7e088159082205220ac1dd03b20d2c20a4fc18272021c1688287015a008409881451a5d3ece0ad8d749ee712147cd83e31ee6327468481611f5a34127b9c38107c612147b98fa11ae235d40a6900b0a4634ba7b9c4851f5a3e846ba4a3f890a04a47cd8097090e3b7c51f8c9d1f8212147cd8fad1a1231ce37e8f4e947f025c0948f731f66121c76f8087058a12146398487090a118c37e87051ae23ab4047900b0f621ea429188811182383451f88050f9a2ad27d9cedf090a164428b8fad1f16121c04382c5090a3ecc639cfa10c26224c44b88c31146203c41d82d105a60a1c11a823f015a31cc6a54fb3890e021c24286f10dfa320c8294f73890a04a47cd8097090e3b7c0438f731f6632747e0cf511a093ece04b8129010e3b7c2428f9b1ee60f8c1ed8fc10252025c24384851f4235d42cb8731201614847d9871d0d4e197c3c44fc18de21c142438ead0b2e1cc47d9c65f0f0d3dce1f18487090a3dcc7d68d089f2703940624f7387c6121c24285910a2e3eb47c58d7519063e8437890529dbf12342438d7302b6121c2468d73090a06647cd8d07005a02343d88881113218442d887ad116e1f143d488c10f9a204c7d08f511d56021c1628edf05a20b4c1438235047e02b47cf8e669ecb131c3494edf891a121c2c8846307b60dd41bf90431c1e059478c81db015e039406148f38cbe23ca522cfc10c2523ce36887828ffb23cc3fe4129812e121c0948e331ac2053c04b8487025235842468e95091e36e4162808f0f62220444c86131dbe05d40cf8f651d2605bc37d8e970502197c5224f659c66023c3d888811132184c37887ab11861f840438c5518a2121428b90711d2e0fb40e0857720a522b645686749dbf226430885b1100a204c04382c5090a3f6414382cf050208d413981e303ca39647e3820c9bf7005c0118af98b82083a092c35708c6049255acdfb024d290e1ab8cc2947f0d5c70641b180460832094c129012e123c24381b11a3a278e7a88dc88363025c243812915f206c40ba819f13c61c1430988911132230444087cd0f622ad24f1cd710c5238320d8c097090e04a457c89e307c20b1414081b1147e106438d8ad30dfa1c147564a3f82e628fc3bf8a448fb7220c3ed41b1858a121c2468af91ee612147ec8281056e278c1f081b102de148c7b28ede93c705540ac8d70836328fc5138a43082606c41a589e29ee73aac7a88d7295f3390c7a88d3c8253025c57c81289bf7003c13b4af9891e121c162858f08322be468e8d971b9a05541f089610dfa3e4a57cc487091a15dc2c78dfb07c2145c162848515f205d40cf8f730dfa184c4498899118622043f087b11f32382c7bbc13f1a5d2be620c8fd902a2021c57c828115a228fc316854908f92be675786730dfa29442a58af88253025c0948f76906b154c3588f3a824b0e1c0928ec910693dde24784871eee34746cb8dcd0dfa3d0c7cc4f77890e145c6fd8edf87c2121c76f8175033e3dcc37e8613112e2264451888110761ec47cc8d2f027e3f4a7b9cd750c52384276fc3e1058a123424384851fb215c41438edf0dfa3faa76fc41920663aba6fdce471a7a277637e8613113222043d890668c5304fc2318f771f3104a60948613113222043d88097091e121c3148d1d1f32365a314c0970252184c44c88810f6218a444888c10f9a121c24284631f5a05d40cf89dd1f3234bc09f8f72956b3e64697813f1f95277669e8ddd02924002314c48d090e39147cc8d72881f16c430841298de2025c246848f090e121424181291762372c28b89dc8253025c24186f1091a121c24285170aae) (ReplayFast.packedGroup 6 0x364c41a8dbf0df6184c44b88a310f605747e8481388fe10ba314c48502ae023c3d888811132204c30986f10df636fc2c987310cca41bc2368ace89df025c2478367082a12344678dbc882b13bc09c83670252025c24682c5090a105409c8a5113b618a46ec4a51810e148c0cf8e4a8c53120428b858d0aa641bc2ab84bb0d6218a438c81a114a1276e09c8d651c6e316409e84810a2e16342a98e01033e276a6eccdd91a7234ac0a08d629bb3376409e81571bfd376671a814b1bb131666b28e9902ae38da62bc7a11897230c3d54a3f98ae316419749bf87da1bec4df48fb805e3bba3e6c0470d0300bc1f144ef86ce04a404b82c5090a1a04277859503323e6c3e6848d090a359474c8cf91f421bec8318e9c89df025c09483670d0213bc3308de2912700f421844ef891a121471b8d651d32023c3d887ab1102230c44c87a10c261bec74e859308fe13ba340c3670252025c242858d11261a04467c485025216342408ff88d03120424684851c6e359404787ab11861e84277c4ef204e33e2277c04709dd0d9e467813911f60d9c0948097091a123c2428edf0d02057c0ad8d1e906b16548378f89189628fa340c5950902145c41a877d0aa641bc0ca86809d7b0bcc75e4edf82b63482639c5170aa5233e47d8097091e12340948367119e1654242847f1ff11a0635887190d021a247e048358b2a120428b88350ef9233e690848518e6373c81088cf1ba6117c37e8fa11969233e2428595119d31ce23187050c263e8444b8899196a228c440887b0f6214ec04884d3005631ca47dc36702520b1424288fb02721052725c1310042029a20ac0870b2a06647cd80ab03b207741e4834b082a392c25d876b1e3a3c3a725c34b0b2a11ac78e856c9bf71c143094de3858a3fca604cf0705a52b4626e80c4958f15c41eb82ba91f712140948367058a23ec3e6c28113221654043819901560adc563841511261f342918170958f402c235906e91f72b1c242812906ce224c0cc8f9b012e12346fd8ad111f615ec6bd8fa11a1d2b466bb8fa11a152b1e094866b090a04a41b3859520c1224e0438199015616542408517207612ec2b88f8b0f9a0f5c4494629810e18a2522c7ab11861e841f149c186ae2b1a277c02d07c703ec03743678252025c246848f090a0f8c4e0858d148a04e45298c090112148c0cf8f8b026204cc01082f7017602e475d84ef056e15d439b8366938327045228ad1181330240aa81591a3d30266cc81611a252b4609c8ad114a7294c0aa813f02b234c2568c523033e021c09881330ae21ca417b8fec94a7294c0b0814d1a49294e69f81491bbd29165228e4902c23502522c15502b235da4e0c1390902145c2ab85530d62291479d904f0e321a0434487371381294639b8fb0948b05440ad8d40947f19943988a3f0d861e2251fc6650e6240543c387890d4e1c7434485211383411c2b548fb88c61c14522483b8e0a26fa3a2c9c113721d144de47cd815618cc2b8472b8b0614e2314d02501550da6179836887c71f340948097091e0b141f183e110761cac3148a3f012e04a43e683e310761cac31483e1058a12142c9866511f611dc291901d02de0f5452881a50636104a47dc731206215ac1e584130d920384277834d0cfa1a2438e87808c5305d41f082c5033e05bc80c84190e36294c37e87051af218a470a472b87c2123c16284850e5623ec2c98a3e91f72b4447d8a3e95a311ac2b88731147f106438d89bf0dfa1c146e8472b87c20b14242872b0b2610641f082c5147d1cae604841915a21cac291816f12c11cae395857095a3021c2358571206602aa41dc12907c60f843e682c51076106451fc661206120ee2c6905a8e57021c56843e38f9a04a404b848f058a1cac7258a3f02ea067c0b7901908321c6c41d8a530c260f8c6f190011a85392e6898f511b3131ce23f845b085d28fe16284851f3628fc2c98c08947f28fc66a8f511925302639886650ae2148c0b79016947f0b1420c871b10763e846a183e305022b4a41dc6fd0e0a392a395c7cd0252025c247848509021634639872b1a2620ec6538f4f0b1a120437e8d9d0cca117c25a483b9a2612147d086fd097619946ce472b82ea163428b8481090a021c0cf872b1076184c25d8a3f00a640940544a3f9926400465c483b8b1a145c240883a8e57118c39586131f4222447ba8d248e57021c28b84850de21bf43958c09147d31ce2c68517091e12147d685711f163b7c6898c731b393b7e24084851f363b7c6498c7319b13b7e04382c5083228fc7d08d4307c62b46140862b15a128fe24286f10dfa301c829483b8de23b7a3e6c09710763f4c247848d02ea3f5c3e6819f147d1f367f587050c26224444c88c111021f343d8808f1f9634ca7f5cd770c52384a7ebc1751b363504724819f0e0a378480086129fa720ec0948fd3012d3e3e46186f11f1d233e24088ce9fa705d4246848f1fa634846cd808f07c21eac46187e120a13f4e2c68517033e12042468edf0de2184c7a788971a8234cc45183e11fad3b7e0b585569bf71bf43828eb093c70f84168483b9076025c246848f13c628fe6908f511b9d278e41d8097091a278c23186131e9e225c6a08d77114621ec80649e3890a3e6c043848d058a1c147248d771a160f8404787b111022264409861105a20b4c2d88287046a)))) (q (q (ReplayFast.packedGroup 6 0x216c233482790be119a412c85908cd0c4e41483129047209c18947f3904a0c4a3c9c823062508963f98224802b1e4c00a478f8f1e00523ccc79900291e563ca80148f231e4400a478d8f1a005276ac48f1da90f3636183cc857f1b1415f4f1981123c62099c089026504be044812e826b022409a4137811204da052c08701493aee0438eba815b021c056436d85e60db21b5c2f306d51cee362873a8263022409840bd85ee02f2184c2f1061109a636382688bbb1b1c2ee41f185ea07c2053c087014d12fe04384be81531294054500d89323e6a369c6d31ac13fae26985528da71b4c7458feb1ec3021c02f849f1ec13da60a18f68a00304e40198f6981663da40484feb8da63a2c7388feb1ff30164228803b1dcd3fce02c803904ba3fb6228807e9fd736e467a8fe381ee3f86016876c9faf00f424184e10b8610d21b3c51b06cd3f4e2418552919f114424188cf12213cbe0198cf50116201602088048da739c462a8c511ac21b4c6dc80871e5e014c7e98139028637f40c68f19014a006c05c82af05560cbc080826700f53f4e6b0848312123f462d88fc788ba24423e2c8b70f8a03127e0c087031a3c640ee802101720fec20580a51f630aac19748a5910222927c4c5b90b7e1a4a797cd611f1204e47978087031a3c6401084a3014d3e266b08cf5005a011c3d9c41f01221ecc420885708723de627289358946145c2c889349eef07d40614f75818a3dce3e288b70f5a0242467c5b112111e8e25282b30c851b4e3698e710f46120c3d3c4110cda09ac22e82e51222170414147a38906233c09c8cf5005a1674026841f18aa31443d184e50a2e1df42a9870f0e12137c349814301ee16e46fe806f0112064478c87a70c62009c42085af10ae171421d4f2f828637f278ec40b109d3c1e026841f0f421edc428806f00e2027404f843901a20f0410c8f068e331e843db806f013a03940ba81d88da7024c3698d6100661c64026841f087221443d5c8c30f560232427c0551e391e8e026841f19ea00b421c884f118218a63cf86288e33120c09c84e50a2e16443be85530d621c640a186e11bfa06442b7474b87f60ac417146d38da636fc68c8db90b0a1d2a369c7a30da53c7602b832e9e1f1ea40484f079efa01bc777c33f1db51e8e3d18eef1ac1233e4678cf49ddf233c22e8cf48f4701342568867116e1e8c62c8ee508ba3262772c02f0c511b4e3698d5318b239c24dec02d13793b7e07b886b1c9701bc700c8410f4d1b4e3698d671b7a16444e24dbd8b0a3582369c6d31d2e316601989bd81161ed63d9884110d612b2369c483119e1ed44c586d3007610bc4b1854d139d1ed64678483009a26f401d842f09a609ac041807f01ca008400f803301161ecc3d487ad1082230445b886b0f6a1f14257809d02ea03140598dfd02ca3c624deccf50e9712bc01988651896022a369c4830ea61d2c4c5803b085e1384135808300fe040407f80570b0a314462a86d3065e0fec4de498b8b0a33d2467c04d005a20d604588058f56230c3d0862981ee01ba042c26b0107020c00b8084887b12042cc84ba882b1c1429c4125808e3df2055c0fb0afa071204cc04707c5025e04b8485024a36f4745848d0cb23a5474b8fc7024a36f404b8e8b091a38cc2428e950152192c32c8e970e62315462882c51ac20a0405581a3033e06846fe832f027a1b444ad816f0b1e02644c583db0f1102ae6b08e33010e121405580a71f5a0a1c0108e9302a6023c4ad87b102de22042918137100a3f82109c3130cea3b94411420b8426007410540a9810e017415a80a886cf14643494125812e1214092819906ce1054243848d106a10f438d8f79058a0a044ca443d824a06641b38591119d0d9e2428087024a0664053805b00ba02ac04b8629087a3dcc2cb80970c9612141b3848d18fa31fc1ff90130d5f165c1ff81df0e6a1cbc1978fd506920d4438e867b0d5e09a42fe443d8b2e12140438199014e016c02e803f1f36192c28b8fad1f5e15b47c583670e6a13942468d0718fa35cc016832f07fe02341a481df0f660d447ea88410de210f2314c125012e12142438fc706cd049604b81250c5210524c2c3e1058a40da314c4870c520f841629038824b12140928dbd130a04e45288c58930b049416289849bc709b41974985850205cc4ad4125890a36f40928fad033e2614563cac702aa3dda563cd3d029237724c2cdbd024a12147d682c5012e192c2c78099033e068c78a82c5050226144c5c95b130e26342a684130696262c27f893c930b0f844c283571bb904960928dbd091a2b1c0cf8e0f02ea1234722846303aa35ca415c313109a20aa563c58f0a2e021c16284850156029c02e8ac6824b36f42c780970c960b1424283671f5a02640ba819f0de23f8c0924dbd8cb6025a6ddc78720221e223e7c8c30f9d316662c814d02b2377262cce43027e383243bcf2f10ed276e30286030b4e177221ec4611136215c21e48cf812e1054243848d106a121428b85711f16021c32c8c830906414c23e8f3b0c721ac435780ad1133005c21a443d8c2a16c421e85fc90f71b3c3c548358cb23aba314c6591c8d13be01c82650425049671d8e0507c2049220ac6590cb63a8a1b3c6510cb63a8204bc097091e0d9c20a8d19012e123c1b3841509de36ec5d0848d1b7a04a424284630c52) (ReplayFast.packedGroup 6 0x37f20e4c8d10392405c73841c991a2192c0e684850392314462a88c11b7212442478e951d16164428b87290ada13b412b85d707d222fc3538fa6a03b0acc78848d1839224343d889050c261bc41f4c4830ef908ce12b82e2839b1644486823307d207243d48ecd11a23a548198175204a07348088e70839b192c80e81cd206b09ac22e8082a03b314462a81e101b204040cd825520392346325864d0ca23a5c738841111a240ce0cc8db8a063004c13948d18f523b343d8879702ea409413588d0a04b33d4810c041013908ce119890ca03f0acc7ec42338b2208ca80ec32f055a0b8a80cc49d088908ce1f48233202f194474a8659109a3a5a2ddc5bb0ba616ba119c3e9039239c480b82331b723f4e1598805894a3f62119c1c907d2405c7388c5118aa3f4c6fe8f190042009c05c880503b2077408083fb065e095415685d90465201667a803310093f4e3d6904503b2039401981430166031426985171fa5405e7388e950c9a3a5c20881dc9eff0104464c2a3013d1b4e020809e87d30fa46dc81990b2224341f48db90da607243d887a913c21e5c80b8e9511923c6428e813300420d547bf8eba91933b8c1628dfd20320a1c15b8f15119209d4139811700261d8a80cc4a51d7600fc02f8e8b0a2e233a80bc7b1120a14a40d386130c221a7414788a5154e0b44167862507720ce43a186d507e2212e4258706a02b127c02f80ac87d324341f481750da61ea47669010a027114422243e987d21edc513cc4b121b00cc04643e983921b4c5138e95109a3a5c48681a7189e314c809809f014200040258049011a1ec455382d1076e0fa418987db02860612809c28d0da5289e28b85910532289c2b8872108c2227c4538c4b0f7e3e3e0468001013d289e2348a270efa3e3c3db490d8da6023c3d48ecd121a05d4808c28d01412436369808f0f621e5c0e4890d1bfa1474099900f86aa400614682749ed71bac1e99028944f128424d8e951d16256e14c8ed4921f002404e490d8da607242c88517021e023c3d482c5121a3a2c24d85711d7a2326140890f147a289c08e882488c30a6431242138502256a0fac5910a2e12842b841c982ca37f410981c908c607d432c86511d2e400474a8175109907d6242846302ca37f409c8e7108c236e4248848f03ea3a547458cf5119205d445b48c98a2e164402c85710ada13b47b54461833223020fac461016600cc6278c530082022c3d487ad1d921e340d490451f96060c0c080f7018601b419981f5042e3b6a0e4c213006604e404887a9039219643288e971d2a3f946dc88c909422434745805908ae402e2eb84469fcb06644264fa5904a230e20f8e8b0c4f017c42d41c991863e9473888c3027200cc10980910f523b8c76687b10f2e22943258c5118aa189c0ba819b0392065412a88d185c60a1c139800b0145189e28b859111a23f942b884e50e423eb4745805909da189c74a8f6ba01618ec7b5462780b20a8c31385c51ed5402e28b85910c96314462a872904aa0b8c0e8826788ae020a12ac25504ce0cba7f2c8d10ad93eb6026843891a311a42508e950c9a1e9c74b48c3827200cc04887a91dc6278467a88c31b7206644688e8b1e5f127c02f80a691a3107c02387630a162342461c1391e5d1ece02087a91d9a027a109c139118639c43d981291212294409c803301221ec448287b30c26242434e87a91d9205946fe80b308c6049c36c8fcb02ea230c7388129090a1e5c5538cf5042636e402f80ad050e0b3c11a823f1cb23cee2d8828104e6078c01e820c8f671ecc79d8fa59b723da60cc84a31f353cee4618e71027200cc04887a91d9a1ec43cb8f25851a3ad604f8eb3801609ca528c5b108ae26f62418910921b3b3446dc28d1da91ece4618e71027200cc04887a9119236e43d98f611d151ece09c803301221ea44648db919ea00cc02381390f6523462c884a3119f15b42728438919333d47668041118f0a3404f48c3827200cc04887a91d921ec448281651bfa02cc16286d308c63f2c0938613121205d436c869d118236e42478213119e3a2a460c4851fb2029c159805f1d2a1234745421399ea04e43d48ec902ca37f47e580b308c6049c1de84610f5a41140d48033189e314c0c080410f1a169407b80c5018601b426b8333042e084a38fc0890e3d22fe2508f3a8453014c11448b780663da245ac487137922ce24384ac916318247d248af89423f92456c4a520151ca6250872891531afc48646cd8d7e3aca2e7c6bf0b9d174635f85d08b971afc2e545cd8d7e173235dc6bb0d991c9e35e87268e4b1af4392443f883e10fa21dc41f08750bfe17482fe8873107c21c48a387663ad244ec2f3201d220e2518a5090b71274792484d89423eb2419c84d10651f7642687dc908322fc42d47f3917e1fca3ccc8410f3120fe420883e900f210440347f190821fc23eac8410fa91f2e42087ca8f7f21043df4829918620a23c7c8c30f1d1fae46187ea8a2b220c28a48879152221a442c8c91159220646488c690e72324442482f919220ba3ebc8d10fad21be44088da907b220441e44c5914613123c8c8b70f2121b645b886e90a722dc429482591822092112c8c104491e36460878c90bf230444e4675916a19d242ec8b30ce9216e457867490b322c433a451590e61452262c86d0989119e42e84669053)) (q (ReplayFast.packedGroup 6 0xd1c0d650c7804e0832862c3470611430e21d8f591da93df611f8c579f1a315c7be47ab8f561eda860c18d015942fe2928692a17b3f4c15980a9032e064c489825708160b8a85dc3cf1139072e0a181caa173011c85bc02d02ba20d2725ce4b10ad42d662b808a9eff3e343d48ecd1efd42ce3cb87c8a13700ec84d50b1801610ea75ac7b10f521e5c7668eb4a15f00d40f280911dae3bb2856c78d1e1d42ae2e2843aa1530be40654f7f89223dfa853c88d1045429676b8272a147029c02d832e839312440e450a1894615c284fc6b911f93b2e0808ecaa13b27840454097812e358284dc45100b201f2480c65f115e1cc448050998e6215aa84bc9050f29425605981470245424e766809ca1231f443dd809ca11f010467a508d8f6e0272845c6f10c2942260518ec704e5421e37d86590c2d42160f28272a107175c221508181ca2b42837c4a11ded41963c6879f00e1411e2d8843081d303a40365039850e027a819c0590051409623b88aea0031bec32c86129f4b0a347d28fa78f6e027a7d2c7ff051a40c44144f5d83ca1e643b14dbb851a3bec8004c538d5e09ca467c4d3085d230e427807a9183170448846af900e1d8a0e4c0411df9025e0e48e9311861abc04b903311823a540ba84630c96123c74581911bfa052c04787a9119e3b347648e71024619640048e9701361cc42eb8c4f850e191a460c4912065025e0e48e9320a2230c35788c11d2a07247498c4f1b723f4c7388627012d313e4608e95090a118c2478e8b189e39c40ae88ce989f192c32c8e970e6222bc2eb890188ee1902467c7af1e021ec44828f5d0c2a14ec2698900918319442488e71118236e2357c1c91d261abc82847a785060b92357d03911861abc3d384a51fa63e6c7388cf50cb23e3474b87a920de3e923d3c1c91d261e9c82845bb83de16ea455c41103bd1e9e3d78f010f6224146dc86af03923a4c3d38e8b119e22ac30a890109a6057429d49018b62216c2278017086522ae3578db90f4e3a2c47a88ab19e923d602c885a9157230c30687a903923a4c35787af1e0236e446788251d9a019c3699025078222ac47589010b820a12455cc53189e108421186f70e0219d445586fb1d2e069c162841107e623d2467d06f1d2e1bec0ae857b20851e9e0e48e930d5e1ea425087af1e023b8c20f804d104a142c0ae9047119d1abe0e48e930d5e41443d887a90f2e128c56a80a7050e008402f8e8b04ea107c1aa88250a16144409b8dfc8d5f072474990510f4e230c74a86511ce2193474b84110392192c6288c551f4e33d402c8f3b00ae015435785970ade36ec82dc6891f991e9e6dc88c31d2a1944738864d1d2e104432587a720b633d413582e520ca3a2c22b807f00720a0a832c7a91dc6107c02688250a16165c467505b8f523b347bf47a79d2a230c3288e710c9a3a5c2348fa70f4e33d27d3ce950f523b347bf8db89e7709ac17148d1854609ca461c8d11b72066446188d11b72230473884851f3633d4094805f015a0a1c7c687b1154e0b3c11f8e59046a241430887971e75230e4688db903923a4c4618175031a37f40a58fa70f52023a7d3c1c920b63a4a461c1c91d2641440e48e9311a236e43d887a9120a3e9c74a88c320c941fe324856f0b8a41c6272843ea0cb184c41286fb20de3a5a7d3c7b1120a36e47d38e71034e184c30886fb0dee1c042518f9b19ea1ea425187b1114a2a9c6278c5315aa029c143805f0c4a188c16782d11d16168c12183b9083e0fc441288470a1a21027d3cfd31d2a41446278c530f62278448288a50f2e184c30886f70e022b5414386250c46168c139827500260efc3b1850d0cea14444198f5a95ab128c7ec48d183923a4c468846309223a547d38e7115aa05d40c88dfd0296023c3d48ecd1d92048c004828d01352b5682884911d2a3e9c73884850f62241455386130de21bec74b8597115e1cc456a4fa79eba184c44d89e120a13d7637d8fa720e123460e48e931eba23420f6c1ed005140e60e487a91d2640e40a59064a0f7104433382e291a3072474990510f62241446886128b8716f42e18692923b148c45748d183923a4c46886fb1d2e41bc48e8e710f523b344f08763001a231a48ec8d10392247474950718de21bec74b84110cce24b6398878681ff03fc12a491d858a1ec448289e1034e313c62986110c261a7437d86f71d2e1044333906f0ec6108c210891d125a19d41db88ab07e541be28588ae91a307247498f5d11a141861ae88290a5e184a7aec15d20c23d7281cc175207241960c88dfca0c305d43d481911bfa416e0a59038a09f00ec7f6c0591fd940e67648511209e048a468ce9503923a4c6278c5311a239c482882990f621ea44828aa7114a3b3430982cf05a21184311809f01421bec37b821d076e0ce439380490fe62352468c1c91d26234481c905182ba3d72827c0111049411e2bb85971d2e1bec821c4dd0a7940ee288904290ab10ec31188a510a940e63d889050c261bec7d3c5971d2d23460e48e931f4e234280bc04100dd3e9e09c8f5d0272072474987b10f521eb44828797208a184c37d8e970822077c07281710066137406280af001e0044412850b1e3b04dc52dc35504ed23460ee84111d2e1c6c0ae86fb0af6296a1fdc3fb1e391a9e67a81cd805a022a0e4c1c902ea07342318191116e) (q (ReplayFast.packedGroup 6 0x451c27891791aa513c604b914709e146060cc81dc9b7b1a343054835807a170421a44f1812e20d46de84f0a2fb1f6c0c24dbd805e025c6de91791a7136f6023802f012e45fc07b806f0352219c25585771b7a45f46b3517f805e45e28bec41122f706440ee44f1805e45ec023841f005e34ac05980f700de1e843cf81a90f861e3c771886703c6079421c84ab1a8e13c401e85c104be3e167c280c8a2f7011c07b8764a2f30234725cc4b1c9645ce43284aa9c97011c8b948358272011c7259179027200bc76f84ab22f620d469c517b827200bc0b28579106a358a8bcc02f106a34aa725c1391c9545ce3d487ad1dc606a48b9517583ca1e3a725c0471c963b7e0178ede9c97011c01784ab22ea358427f8e4aa2eb45d43e180b322ef03dc0625175808e1e84428917380de13e421c517188220b928b7c48b22d212aa3dfc7bf10d545b60ba8570a2d72094431516990c63b348105167816614447ae45ad816616b28b2c58109551fc63f8889aa2c7218c25451619c0221aa8afc7310add42d601690b4a28f122c8a3515d83ca08028adc85310cd3e467c8853ca2b3128c2b651578c222b344595155805a454e30891519d8a02328a7c02d229b22cc8a5c399011945262888828a28f121c2448e311d1e39bc6db8fd383323f4a850c1992141435e01790d6a28b289c43251438a5612a28a0cecd1019169e2d3913aa27f163c2ab513d851a3b347828eb31df944ee24d8446a2730d1408351379d9a449289ac021010144ce28581349b77123c6dd513189a61412893c00907c5440e14391028dcf0a3c89343698dce0da2893c7630faa201c893512f87760aa2896c23505c144ae2468828a25306840535127a23a048a892c04d091e0272891c35d0fc1448614c80a0a23f0a341394229893e0164114511d801e09ca77ec4911df9446e37d85830a79444676690fea21f0cdc35d50ff85463b52846c32905751bae37580c4a0ef155c2a986b10dc61a4a375c00900dd0f4e37583d30e753bee1518efb11a13a562d88ee091af235c1f74e93898e138a738c41d0c1538ce398857495a302cc5684dfd854623447638ed49bc700bc02083e30f421e7c3e78ecd18a136e683b807c9ac313c421c4cf588ba10ba353c179204116b620f804d02f21e3c846422d845a16b40f84229888a08a422340979ac2025c719814f0d4e443c6fe48c184b2378a353c0971c6603d467a803b0d4e36e42528e9508d23584460803500a6021c04887ad208a1174488842f0b62134c48480c50ca202bc7388ee9005137f66fe90ff22363a4c6b0911d118200d404891110f51446e67a803b016635844608035012e38cc241842f09a603d406290450f5a446a88ec6a7094636e288dcd61012e24ac7194fb1814e3ec478851198f9621fa88bc027015e083c17c80c29cb30ad415b832e9183230472c51158342068c1974fb187aa3ec2889c5c10ae513362668fcca2233b2428886a71b7233d4029909521cf05d405348c19ac200cc4608d611d26025c719815701161ebc78087e50f5a41142be84dd01ea14dc0de850b0a2205d48738dfc918333d424190ff1181443e3538db919ea014c886c19f014d43fe22e8cf49d1705d47974cf58d4e36e487f8e8b19ea44060cf8f2e99eb44046b080971c66053c0828cf501f605ac4f350ffa1fe3582885d1070131442628b8550a20f1e84882cc4b0399440e0ba80aca203358487f844f1d1543fe04b8e3319ea43f601690dda1ba026287dc0e5037943e67ad8833906619d27bbcf770f1942d60a790b507c543de02d805d065d43d67b58136a1e704dc7b585748d4f358401986a69fe314440bc81231fe206f2353d0f31ac21a9c74980971c66055c04587af1e021f943d690450afa137407a8537037a142c0ba90e6a1e71a9c74980971c6635846fe851102f20752522c0411489424628881792122048a873cd61012e38cc749815702e6439a878c0af018943be011820ea1db20843fa824aa0df3e0483750eb84ee3b5c04750e98e621682873c131015e413626e904ca1cb3b1c05050e382ea02723ddc1bd0fca1eea791c03900f93156082893698a305e47e5809c92c702cc06246a798a21a9c6b0809712c638ca628c6a71ac2025c6288e8b02d614740448033012e38cc0a7892b0f5a411462a81a90f523b3424183e319ea00ec02c842f2016134c26f854701ea3a540628491015e02740148175026e244427085ab1e46126c2b84c558906025c7198009008233d401d8c54a1c303c486fc105128d314604b8e331ac21a9c6288963829e258a86cc04d091e05e409e8ecf813a3b3c0454c55885e134c8264c519ac21a9c04b816b012e38cc247804d12561ea4766809d02ea1eb48228ee30a3a00cc241813918a2315486c843919ea139401d8911085e16e42df84d309be151c07a86930ade031437580af026d41be044906e8d4f358404b8e3321be3a2c0a786a6a11f03ec80b46a788a2423c04b8e3308a21a9c67a50dfa1be00cc04b8e3308ba026467a50df812e38cc86ec7a121b7312c49550d98272013404b8e3300ce1a9e0168a450d4d435e0d483e2a017127480550d58f2e1e52869c7c70f5d432635690c8a1a3129405489131f354076252901c8f570a343d58ed4a19f1adc186464388760a1c2e28642a19b312c82850cb8ffe23460f288d0a193) (ReplayFast.packedGroup 6 0x49ea05bc0b7019e048a577c04315dd4ade021806ca56b017c01442638602098c10452b38b1a15c28a0c1c905324502958d1890f714abe4639141a2820b3a956c581095d4aae1ed83a681570f840ac80aaa553054c76c52a780ba0aea8ecc03f23b14a36023928d11654a961a28304a54703d40de52a183ca188c4538272a52b4a5404f4fb985663ee20d7c1af0709049e2888126a53f0acc8e5529da1b612c20bec04902fa0272849d09300dd4a6e0ba80e503b54a6638d89cea52f010434041b1802e06c294ac7bd114a1892453c807114d4a4e24984552523016422343238aa2154c33e868906453b5e4688ed720a14a3e2458041095a4a368b08070a51722cc86bd0d710cd4a261da82a8a50f014c25f48c98f3e3b34464528585323c26784808e9f0f10147c347d388ca004409383570fa61e5c13b412786ae0534093418b8172062c098528380be402a940c14b024549fe781808ea4fb128c053527ba3ae4142086c4ad021a12c293cc03b086549de3828f42a4eb0874939c5a30b9d3d5e25282b31ead49c6244864f095d3eb62478faca4df161c07d9248912711fc449526d891212b2935c8d50e4d190e0268ecd1dc6190c04f4303841a082c0f783030d251f461ab8467104e1f443cb8ab49b73014c6dc900ca4d314440a08122a4cf196c2578acd0c2146c62c284aa9f5b3b8c766804d1f5a027427291f48d9b46c43665265808e10ea931c58d096d49861f69250a21700b40ab910a83bf029c0ef805b00ba0ffa48fc0dd123d427629c909d10fd497e05d84d0a3d747ac048525d8d62138a926c58701f649342584279815a0d541438278a4b73cbc2b089c4a4b3055c8f6512fa25e09da92bc44f112549562b08a14a4a7010485a4aef808a2082572caef0a022b92928c589038911d623a808aa49f0104772524da2c201d2925c05f093e1112841c49d2105105e1a58416a49301042459193a32601ba923c01721dd491624a84b6a4870acc75d81750b0e06f2920c4890caa12b23b2c02d0ec948fe2418434a47b05d475d523b890e48e62c384aaa46f009c107523581ea2522919c483007610d2918c4e5245f123c7d6522d891612aa915c0f7245541a683487aca45708d403a521f82b6024290dc483085944ee24c80a695a715143588716959344ec7e64ac18cb6195c73a4ab7816600cc90d812686ef0bc455b837715820dec51d4377956e0de41bb8a4695870bf46064ab785e60bc45648ab7070628f243dc2f305e2487a387c70f10f52ae655c8ad315820dc45644ab9a4562b0c1bc8ab8a4570dd41bf8ab6a453036c06b8028a44f122c04f52258082011c5d252238cbe1812910c1690e26155290fc16908121c4c1d4521d90c612b290dc7d10f5e024290cc6b90615485e020809aa42b220446943f5876a0b1c10c83f495530b1c10c8aa8a427122c0505211891612b2503ca0d14121834503510f8d36443a907c82d118948362458daca4171b1c3628640a4130104038406180c2111a903c84f0101199624b86650969481626e91eea407122441252018cb612ba8ffc5b108653dee3988f7aa3fb21948b251fba2d612ba8fcc19f201947de3288612a3eb05d42b651f3921e048a8f8c14b0a22048a8f7c15d23db41448f5cf030a6d47a643284aca3cf122c810455b809a10ea2aac55508d6156a8f2c3d50575478e2bc84aa9bc704ec6f151e1827a023a8eacc4b1d9a475404551df893212da7a1cf43012147760b28f18a3b7148c0c8856c845300ec2288228a12b144484a51d9850e12fa8ebc399095d4756000809ca19b12ac8668864a3a7011c21c43f586720fd27dcc4a51f713cae10e82488e4b148c099422b80523d1c115832e87eb092c79583f48dcb1b8c372847c87870f0c3924197856e065c7ec51d1851e09d28e7c48308f94736240859b0975472e02f91c9893e3c428e3c3b907e14716315873aa38711fc48851c18cb622ca8dfc48b095a1efc04f51bd8a2e128423e51bb806a02328dcc7310c8d456e8ad88b28fef20bc3fb51b78afe194e32984a8a36b00fc053502f904a40ba8d9c4730c6215ac1ec873aa36307a411182728ff71fec40e50bd8cc642f27e0c1651f8146a628b9158a337059428e855289e3025c278919b19e6121c2c391a9193146be2c79098a35b047413b51ab815e3c628d4c4ab21b7436c43251a78b0e00bc8c983e2a34b0e648b2519b812e13c48cd91991cdd468e4f0892ea34300b48cfc157011546760d48098a33700bc8cc8d5f029e03d449585870f5a1ebc62581a90fca21941f181bd095600fc0208175090a12246db8e8f056602b28ccc02f232f121c8cac5870132464e8b084aaa3230d548c7c51d0269463639885a10c61462e3788556a31306a47725187808e3b9284cc4a12131424e849879e94b71ffc6258829011a142c0028a5b026946163ff8c4b1052023c0468117000a09da8c1c4671e0214d24c5c6c30bf913c604b914709e232646798ce71316333a856c1e5215933de01981430166022c3d487ad1dc641148c1498b8066025c8c28cbf0bd2025c2bb898b0af233ec67b841122f705948bd51858066050c059808b0f521eb46258ee3208a21942559183007e01348bc8caca30710e46b084f9018913c601784f11abe38c407b808d0f5a06a4037803f008236dc8bcc4a30332029a278c02f012e))))) (q (q (q (ReplayFast.packedGroup 6 0x8029bfc00f01954df60a08536a6f7036405c8f18a6f30adc0d18ebaa6ef1444956920310c54b16432889f24e24b143125375817204da9b9c84d1add4b1639092c4a6e305440e24f1b8bb23c6a9b7c35d101d20be4178792a6db1474099536ba0ee11f28f2cf2f23ca472a9b4c28f0c454d9e0aa81c0a6cb021c02980391e8d4d8e0a1814f02ba377a863c01b218d084617882f504214d860aa81611c8544a602d9128a6bf14440a58538a6bb067c75d935b804204da1d7c405075d3ec602e8fb0a6b30abc7ec53578d8e1b2402f844a9c6b05740ad8e349c6f38dc0b08e48a6ab12242438d00a6a7452c25653518912121c71f534f8d8e112a9a6c48d23a54cee12d933aa69712242438ea4a6930bdc17981349fb7128c886438581223f6c1c253478042029a9a2c26100f542fe29390bea687201c4355341a3ae022a99fc08d09121ed299ec4a303323f6299dc3010415428e48990a2a6731b24070832e93171b1c4c5533782d21df299ac14302414b9e3a092e695530ce455450ad806a42b22d6c48f0b59314609d8c50a12305048484ff182823fc27c7c48b1f1d439615190e49ecf052c7b35333890e459255bc143156d36ee0268dbaa36f12248db490189422402230c65108c14c5601793149cb700c472d4f39866e3ce22e8c21d0ba14b2e2cb92ca8fa7004c3e944c588421312748c47f1d214ba61dc92e88ab7123c2ad52218b3a48820cbc4a5032d24760c8891ca077051c81d53318946068c1eb80aca4330d1490c532f81ba3d7a2ddc6070b750c26184820a88ab124c22a84b8a65b0fb4168532b87920b02994c865264f161c916532584ca020a991c175026d3d267a48640a5db00e497653218bca1c4298fc0f701854c7628b85910aa54c465c282eb05da4c4298dd0450fc54c663e5886aa62f1e7c036531585de0ba407880c2a62309dc3cb92f78f6224328e1c451122140362d884831f8d3cde22d91c29d2f0bac17682769ceb166425a4e5b85da0ba479b4d67890e499267dc51d02ce156212ac16306be063c09740ff84aa01f407f807e84ab015c02a8ecb04aa020a62fc1910a46058c0984ac18b1a12ea45acc5f1cea2b0474b8d67116a33ec44992f71cb53ee62f984b89dcf120477a4e9da01a47949434c5f98be22d467d8ac11d3a3a5a354c1ad0cf61aa42ee85fe9d3b117c13580830cde00ec23f91c318ba204c7688e910d6a015c4ed8e3986a206b26dfd2ad07324b1a62ec03b08ba3b9a560cfb91c7222d467d8ac11ed236fa560d31110ca4844560931110ca484432588b519f600ec7dc8e3918be317422e826b010a01fc32781011d3a1d2c427531390ca4c3a988cc4b121a359a987c48b23c53ee69878dbf1ace22d467d85871256312c432927109623a747dc8ac0a61f122c91c90db1acd4a8e2c392a2a60716844e252f981ba1112792c8631d9a21943ff8f24a3fb122c8fe47ed8fda20028bfcaef10860fc238cc0410e3144b601f83e2a0c31e744628706a097125c8254eff925e38043e586ea9d3704ec4b1488790b2221c2db4e918926113425c420180da002c100453f89be14fc7dd4e038912193c256489388b2224a45acd671dfe025c45a844f1d22273e243917e91d70a1c89648b59ace00b477f8097116a3a444e78e5b011a1ea476687b10f2e0a0c0f288eb04ee09cc1aa8287239636fc2458041013a20943c68175023a142c05781371c05273e016808d0b8200f421884830e36312c43289c7139e183408648b59dfe025c6b388b50506262245ac487083e170401e89c70862120c74d871b139e183408688b520c2219277fcd6708b24be47488eff1cb6224e2e088929dff11fc22c8ef51d3a1234016808d0f621ea44828ecd092a12e4325866f0c2239d42d88eff047e3c342188dbf050e005c25f52f99ace116423f8493097219bc73a93030bd6177c4498e5b050a4be2981c493088e017c6df924526054c362d8842ca61746243d653098af241440ae84dd23454c1e01d8451085d4c0e24a93030902498a8b4c48b22d24592982c7ff04e54c0e71c8e9b23421eb40d48e39005a423a980c48b22c94bfe24a84baa5fb01049588efca5f719bc25e41cf88fe014c806803b08b6477c0e7807c9da319a422d847f1da14be611f8972a5ef00d422d91c30b6202343d882c9920a1fbc3cb861103ca45741648272a5eb125425c52458b2a491279cd2f51e72443a0f6c06303d918fe31c863f08f9376636c870694a7294c6ec4f4581123d1296fc3bf25bd4bc6044808725e14bd634d82fea5e720b47ad52f19a2a05e4693509783ca425c30852ef82d24b82976c25d04194bae36c8f5aa5d31d0c393c6d50e4d459e01b9166a5cf1b541dc881711da1c9a972cf0504e94b8e38388811175439624890e511a14a5624892949d833b0410152818b22076a7b3c51125023d9c04752e18e26155a96fc6dd0e4d4b5e96b81228097012402587f2a5bb134c96dc0b301954b6620e8f12860f0d1c35683068c87123c3214fdb9fb61eba8e6c66923994b5e231809ca5ab0a1c17152d3959a184a968c8ed0fe911060d4806c81c7038c2208f5ea59f195425852cd84620b02965c735033615c2964c34f065d4b1e0ab808ea58b15dc2b852c3859e0ce416852c18af212ba95fc1e51dd94af638a8692a567145c24a92b2a57708fc16952b98afe) (ReplayFast.packedGroup 6 0x13c661882b02f70f7c0bd81bea89724ac3d690450f523b8c01a848d282e342407a8aeb001202cc21c8cc309ca067ca2554ab8a16520c64e8cd312561ec43cb8d050a22330ca54c4a3033e529e0f2908504ee0a1c1aa935ba6b602b24b1c7130b1e15449f984d312c6330aa52c92b0f5a41140a7803505fa2bac066800f09a63b042d8921aa947392c04654a186aa5132a4fc0b31bb95276291819f0261260e4c192a51279526e33884baa933185410183792899525e1ab944ca92b14440a0872a870f1bf41c350dd80624372a0fc6fb283d4e8633784b8a7030e2c9c08616a163057c450c7050a791ace359830c913f1234311889f11421ffc42990b104e536e638993a0839f073c6dc47f18fe21842859caeb216609da98cc58701ea12a498c8aeaa92724ac62588652475524601d8f46a91f00d4048548d90ca522e3ff9084a91321a47e25469a8d202326dcc03b08b636e2a42c64f091200d49a94aeb806e0544a424a69957a29a40fd8aeaa90f0024a42c2fd0185520e0298c5c8f4f104433687a6a9030bf41015469989651a286dd0db24713b060ad82fd1d820242a3fcacd280551f616a85fca253128c8944b5196a22d3c19754578072515a2c5c58b0951194e2c58652871f0e3c0b981309bff050c6ff41e1882216740f0533581664cd2a3dc1370262058c8144395872a04d2a3cc71327e54af638692bc871f04dc098838f07260b929bdc16726f551de0a781431bb551d68eb808ca8e70d2c0834cbf82b6050c65f438787ca0e1a127c24f218d45b6390916c84b702bc62f424f84b6093c197490f82f2243c9345471871e04daa37c1fb157508be115822f065d01a60fe800900d2030a161c319058551b61ab946ca83312542c6941885870c5c161471f8e3e04c2a36c463156951ae5d28ba90d25392e2438e4a8d5312f4a2c84810b323bd435489daa7f3122c91693f9013951a64329238a8cf291404554658dfe14f2639c58d18e523ae908864b11d54fe62bb93f891d7482447586d2a8c70d440835461a64606ea627c5c5189d517e01f843aa8bb1c243c35453855a514a994cc4b2651516e2c984bca8b31b1c3618602a8af0bc417a8208a867101ca19545582ea4492a29c2b1065d514676a861b0ab5513e40482e295831204560544d83ca09daa25c58f23515126336943ea88f04f40de8f319e62022aa22c27b04160b7c20390c8a8871b4488a4f1b80ba3c6a0a4c14928830d5c13b800f024150fe20382dea87b436c701438b8dfa0f941c54fab8cae3eaa3a2c7210e8a1d1c3a489d2a8771fb48ae4f3b882219b479d540da81a3ceaa1cc60b08f950de0b081491c1950d62858136a867097c33682e4a8631bc41d3542f8dfa503a99dc27b267550b64348e0285bb101416e542ba822025aa14d38d26792f9e5f28be7065d509e37d940ea84b09ec16f542382ea1c92a10c6572421507e326860ea1270104849541d8d8a191aa0dc1431b0d473624b91cca833145c7d654178c9a5042a0ac6572811504e7718d60a8231bf47a9540f8c9a184aa06c2e1080a0a0a9fdc40527f5502e09c89088f131b0c3628788a813122c9a954078de2018e390878680c319b424e85d700c601843998256a80b193c30954038c9e1842a00c28705bd4ffe1518eb480c719b403153fd8b62185285fd0bf026d167e2cf84bc9d6b3ad4046489d913a3dac3c353fb84f60b9293bc16124ed402e2eb91b880c712742eb900b0c06018403186d1065e1cce15887330c8d4fe60ba81da9e1f0d5c0a492e51e1d4fde24085990cc94fd602f84448e571bec395443d8cd610f235ec6bd0d7e187a9f9c51d02ce155a803c4810b32401a884c4810b1a44229f8c14301154fbe32b8f9ca67f193c99f5069847e41a48dd53eda4ea4ba43104f85801e078c7c253eb827a06f29f4c19912014f9e0298ed2a7cb197c39884090f0d4d16029934521a14d76291935ca7c705949b643c7878e0e4444e53e182ba4f7e37d8f42a7bb050c4845151a2a23b829c4d3890f614f6e44d89e123754f660a7911683df07bc014532d8cb24cb29ebc51d026d4f562448622a7a702d405993b0a7a309fc4c44ed380723b4a118c05f093e111c8e5823123c94f3e07b814701891ca62c885170e514f361aa86f107514f2e251819901594f267e68574a78f13942ba53c58af24f0e9cd91638c9e12248b151fb8af214448fd53c18d921b142b753bf851e079462953bd91823b2c04153bb8e0a053429c53b9831a47729a2c03902024d129dbc705270d3fd63288ff4a76b13942bb856ca7671234412537187c203d49b853b18a2a21721b5c6ed06d54ebe0f785aea75b197c2d053ab87c23fd29d4c235041d48f601f923ca74f15e42584feb8a2e3faa89fc517227d4e961aa8386a747197c8dc53a18b1e15429cfc885111222a23cec79d11714e761d0820ea7371444901508d864a42329ccc7310b1e1e220e1c3ed0b16070a9cbc2f105ea083a9cac00324d14e4e17e8abaa7231974996426186520c64083425184c20944197538f85120a2c3c9538d850e42129c5c7210c49232e4658706a71322949b447d18a2205343e84e0b879e0aea09fc13f1c154d5e24f9356a68f128c0cf9347026d4b4637e86129e574b44795537d8a224df29c3c1c510ee14f29c2c28f0c494e0e328902ea70320fc44d42018352)) (q (ReplayFast.packedGroup 6 0x341407a84dd0afa14dc06685070a7a1c1437d94ab1e71258ea41801519fa24ac3d6886d208a1ec4482849f089e4fd4272814f0066120c78c8cdf01ea529404b851712c6342432685890c2216c4898921a86a7138c2b941bf802a186404390c716f62ddc6b4844f093e017c9fa84470baa06fc09c8153027635c469784830a3a473c30586890dda41dc2b08132837f431c01780f1290600546b4849f00be021c22793f522b2111c2ea85db16ee2dec0df8d7109da13ac08284dd1436029c404866d034615a412b8352943735c46ba85a10df6286c92e8a1e837f520c00a8d69093e017c043844f27ea456422385d50bb62ddc5bd848309da13ac08281bf1aea19b42c79142837f127c02f844f088e4fd43268f2f02ea067c2b081bd1a5e28743f080b30bbe1f0c0df80c4a2b345642be8d70a2b315dc22784470baa176c5bb8b7b090613b427585891aea19b48a1c8090e1e1a4c3728304909306241f787db1091431e86384a3002a4564078892b0f5e1f940a781bd02ea31943d69045262a06a43d88797058a42d403a803f008a010c8a1515989460b148ac91b5216945662c48c65029e24ac3d69045262a1ebc3f287a91d9200bc0788175033e06ec70280b30242030c1d988a30662210c57790b4a28702b49c68f02a1e71ba439d4e8b9d1606f2863c44f01e2520c86f4353865e1b44302878306a617042df870b06193c662e08f18a17f07eca014f03838a06f419c83b71db533ee1b881ba93d3241443492c093cb3c0c29e46bb90ca380a1b5c0472515005635d8cfb002a27a412f8b771a7a2dec01e85c1247e137c1b5813902a204ec04b8d2f04f60c0c1b1851d218e04d21b5cf19007a48fc2699483020a327469e80f1010e42fc13d84a30a2e473c1b5819f1fb6008407190f286d7025c697816b06ae0dac4f249e98d7633ec6b880150b8234f40a9825f29063274078810509ba450c13d809702e61c144f492d913dd450e26e8153217f00bc078820b05f203343e387a5013141860cf80ac99f7005412f86bb083e520c5088cd3007a17040a7803301221ea43d693b3208a418491f84d301ea031406680b305f2330c67d820ea0c3142ca418cd3029e00cc04887af1e021eb482287b1120a170401e825f1a0a509c2888d09198619b40cf810501ea15f426e93d90a7a04dc09886f102e60e4c5034f19807a120c2184cfb80463f6a508c047107f03dc3b248398a46067c8ac46bb907e1c0c00a8a112906193c246841f012604142c380f509522194431886710d63ef443687e910721aec64f4839a906123420f864f09522194414886710da21a4452835d0b8200f45868b0903e648fc26985050a12139c67d8ca30c9e500c30988390e7e168c30f4cfb8cda163c50e46bb81ea161c0a984dd273607140de853d0a0a142419e83b701aa062438086fb0d7622f43ec4a11907e05ee023817b0d0123761b190be907f1c0c41f488790ce22ca41fd4830a26324a41cc64f2806184c36b869d110d1ff61b181368f3b00b48ca475d82ba00cc8288f430f52312c412886522851c0e019933e8df309eca1946f3805a4cfa028c57722e50056a41801500a2387466f90fd1a95014624694830a26332c86d8c94802b014428980148c3746dc56694268a27011c21dcee502f745847014015802a34f4028804702f642dc721417b802a01440188d3d008e123420f817b0876391c326852917f62fdc28980210c3602448568f4312121ea405980b50df21bcc2d993b11049186e09c81431bba067c78c45139fb637740a184d7816642b221dc483083e1c4c89f813902ce527c856417b806203dca4181051a7a025c0bd94170cda391a0fcc15105fa1bf49c0401580a2005487e80fb1ae212340188047083e459c6978523033e128c3fe94a6802b005402841bf89a6486a00ac0fb2906041486e81bf002a04e409d8d2f0062067c392809906aa1e843ff944c802b011c20f81f90c9610ec69780b30062079484b878f002a1e843e3807303f6030a21dc167110507e62418047083e07e43268d750e2644fc0b38d2f016607940188047091a107c3c7879110a22004932838b8c364212182c3670906163c2a8878709be1cbc34941f993da059c69780b3006228241d08a1103ca425c3c681fb262d06fe018809702a20bf40bd864b0cda35d41c5858907ca1bf441f883910ae2374822934d0eba13cc066417b85fa10dc30c817b050627e20bdc30d0d6e0c1c1868305068617f433d83190bb901460df948300a2135c6498b09161a327c2c081530c9e00dc24680f509ba12a4432886310ce3ef43e18ee310da14f429b80c5019a142438086f70df6143400482fb08761aec2e3879c80a3520c26b8c930e06520c246864f0b0e12a443287ff161a2c24294805119221474a544051891a193c2c384a910ca0d74a0185b50b66501443587e90f86218c07a8037083e04ec059920301861b5c28982fb03f24184442878d00a2013c0bd87928e072c3458485290c9e123420f8587263212a4432835d22565014a0186d70e0616cc9e944d7806a1234327935287bf0d5409b41bfa906334c64e814f006a2ca4596841f12561ec43d487ad0f5e24149d990450fca142ca558529090603d4a25809712c63424326940f0b12242437886f90dae16cc9e980c3018a0bec0fc84d309ae1e3467d867500a2) (q (ReplayFast.packedGroup 6 0x26c40d2475781820b1418f831d0572260413f82f505e22d545cc8c0709161d5c75a89a5005617bc107512d818246dc1f6912d173146de0608bbd225b122c79284ae9343129c06082c5063e0c7415c82f113322604140836f04fe07cc4d192c305a2197c339873d1e7226943b787670ef2269c4d489a10d4242ae97382fe982b0a3c60a496f85a206cc4b74079851e321a03bc07900ee00a27a6c4d5108130561468bb4980700f47a34b15810e46da4abc10b12ad0df61be8a7692e33b1c842496d8cb64a324abc0fb1275239e146899c90972cec11f8c228d032c9411f8c148ca7435413b40c190961a0458a80c11692030434786910cfe1a2c32988e728d6121c20f803b12ae2144432896d0f621ea43cb826b15f22e74459864b0cae193c5de8bb5210a20941438971172a0224a48803f0e6242ac3234971863a0c8408781a50a2221345d9496d8ca6023c09e8c0292af030434786910cfe1a2c32988e728d6121c20f8c4b230a300a473c059007652442288f4d01122d244888b950b6204f404787b1120a500c47a8bb48ca703045a48b11005a02343d681a90ca612242438bb5174a44b442d4653962242d4912803f005a02346258865062a0c8442d8bb50206193c32980f1129e19b45de40c1891603044738179027a4c9c43291d510c5239e06088e7083e01344b6903712ae2c4a4b6c0c12652300a4abc48b05e60bdc98a8139011e1ea4766809d02ea25b2473c0c111ce255c81b8b1292af03042459315027224ac3d487af1d9a1f944ab800d12e23d160ba92a291cf030447387a91807300c98a8139011d300e8dd8bc9248609ec7cc8bce91cf3b3424582f305ee239c04e809f02ea300c7a282a311ea2f927a2c0591e89239e01f800b1e0a0c74190949101120694139809511cd3d1604494909807309c5e9497185e60bdc4b6c1370a1620924abc2f305ee300a49cc1e5123700dca4040c18182122c5a7931901124c5409c93170fbe4a8a48cc48b2291245e4319326921704ec95140c1863a0c8408781a502f20bcc0608b6b06ae25c2060c13b01820c74190810f034a16b60bc895681830c74190810f034a05e418a80c10b5a24e458540c1862a0c8417889170b0e246c7a28919020e030448545ad92da09ec5ae81e5006e16b45b78059292125b60bc896ca62f3b3498b531982ea0bcc17b8c27169d4c5e810809d161600fca4853158a464d2296cd329125544de89b87a8a06f00b49374c03a06e02725f5c4f909552c563408b9910962d5458a803b04d62be45f591bb0f621ea462587971d9a219496c88d118054b66348832111ea2fc47e6912502ea50849168c070aee457a57cc2f505e22be258ac84b05ea0bc458a8beb007a170412f820e962b2d5458a802d0d022e64425848b03e63e343d487ad189623ac76681a910ca1b4c9049211050e08d432582e3050650842038c0691d700b424587a90f5a312c76681a910ca23aa921c25d28ad1a06425868124852ffe09c815d02862ffc8da8bc2a487520c58a8b55005a490c02f92d8a487520c58a8b55005a490c96cd4a317e1490e42d933f18051a06340884a8f3b053c49587b10f5e161c07a87970fca06f40ba938d20291a06340844f2496161c92d4681a5b21a045b7892b029e03c485a87af007e1f943ce924318d91e7625381be8d034b642538015008e1e745c3868105661e7c0d48ee310ce359c45986570b8a192c8dc8b8e8f3b121c3ce52d9a9062c2ca498b24a51715a43234939820603c449c4475806611d2819c2f505ee40ca92ac487008e435c8b24bed805e49ba425c84b17d9486e291934697db30dc5f6867f062a1a4419084e3020e137491a51b780a6524281bc175184f148c09b484b9096163c621884b17da15dc32b929d16c926c60b391b49147151c8da484b97da212c2c388a2935b1a846ec48a396ca2fb4451813907b6416449548a392ce055c09e8c37236a2f2a425cbed16ca40dc613921b109630dc2c0815712ce228c4ea83a31319228e17889ad05e626c41d98b6517da30dc0ab89671fd21bec4514fe98db2210c4168f5b021e05b2425cbed16ca40dc90d8c2705e60bc42948587136226b47f486f10db21a841d48139236e023c625886524aa212c45152558d160c7439e87510e8612bc4eb84870e7623d46144fe993aa1c4c62186571fd221947d5521b8b0e26e281bc36f206e2fb42c382f305e226c41b889aca36f2fb418a8321163e040c078894aa36b14749a441279d92049a8cac13d1c0d45ce8dd8ec5280545660069202943b19b427684eb0baa176c50e508b8b62422c2a85143815e00a2898c89110ea184429b90c78b62134c21948a182b2228285fc70b1e071e2c3c386d10e6a0cba50ec8090b1e1c3c349872f28b909e63788f52837f0054a4181bf143a09e4a1e8c9a84f328740df8489002a50f4078802f0b0e10ec255800b007e0024006804500862194431886710d6480c1ae87c30ffe06a43f4850b00ea128c1628f03027204ec696819f04f204ca781c58716da2dc406190bf1e0528760df8a1d287a03d4863858724e221ac3f48e8aa18f520c09d8f2f033e324250fc44f1e3128760df9483020a03c424f844f27ea161c92a8f2e94374474062496382da24da0dfc015290606fc64e8cfd0066053c227849f12564fd43d687af09ca41144368f0112c6) (ReplayFast.packedGroup 6 0x464e24391929dff00bc2bc80f71dfd4d1e391895a9deb11fc22c8ef4a6330fb445a5317a7fa2442973c05700aa020ca3189daa5bb1264820c66f08fe410233dc68d0cf6138a95ac47f08b64e82955c459209549b62cd848108b2477a890c491224149461f680fb24a144160de91050fc12e760ec8b9d03b9167e22f866b0b3d498e6ae86511af5263e4c889950c1a263a912cf59245d48569ce820ca3ab18cc1eb873aa36f006c010807e803b008c00e807ea30b1d7415d515b8d223f328a2c8571c023b92896c14308e943be0a78f339e6624aa855c35523a141761468eb4a08f05cc3924eff89ba3bfa81cc49b00b2111c2f2807e9f1f1edc42888651f1d402e22d92449fd7116c6954f8fa8a248427b1cfdb033e486c02e8e0b1fb13a4e3288dfa9a5712549314c8b83224772643c19f0ae124b62cb892c984b1bec3094c079e4a12b25f8d05d0fa92f9632d92ad10ca2f261ae8dfa97674b1c3d88905200119962c9866497430a34800936f26592e761a58108973312248f14b6b80a602925aac17922492c8e04787b1120a1852582c6ab1d251fee17f87fb04912ad635f85a3273d036e06c80db014d296e6b181471a551d163a289d693bf195c45a49dd8a2e42647b1884c8fab120c8de475d9e220f5405346af807243bc04046878296022a0dbc499097506b635581ac83571f544038ab4822700d4a0440d1a2b6359a050c0a101a2044a050c0d1014206ac32789d9184506ae24582f7242206dc43282a30eba06ac5f240a181a2028434386af0cae276461246afa28a4842343cbbd173a195c34389dd17411a1e060868b0cfe0bcc17884050d0e09ec0b48717074d028606880a1022727645ce40a181422764060856717910286060848b03561edc432922d0aee04443d887a90f2e3b24089809d014205240048041050e3d9c79d8b3310f62c8a089c691064205d439889010ade175c7e64111891606ac3db808d011e00140008007013a044408986af04ed276601e825f15f11d76625848b011a023c003813914b506ae625808d000e4612068c75d0c96195c32780d1006a02346258865245a03040d58c8d13b221ec2bc8c8693b315dc01a808d0f5a4114060868b0cfe316c4ec89df0e3a120c40e8be502b60bf40598feb0195277e060857907d2321a4eccc5b0aee030409c89d90ace15e45f28c870906145c2a882fd25b9276609c8c5b01821a2c33f871d103a2f9417e80b311d7032c27f80c2835700d40468c4b10ca48b43d8879703e603048428287035627644ef8405050623aa4efc035011a1ec43cb8c4b10ca48b43d48ecd210a0a1c06081f3035627643b680410f5a06a4904823501ca4fe416f828302d20e8c4ef85791915277e91685771259276606081e504ee2d0c2bc8b33103a21ec5898357164506ae135940c81a31d7432b864b03e603045de841103ca0344588826b1e760b94143828304e621ec3cb8bb30f624142068c75d0c9e2ed40f28657177a2c143258035058a0b9c8dd87b10f521eb43cb8ee30352421413b8287077627648059225174a06ac21c806f048208e406882a893b3121c8058ba48ebb00d4a04875d16221bcc8dd914d176a1ec46258ba5120a2194227885b0c2204344d9c017208d1d7601a9409018200ec1358fed174a107c243875d1766120c40e8fd127ba2e524d7c05f093e111a4d4c0051dd9269e24586d28acf148c17982f70acd268e250901a934310241d3499d90d249b24cdc7bf21fd266601f903892e708fc786496f810e0bd417b92b4903b05948da468785e60bc4202827b07491a065778842825f0bcc17b812e8c5f1cc45c74567832204da034c00b00d104be0b1812e873b3f0c16741b581ee41a2060c1b5162a0e748a280c10d020e7432d81b5248212c445984ad021a159c7e28bf08acf1214043805f23963cbc7a38287005602347a987b1120a2a9c30892c305a20b3c34e86870c5e112c40e862d0ace11f240ec2f305e226cc4d789d906e20bfc454888d103918be17982f10c5e18ec4d989af13be0dc48554687807a212a340c687036a0304162896f23960c540f9831f04de0e748dd8c4b10ca196c459868104fe25ca4b7cb1503691a1e1ce91bb0f621e5c9c6439d81820b141ce831f063a0aec0da8b150182196c0da8b551616472c1b58b6e873b030432d81b516aa12941ce91cb1e222dbc029836b16150e76060865b058a2d5417982f1050e0e743438b5d04fe42147828891101a184c4f182d10de24aac5b54687818206d4043831d062a1a1c19082f7007a08ac8e0805f16dd0e7617a82f110ca21a41ae87ff154e184484282cf0b622d7411a803d041d06d606081b5073a0a345a4439d873a2e644b788651896023c8f08139262a2e524b7c0c1073a196c7e28b988eaf22cc5d2439d81820a340da41b7a37e0004a0441b58182196c06082c5063e0c7415c89810502268c3ab8aa710d225bc39e84b113420dbc06082c513020bcc4cd82f113320c542c081b7133a0e740da89a7135226b44d2d21525bd06de4d0880d1d9a203c62581b70366023c9098b4892df1d5c4d0880f18960304162831f063a0ae418a841b133a25bc89649a1901a3b344078c4b16aa3e3c5cc496f81820fb40db808f171d1d5e06082c5063e0c7415c89a313020a0419082d1059e08d44d0912d0eae4e442c0896f1916)))) (q (q (ReplayFast.packedGroup 6 0x4a344318219067e3b34122809d0fea0f040678820823f1ffc0f288290f1e047c13b4beb8082122c3d0885110ca405c5f58438a32b33b40ae8c9694bb05d45b54a599c7a46546b54a5794ae29642988a5c9e6b4d8c79a8d31027634fa8a3c6590cae39fa6aec6fb1ab944ee34284e2a1a73b343e04f3582a63cd2818c1471a5137660198dd89f63122c9ce455988f600a2237c46f08f215627a0c32b1f61017602e80a69bb3057482890d301990fce36c83f31bb137fe3bb84188e9b1d3496f4dab88d211ac2b84a5b9b56296c0ae8dfe94b736ac52d4f21802a3342739cd41002a34ea737c49127fd2b1e56380969c4b11a422349df93be025a3c0c6c30d8a1e026f7c17327ae05aa6d5c15b028a3d026a9c705164534ae02e913a814b017415580a487871b74476828f0785339e01784dd279d07668d18ce7206238940179203012e39bc6d58041091603dca2b8ee5212639cc3d081750b22312c6a98d2b039a37bc09c8c8b03b207741a58f209cdf480c04b90311c4a3d848bc8e6f228e008401f90311c4a475473993b91aa63a246f7503f892a165423f903ea5333eb43cf51a388ba4a6413280830072468a94cc285131140c66a99203012e40c46a99203012e4a6496c8daaa533354c90180970b0e3cbc1148175033e339c6f780fb005a511a901d203297a39ca901d20323aa5292522c02d1489480e8ea8097092a480c25b8593116a1bec2949298a407475423f80968c7311dc2ba86310c720f5c2c9873aa3eb182423e51d5a612354a8d1ced30b8209942b98023213e083a8b1c0350bd1457601d909b00fe0d3c24d92f9020d44b62319204a0c7164c83150f38af61bec9af507f808e3b7a82bc279221140c6a498e6e9d1333dc8964e879d9a209404e850b23e93a0e247922f2186139473ec477213138be8d0815720ad24662458f252401004624581792122027400889190f6d37e63ff8829051e40c206dc4a500a602a403e807f0eba036c964479985da0bbc3cc4db58b4220e2678c5811f224592623c73507aa15c22a5c54b073e1c6a102c03100d907fe102800503fd310e3e787ff288116ae2d581f098830d7430a47f1893211f2085c067021512ee3f8915c835706ac43f43f7892a16540cc91291fb212ec1fb907f1f991b860c68f9a8c6b480c8b141c78c6a11746788e870c6a00ec241842f09c2137c26989111aba00cc6208c43038e311c7b493d3296636d47418e8909161b847178175032237e405981431a561ea43d68ecd208a449404e80c51cfa00fc072849b2642111a717cd5d0c6a31047b48db527a63a0c6788e870a2e16442b8856f0936037c73e91dd1f1e37e46258d2a8dc3311c0e38c4319e23a1c31a803b090610bc27084df29663a2462093d31d0624442d88d5d1f121b84327940b0ef933c631a8c41296e4f4c741463599e2357431a8fe31b6918d66788d5d142239f48d18e871c5e31040e389af093e017c2c88517033215c499891cf0c6a43ca8d1d1a3296e3a0a8d1c47f1c5e491462050fd816614440179480824f049c3e04e2f99e238bc6ae41db8212076a870c64b0c8538be50894ba9883468c74190fd1c5e31048708cf09883468c74190fd1aba38bc6208e870906310c0e38c470076244421786b509be50f4a598e88a1fb3574717892b1896219487e8cf10b0e114425584871cf943f66ae8e2f12561ebc3f287ad0352053c01990fd211e39f46da8f451e5d468e6208e871aba38bc5608f1b089a52b46784c4189ba38bc6ae814f18823a0c4958581234531062948e2f1aba053c6208cf101e24752620c47f1aba38bc01d845b039e310421754bd88b22b02a5dc44f1cf952e6a3f9270a96f4c246ae54b582a63bfa8c9c047232552ce7c087d4988b3eb423b864290930edc4244c419b6a3a1c82887af1e021f943d690450f523b3401984d302a63114620904d01ea15f400480b1019a481429e81bd038a118c0bf837f0662027c1f7884705361fcaa58c58d295f125425a54ada1fa39f29f8c0f51d35483e02691668a4f108c0f3878c8a4b149c2928f88a3ab4684895c7ad035241143755065876e419283fc6890a3e47542b843f78ada15bc29091d487e7483c7ad430f87ee0c3c1f9506587de3cfe79f910e94e30ed41d98a709fd7107c02390649de300c477849ad86f226b278dc4831fd534ae01993f084a7094c78d4bff883e44aa230c49108c12be601e8af895831204695472982aa2ffa266c495158108a658a82288337066c39440df81be13325fcc0c117f13c1e2478f069eef00dc7bb4543894241fa29fc5430a7d1bae01786ea86074e5c18151178036445a83bc47720ed52ae374847ca94b116404b4441847e00b48dd8ec30f5a002c220549f8afa47b2522ca45234152463378e90a903137483e9119279d41f62bc907ca8d700ec2e082650866082c84f8710a8bb1ad42715457805e15e4a25c0f7249150ce3cf8ee4a84300b472581cca81f3dac2b753f980824fd61519226a187013439884a10c8a190414385c521854f7625280a9032e428a9eac64f27a94ece20f93b29ef712847bd53d99bde520c6c1531398964c4a9e9c47f201543460cf8b6a9e53014c79490d0a76300b4725539f853246fa9cec4ad22c2405a030c44f00c14e4632d9408a703312c432810ca6df00b49a953498916231a4b6c23f12d9) (q (ReplayFast.packedGroup 6 0x130432581b3022e06e41b781d103e60a14166c2f305e2298c530837106f229949af89f483a304e40e88af916b9074604787b1120a2a9c309934905a506e60dc81d1051e2be461141d1818206e40e8840905e60bc40f9828f170e09fc01994311ea507461478c5a837306e40e88af9182507460dc80c1034e1cf418f831d08120aec17982f114e6297c5388a6f06620e8c1f88a75108e1a8440d82fe83730c7c18e81f3057609fc52f4117822e0bcc17883731e2e1dec4fa81b906f20dec51541b985e60bc453b83831459045e39e82f305e2045c0dc8a8314ee28b43b5877b0eea1dfc5458a8715122a1436a869b221e14cc97141b9822e030439e84c10c9606e419b852d03a20eec1df82cd101e1ffc1be8a930ed62ac21bed0851e710cde39e87750ec21dbc54b874d1525074608b84c1018206e439e82f305e214b41be8337221e3ce445c88bb10320f0c5328a95075207421e1c73d0982192c204876b18b60f0c55981d114d90f0e1e192bf1f860b321bec73d15260df4557876b118a2ac447687268a5b1cf43bd8767152e2694296437d95261dd41be452d8e7a1dec3bc935f152215e44d6437d8e7a2a4c51a8aaf0efe26b42998aaa83730bc453c840906f9045e06081a709820bcc17883db022e29dc0dc83a906fb316c18f831d05e20a3c15d8a6e83730ecc39e87610ede2a0453e833d06fa0fc208bc3db0182069c39e833103720ecc1f888471086211440d88bd105a23b4440910f022e1d843b78568822f1cf4260831f063a0c5419082f305e20ea462d84890a5a28fc4d691b5124a28dc5e78117270514b629686d903a23d6c0a38a288a5b249451b8aaf27061de42968aac83a31a840e882fe83730bcc53183db05e603040d381b915120cc439e85310ece2a2c9748903238d14c617982f107521cf45438f3903a307cc14241b986621cf43b0876f0db906ce982873d0c960bcc17881d107b606cc0dc81a70a620dcc04b83a90ec21dbc2b283310c3a1b765458a871e7e471a30ec33107660fc44238843117a23b48878569a5be2ac22b2c2f305e229dc53e8a81067a471c1bec90325bd0dce17982f10aca0dcc1be456585e60bc45158371145914c609c8f4f16ed06e60e88bf907c2025c1ed84c118fa4c1432582f305e206e41d487130ee631dc2be8153146106e609c8530836707441ed84c118fa4c1432582f305e21bc49a48097075204e40d981b90a632fe418a832116ee4a145d68b1512ae2caa0dcc67f0d2221ec47c8c7709ba165c54f41b383a2187498286dd2692025c1ed82f305e21bc41d485770f0a04e417b8a9d0aca15a409b8bd9016606cc43d8c7716ee14c4019905115461eb428187c483670c541908bf9020e06e40d989f08c3b130463e93050bee1d9c2f386dd2692025c3b4887b18ee2ddc295853120a2248c5508aa50f5218744124769862a0c845fc8107037227da36ec3db05e60bc43789349012e0ea433f83150d220c8447c8bf90372041c49d41d1a60a074436e85f70ef62a3236ec6dd012e1cf433f869105e60bc44ba8a7915062a4c36c910f117222ec44089ad0a5227cc54b876915223afc2718a8e92eb1cf417884090ed61dfc5fc897505e625f4350910f117222ec4768881145e298c5458a8507361b5451685330e0d28be4d6815314720e6c5178a6c947328e4517c3bf0e4d1b7604b873d05e60bc49af8a2f08121dac3ba8bf915662a2453f8a6b155e1b741df839b221e28dc45c813b25e528be9af80970e7a0bcc1788a6514f22a0c54a8a930e260e8c3b0910f18ee28bc54b88b9028e1b741df92f283a34c140e88a7b26bf1dec3b78a9494f74c140e8836f0d1619fc17982f113ea3c5c54a8a930ee61c74548854d09fa2a3a4fac73d05e60bc43b5877515662a2453f8aaf0e9b1d3488749f391da4b7a0e8c36f063a0c549af877b0efe104c17982f113ea29dc53d8a7d06f628ac28181d113e527d61bc8383150a2a1c51681d10a0627d29afc2f305e229e41bc8a82a6930bcc178837506fe29da982c4c10ce5485e3088723118d483e58a8baca3ab3b1c91351898b623cda8bfc96f007a30328abd48b101d453e01e939698e30dc48bf4c07913627844864757883e123c90744c18c96198c33087570cbe13025dec48b180d2e968009189112913062608ba5185e2ddc6418b2b175a00b47c687b10f5224145538ecd1ea6400437e8c77012e475499682d1242e2fe41ed81750b2205a40ee4ba5974a2e3c5b28b49161601049a48ecd10c64fba5d2cba5173e2c7c245936e974b2ef4638802d1f1a312c43291c127222e92638cb11164a01346384bbd90b600fc6388f8d189621949b7848b27de2ef2638cb1109160a34463905d0f6e001498244c18c32189c2608b7718c6284459544c185ce31c45b78b031616107c243804701a222cc432886322ae0d743ff88291dc61b342d186130dae10e4444869d09822212638d14f18e22c94998c033229931c67c68c4b10ca47049f78c70a29f30a48a78b1e8eaf1d5c990c26515f14b262bf9001159a48023abc8f50cc2198c325803b0eae30bc6318c19162a480c5d64757a5921d5c04380531e8d1d5e4868c4b10ca48443ab52f98b0a071a964cb6516de2d7458a8b4924070a344b888daa3ab0a345d651a390b6005c227908308da18242178431098e3e22122d1bf1f62) (ReplayFast.packedGroup 6 0x3040328567169d0196032826f169200ec5858047007a2d740158487083e0bd605981e51eba047c3c887b7100246b404e426f80ca005c8bc80c080cb0bcc4ec8065010e3d1c01f8b5d04de2dfc17a853084df01944ec8b5d010e3d1c01f80c1063e0c7418a8321090620745a880b329062c2c0188487083e09bc7ae42f5890e107c8b3406593b210dc18f832116920bd403280c1009a2d74243841f00f20c7c18e831506420bcc17b845d04d60e0c32b8b8f08223cec172828703ca0a0c8448c5310f605d42858b7f026e14445a84383806e107c0608079063e0c7418a832105e22bdc54c81fb0ace2d44059909685eb2d2402689d916ba121c20f831f063a0c5417a832105ee3d1c2ac808916a231745858383006212b408f88648707195c5c7864f170e2d242438079218509be04380c10d1e1a2c2858fd3094650e20e8c1d104de2c7c6148047070507460e883b9173d07460e8917e877309bc58f804107072d940e88c0d15f208d462b42d998963e3216bc31f06420194601426f83a24c8460641d19ede0742101c481296107465b281d1185e0bc401a82d7011a1ec448287ef0f2e080ca3781d1185e00d404687b1120a1fbc3cb82030b620b5c0f9831f062a0b64a028c3d210a184c1438657038e0e0c1378a66870701e47e3846908da406a16cc5b100f21bc44c742038182079410182770c2a184416c8657038d0b6617982f10de20de44d081d885af30bc227845d1852528c58f41d188b2074461b867f062a1a4419084e309ba204c01d8b1f021203dc50041d188fe01e4a5841b98df6071a03cc079070606e4337831d0d161304336873b07722ddc03c81b9290619bc32583830cda0c7434584c10e7607441dc8b2b183200c4641942b00f206e433783830cda0c7434584c10e760b5c1dc8c63002a101416c82d526790b66345867f05e60bc41d383a502d21c5a16bc07903720c7434584c10cda1cec17982f1089e472c4d782d705b20b542f385df14ce2b1455d8acb15c22b7456c81fb06e21d1c79c43b9a9060ee45a186f3171d0ee6a41861b07722ccc3798b7e8773030416dc4a30b2206647da41d193b201e20dcc0790cde06e45bb81b9175a07441c180790c960a8c16d8c19066f23443cb87b123750b6e12e9243066e09ec2d880970c22224444d8f0513c209cc13a800506ae49dc0488bd918ee207439442118f663e320e8c383037207445d68b771efe2caa0dcc3b9070601e432580a1042216c40dc940284232d7401e914f05b608421dcc0790142192c1c18079169219b45c790cb1f450e0e26083b907062cea1dcc4c103a231f403c864b170e3e343d88c4b0f2e21944598c6d014225bc8e5803d050e421461143838982074463e8079162a02845c341d18cde01e208bc2bb267901e60e88117063a130418f82bb250e0e0c24c864b23ca12fc7ec801702ea0efc27e852d07722ccc03c8f8d0f62241455386110b620f0a1dcc5110296074408b831d09820c7c15d9287070614cc1dc8b3a8a670e0c08b84c10c9600b47c68f530f623d9c37d8797001e3bb43358c8c8a5b045c2608383170e2dbc5bf848d083e14449c186fb0a5913f626081d10706045c18e831f05764a1c25f80170c960bcc27e8531a4362d3a296c66b171d13f617984fd24362c4a27ec31f063a0aec18a832105e63e343d88905154e18442d883c3051e486c5f343c385ea0bc44c082cf275209fa1dfc1d10982045c345868f0c16021c24085170fe10ee6592841f091a1b9a1c1cb6503a2045c260831f063a0e0c15d928687070e0c3259155163d0e0e0e88b15022e19ac0e385b10c962c7c016847f08b210b426993e1282230dc0ec89b1179603dc05981431ee90df67c68ec51dc1074608b845909820c7418f82c103a2267a1bdd1891dc10dde22f899e86a709fc4c041d1982a30f41518b9e83670a6424892ae822f0c7c08b83150be617e40d9826f0cfe1a4478c8352836719fc34889bd09c649e208bc4c10c9606cc0e8811706ee2c545da848b095a3c945da4377962a380c4328c4b0ffe0dda025c4891122217c35e889b102a3b3414c84611dfa0b4496183b922b2012c36d926a86ef2be44868b5d11a22d221b9c4890d7a3b3414c84611dfa0b4496186d50772012c935433780724e5a187c5a306132224166c8730b6d045e26081d10366045c57c884b059a00bc11f933f16b90b3658c9485161507460d9811703a22cac11f82cc83a3074490742cd95f230620e8c4c118fa06cc248829915f2306401b8eb516ed06e6482899c8367192c260867303660dbc345867f05e206e40e88c370e3a1c140af8a4f15f22b0a0e8d1b5179605141b78b6500663d0c378828106ed06e632584c1185e19cc0d9836f187a030433f831505e60bc409c81b9186e167440e828117962d940598909006616c47a1809106121bc43d68c0d15862ae48228a6901961dec27e8abe83731c140e841b3985e03040ec887b081230dc0d9813902c62d945e5851120a21ebc780907c836730f461782f305e20b3208bc4c10c960bcc17893050e7a045c61e8c2f018206cc0ec887b081230dc0dc82cd87521bc40e8d405113627848288b648373076406081a7160e0b9c09c816316ca2f2c2889051121200cc55b87a91e864e6c34e86d9084610844908885108a0c3a0d9d30506de0a041664117a60a))) (q (ReplayFast.packedGroup 6 0x2414240859b08b2477c8258b97172a36146c5842d231647da28cc1b5028605740198e0d0a3237d407b808d0f5a06a43b68d891dea224c7098deb0ca208fc78691d900d914660ae81b502863834337814f028604940ae81b51c1a09be23f826e836b050c0da815d00662f8c5f08a5b029e049409c85190cae193c32d8e151c2637d42038061217a381c6c484870bd215dc3b24519828606d40ae8033029e049428c94091b1114668a68f611c0d10b624185190a363e2421684e108e211dc1b385d50b5e008c2234765811a1ea4766848b00821db494d809c836b03dc0198765007e1db40a1814f024a06d499f91791b1506d607b814f02860494019815b0eda02343b28c4b1c9600fc4328769036a1dac04384a510b62f4c5ea8de70ee700f47eb85c10b7648fc3b7c36709be3e048e7476b90b636123b4c769203a360c24185910e524fbc6c647699b02021c2418517279618fc16d47678a2e163c4ee85508ec317cc03f474d8cb62ef23a5d157059d1d261de8f5b030a1f6c418474788fe10b2394c51725dd1c76245809d0f7e4c02373c66f09991b7601891968db7148c09842f5806e0bd236ac66304d61d2c12c46ad89160a8c75a80050002475413946ab89a64c3234dcee11122226c76689e11dfa0004046468f807640e2317c23f0c5d17467cb9200889713ac2254541892a147c23e4313894a1502092c1251baa224c6ee869b19721a3c6ed84870626011c2e843138626196c6eb469b824a375469280390626375c44985c108ba3c642188ddd1e6a196c9c0808e8d1f1a3c0928dd5007209947f64691a7120232347c1251baa34944498cb91f1a312c432802d1bba113c1898dd70cb6380ca048de1250635f21cec39d257d18be32891408ad30a6432d889111362414025885f102a21a423082d10e9249c2092cd250626375c01a856919723e3411f87ad035218bc6f08071024a00fc42d8dda8c5f0c4c6eb856919723e34304c7b10f2e4afa2b4c6091bc211742b44609806a0c4c6eb88f51bb618246ee865b2299182647a8ddb0626375c0e792031af915a601a83131bae15a46ee91bb0f62312c48288651dc24b3c2d889bd0af2377a2b4c03b0626375c2b385b122a10c4e1898ddd0ad232e422e803b0c5e3754a418d7d178e2f0c6928035011a1ec43d489050d1e120c4de842f0b62137ca018f891bc2182447a86630b5a376a347c5691972520c6be83131bba34943178dd5006a122c6ef868b8af217a2343d229020d19fe0728dd88c5f34942b48cb9062637749848ddf0c3b117478c45698ad234922e8cedf09591536020843a8a8f101c3c145418a8e15042a690528b5b12843214569805a023462585691afa1e849274569862637740168569267e37822b4c02d011a15a43138dda8ad30c4c9d88ddc862711641898cb929222f1c768866f04d64b9c62e43138cde11fc77c8d7d2922376c6928bc1178a0c4a29fc4e10a7d0c4e0168f8d091e1db43d48eb501de03f4766829f05360c4c8be91248acf11fc22c84308acb26a404645338e0a4272127c1ef0d2502e605c824e8a630ba41db8edd0a5b1a841bf82fe89fb1aac71c44c18d5a43121e1c6ad068e0c2a1dfc4c715910da61cb836887731c14a02438384d63fb212cc25900ae01549de425980fa01fc12c8eca862b104449642f7891a1d8a0c0c0b31fe104be15180a1806a3ad204dc1d1013601960328181014200cc01d89d908ba09ac60c8083025e039404b82fd02b602443d690450186033400784d323fe3b02097c065030202844ec8c1904d611740199483175a0c541908c5d1ff2020c01f8c63020e107c24782f703ca0a1c139908918a620040ba8791025e046c5ec40a1a906028217bc26b00f250320c0c03b00f2116c748881300f219fc18f83150d2209ac35484e28137060404d42f38b2612d20c0c45903010bc6288920484df165497f409b83a201944ec826f01360bcc17880c1267e3f4c61142f183a2019404d82f313b209bc06082f101190bce0328b2b005a02344ec8c190f621e5c9c68b2b05e62fe43d681a900ca00b48e5809918c50bce4ec942918310bc63d887972851040e179921a8137074404d85670205028605080648207074403280a101362cac5d68bd9020631dc03282e7805a1a1c3d6904503b702cc673410393b23064595804100ca00b418a8321028602cc2c8808b0f521eb47668ec9208a4b5c0ba8103080a05a40ed4103812e0bf498f409b80ca03045fc8b2b175a0b9c02089d90272306404d8bd902061ea40e641039d9a3b24628409b81822eb4595804117f201e417b8175020631dc8d087a91d9a026c892809d050e318c248844f18fa420c2eb928a820703045958bf9062a0c8417889b10206025c07882fd12810bde17982f7184d0b9e0608bad17f20c74190931517b2069409e85ac84df00b401a8b188307010485b406580ca2ddc22c806516ee060623f807925e9019603280c116de3d840328b6f1ff22c2c5a4806516de06045bf802f28962d24020848b03064ac404e41838aee2d24020817509363ed421d85850c5e2e1a0c0c579062a0c74190831f169209bc5a8916f0306060424584ab10ce06a40328b6f1606030417389d9089e2d740189249241208e419f8823111a0e0c3278657170e17445c785d70b2e2bea1c1c079139509be2b380c080cb) (q (ReplayFast.packedGroup 6 0x3c441438f0d04e20b2c32e83b318e129be020848b10c6219c76681a9013e02749049017053e0a6c0678eee8dd734ec9848e3d1a76170407b803d247e134c033810509be3f5c2418bf5018229bc71388e11f1a3f843d68c4b1b2a06a482288650dd64904a3b8e3f0a3a12947dd4a6f81ee29bc7f08d9494df00f42e0923f09be3f5c2418bf50182021c5368e3f094a16ec29f8313060129b630c84a70de639ca1ced4831e42335a177c28f047e0e72176c2ed05de1e32126c6b9049929ae822937e94cf1ad47b241d58a220752532c4dd1141298e93d846323dd03362699278818f033400180c694c3013424790910006436252fc3d7045d2186019814301210e36430813d0719218643081248ad315a43084a5b890e3eb490e4a4f90c622ca51fc31b20bd28ee2888fa4947323043024a378a56209251ac64f1ab528c636186c50f0528be14782a31b5d28b67e680e10ae11b3e3678692945700dc7604a2988ee46ca281c13d0a05089ea41822687ab05a41ea43158cce0c52394c58f0e510bde20f82f693ef1264a4d49f5828e43f24f9c033282d27c624a906293bb170492b4777890231ca2a5c7770a95094e15a825287d3116c1f449db805a3c1a4ecc64f258926b61bc8fe8934b1e2478149a1891e430a034c00100d126763279376931f00cc9f0497da4b6492a4bac46d20ed25bea2c89da92af1174a35474582a641321ecc58f13b906fe0d381be868720747e04311843a0dc43a2430b87263daa126c3430615091e1268311048d0afe1ec82be8a5b0cc4296493b805a3e346258f06924b123c2d34923989647f2490c65b18b1244e28893b2920f3b347719450920715dc7d648f98d720c32463c64310c5231600781fc917b079411f8fea8a07003c0058ec91d9a140a45dc4a3010e22e629091f4842b0c6c10a488180b2404a43dc2a32425215e4b8922690ab37f46bb484b807611ac28f891128ba10ba41fcd2f028e35c2418c1951ebd208e288814720f920660b18882902b058c0c887248ff7256c3df92408a0705e496b43d18a0605441e842b185623dea0d9c65103660a640008f0a8f23113c841422186ba400210fc221043e1e423edc48d10a90ebe1d790311ab11ece328804b2809140e71a83d102be34fa27fcf1f09fe140c573477f9c5615e4714477b82a635621e8c3d1029e054c6b143d19c6a34e206ec5230946321a06cc0dd01b215d21e5c3cb07923f621b4c33103f614b2084c34f245201dc084412b82560f441b4424b843a092a3bcc5170aad1dd6a5591c48ed743dc05647458d4a07ec3fd474196aa434c74d43b5806a487a19cc3b504320ce487646df8b0651922d3c28d20ba001400082731d8e231a2a2d43b257d089e94382271d39146e48391ba8a330de451d43e98076204a1e6c1e327510e969ed8ee0836b122ca3a41438272053c0a18033024a06d41d283af079a32fc66183e90de21c4c66486571ea50f562ce92e0879b0e941e6814302b6025c1d7814f024a04e41ea436186c20ea21eacbdd17b2164425b43cd82b6050c0a78125075e14641e683d517a216447c343d5829e050c09285190272056c01983af058a026c28d83d50dbd0f3609c815b028600cc0a78125075e1464162809b0a360f542d3851b02b6050c0a78125075e146409c82c501360f541e684050a8a1b145f485850b221d122a2c519058a026c28d83af0272151236fc5a70a8b00ec241845d096e151421745a7858a4f64a0a88b487ab16740f087130822077408085a707aa3cea2d3cbd1109e317228dc1390286053c09283e9075d146628c83af0066120c7e385b10cb6454a23cc483260e137c27091c300b2114401d847108f2146c15590330b4e1a4a2d7c65b26a514660a1814f024a0ebc04d8f691b02122c0ad81d902722f3422e84b71e3215dc2ce8de5038e46ec32b91d6896f120c01d845d1f8e10bc2dc85bf09be0d9c95e8556875f0e940a1815d1c1a12dc6fa865b075d12de0ae8143029e04940da8cc5074a383422e8be317c2520c6c4803b0daa1ab470943af82ba050c0da8cc5074a3834019808d0f621ea46258905154e229443283af1166381a1d7cbdf11ea08a47098d89280a1184967874106e50e960da814302ba0e9466283af1bea12dc22d92fa896f050c0a7859502490ebe0ae83a50286053c09281b5198a165422d84b7075e362225bc47f23bd0ebe48687a91d9a11fc25b8493092e381c4ad8e12874b053c0a18125036a04e41d28cbf090200cc1d7877c88873b34412800d1df90ebe378871319920ebc663864d1ea50ebe8e68cbd0cb23d4a1d2c481029e050c8058124836b3f8c0da436d89be0c061b3936a85571b243638442836b14640da814f028604940ad81390b5e026c3b5941b17ba025c6f9836d1bd209ec12f82dd055e0aac18085c1122606c493e436d97ba42f47078bdb17ae03dc01981e51ec2381420f8047091a0e94428885706da38041208072874b3de49a6436d8ffe20a43c7827704e61b7c05883bb1eb60a744174301880a09ec18083a5075e1c341b6476b8a32053c0a181250b3616bc3b58d810edb19bc22c84bc8ed714640a7814324da04923b2c4d30a1116be41f8519036a053c0a18125027200fc02385af283638143b291c88ed31bc48fb4765850e287c42d8de91c1e08fc3288f0c8b5f011c019808d0f62) (ReplayFast.packedGroup 6 0x1c4c0958ca70272333c159935d28820492359c96b0d66257a463c2710236198c0358c93290611746898a4f0b823c647e38d3f08d211b4463930e949f09c40358c932906344c08d86631a6a013422e803b16b2121c20f80c1149e120c4de842f0b7e137c17a906f0249293e2508487083e129c69f930f10ca218c4148aa10a160e7639885a11f59083622e826b007617041069279041e09ec84f411b949e1174138806b094e0e7453f811b1e322a449848ac29523121c6cd8abf1b32193c4f4866d1b2609ec56d411b82362a446c74ac38d5a392255fcd9b1b32186c6ce411b809a121c20f8abf006a46ec3d887a903ca1e5c766878d04ee209489280af02360d542858175026e049255fc6ad1c412ac62bf934094ff09c403584a7073a35043df8d12949f09c403584a7073a324c65386ad19ad150e0ba82870a850d162438ccb157e3352138ca4f00d633341a28271090e117455884ab10ca312c8dd8a7f1c312ac60358ccd0076129c3bf858509062ac40e34abf8af2458a55dc48315630f642174aaf955e4c9413285c100aa44e4923434580d609c41a28a4f1c5a52145588e189567128c7884ab188ba29fe78c8a7e949f2ab41384345955a3332138cd3704e21d34689401d807611742e08265155e4c9400e801f248e0d14343489f9396197c9814271913e01ac6498a4f00a634dc32d803b16b2121c060845d0b82099413880811a7e0394960886510ce21b45584a4f890e293a558c57908ba49e4269850904421b2c9118d42949f34dc32d84ad10ca0d7422e827f0c22293c2d889bd1a7d293e32d84ad15b6219432f835d2002350a44fcd370cb6350444f8a4f1a252abe22e8ed2913f01ac6498ab11a8234dc32d8487083e11742e082651e323f1c69f846d051e4b049e2889f10ce04942e2886d275e2aba558cd371a6a0c4c6a04aaf80d6324c22e89bd1a7e15e493c84d300a600ec04080e50a121b2c300819f04d22daa295c487083e4afc9df87971e0a21a444892010a565012556c65b26612aae29194710db52a96432856598961ffc2b24aa3a6123662550cf051dc64214627855a953f16842b64a9d91a23ffca0247ed8fda24e254cc655273d29d617e803703ca107c43288630fd620a453a8ee303fa143c28685b5156a156a3dfd0ff0f7e380a549c30d2725293e527895a8e93121c20f84ab10ca218c3ff88291d9a3b8c13b850f224a48bc06a8748951f15e448c4a4f9d9a293a545c8651f7a208a53dc8db14bb3b34431930e93d327a46fd497b8cb620a48f447d39e02208a2dec7d30fa10db61438a5c86274afc3cb942c84e33f5c24184a5010e10c421785bd04470c4c29f836c834321e482280c680d701ac018827115260684a51848716ae2d4c68984c30cae350c1118a871a7d0686138806b0062528c1388a7b00d62a4c0d0897b1a7e120c5a98b57012618641628a8b1a861c4c3b34a8b8062195c2c293ef251a464c4328239048203bc3ff8a7c92f72d4c5ab80930c3200c41628047090e15e48f1919310ca219c07780fd0ffe06a4038823914f9068669c897b16b20acc33180c1151e350c398884d0c8e06842ec880915152a5617e830d05062aea4bdc4871a7e478c5a9861912f52a4e0358271008e10ec01894a31a812a466cd94851a252a3e32b86fd25a622ca543c0470a2e21342c78a8f2131088e5438031008e107c43182ed10c6088c77186bf1acd2a3e0ba84e5013a3d648e94a6f8d8e50724bdc031008e121c20f886510c6219c4148a751dc606a4286850f0b6a359c55a80708e7300c4a5146eba3c6088e0188047090e107c432886310ce3b3477181a91daa44946b391d300e2088c1e080d504821fcc3ec88290a22061220bd0e90ae901ae53d827115262a5437589cf0cc617040238b5716a6344c0358657151e350a035c66304be0b1402388b301a225ec8df886314de17140358287151a17f44a782e30e621ce4a2284168dd72a441388a7b008e1bac32b8d43153217148a28d6695330acc54bc66323712a5653d8271152a2a5c70188631d9a1bcc87f8d12952f0b146a08c01180a24ec6cd4a9594f609c425389cf1ce5091602384870c9e09147014a939a6a2a4601694a304e12a3e3989433151b011c7668ee3244e313c6b34a8b909a510c9cc4a89a22a1daa543c48723c52a1673e89a094f709c453d89cf1a6d2a0e28b91ae95033b7c8e046cd8b460c2436646eb8dd609c253fd3091c5529f60f2912f210929ee138865b0dd529e6414850d06ba20a430986110a1e1c0455a4a77805e29b62bc80f723251bae0238edf116510560b0841484e334ec53686eb1c3629dc8dd87a918963b3443293ef1c8221340ba827123ce3652138ca770dd629b469d8e1b2376312c43293ef1c82120c3b38713050629b437582711a76386c8dd8c4b10ca4fbc72082b30f5a41140d4866314f238c401880f71dca056ca434a79a45650fa53bcd3b261238f253ac1e506ba1fac3ff9498898701042458031251e3ec425691bf04720904432886306ba1ffc766809d019e0f043c981e504ee184c30886d90d3a16cc44284210f1e130c4144a6d9c7e09c4536854d1b2929ce15191d511a129c60ba819f212a0492138c6eb1c36389c11f803117e62fbc69d91bb20d2315c3d88c4b01fa002c01f8041154e1fbc3cb88651b2a07f49208e3f094a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29e625381bf1a8a29762438587095621943ff89a9232d262624385870956219c43688631dc621943ff87c301822e2c6a786dd0906328401d845d1f8e10bc2d885b90b7e134c01b80f506ce142474d86cb1a6652a4690855b0b8a26246ad826b0c06192c3368d7b03f235940b381e5160526266a786dd19420b144c44a41807633d24b6d1871929047608e890a8e3b49c4432835d1fa2500a1f2c58729710efe018896c873b088c0e383e503b10dae28b84a308f903e603580f9073a0efc38e836a946b297476a471d894e198c987886309423b3477186431daa156c23b82870b8a3eb4874864686d728d4253804d0022160413f8a41131a4c3c2d0836b0e390a2e3988175051529069018d28946b013400884a71a4e4c3c43184a10a463b347718fad1daa156c2d082870b8a4e8a1dfc0f900d60e741df8a348a571c1462043bf809a00442958523261e079438e886502ea1f0c3ff827706aa0efa4c4c27f08ba262251ac7bf1a9d25c632b86fb160d227e32d8a3490ab37f4650452b9bfa34ca1cec0f900d6129c295932710c612847668ee316aa44949178d3102ea1394291839d0ae9152e4b88ed48a57353442a80f886d7218c39881750942148c145cee3246215d207cc06b1666160407c845d051634541b58a791a42227c68b826b0cc6345c243916510ca1ffc68a8581210a0a1c295836f0e0a05641418adf14822b5c2a582de913f129c32d889e9543197c4e54a79890e4594432810f16962d1c2c083b88a57121c8b2886b0fd2219c43688651f7a16040a980f509ba24bc95181c50a12446c55043b986ba0ee43ff8bff289a4214a5c850f0a1a0a842d985b521f10dae243841f00d63444288916b22c90a2e07c806b1666121c145916510ca1ffc1b594831a8a421414390d086d7121c8b288652906107c8a48d28851703e4a41845d00d62ccc2c0836b0a5601ac22e828a877f2bec09b4311963204da145c581090e480443488a510ca2f9432d80532906019c20f84a30a46067c5b58287211a0c4414594b927aa18942d885c50e4249e41df85748623196c2c08487240221a455392c3059e0b4445288650ffe0d746a794b9280a4f545ff91d1062214bc497436b8b02520c22e836b0a57196c2538b4286d70dac2c08487240221945f2865b083e14ac145cb8517120a2a1b5c487083e353c4ce8d26823702bc3a240f980d603e464786dd1a2903e60358b33090e03e408d8ae106d632548b288650ffe2cec53c8c909677107c8a44a79894a067c29194a686d70acc3318487083e4ccc43288631dc6359c8e985c509ca191c8a486dd094e349c3988db482371604243841f0cb62f949008865023632545848b0d0515046e2c084872402219432d8619083e046c0688b5b14f2493207cc581094e0dac162801519422e146a78b89008e4ccc018886510c6219c8c987ff1dc606a407c80ed1ace01c410e8a7c86d70dac570cc970dba35121b5c581090e196c5f28ae106d63252570c11b16122c345704b3380d6129c68f8b33193e520c6ac865b08ba2cec2c38b4384fe2b5c9d68ada967701ac6bb8d4d2906356432d92bf0f2e5222599c6dd1a992c7e07287109633037c2ba4b13a8c625ba583d2d325592c0e43288630ffe3b3413b912506aa508a57dc0af006e1d1257cc3631f112bde32d92169237003c48d4ae1890e107c32d920115bb0a2c4324ad985da29f253ac48714ea48b2497c58109ba03d449787cb018d2a36546918d0c852b2e3828fa89593041407a894e85171ffc1ae81e50c22184c842882904ee45242d985b50dee0a2c28690f893db041407a89ec958b134c45049a18e62268423b90990ae213940ba91d31eb24492561c571267215aa55fc04d21ad2ac61c982de9547006c89a4aa185f64192548c04721ad29fe87f8d0a949f0bf406348c781ea031a36fc1590dbd0e9601b93f084470f8498c411ba6664584778406b823634ec0358cd10446520c6ca83a5118e00ec22e8483006610bca0a83d91c81231e1d2811b1a7601ac6688e3f08ba3c644de8e1b0b6245ca1d2c06b023633441118d3b290636542458e3d0af20e9471f8663118e195c720803320a2057426e87af0e623c0429e86f10e0a3ad47188287080e268c323878308da17847e348c7823634ec111806b19a2520c6ca872d891649ea1d2c11b1a7601ac668822329061ab46ca42238236088c6ca848b1a76169c7134345850e268a111c08700d6046c6688bf5018200ec22e8345094a0e9471e8483137a10bc2df85b904450e9608d8e271a7615e4896811b0cb649ec69d434580d6046c668845d1a76389c71f83451c7a3c644de8e1b0b620e921a2c11b26a2389c32d8d3b0af249ea138c27b287d046e138811b0cc60d1422e9483118e1cb42e08f191f8e11a42368aa30c861ea4486472d84e2046c1a288c70cc6520c22e826b28b200ec0608033149e120c4de842f0b62137c7c48a7f12d6023462588650f621fbc4828487127246c430a8d930bd236743788577080e1cb43c34a7f92d6363a527c03312d6121c3458d9892d71284243808d0bd21ea42bb8c4492bf195c558434580d6046c1a288c70b8200f49848cd5247e00cc8a6865707b233621a2c06b118e332c01a811b04e2121c04683450bd21ec43d484830aee16143cb8ec919b20f6442687670942145c7d6855302ea) (ReplayFast.packedGroup 6 0x16fc44781d116d252cc13f8928911f121c02685b115ed044e44788bd0226336c6078c0b127522f645e888f89e21d3464b8d4516ce2d8c24384c30cae2a1c0e344f191b6223c278804d090e22f40e88c3b1ca600d48dd87a91d9a3b8c04f9125050e05d4a0a81c70942197c39888b10c8e17dc2e290710ae923de1aa80af2869236e984888e917b121c2d348b9a04a268a454c27f15b5223e21b80f9111e3564987886510c60d747668ee3224a156c0ba85c5120235740e386570c252176771855b0b8a48bc27284a108ba190c32487210e6e1d642fb84fb1f5a21745698a18911f29ec9018d4c8a8701347668ee3013e150c892422184422192066c5b10199217622e92791f1217cc55184d08bef11ac28f8f891f8d13c6278885d0bee223c6768cdb262646ea447c4f110ba17dc09c8795890e24822fbc43701f2327c64b85f70f2a32440b18c9890bb04e4a10885c89e313c4447874d19b6044e01a81130c9625aa447cc952406325a278c43709e2069c81b817a89e310dc0358487005e21742d7888f09e246ea447ce53181e302c8288c4b13b521763d183bf28ae35623d1d4571a9913c62f48c4b09e11c8e39186128e4b322c2c881910e4a037ca074631991646f42c8819101be18c23ccc04d1dbd1d260f28a750e911e56243865b13d11d96252871d9fae16ec2e0876f0869194e0ba94408b9b0794329423d8a2e12847c18bf083ff1afc01b878d0f32079c2e6888f10560bec11e81ff05a616c419d843509a6032238cc02f008e02cc20f81e5117a1e540ec87970daf0d5c13b46cd82be3bfa365c58100d51a5e54591e28bef121c2fb45f9806e45d22fbc65b151612b22d6cb371a1642f46594509894222e2278c5770e3110fe38288b486134d0c96042e1894641820bdc0f9003a05ea121cecd1dc63eb476a855b0b420a1c2e28a9683870a044ab417b81f205ec184806b0386090c987858110ca218c7de8ecd1daa0a1c21f866304be0b8413d8a65193110fe2438f25192d090e03581c32666218c184916902ea03e40bd8581090e3b8c8e984e51ace129c250824315190c2603581c3090e459403588670352145407c806b02f6070c2e088631dc621947de8581090e107c25384a50612097c15984f10b8a359c41491490a1632440cf935d1d76008401f81b1026210fc18593c689e30acc12f8663058a17047ab85fd08da511482a8ac509e10c26035817b038621941ae8487083e0c2464b8be50cb632648a490011922328c441921b0cbe0e4c4c8430990ce06a43e6806a8487170430c81f3094e197c2d089c513a217dc2fc85a313a625e434c83091151070e07c817b00d6070c68f8243193e245c68f8ecd0a12198c2e08fc708da16b2284cd1f11b63562121c1c31a3e01ac9938d1f157e01aa0e1c0f902f601ac121948304ca014c6ac865b0b82117493c871109a603947e294831ab2219c43681c31af2197c30286cb0b0e14220e1c86b0fd221a4553932d0386139e0ba82871009090e07c817b090e01ac64f82432472170412f866310c6219c771886d1ace17143d185fd08da1b2c82a858701f61d92121cc9f16fa2e04243841f1ab2196c8e080d110ca218c1ae87ff1dc6474c2c39197249a139c27480050486499c414861304e64e3c2d186d70d3a2212196c86506ba1844309870110c63b8c43287ff0d9a359a0bdc0f900d60cb40bd871d0b021a5c035858101f249542e08ca104ca21740a988f71aca09ec10582f9125d23de22e85c124f2134c0a984870e0a33c242ec9191ab51c7636e817b9a4205ec00e8c8e8dbb1efc6bb4697933649c2307c8db1ab514563e68c8e86db219400587ff1dd90cb603585150b0203e42518487083e129c01e85c106da193c0df899d24e2219443488a502f60cb464b8d2908ba014c132819f0a4649e40408b6b265e1a5a196c06b094e06fc2e0803d065a1174029826524f2020426980e50c1d1a5e2ba828727150cb6251832c86db170401e8581090e4954650845d2906014c13292790102227c26980e5255a219443581530f861ffc3f481bd0b8e0db4139451581f201ac2538d77037e356401e85c10a2a327c22e805304ca49e404084d301ca1aec307c7c30ffe3bb42e3c0051f09145625381bf14ba3562196cf63192104762c38a91095503e607c8515023a01ac2c384870956218c76680c10a2e128424185c70dba183c01d845d085e0cb45a694551f150cb606088f717e106961968327034a3e2a307c4a10a2e218c7668c8f16aa3eb490181e51922163c64b8b031946198c0b38657050626422e3c587090e12ac4318ecd1a2a449497885c6823b03e428a808700d6161c24384ab10ca0d7406084830b8e047401d845d1f8e520c21785b117e2184432d8b68823b1b742c38487095621ac3f488650ffe107c0f28829210a09dc143835526ba047464845c789062d845f891991482325228ac06b01f2262432784870b0e12ac43488a50d7a219c43688631dc63b34432835d083e29e438e804d16aa48bc2ad8bff09ce171c56b84830c9e161c294803b08ba3f1c21785b109a6183c36b8515006e03d417685090d2e217256bc6dd10a91c7603586dd0906161c56b871d191d2b5e3278587094e06fc56b8adf89063f1c08280f51296253c2c7867294f329e43df8d1494f3120c2c38a790e3a325256bc5b12971)) (q (ReplayFast.packedGroup 6 0x3b8c6b080c7019204e40a280af0db634ca07ec071014e011c772879f0352241c4434071814e01dc21b805101f204041fa848700e24cf40f88287291a478a038c031008e0b14243841f1696347c2bc91e323262194431886701fa03bc3ff81a900e208e456c43f5890610dc1fa82e98a2e021c7e984a3225224d416d82e908f90fd60188047090e107c69080f71dca464c3d08585023e0ee6691891d1a210ec65368d1e8627165c0ef42e99f9a1ba46de424b8062011c20f80d111661afc43182ed098507c6162809b170642f46bb4149858a026c6bd8b932179040628980a7814e014403b843701f23254a418d15009a09ac5ad8b5f16c20b1404d845d18ba0efc4bb83fb1a9e26dc3278e03237e218c19c8ee309d248ba054c3550265029e03b82c5086e014407c809b014e520c58790bd1942380c43287ff2851029e21b805101f2121c20f80a7191e01340548c9f0906215417a8c91011218c2054cb09034e121c20f8579261e21946fe91490e91029e22e8077086e014407c826b034e0b140428977014e0efc05486dd0af24c3c51a89c510ca218c0eb835d1dc626dc91783f50d8213a4a138b85067102a62438d1f168e2d2c69085790d2e0ee2053c43700a203e403b8085020209ac4bb82c50136120c01d8c5d077e26f421780570b6216e4793932f0bba26ac4e189c905d20ccc36084e9043a092c3fa8821076203fc3618b8b139a13dca5c4051a926029c05489cf00ee10dc035831303e21174425890d090e312c0288148862701dc21b806b0a2e16444868149890e1ea46258ecd1f5a21947c78ed5094246c41438ce31e7639b2054c077086e01ac0538149139e02a4a4181f0829305244e78487163a32a42c89179068600fc7448cba8293121ca41826b08ba31748db803f1d12322c6bf40a78292029c1899309086e01ac01a865d139e0234625914d1f1e192c4b58d0a871707140729206852b15fc32b81b4814f052403b87390d164c24a4182c5013600d42438437011a453414a87b10f5201ac3cb8ee30332128c2d680a70716517a345d3090d151b562f086f10f051a2e01a843719661174a4282951b9e0efc03542e58cc60b920a4c149086e22f2322c7370c891a160728682829305240268035090e02342f493530cba273c3d487ad0c96241c7719045245e25ac24184870cae358427c8d0f0e5233e4341c2fd02b6031a32ec07704d600d4243808d26a61ea43258ecd1daa0a1ca0643bf8cc60b1404d826b0076516436a414980ee052439c8fd3290600d424394850bd22cfc2bb8343198e066493e803f19ed0b961598a6f2179052603b8739077e0b948dd94850cae120c3d887a9196a32dc3cb8ec9109a24743948175194a052465642e5877e192c162809b086e09ac241803b08ba31744de842f010a516436a805707f616fc2dc896f05ca0d9c27e83d505050efe01a914c80fb050c9a0407780ee01f41df865d1ab22d9c5b18d451ab6107c2bc93c50773380c1dc88648cbb356c32e8513192d19762418d5b1f8e16c4a3f8e028aa705a425b43bf80fa01dc38183bf26123a121dfc07d00ee1c0c72a83bf0e7233ba1dfc4831caa00d4243843708ba3f1c2df90db0bd201ac2c281c70e5207641428a92862700d414ac48728d10a462bc90cc83ff0bf44c1419380a6154a03ecaad032601f421b80f900ee0c4c2418487083e196c1df84ad19422194434886310d600ec0898fc706ba1f0c3f58aa71d9a3b8c69085b10ab648bc026809f0c2e13a414882950de207fc3be80b302ca34ca0c9c07d086e03e403b81931aee2e0c5bf83bf1c06327c4328863007611741ae8ecd2806256c2d88d1f1f8e014c23485528327121c2bc84ab10ce06a477888650ffe4afc0c945538eba0962278c6b909c5064e2bc8487194211749648d7b0b2e271203ec43701f201dc03e41138076014c22e89bd0ec2272a03ecd4f0ff634546a78f690a26325203bc07d0326044c2788077006a121c21b914d0bd2195c2c381c71fca01aa03bc4f1090e10dc2a9803500ee51a40354553806a121c39c868b19d913c60e88c112612394c4e78cdb064700ec22e83228227064c03e8113090e10dc6cf8035139e17a465585850af200ec22e81c7157636c2191c483094a021c217843109c216e43b741f1a61233820c9caad00f904ae24391e3196502a69848da480fb044c21b80f900fa074468b8d4516d2021c03b8c97006229b46ac84830a2e16445f886310aa61c64694407d886e03e4095808700fa120c49a82db0a2e3f942c8863f2796016c7af83231f9901f621b80f9025601dc278865c80ef1294043803b08ba014c3708f9b162a3ca40c980a900fa01fc3418685017a07c403b44f1890e107c1df8c9f161a2c24278465d886e03e42438d4d0af212ac43381a91ed225b2095cd15111e347c0958d230cba1614258886510ce0d740d48ef1191e1d9e22e840f881e26f2095c88f1a3e120c21b859d0a2e0f6448e884d0e521d9c2a98d11050a34640958eb8911f345424385790956219c0d48ef1191e117432d92c91542348a2c5c6570b1520c651b86128e3305a438c44f18cb612b44f48adc822713c4089888f08ba120c01d842f1f8e10dc5568831117b524c035483183a2137c21b8517094216447c18f890e6e07d4418856a911f044c278845d090600ec21784df1f8e) (q (ReplayFast.packedGroup 6 0x7bc05480d101aa04045f68ca081ab0cb406a40d18202035402880d107623482068c195020202a40d38487094e047406841958202227c02880d50152129c2e08587034e2b7a080c195009a03540288fd7007a02a40d380c1090e10dc28b85bb0c3a170491f84df07b2040432b91a719450406250804d090e12b48df8863050e3b347719125245e156c0ba84e50b8a3e2c83c810082f713940bd419581aa014401e85c1247e137c2dd80a9034e03042418fd7086e0f640ca86571a462e4c45d8692832b0354028861d0152121c25688670352145406a8051090e02a40d380c1095a219c0d4861d0f9a0ee20bdc517090602248378bf124bd044e04380fd890600f43b240f98942145c541858f0e261b2482940d5886e02a40d3817a81a3005407c40a9890e02a430c80d101aa044c07e88b30956195c2bb8517014e0fd2089c0d501a202a424380fd116612ac32586570aee044c9878d78822712844d040d581a2011c08982c5013602a421b806b090e035407e88b30956192c32b85771fa6348c0c2c19b08221e24541884d2732065436894532672176454b40fda0fe034206acedf1fa6478c68f40d180a2034430e843700d603442c8843700d602a408980d10c1e128428b80a70a5e296a068c051022610dc035848701a2013407e825d048a03546bc91b10cae21948df835d050e0b749688d6281ab014421b806b022602a406880fd04ba0914162930f0af221a4431886f1d9a3b8c76a9125245e156c14381750782035427286c10b8a0b74080871b0e423dac0c286570df625fc4da875b05d60ce20c2c05102260b140f98487083e22d438287d112fe091c0c287d70fe9091608980a9086e01ac243866720f60a1c76a87b91d9a214c431922f095613942bb8a8481fb03440548113086e01ac243841f161a2c2464f84a10af24c3c432886910c620a48a4886f1d9a3b8c07e850b19223b54892922f1946064414d829f09ca035432b86fb0aea061439087d90eb21d6c19e87f281a3044c162809b00a202a421b806b090e107c068860f290615e4255886506ba4524688891d048a195c612460f9fa6323a297c6571945044e08980a9090e14bc3078799238246c405381c68c1f044c028860f0c3a325a307c74d0a5f14bc023860f1502345a307c52f02260144241803d0152021c83f91c103a22da43b2452f82260144297861d191d14be028852f26ca2c2a297c0a9022610dc03580511ed20ee60438483007a2c3c3b241138226011c53b8a811ab1044e02885c10152044c1dc81d116d2356464b8579261e099422e8fc724f221a4431846908da21bc7668ee30c863b542ad864b0cbe0a1c2e281c71aba180427e885c87731d34089c0a9086e01ac0288487083e14bc068865b258221941ae83b901a213dc089452f83a22da468b9345192d0ee680091490771044e32d84ad10ca044c64742459a462e4c9a240d197062dfc068411386ba25ec800850b115a328a068cd1f268a327a054c43700d6014405480d104be044c122832d194201340288487083e00f42e0923f09a63b9407b802f0f42424c3e181750b8e1e3c05780b323ba34ca196c61d00a1091621b80e31a41044e02880d104be0b1405481f3090e107c6bb8579095621944318ecd1dc6044c76a9125245e03541e09149030a1f643fc9457048e328422e89768227121c2bc8245095503460548487113e0cb425688631d9a034444f8487095a219c0d48113230e3282196c0a9113e121c6bb92c110c63b340688487113e4b0402881f309ee0cb465045138a224eea122c8670352461c07c40d18c1e3482054c43700d602a4068824500a20ec630e81ef9c06219c0d4918703dd0916054843700d60344028824503de083662e845d004608340424245815210dc03580d10762515c36e41ef8f7e323a068c0d1086e038e24182e881a3520c70188670352461c3278487083e327c9e289e91922206464c40a9886e01ac05480d100a23c6422e851301c5034605480d101c611740f787bf1a2d07be70188631d9a21941ae889f090e107c4ad8d1f278a37ec6888d1902c60af44bd828f0c2614bc52440d1815201440f9889f01a21afc0f78b631a2e00bc12241ef8152011c54c83b081c7323c3fd8c96815302a40288f190b82014401e923f010e10dc2518517126a0b6c8e780df01c61ba40f7860a8153014427b80a88c63165c2b640a9913e107c2438513015117760b185ad86c604ca054ce0310ca1ffc1ae8c9f192e4f146fd8c91193206340b18df9051e142c054827489ef11749f343b1805e0ec2274c01b246d135626d84d51109092e26983a4820312842ba84770c9103f6333859707f503e665094831a41029e4268a8302ea1394912912480ef0594392407199c6520c6d3405180e2029c02880fd0f4603f40388051014e011c21b80f900ee16440808d4f0cc613da07ec071014e011c03b843700a203e468a8fd30876353a064c0b3028a032a038c0fd00e2029c21b805101f2069c064824b09d2195c2438b8d17221bac6bc44e980a210dc07c81a7014e01c407e80c90496192c023859709d213de1fd943289d3121c5c28b890dd635da1fdc4a11889032624185910a2e00c406483f50b0a512a1fac0471af612840f8d2991dc903260188beb0f86011c2438a870e52359407b8ee505fa424c924879f02ea) (ReplayFast.packedGroup 6 0x3c0474984571c1e14447fd445782c2023c3d889051d2631f43828059093619242cb85230322476c965857109da115c30a92910b62176c51c875f0dd111c67b488bd11b6025c23887691b92240624187288ed3050c3b444718b2e317c291819101be1efc238856c8ed310242cb808f0ca61da44378eab02ea145c238922102d24a04997856c91b73da446d8dc902b63da46e5808f0f6224148068ee091b7056c04789250ca51f363e68e668ca71ea476687b1114a2a9c32948bd85d605742cb8f6911b622f4328890091b7023c20488db120122f60b182bd120228bc52546539d423184632804885d73da40f7c09702c222f4047414d829a23d47b481ef081224b438987be83df24747b4809705d607bc6e48d87109a05d483387b10f521e5c764944083df025c0f7808e85d724740a141ef8f523b243d88797123a07bc74f8e050ca621320a6c8f5123a0534204892d0de20bac4928e050a22052c481c08f1ffa1eba175c409125a1bc448e8f691b0e14440a5808f0f621ebc4828f010c2a14ec2d884d308ba49e20a6c529123a3da404b814d05d63704702808f0f621e5c1468fb685d7025c294891d029a3da40f78d870a220baa0f7c7310b2e123c437808f02ea1ea40f788ae8ed30a64328804d12b64a543db872106ba1da43c34381853219443db87bd06ba2a9c8fb838105a122f645e89019d4224946e548db8f62229448287a923ee1bc43c3872108c237044898d86918b4d1c74948bd8f62241474947bf9cfe3a7c6e4848f0f7d22ee0e38ea31aea24946e648b380ee3a9244fcaa5259d223e2d883c0910f01dc6b7486fa26e023a42ec0771c9d21563138cee9097193c4254399a4e20e648dd485380ee3552363c15d20f9154e2ce855288e311a423883d488931b1c224484b926618d2414caa7114a3b34024482180ee346a33bc67722751fee6bd859d1aed1fe65648c9280c71bc403147f5a6e200cc79847d79d663b9220ac2fd1cc90d7e0b0927f0829063e0c7835f0e651efe3df8d708463114411841ff850a07fa3e9c27f12791f362ce8483006a16c42dc85bf06ce0f5404b8285061a0bf41e08a2b076a2af400594130f511efe2d38dc88beb03c422043c182b60f022f6c05908ba17d42f68e251f8d093690c824d010104fe0bc813e8f67122c2d34231890608c44de468f80760164228909b123e406210ec869043a218a1e2c91b15d50dce7e382318d1e4c1a10ec7b3154e22941b941b3889e08c2024c6510532124434d81b31dfa11844ad91212586188c10e927500920f1485347b984fe26423d1c03327e11e664488f05257d1e5624885a68f0344b42d3431f863e428a3b5c14f02a635da3b2c1431aee051c699475b851e15947e447598b0a4d023a4c28d15e11ce6231909c8d874afc6a444ff89fe1b0a399c1630265190e321902b1e290cb6287832c8bef14842fb4725833229c238fc5171095035606a8e36877f11741df46398d92299a18fc31f0c711c66333873280a307cc02843738ca20dca182ca3106091bd624489d88dd31e047ea4339858e0ce2298c3310a6110b6227842c8d1f109c347463986523d02239c4730c710fde7b083f6864f0cac19382b914dd13c60ae86e889d313c427446ef80d638ea375c19927911ba66b581471a591b764c989950e7e265a361cae514091b0639887828d7f1c7c1ad81308d2f3ecc04b468b947e51ca32ec2c712b11926364934e829b025ca1b814d1ae1146652385191479190e37790288c1f079414690a48bb327d4696455b923a340a031c3db00c5150e3f087df0f9e3b348f9452f80123b3a28ac5770f0d13de07a818088270c6420944db8b6224e226bc7d30f5d0ec617e815b07610fee8a4886487eb136c7a643c185fa0ed45158a6b0f590ea61b183a8877314440a591ea87632314065433d8286135a0a6c14d1a5d0cb62c186f50a710bae1ab8ab685d300d486c41c187da0b4488181c08257055ca4f40bd86520c6402b80bd045502a60438663094a0ec203bc0a9139e01da080c6ad1a1501de175848305d204ac02681010152121c21b833d1166380c32b8d0f21b63a240358cc70e5201da175c2eb05d204ac0808e03261e342a175c2e902560404054886510c6312c766905114fd0ba6054890d090e0cf425585771166192c09583fb0f5104ae08080a9065a04ac3818cb4825704ac24182eb086e0cf491d82e900d50cb60958051007a04040548437065a289c43288b30cae32dc2e083d9247d0cb609582eb00a2021c252832d10ca22cc32583b189060b1404d803d04be17044c5871c82570404243833d0956380c09583b10af2342a095c10102550ec619e848709560bac162809b020210dc2bc8b37217a48ec035433d90ca0cb651380a885d7014401e8101090e0bac6258865116612ac701865b19de2c84655809b010e15e467684830ec90bae48680a8845f08bc3b5410180a2083408042dda6523e62123c59d030906568d28f98820301440548101032a18742e08fc708d211b4019815d09ee36c4356808d229a3a1487087a8820302a402884870b823f1c234846b020200cc04587a9120611d2122d04505f2031a080c0510c3a091405484f7020109163ca80a883df11dc2a14195955a02a208ec5c104ca3e7c0e14101a61236c206ac15702aa3a62068d1851e2102a6068809301aa)))) (q (q (ReplayFast.packedGroup 6 0x1e1c73040018e7a192c094807700023a3c6248e8d043a4b02000c077000235b45b68d6b043a2e62000c077066a1abc75280490002023c1c08efc83df117401d809703de08a41e08dc8845307bc08e82eb1a3907be04b8063023a192c094845d03de18744de82850b7e0c3430b80330452194c046422988ba18744de80630ce6185c03c85b10d3631fc3e641ef823a08a474f81ef1ad108a608e8097045235cc4628d708453025c0f78c7918ea3aac4ad86490702023a08ec0630c9604a422e865f023a12dc25489bd0f6616c4031865f0c9601dc68d82291b8d12a63d9864b09e2347c6918579044212a2278c077066a370a25bc11d00c6197c325845d00ee12dc30e89bd050a16fc18685af116a13c46af45af8076120c21784d3137a16c403b87891ade35242d782fd124d1e2603b878904531bf411447898f0e398a25bc0630c9604a432f8077096e22d49648e8c896f018c32f878908ba12da3c4c077066a13c475343c1890618744de8d1d085e368c0cdc0330335047604b845d0076018c08e84830c3a26f421782850b6216fc269830d0782185e9c98d4a8783025c32f864b006602343d889050c2e1bf41e08e68823b1ef4031865f1ae204743c447bd80c61efc04b87b78c963d423d9c0771b6d12de03b84b71add1e2604b871b050a1c144ca478780660f023b4c48724191d7e3568e548d9f0bf40ad80c28d87192c2f246af811a01263d48ecd0f6222945538c6900911a4604686498f6220a43d4436190ca1ffc3614229980e185a0dac45d0451018e22e80630e7a06d4114c2650b82444c30290c909fa1aba0dac0630c92195c0da85850b22117457e41b580c619241b08691036a356430d88f51ab506d6324836100c61cf497c86910452195c0da8e530e5a367a0dac2290cae00d40da8db10df614ba348c64906c2214c324836110ba19241b080630e7a4be432b8035036a01dc7b48dac8c930d846ab8e51006a30cc0e8803b0c92120c22e8fc70b7210bc2d884d309be0f0404b8169257a1df2324c3611aae394473f80630af61bec8dd85d18f5e3c040ae90428b5f161403b8b7316de120c01d89bd085e16c4a5c8bf11ad912de01d80771ad62dbc5b9861b096e3ca46b644b780ee4b242458d1a86c3117403186591151075e0b4803b090610bc26f89bd0b7212dc7c492bd03ae0d8412c45698cb2263a297c0351ea513c6019941488af1d3468d440f80ee370a0cdc4d3111d018e0cd8063038e074403b840f16d2355402c849b08ad103e0e881c7081e0f6222bc4511ee21c7c22292cb09da14ba1ecc0771ed236b41ec86ad1cf50f6601d8077006624740a18df101161ebc78088231cf2120c1ec8cf4881f126c2288059088a13b47b8871f0c924b2c297419b80c6103c0cd84f11ed2115a278c49b08a2016422284ed0e3e19247b88f6925961d345a4852e833701dc32d8f6916da346c6b7848b033635b42788d6b09063f442b444f18b2e01dc32d857924e2212c4328511179234b40a68d5e833701dc32d891d1a5a13c46b584830e52066c4e08d5e89e301dc294857909ba13c428885d0881f018c03b865b1ed21ecc2d78dc708a224342f287b11ba2241420745af80c61ecc32d8f690b5e126c2288f710b8a17b447a8033121a1ec448286110b6226f46e784890d2117b632d85e48b5f01dc32d8f69006617946e184830e5204a42d745e589ba15e4531452f8bb623047658266809331ac02444f980121f12262c789217d11c63d98dc28007052c7b380030a5d115e3a68d22866b196c7a8404980923a92053c5d50d9d018e03181c71aae029c0ae8e7f02b6240404b40a780c6071c6ab80a71ed236bc7408491006628bc75a42ff8906422c91f414d8812165c0b140a791ea029c73f884d02ea355c7b48daf10de39da053c8f5123a37cc2888d57014e102449686f11205029e7b48daf1cee123c20f891d1be61f4404b406380c635d4053814d1ed234746b982990ca2126c2288f710e3e4b2c9668af2829b23d4053cf691a3a35a40268597014e35cc328829912b64a543db87bd0e420d74553865105fd029e7b48d1d1ad2123c026891d1a5e05340538d6885ff0b441ed8eeb0f0d053651d8d7080c73da40318dcd029a056c22b8096829b018c6408f691b9a023c3d88aa70f523b3464288a500923abc47a88ba80c705347b4847105fe018c6e48dcb1202025c0ad808f0f6224145288ee080c705342388063066a115e0a1875f25ed0cd620482ff0b2e023c3d88905114a1da44808eaa80c7025c0ad847105fe165c04787b1120a2a9c45283350ca20a648fb846100c60b4219ac08f0f5a411424d8eab066a383c01980b308a23dc424189bd260e17942698f9304cd0cd624d819102ca4db47b58fae85ff126c7b485ed1b96115c0ae82fe82c706440b181dc85ff025c20486511ed22eac5d78597034e023c3d887a90f5a1ebc4828ec9208a47dc77086f10e021bdc3c588bd1b0e144401984dd0166425481d9205019603141de833509f203ac0c384c50fb2206c42085b305fd22f6294816323b62c1452b45ed82ba115c04b84090b2e023c3d88905114a1d7c2f68769a3ee501c23045ed811e1ebc78087ad208a115c04b84090b2e383c288803309ba02cc29d80c50de203943c585ed04cd1d7e3cb86e9a01e205222bc1610e0a023c3d887af120a) (ReplayFast.packedGroup 6 0x1dfa003d30928ae345a001c01300c201dc0018c9b000e3f4c03586cb001a018c66084d7258d018e8968cf302ae0acc6df89710c96340c0318cdd04be09c2031c1e521d60d549ae400d86be3e6423191a4800f326c0018d01001a33042bc814b0a224f0c00380910f5e3c04363400d9a02129c0068819037e01aa006cd011936018c679400385220e6403b8c9b195e15e4660851109160fec32b8d0302222784001876302f2001c00683d900d50fee03e8cc0873301dc14883990afe156c3654399852232bc053839900d6248c96343998e5a195c2ad42eb80ee3402148c0a726aa0a42053c077193501860098061253e029a14dcc4b0f9e4e548cf40a7802601847b080a70af20a6c2bc84a7053e0bc40df812480fb01f4257800707f50a7e0df8c92853732841788cc6814f004c88080618136018405384a9086e0bac59e8b39196a335c245858102ae052432586571a1e101c37c8ce3006a46ec3d887a90f5e1fbc3cb8ecd1e0205f40f29085050e0a6c14f82e3046a23c40fe860d0b6a16cc17d85391056143428786748293122c6df40a7813601841cc84a9086e2cfc32b8d0f014e052466343998bca026c030843685d70e6421184370952058404787af1e021c142948cd70b02113c45084d32226338c0b982ea87330e64211843709522cfc32b85791a1e0d7c0538511198d10de2548ca0884712a467c43998732323c7a88cac87330e642f28c988733122c4f44061a61201820c7c399195101866478061192214442bc92710c6a218c0068ecd27e9018604d8061191e193c244818f19264ab44328fbd1926054c3fc84dd0cda446c651418f89362c3c0c780a7192a328c37d8a9c8843134c854414989ae4142030c11d1932057c382857909ba3e44938401380c2052400994b51e5e2e6443287cf0e490c7e81486ed0c85029e0c880a680270524009844f0c9e14a425385791396271433685a080270524227864f086e004c2a685790c36348c336859715f9004e3278489005a02347a9861b0f621ea462587010dee2414452879710ca1af474b84af1062004c211842104e609dc4208859053a235444692df0b9e187a16ad14910a105260a480470ae2026c08e85d905a90c2637d843e85ab129c00a841f0c9e1224251933d050e0abc0cc927d0fb616bc00b80230b8a0c242e185c104be06c410782d50bfa262c1a3831e8bb305242b8811d094e005420f864f0912066493e933d00420a1c62f83090b86170412f827b0361170e8fd8d2686130c2484241498ae2047432784890292129c0df806b033249f40108c5f0bb116be0cc927d004244a42518523243651ec7b586890dd515c608e80770a9a346a0a4c9e91abd047608e905080c301840a48571261252d46a0457180c24a7c0308149096d13c607d81bd0fc21f8c3e781a9224e048a25bd4b500d5121e3d687af03521f94205c0fb07c648f40de4149813612dc9848f61171635b424384a3267a45e41578021063e102c2788d650b7a27a4699864b0cae486c0a48597113913c662f89f51a6512de04d82e480c3515c03040a78b2e126c336844f0a46476c965857109da13ac12b872f1f12181405385fe8957006c21843d9811a3ad43d482871d9a438c1ec44a98cc6128422787910bae0aac27684eb234619047a4873704ae3e242ff418f8322148c62f8f8b0173177405d85c304f6148c0c780b918bd0f6633388b880c30f6404d930900ee346c5a6849d0af20184331844f0f22175c8d1865715fa157c32044718afe1bec39c895e87b34c2469043c18cc6113c2eb85c104be17fa0d5c1ab159501865a680611a450e069be8335a2323a6a0d0c15303422282175c1f305fa057c35941ab86ae06aa08ecc4b10ca2e62031c64f1ea100060318001009201e4241845d137a16fc2dc85ef023a19cc01d842f09be05a428b877d0b2212847c192bc83df48640eb411d88121c4c1ea859d0f0a1b141b34049809204740f788531aad07be08e8f69009207bc114c0771ad62a3c68d41ef800204747b4804900c6192c6b48d711a3a107c24781ef1aea1bec800902f1122144478286e91a5d07be08e8001009235a47b48d1d091e01346b8814d147634ba08ecf690092047411482eb038e07bc024876900c6192c95c42eb8452047402483d88453000408e8f690092018c3258e771cfe36bc0ae841f091e00cc048898f0f52071c412814d0a2237ca0f7c0771cf104760248063023a3da4361807708e104767b4804900c6192c08e8e9f1b821e544c78ea10cbe3a8a08ecf690002018c4928dc9023a197c0a690511b96361c0c9c9130f5104766e485691b9902f619580bc800300ec031800100a60474241845d0ec23f1a08ec00100a600ec031807908ba01fc2f98fc7086611a433b8192809701dc6b54001809200040ec803b0096120c22e861d1f8e10bc2d884d3023a01dc6aa87871c9d012e00081d9009639fc6ab87b700c504766ab87871ca1012e031864b00ee39e40ec80771ea23552000c0010093018c82785eb0be63dc423491c28003018c325845d023a19cc0f78001009226f42d887b300ee346c0ad89088093018c08e867303de000432581290f6613c468f8d210af23a4c56684aa80031cf422e803b0c9601dc00084830c3a26f421785b109a6012c34d80491d1d012e03b8d6d16da012ca0140498d36)) (q (ReplayFast.packedGroup 6 0x46ec62588650f621e5c001809b210a4fbc14381c71fca0732197c62710a50bae9ab805f094a120c04391bd239652cc31b844a848f01d412380771aaa1bcc73d424781c6287c030807500ee06cc1238d5481c7000c03a8d5900c201dc73c802d23960a1c04687b10f5a1e5c0d487d680c301d404d807700c2038c17582e51b590bae17580771fc63552175c09b05cb120c42d8791089e005c00f86c90201091e73d94851c9d038e030807500ee038c6d68d17143e36cca428d9e81c701d403080e300ee091a131c1692639091e50f854d1cf5038e071875f008201dc0c78a731cf5063e22793d081c715346ad406180ea000c6d88d5901c6018472980771cf230ec04d818480c3122c61c8c351f1a312c432923900c238aa0c2c619089e1e442eb89dd0b8216ec27589c9138e168c2e5888910e616dc34a86990d4a1a4c4e689ab0e6e3db4864406189863e3432586570f5201840e340e3800601d46ac8db10d5a3a12070c27b04c501d6001807501c2063c04d80e3030a01ac0538077048e02a466e91bb189621940a787af0fca161c9518175109a340c32b84b0848f06140358077193632bc24580771256053c3d78c4b0fca21942c58d031e8a21320c2c2e500ee326c65780330cc616440c294151a05038e03a80e126aa091c07182eb00d6129c00a90db1935038e001807501c2063c071824785d601dc123429f83ca234401b90d4848f326c3568cae831f01dc67f414b82f2242a070c09b09520382080cbf1085d038604d800300ea04040a5829f048e287c0c780e119ae1e7403840e1893e021c9ab842d239e113c4d785d50bb617149258a1f0906129c244864f037e00cc665860b25421a2433c86e3050e4054070856106020e6409c875919b1063e65a8ca70b0e063a14fc2470e063d8465a4247991e32842538f61053d052e04d807500060404123814b09161ab466b892b189621942c58d0f020a161c07a858f1295091e0a58a1f0d5a338c48681e50f621e5c13b8355048e0fec6634247921a1ec43cb80330dae33e448094151a1d052e650849b0546193c2458483089e287c64a88d125423c142e28891088e26cca0141018952342c64f84a7020232cc0df8f6119a904860bc87bb0d4d047e67d812080eb01d40a582b3023e026c172824700d6161c07d90b5247a43ba0e6c06b005a07340cf85231d76008401f813107c604e488341cd80ee07341a3947702ea0cbc03543478a2e120c0438509094a3aec7c58021002e2fc421784351f1a178c2f88f890f62191c26889050abe0bfa0e6c06b00ee00b452c8587090e0732197c0fb0b0e4412123c0750c4e052e08f807500060a440a5806b048e40dc2c38077005a18647c687b10f5a312c3cb81a910ca0f8c9f7800b008a371c13987310b1e202c4eb424780ee00b49378dc28297000c03a811f0522052c016809b065e452c03b866327de091c6e3432f9fc6047a0a5c0771b86198c03b802d1f1a50543d48ea700c33b3424589a700c2408208fc0750006047c197929f01360b94035807716e6044c6a480310b0e01dc159834702ea067c696813b09e2052c2319238868f01dc75d884d007e35bc1f191611f550cbe03b86271ad5047e04d811f052220842458077005e03dc7d890930cae05d49b94291813612a208fc4a9009502960b484050b22460203ac003013601d414880a5023e038c035832f005a120c2e0905509a603ec495814f216a13e43d6432f865e01dc0168e610b0e03ec8dd87b10f5a1ebc2f4879703521f94242938d07c600fc0568175033e06f409e8e08865f00b42449468823f129c08f806b00ee06fc6b6411f8136038c052c0a5005a01dc99f8ea4814b128c9a584a71ad635dc5c18047002a193c0cc912922f24cf40528021050e0abc19787db0222095c2e28d31023e35342e0924703620d1ca3e411f808e107c01881e5023e314c42888650a16474c9da84b0852301d42278f6105210e66336858f1012269203ac07507320ebc03b83d887333f8c1cc4075800601d21afc14311c90a4608280f7128d01d6148840b06be287c3799311176e369c8dd87b10f5a1e5c0d480f71dca01d40228043048229f2205cfe305230a4468f8d21143e03dc22790df1a2a120c35d835d0ffe501420586f1266e3462148c291143e0a442a693111712353c01884c324de192c32b8d41089e35ec3fd890108221c3c54a8d6488175134a4b83551a220fee0c893e287b31bcc6e243af90420e6603b854d1ad90d7e3798dce852315346bb41ab8d92112203ed30b02860732003cd1f27f235da001c007000606ac1cc8c9705222c8404d8cab00ee33a424e835f091632f42bc807c85230a441ccc61900ee21546744291992e2c8404d8cab091601dc674849d052233346df835f8c96195c0e387310bae468c3204291992e14a448e9195038e00cc23841ab8006001c2948579192e33bc244919508e9052e018886510ce21ac3ff81a90fd24214143840a8223317c2d740078006001c03b93091aa9004e0a085110355001e00180070c4e004a031c5ab0051004e031844f002625f2031c44f135e171402f85290222018c24493cb050e478c1d7886510d2312c45281cd27aa356a088c44f135e176c24f805f21821b340ec8e0b1029004e29484a70025018e4fa8df6800f000c0034061850e05d445c40138b02) (q (ReplayFast.packedGroup 6 0x1dc05380030092520c04e8e791ad6129c001800100d6161c44f409d80ee027405384a700060124a41800100d639ec6b6865b1115027603b80a70092000c04e94830c9e122425380010d9649ea08dc5c109dd027602480a7013a12242538003290600043658d550caa4b3c432886906ba1ffc4528228813b029c02481f30006520c253800300021b2c6aa8361259d012605380491166029c024840f014e012403b86ad1ad5025626a87928093029c04a806b0006129c0248077013a37146b680770006046c1068e608237122c03b8003006a46ec14a87a91d523b3462e89991e75027603b80a7013a047468d409d8af2029c04a806b0006129c04e80488143357c8dd8e56813b49c44318ecd0c9e12240018c5d007e027c1438f3b0c3601dc93d8d6e812b02542c080a700ee027473d89191b890276327848900ee029c04e8dbf1a35027604a80a70b0249c432784891b7e01dc6aa8b6d0c36087204ac18f014e01dc6e28d6d014e01dc001848b032a3a3c63781a7018216040a4864b0cae3aa422e826b0bee027404a8e60813b170488981b30bfd025696387af0fca11740ab80a1013a00fc04a90fb0e2102760ab81e521d60d5401a92c70f523b24766890f1c121eb4822809d02ea046c09b418f8c9e063a0fac1bd007e2c7a0e6c3db07fa10341c541b384e219ec134418f814e01dc0c781b31116346a0d9c00308ba1704488846b08d2444c13584890b0212bc4318ecd10d22294151887b0c4618940ba85c50e4210b42ba418f8912160425788650ffe01dc6df8d1b11a2352205dc0bb1f11029e053800300b2129c62e8048830b126c7b8822d00b200ec0448029015e114413590810e21001e2bc800682533c1489840a78006114402c915c800f161c69f4003800e000c32d84a700ee06140fa848b031e2c945938129195e021c1238cff09062fc40d98263014d06ce5938b250225029e0c780070006029c03b8b2503ea129c32d8129091632bc0438185048e33fc07c8d0319a20fb41628483090a145c66e827f0a5e26444c386f10c560f2c20d834d0db9063e0c781f50556120c2458185000e06cc0e6418f831e07d424582210556120c0c280c100060b1432d808723960bac8de8fd70c5a1ee2155c1f50916061400382470c4e32ca123c0030bda029a110c0070b0e329a0fac0030cb61ed448680a68367021c0cc851703ea18fc8e54185800e06cc0c28489065d061605381b3031e06140c785770006029c32d8220830b000c2d381848443091c09c8220848f120c3bc86f11fdd088615580a68367000c00382c5044206cc9aa4221831e000c0538077000e196c18782210af2161467f8d03126a240406f93b9048d08860c78221014e127c187819923960a1c155890d0286312c29186f4861f01dc003830f0b0e3342187c0a72202050c155c921000508860018077000e0b140d98d00831f029c48680030cb63e52053c18f000e029a0e6cb1105c9063e0e6800700061d346474185800e15e4659410d82ee14c2003c221000601dc32d818f000e07cc24d844f0556272c03c8184800f000c32d8221031e277408688631d9a21a445288650ffe0d7416283af143e07cc2278347057a001c4cf8579051a0c3c690418f80060b140c78220875f0734110436d883a138c30584c908f908860018077068e08846b684890cb612b41b6843a84531844309869d1dda08a49b4430f891201dc001865b24ce0a3c309827326d21c04114c1e9061d08861a3800300ee115c1108347000601dc32d808716e62dbc2418bf102263524018823f249a1d2c25d806b050e16c444c93ca844308841a38229000508861a380771ad612dc001865b274e21a4553857900ee0d1c5b78b7309420b141108d6f0cbe1cc445693e90b2e2bb423b851f0ba60a043858ace8443000c32d8221274d0d1e1a38003005a023462588650816196c1fd851709063f140358003005a0234625886500ee196c90883af07aa3e746e343fb868e000c016808d18962194205865b242201dc9d38dc2868f000c016808d1896219420580770cb6129c21183fb068e170401e80870816066421a85911fae24d43ea923f27823d7c26383211f0110d61fd8003005a02346258865081601dc32d83af09623d4c2bb86f127ca15e47ce8ea687f7000c016808d1896219420580770cb6129c1fd84239f8a1bba1fdc003005a023462588652482108a1a3c6f30816000c7c68c4b10ca196c1fd80870006066421184350906145c16d89350c7e4f2c1a3805b22b510d67c68c4b10ca196c21a8973050e4f2c01f8f7c886b01dc9d38e5e88473e34625886500ee196c9d393ef075e043475287291d51102e0018f8d1896219432d840b084510b6582860088470b140c7440b821a27721fdcfc500d50c3e187927287b319247c643af894e04a49b743998bae468c03a432f891632d2123ccbf18b1073602f885b039908ce79a8962839b000c16281b280eb128403a40e38cc608ca03ac7310cbe1902030c6c514bd000e001807500c201dc67480e30c322152071c07500c201dc67481b3000701d4030800319da026c03b8ce905ca01d4030807719d2000c676848319de277403a80611956122c64b812f19b50186030807501c6091c0e6803d0c4e12942418087013601dc615871c839b091c03a806101c6189c19780771c9e) (ReplayFast.packedGroup 6 0x120c01d820d08ba3f1c6a58085085e16c490c81d70292025a06cc0410922232477240c1857e15aa053d3d31a7d01de0018d6880d7382c09b406581ca0282031c49b088e2874222404b80663c3a024c0f50789007626e90b0802344f4406400d8b2245ea003c3f511a9000e00e84a70006001c000806b002200342c3865b25390036001845d094e001c000806b00961604294800d002201dc6d680531856006406080490076018c32586570bee071c39892c70f621ea43d787971d923c04032911304ca134c388937d265e04346f840659c9e42141438ebb05c2191c0ba8df1045a450c8f840638096001c00884a700060004031404b8092003400380771b5a30ac2538003000203041918e788023129c0018007000201ac008807701b2352422e9113001a346c02982650e224cbc07285c1122211ac269804900ca012c5b8810d014e34b2086c4a5033e105c41c40a782a6196c2c38003007614440598823014e44c443e887910fe00147648f05120a41143f4827324d2184c06381c50512043206cc4a70006001c000806b002201dc02480c10b0e003468d806500962dcc2fb845d094a196c01d8153006e029c696819f294e1e5c78288692262118c90040a789ba03d419a882280cb012400684a70006001c00080771a362dcc06083228023001c429400d80224b640064011803a00342c38077000e24646aa400d894e000c003800100d61a3c0244007800e000c006806504ba09ec008845d0b82444c08d81b109a60be433f8f228023000c02488f50006004403294830c3a103a032c003009223d400194830022001c053806b00ee36840f280d9258e1ec43cb8273050e003444586571b8e101c22e89051752192c0248f7b08f611b448893170de2019206cc0032906001c008803b00ce029c035840f090601dc6d08ba71746161c22e8fc7006a46ec0f2842f0b621ec43d687af09a603d40a788f10f2e41143f280c5038a09cc05883388023000c02488f5002101960248731000600ec13580650d8223cc2f08a970e320ab4a2992070b5648a2050c17927d5018e445806a801b000c02488f5001901460078744803b012447a8002801b001c00194830092014403b801d1b6e0efc03586cb00190076001804900c60efc00e4063800e122c03b80510006129c032804900760a0c031864b01b2313472b80a113be0efc22e826b006a1ebc03586cb1d6a1f940ab81cd28010366003848b0092000c0ca83bf00d5018e29482831322199c38d8309132901460288007014e01ac03b80032906370c16e8e8c80a3001c053806b00ee000ca418483002236dc7cc87b10fde18747e384db1b41004600380a725b201aa003c00300a2019402484a908ba09ac3319459000e09ec2dd85c1036a51247e385ff267606c4234846b1d6e514c06c8f22800f000c02480650952520c4108063000601241df805100ca12a4025806b000e198c135845d091601dc6a489711ade101c0088d2d023a00fc96a885682971cc4331826b28923dec54b846d1f8e17842a383a307290476203845d04d61c442548d490cc6516425085f70e62036405d828728a6421447988030de23c040a990428177128422e826b0cc6516401d8f7b152e22c4236822d1f8e02ec2ac40118916000c2888141002205e42a181f480a3000c02880a7003901460538063000e0124141800300ca00ec254845d04d6198c035804b00a25164382811d00ee35240a5818f0b621814183877114d1063e38281590a5618543f08891039a3c149c682de82971c140ac8173148d047602586cb094e1c6c2d08b010cae221a071c4dd05fa03d40d040519a8e01446af40a780060efc024406380060194024801f88ba09ac331945909063f1c2df803b085e16e41df8c5d1dd2020c00f80550d0e1dbc18b83510696180c31e80e28093018c11480770006063c02484831f8e16c41b984a7000600040358e7b0cb601c60a7890880c70124001861d000600ec024819b031e07bc03b80652906120c033845d1f8e10bc26984df0452018c6cd8dc5177201c48dd814f0b0e11e47c4803501ea1eb4877904502ea3a6c0628d8b015e1ff2031c049031e066c0f780030076120c03b845d085e134c1148065048e0164126826b04ce03947e384df03563e2408e803323761eb4a0a904504d2192c0a58e4d09fa053c0538603018a385c2ed80af0112018a134d1bb0f622414001876700910476019848b1c42053c2c380a7268237b432b811d1cd9091e02480030076120c22e842f09be134c7e3818f00d631bc0198f890b0e03d405390ef1c1205d40b3836326d908a602480030906063c03b822883df066c0018065031e012403b861d090600ec22e8373085e021463781ee8463117421781ef0109066e00180490c3a0124001818f090600ec03b822908ba0dcc7e3842f1d1e066c730422986e635b20c7c077031d0516059814511d50886867830d09c248ca0d9c0b3053d063e0d9818f0092000c2418fc70b62129c001800107ca01aa10ec0e5115506ce0c780490006120c30e8fc7000616c4a4181b322e61ab46d041b38006317401f94831a3629cc6a4418f800608c4024414b8906470c98384df08a201640d58f890e1216e42708407060905263f688d0823b1c2420381670751029e74d931b029502760b3836307590126053809d1166))))) (q (q (q (ReplayFast.packedGroup 6 0xa7c01b82a3210a200482287450012156a1d8c1530713446c43e8905284d0e160498010866f3f9c1714333912e3c0400e432389ba076c88c853c82bf057c16e40ff834e024c07f4111a202044216ec02f22ed0a9e58a8322813b1c3404e42a589c21dba137c4a31511084626584e8839300cc2cc40ff8af2021444980fe823b13742bd86fb05b903fe04280ff048e000497e848481ff083424280f70022137412f85c1007a121402082a3092215647d340b98a4602e462f4085823a021407f81c9066e08444f88e1f1c46332c32686fb1f4108464f884951e6e16c482082110f2a09a40e342118d3638aa0e4c08501fe004469a89f11a86193437d900511a104be326851a81ff021407f811d092209bc0e4812f27a6124415282a705320842153d3d30b2a1254152802d08fe116425a864b13e24f840e342a599b6161401585a30d35072613784950b2a11fc22c84b50c9627c49e981c9054a0bbc2ca849513e2116413781c71aba15ec15342dd8a22076c88c8534854f11fc4988aff0dca3d2c38b86b10e8d0a962488c97194640044488ecd10be110c89084610a1645b20e4c4950b2a11fc22c84b50c9627c49e98d45192a35440e486fb0e4509be9e9801104de4f4c01a8f7f19da2cd4598869084df394c6108c1f07b23382134c64d131d03fe1378084819314ec6b08538810b047404282ad07f63b5c23d40a387f6137423d815d006a122c24380970b5a05cc17e87b10f521eb43f7883d1d9a41141d8859b0192032c0758125015e002429181350db60d540ba8389070a028c37f8aa8810b047404280ff000209a482887a91d9a3b5c16f81c9057d09a615584490c5e0c3a07fc2c501360214019811d04d23b5c07f425589ba057404b85ad05fa1ec43d6883d208a166c06480cb01ee0ea405785230e0a06441ef8388836713742d687ad208a166c072903481ff04740428033058a026c13485a704d6132422e8c5d0076413c8db803f01fe0d3420f82a504aa06cc1d742a584d6025c4f987a7085909a616284910556122424d815d09ba09a415f804101ee022c6ec87a90f5a3b340d490450da601b406282a5054e0ccc0588eda84d309ac134845d0076413c12c91b706ba0b7412a83c50326218216ec26b012e27cc93b82dd0c960a0c8b84085823a0a7c04280010a8e091a042c0110ae20a7c042826b098608b422e803b209e46dc12c807704aa1d5c23c408589ba117404280e50b3615343e445ad8a5e523a2d3cf7f061d166e2978a4f012d166617584db0d220c121dac3b50f621eb43f7904507931a0c35583c8823b04742bcc0331cdd0f2648d83c8897b02bc0598c8b0751115617e83c909ea032a041c26b08be12043378455010612f42bc859b04c1161666d8b1b162e1a42209c4810b090f2601a86ce82934cac1e48412814f28344fe837513f500460a484371126052468f80a70b32356414c843713e235e4008932c8b3305246a685991a3d168e2d885668b3312442cc8c9f00823bea2ccc437092a4ad22c5c59928f10526a5e81488b0f113410145858ce239d22c0c44d158115fe2c687788af325bc1a886a88293029c0cd8149090a15e40178a1f00ee43fc47780988af3066c2b8c485053e01042adc4911df5052630e81488ab31f0c3ff85c704e505260538149033515363cb88d082930a7c261822d0906117401d8fc7085e16c42df85b909be0d9c349814921ca025c0ba817908f2059c2d645478c5e1212053c11d1a7e347c0538c9f086e4bf46ac826f8cde09ba053c11d014e10da08ec11d0a8d115633784548a8f344c23d84590a8e124c8038d430c9a1534649810525fa03dc50b866f1a6d153622c84811e6e4a4c2c685df295d151e69d847b112637f469a454388b209ac3378c5d0106015c02a8b12823b52f408e40c1818215b220ac59b0ed9000e00184148a5f000c34b452b8006290a28fc003145d1426001883e89fb000c56344f98006506a278c00326c113be0018bda89b7000c59444d780062caa26ac003165d13460018bdc8993000c63d40978006025a261c00316ed12ee0018b74896f000c6b944b180062de2257c00318c912b60018e44894f000c5d7449d8006318224dc003182d122e0018bf68913000c60d448780062fea242c003193911ee0018d3c88f3000c6974475800635d2238c00317f9115e0018bb08897000c7404449800639fa223c003186110fe0018c2c8877000c6194437800635c221ac00318ed10b60018eac8847000c683441b80063aaa20bc0031d5d103e0018e288817000c72343fb8006390a1f2c0031b0d0f560018e0e878b000c6f443af800638321d6c0031c210ea60018cc2872b000c702438b800637ca1b1c0031d410d860018cfc86bb000c72e434d80063a7a1a3c0031ced0cd60018c66865f000c751430f80063412186c0031a110c260018cd2860b000c67542eb80062cb216fc0031ca10b760018e68857f000c66f42ad80063872155c0031cc90a7e0018d4a852b000c733428980063062134c0031839091e0018d56845b000c5bd42298006372a0fac0031b2d07be0018da283af000c6e441cd80062eb20d8c003175506ae0018dc08343000c658419b800634720cac0031b99063e0018dae823b000c68e811d01b232720c5c5910a2e05940c581911739047678d80031a3a000c0008b7716f6) (ReplayFast.packedGroup 6 0x5064660409f820a05b479a817b198a15f426e80f5125627ac3d785931e02446c66440598106012402c801303723c6c14d40598092016407a809f002637dc6f18cee813f004c49587a902fe19bc10140598026041407a816d00b2384c6f18d0a80b3004c0a7857d00b202844f580cd0f5e13747808593013d0bb609e817b805a519a04fd11b1c2d020e024809f02f6020a125c45f209505ee4498f3707d21ad4768849701360224049817b0a3a473c26f8f810cc20c9a0bdc17b1e6e16c4768845b08fe394c8dd80f5029e412c3d887af0aee24143f286650c22071412581c682f73b440ab8f370b6205ea171c9f1038d020e04f80491126020a0bec17d0911020e0248013037203d449587b10f5a1fbc822829b07d2137c79b86b508b611fc04d8089010616e461f8e550d260f2424a858d0dca4fcc0ec429b87b23a120dcc0491e6e16c40ab83d902f727c40dc8b22813f05ec04f424b8ea218520c2c6fb0c2905ee4498048820311340bd409f813e3bd4024409f81360124009809f24a633ba04fc09f020105fe2268fe102f75064680410181ea19bc22c82030cde11640bf847f0112004c0a780cd020232243d78493091252bc3f28577037a05f40ba817b0e8d05fe23f8013040639ac1da8e98813f004c07a85290afa055c06687af0fca06f40ba80130a5203343d78f0108fe022422c809f092a148c2448f8b02f61d1c0bec67b1ce105ee22c847f011216e42df852506da11f4409860b0036237204fc1570afa137404f41019a1639ac86e8ea4819b46ec67191a11cd5027e88d88a113e222d2024c049013e004c06680590202112c1c5868f006643641a341019fe618741d7838506990336024809f0136004c0668101089610ec224868f12563f5c1a387a91dc605ec9174101802624ac3d481011d9a004c30e85c108360d347e386631daa11b41a281b4820318741e0841a819b012402cc1f302ae15f407a892b09ba37643d787e51e0207140de801d223614f4198852d02fe207a024c033013e026c009803b0092112c00c843b05be23d40a7892b068e1ec43d687af21b221bc3cb90450fca3c041c5817502fe148c02c8449090601965f88cf480b303d4294857d09ba038c3a281c5223614f406380af001e0cc41f78131135a09da024c09f0136012401d803300261174135805900ca0b8c331945912561ea43d68ecd208a033486c8ed5075e0a1c24189bd094210bc2dc85bf09be1a4c7c08644819b0d741ca834d074a120c467406589520a5420d83d51256120c3d69307208a092a02cc26b0066019c294857d02ae467c0b687a90f5a1ebc76690450fca3c0402c88f50cc6019420f848f009a298476a82ed02fa13bc1e280f509ba1d140e2853d001e0ce4761860d146501962be84f707290166009806507a9012604f809b011200ec019845d04d6033402c81850cc6516404687a91d9a0124080841f009a449476a8175050e0a6c24189bd02ce10bc9b684df15f10a6e135845d28b2053c15590ad0bee099e057849a820304041a64049806602343d690450f621fbc024810189060402024c2ab01ea01220c2c03300260a541b1841b01ea053c495886f09061eb40ba842f076a41142698097018a059c8d5405984d61174044803b0066004c02c84a904ce106c0728261029e24ac24189bd0f5a4c1c2d5904509a643c401440cd84d611740198529233e1ea43d78ecd1e02033404b81850536198ca2c8353224a3b540ba8287094217dc24d802101be02ec54f449b826204dc5558ab0878f23dc13b435388ba00cc8cf87af1e02033404b87ad208a1ec43cb81570afa0d7426e92050e8a421488d850b015e0a1c0a5832e8537467c3d78f010fca1eb482287a91d9a055c2be801306c603d426e92050e8a449476a911b0a1602bc0ba8287082e1b6c2489448830b00cc8cf87ad208a055c0c240a182f20a6c3f080a080cb05e4009857d14c20a6c1b187e100ca099a171c3d521b20d8a066c1550afa354c06688a0813f0d4c07a810511c6004c9298423060a0f0433185c104be00cc0a7892b06c2253c4a687a90f5a123c02690d910de18347669045013e20941d4817512a6445c143850b026e0f1c171435381ea041404d87d3006603d4082801324a6108c15f84a9029e46ec1b090d9126e24f43d687af075241143f2852309220d4c18744918e8a02bc160435382ce0a0a160c5290afa05cc0de839326450a8e40388708533164c20c4149930e05244c040d9820a48d2009c0d91126004c30c809305460d4a0e4c261058203fe1928f2c81b3004c06c849103920a6404980ff0c32117455783528923004c2bc8246828305040ab847886a70af41a941c983921212244c4951ded1186335945a888703ec2be8e2e87bf16242be842c85e719c41794049812e166c863804887631ebc3f280a0870b00cc86c40138af2036400943038f764082090c14102410b0e4a78211928e12cc4a540858b2622d2009c085112602141c2848504ba00e429480ff0126186423d822d0afa137407a815308ba17048898fc704221074151846908d6004c13d83030236131c17c8881018e01dc88887c0802714a420e847b02a6025c0b98f130e0a004c52689ef08f20b0c13086be810b0e1404283df01fe324c26e83b113e2328a1efc0ff0c320f6623f83730a8502161c28093010a)) (q (ReplayFast.packedGroup 6 0x2ec09f817902aa2b04009808f24a604043d441798026494c67c413f80320b140428059029202ec0098ca11aca03ec1f084950b1a04fc2c4843d1af504fe4dc906d129504860098d771a6635942be813e81c703d448680330f5a411474d408580b2052405d8019002605e409080e307a205cc04787af0fca02149b885890afa05f20e4c705274a411a042ce990afa2ecc07a808513d5038e6bb80e31ac905e60bc857d0a5201640a48019058a1a2c0a9817312ce25842c9822282f3016405d8019058a004c34581211d3205cc1e883e112c104d60098d7701ff494c68540c182ae3cca02cc0c100b202ec009876502da052404980f518aa03fc22d89e681ff12543b2816d18aa3cf479b83e908b61ad420e871f09c6131c2ba856d0b2603fc39d4059826a03040a480bb002603d43b5805902f231541cd893c80b3004c05d80c10ed603d409a8523029200640bc8c55128a0fb40be857d1296164c6878d7b005e01648d0417d93e23ac209ac0bb020a02240608135029105e6044813588fe05f41f440c1802602ec060824301ea07241ed814900320a2c48687b10f5a1ebc3cb90450fca06ec9308179053503060e4814901760064162824b042a092c0b3851d1362022424084950b1a12242bf87771f06030438a8391098e3d7c1808135089a16a425541c98392052405d828c853700cc0098e170e26442426980c5001e447a146c0f500261334325828d125600cc92987ad208a0a6c74d84d320ad0a6e78d8cc6851b004c6998de31e363282145c013048603d4699817903761f843ef87cf1d9a3f2c8084243829e04ec69941c9829202ec00c8013012603d412183ed049635ec0a781c8849712042c541c982ce0b1449b937b0392041c4ae834f0cb9090e05d801901ea0b1404989450392239a0a4c28b01760064121824b07b60b140498281051a0522121c013017612dc00980bb04960f6c00c80f51256053c3d787e524c206ec20b817904860f52071c1590afa03d426e80e2849700641258985012d092e05d8019058a004c049828b049619cc20b83ed0cb20af43a4428b802602ec20d8013017615f400c8781096d092e05d801304860f5400c84b723c21ec43d487970a06447a121c71302ce120c89f41d582de294c4b041a5901e0b3a0c0c987131a37fc4ca413f8a2621dc09f40d98b12036205dcef5017501663d687af00b224f206cc659058502ee00c8181020a069407a81d502a624dc0b680bb003203d40c08105034a07542be894b0b42137406c86770f02130c1cc41d581ea10dc21a84c903aa053c48687af0fca468c2eb926100ea10b20c0c1a5003203d434781d502a6060449b80bb02d906060ea857d01ea060426e815301261284121816d08f23cf44b28967240a4cbc2d0850b1c65090e0ea80bb8a46054c2be84a101ea2e843c0807708ea36ec05d873106aa05d418841d5886e24941a641a59dea048408284a10a2e03d400c82c5012623843ea81b903aa24f40d2827f05ae1dca0eac8e1058a024c146893d127e0a0413f862d13620c9c3b941b989060b944ee828909ae130c3078f8c836b163428b9049256505fe240824b07d2022445181b88297053c32c890882430064162845d0c3a4f42071c3e1276d0336028827280cb0fb437d9386809312042c6824a8033019402480190026091c6ad80bf8cc21332041c0f5016642ca032c0650092006400984b71e363284082802f002612dc78d8ca101f6163424a908f0f3e50646b6844d142a104c2c48d7a80cb020c76888f5003201dc024809b00ca11e4026848f083e187417a829e80cb120c01d822d01120192041c01901ea0414024808301361214116929711c21e843cf8ee309422fc44a482e511c2238c2428041045a01dc917877309e60a7c4a885f9078602fc4a04083819a012602480830032091a04fcf012929020e024801900263bd46ad40498032020c024843700263b446bb40498106012400c822d002612dc04d80a1013d02ee3dd912481430974250803b08ba198c88985f70b8206d47e386050e6211b458286d1056215d41ad9206813f006400984b701360a4403b822d0bee15f414f80e3012e00dc26e80f5002612dc3a08479013e152c14380bb0042052a04fc04d091e107c00984b7094213740a980f50afa11d42d086fb22364e1c43e887510f22414743886d0c2613943aa85068107020c00c8ef5002635dc0098ca1008203ec26e802f02a6224c4f88d4f1af61bec88d887d10f224140d4904500da031c0fd8614810700640418019090a0a4404f834d0942378c94b83af0f3e148c121409f852200642be80fb094201dc247812108f2148c082894b02a64a5c2d0830305161e7a041c013096d016682287e50921012676883d88033012444980490106016404f80a11da2006404d809302fe06e676883e908fe125c330824b064e14fa0bfc3e909a63b4447a817f02f715f40bd417f9ca60ba473c417b827a14448f640a19da200641f484d308b6026c23f8bcd029e24ac3d78f010cca2fc40e3911b1be9027e02480590106027c0bc80a105da00cc0ea90d919da160467440a18092020c02c809f0142033633484cc814311fc33482ed019a113405040cd82f200cc0ea90d919fd028624b84b50aee03d41d8892a813f027c0a7817b1979027e04f866924a624ac3d48203089a) (q (ReplayFast.packedGroup 6 0x3b249d98879212a01dc024853b0a6e05d480a84750de215dc1438409089e26bc92585c50bb6175427684eb0c42131439085e70f0904d623c80770a22107c2468101104d04c623c829f00ee144420f848d277d04061478651120a2a9c3cb8ee1059e3bb42d883cc81d70bbc14f40bf800600040d380bf060a108c82887b10f2e066407583a921562052075d0510f5a41143d48ec90f622a9c0ae8651121200cc7a184dd0a2202cc55b90952766031406583bd06c203ac80a8187050e1f6416782d110360da205fc02d020213740ae80bf01221eb462f9045015e0b72080c1011f1a13740ae87ad208a076c16e825b07a904067c687ad208a1ec43cb84dd02ba0402093c651051e1d6c04783db0f621ea448292e5279a47da055c087045d01d6895905080d31ec440a87972941000e0018069086e112420d8651012e00041878f8d005a1ec43d487ad1ea624143cb904500ea3b842d880ab069a14bc227857309a604067ef82dc81573b8c9d9934d0a16139425181990c6101a603484b700d200041238485012e3a4c44a904511223c140804069812e000404381610156108c3828f8d007a1eb43d790451e02137485c81db02be14ec1b183d5015e142c0cc8069239502ae04b8161024e02ac26e90670e0a1eb43d780ff208a3c042bb81db02be14ec0cc838b015e142c87a80dc824f025c035c1610e0a19447a7406983da01aa001c003086e12dc1238001012e0a7c2428e9301ee137444a90450b35000e04b8001006614bc001812704aa0a52001c03308920c3c1558003012208fc07b87b10f5a1fbc0d4904500d201b2093c52f0066025c00080910f622414749825505bd04863e187ff1435040626e8eed001e057a064c0b3024e076a032c517007a0bfa026c1e5104a0f1c3c6401d907622d200cd46d0b79004e2c18064801b003481f8018801b004c00e84b7001a3f8c211400d801a4f4c00c400d8026007425b804d052a00d4006841b0032000482887a90f5a1ebc76490451e0204041ea80c90365040626e815d0002144405990f3212a14dc062841702ea15dc10e40c9800210140b1814d0aee105c049c6fb01fd013600c820d0001003600e801309060dcc1b1861d052a003404b90670f521eb4771904502b600cc00e8019002648bc22a80af0166322c1ea400d8026007414a80190002101400e801309060dcc1b1804d083e003419e83d480eb1bf4382842c803b007400c8595008311fc955401d803a01040498fe300e902fe173838a814300b422483af1f1a03dc0a180b30f5a06a4822806d018a08fc2699113055501d600c800101560c3c05f84d709aa175c8d180750201024e00c80010316024c00080ab037202fa020c019003a000424282470082028421b80c900ee123c0908a3b08f1048648e8ba508e9032600c801d000212140508437098608b48d1885b0bae008403a84750df615ec064843708ea15ec0c8852318be04c438d80f713aa074c4a940a18082130c25080190a2e0b942c881f100ed00760508fe30039028e1738394803b028402082c50522198c00c801300ee123c0518437024211d437d857b019210dc20f84bb005e03dc26e91830a1a143c09a80970a5e007443e887510f2241477181a9208a185493288fb018e1a9455a4135845a02e462f8815053e02bc1aa85cc8243123c20f8597123a3a0c16a847881470284162829100ee010425080190a2e16440f840a1858a0a4400c83bf090a0d84247804d01460c3c050810181aa0c3207fc15d09ba279482840a1883e247418a83a902861bc4288914908ce214405040a3877e0b141488361083e135425084830b22028c0198143097a218485687a90f5a0afc3c69045007a170412f883503c6108410740d5a0a21bec2bd85d081730644162809b0171032623c84370a120c8a05fc92506c102ee1df80008157000418240a3903a0162042d19104ed016624180892336016430382a480931bec8114019802600640428d410032021400980a319ae12b44498e211f1a1eb40d487b1120a01040248e4901ee13746ec820503f627c40c28e4c8147006400980851a8200640098085095a224c710804907b238b479b85b11c9200d404687b1120a421c4f88e4c810b3bd404240a19e020322042c01900920fec23d808503060c22042c01908f600cc042840f0d1e1eac3774085803201241fd847b08e22fe482887a91d9a12a4050866304d617dc37782ad091e3b5489280a3050e05d4026841f02ba1d5c85682670249012600c80490026021466b8d41005a010425680ab1c7e506431440ab80320124009858109590216009801900923c6c25640498092021400c80bf0611024e020807c810b3f8c00c80bf08f5012600c80930c3a23d40428049024a11ec15686ef028602cc20f804d2159021601d848308ba10bc26f8fc70b7e02240bf8bf908e252ca02cc0890a3a11f200cc059029202ec00c82c5010a02ac06a810114a605bc09a81790afa0f844b3829903a9035605580590176006409f81208157006405d8059010a0404055817907c2004c06a857d01fd035606a808f0f5e1f943d8883d038a4d9c07d81750392342a0bcc0131d32291467c40ab80320b140428059029202ec0098d77194235942be870501f602ac1f0815903024e1c3f0828509a611fc62085b120a9040604280590292) (ReplayFast.packedGroup 6 0x1a2434684cf2871046e00681d7058a186415e828f06ed03fe08d805301fe126422f803b1e6e11fc7dc807e823700340eb8da51a3e46ec3d8890506f503fe00682c50c32001a070cc9f01c2338430491ba81c3224c18740b1816211f205cc64d03f102c651480a10ad5007616281a70a521c6c20c839d137e0072055c6890a420284516856a81431484a5540758d1a182c2a0406b858a026c2a9406987be102a011c0070006075c114819b09ba008c035806903ea03d403a81ef04f6057482887ad208a031c17c811a80eb00cc26e857d01ea0e041b7815d094e06c482880ff0f621eb43cb90450e8a031c05882fb210a513414e82a1105e4baa034c06b0046000c0cd800708ae075c11480750a2201a203ac03b00e9020610681ee80eb41441c187a9276606aa035c02306de000c0cd803303ae137400382c5034203dc03581f5020a15f48d08443070237644a587ad0f5e0cc42d090450fca1cf43a292a901622122035c0030046075c0cd800708ae01ac034c3e500d202e40f7406980d24142035c2e70341008e001819b000e075c1148097004602840fa4023812e066c0eb815d09ba073422b870520ce27cc07f87b10f5e06542bb89051e02185429d85b10a16008c01d845d1e763f1c12c8469188d008e0eb819b012e1c1426e815d20ce1ebc780853b0a220f940c8850b0f5a41143d8879703420b74057800f1e3900560b08532800f000c0eb819b031e129c0d8822909ba0574019800703ea15f407a9051240a0e046ec87a90f5a1ebc286850f208a1f947808745037a071429e800f001202c41db818907ce1a843ec881b0fe6210428f852d046e1724112400783ae066c0ae84dd0002068407b80748007000c003841b00d60d3400a8049069a520c1878047002a107c21b802d09920b1404d83af028602cc251933d033245e48948287055e008400b8023015642b478782ab01c2025a035c41b037e3d841fd40078006001c080808100a201ac01691a10f5a06a404c810f837e0d8a080c47b037e12da040c08100050326a4181bf0845020624f805f221a001c040805100d6028c05fc4b7002a01da035d48300d5028e01691a10f5a46740514081800e3cd4a41808108f6121407a84790afa137401783808103520c0408309075213740bd4081810215f48d080fb0f5e1f94745408185ce0492035c423002a0d82028c4ad002a1bba025c57d1db1001e003881929064cf47b0828700a212dc242847900ee144402581da80a30574028842307520d840198193012101460ae84dd005a02443d887ad0f2e4114139800f05b9001e024800680971f2c17b4049a67a45e415780210221001e04b948302e2001c24280c908f1001ea41933d033244a41438b9d000e15dc2cb802d1e1e0eb437f80fe800f012c1d440038006001c1fd8449083610dc0a780f5006619444868f5312121ec43d7869d0f2e1f94930804906de0144087875b23a20f741f9405188920fec21b890d0f5a411420d814f00660ebc0b680b301860be4093404988920fec21b805108361944029809700920f84835828705c101461fd80f5020a03ac1194049886e0fec22483af23c21ec4553841b0ca2025c4f1828700a62aca003c003000e103c123804900a615f426e80f500660e0405f838a8093091c182802d0091001e001800700d604a4040805300a212dc01980bf921a1ec43d68797208a0b843a2828722390146001806b0252020400386510076043c2be806706de13740a980f50026014414780bf053e04c429e85370dee118c08080c70f922a9c45282cf25864da4795814c82030a3c32882f902021f9c0e283dd0a5a205c41688ed1eb61c9c13a88a7270904c643e8879048a040205fc28f0ca200dc95f812110023c14407904511220b3c06381fb0c2101460358129010200cc48687b10f5a1e5c82280511dd9001e0358129010215f400384b705e20f52003c06b0252020401d815309ba03d40038479017e376417c8148800f03d426e803b0afa14449be920510f20914003408180a612b4328803b08f602040ae8033121202442d887b10f521e5c76487250a460b841438f09046a42bc77691d1055a078c1aa92150265020609280b3028e144401d84dd095a1944029847b02da00cc04887a90f5a4ecc82284a30dde03142288f7101ca02042f58a54825301ac082812901ea08cc441813f127904a6082806b061203dc23d815d127a04fc49b40078afa050409484790a220a3c25d84b10ca204d40808451135e21f489885c50e5614e49be8f0510be4b9431086f71dda4b7c0f58006825311e4288865102620a7c2288129257d053632882d125d218920a4c08f02021ec2024c40f048e055c2be830501f646843d687af03521f9404c8048827f0e4c90d816c81d7128c7b140bfa15e0f12035c06b048e01ac04b847b0afa12dc1998e9280d7025c278806b081e02862be870501fd01ae04b806b0afa1fd2035c06b095901be082893701ea03dc18440499d160d1a001c003009210dc000830f0892106c7c687b10f2e28441a6844f051e09d47768355001620540504049800602fc0378049048d01be0008484809312dc07b802f009203ac03b8047102a0d5403788df23a103ae0c68651239603ac22789dd135e11ac2ed8e0b0e65012626e84c30ca2142423c851103b61f243e09045114a)))) (q (q (ReplayFast.packedGroup 6 0x2ec0f9836f034e03d4082815105fa00dc24280c90506024425289f90f620c1c47c879700d613fc2b094a6831707cc1b780f503fd05660aa8159086d00362c486590381000e0068002804700340114189801a4a220c3c00d09f1061600682a8830700342534181801a115a0bfc00d030d05f60068db082f700346554179801a37120b7c00d194905ae00683e482cb00346e14163801a32ca0b0c00d1b39057e0068d9082b700346904149801a348a0a3c00d1a2d05160068dd0828300346d94135801a374a099c00d1b3504c60068dce825300341144127801a366208dc00d03e9041e00681ee81ff003468a40f3801a36a2073c00d1b4903960068cb681c300340eb40db801a2e6a06bc00d177d033600681cc819700340d840c7801a06aa05dc00d0341029e006819a810300340ca4057801a2eea02ac00d00aa007c58a803b00a6008c252845d085e10cc23680db00ae01fa035c06b14062ba42808ae280d701ac50084fb15cd01ae27a84f31415015e2f9920a80ab00ec2418cf4807300e40a1847a807304ec0a18478803f003400f800103ea066c01c81d70afa015417883e480ab00340fa81d7001a066c96387ad208a1ec43cb81570afa148c01980f50e8a3ccc057800f02ea3c7201cc00d003e00040fa819b0072025c0aa818f07c2023c3d887af154e1f9407a81bb24c205d40ca884d1fea08a201cc00d003e00040cd81f5031e00e41f2813d0066120c048800d01ea1eb43d790450fca3a6c93084d3032a145c6dc4039801a007c000819b001a059c0fa818f01ea053c49b937b04c2041ca398317069e25844ac82c705722572014c57d01ea00dc013c4dd0701007e006801f0f620204047819a803f003403581ef010209740cd801f125601543d685b1208a00e4013924705f2231a013c00d007201ac0f780550b62007c0cd892b0f5e3c043f287ad208a00cc3cb808104ba069c014802703c609dc1aa80cd1d36031c1f282f9041609ec04b837906e2015c0eb851d28c1015e294853b02e644ca01cc00d00aa16c4269923309ba075a014c00d00d607bc02a85b1003e066c49587ad208a1ea47648033107a1e5c040803904ba4bb4107827b05f2025c02b802901120f940598357288206bc0614057801a007c0cd892b0f5a411402a85b1006601ac0f7808104ba03d488b4055801a2414040819b003e24ac48486150f5e1f9402a81950ea21d3c06681c480ab00340cd80811212241430a80bb0196025c0eb801f12561ebc3f28797034e015401381e30dae09dc1f2835506ea463c6f78175019a06ea02ac00d033601ac0f780811212241430a80bb0196075c378803904ba015410780a7019a015a053c00d00d607bc01c825d003e069c22b81cd07fa1034427807f1186109ca39868706b6035c23783651bdd015e0068097003e066c49587af0fca1eb482286f10c9600cc3cb808100ae029c13b800f01860dfc50981c51ed61452053c37506f2283a02bc00d0c961e5c03581ef04ba015c053800f066d029e0068351012e007c0cd892b0f5e1f943d690450de200cc03581ef010200e40d380c3018a0dfc26981c50aee15540b580890d0d015e378858f0f150156006806b03de066c04089090c96241430a86f10176032c053801f12561eb482280330f2e00e412e8457039a0be410388ff019a030c88b800f005209cc02b8055050e513a066c0f5003d029e04b803904ba007c97682090d6e130447e83410f063dac07a80a6819700340eb873d003e066c49587ad208a1bc432580330f2e01ac0f780810072097425381b106de09ec1388407050e09cc13a800f03c607a41aa86d904120eac17c81670186032c1f280e701e61a7c1ac87f3119502ee00689050336185404089090e0a025c006864b00d607bc12e8271050e007c0cd892b0f5a4114019879701990206006819b029e007a035c00d08ba066c01a801f007601ac0eb89bd090616c421780f5029e24ac26987b10f5a1e1c3cb9045012e3a6c06283e5015e003c0b3808480d7003422e819b006a007c0ab80910f621ebc48287971e0201ac04b8705262e11b404082290176065436f84d327fa49e205dd38d1ef5020600685290c32008a035c00d0a52008c006836f033600d400f815701221ebc78087b10f2e241422e84a7036207941398277050e0eec03581950df65254395832d223618547ad850d0d4616cc419406b8cc6101c7bd8a970e6211b448886d5262d007e0068081001a07d4035801f001a02ec011401f801a06540e6819b01c2025c4f9801f0451038600681f308ae073401d8483046101ae00681f508ae038403580e103e6025c110800d01c2120c0cd859d20ce1eb482280e507ca05948cd81e109a61a12072d0670f5a411417e8037028a117457a40e1801a0efc01140bd800e106a025d1a10f5e1f94025406f861e121406a830d001a1214019830f02ba13740d084a309aa135c82887b10f521eb43cb8ec9208a01bc1438273001e1d1406283090e4a0394189406f89463f6499e819f02da3cd4037407b94461cfc5104007801a001c03d80bd1b62073c22440bd80f61864006948303ae4f4c1ec407b801a001c6768cb325ba0c3a003c00d058a186407080070236014c07f8039058a186424c92870eba423415d808700a612643ae928706560c64115822700f6041c370847f017a) (q (ReplayFast.packedGroup 6 0xc6c19283290eea2b0a03ac0010026001424a847f274200040098459000901be01584d3102501ae449800480c300040a9801280b3021c3f84049863e06741e78fd8807b0a3c0304001a07e00f4000816b007a004402485290046247406a80808003000401e80bb00220b9c024c03d00220164024859f0001016602489f100b2012401e80bb1202025c50880f7018e120c4ee844f076a041a024c04900b300f481f80e0809300f40088059082a012404488e9050205a41af4065819e05fa024c5910092010402c404980b212042c88049248901862b281a48093120424a85170162114c05580750091017628b84951f061ddc263897480b300f402c8001017600b404085910a2e193424189f3012e05a413c855680b300f409484a1007a000405d802d019a06042c880f7090601640b58861030e02cc3d887ad120a411406182dd09a6098c032809705fa041a024cfcd036a0c9439d403d809244a42ca8f61007a01bc0cc84a307ee11ac6d5805d0ad901267b0806f0046012449a803d00de128c894805da0b601aa024c06f05b6008a01ec03d01360b1418e805c807b012401e84a300de008c28b92cb00bb01bc0cc84a300ba045a01ec5970332128c037804900463ed4397851701a200f49e080871ec210440528343230244a40ef8fcd012e3af4952868d0c160a0c23e854f157101262cb866b08fe06da01ec1990b2e4f04251808701a200f47b0926d22f234ac894933d0042005c8ad83ff03ba3f3c85092cb00c2038c1a4867127f601240b840e3a67a0664695806f057500f606880e30332165c9e084a3007a03fc7da8fd70e5e3d84263808701be3d7c190805b049d03fe037802281c706642cb806f007a128c04380230a2e3ed491f91cf0e5e3efa068c0e301a245e2071c5970332128c2b6846b235201bc4fb802281a3165c0cc856f0e6a01bc953933c80df038c8bc805f00423f4c7b480ff028601bc06881970221034606080d1048e03540e340d181a211e408e847481a30324016812101a103060608436828711fc1fb40ffa2f2016c02f8199115e3f3c07f41218cb24f7a07fc59722bd038e49a85910a2e45e402d805f0332120c7e68f5f0cfa098c45f855081a310b423a82e7075903260a18508818328441a640af861a0014000840a81431264043847708e602842ba40a99e5e158492540a7814e33240548cbd015e33145d98c90815f52f400240a982de4b7400240a7800a11fc0b784991fb902760d3814f13d902160d1935880270c240428cd71926004ca5e8cd4810b3bd41844013802609a466c406b8e76068c035401393e20c22000c0130001020e033810480f70c64068406b87ae3f62027c07b144900960038d0a8027520c00f4011814e224c053802501fe013c0a380a713e205240098010809f029c01bc4952081009677a815a80271e648004005804a0014009814f006e0154269801f0066023c3d887ad0f2e411407a80c5001e067c00f8fe7100900de02a84d3009e00dc0d38039003e129402a84d300a603d4019808f0f5a411474d83af0afa439c060404f81c6134201bc01f162a021c5f880548027009401180370026001407a814f0066015426980910f621eb43cb9045018a02bc00780848027009400f9483000a015426981a70072004c01281a7000a00e40274037800a009409c806b012e008c0b38037009f03d4019805509a602443d887ad0f2e411474d80c51fbe0f5201bc01f290601542698013871603d40198f731d350016012845d004a001401180130c3a0a7a009c025003e014c01d805503e609340028023137a137c261822d290601ac04b81a71f12004c01c827f0139004e2618005004600944de822d00aa137c7c4801f00a600ec0f9824d006e520c07a84b700d6025c38682470ca2120c269818b0dda09fc1d3828f02420f6c7e44005804a0154269801f2906069c58a8005045a091c14f80f511ea0a9c22e867b083a10dc0a98029002611e423a865f0e3e043413f84c70c724cbc92e8a06800b009400f80f5045a069c01d8b1500aa134c043805317e24de433d841d086e15f400284790a4604340cf82e109ca131c31c828709c61ae4041827504e60d540f1937504a2083a002c05509a6007c9be838110fa21d400287971d9209cc2739094804b01bc01280bb090a032405482bf058a0a440f28361083e00d415981bf05d6136c07a814f12561ec43d68797208a421413b835507764d741d480b3018642b410f82fb009e061207ec6630566094c12f942508020fe41374025860a0094186848501fa023c3d787e51fed00960d380fd020a03d4035809700de1c4c2428483126e023c0b387ad075241140198e9b0a2e163c01240fd829e1212041c2a30a0901ae04180bb010e01ac15f84d509ae01bc07e808301760324041806b057e01bc241883501060c1421183e109a603d40a88155101e3fd20aac28f0ffe26a4090408380d6020c0ac8154831b4d5c19a415986de007ca4180530385055600f948305be0f84144808700aa0a7c0aa80330fea02442bb87b1047a2a9c7fa829481070dbc0d3815902e6007ca41836f042501ae1b781a703e601ac0378023003e0154a418053094a107447c8f1304fa1d74814815902e61462035c08300d5062e043836a8107007ca41818a80d7062c0f2806b075214ac041406b8a3a) (ReplayFast.packedGroup 6 0x4342518f8b0206189c06f949d026e003400885a101ba0c2c5828055001203044c6857b00d1004600386d122523962006c0070002067c4028523021a189c06f949d026e004400680dd0b42197c3c18aab02e500461cb90ba801b001c00580010a46043431380df293a067c09b8805056a157c18586330c7e18ec00685fb0c0610a421585c10b56042427f400d88ba109408284fe8007001c008800d0006128c0cf901e801b001c008800d00b600842518523033e3e2c0818001010a19bc12b838e8023001c90d8883025a001ca4e8167033e148c09b84a300923dac2a48daa801b3f6c003400b810e001e006800b003a004c03380070002049c006847f08b63cdc76886650b6205f40a2814b0021007e8918612803b0044019800d0052007c24a8025112627c41f48f372082134c2d890510f621ebc780911b003a0b240e340258022003424a8001208200942b4815e80173bd4005402980163bd400640278b620b2200fc15d00210056023807c8027003424a858d09020104813800a801b004400f800c801f15f40134007800e04c2005c00b00220036004802d0002046c07d810512561eb40d48099018e113c4a3400b8002002c0068009001e52f40be812713e2224c0a280e70ca20fb411f801118123e32007c4950002002c0068009002200b4373812701f619bc4f8889308b21db40a280e70c9a46ec86e8f530f62059437889050c2216c42b38747002e1114082855f160a013a005c00d0022002c13480288017002c2948023001e224c00e400f801a193437d80091f420042005c00d002209a40048011005a00948cf87b1120a003c0058ef30b66003c012802d233e1ebc78087ad0352055c2be804b20ea0f8c221801511420edc11c82410086143c04a400f819627c402b400b801200440078025088600440168025233e1eb40d4800b04720114804400b802200940ab800b076e012a005c02d233e1ebc3f287ad03521ec43f781570026002c036824107de211c42287f30afa06f4069802b0dee143c84e402ba33e1ea4293815700560fd492c402b88ca14343c681e703ee22143808b22804b000408d89f102c1002e005801b04820cc40fe401b8d020fba009c33b01da235a007c00d002200240168f8d0ca23d447a987b10f5a1c0437b86fb120a2a9c3f781a9208a184400d800f1cb64aec11f85b3059e0a5c014801303fa002c03680fb1f1a1ec45538651257608fc3d681a9005a01b419d82cf052e1fbc72d801b1ea61bec7a883f1108e03bc3f94013805a00940ab8013110a136405a90728053060c4f880d6804b0cc41f888471086009400080da804b1fcc57780e8801f0034328801100123e343d889050c221e5c00785a51dd9007608389f101e5003e0068651002200247c687b1120a18440168f530e020b34007401b852608ec167400f801a194400880091f1a1ec44828611114a2a9c0168f5311a62224147800e80270f9c3c980ed256d003e328814d05a20b3c24693ec801b0044004800d0282000409980fb001e04c40168129125604143d681a9013205e4249844d082604d42c482110b0e04a2007c00d0282002400780010265003e094847f005a442c0bc8493089a13748cf87af1e02055c094911b05e604d2006c009001a0b643d0400d800204cc0168129013205e42298ac108c204c45d9813480130024000806b0025002603a80090002004c002800d193e16340078ca3020a03d42c4827f1409003600080130afa00240308075192e0044002800f194600741f686590df6006c012888312d200343308ca0804b01d40048c970cb2000400983ed0022001401289bb137e19841cb8ca124360032012c6fb07360e7c4ca401b92ce26e41cf89d4801f000400989f1000900360048001002600142c98ca300223244a4a851110ea4ecc64d8453015100260008013000a11640008013000a11840008013000a01d4004817b01ca2b045d9816280130004009800508fe00040098005001219843258075001e0034677801b004a055c37d838900de3d0a00dc0010026001403a801b2376224c66d401b8002004c002858d00ea1ec43d68905208a184ca1786f103b244249f984d30f46029a006c0010026001433080790c96021c24a8bb3004a163428b80b1010224343d887af120a2a9c3f286130de244243bc8f5f0272017c006400f8012006c60380010026001424a800900f2021c28b858d010219840588b451682343c03a81c70c9647dc37891090ef23d7c09c89af0b8a023c3d88797114a2a9c9d5803d1dda07a4007401b8002004c03a81c7000a1984687802502ae224c8578ce4801300040098005092a01d425a82030aee00240128157258e1ec43d789050fca00a40e38d0f0ca23b842d885670e8e006c01584d3020a04ac1dc80f5013a142c05382c1141100a6000801300ea509c5d98cee80134a0c0008013000a125425a8577040600240008013000a01d4449809319da33841f691bb029e4162004c0010026001403a81c71a1a340c963841f0f621ea43d68797208a224c0448035005248143a280a708c600240cf804c814b163488483a309fd0226000801319ca2ecc670403d8eb600f485791d11dda0f9c1ee92eb03d21fdc124400f8eb60f741f3828f26d21884231808f0f621ea43cb8ec925ca3bb496f800f11aa048c0bb87f28103))) (q (ReplayFast.packedGroup 6 0x2c003873d00ae00dc02089690073013c064403780160094018c0490181009600d8021004a00da003c00b0002001a014c00b0df610da005c011000200c404180f7127a00c400080f70906020c0068529007200dc0f9802906de0e8c1cd83930742254c4a2894312821a8436c852d0f362334383873d0cb21d0c3a9894f12aa252c0058040807300c4000808301ee24dc0278038806300040088031006602340088031000a00cc00d8483001a1ec401084311e3216c416482ac804b0094004402f81f60012001c003005d00c6002847a805f0d2c085400f8002005449b805512c100260078008804f09b4004402584ca0022010c45d0011006e01d8008803300940044007800e05ca005c0150015005e32c800c801f009403f400b8aba158c0058018801b00440068001007d00360088005005e03c400b804b0036003c006803080370044011801780220074018800501e200bc00b801b09a63a6c3e387af0119006e0088005002e007401880b30276120c021804512561ea47648021004e00f40ba801a80431eb482281a90f52004400280f1005e107c023806d1eee20d4010401b827a03ec016808b0f5e1f940de858903761eb482280b3266a40b41d9811f0662006c85a405580b20152003c13f000d01769ee800680b71c9400340038006085202cc3cb000d015e001914680ab000c8014053900a001a028d129000d002e005863e809f220c003404d815a001a025c0030891011600184468087000c21f4041800619ca01fc003081d00c6001838a8053000c140402780060d1a012c053000d008600182de80333f6400340178006091a00ac4a3000d004600885290051004600380111126116400c81a7004a002424c8021002a353407d9007020a03646a84015804200a400c8025001203ec22c8ee7000e126422c90070022005c32c8014802f001c24c8459200e005c2d880250012004411f80270062006416983ed0a8a35ea013c031101e20443f582008043001c008889308b200640128009002e16c47c687ad0f5e06a43f280212506009c9fb80fb005a110404c8e63029e4942013c02d0bea026472f4021800e004401280091f1a1ebc3f280170b620df444984590032126407b84411cd6053c80392511cd9004600182e30052001c00180111126116400c80250012005c10185df0cc226bc72a8d5b21ba39ea008c0030032005c2d88893004e351400880210172076430c873d0006002c003847f0932005c2dc85bf03a22da41b3847d08b200640d380250406163402181050bde177c02e8081014a26bc7af40278c9a005c2d88071003100860018d59025e394a008c0170032009400485b1002200b48cf87b1120a507a008c73d002e16c4a0f88971e02000c29480190ef6004200cc001000e000c22c8017093211fc25c85df135e17bc44980250be63bd400480191a6a34dc69d8d41006208fc0238a9b0042224444a8ee303524d3427d80728043000c0128009003234dc00b8ef51d2a350200cc001003200b400b85b11f1a0df43d8889300420b247104021800e116444992830042284470d4021802e00647c687b1005a009a00ccef50002001c0018e2d005a005c2d8847f0932116425c864b0bbe26bc3088e271122226c023848d1dc6278421c809109ca2b04010838c802f001c24c847f08b21d1c25c866b0ace005c25f8ef5007e001c001875d207a006201fc007000601ec0d640198032180201bc00304fd00663ae8f54802b498c001c001000e00dc00a803f0dde189c00380370032520c004803f002a1bbc02f8003024a0634162809b005a008c2568483089e00e403180910166102c3d6864d208a242435582dc807f001c01b8015031a0064a418009005a06fc022813d01161ec43cb803f00460104241804b050e42144ee82948097001c01b802300be520c00480fb003200b409e808b0f5e1f940df82c5013640540ba81bd0b12105c2278062807f002c00380370032520c1598009005a011409e808b0f5e1f943d681a90f621e5c0df8015031a0b1404d80fb009212bc24e804b069a044c1ae81e5210a43ac1ab809701f20cbc2c48f33038a05d40bb83eb1d76062401f821900d9012e00380370032520c0048003014501263138006808b001c01b81bf002a000c1ea929f0729005600380192906002400180148087001c00584990b1a145c05840418082001a00cc037000e520c004802f000e01240228001008611ec03b8003045a0b1404d9483001202643d080fd106e1ffc3e7847b08f213f404b8357188600641c38175086e213423a4049800e011400080432906002403b800308f20b1404d829f00160794018847b01f6011c20f80990f421e943ff878f0fca09dc1ab8119022a025c0de857d0b1210dc07c8474808b001c94f80010201010e05f8006808301440878006807b3cbc0034035800200740b6402b83d214c2014c001006a00ac07b8028806b0094082402b800200741194029801200960e780068043001c2918059033e128c41c85750142164c1e9935a803b004c00180eb000d004e0099101000d004e0038013056e00348fc8523033e128c000847f00b2028406f949d026e0c7c1c98459020a002407b89fe8027001c0cf8ad4802335640e38d5d0b06410a006c00709460034241921b1106059c024400d800e00040cf88050a46) (q (ReplayFast.packedGroup 4 0x26003800108f5001e0058001001200141fd815d006602443d69045001e001c0068ad102490036005800c801f002c000800d02d9001e0058001001200140038125001b004c0114007800e000c00580010012001400c83fb02ba00cc04887a91d92016c3d88aa7001a0054026828705960cfc243848b015e02cc2888ab7039602dc1de80650fb21f743f988d90436085c96f878d00461cc448a40098006002c000800f07f6102c0ae801d02da03dc004400f81ee002c0a78001001e005e00e816d0011003e003800b000600b4000814f01161ebc3f2806903890026003896100a2000400789370806042a003c00b000e004400281a7004603ec04180350026032449b40078002002c00883fb08f641443d48ec900b61ebc78087ad208a1ec43cb803302ba121c00b801300a6049414384dd0a2202cc45b908504e614ec96d80c5019e00aa001c0110016007c21a84c90006001c00d80bd00ba00840138008800f002c00f8057000e1cf44c880310081000e005801f001a001c39e83fb000a0fb40788987000624f200fc00d0cb2000400f898f08f5007e37d800d0cb2054c2c1800507da03c400f81c4802f002c0114007804a001c01c8017005a4f7c01b4007801a19640148037000e184c000804f112e11ec04f84788073002c0038038806f) (ReplayFast.packedGroup 0 0x110006002c000800700120014006843708ea054c00b400d805e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37779 : (runProg 6 (evenMask 217) (s37779,get4 s37779 0) p37779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 49] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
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
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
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
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h36 h38 h44 h47 h54 h70 h72 h74 h85 h98 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s37779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z906 u22 22),(R Z4957 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1643,Z6341,Z1643,Z1643⟩,⟨(R u116 Z2697 116),Z7351,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z191,Z3756,Z191,Z191⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z5351,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R u101 Z1933 101),Z6625,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u121 Z2935 121),Z7665,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z608,(R (R Z4027 u8 8) u72 72),Z608,Z608⟩,⟨Z1344,Z5848,Z1344,Z1344⟩,⟨(R u44 Z2239 44),Z6854,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u54 Z3175 54)⟩,⟨⟨Z735,(R (R (R Z4799 u8 8) u22 22) u72 72),Z735,Z735⟩,⟨Z1516,(R Z6079 u70 70),Z1516,Z1516⟩,⟨Z2450,Z7056,Z2450,Z2450⟩,Z3311⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z953 27),Z5051,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6379,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2828 u53 53),Z7409,(R Z2828 u53 53),(R Z2828 u53 53)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3821,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1163 21),Z5385,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u111 (R u101 Z1998 101) 111),(R Z6729 u70 70),(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,⟨(R u57 Z2953 57),Z7774,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4271,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1385 91),Z5984,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 (R u101 Z2316 101) 111),(R Z6899 u70 70),(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,Z3211⟩,⟨⟨(R u111 Z768 111),(R (R Z4819 u8 8) u72 72),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1543,Z6126,Z1543,Z1543⟩,⟨(R Z2487 u108 108),Z7086,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1003,(R (R Z5092 u22 22) u36 36),Z1003,Z1003⟩,⟨Z1800,Z6489,Z1800,Z1800⟩,⟨Z2853,Z7460,Z2853,Z2853⟩⟩,⟨⟨(R u10 Z475 10),Z3866,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1199,(R Z5441 u22 22),Z1199,Z1199⟩,⟨(R u57 Z2076 57),Z6770,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z675,(R (R Z4738 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1421 91),Z6025,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2362,(R Z6944 u70 70),Z2362,Z2362⟩,Z3267⟩,⟨⟨(R Z801 u8 8),(R (R Z4858 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1570 27),Z6233,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 (R u98 Z2583 98) 116),Z7137,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1029,(R Z5314 u22 22),Z1029,Z1029⟩,⟨(R u37 Z1878 37),Z6569,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u116 Z2891 116),Z7537,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3974 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1250 u72 72),(R (R Z5472 u22 22) u36 36),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u98 Z2160 98),Z6800,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z3132 121)⟩,⟨⟨Z691,(R (R Z4757 u8 8) u72 72),Z691,Z691⟩,⟨Z1477,(R Z6048 u70 70),Z1477,Z1477⟩,⟨(R u111 Z2415 111),(R Z6984 u70 70),(R u111 Z2415 111),(R u111 Z2415 111)⟩,Z3292⟩,⟨⟨(R Z829 u72 72),(R (R Z4903 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1620,Z6270,Z1620,Z1620⟩,⟨(R u116 Z2675 116),Z7305,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3539,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z930,(R Z4962 u22 22),Z930,Z930⟩,⟨Z1648,Z6348,Z1648,Z1648⟩,⟨(R u101 Z2740 101),Z7368,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3786,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1149 21),Z5361,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z1961 37),Z6668,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2940 121),Z7687,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4046 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1356 u74 74),(R Z5953 u70 70),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6862,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3187⟩,⟨⟨(R Z750 u47 47),(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1525 u22 22),(R Z6095 u70 70),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u44 Z2454 44),Z7062,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3315⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3578,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u91 Z971 91),(R Z5073 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z1755 98),Z6458,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2833,Z7426,Z2833,Z2833⟩⟩,⟨⟨(R Z349 u72 72),Z3830,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1173,Z5394,Z1173,Z1173⟩,⟨(R (R Z2032 u36 36) u38 38),Z6734,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u121 Z2974 121),Z7796,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4330 u22 22) u36 36),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1390 91),Z5997,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2329,(R Z6920 u70 70),Z2329,Z2329⟩,(R Z3236 u47 47)⟩,⟨⟨Z778,(R (R Z4825 u8 8) u72 72),Z778,Z778⟩,⟨Z1549,Z6136,Z1549,Z1549⟩,⟨(R u121 Z2519 121),Z7094,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3618,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1013 u52 52),(R Z5105 u36 36),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1815 u97 97),Z6497,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2858,Z7477,Z2858,Z2858⟩⟩,⟨⟨(R u10 Z483 10),Z3875,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1208,(R Z5452 u22 22),Z1208,Z1208⟩,⟨(R u121 Z2096 121),Z6778,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z679,(R (R Z4742 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1425 91),(R Z6030 u70 70),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2370,(R Z6950 u70 70),Z2370,Z2370⟩,Z3274⟩,⟨⟨Z806,(R (R (R Z4863 u8 8) u36 36) u72 72),Z806,Z806⟩,⟨(R u91 Z1584 91),Z6238,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2607,Z7146,Z2607,Z2607⟩,Z3418⟩⟩,⟨⟨⟨Z149,Z3694,Z149,Z149⟩,⟨(R u116 Z1033 116),(R Z5320 u22 22),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1889 101),Z6577,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2895,Z7545,Z2895,Z2895⟩⟩,⟨⟨(R u10 Z567 10),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5485 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2179 44),Z6820,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z3142 121)⟩,⟨⟨Z713,(R (R Z4764 u8 8) u72 72),Z713,Z713⟩,⟨Z1496,(R Z6056 u70 70),Z1496,Z1496⟩,⟨(R u111 Z2427 111),(R Z7001 u70 70),(R u111 Z2427 111),(R u111 Z2427 111)⟩,Z3298⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4912,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1624,Z6292,Z1624,Z1624⟩,⟨(R u116 Z2679 116),Z7312,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z934,Z4987,Z934,Z934⟩,⟨Z1652,Z6356,Z1652,Z1652⟩,⟨(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),Z7376,(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3810,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1154,Z5366,Z1154,Z1154⟩,⟨(R u37 Z1974 37),(R Z6715 u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2944 121),Z7704,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z621,Z4146,Z621,Z621⟩,⟨(R u27 Z1364 27),Z5958,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2285 37),(R Z6885 u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3197⟩,⟨⟨(R u111 Z754 111),(R (R (R Z4809 u8 8) u22 22) u72 72),(R u111 Z754 111),(R u111 Z754 111)⟩,⟨Z1530,(R Z6099 u70 70),Z1530,Z1530⟩,⟨(R u111 Z2465 111),Z7070,(R u111 Z2465 111),(R u111 Z2465 111)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z980 91),Z5081,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6463,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2840,Z7435,Z2840,Z2840⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3839,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1183,Z5416,Z1183,Z1183⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6740,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2978 121),Z7842,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z666,(R Z4562 u36 36),Z666,Z666⟩,⟨(R u27 Z1395 27),Z6005,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2341,(R Z6926 u70 70),Z2341,Z2341⟩,(R u111 Z3245 111)⟩,⟨⟨Z784,(R (R Z4842 u8 8) u72 72),Z784,Z784⟩,⟨Z1553,Z6140,Z1553,Z1553⟩,⟨Z2541,Z7112,Z2541,Z2541⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1018,Z5144,Z1018,Z1018⟩,⟨(R u98 Z1848 98),Z6502,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u54 Z2863 54),Z7504,(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨(R u27 Z522 27),Z3881,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5460 u22 22),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2112 u97 97),Z6784,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u116 Z3096 116)⟩,⟨⟨(R u10 Z683 10),(R (R Z4748 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1430 91),(R Z6040 u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2376,(R Z6958 u70 70),Z2376,Z2376⟩,Z3279⟩,⟨⟨Z815,(R (R Z4883 u8 8) u72 72),Z815,Z815⟩,⟨(R u91 Z1591 91),Z6252,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2619 u52 52),Z7162,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3446⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3732,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5328,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1895 101),Z6598,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2905,Z7635,Z2905,Z2905⟩⟩,⟨⟨(R u10 Z576 10),(R (R Z4002 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5538,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2224 44),Z6828,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3158⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R (R Z4772 u8 8) u72 72),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1501,(R Z6067 u70 70),Z1501,Z1501⟩,⟨(R u111 Z2432 111),(R Z7010 u70 70),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3302⟩,⟨⟨(R Z878 u85 85),Z4921,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1629,Z6314,Z1629,Z1629⟩,⟨(R u116 Z2685 116),Z7334,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z941 27),(R Z5019 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1656,Z6370,Z1656,Z1656⟩,⟨Z2806,Z7399,Z2806,Z2806⟩⟩,⟨⟨Z320,Z3816,Z320,Z320⟩,⟨Z1158,(R Z5378 u36 36),Z1158,Z1158⟩,⟨(R u101 Z1988 101),(R Z6720 u70 70),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2948 57),Z7721,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z630,Z4218,Z630,Z630⟩,⟨(R u91 Z1380 91),Z5974,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2307 101),(R Z6890 u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3206 u118 118)⟩,⟨⟨(R u111 Z759 111),(R (R Z4813 u8 8) u72 72),(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1538,Z6110,Z1538,Z1538⟩,⟨Z2475,Z7076,Z2475,Z2475⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3601,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,Z5087,Z992,Z992⟩,⟨(R Z1787 u36 36),Z6471,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2847,Z7443,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z443 65),Z3858,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1195 u85 85),(R Z5432 u22 22),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2060 u72 72),Z6764,(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u121 Z2982 121)⟩,⟨⟨Z671,(R (R Z4734 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1399 27),Z6021,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2353 u38 38),(R Z6935 u70 70),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u111 Z3257 111)⟩,⟨⟨Z796,(R (R Z4852 u8 8) u72 72),Z796,Z796⟩,⟨(R u27 Z1560 27),Z6164,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 (R u98 Z2570 98) 116),Z7120,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u116 Z1025 116),Z5174,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6512,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u54 Z2874 54),Z7514,(R u54 Z2874 54),(R u54 Z2874 54)⟩⟩,⟨⟨(R u91 Z544 91),Z3886,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1236,(R (R Z5467 u22 22) u36 36),Z1236,Z1236⟩,⟨(R u10 Z2124 10),Z6792,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u57 Z3112 57)⟩,⟨⟨Z687,(R (R Z4752 u8 8) u72 72),Z687,Z687⟩,⟨(R u21 Z1461 21),(R Z6044 u70 70),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2380,(R Z6976 u70 70),Z2380,Z2380⟩,Z3285⟩,⟨⟨(R Z825 u72 72),(R (R Z4894 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1598 91),Z6262,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2627 116),Z7296,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3463⟩⟩,⟨⟨⟨Z181,Z3745,Z181,Z181⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z5341,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u101 Z1902 101),Z6607,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2931 121),Z7654,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z582,(R (R Z4014 u8 8) u72 72),Z582,Z582⟩,⟨Z1307,Z5748,Z1307,Z1307⟩,⟨(R u44 Z2230 44),Z6837,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u54 Z3169 54)⟩,⟨⟨Z726,(R (R Z4792 u8 8) u72 72),Z726,Z726⟩,⟨Z1507,(R Z6071 u70 70),Z1507,Z1507⟩,⟨(R u44 Z2446 44),(R Z7026 u70 70),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3307⟩,⟨⟨Z892,(R Z4953 u22 22),Z892,Z892⟩,⟨Z1634,Z6318,Z1634,Z1634⟩,⟨(R u116 Z2692 116),Z7342,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z908 u22 22),(R Z4958 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1645,Z6342,Z1645,Z1645⟩,⟨(R u116 Z2698 116),Z7352,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R Z192 u72 72),Z3763,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z5352,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z6626,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R u121 Z2936 121),Z7666,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4034 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1351,(R Z5879 u70 70),Z1351,Z1351⟩,⟨(R u44 Z2242 44),Z6855,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u54 Z3176 54)⟩,⟨⟨Z738,(R (R (R Z4800 u8 8) u22 22) u72 72),Z738,Z738⟩,⟨Z1519,(R Z6080 u70 70),Z1519,Z1519⟩,⟨Z2451,Z7057,Z2451,Z2451⟩,Z3312⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3574,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z954 27),Z5052,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6394,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2829 u53 53),Z7410,(R Z2829 u53 53),(R Z2829 u53 53)⟩⟩,⟨⟨(R Z326 u5 5),Z3823,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1164 21),Z5387,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u111 (R u101 Z1999 101) 111),(R Z6730 u70 70),(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,⟨(R u57 Z2954 57),Z7775,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4279,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1387 91),Z5986,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 (R u101 Z2317 101) 111),(R Z6900 u70 70),(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,(R Z3232 u47 47)⟩,⟨⟨(R u111 Z770 111),(R (R Z4822 u8 8) u72 72),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1546,Z6133,Z1546,Z1546⟩,⟨(R u57 Z2490 57),Z7087,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1006,(R Z5095 u22 22),Z1006,Z1006⟩,⟨(R Z1812 u97 97),Z6490,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2855,Z7462,Z2855,Z2855⟩⟩,⟨⟨(R u10 Z480 10),Z3868,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1200 u85 85),(R Z5443 u22 22),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2083 57),Z6771,(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u10 Z676 10),(R (R Z4739 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1422 91),Z6026,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2366,(R Z6945 u70 70),Z2366,Z2366⟩,Z3268⟩,⟨⟨(R Z802 u8 8),(R (R (R Z4860 u8 8) u36 36) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1571 27),Z6234,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u98 Z2587 98),Z7139,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3689,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1030 116),(R Z5315 u22 22),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1879 37),Z6570,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u116 Z2892 116),Z7538,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z3975 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1252 u72 72),(R Z5473 u22 22),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6804,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z700,(R (R (R Z4758 u8 8) u36 36) u72 72),Z700,Z700⟩,⟨Z1483,(R Z6053 u70 70),Z1483,Z1483⟩,⟨(R u111 Z2418 111),(R Z6986 u70 70),(R u111 Z2418 111),(R u111 Z2418 111)⟩,Z3293⟩,⟨⟨Z830,(R Z4906 u22 22),Z830,Z830⟩,⟨Z1621,Z6272,Z1621,Z1621⟩,⟨(R u116 Z2676 116),Z7306,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3540,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z931,(R Z4963 u22 22),Z931,Z931⟩,⟨Z1649,Z6353,Z1649,Z1649⟩,⟨(R (R Z2748 u85 85) u118 118),Z7369,(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3787,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1150 21),Z5362,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1962 37),Z6670,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2941 121),Z7697,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4054,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1357 u74 74),(R Z5954 u70 70),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2276,Z6872,Z2276,Z2276⟩,Z3188⟩,⟨⟨Z751,(R (R (R Z4804 u8 8) u22 22) u72 72),Z751,Z751⟩,⟨(R Z1526 u22 22),(R Z6096 u70 70),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2455,Z7066,Z2455,Z2455⟩,Z3316⟩⟩,⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨(R u91 Z973 91),Z5075,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 Z1757 98),Z6460,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2834,Z7428,Z2834,Z2834⟩⟩,⟨⟨(R Z350 u72 72),Z3833,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1180,Z5400,Z1180,Z1180⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6736,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2975 121),Z7806,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z647,Z4526,Z647,Z647⟩,⟨(R u91 Z1391 91),Z5998,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2332,(R Z6921 u70 70),Z2332,Z2332⟩,(R Z3237 u47 47)⟩,⟨⟨Z780,(R (R (R Z4828 u8 8) u36 36) u72 72),Z780,Z780⟩,⟨Z1550,Z6137,Z1550,Z1550⟩,⟨(R u121 Z2523 121),Z7107,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1014 u52 52),Z5111,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1817 u97 97),Z6499,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2859,Z7478,Z2859,Z2859⟩⟩,⟨⟨(R u10 Z484 10),Z3876,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z5454 u22 22) u36 36),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u121 Z2100 121),Z6779,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3052⟩,⟨⟨Z680,(R (R Z4744 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1426 91),(R Z6031 u70 70),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2371,(R Z6951 u70 70),Z2371,Z2371⟩,Z3276⟩,⟨⟨Z807,(R (R (R Z4864 u8 8) u36 36) u72 72),Z807,Z807⟩,⟨(R u91 Z1585 91),Z6246,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2615 u52 52),Z7150,(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3420⟩⟩,⟨⟨⟨Z155,Z3696,Z155,Z155⟩,⟨(R u116 Z1034 116),(R Z5325 u22 22),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1891 101),Z6579,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u116 Z2902 116),Z7555,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R (R (R Z3991 u8 8) u22 22) u72 72),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5488 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u111 Z2207 111),Z6821,(R u111 Z2207 111),(R u111 Z2207 111)⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R (R Z4766 u8 8) u72 72),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R Z1498 u85 85),(R Z6058 u70 70),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u111 Z2429 111),(R Z7003 u70 70),(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3299⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4914,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1625,Z6294,Z1625,Z1625⟩,⟨(R u116 Z2680 116),Z7314,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,Z4991,Z935,Z935⟩,⟨Z1653,Z6358,Z1653,Z1653⟩,⟨(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),Z7386,(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨Z300,Z3811,Z300,Z300⟩,⟨Z1155,Z5370,Z1155,Z1155⟩,⟨(R u101 Z1985 101),(R Z6716 u70 70),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2945 121),Z7706,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z622,Z4182,Z622,Z622⟩,⟨(R u27 Z1377 27),Z5966,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2294 37),(R Z6886 u70 70),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3200⟩,⟨⟨Z755,(R (R (R Z4810 u8 8) u22 22) u72 72),Z755,Z755⟩,⟨Z1534,(R Z6100 u70 70),Z1534,Z1534⟩,⟨(R u111 Z2469 111),Z7071,(R u111 Z2469 111),(R u111 Z2469 111)⟩,Z3323⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3596,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z985,Z5084,Z985,Z985⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6464,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2841,Z7436,Z2841,Z2841⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3840,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1184,Z5417,Z1184,Z1184⟩,⟨Z2054,Z6742,Z2054,Z2054⟩,(R u121 Z2979 121)⟩,⟨⟨Z668,Z4659,Z668,Z668⟩,⟨(R u27 Z1396 27),Z6006,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2345,(R Z6930 u70 70),Z2345,Z2345⟩,Z3246⟩,⟨⟨Z787,(R (R Z4845 u8 8) u72 72),Z787,Z787⟩,⟨(R u27 Z1554 27),Z6146,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u54 Z2548 54),Z7116,(R u54 Z2548 54),(R u54 Z2548 54)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1019 116),Z5146,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1850 116),Z6503,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2867,Z7506,Z2867,Z2867⟩⟩,⟨⟨(R u27 Z524 27),Z3882,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5462 u22 22),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2117,Z6785,Z2117,Z2117⟩,(R Z3101 u108 108)⟩,⟨⟨(R u10 Z684 10),(R (R Z4749 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1446,(R Z6041 u70 70),Z1446,Z1446⟩,⟨Z2377,(R Z6971 u70 70),Z2377,Z2377⟩,Z3280⟩,⟨⟨Z816,(R (R Z4886 u8 8) u72 72),Z816,Z816⟩,⟨(R u91 Z1592 91),Z6258,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2621 116),Z7172,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3447⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3739,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z5329,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1896 101),Z6599,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2909 u118 118),Z7637,(R Z2909 u118 118),(R Z2909 u118 118)⟩⟩,⟨⟨(R u10 Z577 10),(R (R Z4006 u8 8) u72 72),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5547 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2226 44),Z6830,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u54 Z3160 54)⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R (R (R Z4784 u8 8) u22 22) u72 72),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1503,(R Z6068 u70 70),Z1503,Z1503⟩,⟨(R u111 Z2433 111),(R Z7014 u70 70),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3304⟩,⟨⟨Z883,Z4939,Z883,Z883⟩,⟨Z1630,Z6315,Z1630,Z1630⟩,⟨(R u116 Z2686 116),Z7335,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z944 27),Z5022,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1657,Z6371,Z1657,Z1657⟩,⟨Z2813,Z7402,Z2813,Z2813⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3817,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1160 21),(R Z5379 u36 36),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u111 (R u101 Z1995 101) 111),(R Z6722 u70 70),(R u111 (R u101 Z1995 101) 111),(R u111 (R u101 Z1995 101) 111)⟩,⟨(R u57 Z2950 57),Z7722,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z631,Z4226,Z631,Z631⟩,⟨(R u91 Z1381 91),Z5975,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2310 101),(R Z6892 u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3208 u118 118)⟩,⟨⟨(R u111 Z760 111),(R (R Z4814 u8 8) u72 72),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1540,Z6111,Z1540,Z1540⟩,⟨Z2476,Z7080,Z2476,Z2476⟩,Z3339⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3602,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z995,(R Z5089 u22 22),Z995,Z995⟩,⟨(R Z1788 u36 36),Z6472,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2850,Z7453,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z450 65),Z3859,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1196 u85 85),(R (R Z5433 u22 22) u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2061 u72 72),Z6765,(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u10 Z672 10),(R (R Z4735 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1400 27),Z6022,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2354 u38 38),(R Z6937 u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3259⟩,⟨⟨(R Z798 u8 8),(R (R Z4855 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1564 27),Z6165,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2571 116),Z7122,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3663,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1026,Z5176,Z1026,Z1026⟩,⟨(R u98 Z1857 98),Z6526,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u54 Z2875 54),Z7521,(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨(R u91 Z546 91),Z3891,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1240,(R (R Z5469 u22 22) u36 36),Z1240,Z1240⟩,⟨(R u44 Z2129 44),Z6794,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u10 Z688 10),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u21 Z1467 21),(R Z6045 u70 70),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2381,(R Z6980 u70 70),Z2381,Z2381⟩,Z3288⟩,⟨⟨Z826,(R (R Z4896 u8 8) u72 72),Z826,Z826⟩,⟨Z1606,Z6263,Z1606,Z1606⟩,⟨(R u116 Z2630 116),Z7298,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3465⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3746,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1132,Z5345,Z1132,Z1132⟩,⟨(R u101 Z1903 101),Z6608,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2932 121),Z7658,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4018 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u10 Z1321 10),(R Z5769 u36 36),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u44 Z2233 44),Z6838,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u54 Z3172 54)⟩,⟨⟨Z727,(R (R Z4795 u8 8) u72 72),Z727,Z727⟩,⟨Z1510,(R Z6072 u70 70),Z1510,Z1510⟩,⟨(R u44 Z2447 44),(R Z7036 u70 70),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3308⟩,⟨⟨Z898,(R Z4954 u22 22),Z898,Z898⟩,⟨Z1640,Z6319,Z1640,Z1640⟩,⟨(R u116 Z2694 116),Z7344,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z909 u22 22),(R Z4959 u22 22),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1646,Z6343,Z1646,Z1646⟩,⟨(R u116 Z2699 116),Z7362,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R Z193 u72 72),Z3776,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1147 u70 70) u118 118),Z5356,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨Z1958,Z6627,Z1958,Z1958⟩,⟨(R u121 Z2937 121),Z7676,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4038 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1354 u74 74),Z5883,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6857,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u54 Z3178 54)⟩,⟨⟨(R Z747 u47 47),(R (R (R Z4801 u8 8) u22 22) u72 72),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R Z1521 u22 22),(R Z6093 u70 70),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u44 Z2452 44),Z7059,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z959,Z5053,Z959,Z959⟩,⟨(R u98 Z1749 98),Z6398,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2830 u53 53),Z7423,(R Z2830 u53 53),(R Z2830 u53 53)⟩⟩,⟨⟨(R Z347 u72 72),Z3824,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1167,Z5389,Z1167,Z1167⟩,⟨(R u101 Z2000 101),Z6732,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2955 57),Z7785,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4307,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1388 91),Z5994,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2320 101),(R Z6917 u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3233⟩,⟨⟨Z771,(R (R Z4823 u8 8) u72 72),Z771,Z771⟩,⟨Z1547,Z6134,Z1547,Z1547⟩,⟨(R u57 Z2497 57),Z7089,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1011 u52 52),(R Z5098 u22 22),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1813 u97 97),Z6491,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2856,Z7466,Z2856,Z2856⟩⟩,⟨⟨(R u10 Z481 10),Z3873,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1201,(R (R Z5444 u22 22) u36 36),Z1201,Z1201⟩,⟨Z2086,Z6773,Z2086,Z2086⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u10 Z677 10),(R (R Z4740 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1423 91),Z6027,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2367,(R Z6947 u70 70),Z2367,Z2367⟩,Z3270⟩,⟨⟨(R Z803 u8 8),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1572 27),Z6235,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2594,Z7143,Z2594,Z2594⟩,Z3415⟩⟩,⟨⟨⟨Z139,Z3690,Z139,Z139⟩,⟨(R u116 Z1031 116),(R Z5316 u22 22),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1882 37),Z6571,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2893,Z7540,Z2893,Z2893⟩⟩,⟨⟨Z565,(R (R Z3978 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1253 u72 72),(R Z5474 u22 22),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2170,Z6805,Z2170,Z2170⟩,(R u121 Z3137 121)⟩,⟨⟨Z701,(R (R Z4759 u8 8) u72 72),Z701,Z701⟩,⟨(R Z1494 u85 85),(R Z6054 u70 70),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u111 Z2420 111),(R Z6990 u70 70),(R u111 Z2420 111),(R u111 Z2420 111)⟩,Z3294⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4909,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1622,Z6286,Z1622,Z1622⟩,⟨(R u116 Z2677 116),Z7308,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3545,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z932,(R Z4964 u22 22),Z932,Z932⟩,⟨Z1650,Z6354,Z1650,Z1650⟩,⟨(R u54 Z2764 54),Z7371,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3789,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1151 21),(R Z5363 u36 36),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1970 37),Z6710,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2942 121),Z7699,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4114,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1358 u74 74),(R Z5955 u70 70),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u37 Z2281 37),Z6873,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3194⟩,⟨⟨Z752,(R (R (R Z4806 u8 8) u22 22) u72 72),Z752,Z752⟩,⟨Z1528,(R Z6097 u70 70),Z1528,Z1528⟩,⟨(R u111 Z2463 111),Z7067,(R u111 Z2463 111),(R u111 Z2463 111)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z977 91),Z5076,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6461,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2836,Z7432,Z2836,Z2836⟩⟩,⟨⟨Z352,Z3835,Z352,Z352⟩,⟨Z1181,Z5401,Z1181,Z1181⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6737,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2976 121),Z7807,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z650,Z4539,Z650,Z650⟩,⟨(R u91 Z1392 91),Z5999,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2333,(R Z6923 u70 70),Z2333,Z2333⟩,Z3239⟩,⟨⟨Z781,(R (R Z4831 u8 8) u72 72),Z781,Z781⟩,⟨Z1551,Z6138,Z1551,Z1551⟩,⟨(R u121 Z2529 121),Z7109,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1015 u52 52),Z5113,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u98 Z1845 98),Z6500,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u54 Z2861 54),Z7488,(R u54 Z2861 54),(R u54 Z2861 54)⟩⟩,⟨⟨(R u10 Z485 10),Z3879,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1223 u22 22),(R Z5457 u22 22),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u121 Z2106 121),Z6781,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z3074 u52 52)⟩,⟨⟨Z681,(R (R Z4745 u8 8) u72 72),Z681,Z681⟩,⟨(R u91 Z1427 91),(R Z6032 u70 70),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2374,(R Z6953 u70 70),Z2374,Z2374⟩,Z3277⟩,⟨⟨Z809,(R (R (R Z4865 u8 8) u36 36) u72 72),Z809,Z809⟩,⟨(R u91 Z1586 91),Z6248,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2616 u52 52),Z7151,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3441⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3703,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u116 Z1035 116),(R Z5326 u22 22),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1892 101),Z6594,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u116 Z2903 116),Z7566,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z570,(R (R Z3994 u8 8) u72 72),Z570,Z570⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5490 u22 22),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u111 Z2214 111),Z6823,(R u111 Z2214 111),(R u111 Z2214 111)⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R (R (R Z4769 u8 8) u22 22) u72 72),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R Z1499 u85 85),(R Z6065 u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u111 Z2430 111),(R Z7007 u70 70),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3300⟩,⟨⟨(R u65 Z859 65),Z4917,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1626,Z6302,Z1626,Z1626⟩,⟨(R u116 Z2682 116),Z7318,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3551,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z936,(R Z5014 u36 36),Z936,Z936⟩,⟨Z1654,Z6366,Z1654,Z1654⟩,⟨(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),Z7387,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨Z317,Z3813,Z317,Z317⟩,⟨Z1156,Z5371,Z1156,Z1156⟩,⟨(R u111 (R u101 Z1986 101) 111),(R Z6717 u70 70),(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,⟨Z2946,Z7710,Z2946,Z2946⟩⟩,⟨⟨Z624,Z4187,Z624,Z624⟩,⟨(R u91 Z1378 91),Z5970,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2299 u47 47),(R Z6887 u70 70),(R Z2299 u47 47),(R Z2299 u47 47)⟩,Z3203⟩,⟨⟨(R u111 Z757 111),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1535,Z6106,Z1535,Z1535⟩,⟨(R u111 Z2470 111),Z7073,(R u111 Z2470 111),(R u111 Z2470 111)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3598,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,Z5085,Z989,Z989⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6469,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2843,Z7438,Z2843,Z2843⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3841,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1193,(R Z5420 u22 22),Z1193,Z1193⟩,⟨Z2058,Z6746,Z2058,Z2058⟩,(R u121 Z2980 121)⟩,⟨⟨Z669,Z4666,Z669,Z669⟩,⟨(R u27 Z1397 27),Z6007,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2350 u38 38),(R Z6932 u70 70),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u111 Z3247 111)⟩,⟨⟨Z789,(R (R Z4847 u8 8) u72 72),Z789,Z789⟩,⟨(R u27 Z1558 27),Z6162,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u54 Z2559 54),Z7117,(R u54 Z2559 54),(R u54 Z2559 54)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1021,(R Z5153 u36 36),Z1021,Z1021⟩,⟨Z1851,Z6504,Z1851,Z1851⟩,⟨Z2869,Z7510,Z2869,Z2869⟩⟩,⟨⟨(R u27 Z531 27),Z3883,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1231,(R Z5463 u22 22),Z1231,Z1231⟩,⟨(R u44 Z2118 44),Z6787,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z685,(R (R Z4750 u8 8) u72 72),Z685,Z685⟩,⟨Z1447,(R Z6042 u70 70),Z1447,Z1447⟩,⟨Z2378,(R Z6973 u70 70),Z2378,Z2378⟩,Z3282⟩,⟨⟨Z819,(R (R Z4887 u8 8) u72 72),Z819,Z819⟩,⟨(R u91 Z1596 91),Z6260,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2623 116),Z7293,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3449⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3742,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z5338,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1897 101),Z6605,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2929 57),Z7642,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4007 u8 8) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5610 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2227 44),Z6831,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3161⟩,⟨⟨Z724,(R (R Z4786 u8 8) u72 72),Z724,Z724⟩,⟨Z1504,(R Z6069 u70 70),Z1504,Z1504⟩,⟨(R u111 Z2434 111),(R Z7015 u70 70),(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3305⟩,⟨⟨Z885,Z4940,Z885,Z885⟩,⟨Z1631,Z6316,Z1631,Z1631⟩,⟨(R u116 Z2688 116),Z7337,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),Z5038,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1658,Z6372,Z1658,Z1658⟩,⟨Z2823,Z7403,Z2823,Z2823⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3818,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1161 21),Z5382,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1996 101),(R Z6723 u70 70),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2951 57),Z7732,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z634,Z4239,Z634,Z634⟩,⟨(R u91 Z1383 91),Z5976,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2311 101),(R Z6893 u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3209 u118 118)⟩,⟨⟨Z764,(R (R Z4815 u8 8) u72 72),Z764,Z764⟩,⟨Z1541,Z6114,Z1541,Z1541⟩,⟨Z2477,Z7081,Z2477,Z2477⟩,Z3341⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3603,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1000,(R Z5090 u22 22),Z1000,Z1000⟩,⟨(R Z1789 u36 36),Z6486,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2851,Z7455,Z2851,Z2851⟩⟩,⟨⟨(R Z455 u74 74),Z3860,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1197 u85 85),(R Z5436 u22 22),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2062 u72 72),Z6767,(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z673,(R (R (R Z4736 u8 8) u22 22) u72 72),Z673,Z673⟩,⟨(R u27 Z1401 27),Z6023,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2355 u38 38),(R Z6938 u70 70),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3264⟩,⟨⟨(R Z799 u8 8),(R (R Z4856 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1565 27),Z6166,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u98 Z2577 98),Z7126,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1027,Z5188,Z1027,Z1027⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6530,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨Z2879,Z7531,Z2879,Z2879⟩⟩,⟨⟨(R u91 Z548 91),Z3892,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1248 u72 72),(R (R Z5470 u22 22) u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6797,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u10 Z689 10),(R (R Z4754 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1470,(R Z6046 u70 70),Z1470,Z1470⟩,⟨(R u111 Z2411 111),(R Z6981 u70 70),(R u111 Z2411 111),(R u111 Z2411 111)⟩,Z3290⟩,⟨⟨(R Z827 u72 72),(R (R Z4899 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1614,Z6264,Z1614,Z1614⟩,⟨Z2646,Z7299,Z2646,Z2646⟩,Z3467⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3747,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5349,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u101 (R Z1904 u97 97) 101),Z6622,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨(R u121 Z2933 121),Z7659,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4022 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u10 Z1324 10),(R Z5770 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 Z2235 44),Z6848,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u54 Z3173 54)⟩,⟨⟨Z729,(R (R Z4796 u8 8) u72 72),Z729,Z729⟩,⟨Z1512,(R Z6077 u70 70),Z1512,Z1512⟩,⟨(R u44 Z2448 44),Z7053,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3309⟩,⟨⟨(R Z904 u22 22),(R Z4955 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1641,Z6320,Z1641,Z1641⟩,⟨(R u116 Z2695 116),Z7345,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3525,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z927,(R Z4960 u22 22),Z927,Z927⟩,⟨Z1647,Z6346,Z1647,Z1647⟩,⟨(R u101 Z2738 101),Z7364,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3780,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1148,Z5360,Z1148,Z1148⟩,⟨(R u37 Z1959 37),Z6666,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2938 121),Z7677,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4042 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1355,Z5907,Z1355,Z1355⟩,⟨(R u44 Z2246 44),Z6861,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3181⟩,⟨⟨(R Z749 u47 47),(R (R (R Z4802 u8 8) u22 22) u72 72),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R Z1524 u22 22),(R Z6094 u70 70),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u44 Z2453 44),Z7060,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3577,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z967 91),(R Z5058 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z1752 98),Z6450,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2832 u53 53),Z7425,(R Z2832 u53 53),(R Z2832 u53 53)⟩⟩,⟨⟨(R Z348 u72 72),Z3825,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1168,Z5390,Z1168,Z1168⟩,⟨Z2011,Z6733,Z2011,Z2011⟩,⟨(R u121 Z2973 121),Z7786,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4318 u22 22),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1389 91),Z5996,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2322 101),(R Z6918 u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3234 u47 47)⟩,⟨⟨Z777,(R (R Z4824 u8 8) u72 72),Z777,Z777⟩,⟨Z1548,Z6135,Z1548,Z1548⟩,⟨(R u121 Z2516 121),Z7093,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1012 u52 52),(R Z5100 u22 22),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R Z1814 u97 97),Z6492,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2857,Z7467,Z2857,Z2857⟩⟩,⟨⟨(R u10 Z482 10),Z3874,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1206,(R Z5450 u22 22),Z1206,Z1206⟩,⟨(R u121 Z2093 121),Z6777,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u10 Z678 10),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1424 91),(R Z6029 u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2368,(R Z6948 u70 70),Z2368,Z2368⟩,Z3271⟩,⟨⟨Z804,(R (R (R Z4862 u8 8) u36 36) u72 72),Z804,Z804⟩,⟨(R u91 Z1580 91),Z6236,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2606,Z7144,Z2606,Z2606⟩,Z3417⟩⟩,⟨⟨⟨Z141,Z3691,Z141,Z141⟩,⟨Z1032,(R (R Z5317 u22 22) u36 36),Z1032,Z1032⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z6572,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨Z2894,Z7544,Z2894,Z2894⟩⟩,⟨⟨(R u10 Z566 10),(R (R Z3982 u8 8) u72 72),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1254,(R Z5478 u22 22),Z1254,Z1254⟩,⟨(R u44 Z2172 44),Z6818,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z707,(R (R Z4761 u8 8) u72 72),Z707,Z707⟩,⟨(R Z1495 u85 85),(R Z6055 u70 70),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u111 Z2421 111),(R Z6991 u70 70),(R u111 Z2421 111),(R u111 Z2421 111)⟩,Z3295⟩,⟨⟨(R u1 Z840 1),(R Z4911 u36 36),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1623,Z6288,Z1623,Z1623⟩,⟨(R u116 Z2678 116),Z7311,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z933,Z4980,Z933,Z933⟩,⟨Z1651,Z6355,Z1651,Z1651⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),Z7375,(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3792,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1152 21),Z5364,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1971 37),(R Z6713 u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2943 121),Z7703,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,(R Z4131 u22 22),Z618,Z618⟩,⟨(R u27 Z1363 27),(R Z5956 u70 70),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2284 37),Z6883,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3196⟩,⟨⟨Z753,(R (R (R Z4807 u8 8) u22 22) u72 72),Z753,Z753⟩,⟨Z1529,(R Z6098 u70 70),Z1529,Z1529⟩,⟨(R u111 Z2464 111),Z7068,(R u111 Z2464 111),(R u111 Z2464 111)⟩,Z3319⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3591,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u91 Z979 91),Z5077,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6462,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2839,Z7433,Z2839,Z2839⟩⟩,⟨⟨Z406,Z3837,Z406,Z406⟩,⟨Z1182,Z5415,Z1182,Z1182⟩,⟨(R (R Z2035 u8 8) u38 38),Z6739,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2977 121),Z7817,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z665,Z4546,Z665,Z665⟩,⟨(R u91 Z1393 91),Z6000,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2339,(R Z6924 u70 70),Z2339,Z2339⟩,(R u111 Z3240 111)⟩,⟨⟨Z783,(R (R Z4834 u8 8) u72 72),Z783,Z783⟩,⟨Z1552,Z6139,Z1552,Z1552⟩,⟨(R Z2537 u97 97),Z7110,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1016,Z5125,Z1016,Z1016⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6501,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u54 Z2862 54),Z7503,(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨(R u27 Z518 27),Z3880,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5459 u22 22),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u121 Z2109 121),Z6782,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u116 Z3089 116)⟩,⟨⟨(R u10 Z682 10),(R (R Z4747 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1428 91),(R Z6038 u70 70),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2375,(R Z6957 u70 70),Z2375,Z2375⟩,Z3278⟩,⟨⟨Z810,(R (R (R Z4866 u8 8) u36 36) u72 72),Z810,Z810⟩,⟨(R u91 Z1590 91),Z6250,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2618 u52 52),Z7161,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3727,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1036,Z5327,Z1036,Z1036⟩,⟨(R u101 Z1893 101),Z6596,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u116 Z2904 116),Z7634,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z3998 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5491 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2220 u108 108),Z6827,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z721 u70 70),(R (R Z4770 u8 8) u72 72),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1500,(R Z6066 u70 70),Z1500,Z1500⟩,⟨(R u111 Z2431 111),(R Z7008 u70 70),(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3301⟩,⟨⟨(R u65 Z866 65),Z4919,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1628,Z6313,Z1628,Z1628⟩,⟨(R u116 Z2684 116),Z7332,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z938 27),(R Z5017 u36 36),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1655,Z6369,Z1655,Z1655⟩,⟨(R u54 (R (R Z2779 u22 22) u38 38) 54),Z7397,(R u54 (R (R Z2779 u22 22) u38 38) 54),(R u54 (R (R Z2779 u22 22) u38 38) 54)⟩⟩,⟨⟨Z318,Z3814,Z318,Z318⟩,⟨Z1157,Z5372,Z1157,Z1157⟩,⟨(R u101 Z1987 101),(R Z6719 u70 70),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2947 57),Z7711,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z628,Z4202,Z628,Z628⟩,⟨(R u91 Z1379 91),Z5973,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u111 (R u101 Z2304 101) 111),(R Z6889 u70 70),(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,(R Z3205 u118 118)⟩,⟨⟨Z758,(R (R (R Z4812 u8 8) u22 22) u72 72),Z758,Z758⟩,⟨Z1536,Z6108,Z1536,Z1536⟩,⟨(R u111 Z2471 111),Z7074,(R u111 Z2471 111),(R u111 Z2471 111)⟩,Z3326⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3599,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z990,Z5086,Z990,Z990⟩,⟨Z1765,Z6470,Z1765,Z1765⟩,⟨Z2845,Z7442,Z2845,Z2845⟩⟩,⟨⟨(R u1 Z417 1),Z3854,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1194,(R Z5431 u22 22),Z1194,Z1194⟩,⟨(R Z2059 u72 72),Z6747,(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u121 Z2981 121)⟩,⟨⟨Z670,(R (R Z4733 u8 8) u72 72),Z670,Z670⟩,⟨(R u27 Z1398 27),Z6008,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2351 u38 38),(R Z6934 u70 70),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u111 Z3251 111)⟩,⟨⟨Z793,(R (R (R Z4849 u8 8) u36 36) u72 72),Z793,Z793⟩,⟨(R u27 Z1559 27),Z6163,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2565 u34 34) u52 52),Z7119,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1022 116),Z5161,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1854 116),Z6510,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u54 Z2873 54),Z7513,(R u54 Z2873 54),(R u54 Z2873 54)⟩⟩,⟨⟨(R u91 Z541 91),Z3884,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1234,(R (R Z5466 u22 22) u36 36),Z1234,Z1234⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6791,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,(R u57 Z3111 57)⟩,⟨⟨Z686,(R (R Z4751 u8 8) u72 72),Z686,Z686⟩,⟨(R u21 Z1455 21),(R Z6043 u70 70),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2379,(R Z6974 u70 70),Z2379,Z2379⟩,Z3283⟩,⟨⟨Z822,(R (R Z4888 u8 8) u72 72),Z822,Z822⟩,⟨(R u91 Z1597 91),Z6261,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2626 116),Z7295,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3460⟩⟩,⟨⟨⟨Z175,Z3743,Z175,Z175⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z5340,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1901 101),Z6606,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2930 121),Z7652,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5613 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2229 44),Z6833,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u54 Z3166 54)⟩,⟨⟨Z725,(R (R (R Z4789 u8 8) u36 36) u72 72),Z725,Z725⟩,⟨Z1506,(R Z6070 u70 70),Z1506,Z1506⟩,⟨Z2435,(R Z7025 u70 70),Z2435,Z2435⟩,Z3306⟩,⟨⟨Z887,(R Z4942 u36 36),Z887,Z887⟩,⟨Z1632,Z6317,Z1632,Z1632⟩,⟨(R u116 Z2690 116),Z7341,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z947 27),Z5040,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6377,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2827 u53 53),Z7405,(R Z2827 u53 53),(R Z2827 u53 53)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3820,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1162 21),Z5383,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1997 101),(R Z6725 u70 70),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2952 57),Z7770,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z637,Z4246,Z637,Z637⟩,⟨(R u91 Z1384 91),Z5982,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 (R u101 Z2313 101) 111),(R Z6895 u70 70),(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,(R Z3210 u118 118)⟩,⟨⟨(R u111 Z765 111),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1542,Z6122,Z1542,Z1542⟩,⟨Z2481,Z7083,Z2481,Z2481⟩,Z3351⟩⟩,⟨⟨⟨Z88,Z3604,Z88,Z88⟩,⟨Z1001,(R Z5091 u22 22),Z1001,Z1001⟩,⟨Z1791,Z6488,Z1791,Z1791⟩,⟨Z2852,Z7459,Z2852,Z2852⟩⟩,⟨⟨(R u10 Z469 10),Z3861,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R Z1198 u85 85),(R Z5440 u22 22),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2063 u72 72),Z6768,(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z674,(R (R Z4737 u8 8) u72 72),Z674,Z674⟩,⟨(R u27 Z1402 27),Z6024,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2356,(R Z6940 u70 70),Z2356,Z2356⟩,Z3265⟩,⟨⟨Z800,(R (R Z4857 u8 8) u72 72),Z800,Z800⟩,⟨(R u27 Z1566 27),Z6167,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 (R u98 Z2581 98) 116),Z7127,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1028 116),(R Z5313 u22 22),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1863 116),Z6532,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2890 116),Z7533,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3895 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1249,(R (R Z5471 u22 22) u36 36),Z1249,Z1249⟩,⟨(R u98 Z2148 98),Z6798,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 Z3124 57)⟩,⟨⟨(R u10 Z690 10),(R (R Z4755 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1476,(R Z6047 u70 70),Z1476,Z1476⟩,⟨(R u111 Z2414 111),(R Z6983 u70 70),(R u111 Z2414 111),(R u111 Z2414 111)⟩,Z3291⟩,⟨⟨(R Z828 u72 72),(R (R Z4900 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1616,Z6269,Z1616,Z1616⟩,⟨(R u116 Z2674 116),Z7301,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3469⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3749,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z5350,(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨(R u101 (R u98 Z1932 98) 101),Z6624,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨(R u121 Z2934 121),Z7661,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z596,(R (R Z4026 u8 8) u72 72),Z596,Z596⟩,⟨Z1329,(R Z5772 u36 36),Z1329,Z1329⟩,⟨(R u44 Z2236 44),Z6850,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3174⟩,⟨⟨Z732,(R (R Z4797 u8 8) u72 72),Z732,Z732⟩,⟨Z1513,(R Z6078 u70 70),Z1513,Z1513⟩,⟨Z2449,Z7054,Z2449,Z2449⟩,Z3310⟩,⟨⟨(R Z905 u22 22),(R (R Z4956 u22 22) u36 36),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1642,Z6326,Z1642,Z1642⟩,⟨(R u116 Z2696 116),Z7347,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3519⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37779 ok37779)
