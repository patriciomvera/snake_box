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
private def s23705 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117010368754810966) (lf 57349) (lf 57349)) (node (lf 417827) (lf 6936768489915630878746) (lf 417827) (lf 417827)) (lf 1144037465285836958) (lf 3277083)) (node (node (lf 679955) (lf 1112503467505221658) (lf 679955) (lf 679955)) (node (lf 1423172670715281460) (lf 9445669804630327558180) (lf 1423172670715281460) (lf 1423172670715281460)) (lf 16712081609) (lf 3293515)) (node (node (lf 17044242358287) (lf 1153057306910392380) (lf 17044242358287) (lf 17044242358287)) (lf 12027736550504384708614) (lf 2056403) (lf 95667712540696)) (node (node (lf 22542605918217) (lf 8781541966586139164680) (lf 22542605918217) (lf 22542605918217)) (lf 1744981) (lf 17249067259) (lf 8486313005409049673752))) (node (node (node (lf 2483101701) (lf 1112485874110955528) (lf 2483101701) (lf 2483101701)) (node (lf 516119) (lf 8781587012478017601562) (lf 516119) (lf 516119)) (lf 15101304993) (lf 3326245)) (node (node (lf 5838725143) (lf 1112497970349654048) (lf 5838725143) (lf 5838725143)) (node (lf 12953575611) (lf 9445804919216218685488) (lf 12953575611) (lf 12953575611)) (lf 13503584177088541540430) (lf 3244381)) (node (node (lf 1318945) (lf 1153042462899437660) (lf 1318945) (lf 1318945)) (lf 647235) (lf 16980549845) (lf 13423149096)) (node (node (lf 12416524425) (lf 6493974567954688507918) (lf 12416524425) (lf 12416524425)) (lf 8120885333) (lf 70926621089857) (lf 1135017067461705752))) (node (node (node (lf 13355835527) (lf 806229005224329230) (lf 13355835527) (lf 13355835527)) (node (lf 4362543157) (lf 8781442900588476366880) (lf 4362543157) (lf 4362543157)) (lf 1053968771944571042) (lf 3326257)) (node (node (lf 88520954929289) (lf 1112497970618089508) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737953509409) (lf 9445804931310846591046) (lf 35737953509409) (lf 35737953509409)) (lf 8855513644349823500462) (lf 3162479)) (node (node (lf 15100813465) (lf 7674539163777948139528) (lf 15100813465) (lf 15100813465)) (lf 1712335) (lf 1153058410315284664) (lf 125356808634426)) (node (node (lf 61027123585039) (lf 7674638246268285353998) (lf 61027123585039) (lf 61027123585039)) (lf 12765696388745191374874) (lf 9482770504547611443392) (lf 9150422822457658785832))) (node (node (node (lf 25840603750407) (lf 1071955127135223822) (lf 25840603750407) (lf 25840603750407)) (node (lf 9150449853405299277976) (lf 9445804910420125663264) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 13208400242012120989734) (lf 3277117)) (node (node (lf 981886983952621714) (lf 1112510066051481648) (lf 981886983952621714) (lf 981886983952621714)) (lf 9445602264933327044768) (lf 141303419363537) (lf 3473785)) (node (node (lf 10773348927599102173188) (lf 8117306057544056471560) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 132506252353743) (lf 2072701) (lf 17047289982)) (node (node (lf 62125695688745) (lf 8781641049076476379150) (lf 62125695688745) (lf 62125695688745)) (lf 1567320846287716436) (lf 3326217) (lf 9297996781644673400884)))) (node (node (node (node (lf 155655) (lf 1117024662405972080) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 8781442897289941483546) (lf 1466531) (lf 1466531)) (lf 6510321745) (lf 3490079)) (node (node (lf 945853788618670227) (lf 1153019921233346586) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12953559221) (lf 7674692308155511570480) (lf 12953559221) (lf 12953559221)) (lf 1080990369708572840) (lf 3244369)) (node (node (lf 88521357615247) (lf 990900781685899334) (lf 88521357615247) (lf 88521357615247)) (lf 963883583378350214) (lf 1728691) (lf 13423018008)) (node (node (lf 31339370061833) (lf 9445669789237164769288) (lf 31339370061833) (lf 31339370061833)) (lf 14832804051) (lf 17114718399) (lf 900822190256504856))) (node (node (node (lf 1543577607) (lf 1112492471180820488) (lf 1543577607) (lf 1543577607)) (node (lf 1515687) (lf 9445804907121590779930) (lf 1515687) (lf 1515687)) (lf 141302345474257) (lf 3162411)) (node (node (lf 14429659287) (lf 1112503467907874848) (lf 14429659287) (lf 14429659287)) (node (lf 12819325103) (lf 9445624781828193304636) (lf 12819325103) (lf 12819325103)) (lf 140203907735787) (lf 3318163)) (node (node (lf 53330676293657) (lf 6493893499862860808200) (lf 53330676293657) (lf 53330676293657)) (lf 1794255) (lf 991351) (lf 131953073193006)) (node (node (lf 19998916642) (lf 8117288046444081840142) (lf 19998916642) (lf 19998916642)) (lf 8120967253) (lf 141304358904033) (lf 6862999530218191224862))) (node (node (node (lf 1122313) (lf 1112477078420455438) (lf 1122313) (lf 1122313)) (node (lf 4362543129) (lf 8117414157129253093408) (lf 4362543129) (lf 4362543129)) (lf 1603345245797105700) (lf 3473717)) (node (node (lf 101165808427158) (lf 990890335318802468) (lf 101165808427158) (lf 101165808427158)) (node (lf 106115691323553) (lf 9445804943405474496604) (lf 106115691323553) (lf 106115691323553)) (lf 1974385) (lf 3342703)) (node (node (lf 303139) (lf 6051252706886319079432) (lf 303139) (lf 303139)) (lf 16040714439) (lf 8389615675) (lf 139650460008506)) (node (node (lf 105015240155279) (lf 7305757407988951777294) (lf 105015240155279) (lf 105015240155279)) (lf 1794259) (lf 3227907) (lf 8265006128515753967656))) (node (node (node (lf 1216014782356905990) (lf 720660610760835098) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4228341787) (lf 8781442902787499622436) (lf 4228341787) (lf 4228341787)) (lf 9076870067985174806694) (lf 3375425)) (node (node (lf 14832607387) (lf 1112497972228702268) (lf 14832607387) (lf 14832607387)) (lf 811075) (lf 17248952497) (lf 3391869)) (node (node (lf 15369412773) (lf 7305703361494888349704) (lf 15369412773) (lf 15369412773)) (lf 131955422773448) (lf 8389566557) (lf 138555109113976)) (node (node (lf 1369155862660497448) (lf 6493974574551758274586) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 14832853205) (lf 3260687) (lf 9298239976024551850036)))) (node (node (node (node (lf 548883) (lf 806229004821676040) (lf 548883) (lf 548883)) (node (lf 4094074917) (lf 8117414153830718210074) (lf 4094074917) (lf 4094074917)) (lf 53332555735073) (lf 3277089)) (node (node (lf 1243039678253383684) (lf 1112485875721568288) (lf 1243039678253383684) (lf 1243039678253383684)) (node (lf 4362592315) (lf 8117459201921619902512) (lf 4362592315) (lf 4362592315)) (lf 16846282987) (lf 3227987)) (node (node (lf 10805829775) (lf 1153030368271532102) (lf 10805829775) (lf 10805829775)) (lf 14027399367) (lf 8389566549) (lf 138548666662936)) (node (node (lf 11879653543) (lf 5903651735997144842254) (lf 11879653543) (lf 11879653543)) (lf 5839151175) (lf 70927023841393) (lf 9150422813661565763608))) (node (node (node (lf 2617368583) (lf 1112503466297262088) (lf 2617368583) (lf 2617368583)) (node (lf 1466519) (lf 7674584212968361459744) (lf 1466519) (lf 1466519)) (lf 6913040483) (lf 3309867)) (node (node (lf 14429708439) (lf 1112510064977739808) (lf 14429708439) (lf 14429708439)) (node (lf 17114325167) (lf 8781641074365243818044) (lf 17114325167) (lf 17114325167)) (lf 140203907735727) (lf 3408231)) (node (node (lf 1297089473536073758) (lf 8117206978352254140424) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 1695823) (lf 2040055) (lf 13423247412)) (node (node (lf 12617908388) (lf 6936714440123032567822) (lf 12617908388) (lf 12617908388)) (lf 12691900407449786155032) (lf 141304224686273) (lf 9297942731852075089960))) (node (node (node (lf 9740061028098481635332) (lf 806241099852414990) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12416622761) (lf 8117459193125526880288) (lf 12416622761) (lf 12416622761)) (lf 2007269) (lf 3522871)) (node (node (lf 50031738740763) (lf 846773490995847216) (lf 50031738740763) (lf 50031738740763)) (lf 141300197728417) (lf 70926084202577) (lf 3473779)) (node (node (lf 1017911383462019235) (lf 7674566185375712411656) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 16040714383) (lf 17114833147) (lf 131954281152576)) (node (node (lf 131404458745999) (lf 9445579720543152078862) (lf 131404458745999) (lf 131404458745999)) (lf 16846119067) (lf 3326211) (lf 1080973873006903336))) (node (node (node (lf 95668115988614) (lf 806241100657721370) (lf 95668115988614) (lf 95668115988614)) (node (lf 1126004373065261234) (lf 8117414159328276348964) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15504023721) (lf 3211591)) (node (node (lf 1810621) (lf 1112503469786923068) (lf 1810621) (lf 1810621)) (lf 1867976) (lf 811091) (lf 3408255)) (node (node (lf 3154436131) (lf 9445525674049088651272) (lf 3154436131) (lf 3154436131)) (lf 6107586579) (lf 1153060609606975708) (lf 6641584554839210524696)) (node (node (lf 12953460911) (lf 8781370839695903424538) (lf 12953460911) (lf 12953460911)) (lf 16980353237) (lf 3195157) (lf 1117002671636545600)))) (node (node (node (node (lf 1335431) (lf 806234502379896840) (lf 1335431) (lf 1335431)) (node (lf 846777897163571364) (lf 8117459189826991996954) (lf 846777897163571364) (lf 846777897163571364)) (lf 8657838113) (lf 3195173)) (node (node (lf 1243039680132481028) (lf 1112492472791433248) (lf 1243039680132481028) (lf 1243039680132481028)) (node (lf 4228341807) (lf 8781587024572645507120) (lf 4228341807) (lf 4228341807)) (lf 24428642416) (lf 3277145)) (node (node (lf 12819095707) (lf 1112519963803762768) (lf 12819095707) (lf 12819095707)) (lf 1712329) (lf 16980582645) (lf 105563719991326)) (node (node (lf 12416524453) (lf 7305604285601620901902) (lf 12416524453) (lf 12416524453)) (lf 14430134423) (lf 70927023611969) (lf 963880281621315608))) (node (node (node (lf 11208302727) (lf 1112510063367127048) (lf 11208302727) (lf 11208302727)) (node (lf 1368215) (lf 6936768493214165762080) (lf 1368215) (lf 1368215)) (lf 15772459235) (lf 3178801)) (node (node (lf 2214797321) (lf 806241101328810020) (lf 2214797321) (lf 2214797321)) (node (lf 35738356162593) (lf 8781587036667273412678) (lf 35738356162593) (lf 35738356162593)) (lf 140203773452463) (lf 3244397)) (node (node (lf 12953329823) (lf 6051225685288554807304) (lf 12953329823) (lf 12953329823)) (lf 7449731143) (lf 2039929) (lf 105565599039546)) (node (node (lf 7449485359) (lf 8781388847497343172622) (lf 7449485359) (lf 7449485359)) (lf 8255152219) (lf 9482770506747171700960) (lf 9150395800859894513704))) (node (node (node (lf 109961364447366) (lf 1112497969141694478) (lf 109961364447366) (lf 109961364447366)) (node (lf 12953526425) (lf 8781587015776552484896) (lf 12953526425) (lf 12953526425)) (lf 61029808365639) (lf 3522875)) (node (node (lf 1270064576834289691) (lf 1112497971423395888) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 141300197630113) (lf 7583965233) (lf 3375481)) (node (node (lf 55528894308389) (lf 6493992579054663139336) (lf 55528894308389) (lf 55528894308389)) (lf 184725470322766) (lf 17114816731) (lf 15034024032)) (node (node (lf 1071961176731410574) (lf 9445624756539425865742) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 68725987057749) (lf 3211529) (lf 9297996778346138517550))) (node (node (node (lf 927837191354310790) (lf 891811142845382682) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 35738222026805) (lf 8117459195324550135844) (lf 35738222026805) (lf 35738222026805)) (lf 16175112393) (lf 3162443)) (node (node (lf 18144022454287) (lf 1071960077420576828) (lf 18144022454287) (lf 18144022454287)) (lf 56630687948871) (lf 2007267) (lf 16912449603)) (node (node (lf 11745419427) (lf 8781496930589865377800) (lf 11745419427) (lf 11745419427)) (lf 14295916691) (lf 1153060609204125884) (lf 6862999526919656341528)) (node (node (lf 16174817457) (lf 7305649328194964455450) (lf 16174817457) (lf 16174817457)) (lf 17114603679) (lf 3326229) (lf 9298194946625347829824))))) (node (node (node (node (node (lf 155653) (lf 1117015866312949856) (lf 155653) (lf 155653)) (node (lf 417811) (lf 7305703371390492999706) (lf 417811) (lf 417811)) (lf 1144037465017401502) (lf 3293467)) (node (node (lf 10403111059) (lf 990890334647713818) (lf 10403111059) (lf 10403111059)) (node (lf 1423205656265465914) (lf 8781641061171104284708) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 16174882985) (lf 3342667)) (node (node (lf 34636696870927) (lf 936857586157355078) (lf 34636696870927) (lf 34636696870927)) (lf 127008023060679) (lf 2056371) (lf 98966247473176)) (node (node (lf 26940786663433) (lf 9445624753240890982408) (lf 26940786663433) (lf 26940786663433)) (lf 6241820755) (lf 17249067247) (lf 8855247886883911794712))) (node (node (node (lf 303109) (lf 846751500763291656) (lf 303109) (lf 303109)) (node (lf 93696104730989123072213014) (lf 9445669799132769419290) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 17248821457) (lf 3375401)) (node (node (lf 10268893331) (lf 936836688792412192) (lf 10268893331) (lf 10268893331)) (node (lf 12953575599) (lf 7674737350748855124028) (lf 12953575599) (lf 12953575599)) (lf 13503521126143398363182) (lf 3277149)) (node (node (lf 35736342749209) (lf 5682236760618164142088) (lf 35736342749209) (lf 35736342749209)) (lf 745551) (lf 16443547861) (lf 98967723868206)) (node (node (lf 6789194545579406164104) (lf 6936696425724523053070) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8120967255) (lf 116061638510497148659695680) (lf 9298113859841822457880))) (node (node (node (lf 13355901063) (lf 720654009127665678) (lf 13355901063) (lf 13355901063)) (node (lf 3825639465) (lf 9445525687243228184608) (lf 3825639465) (lf 3825639465)) (lf 1876069) (lf 3375413)) (node (node (lf 101715631349897) (lf 936838887815667748) (lf 101715631349897) (lf 101715631349897)) (node (lf 70922862469153) (lf 8781641085360360095824) (lf 70922862469153) (lf 70922862469153)) (lf 9372026984762365821102) (lf 3211631)) (node (node (lf 15101075617) (lf 8117261021547782684680) (lf 15101075617) (lf 15101075617)) (lf 16040730831) (lf 2056315) (lf 126456320278586)) (node (node (lf 91277957943850287122137102) (lf 8117360104038119899150) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1810651) (lf 9482761497348356702400) (lf 9297996775047603634216))) (node (node (node (lf 43432789794823) (lf 1153019920428040206) (lf 43432789794823) (lf 43432789794823)) (node (lf 1531963) (lf 7305703376888051138596) (lf 1531963) (lf 1531963)) (lf 16040911075) (lf 3309885)) (node (node (lf 1319067) (lf 1071955129416925232) (lf 1319067) (lf 1319067)) (lf 9445602263833815416992) (lf 141303419363505) (lf 3539321)) (node (node (lf 11342749859) (lf 8781388844198808289288) (lf 11342749859) (lf 11342749859)) (lf 132506252353737) (lf 8389615709) (lf 123159530176596)) (node (node (lf 62126769446959) (lf 9445723835731228196878) (lf 62126769446959) (lf 62126769446959)) (lf 1567320846489067604) (lf 3162383) (lf 8265006135112823734324)))) (node (node (node (node (lf 286727) (lf 1135039060915486832) (lf 286727) (lf 286727)) (node (lf 1466515) (lf 9445525683944693301274) (lf 1466515) (lf 1466515)) (lf 8657838173) (lf 3178785)) (node (node (lf 3556974611) (lf 806234503990509600) (lf 3556974611) (lf 3556974611)) (node (lf 1581245) (lf 8117414165925346115632) (lf 1581245) (lf 1581245)) (lf 1117024664419893416) (lf 3260753)) (node (node (lf 10805829787) (lf 1112510067527876678) (lf 10805829787) (lf 10805829787)) (lf 1035941177416278150) (lf 9224480056518695862450) (lf 116558433779736)) (node (node (lf 10920724715757726105608) (lf 8781641045777941495816) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 16443482325) (lf 9445881521099734106302) (lf 8264979098121896673304))) (node (node (node (lf 2617319431) (lf 891811141637423112) (lf 2617319431) (lf 2617319431)) (node (lf 1515671) (lf 6493992592248802672672) (lf 1515671) (lf 1515671)) (lf 123709890896033) (lf 3195179)) (node (node (lf 10671546515) (lf 990879885126164512) (lf 10671546515) (lf 10671546515)) (node (lf 12819325087) (lf 8117504244514963456060) (lf 12819325087) (lf 12819325087)) (lf 132507192090799) (lf 3514795)) (node (node (lf 1297071879269629976) (lf 6936615357632695353352) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 1925327) (lf 1040503) (lf 138550143057966)) (node (node (lf 1450149) (lf 8781370833098833657870) (lf 1450149) (lf 1450149)) (lf 8120868889) (lf 141304358904001) (lf 6641611585233067819048))) (node (node (node (lf 9740061028098481635332) (lf 806234502782550030) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8120705081) (lf 8781496943784004911136) (lf 8120705081) (lf 8120705081)) (lf 1876195) (lf 3359031)) (node (node (lf 828750302635278472) (lf 1112510065246175268) (lf 828750302635278472) (lf 828750302635278472)) (lf 141300197744817) (lf 8657969263) (lf 3482023)) (node (node (lf 319523) (lf 6493974564656153624584) (lf 319523) (lf 319523)) (lf 13893165199) (lf 8523833435) (lf 13423345728)) (node (node (lf 131404458762415) (lf 7674692289463813898254) (lf 131404458762415) (lf 131404458762415)) (lf 2056411) (lf 3260675) (lf 9150449844055423057960))) (node (node (node (lf 1216014783430647814) (lf 1112477079225761818) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 8254873627) (lf 9445525689442251440164) (lf 8254873627) (lf 8254873627)) (lf 16175128805) (lf 3440961)) (node (node (lf 1548449) (lf 936852081955274803) (lf 1548449) (lf 1548449)) (lf 15369674953) (lf 16174948529) (lf 3416479)) (node (node (lf 1026919682362613922) (lf 7674638242969750470664) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 131956429430990) (lf 8389566525) (lf 139654620758136)) (node (node (lf 1369155863667154990) (lf 6936696432321592819738) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 139103322218709) (lf 3293455) (lf 9372026952319524274228)))) (node (node (node (node (lf 548899) (lf 1112473779482869768) (lf 548899) (lf 548899)) (node (lf 64325524299813) (lf 8781496940485470027802) (lf 64325524299813) (lf 64325524299813)) (lf 70925010313249) (lf 3293473)) (node (node (lf 1243039680132481042) (lf 846764694902824992) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 4362592303) (lf 8781541988576371720240) (lf 4362592303) (lf 4362592303)) (lf 137454927306978) (lf 3359063)) (node (node (lf 87421577519247) (lf 1153030364848906310) (lf 87421577519247) (lf 87421577519247)) (lf 1646791) (lf 8389566517) (lf 139648178307096)) (node (node (lf 11342766217) (lf 6051225688587089690638) (lf 11342766217) (lf 11342766217)) (lf 5839052823) (lf 70927023841345) (lf 9297996766251510611992))) (node (node (node (lf 4764852231) (lf 990866690986631176) (lf 4764852231) (lf 4764852231)) (node (lf 1564839) (lf 8117306070738196004896) (lf 1564839) (lf 1564839)) (lf 6778806307) (lf 3326251)) (node (node (lf 14429642887) (lf 1071944679626792992) (lf 14429642887) (lf 14429642887)) (node (lf 17114325151) (lf 9445723861019995635772) (lf 17114325151) (lf 17114325151)) (lf 140203773485287) (lf 3424615)) (node (node (lf 10625756967207516225560) (lf 8781289765007005958152) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 5436465223) (lf 2089207) (lf 123157382692916)) (node (node (lf 1433647) (lf 7305649321597894688782) (lf 1433647) (lf 1433647)) (lf 1549304248956256280) (lf 141303956250817) (lf 6862999535715749363752))) (node (node (node (lf 1188972293469052934) (lf 792711607729127438) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12416622745) (lf 8781541979780278698016) (lf 12416622745) (lf 12416622745)) (lf 1876133) (lf 3359035)) (node (node (lf 50031738707987) (lf 846775148047990832) (lf 50031738707987) (lf 50031738707987)) (lf 106115288670369) (lf 62129856716849) (lf 3506547)) (node (node (lf 1351717) (lf 8117288043145546956808) (lf 1351717) (lf 1351717)) (lf 1712209) (lf 16980599019) (lf 136352327729216)) (node (node (lf 855780697969049742) (lf 7674737325460087685134) (lf 855780697969049742) (lf 855780697969049742)) (lf 1810525) (lf 3350935) (lf 9298275998224501112872))) (node (node (node (lf 113260302033030) (lf 1112485875318915098) (lf 113260302033030) (lf 113260302033030)) (node (lf 9224227824150620029082) (lf 8781496945983028166692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16175128745) (lf 3227975)) (node (node (lf 120958896832666) (lf 990895284127760444) (lf 120958896832666) (lf 120958896832666)) (lf 15302557896) (lf 111830139851395718072385586) (lf 3441023)) (node (node (lf 6912598055) (lf 7305757404690416893960) (lf 6912598055) (lf 6912598055)) (lf 102157552558725185994768402) (lf 1153060609606975676) (lf 6862945483724127797272)) (node (node (lf 16174686383) (lf 9445453626350655242266) (lf 16174686383) (lf 16174686383)) (lf 1135030266232520916) (lf 3227925) (lf 1135017070146060352)))) (node (node (node (node (lf 1335443) (lf 1112479277041090568) (lf 1335443) (lf 1335443)) (node (lf 9002857885867424759972) (lf 8781541976481743814682) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 70925010214945) (lf 3227941)) (node (node (lf 1237015) (lf 891800691847618592) (lf 1237015) (lf 1237015)) (node (lf 4228341791) (lf 9445669811227397324848) (lf 4228341791) (lf 4228341791)) (lf 24428642404) (lf 3490139)) (node (node (lf 10671546511) (lf 1153035865829670992) (lf 10671546511) (lf 10671546511)) (lf 14027399305) (lf 16712114389) (lf 131951999451166)) (node (node (lf 11342749833) (lf 7674539167076483022862) (lf 11342749833) (lf 11342749833)) (lf 14430036119) (lf 70926889590897) (lf 1008916277895102488))) (node (node (node (lf 13355786375) (lf 1071955126732570632) (lf 13355786375) (lf 13355786375)) (node (lf 2023591) (lf 7305703374689027883040) (lf 2023591) (lf 2023591)) (lf 15369789603) (lf 3211569)) (node (node (lf 270361) (lf 846775147242684452) (lf 270361) (lf 270361)) (node (lf 35738221944865) (lf 9445669823322025230406) (lf 35738221944865) (lf 35738221944865)) (lf 131407143362735) (lf 3260781)) (node (node (lf 15100813471) (lf 6493947543058389352456) (lf 15100813471) (lf 15100813471)) (lf 5302181903) (lf 13872528070710259515448) (lf 13423296570)) (node (node (lf 61026184060943) (lf 9445471634152094990350) (lf 61026184060943) (lf 61026184060943)) (lf 6241869851) (lf 9482770506747171700928) (lf 9297969753449839362088))) (node (node (node (lf 109962438189190) (lf 936847138313863182) (lf 109962438189190) (lf 109962438189190)) (node (lf 16711688377) (lf 9445669802431304302624) (lf 16711688377) (lf 16711688377)) (lf 61029808136231) (lf 3178813)) (node (node (lf 1270064576834265106) (lf 936847140595564592) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 7121298999747529801888) (lf 17248952559) (lf 3408249)) (node (node (lf 10773132748219717271556) (lf 6936714436824497684488) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 1513271053890756686) (lf 17114816699) (lf 16107765872)) (node (node (lf 8781505959783715618958) (lf 8117504219226196017166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12839492374438441861204) (lf 3227913) (lf 9298023799943902789678))) (node (node (node (lf 1204243) (lf 936833390257528858) (lf 1204243) (lf 1204243)) (node (lf 68723839311931) (lf 8781541981979301953572) (lf 68723839311931) (lf 68723839311931)) (lf 16175112361) (lf 3195211)) (node (node (lf 34636831121435) (lf 1153024867290284083) (lf 34636831121435) (lf 34636831121435)) (lf 12027736550504854511682) (lf 2007251) (lf 109961363873816)) (node (node (lf 15503515811) (lf 9445579717244617195528) (lf 15503515811) (lf 15503515811)) (lf 14430134419) (lf 2089087) (lf 7084360455804573614104)) (node (node (lf 1080969475564880040) (lf 7674584209669826576410) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 1144037465285902542) (lf 3162395) (lf 9298239982621621616704))))) (node (node (node (node (node (lf 286725) (lf 1135030264822464608) (lf 286725) (lf 286725)) (node (lf 1482931) (lf 7674638252865355120666) (lf 1482931) (lf 1482931)) (lf 1144034166482518174) (lf 3326235)) (node (node (lf 14161207443) (lf 1071955127940530202) (lf 14161207443) (lf 14161207443)) (node (lf 1423205656265465908) (lf 9445723847825856102436) (lf 1423205656265465908) (lf 1423205656265465908)) (lf 16711753897) (lf 3178833)) (node (node (lf 10551816850933027127318) (lf 1112503470458011718) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 118210990497927) (lf 1859795) (lf 102264782405656)) (node (node (lf 26940786647049) (lf 8117504215927661133832) (lf 26940786647049) (lf 26940786647049)) (lf 761941) (lf 17249067199) (lf 9297969744653746339864))) (node (node (node (lf 1105927) (lf 846775145363636232) (lf 1105927) (lf 1105927)) (node (lf 1515699) (lf 8781641055673546145818) (lf 1515699) (lf 1515699)) (lf 15101206689) (lf 3457321)) (node (node (lf 10671562903) (lf 936847139521822752) (lf 10671562903) (lf 10671562903)) (node (lf 12953575583) (lf 8117459208518689669180) (lf 12953575583) (lf 12953575583)) (lf 13503584177088541343790) (lf 3293533)) (node (node (lf 53328528793625) (lf 5903597689503081414664) (lf 53328528793625) (lf 53328528793625)) (lf 745539) (lf 16443547829) (lf 105564793733166)) (node (node (lf 19998818338) (lf 7305631307199385174030) (lf 19998818338) (lf 19998818338)) (lf 6510272537) (lf 116061638510497148122693696) (lf 8855446045267516456984))) (node (node (node (lf 13356032135) (lf 806232303759261710) (lf 13356032135) (lf 13356032135)) (node (lf 8120639541) (lf 7305757417884556427296) (lf 8120639541) (lf 8120639541)) (lf 6778806309) (lf 3391797)) (node (node (lf 828750302635278472) (lf 936847139790258212) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 96718788228421268288241712) (lf 9445723872015111913552) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 9372026984762097385646) (lf 3285391)) (node (node (lf 1008911880453079192) (lf 8781343808202534502408) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 14027448463) (lf 8523849851) (lf 131953878499386)) (node (node (lf 97318524477583) (lf 8781442890692871716878) (lf 97318524477583) (lf 97318524477583)) (lf 14832853203) (lf 3162371) (lf 900825489865179176))) (node (node (node (lf 43433863667727) (lf 720660606197432346) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124059) (lf 7674638258362913259556) (lf 4094124059) (lf 4094124059)) (lf 16040911047) (lf 3326269)) (node (node (lf 1548443) (lf 1153019922709741616) (lf 1548443) (lf 1548443)) (lf 581699) (lf 132507191877809) (lf 3187075)) (node (node (lf 15369281699) (lf 9445471630853560107016) (lf 15369281699) (lf 15369281699)) (lf 1080987069898670280) (lf 8658067549) (lf 138553901154406)) (node (node (lf 62126769446953) (lf 9445804900524521013262) (lf 62126769446953) (lf 62126769446953)) (lf 123709890978005) (lf 3211535) (lf 9298167918430513791028)))) (node (node (node (node (lf 548871) (lf 806222407751811080) (lf 548871) (lf 548871)) (node (lf 1482805) (lf 7305757414586021543962) (lf 1482805) (lf 1482805)) (lf 6510321697) (lf 3211553)) (node (node (lf 5704687641) (lf 1112479278651703328) (lf 5704687641) (lf 5704687641)) (node (lf 1548469) (lf 9445579739234849751088) (lf 1548469) (lf 1548469)) (lf 1117024664285675688) (lf 3293521)) (node (node (lf 88521357582479) (lf 1071965574978715718) (lf 88521357582479) (lf 88521357582479)) (lf 1035945575462789254) (lf 8121131061) (lf 123155503644696)) (node (node (lf 10920724719606218145800) (lf 9445723832432693313544) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 134155184283858) (lf 2105473) (lf 8486340027006813945880))) (node (node (node (lf 4764803079) (lf 1112497968739041288) (lf 4764803079) (lf 4764803079)) (node (lf 1564851) (lf 6936714450018637217824) (lf 1564851) (lf 1564851)) (lf 141302345375905) (lf 3244331)) (node (node (lf 14429642899) (lf 990890335050367008) (lf 14429642899) (lf 14429642899)) (node (lf 17114325179) (lf 8781587031169715273788) (lf 17114325179) (lf 17114325179)) (lf 132507192058031) (lf 3391845)) (node (node (lf 1297089471455674392) (lf 7305550239107557474312) (lf 1297089471455674392) (lf 1297089471455674392)) (lf 1925339) (lf 974951) (lf 102266661453876)) (node (node (lf 1548465) (lf 9445453619753585475598) (lf 1548465) (lf 1548465)) (lf 8120967193) (lf 141304224751857) (lf 6862972514117985091624))) (node (node (node (lf 1188963496369373188) (lf 1112479277443743758) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8120639529) (lf 9445579730438756728864) (lf 8120639529) (lf 8120639529)) (lf 15369789605) (lf 3408183)) (node (node (lf 101165808427144) (lf 1071955128611618852) (lf 101165808427144) (lf 101165808427144)) (lf 141300197744801) (lf 7584211025) (lf 3391859)) (node (node (lf 811043) (lf 6936696422425988169736) (lf 811043) (lf 811043)) (lf 1958095) (lf 8523833403) (lf 116561118134336)) (node (node (lf 131403519221903) (lf 8117414147233648443406) (lf 131403519221903) (lf 131403519221903)) (lf 1794203) (lf 3293443) (lf 9298023796645367906344))) (node (node (node (lf 1216014783430770703) (lf 806234503587856410) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 94905178124558541550665754) (lf 7305757420083579682852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16711999717) (lf 3547567)) (node (node (lf 1810593) (lf 936852088599216188) (lf 1810593) (lf 1810593)) (lf 15302557896) (lf 141303419117745) (lf 3359103)) (node (node (lf 3154452519) (lf 8117360100739585015816) (lf 3154452519) (lf 3154452519)) (lf 131956429430984) (lf 8389369917) (lf 139654889193596)) (node (node (lf 1369155863667154984) (lf 7305631313796454940698) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 15101305045) (lf 3326223) (lf 8265006138411358617658)))) (node (node (node (node (lf 9518817198302440767492) (lf 806232303356608520) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 93091568025198314593337380) (lf 9445579727140221845530) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8657838161) (lf 3326241)) (node (node (lf 10182981059645284696068) (lf 846775146974248992) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 4362592287) (lf 9445624775231123537968) (lf 4362592287) (lf 4362592287)) (lf 200119438671972) (lf 3211609)) (node (node (lf 105014032031887) (lf 990906279244038224) (lf 105014032031887) (lf 105014032031887)) (lf 13490512009) (lf 7852564533) (lf 95668115193886)) (node (node (lf 11879653541) (lf 6493947546356924235790) (lf 11879653541) (lf 11879653541)) (lf 12618104419007622332438) (lf 70927023808609) (lf 8265006119719660945432))) (node (node (node (lf 9597689991) (lf 990890333439754248) (lf 9597689991) (lf 9597689991)) (node (lf 1564823) (lf 8781388857392947822624) (lf 1564823) (lf 1564823)) (lf 6913024035) (lf 3440943)) (node (node (lf 1253401) (lf 1071944680231256096) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 9445804925813288452156) (lf 1581121) (lf 1581121)) (lf 131407411994799) (lf 3178861)) (node (node (lf 1297089473536073752) (lf 9445372551661757775880) (lf 1297089473536073752) (lf 1297089473536073752)) (lf 7449747535) (lf 2023655) (lf 131953475846196)) (node (node (lf 4228259887) (lf 7674584203072756809742) (lf 4228259887) (lf 4228259887)) (lf 1794139) (lf 141303956119745) (lf 7084360464600666636328))) (node (node (node (lf 1188972293469052932) (lf 846775145766289422) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 16711622837) (lf 9445624766435030515744) (lf 16711622837) (lf 16711622837)) (lf 16443547813) (lf 3473723)) (node (node (lf 1270046982769172498) (lf 846773494955343920) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 141300197695665) (lf 8657969233) (lf 3539315)) (node (node (lf 29139809902627) (lf 8781370829800298774536) (lf 29139809902627) (lf 29139809902627)) (lf 1513271053890756686) (lf 16980599003) (lf 138551351017536)) (node (node (lf 1071961176731410598) (lf 8117459183229922230286) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 68725987057755) (lf 3383707) (lf 9372080988917983051816))) (node (node (node (lf 113261375774854) (lf 846775146571595802) (lf 113261375774854) (lf 113261375774854)) (node (lf 1126003273486450842) (lf 9445579732637779984420) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 15503794345) (lf 3293511)) (node (node (lf 1302559) (lf 990895280101228604) (lf 1302559) (lf 1302559)) (lf 1867988) (lf 2023669) (lf 3211649)) (node (node (lf 11745435815) (lf 7674692286165279014920) (lf 11745435815) (lf 11745435815)) (lf 14430150867) (lf 1153060609606779068) (lf 7822176175558769311768)) (node (node (lf 12953460905) (lf 6493992588950267789338) (lf 12953460905) (lf 12953460905)) (lf 15101288607) (lf 3277077) (lf 9298122889031309770816)))) (node (node (node (node (lf 10872832134) (lf 792708304630841352) (lf 10872832134) (lf 10872832134)) (node (lf 1098981675520925874) (lf 9445624763136495632410) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 15101305041) (lf 3260709)) (node (node (lf 2080579607) (lf 891811143248035872) (lf 2080579607) (lf 2080579607)) (node (lf 8523341883) (lf 8781641067768174051376) (lf 8523341883) (lf 8523341883)) (lf 200119438671972) (lf 3178845)) (node (node (lf 12819095695) (lf 1153057308252569680) (lf 12819095695) (lf 12819095695)) (lf 1646729) (lf 16712114357) (lf 95668786282536)) (node (node (lf 12416589993) (lf 8781343811501069385742) (lf 12416589993) (lf 12416589993)) (lf 1108003719927611542) (lf 70926889590849) (lf 1080973871933161496))) (node (node (node (lf 10134610055) (lf 1112519958971924488) (lf 10134610055) (lf 10134610055)) (node (lf 2023575) (lf 7674638256163890004000) (lf 2023575) (lf 2023575)) (lf 15504007331) (lf 3244337)) (node (node (lf 204809) (lf 1112492473059868708) (lf 204809) (lf 204809)) (node (lf 70922862567473) (lf 8781641079862801956934) (lf 70922862567473) (lf 70922862567473)) (lf 140203773255855) (lf 3309933)) (node (node (lf 123705863954585) (lf 6936669400828223897608) (lf 123705863954585) (lf 123705863954585)) (lf 7449731087) (lf 17249018101) (lf 117660227125306)) (node (node (lf 7449600047) (lf 6936768483318561112078) (lf 7449600047) (lf 7449600047)) (lf 6107586587) (lf 9482770506747171569856) (lf 7084387486198430908456))) (node (node (node (lf 109962438312073) (lf 1112503466699915278) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416524441) (lf 8781641058972081029152) (lf 12416524441) (lf 12416524441)) (lf 13208400242012121219110) (lf 3195197)) (node (node (lf 10671579283) (lf 1112503468981616688) (lf 10671579283) (lf 10671579283)) (lf 9445602264933595545760) (lf 16175194321) (lf 3424633)) (node (node (lf 10773348921001831055364) (lf 7305649318299359805448) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1513271053890756686) (lf 16846250171) (lf 16644636792)) (node (node (lf 1450033) (lf 8781587005880947834894) (lf 1450033) (lf 1450033)) (lf 1567305453124927572) (lf 3260681) (lf 8264979113515059462196))) (node (node (node (lf 188435) (lf 936847139119169562) (lf 188435) (lf 188435)) (node (lf 68723570860085) (lf 8117504231320823922724) (lf 68723570860085) (lf 68723570860085)) (lf 16711983305) (lf 3244363)) (node (node (lf 18144022421519) (lf 1153024870713393212) (lf 18144022421519) (lf 18144022421519)) (lf 12027664488512300269574) (lf 2007219) (lf 86871619387416)) (node (node (lf 15503581351) (lf 7674737322161552801800) (lf 15503581351) (lf 15503581351)) (lf 14698569875) (lf 14093889002893577470014) (lf 900818891721572376)) (node (node (lf 434227) (lf 8117306067439661121562) (lf 434227) (lf 434227)) (lf 1008926177661403294) (lf 3195163) (lf 1008923977697722454))))) (node (node (node (node (node (lf 548869) (lf 1144037464077221984) (lf 548869) (lf 548869)) (node (lf 1532083) (lf 8117360110635189665818) (lf 1532083) (lf 1532083)) (lf 1843297) (lf 3440927)) (node (node (lf 14161240211) (lf 1112519960179884058) (lf 14161240211) (lf 14161240211)) (node (lf 1548475) (lf 7305757426680649449520) (lf 1548475) (lf 1548475)) (lf 1117024664420122792) (lf 3211601)) (node (node (lf 10551816850382935736334) (lf 990900775847247923) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1035945575865450695) (lf 1859763) (lf 105563317338136)) (node (node (lf 31338833158153) (lf 8781587002582412951560) (lf 31338833158153) (lf 31338833158153)) (lf 958549) (lf 17114816751) (lf 7084387477402337886232))) (node (node (node (lf 1006706695) (lf 846751504722788360) (lf 1006706695) (lf 1006706695)) (node (lf 1564857) (lf 9445723842328297963546) (lf 1564857) (lf 1564857)) (lf 17248821409) (lf 3522857)) (node (node (lf 10268893319) (lf 936836691409895456) (lf 10268893319) (lf 10268893319)) (node (lf 17114341567) (lf 8781541995173441486908) (lf 17114341567) (lf 17114341567)) (lf 132507192090855) (lf 3342685)) (node (node (lf 53330676293663) (lf 6051171642093026263048) (lf 53330676293663) (lf 53330676293663)) (lf 181425459019842) (lf 16443416757) (lf 13423198254)) (node (node (lf 19998916654) (lf 7674566188674247294990) (lf 19998916654) (lf 19998916654)) (lf 8120885273) (lf 141304359002353) (lf 9372026936926361485336))) (node (node (node (lf 7305658333200028598407) (lf 720654013691068430) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362543145) (lf 7674692299359418548256) (lf 4362543145) (lf 4362543145)) (lf 7852564517) (lf 3424565)) (node (node (lf 87971199107208) (lf 936838890433151012) (lf 87971199107208) (lf 87971199107208)) (node (lf 96718788228421268288241696) (lf 9445804936808404729936) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 9372022478413690945710) (lf 3309935)) (node (node (lf 1335331) (lf 9445426594857286320136) (lf 1335331) (lf 1335331)) (lf 1695943) (lf 8389615707) (lf 138550948364346)) (node (node (lf 131403519221927) (lf 9445525677347623534606) (lf 131403519221927) (lf 131403519221927)) (lf 16846135515) (lf 3195139) (lf 7822284270745919422504))) (node (node (node (lf 1215997190170861574) (lf 806232304564568090) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8254890043) (lf 8117360116132747804708) (lf 8254890043) (lf 8254890043)) (lf 15503777959) (lf 3350935)) (node (node (lf 1810587) (lf 891816092325429308) (lf 1810587) (lf 1810587)) (lf 680003) (lf 17248952529) (lf 3219847)) (node (node (lf 12148088997) (lf 6936768480020026228744) (lf 12148088997) (lf 12148088997)) (lf 123159329751240) (lf 8658067517) (lf 138554572243056)) (node (node (lf 11216124835161333678120) (lf 6051252716781923729434) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 15101305051) (lf 3244303) (lf 9150666023434607001652)))) (node (node (node (node (lf 286739) (lf 693629112828510216) (lf 286739) (lf 286739)) (node (lf 4094107701) (lf 7674692296060883664922) (lf 4094107701) (lf 4094107701)) (lf 70925010313297) (lf 3244321)) (node (node (lf 1243022086067339268) (lf 806241101060374560) (lf 1243022086067339268) (lf 1243022086067339268)) (node (lf 2072765) (lf 7674737344151785357360) (lf 2072765) (lf 2072765)) (lf 16040943843) (lf 3342673)) (node (node (lf 105014166282383) (lf 1112519963132674118) (lf 105014166282383) (lf 105014166282383)) (lf 1035945575865442438) (lf 8389566565) (lf 131951596797976)) (node (node (lf 11342766245) (lf 9445804897225986129928) (lf 11342766245) (lf 11342766245)) (lf 1761367) (lf 70927023841401) (lf 8855274908481676066840))) (node (node (node (lf 1543626759) (lf 936847137911209992) (lf 1543626759) (lf 1543626759)) (node (lf 1466535) (lf 7305649331493499338784) (lf 1466535) (lf 1466535)) (lf 1153045214430625952) (lf 3260715)) (node (node (lf 10671546503) (lf 990879886938439712) (lf 10671546503) (lf 10671546503)) (node (lf 12819226783) (lf 9445669817824467091516) (lf 12819226783) (lf 12819226783)) (lf 140203907735759) (lf 3457381)) (node (node (lf 10625756967207516225560) (lf 7674485120582419595272) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 15705260238) (lf 974935) (lf 105565196386356)) (node (node (lf 1548453) (lf 6493992582353198022670) (lf 1548453) (lf 1548453)) (lf 1549291054145634328) (lf 141304224686305) (lf 7084333443002902364200))) (node (node (node (lf 1188972292462395396) (lf 792711603165724686) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12953526453) (lf 7674737335355692335136) (lf 12953526453) (lf 12953526453)) (lf 15369789605) (lf 3424567)) (node (node (lf 1269787) (lf 1153019921904435236) (lf 1269787) (lf 1269787)) (lf 106115557171377) (lf 7584210993) (lf 3424627)) (node (node (lf 15235063971) (lf 7305631303900850290696) (lf 15235063971) (lf 15235063971)) (lf 1695887) (lf 8255135803) (lf 123158187999296)) (node (node (lf 131403384938639) (lf 8781496933888400261134) (lf 131403384938639) (lf 131403384938639)) (lf 14698569883) (lf 3318163) (lf 9371810772940340330536))) (node (node (node (lf 9961593105864873598982) (lf 1112479278249050138) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 855787295844221082) (lf 7674692301558441803812) (lf 855787295844221082) (lf 855787295844221082)) (lf 15504023753) (lf 3162439)) (node (node (lf 14832607393) (lf 936852084572684348) (lf 14832607393) (lf 14832607393)) (lf 1736904) (lf 1153054011731607728) (lf 3383707)) (node (node (lf 6912548903) (lf 8781442887394336833544) (lf 6912548903) (lf 6912548903)) (lf 6107619411) (lf 114852675792889672658288700) (lf 6420178589958019465240)) (node (node (lf 11879702697) (lf 7674566195271317061658) (lf 11879702697) (lf 11879702697)) (lf 16980386013) (lf 3178773) (lf 9298167921729048674362)))) (node (node (node (node (lf 1204359) (lf 1112477078017802248) (lf 1204359) (lf 1204359)) (node (lf 134702591025317) (lf 7674737332057157451802) (lf 134702591025317) (lf 134702591025317)) (lf 6510223393) (lf 3178789)) (node (node (lf 1243039680132431876) (lf 846764698862321696) (lf 1243039680132431876) (lf 1243039680132431876)) (node (lf 8523358271) (lf 8117504237917893689392) (lf 8523358271) (lf 8523358271)) (lf 24428544100) (lf 3227993)) (node (node (lf 10671579279) (lf 1071971072536854608) (lf 10671579279) (lf 10671579279)) (lf 114912455614601) (lf 7852433461) (lf 102265185058846)) (node (node (lf 101716168319113) (lf 6936669404126758780942) (lf 101716168319113) (lf 101716168319113)) (lf 14430134471) (lf 70927023808577) (lf 9298023787849274884120))) (node (node (node (lf 10134560903) (lf 990866692798906376) (lf 10134560903) (lf 10134560903)) (node (lf 2023615) (lf 9445471644047699640352) (lf 2023615) (lf 2023615)) (lf 15504023779) (lf 3457327)) (node (node (lf 1677910025) (lf 1153009474127421472) (lf 1677910025) (lf 1677910025)) (node (lf 35738356260913) (lf 8117504250012521594950) (lf 35738356260913) (lf 35738356260913)) (lf 140203773485231) (lf 3195245)) (node (node (lf 10805829785) (lf 5903651732698609958920) (lf 10805829785) (lf 10805829785)) (lf 5436465167) (lf 2023639) (lf 138550545711156)) (node (node (lf 3288719375) (lf 8117306060842591354894) (lf 3288719375) (lf 3288719375)) (lf 6241869907) (lf 141303419248833) (lf 8264952085320225423400))) (node (node (node (lf 92369178402950) (lf 891811142040076302) (lf 92369178402950) (lf 92369178402950)) (node (lf 12953526441) (lf 8117504229121800667168) (lf 12953526441) (lf 12953526441)) (lf 1892455) (lf 3506491)) (node (node (lf 1270064574955216914) (lf 891811144321777712) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 141300197695649) (lf 8657969201) (lf 3252619)) (node (node (lf 29139809902597) (lf 9445453616455050592264) (lf 29139809902597) (lf 29139809902597)) (lf 184724396580942) (lf 17114816747) (lf 139650862661696)) (node (node (lf 1071953480082833550) (lf 8781541969884674048014) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 68725718605909) (lf 3178761) (lf 9297969756748374245422))) (node (node (node (lf 113261375897743) (lf 1112492472388780058) (lf 113261375897743) (lf 113261375897743)) (node (lf 1548349) (lf 7674737337554715590692) (lf 1548349) (lf 1548349)) (lf 16712081637) (lf 3342663)) (node (node (lf 18144022454295) (lf 1112510066856788028) (lf 18144022454295) (lf 18144022454295)) (lf 1630279) (lf 2056437) (lf 12482797626)) (node (node (lf 15503532199) (lf 8117414143935113560072) (lf 15503532199) (lf 15503532199)) (lf 14698586323) (lf 1139548161054572732) (lf 9150341748868272947224)) (node (node (lf 16174686377) (lf 6936714446720102334490) (lf 16174686377) (lf 16174686377)) (lf 15101255839) (lf 3293461) (lf 9298167925027583557696)))) (node (node (node (node (lf 73733) (lf 806241099449761800) (lf 73733) (lf 73733)) (node (lf 1098981675319574692) (lf 8117504225823265783834) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 17248821469) (lf 3309861)) (node (node (lf 5838675991) (lf 891800695136108576) (lf 5838675991) (lf 5838675991)) (node (lf 4228243487) (lf 9445723854422925869104) (lf 4228243487) (lf 4228243487)) (lf 1957999) (lf 3195229)) (node (node (lf 7010483411371519295630) (lf 1071977669606621276) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 14027399305) (lf 16980549861) (lf 102265856147496)) (node (node (lf 11879653513) (lf 6051252710184853962766) (lf 11879653513) (lf 11879653513)) (lf 6510272597) (lf 70926889525313) (lf 1117002668952191000))) (node (node (node (lf 11208351879) (lf 1153019920025387016) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361316282518) (lf 8117360113933724549152) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15772442787) (lf 3309873)) (node (node (lf 2214797321) (lf 891811143516471332) (lf 2214797321) (lf 2214797321)) (node (lf 70922862567457) (lf 9445723866517553774662) (lf 70922862567457) (lf 70922862567457)) (lf 9372026984762366017742) (lf 3342701)) (node (node (lf 12953329817) (lf 7305604282303086018568) (lf 12953329817) (lf 12953329817)) (lf 14027448519) (lf 17249018041) (lf 123157785346106)) (node (node (lf 7449468943) (lf 7305703364793423233038) (lf 7449468943) (lf 7449468943)) (lf 8255135771) (lf 9482770506746634698944) (lf 8264979106917989695528))) (node (node (node (lf 1171471) (lf 990890333842407438) (lf 1171471) (lf 1171471)) (node (lf 16711622809) (lf 9445723845626832846880) (lf 16711622809) (lf 16711622809)) (lf 13208400238163494748198) (lf 3244349)) (node (node (lf 12550660251) (lf 990890336124108848) (lf 12550660251) (lf 12550660251)) (lf 9445602264933595480224) (lf 16175194289) (lf 3449251)) (node (node (lf 10773348927598900822020) (lf 7674584199774221926408) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 184725470445649) (lf 16846119099) (lf 16913072252)) (node (node (lf 35737416622121) (lf 9445669792535699652622) (lf 35737416622121) (lf 35737416622121)) (lf 1567320846489067610) (lf 3293449) (lf 8855274923874838855732))) (node (node (node (lf 221203) (lf 936833392875012122) (lf 221203) (lf 221203)) (node (lf 68723839311925) (lf 8781587017975575740452) (lf 68723839311925) (lf 68723839311925)) (lf 15369576617) (lf 3260747)) (node (node (lf 34636831121423) (lf 1153024867290767420) (lf 34636831121423) (lf 34636831121423)) (lf 12027736546106338197510) (lf 2023635) (lf 92369177608216)) (node (node (lf 1384489) (lf 8117459179931387346952) (lf 1384489) (lf 1384489)) (lf 981902380739747986) (lf 14093889002893308969022) (lf 8264952076524132401176)) (node (node (lf 483379) (lf 8781388854094412939290) (lf 483379) (lf 483379)) (lf 1144037465285902494) (lf 3244315) (lf 1080981571735781462))))))
set_option maxRecDepth 524288 in
private def p23705 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12a5cfc1b703d52d6e5af8b5b09311976373865c973b1f0c13c87ba9737096416d4b9984ca2d7c14186290dca196a5adcaf70d692cc65ad8b3106462e5e0768aa5172b126435d86c50d462e4a5adcb31022211845988331169203b40398077004a06cc5ad849906461adc35d86e70d8a18ec35181eb057a2e54203842d07be2afa5cac6b70dce18ec0f582b5028a02d419186b70d761b9c36285d90d462e444bf8b93870a0f825c8c01f00992d6e19880ed16920c8c5ad897d156e126415a86b50d721aec37286d70d8a17ec2f986a307be101c0a280e3016a285c03f801f01b609e40474b8f89ba0daa5c6ca1b09c228725a0c1eb0c761b9c5a04b8b86620c8c270836b080e10a41ef8a5096fb06cc0d24b3196620cc424c86b50dca18a45be8a0d022e0f340398077002e06cc0708263034d2df659884990d6e1b9c31d86b50dca17ec2308aa3148a0cc41918b3315520b0c0f581b300ee03d45854b3386622e22598cb8b01ea047408b8b3105762ccc5be8b6989321adc373860d16d12cce15d81dd1602099439c87450e8e16c416f4b31971603d4191849916622cca5c5cb8b05762d6e198849916b61ada5c5c4610662293c24c86b700ee1b9c0d9863b03d60af452a8b8989ce108c1b54b878d760a0c5a7c6c50cc1244e132828288c30cdc2308b4f1392126435a86e50bf60cdc48989a5066e042c4cc80f51709244e15d86b70dce183407a8912969f11840888b4e970b0c8c5974b4f88c203d45a78117141a2e0e24c86b50dca2e062fd8b7f86462c2a5bac03500e92d963628610969f2d9423080f5169e2dd25bec331127e126401a86b700ea1b9c0d9863b03d52dee0d98b6103d62de63148b778dca18e2598cb310d692dd623083310932253c59986b5006a1b943148b6100e92dce373869e96cb118424c80f50d6a1adc37286e70c1a2d9415d8b69817204aa5b2c5fb01ea0c8c5978b32969f126415d86b70dce1834489c4170261118619b833506620c8c5a7846113ae27645a9849913aa1aec36286a308120f7a230c335169e0cc42308aa9154e23a45a1849916a61aec55286c50d462d94522842712252d961918b6888c30cd45a7833116ca2d242308981105a260c213858312271004487c329079201cc3b2c03d073911865b2890f066a2d3c07683311582244c27b84990d6e01dc3b386e7036612b4258863b0eca1db40f581e902de118414b857f0d671acc36f86f2921f0cd45b28331084e01cc03b803f007a06cc487858308022dc619483c916df14dc1ce4b6d84ca1d1a487c323121e24341668499028a1ad435b86b9016a038c37286e70dae286c2fd863b0be601fc00f808f03d609e406d4b6596ca126435b86e70d0e2dae20b835e96c707ac0d98b6296d310441ef4b678d762bd41ef4b65866a2d3c1988a550932294c2c186b50d6e1b9437386290d0e2d94200840706bd2d96198833514a6160c19683cd13da2d845b1c4db09852d860d98b5f84ca069a5aec3c308012d6e373863b16b307ac0d9807696af26044c18b538786160c5a94b5587862d4e20f84008837106c1af4b5188a60bc25a7c4990d6e1b9c3438b4a969b106c3a74b4b882a0d7a5a4c03500e52d1e333868f06bd2d161f7875496872aa42c18aa696831adc24c4b3f86be07b459ec63f0d192cee29b853308092ce629b853307f52cde1328a4a966b08340b54b338222045c4f646018d8a1802598c6e50bf62cbe13280d8965b160c2004b2b80760c541854b29822201ca593c49905af0ffc35242cd859a0b5c11f4b258416082400e4b2388ca0c4c185463f8d5218fa590c11107f92c7e34786a706ae0c8c1ee4b1d80b6016412e80c896370434087823e8d7b05bc22e440388220d7a1ffc6a90d790ca6201832907fd2c66195832d07f912be25784a9065d2c5e1028253043905a60b481b084df081c1374b1589c20daa2f1c04d0bc61b942eb46838d060c9a137c2ab04dd15062988540960b1b5c2ed46ed960a1bb2589c5e516231b9c35b426d83fe09b2587c22b044e047a586c6ef0dd92c2e03f80d6816302c4584c37507392c1e33986d70bcd191e36f86468ca71bbc32944c18562130257ec22315fa181a582c6ef0db1189636586248dbb19ac36f86dc843f081410f45518aa215ca581c6450db51a4e373860c8c8b1bac32245d58baa192c111421b840a086a2bcc6ef0d2507662a8858a83af075c11981d88aeb1b142fa4219840a086227bc57909ee15d2580c20704dd2b76290857685c7088c56e8668819b13dc280838c818f033411580c685bf0b8c11382de95ff0b54165823e8c6b070c111863515fb1b7c3274afb84ae09740a246378d9618da57cc425080505de039807500b6016405882af04ba05da57bc6e50c51174e2e9867695eb1b1435145cf8b9e18c230fc6a90c3d2bce1e4850a95e31b9c3154aef837601aa576c06b15a72b4c3154aeb879a0cba574c34309ba0da2573c1b903492b9600c8ae3833e016a570c6eb0d9919be372866e95bf133c24b4add8dde192a56dc03300d52b661a1836895af1b942f140c1818208fa56ac6e50bf52b4e37385e48c371b5c30d4511868a01d21ecc3d90a2215ba568c34d098905de29a8177047d09ce156855b04e52b3e1a88078959b096409f80c8959705f42344191833a064411f445d886211720b1c1630039) (q (ReplayFast.packedGroup 6 0x1e5603b84b7065d12be1e18331095e0aec29c84990d6a1adc37286e70bf6183431d8b5901ea045c1998b328b470ce41998b7f144114e619c8333066215842b3891d158e246c5e044af83ba0b7c19c83330662296c52c8567057a126435b86bb0dce1b1431d86f50cc212bc08b891313dd12be1e184010af6168c29c83c3080207b40bf832f095e12cc3fd84870a3e154212dc13306720cec199833104b6126435a86e50bf61e544ee8b5301ea2dfc5bbc0e713351e5624c86b70dce18ec30686b50dca17ec19c8333066210b43ca8b5301ea045c599c2bb066207ac0d98b7502562dfc05c89408f2b0aec19881eb03662dd44c3807701ea045c5a38a20885b0ce4199833114b22d4c07a8117170a27ba12dc13306720cec19983310ac2096c2b0842d026511862218496885b0ce4199833107862eec1f98a5901ce0aec51083c306720ccc198842d130e2d1c07a80b387160e24059442d86622d243ca8b7484b721744ee83c3173d08ae2c1825a82671184115813316662ddc2168aa4979f1b142ee442d8aca2aa42168bc696ef03b4599442b88560f0c5bb83f2966704cc1158461179e2a942b28b3315512f5e2038bd5870a0f725e7c22b0266239c47484610ac20cc45e789c9067a2a9c20e83c317812f4e0528b1c8e971d441b1874a979f08ac2308561179e04ca5e8c0bf172d2f3e5228331083a0f0c1f980e706ce28343b2807f01ea2dfc2fd86e50bde0e0418d8973179b02ec00f8090979302ec09a490f883a2f1a099c22b08c22a8c0998aa50aca2aa44878407084e2f245224b4396e61a1a487c22b15460cd42308133154a15945a18aa9066e272455388e906622f34088890f17652f365528a4508222f265a686e70d0e100a5a6c3230d6e1a7c24b83dd1697110c1c082f48b731adc373868684b716fc2dc825b05b604740e88401065a130a255c1b303d504ce1158aa3066e272419a8aa708c215840ee8331078603b45228b4d080e107c55482df05861d4419784af09562dd44b98b4b017e1a1c344868f0dce1b5c33386b70d2e185424b8133088603d417a840507020e3c1d74b4d948a07745dd8aa905be0b0c5a64bbb96a6046c5c04b1588462c5255fc31906d108ae115846117762f242b6856708462afa5e5c0910bb217c637385f080ab0aec05f8054979311845dd85670ada2afc1158bc786622f16273836a80ab007c02a81ed0bb61b5c31e4bc387160e245bd4bc187e60e2c5dfc389176d02c629b80b081672cec1fe839d015a02ca21fc4dd06c902ce59d83fd08020e742c082310166142c197843f003917ce36b85f2977b01fc06d477b8ef61e1e13e878697770cc4115841d17730c641b34bb582ea07525d7c0bd172f007c02a4b7787861074088876596760ff403983750ec917d600b80e104e3081c138422b88c215841158bb10ace17d25a3c0b916fe04ac50ec5fb12171b94305479581ea2dda2facabb0786107c1f985f5083e0f0c482833113a60cf455c8b530b062e5a2facabb083e0f0c0768a4f0576039c50b83f307020cc42fa879501ea2dfc2fd86e50c72182c0f5812b036602e45ba897c8f2b039c50b807f01da293c5a4897d0172007c04885f30dae18f459845f59576039c076833115722d4c07a811b143908ae2308331066e0cd42fa8baf0456159c2b0811100ee01cc01f803d0ada0444484890b157a2afc16681d1084e160c2de814504be08fa115c4610bea08ac07a856d14a2105c5a3422b88c20cdc2fa8baf0ace0cc45a4856d157e25fc52882bb066a2af42c181dd06622ed4200832907922944485839d082e02fc115823501520b6c3ca45f581da17d25d6c03500b52d1e5d68b470c292ed620380bf06be04d45d2c68f16af199c30a45f5866a0cdc230856106620f0c2fa885913ae159c5d245f5866a11842b085f501ea045c08d8567143b0cc45ab8b8114aa287415d8bb4976f2dec1974bb596fe17ec37286390c1607b4095817f016a02e4560898297030f0c20f858307e60fec584c53716112dee248848f0a152dde0d981eb16ee2e025abca5314360aec5bf85fb0dca18e430581ed025605fc05a80b913022b0601a80568beb11842b08567066217d45a98a550576039c1988a1d16f601da2fac331066a2d245ab83c31582294c20f82bb07e6039c1c08a1b017201fc00f80910be617d436b86c50c7a17740f581b300f200940264bb382222cb25d8c56d156d2ebe2b689d4975b0aec0984bab859a08fc29f85c2975309ec0d34ba7849e0b6a5d2c9d9083e2e7e5a9858307e62e5e05883fa96c31aa43188b60966306e40f54461864611845988b9714892cc62308b31154a0c8c5a0c4990d761b143518b9e9663118459889c916821b9435a8498971b01fc0474b418bf62d022a8c3c316a615442004b4181ce283407c8b7e88c32d042308331084a0dac5a0846116622e940718499067a1adc373863b036e07ac15e8b5b17192e9619184990d761b1435180ed17262752230cb4108c20c8c24c86bb0d8a1a8c0768b93156d2cb62138b2c8b1316242004ba386360d9a5c5c5bf080217042aa85198a3215da5a0cb8b05762cc45a084990d761b1433086a3050606dc19182651332039c4ea8b9f881a0f7a5a0c2bb16812e2e5988461149e269424c833d0d6e1aec52986e70d8a18ec3518b8b14aa0af45cf4ba18172) (ReplayFast.packedGroup 6 0x1bbe198841d06d60f0c2b083f305760d9c18d838107860cc441d883d128a031c5bf807f01760e242fd839d0dca0fec2f785ab04e61e1c04946cd85762da415d8567121e2d1c51445a7867227c45bf85fb0dca1ad424c856709ce29822d2c05502660ce419d83230b4a169c4d586b393c215b45a045a786720cc403b81b30646169c20384230d9a126435b86bb0dce1b1431d86a307be1acc52e46cd8ace15b456445a786620dac2d384990d761b1435186b70dce18ec19186b314ba0f7c273840b14c11ace15d81ea8b4f159c2b684e71591169602a813306720cec19883c3083a10040ec89ab0576169c24c86b70dce1bd42d2464b974624ca2d2c339067615ec5e389e5083216922d3c33103b20f0c20e8339067615842b383f313ca02ce1e180b283b30f0c59d841d08020dac03b876505620fcc0b4c5a703b10156099833302d20cc402a833b13960ce4556832301da2aac2bf8aaf0aca126435d86c50d46102c1ef457f82220ada0b4c13306760ccc0b48055064603b44ed856d172905a602a811102660ccc02a83390c9605a42bf4661973221f22bfc133066601541988077036603b40f5863b0dce1adc24c84ad8ace15b415b8ac482d30154198807301c601dc0e88133066600f401f833902d10ade039803d084e160c5b88bb282d30adc15e8b01036607740b48499057a0ad435a86e50c522d7c43e8881144608fc213858309b614fc2e0416984f609fc3a2872d036212c4256816702d21d243a1871f0e8214ac2bf816f0d661172325c33101c601dc0d980ed158628842b68b5a8c83199c3204643884e160c26d85be8bb70dd4285453d834a077e002804c80ab04cc19980550676272c0ef81170a7a03ca2dac4db0c8514f602a813306660cec4e581df022e283c07a853d0ac22e0a29ec1330666015419d89cb03be045c507811b023a03d45238339155a23c447681dd06622e0455782c316fe17ec30186e50d521ad4318849708862d1c4ba803516ea06cc0e781b1047e065c0d28057028e094c0b541df82660ccc02a8a4706722ab419883230b6a2aac0ef83cd0a7a126435d86c50d460f7c20384130802160c557453d8a7a0ccc198833b13962d244ba85650bb62aba29ec33303be0f34198833b13962d244ba802d148e0ce45568323056a0b0c16082b9155e160c2008407017e01dc29e860996ce126229ec5610ad22ab40d981cf03a218245568aaf0b0623c4476853d0136136c11f86438a7e16ea0efc333148e0cc419c8aad0646077c24c86b70d761b9c362863b0d460f7c2038413155e160c200832d0c86049c5b1464386660ce43258aac83bf0ccc52383310676272c5a489750aca2abc0ef85db80ee0ce41998aad005a291c19d89cb036607440f5863b0c7a1b9c36b86b70c56176c24b81a5088600140a3814914de2e840ee817f02d6136c5d3875083bf0ccc50783310676272c5a48975005a190c0ef86610dce176405f80528cc310345a646438666159455785690ac20cc419d89cb169225d40168339155a190c325c4db0e35190e15c82c1056a048c07b853d0c1307a431d863d0dce1b5c31585db0c12069229ecaad155e160c47588ef03060614111864b0c9e136c37786df0b76190c379853d042a15fc3f58b170f4d1826002804a8b6b0ccc198833b13962d244ba802d148e0ce455683c316a62abc1618913080e2dda257c6cd09e512ae229816a894f099412dc3231239021e5cf80da80ab096c099833b06660c8c25382bb00aa03d404389db0ada126435b86bb0dce1b1430686610d460a1425783e0810f015408b80f505760ccc19180870956126435b86bb0dce1b1430686610d460a0c30485b507c12cce13289408b6b0aec14284af811a04aa255c2bb03ba0cc419185610ace15b45628a1f0c1203642fd86e50c16136c11584070261021e19c8333158615b424c86b50dca17ec2d1405585760ce419d833306620c8c02a89db13ba15b424c86bb0d8a1984351828307be101c20989df0b0610041e6808680ab0aec19c833301e60f34599805509321adc35d86e70d8a18ec330828304c6038400b84ab159d0156199833906622d2407983cd16660aec19085670ada12bc5628985080e160c0168405017e01541c7813502fe183430a86e70cce136c35b86770ea2125c18085b50886115c2434b3385760cc4561856d09321adc35d86e70d8a18ec33081eb0506242e0d9826300f21fe600b80e0895f0ccc2b68567158a158425747f584ca288a304c265143d12be0ee833109b608aa253c25b02660ccc52b856d09321aec36286a302660ccc12d8a5707ef0c8c5c942f98d56182212dc133170a2eec15d833b0666096c4ef856709321aec36286611665021e132899a8107021c041839c84b704cc12d8b8503ba0b7c5dd82bb07860ce41998331095e2d6407a811707ee101c199833107de242c2b387fb0fea0cbc17c84a70ff1242e4858a2296b3077416f8b490576031c5ac898917b302fc3834bbb8666296c2b382bd09321aec362866117220a0a5cfc00f03512e4613280e713dd2e1620f825a92172dfc05d85fb121604ba5bbc0bf026a184436285dd17212d662b38b44895f2b1c277856707de1fea12dc13306760ccc12d84af134e277c15d856709321aec362866106660cec599c28304ca2dda48ec28301b22b5432d49138802))) (q (ReplayFast.packedGroup 6 0xce438f813309ee12b403b81d101c62c043a384d70fe904ce0418111016610843c340b38662020c0888073007a00fc03b80b301da0adc21380d909920cc40998339122e246416681e3171508ae1e5851883c7109c16681450b0a160411f8bab15f6097c2bb84f90a3e2b2c24340b38106036419883330afe04ca041c0d9010605a419983f70576077416f81e3016608ac1fb81dd05be039c15d83c306622d1420080f50e8502ce19983390e3e0fdc15d81dd05be02cc115c4f70ea902ce1fb82bb066202cc07a81170e85078e06c808302d20ccc19c871f07ee077416f83310ada18541e181e30456045c03b8073080a2cec0e8803d073a14042fa422b86620ccc19c871f0ada18541e182bb0eae0cbc2c8849112361fd413a873883c70ccc2b6861507860ce438f833101660fe429c40b387861e52041c0b30dde020a0cbc2d70935020e19880d9032e160c31880b303b2101c1988b490992020c15d81e3060217ea0f1cbb1156e1e9c4be408386622d2452787fb010507662c18401079a03ca0cbc6310166036409983391586296415d856d0d66065a0d0c1a1047d065e561856d14b20aec1988b490fd502ce31880b306622d4c07a81dd01b2132420f822b0ac2045c2c181d9023a078c2e983c307f614dc08d81b1085a00d45ba81b3039e198411f819700ae096412f85c0885b1bd44a0802d0172007c3f9812a83c7078c15d8b91085a129e0d3842b8b9e180a059c1d90c620ce452c82bb085603d408b8a21094e0ce42158117144203d452c82bb0662158405985a3130e180c5b08b74907b084404b4651844619b4328442b883e0f0c0ee833100ee01cc01f842a83b318c420f80d909920774198813316a608ac07a81170ac20762318c4d901b114662df85190b81185626b8ac48ba7129c4f740838ba60ccc2fd80828bfb1b9c2fe45fb864618541ef85fb0d3d18561998985107a02fc0f08135172e18465e7861081070cc419188a914ae0f7c35286a90cc60a0c131826513de0f3407080830809174e199832303ca078c15d8a5712a20f7c01686a50d461aa436286310bba1adc027430186661fec15d830103662202180c33306620c8403c84c3098a00941968457080a0e3c2b68985017e04d418085d30c2922062b6883d8666261401680bf0a7b04d430686110dce1b1431585dd0a791fee2b68a568fe718445e7804c8fd7261c3d3c323081a1e9a349c6930d3d1236246848b086e11a23d3c3df0d3e02fc373860d02691e1e06c816906660ce438f833107862cec26b891b17821544290851f05e91d0e26b8a230fea096a38fc4d7158d1bd615d825b168e2cca359c0f5022e129c51040b386720ccc20f83c306620fcc0738a21168e03d405945fb8dce18345e443f789ae296a0ecca4f142e0aec253416989ae136455d4133899e136455c40d9866204cc19d833900aa03640b489cf03b2273458a89d10aca126435d86c50d460fda0ecc133067603640b483390e3e273a0b4c0d900aa04cc198816903b217ec212811106d601dc03986b3096200f437a45fb80aa04cc06c81690bf613740ec460991e623dc11f45fb8662076458a84f706620da41b5840703ba0b7c2fd860906361d0a304c33106d6101c2fd80490c111d0e4bd874312ed182605f80c70e1d17ee191860883b30cc436683310672076455881dd149617ec21182df156a13dc3a8c2c30aca1d522fdca4b03ba139c16f8ab5081a0b0c3a741d9956207741b584250846292c16f8ab509ee1d0a0b4c055066210741b584dd00aa0cc420e836702d2036409983391496076407a811714262dfc2fd86e50bae1d2c18d89788e9700b43a4c01f0b491d0e16185650ff518265248609149a1594524471f8662015420e8b8e84e7081c139471b8ada126237ac3c916de2be206cc05501b20cc4366c425177118a61c280908857100415881d482d3044403b8425078610ac1b5840116761acc15881688b4b02fc02640d980aa04cc19d81dd0e36036437a840708460b7c27b85a505760cec2d386cc8b4b1d044d440d98e36015406c81dd06622c5416f86290e3e16923a0c3230ada18222d2c331162a13dc0ee82df0b491c7e15d874a8b4b101c19185a509321aec36286a307be297c15e86cc8c530cc40ee805501b21c6c38f8629162a13dc16f8117023a0aec1988b1516021d042b387548e830aec3a0856d0ea91d0615d8a2704ca1ce238fc71f06d518a602a80d906621c6c58a84f70c520af419881dd162a0b7c2d287548e3f01dc359807309620f2401e8b6f065118a6198836b162a0c8c52f856d09321ad437285fb0c521c7c07a8117165e27ca38fc33100ee1acc0d983cd16be27ca38dc055083a1bd606c805506622e3a359c077096210022d3c5670ada278a2d2c5670ada297a06cc1330b4a169c19d83390646036435986ef822e03ca366c7fb06c61fca35bc0050349192e132894481b303d419189ab14ba045c2b689f109321ad437285fb166e03622d3c5a501ea0154099833906760cc420e85a713560aec3258b4701ce26722d3c055083a0cc409985a506d6046c08b811d01ea0ce40ee85a705761b3437784990d6a1adc37286e70bf618ec37a803516ea06cc0f3817f00ae032411481d48deb2dfc4a246ef82660ce402a85a501ea045c20e833106d60d9c2d386cd0236159c377831f131d) (q (ReplayFast.packedGroup 6 0x8c0b08b4b012d178601d801c80c3018454486df12ea1fcc0718a0f077609a40db85e10ce20d34372801305ca06945518af7062a110435a846105e11b963f98a0f077609a434185cd0c661ad434e81a517ae051c36a8aaf0b060ca4372832d0b111b961c7834d065e0f2417e8aa300760e6c044801c8dab159426b849880c3038c507807f0fe60eec13481ab14de008c0a486d50b921a0c302863301ae01840d246df81c6283c3f983bb004e1b7c3658a888dbf007c01380e3141e01fc3f983bb04d206ac53785c90dab0f4c36f822b09ee1be2115c4e30b120b64213858304551b2e0db85e10bca01aa2f0caf1036e1b2c2e945c982921724341426b836e2bb42ad4269955a17842678a8904d2272c0768aab01c6283c1dd807f04d517ee2e686b48bc309a44e586a315460b940768aab155a038c50783bb00fe173434e8bd713961a8c55182e50d0618cc2e986c30ce209ac54481b915ce1294005857b0daa0bf2135c6a315460b940d58a6f0046052434186330b92069401281b300e109a6556826b04d110d62fd81a486e7173434e83dc84d7133c54484cb155e0b640718a0f00fe1fcc1dd81ab14de008c0df8149034a18b431785cf0be62bd42e88bd705ca051455180b5062602441c082ee84d32ab4134826b03610ba62fc86be84d723bc4758aad0fe609a454480e3141e0ba44ba826b05ca2a8c18a8b5084d701fc1dd81bb11d623bc2e986830b9a178436186050c661ad434e84a3094a1b945738499092e2f5c2bd826b053a10d42b2856908860ca417f82f5071e1bc41c08373095d0ba603f83bb03761fac2f285eb162217f42e9863f0852126437280d705d20b9c0f581e9094a158c2b4829d0202091c0c182b684d31fcc0718a0f077606ac5378023037e052413481a5001a17ee319868284d301fc47588ef035629bc0df8149034a18b43178af715e2168c30086b50d860ba417386e509321294134826b0aca15a417f85fb0de51fce0768aaa8fd7009c57747a783662b42220c4c909ae2abc2c1858908ca0cb425f414f829e11023cac4af0d611e1e01d866c8ecb14045b74743837e069238fc34f00ed019e0db80668dbf159436f86ee88ab0b6427181fa889f113c22a850a8deb0f342c446ef8ac2159455782d909c6160c2df46e795aa0eec37380d68dd7088c37946e995aa0eec06d86e780221732372c3bb177919d610a84a3085219d236fc427155d1b5e013804c8dab0e3c19446d3839a01d2368c19103f51b3e08889ca8d97004c0d246c7804e01a2231c1cd00ed11361a483088883113423184408d8b07341a880768d8306fc03540798696010403c455b836e069a156c55b055a09c235ec34d068e2ab455186b38376162a357c00900d11ab60dd84a48d57010433646a980660bf2351c34b008201ca34fc111069e2d2234dc1b700d6002c0d24699836e162a34bc0270d2306dc0354681866201dc03981cd00822ab419c8aa28cff0d3c3b24551869a15420bbc03502ed19f619983588cf70d3458a4589869a2cb22bec34d0b1114ee29686bc88bb14b422e445f8a5a117a1cac52f072914a6294853a85ff14ac2be42fb85ca0bea10ac2e505fd07f60fe821485fb0b9417e466d86922c8a333c34d16a5196633686588c4f19b431345fb8dbe17ea111c6df0445172633385c88ccb199c33246338cce18ca310c6670c41181633386048bf3199c2fc45ed8cce17b22e9c6e70ba5171e37385c68c331b9c30c43c18d560f0233cc6cb0d5d12be37584ae8ce71bac37446638dd61ab2330c6a90cc5193e362869886e71b5c1b945a38dae168a326c6d70d2d18c636b86728b9b1b942e645918dca1642315c6e50d8113ce36a84f28c2b1b4c27945fb8d9e13ca2fac6d109e50f0634d83c086e71a441b943278cfe0c9a2f0c67d064d174e33d83268ba31a0419345cd8cf20c9a111c64f0445172e3268222802b172c00a45c78b8e00522e4c5d1002917162e680148b47172400a45918b8a00522c5c33b15b509d610382748b0314cc2c540898416022210ec205043911a629a846882a308240a841e386a2078a2bfc345169114f6020834b165114e601d831515c5147e1c583c788aa0bd2099c3c7026512b6221842d863a0bc20e2c1c5047d10a635486c687ef112c228850a878b0d3c1e18421164105560288155011d0e7616481cb03f50b0600f82c0870702f4347804d0603199c2f042c1817a01320f2c19f00b9076628f857281b310a41b5409b817e103409a4083805a1692029c0d90662020c3188aa30672135c5568aaf0afe020c31880d909ae2abc476833115460ce455681e311e2014c08e811b047e14fc08b8a0f01ea291c26480f315460ce45568583083e026c2e0897504b2095c56040538672291c1988aad03c6135c557858311d623bc47888ed00ee01cc5a98b4903a2009401e8aab03b225d411f84070a7e07942b085630ad2014a0f2c7a706722ab42c184c906460ad40f285c1080e0f7c35180bf0d8a17745cb409b95460ce45568583083e170415a8b4680a702fc0d981cf03a214f405f8323056a079416082b90b6a014c11f85d901361b9c315869f034a0f740a5814d07060ade11184f315c219320ccc199047d078e01f81cf00e905a628f85768227044c11f4133878a142a059c00b0095020e06c83310106044405981690666) (ReplayFast.packedGroup 6 0x12ce18980fe820f03fc0038a4712ea02e400f806d155623b447889cb004e0d1c0838a0f079a0cbc18982f105de148c3148b7b06ea0c1c20684b3080a03d42d28611025918a64e5806d155625d407f8313020e283c21cc3cd05e20bbc1a3832f087204be0668492820f001c52380b900fe103448940ff92ea04bc08380fe8733045c1e6807300ee0cbc00b81c907320382083c05f154600b40038a470172007c0368aab11d623bc2d285d90bae17742f8866f16ca193c3148aad06720bf410a845b070a103404d83b3072602440968295049601fc57e81068c53001c523801f154600b42d2806d155618a408b84631512175c33785d916222a8c1e680530daa0bf4557838f0b061012314c007148e007c2d285d90be202e40368aab141e01fc31440ff80da25d4551812f1396001c5238aab005a0cec0bb8a0f0172007c47588ef0b4a17642eb85dd0be22dcc56b866f16ca193c03586c705fa085407a80fd01fe0e3c0b983cd07fa101420381350dce2ab422c838507220ecc04c83dd0a1a092c1dc82b68dcf001c3f5412f869e04ba35ecaf5064d04be551812f139510de5888ade82f706fc2638ad30b1505de03f87f2825f25d40038a47066200b400f85a50bae2b5c57c806a80db001c52388ed11e21af4097817b00760c5429c82f105de0c241858a8907160e2422b84370266142c1978491155a133c0dc817713961be407c833d00da128c21485ea82f7039c4ba801f000e291c09780bb0d7a283c03f8aed05e20bbc1c08389012217bc56b8ad507860cbc21c86e713960104184830b0736022400e817b08a60542373c0270dcd2bb6189812e8743007c01385a50bb2175c2fe8ad70dcd04be37c812f15461af400383a113962b8601a8b49063a1dde5e98058874301fc0038a47017600cc19d80f900d217942f385e90be218c45b2812d041a02440118a6f073f0c745a8420d873e0bf20aac31d05dd04be37c8975000e291c0978a89154600b405c801f00fe055410689cb018e020c2ec85d70be219bc048838105de0bd423e845308fe29bc029818505fa0e843bb420d867603e43634155800e291c01680b9003e178a097c6f9154625d40168007148e02e400f82e50d7a23b4478807f02aa272c0d58a6f029200542e385c50aea18045b286710b9e02440478b7d07020834063807500ee0bbc17a803d007e03d408e847d047e2dfc0c8826105fa0ad41cf812e82ab01fc0168007148e02e400f833b01f21fd40d5806914de17942f385f1160a055235ec3470d7a1be60738a0e8d7b2a8c0038a4700fe2bb44ba80bb0df22a2418e82ef07021af42f7809116a2008c53746bd95ae0d3c35e89ca8df306ac537814915c20cc40038a47006603e437c8af9837e0d3455647f585ca00cc07c85c70fe92bb60168007148e007c0418007148e17642eb85fd15ae1b9c570443d82f610f40a841a183260682570c34f1395071603981c500e92b6e57a83dc95970f740488ac98bf21a9a00dc01b00f605ac106808e839f073c0e8823e958f046c08e823e838b0abc0e24ac186f62dba513c0f50809287608b807293cb06cc03a49e3822e1a8a1ccc55d04e10dfe1cc837e931f09b432cc65909e5247601e803f047d044e08a811292270eec07c80d7143a04b23f9c3bb01f21fcc06b490f803205aa311c5d50c4606323f5c583085d1d0e0968b650bd11bbe022823e8dcf03e45bf80688da701fc04846cf817e1b5a35bcb050b491a060db82cc8c8b173c2e2446788ce0c32220c51d088116f61a886d28a37149410f44c782921d0a220c2550a810c1610a8b070b15043636281cd03c6043c0868b1b03220b4c0fd4303960a013210ec5cf0bed05161a88b488273149c10e410380e600f411f40c1867a1faa033c6e70d39018e06180c0800f038c507807f000e0c8c03180f5026e04e42ff86010bd2019c367410186f20222033c32106762a8c0328975003e009c2d1814914de06ac0338a8880cb0c5401d805880c7001c03189cb0d021a8c0298a8880c7001c19d8aa3067a2ab40768aab0646018c09c860315aa0ffc34e830317ae06c437786f10935018e0718a0f00fe001c190806500c604045378023029217142e781a48203001c031806501c6283c081810106762a8c19e8aad0662054c0d58a8908820c0c35a814515ee1ada181c00706762a8c19e8aad066206ac544844100be038c0768aab0daa125c24c8aaf088615842c48583084e0bd4178832d07920ca41c6839b06060c1428d85270112131c0b185bd02d60a8c0bc81d2828b038c507807f01da2aac0038323064223ac47786b50d721aec35f85910be62bd4320814b17ae07a40f582b5048e05142e580b50c8a0244047851703f922062c183fa80c30ffc2e2400780c2001c36747fb95ae01a23f9c6010bd201a209cc0e31616283a003c7f300c203d40718139141e0eec03f86e701ae1ad430b8601064e004c00382e5001a1be455181b3036e2a240d58a6f0de2125c0ae84c902fe07ea3fac5e500d11be60378ad303490b360a481a484d3119418340618fe609a447688f100c2272c1a886c503c61a8c0398b4915122a8c01e897501c60b9400f8a0f077601fc34185cd0bf21ad434e86d517ae2abc1668145016a18a2378c44306260bc2372c34d15d51b7e2c885d7009d01861348061004a00cc3368aa282c3)))) (q (q (ReplayFast.packedGroup 6 0x7a412381ea984710241ad4c1f82922b9a015c3c30682307a014c02900553086020801c983f10742004b15818206ec58a4c1d91e6179a60dc691162b2c540f44c1988220d6a60bc021010530060168c010cf9094e1298218982b02ec0964c138292128c36481a4980f301c0354c118076016a607c41706a91ba613286e88cbb01fc2f885fd0cba023c091c0d502460a0206dc3bb01b530360e688e89817193434440fd805e03f403446c1804a1b023afc4f70ebd30260138748826303d415a81308fe316643f84c078bd610a425246c98c661b22602c2110e6d300e19b802706b230065a9804e97ff19f435bc6b70d112ff601a851097f7175c56b86c097f310241c283dd0d3a2b5406d4325864a004406d82650c06173c0d440db84ca036a5fbc25104312fd61a7807288bf10c422f4bf3866a13341ad445d867611725f8c417017e2f4a379c6f305fd0c9e13283270ba218042e7808697df00d43bb857e81af0eec06b4bed89b20d6c5f5c5b9092d1aa63bb8b4888bb19bc56b80330d5201a41c78b9e845708ac22e4be9805a08525f3c41d06cd2f861618be097cb02fc3844bdb86220bba58ec05906122bbe0548b1c8ddf105c05f8bdb06bd119e57781a8808b0114233404380861bba20ac267056d0d7620a835c97c70f0c1a383fa805700ac2ea4be1883204d25efcb650d171a2c1ab4bdd804e0b02513c57b144d2f6e5a98b9697af01041a5830884d30d24134425984b20b725e9c027066e1316262804c979f0d041b34bc7866a134c1ac480186661ff620b83568e1702ec385479f86761aa2290c33706ad0fae1f585210ae11e6e26c84d51519113e22782f48147029c051801c8f330cdc03545e3866e009c2f1806a87471e643fe879b07461e7a3fec3a7074a200a3ccc7fd0f320eb4400406f80660cec03746e78a1a1b9a5ddc5350a6612fa5dcc04716492ece0f580550c7e2cb25d8c1eb162a162a5d5c3350b992e9e26c835a97431a1c5ac4b9f81ea0ff25ccc68706b12e56019821497270abc0ea4b9188120d5a057c0af014a01625c7c34506cd2e2e1dd8b0a8d4f18143534b7d805a0bf25a3c35116e92d1600e8b2502f208fa2aac5530aaa0cba087c1d1021e01da506c1b9034d23a6020834b00e9209e26c867c90470cdc1ac8b6100d51b761e1834d065d19262c18ad08c4b2d1433e42c5881e13441aa422b829605cc0d2411b8c4a1922086c4df021901b6003822b00da046c4b94295807a2bfa08dc9670666046c4bb83850176105c4b38357163e1a1c34485f916ae2dcc3268827025a04d41f183b301320a54289824b0b3a14a436e82c482370b94199841701760d5c34386850d1e2bc42e9866f16ae209c411811a904f008c0d5895a9047002c073812d127a118e06881a882370b9417e8393072217c405d88271046039c0968135127a03ec03f83bf0b8e0244047814d02960e1c12082b680db001c1158b8b150e105c05f801f035629b40a4806d0d0e1a243478af1160a2d5c2d28025004e272409680f516fa01c2036c8e711d20d5c1af8331066a0cdc2648aa71392118c0e6839901ea047408d8a0d168e06440364b8b9642001a5c1c333082e007c5c14b85882e2e0e26285a497030e3c3fd4b77960a020a590c01f15970ccc20b8083098b2d4c1ab422b800e2c841158973129a0b94076897708120e14071893d06e70eec1b9422b800e08ac52280ed003e2a94204838501c602f447b8a0c8457001c590822a85670d440f181cd08c601d401e8aff03f6064423a82b3098923de1dd807f159508ae0168383045523ce58282c0910300b4160422b805a0d5c33e84070456007c05e8409082a01345248a4d0bae0f0c33782fd071e1fec2668a4a8ff70d34440422b8cfa0d5c0168409082a132426680ed151623dc4798ab31562007c05e822b021a013407a89cd0ff6175a5b8c2fd041a0e940484b29869e2ca25b4c50509252d9e1c08b3588a60bd204acb3501290e0e00f838296c702f40484b618bda1a3a5afc07f077617223fac07f0fe92d6e07c806896b310441ab46218c421afa5a9c3010d1d2d362c1832896430cdc590415d829205725a2c6310d112d0e5a183e296830d3c1fe4b37892e2cbe2dc867c965b1a341ac4b238776174a590c333066a29145538a8713922c5e08886c48d6f007c35b4b1595ae18e2583c31316a12bf622182f095471a0c302863315452be60c3818115df0a6431a4aed83a201da557c3390ba52ab60e28aab823601ca551c8f101ad2a2621d817902a129be019833b00d1291e1a78a0f823a2d224e5c349176d25d60db81a491e3003c0d248ef867a2bba476c56508260f8a475cad70c511b9e12285288c5306fc2c541778472075207fc09100120132036c2b503f5001e003806d01fe05dc07982e3869e045c5a4417781fe05dc18a82ef05e2148c01d806d071a0dd41a3830882ef272c551833b006601b455580ff000e291c47688f102ee283c18e82f105de148c31483cd05c61b945bd8379081a1b9c544869904d617a41318b6501c21be607a812c8dcf2b940cf84df003a017401b8acd019212ce0fd825f096a122a171c9cb15462ab41718a890376162c2f28b11096518a600380bb148d12ce178844315bd0b8e0d5817b14dd041e17182c481ff03fc0838041069601b425982f105de0c2429183750719) (q (ReplayFast.packedGroup 6 0x57a654c5b9190d329e516835d146d329621580d48ff30d3c3fc4ca3813218762ba861c8d5f094c02e464f8c9e0eca06bc0f90d5e035a608c3bb07c11e9e1328323010d142e42b88590a1515f612f80c886bb322c2dc835c823304642be42a788ae1e9a0e5c2a70985071e0e381ca8a6314d4298848a862f0c5c60841cb839608fa63ec0f518f90b3e16781fa9943027c0264c9f880e0db2641c2051905327658286ce993705240d44c9984ca325e0d4800f01a90a162b382bf0509106e26a841a992b124c1974c8b8ace322a649c68d1891221e4428887047d32462b28c8a991f2bd41f0430d80760c32299c53315a1323607a80d49917132c24c45c18a6214cc2e04c89899a1262643c4cd092d14ae2328648894314ac29684a0828f16142e04095801e051c04a4c8584ca069a268c3cd09a10f06040807f0781320e127823e959f01041a5830b11d205f45674c8184ca283225cc4b10972121a63fc2d7093931f61c7840498f716e41aa4c798372052421a41a18342018c02e43df8ada0f7a5c6c5b90939296e05c821117190af615e8a5a98ef15b43494b31899e2cc22a7c54f078131d619c85cc8c2b0aec5e443c1878218525c0cb8116f931ce1978c718aba09d2637c2bb166131b6204835e8a7712bc358853a985b30b41fd4c6b87762eaa0bbc23502ed069657b81a498d309fc12244a7894e0352633c2c304890a36102820902d5059e0b38251051a0862632c0f103612cf61ac8b3d03d1318e2a382b698c306cc1664c5f87760c9a62ec2a903a90c3e1a5830e95c70d3c08b8ae301c1316e1dd83dc98b306cc4744c578c42126a349c1350d260f8a62ac08f0be6197a332c6650d7d314e0a485cd0c2e057a628c211050906661dd8c1917561a120c7c18f0331311e2b68b2698872c4431d4b93857609940f581a70c712b3e3518b9311d1128e0dc84a295570a9416d46a9806a1aa23fcc03d1555134608b87f9159d071601f81c48393072403b430f8a6a14dc020830e86bb0cd4268835c982b0cd4199898097d30cd41998a52972b0ce45be4b1b866a0ccc55e4a1d869e2872571c01700e51fd61a7811100ed040e58d81028edb0cec3fa467f8d4619fa3b5c33316b10b1619a82c487330d3c1cc46ad899e1ab2286c31f15c511ce01d8472848b0914286432580260c9217fc29705fd1bd619d8b94821f0d44087448f82161bd2054c0a91611053e247814e8eaf1dac3ab859d0ed92ede19f831706d12dee20b8520963b133c25144c1898212fa55ac5750bba0b02307c5f30c1d2ace2ba8014955317e43474a8d8172023a53ac31505e1293618d82f0942b008c0af4473867e0c5c185836908e6016a4e8c33317d1272e2f8809092f710741b5457f8afe2e4c5fe4901863a2b8a34dc6870cd30cdc5c841c3882e305203dc69b0cd22c0c0e18a1500f625ec33480ed15660eec00384090d3e274419b83570d0e2dcc5ea4669949a19a400388fd882e1d64217879b87da0bba334c1c306820d9c20e80f28387038c334800701ce1a6c0e18777885e1d6234dc07b063a25ea334c07b0eee25ea32ac03b067e0c5c58e463781520c222fac68515ae1a1c578869a8ab3186c3164029805219a4163443f804a1692180c343087d022e58f83010bf203fa03dcbb7000e17d417884430ab22aa4172802d066623f453a8021029201ec2eb86170d0a01340af8357038628540458ab301da311a045c3bb011617220e1c0e701c62acc2088a4c80f72edc00385f505e2110c2ac8aa90f362cdc26688fd14ea05240ee8021066600b41728ad715ee19bc2e68591034a06a45f483b50a9e034c03d817304c60a6450a80e104da03d432a80690c6e070a3cdc8fd14ea00842ac8aa9176e001c546879b11f523f62fa8b508ab317d41788453036217d417882ef0a46110c5db8007120223f40d58a750896310c55a834909be09a4232837516f6142c4e58559097d310e0a484cd092e1ad457b81a5098e310a2fac313176e001c0248aa9005a0ccc6278a8d104e1a1c3428b110cde2fa42fa82fc91ff008447dc185180117d6003879b15520ccc17288fb11fe06c40a985cd092e12642a3836f0a1e10c42fa86790891313e0ee806c976f0c645db8c071519313619f831106d12ede5db8319188a0bc453a8443004206146198ab5189706e40ae81e90c3618f2619c31915d12ede26484cf18662ad21f2c38907ca2eda624c335099a0d62623c0b91499311618c8b50988706cc47489d098830fe4568468b95ea1a2a5d7cb53175d30fe18a82ee987b061401380210d02013a61dc33716b11a062ec8af10d0130e61a0836a986f009c60e88ee827b00d42bf831b171e04f402c4c3589ca2b6618d8ad898670c6456c41e187fe187c2e78497029205740f081a48eef0c7c3bb8c0789d62f3e1a08368960710945e74777863e1ddc5748ab5151a27440dd81d70e4d1dde01a857f00b204dc3bb450d8a1a2c0c37344bd896e12f4197456f8a9215ba14ec24d0a5100c614e80308a1b14340fe4545934609944c840618292018424b42ff8b26151417f4b5f8552130a2a6c02316bd069e57b81a68a3b0cf460340318a9a0bfa017c02f0062088a10dc2550a3a086a618c5b9093130be1548b00985b101c1ad4c2b89a60d7a057c05b015e068233bc6770bda1a62614c25d047d309e14582de984b) (ReplayFast.packedGroup 6 0x1dee103820b01c20ed42e646c79212221c53746b795c62b5c0af85e9066e1adc41a88870d8d1ade57183370412082c35b877b004a00723bdcad7040e082c3bd46b78bd2204401386b718752b8e0af85d70d0a2b8c61d8c0910692b8e0af831d09fa14243994ab382922aa60118caa85bb30ec441415f8bd208b411880e7023e0b742eb861717ba204407881ab10ea21b40a48023042212b40af42dd81ce2b5c16e870b10210b76073850309fa08b411280f10bc221d443c8629110a199c444857305ba159c15f87548bd317a455448f191e21a1461d4aa9819e24360d680f28edb0cdc59147178d0a2dea2f4c22d0462033c08f80f101f2081c2f487170356178413288bb11ce0524011876c8bd303e419b890d04ca209436385e916ca070a486c0f9040e1c5a478cad715aa035a472c0251649221e07a88868ef71dec0344887840e082c39f8882907b1bf441e8126874b0e941ab483d844a08c40d681ab107a0c740cf80c900b920f64458895164a08bc1128231040a205402380cb0626084405e877c901f2c94117823108860bc418e8313008d1cf62b68c048957082410284aa8dfb049c37e8cad044a08c40658509040e06ac3c58b25111606b443380410292225444e8b6f04ca0ccc382873d03520e942e7868d06ad1bf609386fd039a23a465682250462081c06281ab035a1e2c407483b8ada1c42407c207040a203c05c87030e0a20ec108826510d920ee1a9806c901f081c1028811103220943d3c21104ca1cb237ec2070f16082410586fd01ea30846568353044a08c410387a7101e005443c80c501721c1413281ad11cd203e1a9822f045a089411888870f4e24340168cad044a08c410380c501721d2438285d904ca17f447c8b8b01e2203a37eccad06a608bc11682250462081c35187a71076221c48682e5066600b406286fd01721d2438285d901a2174a41dc353069e01dc26686a30f4e32b41128231018a02e40f9870e901f247c00a89088dfb1a8c3d38cad044a08c406280b90df91e9e656883b002a20aa2f0c209041617823c7c333005a1adc5ac470b803e2fc2093c1270e151e2e1e68ae28e17237c44784fd044a1424118838d01920e143854781806a2c923bdc0f50e7f0f340704127824e223c1168225083e0b8447280bb024e223c112823101921cfc07888d28e7f081c10282bf0ef60fbc3cb4733871a0bba2b7c0bb0e0504a6289856e824f1e04469822d044a0b6c4478207040a049c46f84110e7e1ccc13c874e824f08b4112878105b6223c1048231040e082c073878b0e7e1ce409381290e2e1c1400e811f006a03123c5c78111a6039c13288708f0303c444788df08221e04447820904160074072802510e201fc01a8851066e1fca3c0c88f044a08c440f80c501721c3206dcad501b51cd60068baa85e71ad434e849707ba110c1c082f28dd32b543d386e88c43170c2df853f0b0a08fa2ffc50116d1150e4788090890f0564643438781ea09e409542b787fe1a3461142ab965e3222139c4cd166d086e16a81fa802b121c0d582b7195a00540d68949099a0bdc24f894d04220d744ab84e90435005615b8487035609cc65681ad002a0e1a128c62102bd00560d6802d099a0b9407380c704a227ac03f80bd00290946010802d099a0b9417b849f0422116405e835d04a227ca139c1ad070e06b451684cd195a039c0638ca713ce02f427482650f1e0d3c1398b0105562d52243c48707f5145e0168bfe8437086c39a4487856e06ac28b84cd01e20ce417b8cad03ba039c62486870d1a2c442f884290942121c011854300fe125c22182f500da0e0441e454387a624f44078aa8890f13344ad8c8b082e02ec4b280c7090d145e20a82b7856e06ac1728cad12a228c4016801f035a001c22c839913dd11660a48cbc856f0adc1fdc1ad070f0e6407942b7835632b407882b71976257a15bc0e707a60d3c1e1832f056e001c10880b9003e00b419c82e505ee127c0a48ab3040601fc43f808101320e0417782f508f211bc221844b018e086c62984930f020e1c2a18458856f02e400f802d000e0ce417288c7118627ec1938265077a0efc15b8671172a0e3c1fd8a8119160afc2b38b8687f727ec03f83c3083e2c641fd80f504e603542ff80c70be62dc43c542b784ca01fc2f885fd0cba171c04880d50a2e083c0a5814d01f603dc15b4aad869e2ab23d2c3cd022e2d02243c4e9083e1e9220ac02d082a1d22162c2c50b723242234c2c1082b2d4c624425189d2086c3c140618422159c20a40158042052403085c7002a17642ba805102b2023a10dc21f0a4a086c10f821904a2121c27c822908d12aa6266833905ca105c55483550d0e2c445578c89190e151c2b584450781116622c83c0997f0d3c485c11702920b3448581a8997b01fc13285a30c5a326a65dc0f101ce001c4a08caf8422048e03f8265193618b431785f30c022d3c0918cae95672acc6574cb98936057c65bc27d193519961328c9a882b0a14332849c810308440a480230bee17bc30f85cf0b22057c0ad82cd0352020403e8445088e06040c381bd082932d62b683e297df1ad4643413d827a2fba5dec621092d0876657821d03512aa620b80bb06aa2aa4657442b88562ef2659c21104ca1f7a658c68d16d52fbe18d8bee995f008c108808e995b00d44804cab8422))) (q (ReplayFast.packedGroup 6 0xd8441d8a9b0622038c54a80ed141600b454f807f05820e142ec85f116c520ee4b8836101da022c54f436191fa290c05d89c7018e0d844bd8a6b1416039403d8a9f09ee20ea535ca4311fa271c4b88361189a2a544bd8a9f070a00b4172801f0176033c03f86d301e617bc0d78591029229aa1b0c8fd06c2211618c82ee86c323f41b083a3863221121b0c9c7018e23f40668aa106320bc42918477071a14141bb837507460d8464a4aa189ba23f24e3c8fd06362f3c26e88fd149a132409e89c708862a846228a6b17ff125c35a8af7098d23f654d8a4311fa25c405c80c716421c241898a9491fb2a6c521831d11f91d661f6875897cf32a45f944c5805a13125eec01f193a1a825eac41d06820d925e9c0bb0da50f46019854c879f0f441e783f6896314041e484b108011f461fe8329079612c23d6c18509a61f42148c29305221eb2186c47106192b0617286df805a1b7a2cac5970b2904a613e8128955f0b9455746ad867a1ab24bdc34112f502b60568ac0914b02344524bb386a62eca07fc01f01fd2f0e2ab832e97730cfc1a5846b06d123fe18c80068a1b0c6c61a84eb0a1a067c47f4bad89d631325d5c385172a2b245b14b9588122f525c3c39f03612de661f8a750a460e325b8c01f081202f45e94b698bae0b025a9cad703150c160198583069a130c25f81b308ae0c12081c35103c6043c0814b4185ca31d259bc31d085a2cbe5d6847b0eb5035e34380d70d092cb60c286ee95c70d645a986d6957f00845f84a1d839a23a403642958b7a078c14a44c586661312045c01f081202f404545fb8bf62b7a50ac2c300f523fe01c803700ba15f424648fb868a13ac55f44f98a0a13e41c648e586320c02456c319171d12c625882b10b01227615781d48b2b163c2ca87f681b7036c34e4455839a1152045c3850115035e2fe8ad701ad0c2e1a3803b061611c402d489586362c0a445c31b1089218650e81170f1600fc62e80769097133c38d484586822f9a420c117080120f60d981a6904f17d41ac481985de20465e186dc901f136460c88018d0e2c4438d47df89b20d7a29dc2750abe31ca038c03500e1062e07c8a6e82371674634410183fa046c0c540a78a5a10c429d40a5814a029c03940dd8b1e1d52055c0ab01ba04023bdc4d500f502c61e187fb0162199a157c075055e01ca1bdc37b015a02223a7c34506d5021e3028633010d189631289d0832b0654255474d865a03d42c4434b80820d2c185471d800a2b9a105c3cd040e082c38e42098412082c610473f91ce22fc37f88788bc7007c05e85e28e5f13f428484530e470e3417a471d8216038238ccb7903d11bfe10382050f4d10fe0dc843e8dfb0c8c60c443f836e2182190c3370bea209a093c4d90a2d023604681af024e07740468b25045e08b41188321006a074c072811f087e222c425886d036e03e438a443f8642008c0938b25006a1784012843f10ae0cdc0db86910a172b4c166443f824e12b419984d903c22cb2190c08d164a142c190843f01e222b221fcb25024e0774046850b0642089411781a3087e03c441a443f824e08c411280c5087d142e1188225018a049c44588190172136428580410a2e22fa285c1dd045e08b442581d3036e1c02190c225045e049c0ee81a3164a08b41908815030a008426c8c01113a01040e9850b10891b1e26c8c00864308c411280c5024e08bc0ee81a3011a2c9401280e5087e20440a483bb00fe008c26c83210626100c415868705ca0ccc2e9432189b2104417882f3088616441908bec887f0614092c0bf0dfd0236592812706a610fc04684d9024a178401a805510aa17d45bd4125824e023426c8b25004a0494473804110aa06dc4114125824e07740d8808d104a136421f8209040a2cdc41384430d1205ac582817f172e02fc412408d824e10fc0ee822d044a0b6c28184fd0462081415d81250e5e1b1c2bb83f10e9a03140468706824b049c21f82bb03ba08b411282db0a0613f409285770d8f081c10286b78e5e1ce413e8754824b2c9401a8127057608b41128231040e0814073811f01921cbc39c87190e0e09f4092875507de1d3a285c1b70e3910fe44a812703ba08b411282db164a009421f888b0a1622740208845066e21140ee822f045a08140e9826b036e1c9413c87228a1713641048207040a2cdc41384430d0e1a34178816b162218fc0bf8483093207b413f827b0fbd10fe592812709b21adc093889509b2142c24c86b90c36084421f800f1429142e2b6850b11591ade40780350082205447f889c8a17039c433812709b22c94011807f087e203c01a8041102a23ec44e443f8422008c24b86b90be6186c04b816107020614177831d10290b7603f82518c8a06a20afc2510935049e09386fd107a057c16e81ab109610fc3438af1035a215428586651081142e42a850309fa0814073885f0aee1cf221fc5070a1213f428185e11002142a16ec15f101a06ac425843f09921354266886310c217a4232802105ba160c2ec8ad115e231822f4c22f04622ee221fc15f0356212c40680210412082c5b58689160a10fc00e42dd887e19b20afc5e902be2b8c35b88e50bc22b5c19b8207041601a407a82dd0e7e21e216ec33715ae01a407a85e10d8e1044172877b05ba1a1c5b98b11035a21d42b68cb51696126a443c44305e9) (q (ReplayFast.packedGroup 6 0xb8428385030926271c0ed8031068a08b4170822f03aa01dc1fa8031115a076e018831905c208b411781db05221c9a168c31f0e4d0b1e31386e305390a4621f88e3037e2142146c1bb067a306a018c03108f6120c1784241863a079a017c3350d6a18ac25086bf0c822b5c0dd86ad11de07ac61282970e6a00bc2a586f283fb10c43588663089100c60188129881e0232018c129006207f44178185051907f646a82e10252245c117822d00be076c0fe824112290a3625588c4848306ec02f822d044a08c407680e7114a032443e811f017603e43b741fd85c2245c09483d30bc2240c35987230bca110c21b41e791e60bba094c2e111b604a4471808d03ce03b446f41e7811a15b464486b515ee038c37488708253079c46d40318062236c09481e7820e03ac0464129806213bc28184fd04ee04a446f85770ada07f2094c8db01da0232018c4ef05c2132428184fd040a00c4046812904ee079c07685770f6607f44de85b30b6e04fc10887b90f6e0eb43b841fd8f6616b42d587cc83cf07f404681b904ee140c27e80ed0aee1ecc0f3863b16221c6c24b88c908860a320fec4ab119904a6046812901d606e447c4129825207f425588ba83fb04a404681210b1a08bc11682d103aa081c10287af05221eac120828f058e1ec433585130c8e07f2094c08d01d623e419a8023164a009460d88550f0208244128c0111cd00c601881290a0613f407580070f6603b42bb41298062229415d800701e2229427e82250a1208c448a80c9071a02ec1c28774806313bc1d48031090216cc3e240318b62001c2c684fd0a12081c102828b0f6a1ef43e585490dce1b6436d867302520f4c01887cf0b521f241ec838d0f8d16c6003828b000e0a3c3e643a989de1efc1d485ad8b6616b43e643a989de1efc13b850309fa16ac3e687cb0b5e15dc3e483f107521f1a2d5c58d040e08142d585b10faa1f0c3dd87d30dda1b9a018cb0d00611efe13b822d044a26f42d985b705b6081c10287bf0f6e1ee41d6813f0ee11efe13e87bf0f8204fc1d68772937b081c10287b504fa1ef23d9c207040a2e74103820504f609fc3d944ef85c213ba4b3c49716261a42488c31105e123fe076872291e713f428480ed071923563c0885a91a32b4c3cc486397460c6c3cd472389fa142439143d185ca0cec1e8472f864a317a170c72f05c1217e117823110a2207c592804706262d4445c8021104f02f43894747866e209a397c08d09be103e07680eb0e5e06c2170c4df09ba136c20788db123620bc592802505c2245436a88f30d710b86417891b11b608b4112823101da032c17088a505862f62207c40f0337066c255440f89b6137426f84c90f02103a395c0eb0361103e395836110a2236c19b808d01da237c2b2840f18620d6a395c7870e551cde39b82790e8d1cae117822d03a6234404680ed0e56218c42b885f0666103c36a85b9174d1cae28184fd011a03b42b888d5122206dc48485650e55235628587f3119e103c46448d19206231442d850b836e142c34c4491862609a424882ef05e20dd41fb46d795e205242e985c701a606a21d2c027066e176433886870dae0e9417e477b869e00fa27fc4ff07191d7e15282a300e11c4e19b8ae2838b08ec0e2403f807e01ca376c6ed00611b3600a894e87cf1dec00342a1854209c212ec01f070a2d8a083c6cd000e041c51c825d01da2a2a12ec3e704b91b360838a390d7b0d04366459f98d62fba1f3c107147203b41f38a87061b00ec5bc8315187e29d402d837506190f9e1f389bd020e28e40768a8b01c628041dd82e50676225400386bd17290f9e083869f1471041e0838a8b07460f9a1b3c31117b60fb41b343e7820e2a2c0738a01000e105c1f389bd01f20cdc5ef81c287cf001c20b80bb07ce0484254c34f15c10f9e0838a8b0242031c386841f07de0f9c1a7807b05be1c4419787070b26167c389870f095213ba083c75f020e23fa3afc107000e0d041b3842300f615941e9875e8c6f0cb42028b19096e0ac421185808b3b12441974107820e09760458966820f04841e980f3020e0b8c4de410784ba2a1c019841111aa234461d86870d0a1a243478b7315ae19bc582864d16ae1d244b3831d05de0e041f18a6f0b160a7c19b80fd0176041c09a425d98761a24582863704ba0c542ce4637804a00ec3a4896684bb09742cecb7112cd0976090824b80ca016c12e83470c6e0322083c58b0dea0ecc0b9859d0496041a535cad70b9a01a41da8b9e860b0cec3cf8305071e0cb43fd47f3866e17d45d3476d866e03e43f9806900221db42f240a586a200d40f1805900b60abc0528c28948723ec5218c4e943b077450e4a43800e01042de8979099a23a40d98a430356256c609845706260d2a521c335066625e460689728d17102434583e28fef10445a18b58887717f45788c9882a310ec0a847e58fca09e43fb49719622126a276c4ed12e1282e64786ba938f0d141974971884630e247ec0870d7d23c65de815c8c23244c07c8003025a1844367483b866e23c2258c341084a04443fc807706d61f442588b6e821304245a4436186c220ec54d80e3141601fc0768a9f077603ac5fc807a907720ec44a8360907720ec54f80ed06c120ee4b8836110762a6c07188fd141520ee41d8b0306c123f603f83bb003e2eaa41dc971003e) (ReplayFast.packedGroup 6 0x28f21b6c3cd069e210216dc3ef0b5e13da149c3f115b90a2609f8b9a849f095c0fa82da82b3093c14482da820314540ac8100848f2c3c555417d897e05f4261416d852605b4123862286d72ff40ba857e86cb0c7402c40af863a02ba17cc5370a6a0c1a0a7c51f08a6053c17a8133177d0b8626c874685370a6c136810505f2195a129c25312b60d9400382e1011629c2129c53914da0b941b2800705c229c445e88bb085a0c740cf8ae50886017412980e300b227dc2cf8a7284a7094c0038a710812028c12f87770e621d742c6824486cb0d941b580c705c228b405d8a7109da01ec27b85650e210dae1b288bd0caa14321b2c365112a256a1b2c2e114e20e1407189f7077604a42f986a107ba102c14842e186ca039c4fb82e1000e0dac445895a85c30b8407389f685c303b4516836b12b60b844d880f90a72070c5368b530c150dae17083a113610b86170836581da28b2170c349000e32b41708a42869313ac4bd42e18172007c090804906a628745398335002a29b40638b85004a009c4d885bd11d229cc0f984cd0e1d0b160108aca8337008c0cd405989be067c1ce8058852313b403d4231830a08c2146c849061e228206cc4e101b108961a8807c82cf2ebc1ac4051844a279c62289ef052224dc14689ed06660144016816680a3014426c89e8852308941cf89e6851b0c4c1128b5113cd097638c8c1e84831a1c5788c1e8463133c58a402f8376136435a86bf07fe00bc31586410d1a1ab40f5859917e508b618f8ae8844b01444f4822513da08b449b8021030a08c436389ee846308944f6822d126e00b402889e9030a0c6406f8c3313e2133c1468991068a0da423d8720845b0c741168991069e1aa2116c22513da014428589e8844b01444f4831305e2110c112893708e61e1c4f789f1190e16e45e3422586260bc4177805113d2061411289f1099e08b458a8990845b27c402889e917720d2c4f7847108d61eb2112c31310d6219c248826906920cbc1ba83cb07ed01460288937033e06ac4f3831d05de0bc402e8381035a110c05a89eb043705241088aa90046328a051c0a3019101460d5805082cf0e0c1ac405193ce06844f78051099a059a10cc02708d1059e0d089ef004201240d689eb06ba209c4f9899109d200544f680c7062602f43ce4051834227bc4f38051132227c40108049035a27ac26f80c7017a08442f187130e0606cc26a81670432086c4f9405193e221ac4338351035a014422182f501e601f61f683e907e22f02028c9f1039a23a44f682e5035a27ac0a485bd004a017c01081dd10ca21a405e8aa90c2e187c57b85910bbe0b340d4807d15f201420d0c319180d064e1c583e481bf0c64178406381be09ba02dc56d1911016602c8039006e068202cc05900b6064c031420786721a0a102c07f122507be02380ca82bf160c28c412980fe0972062c2110e05011e09484fd0a122c940f780c5108a011c1f6838c808f00c4117823106da0dac18d8345008d031628184fd040e081406280eb01da06ac00389150aee2314071856d042221f413287e0818b22940af8cad105e06ac0d688c5000e052401080c510fa09940d4862d0be6296a062c007105e229428184fd044a08c410280e7122a15dc062856d017208443c2415f835623140a481ad000e08b407389150e4615b401182110886057a116c85b114a08b41188207040a21f408f80f904ca08443d441ef806207bc0d581ad189a2454462800701ce1bfc43e41ef835606b428183d309fa15dc0188205189a001c39e88c4825313f4284808d025203ac07680e303de0a4442b890911ce21e40fcc3370e5d07be04680e3035603ac104873e83cf176416041db86660b940cdc07f032b05242e486d70b461794316846300d104a60ca8129164a009404680e301da03ac0cd81e703de1fd20cdc50309fa15dc018820503f2066c0ed8875042215b43f441f9806208bc11682250462081c10288c90c1232cc44141e7811a133426a81e703b6248422a891e83b7076c0cd41e7910a115444441db86660b942a6419b86660b9445d8c5f10d904a617b808d045e08c45928241008d032e06588b90252236c046819b11ae0b9419980e301da21c446f81af07760c9c469419b8252236c018822f045a08240e9819b099a1354471852b06c1066e09488db10be032c0cd88b88253032c62288b88197032c2f088d70252238c06581db0bca1e04314885083b7032c0ed878110a1076e5788129098e238a094c0cb02a600c456c88db0e560232065c0cb0252236a065c319044a207c018823106820d94212888f01962f92018c1f90062076c0f384eb045a140c17084e90b0232b41fa82c5105e240c462802d05ca005401080eb01c6001c22c887c858b023419a82c507b10fd601881e703e623a21eccb2501d6038c0768209004a239c43c8909117e0c942a642c5811a32b417282c5107e233c016802101d6038c03d845911110b16172808d195a08bc116822504620b141ec88c9106a008401680eb01c6182422c888287b3023413cc34f084204445ae41f9832a00c20f3c03109d6079c0ed80310a0613f4103820510b607cc0fc81ad000e06fc274891b0ae6159c3ed87d704f21f621d6c56718090ea627e850905230c4c39941db85c2076c48b81e7811a23fc23c81e683b713ac018c03103b6))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c632413397d200a44a58955129e0b94099895301ce3194078805108a6253403f82f5190209941f483ed0c5e070433f4133929613640998c2283831804646419d8372134c5e38bb30d0e2c445788ba9191105ce2e78c9282671a1c3428b1118d61c6c02880e51299034e0ce82ce813f110c04ecc571565021e350807d8be60262027c3bb04ca021c1034029813a06b404f804f0052079c03e802101a600b41a683c3058202f42eb84ab0989041626a8567186219f2069c02d06660b940a489a3108e0f4c01082c10bb22bc417385d30b8e06a4223844504ce0f0203ec04f013a027c014802d066602341c18357080e018e2de803d01e20d440e686c509be0f0c21f811d16722f0403e819105ea07ec22882950ae5013e04f81e7005200b419982e500c6013c072805101a6008401681da81a715344d4404f82e6041424f80d30266008401682e50d0a080402740d3829222ac4578021005a0ccc17283a515e20b9c2e985c70352111c222837101a6153a082c333112e2924449810482e7127c19989a9108605cc4d14063813a027c26f81e7005207340e08063022607c629a85328227073404681e30d8a137c089406383ba127c26f805f039a1b140d6806303e213541998a5f116e05ca0f8c021005a0ccc172867d1802189439487450d0a1a240c081870a5a080414c866f160a18d46508b7c838302740d6808b1491027e0f3809d005200b404f81c108d20084016833313560e942f882c1017a175c262866f041a06b45258211013107060f38021013a00a401682e503e203c4525814901ce014413282dc813f079c0108029005a0ccc1728223053e133462482ab04e6300431286870d0a1a2428784450302061c296866f160a2df4026809f095e208c557820103820dbc63144af899a0ccc17284af13510a7e1998a5d116622d408289aa8447079c04e8029066607c452e88b3035a292c0b9cb91009f0084016833305ca1a1c34286890ba60b9c3378b05076e0ee422389d1014e013a082cb91004200b419982e50d0e1a143448ad70cde2c142c58a6f13a22df40278173053e02840c382230c0e174c1dd8104895f2c442e9871b0776119c4d144858fd61012233c0e500a107b626f864883cf027401481ab005a079c26484cd09aa28d451b81ed133e160c5b4835d805a2b5c3378799054e27420f6c88d011a073436281e3022504ce1998b90813b0d7444881ed005200b4199808d08ce00840f384cd09aa29041b0809d08a2112c09980bd058213142eb84070cde2e02233c35d03da28ac23384cd09aa29041b084530139119e0f3802886eb052423382cc83db00a41ae801f06a607b21aec02906ab13640f342d5960a22020f6c375017a13120f3c02d070619f2089c29501ff07ec0ce8ac680d315b424c874118f500a608989a505aa00a444d889f01fe28bc08989a500d2135452a8027004206b452281ed0886079c173c149162218645788cb883db0d5404ec0b105e901a601383370042300c3898359104606040c386870d0a2c445788ad700d2027414f85cb029206a424c84970a92143c22284af05ce171c1b885d282270d5401484df01fe28bc01088a1011a073436285bd035a078c07a8025148a07b426a8a55052a07ec0bf819d009e044c2ec843b00a107b61aa80290d8a06b40318a4509be1d14132805101ce07b21aaca53005207c410c89a485ab2dc4528428d837e2344263416781ea045c5c58050805328ec44d889f01fe28bc0b3802914a2008426c81851142023447884430493204417a4029804213640c2840900520d7a0b3c4d901fe28bc0c28be902cd03fe07f81ed81162942014c6870d1a1a24588863f160a1c6c36a81e903da2e5c02781b5049200a207fc45305ea0e0407880ff035628ea07fc0bd06a6136402a83590d0e1a242f88b0501fd07c61a98015035606b45178a4500420a3422181f0851b052464381f58d72186c55441f186a6005426681ad148a06ac51781f1066a0bc417a835d14aa13a4146817f03ea121416a868706aa101c20485c307e2294216ac149162218645788c89196e056a146c353002a0d7452a84e900be0a3404681fb05aa0b2c48e8353002a0d7452a84e903f60b5402f828d011a2ab20f8c353002a07345f481b303e607c40d581ad145e291416684cd15ee2bc435a86c3190e322c644871b094a110c52a856114a215ec17a83ed0b7d097665686cd12a9080e0dc818504b9080610082030b21145629185da8a2731140d8450d8d4e2c2a20dc38519690b1e2b284d5049a0e0424c86bb07fe2bd434686fd07b5093626a82f508862e3420d42438b26165c3b440998132000c0494101848604020c6c28f09ed05be126816f058e0632284c1b9037e27021b5ccad06d5081e17282068a0f32b4521439981ca0e62281c34117110b6e14782da89fb0c6c17744ef8b8218821e0c203078106662668198891b14c424640b1883e02c2276c01f151913860108a5a82d712140b541cb8546072a255c40708b9120e293821e89031dac344847b960a3022231c00f02b511660bf80b500ad11560a48185158110fe1a7843787961672218c3bb172910961918ada87eb1acc5b08bc687df262c49885bd12d90f9617782f10702110c63f83e087bb0ccc1d78c0b06ad09a6189826887b32c4436a439d867219d21baca3f0812) (q (ReplayFast.packedGroup 6 0x12ca009c4d50992004c1b04169953a06b405a8ab0822710b42218112819f10b4221831d05de023446580cf14ce067c4808037007224340d683cf0226132426a84cd150a2a0c57f81fb097a071c2da80cd02d1044e24b83ff0d1a2dea067c033066613644b340138b06004c38b40a5831603e406740a180b6003404680a1063a10b408980a5138606b405a89cc814b32b459788e1099a029454e4113885a110c199841717d902864db8cad14ce136459b405b801a028402d8481022605b40bd80e5001a104419981990ada14843fb86870702221c4b842158ada0bbc17883810886065c65a4199882225e42858107058e137c098807a82db00cc3b6816d02f625120b6c0330eda1044285893b058e137c4a381318b0619a40098684824f10441c280bb163e17e404c4113866600cc3b689390202256407282530ada0e143fb410188221fca02dc00d0142104419982e50f1e044c0cc8bf30d0e2c44080816d024e248c072805b1255049e5788353002a24ec55783b5197d04062088bf30d1a10a431f868715e217c458884cd06660d4c493801512b2203c2518aaf0372125c573849908b607a4002800f07ae040404b4113801a0ccc093813102262e820dac1cd03e1044e0da8af116e6104419982e502920b340d482c7164606cc13181131246039420d892a8227134449d88130226251a0dacaf106660b94499814903522c8c131878b128904c619984d9001a203c2088ba70d0e1a143378af105ca05240d481ff026214b429782fa82632bc45888149092e126416685d303522c8c22284470ac606d41db898e824f1044493881b12c6049c4ac8113058e2592093c41106662e9c343880f12b60b9459180e5127103f60e686c5026207ea050c00d042a049c11582c516f620cc41b81dd06661a1c342868f0c322b5c5ab818b0b1603f44a180e512ee105c05d82110292008c050813484570b14285896c824f00cc19982e506a62584093829b1506137c1a68b7b0d0a19bc1ae8b7d0b060e3c2178a6a824f049c4b04215801a0d4c1558215058a20e44988015131606b426f811312ee263427b856709aa1d9a10ac333001a0b144b6893109b2303c00682411316085400584170d0e2bc419982cd17da06a40d9844304c60bd426883810531085620b86850cde1a1c419883706660bf410a839115e22c4426c833305ca2fb424c85d30456111422385470f290aae1a98961119626dc0938015150606b40898a71020a2a12093c12714cd0a9e15d813485331a1c34485f1160a305c4a1802317a5097615d8a1483830d345dd8af3065d05b619982e5183e31e42e78af70d1a1ad45d383d51911033e21d85e4814305b40ad402997ee1aba009caf70cde0b3415386f4801b004c014800d014206ac07881c1019e253a0e0c0e700a203c40d582e50666070412e80330532066c046888d053d0a66019833305ca039c028819b053628d212ec9a30a8a267c0a484ad035207d62ac8ab283830ccc1728925129200cc0cd40a1801a070405041db843e1cc2050c01300522494170894a801b076c00681ab035a0284067ca2f016a2912050c1db001a0a64050856d063a10b417784430702126c35d8af508120f8a050c1db03ea003412e8299035a0aac0468899035a06ac1298149019e067c18e842d09be017417783cf01520d4c3ad80a107ce101c3fd42ab85ca0cdc02883bb0ba61a6a14cc1ad0356292451980b58422067c18e842d00ba0bbc22180b507022acc30e809884bb07d401981db001a06b40d5825d053215b41558a35013e10b214cc29904a5097652e817b146500360fa8337056e28ec528825d035e03945178051029206dc1dd8435001a1b2a15bc1f504ba06bc0728051064228fc1e88a2a84bb2e1c0ed41f583b6004c4d4825d035606b44cf89a3029212b42b681f50935097600981db04ba26820edc013005224944a78953056e25540ed81ad059e25320edc1db12950ade1fa894b035a0ada16ec38b08a20bd2167c2e5066e080426a89570cd21a1c34285d315ae19bc1da8a6f0f3e0d342c18c7c814f029c37a42b7929a0aae266862916261c6a14fc31d10310a6e3148b6118910a661468a4a81430ccc17283570d0e1a1457885d315ae19bc0d483b914de1e7c050829a84bb004c4d289a9066612b42048bec84471a1c5b9843083b71a6456b86850cd102be2b683e4802700a41a98013195a09744a785bd05ca0094057895301e2039c0d5894d00a22524099c26500fe05240118250815f00a40098cad06a60974362894f015e06b44a640af86660b9462f811700a1004e0998223028a2d1c01a80f5036602bc07380f100a23194009810702cb09940ed401380a206cc07a835300a6059414f8aa3148a004c0088265044b32940d4416586a202341da84bd02ca0bd4112827387da2ce20b2c4d90886059424b801d07fe0dec3468c2c815f04cc111814501ea0d44507803504e603940288299015d0a7e172833315450a665c58ad50d3a10c2057c08d116202ba139cb87044704cc014808d102e088c133c225166a3192111c029129e0ccc172813306a2254c11181af01ca252402881490a9a0eec01289e50869088e099835104461e2c08b843f15da09c2111c029129a254c4a7833305ca317c0284201856e1c6a0f3c4d90ba62e620edc07f094d04ce25481328383) (ReplayFast.packedGroup 6 0x1431a820f0cb9079e410819c8027048417b801282db05b40c041db81da00320c0c2f7030200320e1c181009a0bdc009839f05ee004c07884d9001a145c04681db1052070a0edc2f7046e00320e1c093033b114c124419b974a18520c3c2f700260606076804d85ee013405240d18c9a0eca026c0d10302061c02689fd0356281a026c04d073e03440268181030e03ac5388a67195a26dc132829b1506046c13a831d0e75061e0c0804d01a2061c1cf89fc830f0ccc26c83590d0a1a1c068804d01d60b9417b82e103ce0ed40c3869f1399061e26c8b11093209940ce843b034e03d40d9807113c216242d34181809a03ac06881530302070c50841818046013407580d106660b9403f815f030232b40c389cd006606520c3c153038506060a981c3020d057e0a9810583ba1caa026c0d103b6077407581ab009a094c4b0802d020a2a1421382d909d202dc2348a82816f046c0af404d81a20ccc0118223005a01345088211058202f42ec85d7098a17c4337820d01310136016802306660b9403f81490dae066c1288ac10b8a176434381ff04ca061c0c085cf009a312447a80b706e9088e01182e5128625dc03f814904ca06a41288173004a00cc1f741db81a2076c50383551285076e068833300fe076c11e802d003e0d54533845304460bd211ec96d12c2136417081af06b224c44bb868504ca20f43fa41db847a03ac0ed423d81d6008c0a9807f066625b44bb84d904220d6434385f1012e023c1c082f505de114423c847d043e0eac3f34223858202f41c08bca83b7007c016807f05ca052422a81da8403086454e41db8b8a041c2e7826503510346100890d0402076c11e80eb195a06ac023833305ca088c14d8245016a21bc1b280d0848b21dc1b28a12847b080407581ab03b6091411e808b12710916045893c847b0ccc2b6809d08860bd41c0868a8403091410081db073e08f2100c1db035e0e7c19984d906b2080434482d512790936208800c82c3008c108846304220582122c2f70e56029211ec08b1275088e4c981c3132d07b629282f483b70ccc1118b90838710b418e821108a2076a08dc34d086d03461298c5f13fd024e0d5845301e20bd41c08153001a039c5908245099a312434386890d1e2c442f8864d16ae034411e893b00fe105c05d81ed0126126408d83b281a32bc419982e5020e24f40e185d301a22832122c96f12f208de15d84d9046d08f615d81ec846f2dac0f6c68f16ae105c5e4419395ae19bc22e858b0dea10bc0d9845703d902863478b570d1a18fc1a880a08317105c30a40fd81fa05e65a58cb4814b029400941278be22bc45738095800a0252052c0a5001903f62b68494814b054c1998453073e0bd41c0841706ae1a1c344868f0be219345ab8b2101fa105c19983570d0e2dcc65a86890c9a02ec47680a5024d03f620b82f5070206ac0a9896d017618541d9813518ce0262052c2450765016e11e8237023e2cea009c01300b6003404683c3069a03f40528c6503ba06b41628b7b0d0a2b5c22e818b14de107c07a8b3b0326039c153835300da251c2b3824c814b023463282a7035a094c38580a501ce24e207ec00d011a03f463282c500c606b40bc82a7863a137c0cf8531103105e606382dd01760a9a031c1cd0d8a137c03183ed18820bd423782ee81fb0ccc0468c651642105c1ab868f16ae03f465682aa81fb137c493881b0d8a03f43fc817885570c744268818833317f45788c9680b7004c0cc829b0332003414c805a838f2fcc3438b11037b12b4643405b801a06640e382c506a6031c02d80bb037a005416e81ad054f0a9c49541bd8176008c19984cd082e2fcc346842909421a1c57885f11622207416e82ab04ee326c1668be7191215240de8443088a111c17a83810da60f7413683910cb10aae08382a7843e03120e3c199001a10540e38299885a110c120c41717cd071e1a98927082e005405d8bf312b21a3c5ab82a701e2256a0ccc00d0332071c162824102da142c12780e701e202d4509424f81ce28220b6c16d16f509065bd868515ae062c0738944838f2dec3428ad70316039c4ff4199801a066416281c7063a105c3ac82ee8457077463241c7866624cc20b83570d0e2bc40e3896f035a039c4bc81490c9606a20e3c0bb00460ccc20b83570d0e2bc42f88b1109b20f0c1a7849708860bd41c086d3121625120ccc333001a26e420b83570d122c143a58963195a31920bcc11d032105b65b0818a826309741b082bf020d044e523834f006a2dd40ea8bb5045205e4051805682030f0c1a7832e819f1d7c127405b89b2307c2e78cb08027003402d8013019e044c080800d085a0c740988411042a0b1c072831d020e01ec0cf890115ca13a402e8037007205b40b4c57d091904c6221841106662fb2080c90d020220ec208817b14120b1c1b084db0261044e41d831d02260404208821501ca094c0834113882224343f989f4819f004c02d800d08220ccc18e842d0952110c08980cf058e2f9c10a80e5063a041c03d89cf033e240457284e900ba00dc0b640cf8886033a089c31d05de0e04216844308220ccc17280cf121a0dcc4ca40cf88222fb2050c03516ea2d240d980f503d21164096401380b6003405080cf063a142c08984c9099a05a4009819f12022b9402e8037121a05b637280a3159a))) (q (ReplayFast.packedGroup 6 0x3b400681ad12e6072c08f895c826b052426380230c89029e009897e808707bc0c881ef00d2000402181ab014d047e108856e814f0c4c178844305de029c0d681cb01da031c120897912c6084420b80bb07da1dfa053c0ed12aa252418984cd06aa0bc4492844317fd010e0c880431316254c031c417030d010e4c580e301d614f44a18977126206fc64286b5062604d2000c0690002010c031406d856604ca031c1ef014e047c07681ad03de018c0d581cb002601b44d9411f866602941fd40a7823e007c009833709be07e400f802701c603ac50c8aa5035601fc1328a79032a1bdc1a6811b18e2079a021c2c9000301a40008043035a06ac05380ed01ce004c0e5806d13f2094c53d826502e606a4005846880db003405c8353018e1c0c108806c8397087c1c581ec814f06b40d5801314f20e64053413595fa321a053c013157a2a9450c81730cc9010e1b8800180d2000405380ed001a004c0d6811f13ae272419a8417017e000c3fe86870d1e007c58885f116ae010a08fc0ed0e160032053c3330026086455e4093814e047a047c2e90131000603480008087023c0218134800307bc000404384fe3222000c0010242010c063831305e20d1c17c82ef07120fdc1e1832f0aa615740d6845116a2087c04980bf03961df43c487a104fa094a0e5c021017e2fc43be8211139d024e189809305e1010e1898b510002010c266812105e211441a382ef018e0e341cb830708da11ac40482eb0f39010e4f08abf1505000602180e7068e0f0c197831305e20be4177838907ee155c2a981ad08a22d440768001080e2f8c5ae839b161e047c11982a5046e15040e58a61043226b2000c001189214844d5400185e2110c3438689160a0a2400082c085132c446438a3505ce292a021c31316a20a240718042851326a452e82891465010e18982f108a2112c1778b5101d6010c4e6821915610b260f781908567099437b423789d2107c57f84ee83f32fc4006406980d2022c11b81f884e30aa40a8423783de004c1ab896883f301a4045896f002625a4204818683e32c242274003800600245c241878de22f9a034c1ef011607c40fc8013035a141c4168187049a085403484c9099a13544c082b31305061e0d6850701c6061c49f41f9802624b411b893f03f225cc075883b001908de496833701c603944b9856d070a08da0f8c08b06e207bc0f8819112660cdc18982ef070209c44aa8411042a25e40728945077603e42868c5a84e303ac4bc80e30e5e25120f8c1ad03e2133419a840906b61a1c5b98801086224f20f8c3d3093e0c4c21c415184e215740f840459592316a021c21f019a08bc17d838d0aee09d4022837903fe054416482d300850d7607180eb06ba27e21b8c31306ab0d2c02081ab05de10f41aa86a280fb01f4316436586ca286a1b7c2e50265064626f834d062609a423282f907360e5c24884bf0982161c0c883f709110d963978aa686bb1cbc536435786260bc422582ef04d2046c1174087810e32d2146c3bb0cca173c19285d08513009c14640cf806a033c144805682db08ec0b6435581560072199c01313a9036e03f80db07c10bde19d82f6841b15b417283bb16461734338869d04190cae0098abc840308044e143278d5625ba0d2c9670d6a002c0d2432181822d84615430b85c2275217ec7f313650bee27a84fe85ef0b9462f42eb874e1ffa144c75f05110b6660e869085ab07842e842cf8c1e0262032c03b062a0194577844c84130c4c10482f105de2f5c165c44b019a08ba163c0eb170d08e62168239187d0b161898ace841b043410683e0812f025c15ecac907c10ade267820285572b7c35a8af7183d0a6e2bb8add078d09460dc825084f7004c4b4425184a2307a0b8c18502e1094636484a483e307c41974163831e00f40b141678222059a02cc31d00b108be29b8514838b08bc0e240858792021211cc2eb0615071611c81c484930cac31b42458a7a12c211ec14100b90216042837e846f1fdc0064223801a293a107cb0103fd072e3b081cb0b2a1fc20e5c807100a163c401417d839605f2021c043003903763ab824301ba1d4a0e9c1d30fca1fba0e9c1d304fe09f43f641d38fba09ec3f1417d82fa074c26141ff8d6e1cdc13d827f0e5907c62af827083cf0ab45af82708387084408341c1881a069e05d8204830f01fc06d84308303046c0e04171836e306a0b6c239045200e40a3c0891689051615d87388263001c09882bd1479044e44e8074821b0eec1ef40a78596051a052c4df0149016626f81dd03de067c2988058814b07340f8810c8127110c6548c488027024c073801281270bdc05280e300250136053815a8027061c0d5804d0386004c049818701da023417b800d132a044c50484cd0a2e0e7c49d411390e603ee1a8814e812700cc17b804d01da00345c181870356004c0e1893b073e061a009c1811642024c0c081ab0025024e02680f1030e070c083818102da0484026833305ca05140498327077e0ef4089826510a6213c4e28c490d0e1a145888af10876069c6448c87035203ec07b81710ad610cc00284f30cba083c328409382420bdc0494145830e070c083818100fe05b4090808d009a0ccc0f3826503fe2d1c0a281b301ea129a0ffc49f10a6213c3fe82650d0e1a14578843b034e06a407d80f702e2) (q (ReplayFast.packedGroup 6 0xba045c001073e04d400082c7063a0bbc1c084a9011605c44d589c51372273c20b8615042205320b8c001085a0c7417781350702110c045818702e60cdc0c4817082e70cdc0008135085a110c0b98106831302ec10d4187866e000409a82c7085a110c0458a4102e71364060417180020b1c51a8a6914e6105c0cd8ba6829b02ec167414b88c210b209ac1ad000232b4045802f026a004c11c80e7001a275c5538a1b066e000a09ac0ed005d00ee03f8134803b00ec18a834716560c2421e801d01ce0dea045c055005e076c14c8000808707d4263402f805e000465682c7095100be02a808b06560154045833300aa022c01780130002010c163402f811600bc02a800d00262a940a58a910576004c0a58a910376134c5d9414b8026010e0d5804314f100be045805506660cac02a808b002606b45488013120e000401781bc81170154045800d0026052c4eb833701c603ac1b2414b866a004c02a808b001a000416380e301d606ac1ae8173098e326c4cc8265139104e62b682110776008c03f8385012d022e045841100aa004c09c8a930fe6275a09cc411038e000207ec7f3020d022e045841100aa000400981ad154e029e18e82148117133402a81ad066a1044009835b0d0e2dcc588808b01fa2722045c33508220d6c3428ad700020cd4360890080ab0154000803b12020b1a02ac001062a00ec125400988020ca41e4814a8003029c004801300aa25fc000841703b50006004801300aa25fc045882d1056000426c881105ea0d7c2218bea80ab102409c80130012000426c835312e601540fc4139802600240cc868716e60394218893e81170024009813912fe076c20b808a8273004c0048c150116093407580e312e61cbc49f408b802600244c08c1500022e9c343868d16222bc4214800109b2307c04540c1836e069424b40a7814e030400483130cda0d5c1788025101a110c09c40c1800207740c880c082970f2c0f841398002136419b89668013002409c800103ba064209cc00902720ea41ab41398012030618982f108a2112c1778347007f03341c6849306ee0cba004c139007e0024060814b0002004c0a689d5046229e20a6c001002613640c384090641052e0608001002613644eb8a7b004e0cdc0b840c18002004c26c8353035e01541ac86870d0a2c4456b814b0182275442589c88297000426c8abd0e362a9a01fc03f027303b400983530446002409c8001002613645b586ef0d0e1a340c28b1115e210a453d8335011504e6000801309b20d4c0a980f100aa0d64343868d0d1e2c44578842916ae04e4045c4970932143c573808b094504e6009818b154d022e0a58194807f0d3c004800109b207741a9808b02222ca4075803f0fea015439581b3000213640ee845305ea075459e822702fe04e4487408b8002004c1a9822309b205343778185011629e20a6c00902a6114c17a83810002004c1a9822309b2053458d8abd06b205cc57380bf0d1200140058302829b000400983530446136412684030d0e1a245b98b1115e20f6432680fd18b6126424b86ef017e158c2b48189075e0ecc29486d90dc2194c2bc8679089213c40a68395035208841364009831e002400081dd0bd203b41e1834d18ca039c02d814e831f0024076808d031e0004009835304461364596808d0002004c1a9822309b223045b588110d0e0bd45888460831f0f0c1a6845301f609cc17a40098012063c00080130615063e004818f039e079a0fcc00109b220045d341e788120024000801305fa06140048001002613643f981e70d0e2c441ec8b3f0932276415a85610c85073e009800109b20d4c0d7805506b21a1c588800109b21c6c00082e11391063e000800906a6004c11184d9031e275419b85f516d5063e0c7824d00020d4c009822309b22cb417e418f849a00041a980130446136422981af05ea01541c0880f163e27242f686968013007c0c7800100260d4c11184d901162dac37786870d1206142f88b0514f21694229800905ea0e045e6418f8002077408787f9069a044403b8b290e56103c22982f516120bec0e7818f121e095429384b903db0e341bb840483cf004c63689d483331f7c000419583fa117a0c3c203136502265838088814f0104336800103ba0b12034ca890039018e26f86d08007099407c81990bca2d6c005800904490006000800304f6000c0008063064e029a031c001000609ec0008069000625b407680631295029e0008003002625a45838003000201a44b6801312d207bc0538001000625bc4ac8929008705cc2634003800207bc0218003030e1aac00988d904cd061e000800300d2010c00986ab1521000e0218001030e03b4009819503ce2a4c00683350172007c22982f50ffa000c1c089cb0d0d079e5838195802603b40448a930026298c00680bf066a312400186870d122c442f88b05172e121c276408980820c4c177834b17ae0e2421e839b003a039c0444187800201a40098a91160e2a740098a9106260bc43958443048228fa021c0010086061a08fc0c70e09010e021801318ca047c46c81ef0339047e08f80438026010c0c889be8087004c0218191960e31920c3c00100d2061c0098a9103de0d5a0c3c00100d2080208fc1ef014f09a418985371031010e10c8a92800300040348043014e004c07680c70356) (ReplayFast.packedGroup 6 0xe05d804700760cf402f8c450632037c001895905de110c4b68381081a023c03380e51275007600e80c105f10076023803b032a0e7c0c8801d061a05ec0e742f98376017c014803b093e031c05d82f885ff0d04575408f820e15b4108808f09350be60eb87008597103406380bb04190a4e1888bdb05960bc2146c0e5000e0a2e2068bdd083508f6206801f0836021c3508b7703cd087e28d821f0a4e0bd201dc047007508e61088ab501310836387870906c61c320e9c42300f5019e07c806718b500ee0d5803a80fb311c20d403b834200ec01481d30316066405d840d070a079403e800683cb0664072820503f5074e01481ad000e05a4053c40d014d05a60d68007016a0622021c8ed0d4a0ffc648403b8052017c009803b03a605a44b080bb035a25dc0218b4b00f905a624f802f805e05a20e9c187034a06b405a8006833f0c4c0f8413f88a2112c01f4137870a083a014c6bd0051030e425856d141500a60618029021703ac0034029986e017c09080130052212c35a86bb15ae18ac57a86ad0af6042c1a386b303e1042e2b6838508360f8420383b50776100408581fa81871af4075833d0052017c09080130186009c09b819f160e073c003820d027d067e003819100420e1405e8011077604fe07181f6826f06ac003805f0242004c0718137004e0cf42b6849b08860bc417a831307021cbc10d82cf05a607e405e821105ca02060408098826f1ad435c8af70be6131c094821a8187065407180eb035607ec003828d031500e62738360805300a40ee82c6805300a401bc1ab058d00a60f788950242017c16380eb000e004c076823901c6067c480831d047a00e401b81e505de00a409b813f018602a417d80cd047e0ca414982750b0a074c20581bd009e07f2067c28b019d0bb600f8b62838b08a40e242eb870a02f400840918e361ad435c8af70be6150a008c56d07c21a7435085cd0be600440484227901615542b883eb08a20bb2107c3bb02522b241ed41bf982207ea01dc013003a000e1d1833d093e000c07380f1000e01ac0dd82bb03ae083c01d406b832a0e840fb400381ce06b4003833d052e06fc16685cf0bd6000c035802703f5083e13b812101f21c541238724803b222c02e801d018310b422180a3899e0cf4060401d832205ec00e81ce80bb0c741778121033e06b44808ae501ce00a41f8805d0146001a01dc1fb004e00ea051c03701462b34113820e852f086c1d0818a8513110c06f427b86222f52118c4c917a901f6108807d098d00ee035847b0bcd004e009827b051226a414b8a3f188a28cc118895308e6294417280330a26039401d8050852f06ac51980df088606b40218a488513004c35e827b814208cc13d82890356061c18980eb05e20a5c003427b8466028413d828984be0b1c61b81a484f7076c01982e501d606ac0718007030e04cc100401381da09ec0098289003a0be2174c18503110a5e2218042803b0e7c00e4289975a04d418985390332009c0cc80bd018e1bec174427b874604d411182eb060608dc2678135037600cc1ce845b0d6614742f285eb0bce2c4431f86310f3e0e4c144827b05e2110c24e8bb1184a0bfc14b86ea86070b9401982e885fb001c099805085d70bac09a42f9846e04d461b819885d7088c18e819900660b0447585d685d306b400380e703560144099818882d30c640cf84eb1202017401c803702d104c610180fc8003000409842e780022cca170c0010a110b4e000887e859f000443d42c5800220ba159c0011061001e0008006854f000448142a58002296214cc00111850a2600088a284ff0004463427b8002229a139c001123109b600088a884d3000442e426780022a6212fc001152d095600088dc84a7000448a424d80022b12125c001130d09060008ac2846f000451e42338002295a112c001133508860008a20843700044fd4219800221f2100c001143d07f60008a2283f700044a041f98002285a0fbc001140907d60008ab883e300044be41e7800229da0edc001156d073e0008a8e838f000448241bd80022aea0d2c0011309066e0008988833300044a84195800225aa0c8c00114c9063e0008a80831700044af4189800228c20c3c00114f905ce0008a7e82e30004462414d8002277209ac001134d03f600089b4814300044ed40978002216a046c00113a5022e000892e80cb00044ef405580022702023c027067a2fec160402f976e07dc18b4013867e0d9a006c211077601fc04b400180aa000402382c7001a105c0458013063a10b417784430702136424b8bed084a1aea009c001008e0b1c00684d9005e004c032808d13a900be20b8001005e02845b5408d8002011c163801300ca02340178859053d035e1a88117090a1e92045c001008e0b1c0328013095226fa032c0550116019420b87f3026a01940098337008e03f406b80e5140503f65bd80648117019420b813501160cdc02380fd042a041a07ec80f01f904d603284170026011c04581350fe62a4209ac065082e004c0008047058e023401788190fe62362032c001008e0b1c0068065005d022e18e8000808f04d40458001008e00bc18e819f09be10b44808ae500ba243429883cf006e028c12f8acd091607ec25d84b5065d021e1c282110176021a09ac00100b200ba045c001008e0a9c017c08b01e2)))) (q (q (ReplayFast.packedGroup 6 0x17e220816a80b7038c00e404d9866016c00e8105003a01ec0f780ed00b6046c02f802700da01ec00e805f00b6038c003802706ae01343978325067604cc0f3404d8ada000c167821b03f2007c05e8211070a02740a4833b0132111c17585f70bde0edc1dc861f0cde0132036c007030e038c13a806d040101ee075801c80b7017c00e80a901da01ec07181af000e15b402d809187760e1415e812880b700740d78007003e02f41c281b70122132426b81fd160e109c02d81f880f706bc0038027003a038c03d8200815300740d7834d01da030403e801d035e06ac003856d0236038c13a8b6d03ed01f60d5825e80bf007405481dd058e01f4162835703e20774163805e80fb00740ee82c7019a001c07681a500fa135c0cd8b07091e07c417b81fa80fb00740ee82c700fa1c6c20586b50336032c24781fa819b00740ee82c7058a06bc0c5850b06ae07c2065c1b7190902a600e803101da038c0d580330592062c0d281fb07a207c2006c385001901ee132826b0ab60c8c215406f8ace15b4126405f8a16062a02cc0ed0039012e2f78b3507020bb2019c059058d00c61638194803b000c00e803300620a9418c8c45146a012c4aa802105e2110c02f8a41030a05240ae855912e9017e09782a4809700740018033054a11cc5298031005e311452e8a3500be06c2019cc33003a22941ab8223067600cc025819900de0b6411b406f803a22941ab8223006208cc0258199006606ac0c4805f000e0e1405e823880bf03941e8805080970e7c0c4804b0a1608da025c39f02d100c600e800300620a941a0886312aa02f402583490549012e5208c45009628d2018c34d003a017c01888a504da01bc0138357029e088c0c482e5187a08dc07381ad05f901be0cc88a504da0a7a00ec01d025601ba02ec0a30c19007600e805d00f6032c05d82bb019a031c0ee87070a060b7a03dc05d019a07745c3401d8256032c066801d00ba000c55880a9068225e405f840d070a01ac0e98bc500f502a609580cd00060074558840d0196017432a8aa701760e140a5806b01ea074c1a083cd07fa1c34054876282570e8c065411f81761c1a066c0f1019a01be065801d00ba000c05d8341023e01bc2068385038201ac2818a28823f293409f84fc819b03c4065801d0199034607c80068197000c00e805d0196001c068824101f3103405d8385011d034602e80cb000e000c00e80e7044203e415d80bb025610ec30640cb81e2000c00e824101ca070411040a785be091c33340a396e615b40bc897080630d0c1e18863083a2ce4018405b8cee0c1200ecc3300b602ec02e801d014610341c28205011e001c07281af03f60a5c025c027003e0614340804a81470774063811b034a0e8410080e5000e06c415d829b036e1c1c388870105420a8c0ac811f04fa1c0a00ec05b017601743c380a3081a0e14102808f000e039400e850b035e086a051c1db0a160e7c0c3403181a200c413d85e880b730cc02d80c7017601740ee805f069a1b7407380f1000e06dc15d87010e0e12dc1238b55184d016e053805d00be1e1c1e1834d01ce016c18e839f103205c428582a6811f0aec63b406b85861594349405d814601740358003011e25bc1d0824e811f000c445826680d7028c02e80cb00be023c1e1834d01ce016c03580d186322062047c0a3011e029e1a18862811f028c02e80cb04aa0a7a02ec0a300ba0d24047800304960e84049c0e70441023e00181ab01e2039c4458173000e32bc1104085817601fc10e405d8146023c04281ab00b9021604780a303de017c1e1834d01ce016c40882f51032046c0d68275018e137c0a783f708de11f423f81cb052e0214053841f0126199a053c0070176076405380f904ca10ec3c887790f261dcc3c685d902ae084c2b386cf02dd029e1d681fc811f023c051c0030146029c12f8a9d045a029c051896d00062a74063801f04be046c05f80cb06320d5c281830105de2a441b083eb080e0e0404187a1041a17742cd864e814f028c05380d10006099c206839f0f0e06440e78087000e0f440bdc0e503ed03460ca828d00d5029e05180a709fa29341c0844306360d045d18369084613241b0849705ae23b2053c0a3014d03062aa829a814f000c053896f0742282414580e5020d029e1a0831909ba140c18083610aca034411340a38182029c05181ab035a001c05a8186814f030405181ad014e001a0a5c74314dd03060608c33025d03461c280bb081a159447686930d421684068412f835a03cc066c2ff008e2112060c0c1019a069420680bb03ca001c0d580870315033616480cd03b60d341d08c090402175c1e68192819b0b2448680e5019a001a060c0030496030412040cd835608f2060c40d017e000c14686110441028e61a802e811f13944bd406f944a0e844c540678a060d82023c4f9025d00a61c380e0803b10340d381f88007000c02f8013003a00a401dc49f07a6293427e844b08a2019a014c01d0076000c014839f046e133c0c48c1f15ee1ad40a5401d8052000c023803b129606ec0cc881507a60cf400e894f05ca0c6406f82ef0886112c0668adf0bf608bc35a83b515ae18ac03786ad0682289a00ec911067e0c441498443060e2b7c22b86b50c562c72001c01d01be110c0518003149a13f4445844b0a46127c033c341007d) (q (ReplayFast.packedGroup 6 0x110c62540a1835a0d2401d80130242031c0d5821f005e028409180bf04220c643be403b804e012401d888b005d00ee01d8026829b2c0c06440fb832e0f6a042c0f10005016602c81210952009a038c1af000d016602c800701e2002202cc08500ca01c40c582b3058a002407d8071010a062c0d5808500e2062c59a8085032a092c15d83810176016431d8b3080b306e4578871d00b102161cf8084819f0c3c0e34085804e32b413b81b080e309dc0a980710012009c65681b080e30484042802702aa32b407383f1019e09dc0a981550906009c0ff826f185e01c2042c14901ce07ec173808482970f4c001402984c600a2006c71b077623f2001c003001904fe0018932827b000c4e1413b8006273a09ac003132d04ce001899c8263000c4ca412d8006248a095c003044904a600189928247000c4e64119800626ba085c0031255042600189b081ff000c49340fd8006249207bc0031359037600189a081b7000c4e240d1800626aa066c00313c1032e001814c8193000c4d140c3800604d2060c00301f902d600189b88157000c4cf40a9800626ea050c003136d025e0018934811b000c050408b8006025a034c00301190196001808a80ab000c032404780060152013c003004e028402380e70449011e02380070006009c07880a0808f000c1cf8069058e04d4001805501fa0aec13280bb0046084403f8c550501009e1cf800307a6003403482c7026a103402a8269012e03f405d8023070a027c112802700ca0c7421682ef15fa112c1e7811b069a160c11781e1008e101204fc40d0176008c040c38511ed01f600183d3093e003203dc149197101a618e8003035603f40d6800700d2084403d80a101ce048c112407b8ada027c1784069800604d4019c0ed000600cc0064057844200540fc400980060034001808b034a0e1402b81950012066c2b2840b09ae2c9c1f14057962e0fea004c0030b06022c1a782b3058a1fe403480770d46074403d8057084e00243954057834a0e1402b407b869e03940a8878a80d3000c0d283850116044408b8057833203cc0fd840d017606bc47b80230315012e0f1834f039a138c14a80ff00ed00be001804b00ae00bc4e1813d04bd00be02b849f000632b40508895005d015e001804b12da24c447d81a48097000c0ee849f00d2012c03d803503ba127c1a28bfd055e05dc0ea8035068a0abc5fe823b04522d141b58057019204240b685010a0a0df464a407b800602840ee849f03ae06e41684069899e000c0d28931068a077403d831901be18ec5c7836908ee01a416d84e700fa26340d9807702760fe461380dc80f701ec0d2407d800607ac498804112fe0ce40d2807d188a09444b0407d800624c40d283450632037c1b4847709ce0634121898c80d3000c49881a5068a01cc2888c4506320bbc06f80ab00d101ee5788c1f188a258203cc4cb00c101be1e58bc280db0cc4397400d809606b4006406b870a02f400f8044801b012c00780a1000e00340d580b501f90036003856d0116007c0068135081a021c0d580fc801b038c0d58225001a03f2025c00f0142053402a838500d604d4206806d00960394003406d801e02840358135017610341c2814d044a0eec47b8c5b003e1a740458b41061a0232035c14d00d6038c112406b858e022c1c280550776133c0618007035e04c2025ccb505ae212a007c00f03ba32b40258241034a0dc40ed82e5002a00b4071807d0402061c099810a8097003c1cc800f0096003c1b88cad002203ac0d580070ada01ac0fd8221059e0b4c0fc821b017a0e14172802d04220202035c3bb00b70e1406d404b82422432022c40d11ed004615280150445003e00780110952097c12081a5099e011410181af030d0116120825f099e069400f8233017e001c15d81b91662080c31d818716ce0162008c00f0022011411b840d070a02ec0bd82670776316c47b869d003e2d040ca830d039d011600784a90022039402d840d0096092c1108385008a04a2025c01100b606bc025405b8022119c1528199077604a42f78b410412088a025c40d0096062c0fd84cf183e0eec57b863305e6081c0cf404b80b602fc20682b70436079c1dd804b03720b9401683390bb2077c21a405b817e103426782b7053209fc10d83bb009606e4306863b0d2a30945f0809b025a07a415c80f703060c4c2ea82ef07ca2f5c36c83810ad20e3c14e83b080972dcc5888c5b16962b7a023c6130df100c61a78860802312a40088007046e10341c280bb010e06442b68195018e083c0fb834f079a030419780470f45004600380d1054a004426786b50d760e1456a866f0c562bd4061841b06460eec203805102ce0db417187a50af606641c784a5036601e45be82228023212c152400f81d60b1c003872b001e090412f81a501c6080403f81b9190a012a007c007001e099c07182210a7a014c397400f800e0b1c007803101c602f41c2801f03ee14f41dd81cf06720042007c0070ada212c35d8af5001e038c1c281be801f001c42586b90be61ad457b800e80b317c45788542801f0e14573800f05d90136267884b188631ba01bc3cd0231009e209806a803b001c27b82df00de1d52001c01d0d7a01340018059048200dc013805b04422ad40944037809a007400180ed04960c3412080e3006e07d411083d102e5) (ReplayFast.packedGroup 6 0xbbc26d8ad108de0bd200cc3990025005e35188e901ea06cc0b240138026005c18f834106d20064177807305e1004e0098c33002d006600b8341083a23945d18012802f00340178007004e004c1a68017011a030c073812b0a76099400c8047014e051200cc1ab00320302017c01701e2023200cc017011a009c0304017803203ac0618019002e0394035812a805710340404019803206ac0154019818200ac003802f0186038c095806d003100be01c82b5002e00840138013000e00ac019805509c60f4c05b8407014608542ec8313005d00e60038017081a017404d402b8362114c019802b008e001c00b82f50702103405f808e806700cc00680c2806700cc01c80e5025500e604b8016806700cc2c683d309ee048402382df0ea100ce0038033050a0844021403388261984352841a805f020c034402b801a030c28180f68027004c002802b019a007c1c280bd005e04ec07580e501a20114099402f8ada024409980e301a2103404380b5035603e406d402b805603b4068402b8196311409080c7000a02f405a80f10276087c062400982a204541548076800b00cc01c800911f600ec002896f007200bc0198009001a00ac04e804f077600f434e8b41041225a201ec00d005600e401d802f00660024206809d009e0e1462d403b807230cc0044039806603b4015803b00b100ce00b8c3300710016002803301da0022019cc45020a001601e802b00b2010400280f3013a19ec01c4005808200f40158059006606bc4b080bb081a0e14072804f11ee316c00286a50b9e19ec5738962808300f40158033008206bc4b08965070a135c2b28b2711d9010601e80f300560164020809d007101060158c3300b100f6015805903ba031c01e834301b208ac0d78c2704ba047a01ec02b00b200e401dc319007500ce0ee815318ca00ca01dc0ed0f3600ac5c780588067002418c8033005e2ba4004403382be00ac01980e5013e013a019c15303ba06c200bc02700c9003635e80170026032c1a6800d003306ac07180eb018204ac29d8007043e1e9a006c0170026032c00c803300ca022c023800d084e015436a86b9160a0d5c4408068801b03ac00b800d00aa006420580470daa1aec57a8007021a038c095400d802e004c065811b01d6005c00980cb091e04ac2c1834d00320f4c003872f0ada099400684c90a320ad40be874d04b5006607680170d7a023200bc0170032091200bc53d002e000c01e83c50032005c1a787f90eca00ea01ec01704f2000a00cc017003203b40014019884e139c3a7401782222c5c5948041007a1cac59a8b090152006403e8b2900822c5c3958b3505f6040c27c803d16121fd4088834f002e2bec3e88b190302148c293890e80330284594804100a5005e0a08143165200f40208b170e562cd4584807d05f6043c3fa8019002e04441a7810316a2058c229805f04c212e410b81ec812f159404b40a9884e2d32050c67b0489025e205813680fb0f1421083c3165200f4020811116de2c2427d80ef0aa20fca029c2a705ca082c10c81ef01da03ac129800700a6317a01cc039027d01ce225852309ba00fa037c345065a09240378404809f013c4a3812100e624ec161807d128615946138121018e03cc05d828f0f2d01f61d1805880e704b447d8058809f016409683451711013608e81c88057066407e809d00a2025c4aa802b01ea01344a6826500fe035430185cf141a19944a581ab1291013604b895501fa06bc078894912a62e2c1dd86030c0a173c103807d059900ae0cc80fd013a014404b8955068a01dc03986a30ef600944a782e5067201340ea82b10056254c02781af0a9a2522027c09712aa013c4a6404d83e606b4026409d868a045c3c580e504e201da04bcc33033100ee2c0811d007501f662c894e801b099400640798092031a033c2e9046d01364bd80f280770ac403b402f805e262a009c03900ce011c267803b018206bc003804d011a0b840098b9301ce04aa033c0390076010e0d580c0807700e4021804700760134046806180ca03b406180b9035a001c10881530396031c381404d807201f2021c4cf007600e4101806480730c6457e804d055601e4030803906320bbc1c0804300cd01e624f803900c204841e9812e809b018401c804d00f2133c0308121007200ec165407987a6048403c8c45023101e6072890c809b0184090803907a6127c0268c45025e0462026c06100720134622810880c301840718079188a02aa03cc03b00c2038c07e8079035a0adc06e407980c2038c01c80790191018601c8061013a0f4c05480a101d60eec08380970aca0a42054c90d01b9028601c856d0776025e18c80df012e0bbc22184c90702327c07d409d826201440d580eb025204d403cc56d05120272030c039188a018426780790152212c35c861b0be600ec050812d030a0582054c3190299028609c8038812f0c641f24079825204241dd8319015d018662284cf007603ac07e80ab01be0614010844311e100e601c803b00c2311407f406180260284622803902320c6405f84cf024200ec063820d0f3a106427380a88073028401d8013024600e406f84430a06025c03c80f1021500e6090803b056e0c6405f80c70462037c18c82ef088603c40a981c3020e120c03080390f05048e050802f027a008406f84cf030a))) (q (ReplayFast.packedGroup 5 0x5402c80bf0042005402c8009000e00d402c801f166a000c1c08bd10bb217c43698092800f016400f817f0016114c5838b35000607d41c080f10106001c2ec85dd078617c45788b650132006c3698095035200a4110400b80b20024267800b0e92177c31f8c6f00e1002e004800b15ce2bdc31c8c6f0079008600a8059006600dc01081490076176430c815b042200f6042800680772e5c02c403780b200240b98035899e06e400f81e90c7618f45788b0501662b9a019c059001206140b984cf003e052c0c3805303ce020c2ef863f01e231bc0034001802a04840198001035e03940198009006a0b0c126818f013e07f201ac12100860164090807917b100ce090804300b203c40038079017e002415d8706805f012401a4005863a001200ec03300090006000801c805702ec015401380a6013a004c0150012003401e4009802a016400f80b9002600fc017802b001200ea017c0150006004e009801500b202e4017803b003e0e0436985750bba020c029803680272cd4026400f801e044c0094057801e019a02ac10100250076007801c80a70224009404f8412004a000c00f000101360078c6480970abc009404797ea004a022c7f90025010e0078c26808301d4009403f801e097a01ec00f046d00ee00781f68073003c0d84037801e073a01ac00f034500ce01a801280330d3c0094017877600da00ac01306322e3c1a28c3301be114422582ef0f3600fa008c72b001f068400781ab001a00cc009801901e2001c0088189043600e400b80148073004c00c821b04ca138c362818f01ea159c15f803a8023137c0788011000d00ce00c890c801f004c01981dd03de03b4052800e806f15b402d4015802605cc00a81e68067004c0198039006e001a01cc1ab002600cc00c801102e6086c00a801703cd004601c8013007a00446568005029209940d4862d0be6138201ec0130032015a01cc371002500ce009834f038a00cc0ee81ef009a1fe411f81cd0356034c0038019181a012c36280f50b7a009401c856700c6320c12c82b5195a001401d826504360144010803d0402314432d865f0cc22d3c57b861b0d4a1aec4768b4b00f500f6009801900a2086c0038cad000a10fc05c821105ba15cc3c2403b8506196c56a8af7035232640a4821a807306f40c7836f03f900de078800e8067004c0678015036a09ca018c28f01e500be01380190062004a013c02713c6004a013c013004e074400483cd022e0d3c4e3806f015a03841438150804f004c08b871e8013004c1a780270f1603a40044027802600341e68117069e035c35580ad01c203940a882ad046a074401b8b09085e) (q (ReplayFast.packedGroup 3 0xeec0028013044500160c4802300fe0524172800708860bc400280570dbd001e172807f0046052400481e105aa180c2e28b7f004a03d4023400380020054003800301da09b400c80550bfe002c00e800f0096010407380450452051a005c00301da0a9407680bd0012114c5838b3504460e040168035058205fc09385d8800f000400a800d004e01440038233002e01c2003c00d04da22940ce4001802a0004003800b004e016400f8121001201e4026801b024a061410d802b030d006e02684db0b06009c00d8ad102ea00bc29f8257006216ea00dc47508e20bc2005c001000e009c0908b07166a02c40d780f2800f) (ReplayFast.packedGroup 0 0x2a00040018011009a00e411980e500a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23705 : (runProg 6 (evenMask 217) (s23705,get4 s23705 0) p23705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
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
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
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
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u101 (R u98 (R u70 Z1938 70) 98) 101)
  have u52 := (R u116 Z2647 116)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u78 := (R (R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72) u102 102)
  have u86 := (R (R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72) u102 102)
  have u14 := (R u78 Z671 78)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s23705 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5765 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7332,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u111 Z2432 111),Z3446⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z6264,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R (R Z1521 u14 14) u22 22),Z7545,(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,(R u116 Z2690 116),Z3668⟩,⟨⟨Z735,Z6532,Z735,Z735⟩,(R Z1789 u36 36),(R u121 Z2940 121),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨Z992,Z6854,Z992,Z992⟩,Z2117,(R u111 Z3240 111),Z4986⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5984,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z1372 27),Z7375,(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u111 Z2465 111),Z3496⟩,⟨⟨(R u27 Z531 27),Z6316,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1580 91),Z7687,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2827 u53 53),Z3745⟩,⟨⟨Z777,Z6670,Z777,Z777⟩,(R u37 Z1878 37),(R u121 Z2978 121),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨(R u116 Z1035 116),Z7070,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u44 Z2226 44),Z3282,(R Z5019 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6106,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1395 27),Z7432,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2537 u97 97),Z3551⟩,⟨⟨Z596,Z6368,Z596,Z596⟩,⟨Z1623,Z7796,Z1623,Z1623⟩,Z2855,Z3818⟩,⟨⟨(R u78 Z816 78),Z6771,(R u78 Z816 78),(R u78 Z816 78)⟩,(R u111 (R u101 Z1986 101) 111),(R Z3101 u108 108),(R (R Z4843 u8 8) u72 72)⟩,⟨⟨Z1168,Z7110,Z1168,Z1168⟩,(R Z2299 u47 47),Z3315,Z5360⟩⟩,⟨⟨⟨Z317,Z6162,Z317,Z317⟩,⟨Z1446,Z7488,Z1446,Z1446⟩,(R Z2619 u52 52),Z3602⟩,⟨⟨(R Z670 u69 69),Z6472,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1657,Z2893,Z3862⟩,⟨⟨(R Z909 u22 22),Z6800,(R Z909 u22 22),(R Z909 u22 22)⟩,Z2045,Z3158,(R (R (R Z4867 u8 8) u36 36) u72 72)⟩,⟨⟨Z1208,Z7161,Z1208,Z1208⟩,(R (R Z2354 u14 14) u38 38),Z3359,Z5596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5783 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7341,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u44 Z2446 44),Z3465⟩,⟨⟨(R Z455 u74 74),Z6290,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u86 Z1537 86),Z7635,(R u86 Z1537 86),(R u86 Z1537 86)⟩,(R u116 Z2696 116),Z3691⟩,⟨⟨Z752,Z6578,Z752,Z752⟩,(R Z1813 u97 97),(R u121 Z2944 121),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨Z1006,Z6862,Z1006,Z1006⟩,(R u98 Z2148 98),(R u111 Z3257 111),(R Z4992 u36 36)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5988,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1380 91),Z7397,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2475,Z3517⟩,⟨⟨(R u91 Z548 91),Z6320,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1590 91),Z7704,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2834,Z3756⟩,⟨⟨Z796,Z6736,Z796,Z796⟩,(R u101 Z1895 101),(R u57 (R u27 Z3003 27) 57),(R (R Z4822 u8 8) u72 72)⟩,⟨⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z7076,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,(R u44 Z2235 44),Z3298,Z5235⟩⟩,⟨⟨⟨Z141,Z6112,Z141,Z141⟩,⟨(R u27 Z1400 27),Z7438,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R Z2565 u34 34) u52 52),Z3568⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z6378,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1640,Z7842,Z1640,Z1640⟩,Z2859,Z3825⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6779,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 Z1996 101),(R u57 Z3112 57),(R (R Z4848 u8 8) u72 72)⟩,⟨⟨Z1182,Z7119,Z1182,Z1182⟩,(R u111 (R u101 Z2313 101) 111),Z3321,Z5366⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z6235,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1461 21),Z7510,(R u21 Z1461 21),(R u21 Z1461 21)⟩,Z2646,Z3614⟩,⟨⟨(R u78 Z707 78),Z6500,(R u78 Z707 78),(R u78 Z707 78)⟩,(R u37 (R u1 Z1678 1) 37),(R u116 Z2903 116),Z3874⟩,⟨⟨(R u86 Z927 86),Z6820,(R u86 Z927 86),(R u86 Z927 86)⟩,(R (R Z2060 u72 72) u102 102),(R u54 Z3175 54),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R (R Z1224 u8 8) u22 22),Z7295,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,(R u78 Z2362 78),Z3386,Z5648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5966,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u10 Z1324 10),Z7347,(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2450,Z3472⟩,⟨⟨(R (R u10 Z481 10) u14 14),Z6304,(R (R u10 Z481 10) u14 14),(R (R u10 Z481 10) u14 14)⟩,⟨(R u27 Z1554 27),Z7654,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2740 101),Z3701⟩,⟨⟨(R u111 Z759 111),Z6598,(R u111 Z759 111),(R u111 Z759 111)⟩,(R u98 Z1845 98),(R u57 Z2952 57),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨(R u116 Z1022 116),Z7053,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u44 Z2172 44),Z3266,Z4999⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6000,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1385 91),Z7403,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u57 Z2490 57),Z3524⟩,⟨⟨(R u91 Z557 91),Z6328,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1597 91),Z7721,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2841,Z3786⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z6742,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,Z1958,(R u121 (R u91 Z3029 91) 121),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R u86 (R Z1143 u85 85) 86) u118 118),Z7084,(R (R u86 (R Z1143 u85 85) 86) u118 118),(R (R u86 (R Z1143 u85 85) 86) u118 118)⟩,(R u44 Z2246 44),Z3305,Z5338⟩⟩,⟨⟨⟨(R Z165 u36 36),Z6122,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u91 Z1422 91),Z7455,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u116 (R u98 Z2581 98) 116),Z3579⟩,⟨⟨Z634,Z6449,Z634,Z634⟩,Z1648,Z2867,Z3839⟩,⟨⟨(R Z878 u85 85),Z6785,(R Z878 u85 85),(R Z878 u85 85)⟩,(R u101 Z2000 101),(R u121 Z3132 121),(R (R Z4855 u8 8) u72 72)⟩,⟨⟨Z1194,Z7127,Z1194,Z1194⟩,(R u101 Z2322 101),Z3327,(R Z5378 u36 36)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z6246,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1495 u85 85),Z7516,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u116 Z2677 116),Z3644⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z6504,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R u57 Z2926 57),Z3882⟩,⟨⟨(R u27 Z947 27),Z6828,(R u27 Z947 27),(R u27 Z947 27)⟩,(R u57 Z2083 57),(R Z3205 u118 118),Z4939⟩,⟨⟨(R u86 Z1229 86),Z7305,(R u86 Z1229 86),(R u86 Z1229 86)⟩,(R u78 Z2374 78),Z3413,(R Z5714 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5974,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1354 u74 74),Z7364,(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R u44 Z2454 44),Z3489⟩,⟨⟨(R (R u10 Z485 10) u14 14),Z6308,(R (R u10 Z485 10) u14 14),(R (R u10 Z485 10) u14 14)⟩,⟨(R u27 Z1564 27),Z7665,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),Z3729⟩,⟨⟨(R u111 Z766 111),Z6624,(R u111 Z766 111),(R u111 Z766 111)⟩,(R u116 (R u98 Z1856 98) 116),(R u121 Z2973 121),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R u116 Z1030 116),Z7059,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u111 Z2209 111),Z3274,(R Z5013 u36 36)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6008,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1390 91),Z7423,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2519 121),Z3545⟩,⟨⟨(R u10 Z576 10),Z6354,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1614,Z7774,Z1614,Z1614⟩,Z2850,Z3813⟩,⟨⟨(R u78 Z806 78),Z6765,(R u78 Z806 78),(R u78 Z806 78)⟩,(R u37 Z1970 37),Z3052,(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u21 Z1152 21),Z7093,(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u37 Z2284 37),Z3311,Z5349⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z6136,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨(R u91 Z1426 91),Z7466,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2606,Z3596⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z6460,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,Z1652,(R u54 Z2875 54),Z3858⟩,⟨⟨Z898,Z6794,Z898,Z898⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),(R u121 Z3143 121),(R (R (R Z4861 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z1198 u85 85),Z7144,(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2341,Z3352,Z5530⟩⟩,⟨⟨⟨(R Z352 u69 69),Z6258,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1501,Z7533,Z1501,Z1501⟩,(R u116 Z2685 116),Z3661⟩,⟨⟨Z726,Z6526,Z726,Z726⟩,Z1782,(R u121 Z2932 121),(R (R Z4043 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),Z6837,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u121 Z2100 121),(R Z3210 u118 118),Z4979⟩,⟨⟨(R u86 Z1242 86),Z7311,(R u86 Z1242 86),(R u86 Z1242 86)⟩,(R u111 Z2418 111),Z3420,Z5745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5771 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z7334,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u111 Z2433 111),Z3447⟩,⟨⟨(R u65 Z443 65),Z6270,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1524 u14 14) u22 22),Z7555,(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,(R u116 Z2692 116),Z3670⟩,⟨⟨Z738,Z6570,Z738,Z738⟩,Z1799,(R u121 Z2941 121),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z995,Z6855,Z995,Z995⟩,(R u44 Z2118 44),(R u111 Z3245 111),Z4987⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z5985,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u27 Z1377 27),Z7376,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u111 Z2469 111),Z3508⟩,⟨⟨(R u91 Z541 91),Z6317,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1584 91),Z7697,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2829 u53 53),Z3746⟩,⟨⟨Z783,Z6732,Z783,Z783⟩,(R u37 Z1879 37),(R u121 Z2980 121),(R (R Z4813 u8 8) u72 72)⟩,⟨⟨Z1036,Z7071,Z1036,Z1036⟩,(R u44 Z2229 44),Z3286,Z5027⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6109,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1396 27),Z7433,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2541,Z3563⟩,⟨⟨Z608,Z6369,Z608,Z608⟩,⟨Z1626,Z7806,Z1626,Z1626⟩,Z2856,Z3820⟩,⟨⟨(R u78 Z819 78),Z6773,(R u78 Z819 78),(R u78 Z819 78)⟩,(R u101 Z1987 101),Z3105,(R (R Z4844 u8 8) u72 72)⟩,⟨⟨Z1173,Z7112,Z1173,Z1173⟩,(R u111 (R u101 Z2304 101) 111),Z3316,Z5361⟩⟩,⟨⟨⟨Z318,Z6166,Z318,Z318⟩,⟨Z1447,Z7503,Z1447,Z1447⟩,(R u116 Z2621 116),Z3603⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z6486,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,Z1658,Z2894,Z3864⟩,⟨⟨(R u86 Z910 86),Z6804,(R u86 Z910 86),(R u86 Z910 86)⟩,Z2054,(R u54 Z3166 54),(R (R Z4869 u8 8) u72 72)⟩,⟨⟨Z1210,Z7162,Z1210,Z1210⟩,(R (R Z2355 u14 14) u38 38),Z3382,Z5601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5784 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7342,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u44 Z2447 44),Z3469⟩,⟨⟨(R u10 Z462 10),Z6294,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u86 (R u78 Z1540 78) 86),Z7637,(R u86 (R u78 Z1540 78) 86),(R u86 (R u78 Z1540 78) 86)⟩,(R u116 Z2698 116),Z3692⟩,⟨⟨(R u111 Z754 111),Z6580,(R u111 Z754 111),(R u111 Z754 111)⟩,(R Z1814 u97 97),(R u121 Z2945 121),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨(R Z1013 u52 52),Z6872,(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u98 Z2160 98),Z3259,Z4995⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5994,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1381 91),Z7399,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2476,Z3519⟩,⟨⟨(R u91 Z550 91),Z6325,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1591 91),Z7706,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2836,Z3763⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z6737,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,(R u101 Z1896 101),(R u57 (R u27 Z3012 27) 57),(R (R Z4824 u8 8) u72 72)⟩,⟨⟨(R u86 (R u70 Z1133 70) 86),Z7080,(R u86 (R u70 Z1133 70) 86),(R u86 (R u70 Z1133 70) 86)⟩,(R u44 Z2239 44),Z3299,Z5327⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6114,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1401 27),Z7442,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u116 (R u98 Z2570 98) 116),Z3572⟩,⟨⟨(R Z616 u108 108),Z6380,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1641,(R u54 Z2861 54),Z3830⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z6781,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u101 Z1997 101),(R u57 Z3117 57),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩,⟨⟨Z1183,Z7120,Z1183,Z1183⟩,(R u111 (R u101 Z2316 101) 111),Z3323,Z5370⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z6236,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1467 21),Z7511,(R u21 Z1467 21),(R u21 Z1467 21)⟩,(R u116 Z2674 116),Z3616⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z6501,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,(R u98 Z1752 98),(R u116 Z2904 116),Z3875⟩,⟨⟨(R Z933 u66 66),Z6821,(R Z933 u66 66),(R Z933 u66 66)⟩,(R (R Z2061 u72 72) u102 102),(R u54 Z3176 54),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨(R (R Z1225 u8 8) u22 22),Z7296,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,Z2367,Z3388,Z5649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5968,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1325,Z7351,Z1325,Z1325⟩,Z2451,Z3473⟩,⟨⟨(R (R u10 Z482 10) u14 14),Z6305,(R (R u10 Z482 10) u14 14),(R (R u10 Z482 10) u14 14)⟩,⟨(R u27 Z1558 27),Z7658,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R Z2748 u85 85) u118 118),Z3716⟩,⟨⟨Z761,Z6599,Z761,Z761⟩,(R u116 (R u98 Z1847 98) 116),(R u57 Z2953 57),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨(R u116 Z1025 116),Z7054,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u44 Z2179 44),Z3268,Z5000⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6005,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1387 91),Z7405,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u57 Z2497 57),Z3525⟩,⟨⟨(R u91 Z558 91),Z6341,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1598 91),Z7722,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2843,Z3787⟩,⟨⟨(R Z802 u8 8),Z6746,(R Z802 u8 8),(R Z802 u8 8)⟩,(R u37 Z1959 37),(R u121 (R u91 Z3038 91) 121),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨Z1148,Z7086,Z1148,Z1148⟩,(R u44 (R Z2249 u36 36) 44),Z3308,Z5340⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z6123,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1423 91),Z7459,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u116 (R u98 Z2583 98) 116),Z3589⟩,⟨⟨Z637,Z6450,Z637,Z637⟩,Z1649,Z2869,Z3840⟩,⟨⟨Z883,Z6787,Z883,Z883⟩,Z2011,(R u121 Z3136 121),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R Z1195 u85 85),Z7137,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2329,Z3328,Z5415⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z6248,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1496,Z7520,Z1496,Z1496⟩,(R u116 Z2680 116),Z3645⟩,⟨⟨(R u78 (R Z720 u74 74) 78),Z6510,(R u78 (R Z720 u74 74) 78),(R u78 (R Z720 u74 74) 78)⟩,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u57 Z2929 57),Z3883⟩,⟨⟨(R u27 Z954 27),Z6830,(R u27 Z954 27),(R u27 Z954 27)⟩,Z2086,(R Z3206 u118 118),Z4940⟩,⟨⟨(R u86 Z1231 86),Z7306,(R u86 Z1231 86),(R u86 Z1231 86)⟩,(R Z2376 u102 102),Z3415,(R Z5715 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5976,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1355,Z7368,Z1355,Z1355⟩,Z2455,Z3491⟩,⟨⟨Z512,Z6313,Z512,Z512⟩,⟨(R u27 Z1565 27),Z7666,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),Z3739⟩,⟨⟨(R u111 Z768 111),Z6626,(R u111 Z768 111),(R u111 Z768 111)⟩,(R u98 Z1857 98),(R u121 Z2975 121),(R (R Z4780 u8 8) u72 72)⟩,⟨⟨(R u116 Z1031 116),Z7060,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u111 Z2214 111),Z3275,(R Z5014 u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6022,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1391 91),Z7425,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u121 Z2523 121),Z3546⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z6358,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1620,Z7775,Z1620,Z1620⟩,Z2851,Z3814⟩,⟨⟨(R u78 Z807 78),Z6767,(R u78 Z807 78),(R u78 Z807 78)⟩,(R u37 Z1971 37),(R Z3074 u52 52),(R (R (R Z4839 u8 8) u36 36) u72 72)⟩,⟨⟨Z1158,Z7094,Z1158,Z1158⟩,(R u37 Z2285 37),Z3312,Z5350⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z6138,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R u91 Z1427 91),Z7467,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2613,Z3598⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z6462,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,Z1653,(R u116 Z2890 116),Z3859⟩,⟨⟨(R Z904 u22 22),Z6795,(R Z904 u22 22),(R Z904 u22 22)⟩,(R (R Z2035 u8 8) u38 38),(R u121 Z3144 121),(R (R (R Z4864 u8 8) u36 36) u72 72)⟩,⟨⟨Z1199,Z7146,Z1199,Z1199⟩,(R Z2350 u38 38),Z3353,Z5540⟩⟩,⟨⟨⟨Z406,Z6261,Z406,Z406⟩,⟨Z1504,Z7537,Z1504,Z1504⟩,(R u116 Z2686 116),Z3663⟩,⟨⟨Z727,Z6529,Z727,Z727⟩,(R Z1786 u36 36),(R u121 Z2933 121),(R Z4083 u36 36)⟩,⟨⟨(R u91 Z977 91),Z6838,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u121 Z2106 121),Z3211,Z4980⟩,⟨⟨(R Z1252 u72 72),Z7312,(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u111 Z2429 111),Z3441,Z5748⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5772 u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7335,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u111 Z2434 111),Z3449⟩,⟨⟨(R u65 Z447 65),Z6286,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1526 u14 14) u22 22),Z7556,(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,(R u116 Z2693 116),Z3689⟩,⟨⟨(R Z747 u47 47),Z6572,(R Z747 u47 47),(R Z747 u47 47)⟩,Z1800,(R u121 Z2942 121),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨Z1001,Z6857,Z1001,Z1001⟩,(R u44 (R u10 Z2130 10) 44),(R u111 Z3247 111),Z4989⟩⟩,⟨⟨⟨Z88,Z5986,Z88,Z88⟩,⟨(R u91 Z1378 91),Z7386,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u111 Z2470 111),Z3512⟩,⟨⟨(R u91 Z544 91),Z6318,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1585 91),Z7699,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2830 u53 53),Z3747⟩,⟨⟨Z784,Z6733,Z784,Z784⟩,(R u37 Z1882 37),(R u121 Z2981 121),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z7073,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,(R u44 Z2230 44),Z3288,Z5038⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6110,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1398 27),Z7435,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u54 Z2548 54),Z3564⟩,⟨⟨(R Z612 u74 74),Z6370,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1628,Z7807,Z1628,Z1628⟩,Z2857,Z3823⟩,⟨⟨(R Z828 u72 72),Z6777,(R Z828 u72 72),(R Z828 u72 72)⟩,(R u101 Z1988 101),(R u57 Z3106 57),(R (R Z4845 u8 8) u72 72)⟩,⟨⟨Z1180,Z7116,Z1180,Z1180⟩,(R u101 Z2307 101),Z3317,(R Z5363 u36 36)⟩⟩,⟨⟨⟨Z320,Z6233,Z320,Z320⟩,⟨(R u21 Z1455 21),Z7504,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u116 Z2626 116),Z3604⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z6490,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,(R u37 (R u1 Z1672 1) 37),Z2895,Z3866⟩,⟨⟨(R u86 Z916 86),Z6805,(R u86 Z916 86),(R u86 Z916 86)⟩,(R Z2058 u102 102),(R u54 Z3172 54),(R (R Z4896 u8 8) u72 72)⟩,⟨⟨Z1219,Z7172,Z1219,Z1219⟩,Z2356,Z3384,Z5636⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5958,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1307,Z7344,Z1307,Z1307⟩,(R u44 Z2448 44),Z3470⟩,⟨⟨(R u10 Z475 10),Z6296,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z7642,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,(R u116 Z2699 116),Z3694⟩,⟨⟨Z755,Z6594,Z755,Z755⟩,(R Z1815 u97 97),(R u57 Z2950 57),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R Z1014 u52 52),Z6873,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R (R Z2166 u74 74) u108 108),Z3264,Z4997⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5996,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1383 91),Z7400,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2481,Z3521⟩,⟨⟨(R u91 Z554 91),Z6326,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1592 91),Z7710,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2839,Z3776⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z6739,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,(R u101 Z1901 101),(R u57 (R u27 Z3014 27) 57),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨(R u86 (R u70 Z1135 70) 86),Z7081,(R u86 (R u70 Z1135 70) 86),(R u86 (R u70 Z1135 70) 86)⟩,(R u44 Z2242 44),Z3301,Z5328⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z6116,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1403 27),Z7443,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u116 Z2571 116),Z3574⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z6394,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,Z1642,(R u54 Z2862 54),Z3835⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z6782,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u111 (R u101 Z1998 101) 111),(R u57 Z3118 57),(R (R Z4850 u8 8) u72 72)⟩,⟨⟨Z1184,Z7122,Z1184,Z1184⟩,(R u111 (R u101 Z2317 101) 111),Z3325,Z5371⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z6238,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1470,Z7513,Z1470,Z1470⟩,(R u116 Z2675 116),Z3620⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z6502,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,(R (R u98 (R Z1759 u97 97) 98) u102 102),Z2905,Z3880⟩,⟨⟨(R u27 Z941 27),Z6823,(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R Z2063 u72 72) u102 102),(R u54 Z3178 54),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨(R (R Z1227 u8 8) u22 22),Z7298,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,(R u78 Z2368 78),Z3390,Z5656⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5970,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1329,Z7352,Z1329,Z1329⟩,(R u44 Z2452 44),Z3475⟩,⟨⟨(R u10 Z483 10),Z6306,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u27 Z1559 27),Z7659,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u54 (R (R Z2774 u38 38) u53 53) 54),Z3726⟩,⟨⟨Z764,Z6606,Z764,Z764⟩,(R u98 Z1848 98),(R u57 Z2955 57),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R u116 Z1028 116),Z7056,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R Z2196 u47 47),Z3270,Z5005⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6006,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1388 91),Z7409,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u57 Z2503 57),Z3539⟩,⟨⟨Z565,Z6343,Z565,Z565⟩,⟨Z1606,Z7732,Z1606,Z1606⟩,Z2845,Z3810⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z6747,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,(R u37 Z1961 37),(R u121 (R u91 Z3040 91) 121),(R (R Z4834 u8 8) u72 72)⟩,⟨⟨(R u21 Z1150 21),Z7087,(R u21 Z1150 21),(R u21 Z1150 21)⟩,Z2276,Z3309,Z5341⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z6126,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1424 91),Z7460,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u98 Z2587 98),Z3594⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z6451,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,Z1650,(R u54 Z2873 54),Z3841⟩,⟨⟨Z885,Z6791,Z885,Z885⟩,(R (R Z2032 u36 36) u38 38),(R u121 Z3137 121),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R Z1196 u85 85),Z7139,(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2332,Z3341,Z5417⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z6250,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R Z1498 u85 85),Z7521,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u116 Z2683 116),Z3649⟩,⟨⟨Z724,Z6511,Z724,Z724⟩,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R u121 Z2930 121),Z3888⟩,⟨⟨(R u91 Z967 91),Z6831,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u121 Z2093 121),(R Z3208 u118 118),Z4943⟩,⟨⟨(R u86 Z1238 86),Z7308,(R u86 Z1238 86),(R u86 Z1238 86)⟩,(R u111 Z2412 111),Z3417,Z5730⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z5981,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R Z1356 u74 74),Z7369,(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u111 Z2463 111),Z3493⟩,⟨⟨(R u27 Z518 27),Z6314,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1566 27),Z7676,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u54 (R (R Z2779 u22 22) u38 38) 54),Z3742⟩,⟨⟨(R u111 Z770 111),Z6628,(R u111 Z770 111),(R u111 Z770 111)⟩,(R u116 (R u98 Z1860 98) 116),(R u121 Z2976 121),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R u116 Z1033 116),Z7066,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R Z2220 u108 108),Z3277,(R Z5017 u36 36)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6024,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1392 91),Z7426,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 Z2529 121),Z3547⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z6360,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1621,Z7785,Z1621,Z1621⟩,Z2852,Z3816⟩,⟨⟨Z810,Z6768,Z810,Z810⟩,(R u37 Z1974 37),(R u116 Z3089 116),(R (R Z4841 u8 8) u72 72)⟩,⟨⟨(R u21 Z1163 21),Z7107,(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R u37 Z2294 37),Z3313,Z5352⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z6140,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨(R u91 Z1428 91),Z7477,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2616 u52 52),Z3599⟩,⟨⟨(R u78 Z645 78),Z6464,(R u78 Z645 78),(R u78 Z645 78)⟩,Z1655,(R u116 Z2891 116),Z3860⟩,⟨⟨(R Z906 u22 22),Z6797,(R Z906 u22 22),(R Z906 u22 22)⟩,(R (R Z2036 u8 8) u36 36),(R u121 Z3149 121),(R (R (R Z4865 u8 8) u36 36) u72 72)⟩,⟨⟨Z1201,Z7150,Z1201,Z1201⟩,(R (R Z2351 u14 14) u38 38),Z3355,Z5591⟩⟩,⟨⟨⟨(R u10 (R u1 Z408 1) 10),Z6262,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1507,Z7540,Z1507,Z1507⟩,(R u116 Z2687 116),Z3665⟩,⟨⟨Z729,Z6530,Z729,Z729⟩,(R Z1787 u36 36),(R u121 Z2934 121),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),Z6848,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u121 Z2109 121),(R Z3234 u47 47),(R Z4981 u36 36)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z7314,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u111 Z2430 111),Z3443,(R Z5761 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5773 u36 36),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7337,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2435,Z3463⟩,⟨⟨(R u65 Z450 65),Z6288,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z7634,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,(R u116 Z2695 116),Z3690⟩,⟨⟨(R Z750 u47 47),Z6577,(R Z750 u47 47),(R Z750 u47 47)⟩,(R Z1812 u97 97),(R u121 Z2943 121),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z1003,Z6861,Z1003,Z1003⟩,(R u44 (R u10 Z2133 10) 44),(R u111 Z3251 111),Z4991⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5987,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1379 91),Z7387,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u111 Z2471 111),Z3515⟩,⟨⟨(R u91 Z546 91),Z6319,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1586 91),Z7703,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2833,Z3749⟩,⟨⟨Z787,Z6734,Z787,Z787⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R u121 Z2982 121),(R (R (R Z4816 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z7074,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,(R u44 Z2233 44),Z3292,Z5053⟩⟩,⟨⟨⟨Z139,Z6111,Z139,Z139⟩,⟨(R u27 Z1399 27),Z7436,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u54 Z2559 54),Z3566⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z6371,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1629,Z7817,Z1629,Z1629⟩,Z2858,Z3824⟩,⟨⟨Z830,Z6778,Z830,Z830⟩,(R u111 (R u101 Z1995 101) 111),(R u57 Z3111 57),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z1181,Z7117,Z1181,Z1181⟩,(R u101 Z2310 101),Z3319,Z5364⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z6234,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1456 21),Z7506,(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R u116 Z2630 116),Z3613⟩,⟨⟨(R u78 (R u70 Z706 70) 78),Z6498,(R u78 (R u70 Z706 70) 78),(R u78 (R u70 Z706 70) 78)⟩,(R u37 (R u1 Z1677 1) 37),(R u116 Z2902 116),Z3868⟩,⟨⟨(R u86 Z920 86),Z6818,(R u86 Z920 86),(R u86 Z920 86)⟩,(R (R Z2059 u72 72) u102 102),(R u54 Z3173 54),(R (R Z4899 u8 8) u72 72)⟩,⟨⟨(R Z1223 u22 22),Z7293,(R Z1223 u22 22),(R Z1223 u22 22)⟩,(R u78 Z2359 78),Z3385,Z5647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5965,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u10 Z1319 10),Z7345,(R u10 Z1319 10),(R u10 Z1319 10)⟩,Z2449,Z3471⟩,⟨⟨(R (R u10 Z480 10) u14 14),Z6302,(R (R u10 Z480 10) u14 14),(R (R u10 Z480 10) u14 14)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z7652,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,(R u101 Z2738 101),Z3696⟩,⟨⟨Z758,Z6596,Z758,Z758⟩,(R Z1817 u97 97),(R u57 Z2951 57),(R (R Z4747 u8 8) u72 72)⟩,⟨⟨(R u116 Z1019 116),Z6883,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z2170,Z3265,Z4998⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5998,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1384 91),Z7402,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2487 u108 108),Z3522⟩,⟨⟨(R u91 Z555 91),Z6327,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1596 91),Z7711,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2840,Z3780⟩,⟨⟨(R Z800 u14 14),Z6740,(R Z800 u14 14),(R Z800 u14 14)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R u57 (R u27 Z3015 27) 57),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R u86 (R u70 Z1138 70) 86),Z7083,(R u86 (R u70 Z1138 70) 86),(R u86 (R u70 Z1138 70) 86)⟩,(R u44 (R Z2245 u36 36) 44),Z3304,Z5329⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z6121,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1421 91),Z7453,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u98 Z2577 98),Z3575⟩,⟨⟨Z618,Z6398,Z618,Z618⟩,Z1643,(R u54 Z2863 54),Z3837⟩,⟨⟨(R u65 Z866 65),Z6784,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u111 (R u101 Z1999 101) 111),(R u57 Z3124 57),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z1193,Z7126,Z1193,Z1193⟩,(R u101 Z2320 101),Z3326,Z5372⟩⟩,⟨⟨⟨(R Z326 u5 5),Z6240,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1494 u85 85),Z7514,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u116 Z2676 116),Z3642⟩,⟨⟨(R u78 Z713 78),Z6503,(R u78 Z713 78),(R u78 Z713 78)⟩,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R Z2909 u118 118),Z3881⟩,⟨⟨(R u27 Z945 27),Z6827,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u57 Z2076 57),Z3181,Z4923⟩,⟨⟨(R u86 Z1228 86),Z7299,(R u86 Z1228 86),(R u86 Z1228 86)⟩,(R u78 Z2371 78),Z3412,Z5691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5972,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1348,Z7362,Z1348,Z1348⟩,(R u44 Z2453 44),Z3488⟩,⟨⟨(R (R u10 Z484 10) u14 14),Z6307,(R (R u10 Z484 10) u14 14),(R (R u10 Z484 10) u14 14)⟩,⟨(R u27 Z1560 27),Z7661,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),Z3727⟩,⟨⟨(R u111 Z765 111),Z6622,(R u111 Z765 111),(R u111 Z765 111)⟩,Z1851,(R u57 Z2956 57),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨Z1029,Z7057,Z1029,Z1029⟩,(R u111 Z2207 111),Z3271,Z5010⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6007,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1389 91),Z7410,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u121 Z2516 121),Z3540⟩,⟨⟨(R u10 Z567 10),Z6345,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1608,Z7770,Z1608,Z1608⟩,Z2847,Z3811⟩,⟨⟨(R u78 Z804 78),Z6764,(R u78 Z804 78),(R u78 Z804 78)⟩,(R u37 Z1962 37),(R u121 (R u91 Z3041 91) 121),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R u21 Z1151 21),Z7089,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u37 Z2281 37),Z3310,Z5345⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z6134,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨(R u91 Z1425 91),Z7462,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2594,Z3595⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z6458,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,Z1651,(R u54 Z2874 54),Z3854⟩,⟨⟨Z897,Z6792,Z897,Z897⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R u121 Z3142 121),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R Z1197 u85 85),Z7143,(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2335,Z3351,Z5519⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z6252,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1500,Z7531,Z1500,Z1500⟩,(R u116 Z2684 116),Z3651⟩,⟨⟨Z725,Z6512,Z725,Z725⟩,Z1765,(R u121 Z2931 121),(R (R Z4003 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),Z6833,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u121 Z2096 121),(R Z3209 u118 118),Z4949⟩,⟨⟨(R u86 Z1240 86),Z7309,(R u86 Z1240 86),(R u86 Z1240 86)⟩,(R u111 Z2415 111),Z3418,Z5736⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z5982,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1358 u74 74),Z7371,(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u111 Z2464 111),Z3495⟩,⟨⟨(R u27 Z522 27),Z6315,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1570 27),Z7677,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2806,Z3743⟩,⟨⟨Z771,Z6666,Z771,Z771⟩,(R u116 Z1863 116),(R u121 Z2977 121),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨(R u116 Z1034 116),Z7068,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u44 Z2224 44),Z3279,(R Z5018 u36 36)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6026,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1393 91),Z7428,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2532 121),Z3550⟩,⟨⟨(R u44 Z583 44),Z6366,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1622,Z7786,Z1622,Z1622⟩,Z2853,Z3817⟩,⟨⟨(R u78 Z815 78),Z6770,(R u78 Z815 78),(R u78 Z815 78)⟩,(R u101 Z1985 101),(R u116 Z3096 116),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R u21 Z1164 21),Z7109,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u37 Z2296 37),Z3314,Z5356⟩⟩,⟨⟨⟨Z300,Z6146,Z300,Z300⟩,⟨(R u91 Z1430 91),Z7478,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2618 u52 52),Z3601⟩,⟨⟨(R u78 Z647 78),Z6470,(R u78 Z647 78),(R u78 Z647 78)⟩,Z1656,(R u116 Z2892 116),Z3861⟩,⟨⟨(R Z908 u22 22),Z6798,(R Z908 u22 22),(R Z908 u22 22)⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),(R u121 Z3150 121),(R (R (R Z4866 u8 8) u36 36) u72 72)⟩,⟨⟨Z1206,Z7151,Z1206,Z1206⟩,(R (R Z2353 u14 14) u38 38),Z3357,Z5594⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),Z6263,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1513,Z7544,Z1513,Z1513⟩,(R u116 Z2689 116),Z3666⟩,⟨⟨Z732,Z6531,Z732,Z732⟩,(R Z1788 u36 36),(R u121 Z2937 121),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z989,Z6850,Z989,Z989⟩,(R Z2112 u97 97),(R Z3236 u47 47),Z4984⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z7318,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u111 Z2431 111),Z3445,(R Z5764 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23705 ok23705)
