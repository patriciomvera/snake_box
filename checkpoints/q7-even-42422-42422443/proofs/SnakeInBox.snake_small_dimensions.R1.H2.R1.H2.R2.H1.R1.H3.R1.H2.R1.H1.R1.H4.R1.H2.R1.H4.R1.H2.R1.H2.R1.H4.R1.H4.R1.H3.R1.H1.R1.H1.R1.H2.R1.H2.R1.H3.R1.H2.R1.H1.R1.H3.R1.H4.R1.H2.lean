import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s20967 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135024766928781398) (lf 57349) (lf 57349)) (node (lf 106114751733905) (lf 999913478498795600) (lf 106114751733905) (lf 106114751733905)) (lf 69825498701911) (lf 3277089)) (node (node (lf 1409168) (lf 9150395792063801491480) (lf 1409168) (lf 1409168)) (node (lf 16980123829) (lf 666610818766503950) (lf 16980123829) (lf 16980123829)) (lf 16175112393) (lf 3490133)) (node (node (lf 828746454143238280) (lf 963886880033259604) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 114912455614661) (lf 8707655920994969059354) (lf 114912455614661) (lf 114912455614661)) (lf 2056419) (lf 116561319952468)) (node (node (lf 11745435815) (lf 98415418540040) (lf 11745435815) (lf 11745435815)) (lf 8043744303020015894674) (lf 2072821) (lf 131954482970736))) (node (node (node (lf 1597603) (lf 1144040762276560998) (lf 1597603) (lf 1597603)) (node (lf 12148056213) (lf 7231790284410349322248) (lf 12148056213) (lf 12148056213)) (lf 1843297) (lf 3309867)) (node (node (lf 14026940559) (lf 1144024264971190300) (lf 14026940559) (lf 14026940559)) (node (lf 12953575611) (lf 7674638246268285353998) (lf 12953575611) (lf 12953575611)) (lf 1941613) (lf 3539303)) (node (node (lf 52228882915343) (lf 8265042160611307880494) (lf 52228882915343) (lf 52228882915343)) (node (lf 14027399305) (lf 7674728330355460833316) (lf 14027399305) (lf 14027399305)) (lf 7852564533) (lf 1026927927625547800)) (node (node (lf 11879653541) (lf 806234503185203220) (lf 11879653541) (lf 11879653541)) (lf 12618104422856248672278) (lf 70927023808609) (lf 900827139937992756))) (node (node (node (lf 11074183301) (lf 1008898685172187176) (lf 11074183301) (lf 11074183301)) (node (lf 1368215) (lf 7305649318299359805448) (lf 1368215) (lf 1368215)) (lf 59930162520133) (lf 3473719)) (node (node (lf 46732801122323) (lf 9371846796239801221150) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115624272048) (lf 8707863079980758712334) (lf 106115624272048) (lf 106115624272048)) (lf 1135037413930598572) (lf 3424627)) (node (node (lf 1297089471254331416) (lf 9371900862525073948744) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 5436465167) (lf 8191237171017337569328) (lf 5436465167) (lf 5436465167)) (lf 2040055) (lf 139651063988252)) (node (node (lf 1941677) (lf 936838887815667748) (lf 1941677) (lf 1941677)) (lf 15101239497) (lf 116061638510497148122693696) (lf 1144021520219095098))) (node (node (node (lf 1122313) (lf 1026938372449140822) (lf 1122313) (lf 1122313)) (node (lf 12416622745) (lf 7674737322161552801800) (lf 12416622745) (lf 12416622745)) (lf 9003074083391570215076) (lf 3227975)) (node (node (lf 954862087049461892) (lf 9371729708147047514152) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1026937276495052932) (lf 792714906867990548) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 70926084186193) (lf 3441021)) (node (node (lf 95119098552483) (lf 738665113665699848) (lf 95119098552483) (lf 95119098552483)) (node (lf 1513271052884099144) (lf 891820486949388356) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16980599019) (lf 878307491728326696)) (node (node (lf 62125695688745) (lf 1062947930162167856) (lf 62125695688745) (lf 62125695688745)) (lf 1794259) (lf 3211535) (lf 1080973874818842696)))) (node (node (node (node (lf 548871) (lf 1080987068958376032) (lf 548871) (lf 548871)) (node (lf 434227) (lf 129754385612908) (lf 434227) (lf 434227)) (lf 69825364418591) (lf 3195173)) (node (node (lf 1216014783430647814) (lf 94568603435036) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 138551351525556) (lf 7305604285601620901902) (lf 138551351525556) (lf 138551351525556)) (lf 16712081609) (lf 3490135)) (node (node (lf 10404368998033204142098) (lf 1117010366875762774) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 14027399367) (lf 882790197950447642) (lf 14027399367) (lf 14027399367)) (lf 1859763) (lf 136352529252472)) (node (node (lf 11745419399) (lf 806241099852414990) (lf 11745419399) (lf 11745419399)) (lf 1531287650685304852) (lf 8658083903) (lf 878300895061114926))) (node (node (node (lf 2483101701) (lf 1135043458626453624) (lf 2483101701) (lf 2483101701)) (node (lf 93696104730989123072213014) (lf 8707529810309797806088) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 8657838161) (lf 3244337)) (node (node (lf 11879456905) (lf 954857689606422558) (lf 11879456905) (lf 11879456905)) (node (lf 12819325103) (lf 7305793436785970806798) (lf 12819325103) (lf 12819325103)) (lf 200119438647396) (lf 3260781)) (node (node (lf 855771350710796430) (lf 9150593962542034059310) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 181425459019842) (lf 7674737337554715590692) (lf 181425459019842) (lf 181425459019842)) (lf 16712114389) (lf 1144021517937393688)) (node (node (lf 6789194545579406164104) (lf 936847138716516372) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14430134471) (lf 70927023611969) (lf 1080971125033140276))) (node (node (node (lf 1006706695) (lf 125355869470820) (lf 1006706695) (lf 1006706695)) (node (lf 4362543157) (lf 738665114269679624) (lf 4362543157) (lf 4362543157)) (lf 64328208785445) (lf 3391803)) (node (node (lf 46732801187861) (lf 9372080983420424912926) (lf 46732801187861) (lf 46732801187861)) (node (lf 1614019) (lf 6493947549655459119124) (lf 1614019) (lf 1614019)) (lf 8523751471) (lf 3252619)) (node (node (lf 1335331) (lf 9372081006510169096264) (lf 1335331) (lf 1335331)) (node (lf 778319) (lf 8191246178216592326704) (lf 778319) (lf 778319)) (lf 2039929) (lf 954870333990141982)) (node (node (lf 3288719375) (lf 1062939679261089828) (lf 3288719375) (lf 3288719375)) (lf 14295834777) (lf 3318163) (lf 1008913531800387648))) (node (node (node (lf 9740205152082650513412) (lf 756688302966538264) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12416524441) (lf 8191291192222633558024) (lf 12416524441) (lf 12416524441)) (lf 15504007367) (lf 3260747)) (node (node (lf 5838725143) (lf 954858790057574446) (lf 5838725143) (lf 5838725143)) (node (lf 98530627489893313900199942) (lf 8707800032884510294036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175177937) (lf 3383707)) (node (node (lf 125906229469349) (lf 882803942382665736) (lf 125906229469349) (lf 125906229469349)) (node (lf 132506252353737) (lf 8707863109667572662340) (lf 132506252353737) (lf 132506252353737)) (lf 17114816731) (lf 1008913530189774888)) (node (node (lf 11216124835161333678120) (lf 1112497972765573188) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 16846151899) (lf 3326223) (lf 963886881576763476)))) (node (node (node (node (lf 1204357) (lf 1035953271707844708) (lf 1204357) (lf 1204357)) (node (lf 1482931) (lf 6493893499862860808200) (lf 1482931) (lf 1482931)) (lf 123710025195735) (lf 3375401)) (node (node (lf 96217938927759) (lf 94569274605596) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362592315) (lf 7231862345302922264590) (lf 4362592315) (lf 4362592315)) (lf 1117024664420122824) (lf 3318163)) (node (node (lf 119859250946194) (lf 1135039059036438640) (lf 119859250946194) (lf 119859250946194)) (node (lf 13490512009) (lf 8707863086577828479002) (lf 13490512009) (lf 13490512009)) (lf 8389599349) (lf 878294296514854936)) (node (node (lf 1384489) (lf 891811142040076302) (lf 1384489) (lf 1384489)) (lf 14295916741) (lf 140204511772862) (lf 963877534318641198))) (node (node (node (lf 4630814725) (lf 783709907710230552) (lf 4630814725) (lf 4630814725)) (node (lf 1515671) (lf 7231817306008113594376) (lf 1515671) (lf 1515671)) (lf 1843409) (lf 3391797)) (node (node (lf 1204243) (lf 1144008873956327454) (lf 1204243) (lf 1204243)) (node (lf 17114325167) (lf 882783600880680974) (lf 17114325167) (lf 17114325167)) (lf 139104127639725) (lf 3211631)) (node (node (lf 999903581552427150) (lf 9371846814931498893376) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1794243) (lf 8191291207615796346916) (lf 1794243) (lf 1794243)) (lf 16980549813) (lf 107215269134364)) (node (node (lf 163831125229602) (lf 882803943590625306) (lf 163831125229602) (lf 163831125229602)) (lf 15101255893) (lf 70926889525345) (lf 878307492936286266))) (node (node (node (lf 1543626759) (lf 900815592649981998) (lf 1543626759) (lf 1543626759)) (node (lf 4362543145) (lf 8191147077034557440008) (lf 4362543145) (lf 4362543145)) (lf 15906676963) (lf 3547567)) (node (node (lf 83418980840616371454885892) (lf 954857690277511208) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1613893) (lf 8191093040436098662420) (lf 1613893) (lf 1613893)) (lf 1648386740366983214) (lf 3449251)) (node (node (lf 1017911383462019235) (lf 9372081032898448162936) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14966989007) (lf 8707800048277673082928) (lf 14966989007) (lf 14966989007)) (lf 2040053) (lf 1080971123556745246)) (node (node (lf 855780697969049742) (lf 135800692932644) (lf 855780697969049742) (lf 855780697969049742)) (lf 16711950489) (lf 3547567) (lf 1116999922857476160))) (node (node (node (lf 110511187435657) (lf 900814493675225112) (lf 110511187435657) (lf 110511187435657)) (node (lf 16845856923) (lf 999873892657643528) (lf 16845856923) (lf 16845856923)) (lf 16175128805) (lf 3211601)) (node (node (lf 14429708439) (lf 900818893063913524) (lf 14429708439) (lf 14429708439)) (node (lf 8486430125394151096454) (lf 7674584209669826576410) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 958547) (lf 107212585435160)) (node (node (lf 8412490009117514285188) (lf 1112497968739041288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1080987069898670280) (lf 8707800060372300988486) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2072701) (lf 1116999921246863400)) (node (node (lf 1369155863667154984) (lf 1062957271447273523) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 16980386005) (lf 3277077) (lf 1080980471888609364)))) (node (node (node (node (lf 1335431) (lf 1144039662764933220) (lf 1335431) (lf 1335431)) (node (lf 1482805) (lf 8190993954647226564616) (lf 1482805) (lf 1482805)) (lf 140202699579551) (lf 3522857)) (node (node (lf 927837190414786694) (lf 131952938975260) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 4228341807) (lf 8707601871202370748430) (lf 4228341807) (lf 4228341807)) (lf 1117024664285675688) (lf 3457381)) (node (node (lf 2080595991) (lf 1144052855360962684) (lf 2080595991) (lf 2080595991)) (node (lf 1646789) (lf 8191147092427720228900) (lf 1646789) (lf 1646789)) (lf 8389566565) (lf 878307490654584856)) (node (node (lf 10920724715757726105608) (lf 999897533097164814) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 16443416773) (lf 70927023841393) (lf 1116999921649516590))) (node (node (node (lf 13221568645) (lf 900806796556959774) (lf 13221568645) (lf 13221568645)) (node (lf 1466519) (lf 8707556831907562078216) (lf 1466519) (lf 1466519)) (lf 15504007331) (lf 3522869)) (node (node (lf 14161240211) (lf 8855220868584682405918) (lf 14161240211) (lf 14161240211)) (node (lf 8657575999) (lf 891790800135438350) (lf 8657575999) (lf 8657575999)) (lf 139104127590573) (lf 3342703)) (node (node (lf 6510092319) (lf 9372026958916594040896) (lf 6510092319) (lf 6510092319)) (node (lf 1695823) (lf 999889285820432420) (lf 1695823) (lf 1695823)) (lf 991351) (lf 125357412614172)) (node (node (lf 15906250925) (lf 882803944261713956) (lf 15906250925) (lf 15906250925)) (lf 15101255881) (lf 70926621089857) (lf 1026927929907249210))) (node (node (node (lf 13355786375) (lf 1035923581471342638) (lf 13355786375) (lf 13355786375)) (node (lf 8120639529) (lf 7674728314962298044424) (lf 8120639529) (lf 8120639529)) (lf 15906676901) (lf 3260741)) (node (node (lf 810731505810817156) (lf 1144008874627416104) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11953940565910645915652) (lf 7305703368091958116372) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7584194609) (lf 3219847)) (node (node (lf 10773348927599102173218) (lf 693629112828510216) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 14966972559) (lf 1062946277673500720) (lf 14966972559) (lf 14966972559)) (lf 8389615675) (lf 107213927809064)) (node (node (lf 855780697969049742) (lf 1112496871911751728) (lf 855780697969049742) (lf 855780697969049742)) (lf 6376087635) (lf 3227913) (lf 963880284506996808))) (node (node (node (lf 11611021445) (lf 7379481339386699038744) (lf 11611021445) (lf 11611021445)) (node (lf 12550840493) (lf 7231790287708884205582) (lf 12550840493) (lf 12550840493)) (lf 16175128777) (lf 3342673)) (node (node (lf 10330428896601853558792) (lf 1116994973712973882) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 44535120453701) (lf 7231916395095520575514) (lf 44535120453701) (lf 44535120453701)) (lf 2056437) (lf 13087637648)) (node (node (lf 1368103) (lf 1112503466297262088) (lf 1368103) (lf 1368103)) (node (lf 1080987069898621072) (lf 999913475076243536) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 16980599021) (lf 107215270019136)) (node (node (lf 132503030833321) (lf 936857586157355078) (lf 132503030833321) (lf 132503030833321)) (lf 16913219796) (lf 3195163) (lf 1008923977362178134))))) (node (node (node (node (node (lf 286725) (lf 1144031966183538774) (lf 286725) (lf 286725)) (node (lf 132504104607913) (lf 1062963873282097232) (lf 132504104607913) (lf 132504104607913)) (lf 69825498701855) (lf 3293473)) (node (node (lf 1409156) (lf 8855337958876459368472) (lf 1409156) (lf 1409156)) (node (lf 16980123821) (lf 6051225688587089690638) (lf 16980123821) (lf 16980123821)) (lf 16175112361) (lf 3359063)) (node (node (lf 1269787) (lf 1117009267364134996) (lf 1269787) (lf 1269787)) (node (lf 13490512069) (lf 792718205402873882) (lf 13490512069) (lf 13490512069)) (lf 2056403) (lf 117660831580246)) (node (node (lf 15503532199) (lf 666610813599121422) (lf 15503532199) (lf 15503532199)) (lf 1744981) (lf 2072813) (lf 136352529481848))) (node (node (node (lf 873787397950718084) (lf 1117024662070427760) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 16443154597) (lf 7305577260705321746440) (lf 16443154597) (lf 16443154597)) (lf 70925010329681) (lf 3326251)) (node (node (lf 97316511015049) (lf 1026943867054456860) (lf 97316511015049) (lf 97316511015049)) (node (lf 12953575599) (lf 8191147080333092323342) (lf 12953575599) (lf 12953575599)) (lf 1639378441600868452) (lf 3178861)) (node (node (lf 87421577519247) (lf 9371846805035894243374) (lf 87421577519247) (lf 87421577519247)) (node (lf 14027399305) (lf 8191237164420267802660) (lf 14027399305) (lf 14027399305)) (lf 7852433461) (lf 1080971123154092056)) (node (node (lf 12416524453) (lf 806241100255068180) (lf 12416524453) (lf 12416524453)) (lf 12618104419007622332438) (lf 70927023808577) (lf 954870335466537012))) (node (node (node (lf 13221666949) (lf 95669055520814) (lf 13221666949) (lf 13221666949)) (node (lf 2023575) (lf 7674584199774221926408) (lf 2023575) (lf 2023575)) (lf 59930162520101) (lf 3506487)) (node (node (lf 29139004497941) (lf 9371954882630858309662) (lf 29139004497941) (lf 29139004497941)) (node (lf 1597507) (lf 999877191192526862) (lf 1597507) (lf 1597507)) (lf 1135039063399366828) (lf 3473779)) (node (node (lf 1297089473536049180) (lf 9371909869724328706120) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 6375989319) (lf 8707746005082144538672) (lf 6375989319) (lf 6375989319)) (lf 2089207) (lf 878294296917508126)) (node (node (lf 1433647) (lf 936847139790258212) (lf 1433647) (lf 1433647)) (lf 16711950549) (lf 3162371) (lf 900827140743299136))) (node (node (node (lf 40134926082057) (lf 1144037460319125600) (lf 40134926082057) (lf 40134926082057)) (node (lf 12953526441) (lf 8191246156226359771144) (lf 12953526441) (lf 12953526441)) (lf 1892455) (lf 3162443)) (node (node (lf 954862087250813060) (lf 9371846801737359360040) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1630279) (lf 8707745989688981749780) (lf 1630279) (lf 1630279)) (lf 70926084186161) (lf 3473789)) (node (node (lf 99517145063587) (lf 1112479277041090568) (lf 99517145063587) (lf 99517145063587)) (node (lf 1513271053890756686) (lf 8191291225207982391364) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980599003) (lf 900827139132686376)) (node (node (lf 62126769446959) (lf 98418102894640) (lf 62126769446959) (lf 62126769446959)) (lf 2056411) (lf 3244303) (lf 1117002671837872200)))) (node (node (node (node (lf 548899) (lf 1117015865977405536) (lf 548899) (lf 548899)) (node (lf 483379) (lf 5460875831733246869512) (lf 483379) (lf 483379)) (lf 105784551419033653416149022) (lf 3227941)) (node (node (lf 1216014783430770703) (lf 783713199668314140) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 138551351525548) (lf 7674539167076483022862) (lf 138551351525548) (lf 138551351525548)) (lf 16712081577) (lf 3162463)) (node (node (lf 102265185853586) (lf 1117019162968784998) (lf 102265185853586) (lf 102265185853586)) (node (lf 114912455614601) (lf 7674737332057157451802) (lf 114912455614601) (lf 114912455614601)) (lf 1728691) (lf 138551552508028)) (node (node (lf 15503581351) (lf 1112485874513608718) (lf 15503581351) (lf 15503581351)) (lf 12544308434414017740820) (lf 70927023595583) (lf 878304193596047406))) (node (node (node (lf 4630585349) (lf 1144050657881211000) (lf 4630585349) (lf 4630585349)) (node (lf 1515699) (lf 666607520231620616) (lf 1515699) (lf 1515699)) (lf 1843423) (lf 3309873)) (node (node (lf 14026940553) (lf 1080958479173025822) (lf 14026940553) (lf 14026940553)) (node (lf 12819325087) (lf 7674728318260832927758) (lf 12819325087) (lf 12819325087)) (lf 1639378441600868452) (lf 3309933)) (node (node (lf 999886538786652302) (lf 9372026949020989390894) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1695939) (lf 8191246171619522560036) (lf 1695939) (lf 1695939)) (lf 16712114357) (lf 107213658325020)) (node (node (lf 19998818338) (lf 1062947928283119636) (lf 19998818338) (lf 19998818338)) (lf 14967038151) (lf 70926889590897) (lf 1116999922052169780))) (node (node (node (lf 1543577607) (lf 136350985748600) (lf 1543577607) (lf 1543577607)) (node (lf 3825639465) (lf 7231916385199915925512) (lf 3825639465) (lf 3825639465)) (lf 13134604257418382426180) (lf 3440955)) (node (node (lf 83417800140907063963435012) (lf 783720904437121064) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1630403) (lf 6493992585651732906004) (lf 1630403) (lf 1630403)) (lf 8523669551) (lf 3375481)) (node (node (lf 303139) (lf 9298276037806919712880) (lf 303139) (lf 303139)) (node (lf 6375989263) (lf 8707755012281399296048) (lf 6375989263) (lf 6375989263)) (lf 13872528070710259515448) (lf 1008913529518686238)) (node (node (lf 3154436111) (lf 1062947929356861476) (lf 3154436111) (lf 3154436111)) (lf 16711852185) (lf 3326211) (lf 1026927930309902400))) (node (node (node (lf 9740205152083657170950) (lf 94568200765464) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1531963) (lf 8707800026287440527368) (lf 1531963) (lf 1531963)) (lf 15504007335) (lf 3293515)) (node (node (lf 84023517438318590189256710) (lf 1026916384095633454) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 98531217785703672605851654) (lf 936830094944108564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177905) (lf 3441023)) (node (node (lf 125906229436549) (lf 1112496869227397128) (lf 125906229436549) (lf 125906229436549)) (node (lf 123709085524113) (lf 999906878006476868) (lf 123709085524113) (lf 123709085524113)) (lf 17114816699) (lf 1026927928699289640)) (node (node (lf 1369155862660497448) (lf 936856486645727300) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 14967070875) (lf 3178773) (lf 1008922877850550356)))) (node (node (node (node (lf 1335429) (lf 1080989267981631588) (lf 1335429) (lf 1335429)) (node (lf 1532083) (lf 7231763262812585050120) (lf 1532083) (lf 1532083)) (lf 140202833862871) (lf 3408169)) (node (node (lf 113810124972175) (lf 95669054717980) (lf 113810124972175) (lf 113810124972175)) (node (lf 4362592303) (lf 7305649321597894688782) (lf 4362592303) (lf 4362592303)) (lf 1080990369708572840) (lf 3514795)) (node (node (lf 981886983952621714) (lf 1144046258291196016) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14027399365) (lf 7231916400593078714404) (lf 14027399365) (lf 14027399365)) (lf 8121131109) (lf 107213927677976)) (node (node (lf 26940786647049) (lf 1112497969141694478) (lf 26940786647049) (lf 26940786647049)) (lf 1745093) (lf 1148555360443547838) (lf 1008913530592428078))) (node (node (node (lf 1122437) (lf 11543904284) (lf 1122437) (lf 1122437)) (node (lf 2023609) (lf 7305604282303086018568) (lf 2023609) (lf 2023609)) (lf 1859683) (lf 3424565)) (node (node (lf 1812111379) (lf 7822203200455068467230) (lf 1812111379) (lf 1812111379)) (node (lf 17114325151) (lf 7674737325460087685134) (lf 17114325151) (lf 17114325151)) (lf 139104396091621) (lf 3260783)) (node (node (lf 2080612377) (lf 9371954901322555981888) (lf 2080612377) (lf 2080612377)) (node (lf 1925315) (lf 8707800041680603316260) (lf 1925315) (lf 1925315)) (lf 16443547861) (lf 109964249595932)) (node (node (lf 11879686309) (lf 891811142845382682) (lf 11879686309) (lf 11879686309)) (lf 14430150857) (lf 70926889525313) (lf 900827140340645946))) (node (node (node (lf 2617368583) (lf 963865987433283630) (lf 2617368583) (lf 2617368583)) (node (lf 4362543129) (lf 8707655911099364409352) (lf 4362543129) (lf 4362543129)) (lf 15369789637) (lf 3178821)) (node (node (lf 99516071190675) (lf 1080958479844114472) (lf 99516071190675) (lf 99516071190675)) (node (lf 55531042054213) (lf 8707601874500905631764) (lf 55531042054213) (lf 55531042054213)) (lf 1974385) (lf 3473785)) (node (node (lf 1351717) (lf 806222407751811080) (lf 1351717) (lf 1351717)) (node (lf 14027448463) (lf 936845488106897456) (lf 14027448463) (lf 14027448463)) (lf 2039993) (lf 1116999920575774750)) (node (node (lf 104465417232550) (lf 882802288551682096) (lf 104465417232550) (lf 104465417232550)) (lf 1008923978503880856) (lf 3383707) (lf 1135014321366990912))) (node (node (node (lf 7379382255801213173892) (lf 1026915283241828376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1126004372998078618) (lf 1062924287440945160) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16711999717) (lf 3244369)) (node (node (lf 1253401) (lf 954865387127341114) (lf 1253401) (lf 1253401)) (node (lf 8486466154191170060422) (lf 8191093043734633545754) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 974931) (lf 13087408156)) (node (node (lf 8412526037914533249156) (lf 936823494652878856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1008921229322158224) (lf 936857582734803014) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1711438235534573684) (lf 1135014319756378152)) (node (node (lf 106114751783081) (lf 1062957276212330564) (lf 106114751783081) (lf 106114751783081)) (lf 138553499271380) (lf 3277079) (lf 1117009268907638868)))) (node (node (node (node (lf 1597575) (lf 1080990367493259366) (lf 1597575) (lf 1597575)) (node (lf 11363716797751741530148) (lf 8707502788712033533960) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 9371954918371161194702) (lf 3162411)) (node (node (lf 927837191354310790) (lf 136350985551900) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 4228341791) (lf 738668412804562958) (lf 4228341791) (lf 4228341791)) (lf 15906726115) (lf 3506533)) (node (node (lf 2080595983) (lf 8264952088618760306734) (lf 2080595983) (lf 2080595983)) (node (lf 13490495625) (lf 8707655926492527198244) (lf 13490495625) (lf 13490495625)) (lf 8389566549) (lf 900827138058944536)) (node (node (lf 10920724719606218145800) (lf 1062947927880466446) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 14295802005) (lf 70927023841377) (lf 1135014320159031342))) (node (node (node (lf 1220741) (lf 1008893187614048286) (lf 1220741) (lf 1220741)) (node (lf 1564839) (lf 693629117995892744) (lf 1564839) (lf 1564839)) (lf 15772442787) (lf 3359031)) (node (node (lf 7748434236364146507923) (lf 9297942726354516951070) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543153) (lf 8191291195521168441358) (lf 4362543153) (lf 4362543153)) (lf 1135039063399416036) (lf 3482023)) (node (node (lf 4362313753) (lf 9298276011418640646208) (lf 4362313753) (lf 4362313753)) (node (lf 5436465223) (lf 1062939680603734052) (lf 5436465223) (lf 5436465223)) (lf 1040503) (lf 131954482479132)) (node (node (lf 1417381) (lf 1112496871106445348) (lf 1417381) (lf 1417381)) (lf 16711950551) (lf 70926620958785) (lf 1080971125435793466))) (node (node (node (lf 13355835527) (lf 1080959577745129518) (lf 13355835527) (lf 13355835527)) (node (lf 8120639513) (lf 8191237149027105013768) (lf 8120639513) (lf 8120639513)) (lf 16443547845) (lf 3293509)) (node (node (lf 954846693886673028) (lf 7084333443002902364200) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1026937276696404162) (lf 7674638249566820237332) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 8657969233) (lf 3375485)) (node (node (lf 10773348921001831055364) (lf 806229004821676040) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1712209) (lf 7674737355146901635140) (lf 1712209) (lf 1712209)) (lf 8523833435) (lf 878297596123529256)) (node (node (lf 104465350049934) (lf 891811144321777712) (lf 104465350049934) (lf 104465350049934)) (lf 8255168603) (lf 3293449) (lf 1008916280780783688))) (node (node (node (lf 11543904388) (lf 8264925054926368129048) (lf 11543904388) (lf 11543904388)) (node (lf 16980074677) (lf 7674512145478718750734) (lf 16980074677) (lf 16980074677)) (lf 16175128745) (lf 3391829)) (node (node (lf 10268893321) (lf 1135009372222488634) (lf 10268893321) (lf 10268893321)) (node (lf 40136939708425) (lf 7305703371390492999706) (lf 40136939708425) (lf 40136939708425)) (lf 2007219) (lf 107214061830190)) (node (node (lf 3154452519) (lf 999873890375589896) (lf 3154452519) (lf 3154452519)) (node (lf 5839167571) (lf 1062963869859545168) (lf 5839167571) (lf 5839167571)) (lf 2072827) (lf 109964250415176)) (node (node (lf 106114751766673) (lf 1112503470458011718) (lf 106114751766673) (lf 106114751766673)) (lf 16913268948) (lf 3244315) (lf 1026938375871692886))))) (node (node (node (node (node (lf 155655) (lf 1026943873429831776) (lf 155655) (lf 155655)) (node (lf 132503030800529) (lf 114361222824016) (lf 132503030800529) (lf 132503030800529)) (lf 69825364451415) (lf 3326241)) (node (node (lf 1171471) (lf 9371846792941266337816) (lf 1171471) (lf 1171471)) (node (lf 16980025517) (lf 6493947546356924235790) (lf 16980025517) (lf 16980025517)) (lf 16711983305) (lf 3408215)) (node (node (lf 32437673631771) (lf 1135023665873649748) (lf 32437673631771) (lf 32437673631771)) (node (lf 13490512069) (lf 8191237158922709663770) (lf 13490512069) (lf 13490512069)) (lf 2056371) (lf 125357412974692)) (node (node (lf 11745419427) (lf 806225706689396750) (lf 11745419427) (lf 11745419427)) (lf 64327135043605) (lf 2089087) (lf 138551552737404))) (node (node (node (lf 1089541) (lf 1135039060579942512) (lf 1089541) (lf 1089541)) (node (lf 16443154581) (lf 7674512142180183867400) (lf 16443154581) (lf 16443154581)) (lf 6510338129) (lf 3178801)) (node (node (lf 114908697059465) (lf 1144037459110920220) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953575583) (lf 8707655914397899292686) (lf 12953575583) (lf 12953575583)) (lf 200118633341028) (lf 3195245)) (node (node (lf 105014032031887) (lf 8265105211006091182126) (lf 105014032031887) (lf 105014032031887)) (node (lf 1646729) (lf 8707745998485074772004) (lf 1646729) (lf 1646729)) (lf 16980582645) (lf 1116999920173121560)) (node (node (lf 11342749833) (lf 882803943187972116) (lf 11342749833) (lf 11342749833)) (lf 12618104422856248573974) (lf 70927023743073) (lf 1008913530995081268))) (node (node (node (lf 13221798021) (lf 98967590404148) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361316282518) (lf 8191093033839028895752) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 64328745918533) (lf 3522871)) (node (node (lf 46731190542357) (lf 9298194927933650157598) (lf 46731190542357) (lf 46731190542357)) (node (lf 565315) (lf 1062927585975828494) (lf 565315) (lf 565315)) (lf 8523751527) (lf 3506547)) (node (node (lf 1297089473536049176) (lf 9371981927318366765128) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 647239) (lf 882802292578353200) (lf 647239) (lf 647239)) (lf 2023655) (lf 878297595452440606)) (node (node (lf 3288719375) (lf 936838890433151012) (lf 3288719375) (lf 3288719375)) (lf 15101239449) (lf 3195139) (lf 954870336271843392))) (node (node (node (lf 9740061028098481635332) (lf 1035953268285292644) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12953526425) (lf 8707754990291166740488) (lf 12953526425) (lf 12953526425)) (lf 6913024071) (lf 3195211)) (node (node (lf 2080579607) (lf 810743601981456430) (lf 2080579607) (lf 2080579607)) (node (lf 56630687899719) (lf 882786899415564308) (lf 56630687899719) (lf 56630687899719)) (lf 62129722499121) (lf 3539325)) (node (node (lf 95119098552453) (lf 806241099449761800) (lf 95119098552453) (lf 95119098552453)) (node (lf 1513271053890756680) (lf 8707800059272789360708) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16980598971) (lf 954870334661230632)) (node (node (lf 62126769446953) (lf 135801498239024) (lf 62126769446953) (lf 62126769446953)) (lf 1794203) (lf 3260687) (lf 1135017070347386952)))) (node (node (node (node (lf 9518817198302440767492) (lf 1135030264486920288) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 417827) (lf 5682236760618164142088) (lf 417827) (lf 417827)) (lf 105785658228184424664121374) (lf 3309861)) (node (node (lf 9961593105864873598982) (lf 1008893184392282140) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 138550948823212) (lf 8707556835206096961550) (lf 138550948823212) (lf 138550948823212)) (lf 16174882985) (lf 3211615)) (node (node (lf 119857371898002) (lf 1135033561478299750) (lf 119857371898002) (lf 119857371898002)) (node (lf 1646791) (lf 8191291202118238208026) (lf 1646791) (lf 1646791)) (lf 9224480056518695862450) (lf 139651064135806)) (node (node (lf 15503515783) (lf 882803942785318926) (lf 15503515783) (lf 15503515783)) (lf 1531287650685190164) (lf 115457138711704186634616894) (lf 878307492130979886))) (node (node (node (lf 2483200005) (lf 1144052856904466556) (lf 2483200005) (lf 2483200005)) (node (lf 1564857) (lf 6051225685288554807304) (lf 1564857) (lf 1564857)) (lf 15101321425) (lf 3326257)) (node (node (lf 14027202705) (lf 1116987276192055326) (lf 14027202705) (lf 14027202705)) (node (lf 17114325179) (lf 8191237152325639897102) (lf 17114325179) (lf 17114325179)) (lf 139104396091627) (lf 3342701)) (node (node (lf 999903581552459926) (lf 9371846808334429126708) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1794255) (lf 8707755005684329529380) (lf 1794255) (lf 1794255)) (lf 16980549861) (lf 107214061027356)) (node (node (lf 19998916654) (lf 1112518860265586708) (lf 19998916654) (lf 19998916654)) (lf 14430036119) (lf 70926889590881) (lf 1135014320561684532))) (node (node (node (lf 2617319431) (lf 138550009004156) (lf 2617319431) (lf 2617319431)) (node (lf 3825639449) (lf 7305703361494888349704) (lf 3825639449) (lf 3825639449)) (lf 13134604257418382426148) (lf 3522875)) (node (node (lf 83418980732527781374738436) (lf 837764099965665320) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1728707) (lf 7231862348601457147924) (lf 1728707) (lf 1728707)) (lf 1648386740367179854) (lf 3408249)) (node (node (lf 319523) (lf 9372063014101892137072) (lf 319523) (lf 319523)) (node (lf 647183) (lf 891809491833110576) (lf 647183) (lf 647183)) (lf 1693419988264583224) (lf 1026927928028200990)) (node (node (lf 4228243471) (lf 1112518861339328548) (lf 4228243471) (lf 4228243471)) (lf 16711950537) (lf 3416479) (lf 1035935129564659776))) (node (node (node (lf 9740205152083657170948) (lf 774711505085333528) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11585104751532957909018) (lf 936823497874341896) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15503777959) (lf 3342667)) (node (node (lf 10671562903) (lf 1116988376643207214) (lf 10671562903) (lf 10671562903)) (node (lf 8486466157489772093634) (lf 8707863083279293595668) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16174948529) (lf 3277185)) (node (node (lf 6641602578041397330052) (lf 891787497708085256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 132505178546321) (lf 1062957272789778500) (lf 132505178546321) (lf 132505178546321)) (lf 16846250171) (lf 1035935127954047016)) (node (node (lf 1369155863667154990) (lf 999906875724562483) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 14698569883) (lf 3195157) (lf 1026937276360065108)))) (node (node (node (node (lf 1597573) (lf 1117018065000661092) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 7305550239107557474312) (lf 1466531) (lf 1466531)) (lf 123710025162911) (lf 3424553)) (node (node (lf 113811198713999) (lf 102266124582940) (lf 113811198713999) (lf 113811198713999)) (node (lf 4362592287) (lf 7674584203072756809742) (lf 4362592287) (lf 4362592287)) (lf 1117019166727536808) (lf 3375461)) (node (node (lf 1946378261) (lf 1135043457082949752) (lf 1946378261) (lf 1946378261)) (node (lf 14027399365) (lf 7305703376888051138596) (lf 14027399365) (lf 14027399365)) (lf 8121131093) (lf 878297595049787416)) (node (node (lf 10920724719606218145828) (lf 936847138313863182) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 2007253) (lf 140204243140798) (lf 1035935128356700206))) (node (node (node (lf 10000343173) (lf 95667175669788) (lf 10000343173) (lf 10000343173)) (node (lf 1564851) (lf 7674539163777948139528) (lf 1564851) (lf 1564851)) (lf 6913040483) (lf 3473717)) (node (node (lf 10403094675) (lf 8264925058224903012382) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 8191246159524894654478) (lf 1581121) (lf 1581121)) (lf 132507057823917) (lf 3285391)) (node (node (lf 4362330137) (lf 9150666030031676768320) (lf 4362330137) (lf 4362330137)) (node (lf 1925339) (lf 936838891037130788) (lf 1925339) (lf 1925339)) (lf 16443547829) (lf 116561319460892)) (node (node (lf 1450157) (lf 999897533902471194) (lf 1450157) (lf 1450157)) (lf 16711868629) (lf 70926889394241) (lf 954870335869190202))) (node (node (node (lf 4764852231) (lf 1008901983707070510) (lf 4764852231) (lf 4764852231)) (node (lf 8120705081) (lf 792708309798223880) (lf 8120705081) (lf 8120705081)) (lf 16443613413) (lf 3195205)) (node (node (lf 99516071190661) (lf 1116987276863143976) (lf 99516071190661) (lf 99516071190661)) (node (lf 11953868501719538221060) (lf 738671711339446292) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8657969261) (lf 3539321)) (node (node (lf 55528894308389) (lf 1112467182413004808) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966972615) (lf 8707863098672456384560) (lf 14966972615) (lf 14966972615)) (lf 2056315) (lf 1135014319085289502)) (node (node (lf 96768768655502) (lf 882803945067020336) (lf 96768768655502) (lf 96768768655502)) (lf 1117010369560772760) (lf 3178761) (lf 1144021520621748288))) (node (node (node (lf 7379454313395251101828) (lf 1144008873553674264) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12953542837) (lf 6051198666989325418510) (lf 12953542837) (lf 12953542837)) (lf 15504023753) (lf 3260753)) (node (node (lf 1677910025) (lf 963872586382098490) (lf 1677910025) (lf 1677910025)) (node (lf 8486466157489704943750) (lf 8707601877799440515098) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 111830139851395718072385586) (lf 107212988088350)) (node (node (lf 8412526040113556504708) (lf 936847137911209992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1080978823360086160) (lf 1062958372301406278) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1711436586065756268) (lf 1144021519011135528)) (node (node (lf 106114751783057) (lf 1062957272185798724) (lf 106114751783057) (lf 106114751783057)) (lf 15034171604) (lf 3375385) (lf 1135023667417153620)))) (node (node (node (node (lf 1335443) (lf 1117019164512288870) (lf 1335443) (lf 1335443)) (node (lf 11363716797751741530132) (lf 6051198663690790535176) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 8265145767599913156766) (lf 3195179)) (node (node (lf 9731956873) (lf 138550008840220) (lf 9731956873) (lf 9731956873)) (node (lf 8523341883) (lf 7231916388498450808846) (lf 8523341883) (lf 8523341883)) (lf 16846266603) (lf 3359079)) (node (node (lf 6375596059) (lf 9297969756748374245422) (lf 6375596059) (lf 6375596059)) (node (lf 13490495625) (lf 792723702961012772) (lf 13490495625) (lf 13490495625)) (lf 8389566517) (lf 954870333587488792)) (node (node (lf 11879653543) (lf 98415821193230) (lf 11879653543) (lf 11879653543)) (lf 14295802005) (lf 70927023841345) (lf 1144021519413788718))) (node (node (node (lf 1351813) (lf 94569275457576) (lf 1351813) (lf 1351813)) (node (lf 1564823) (lf 6493992579054663139336) (lf 1564823) (lf 1564823)) (lf 8634112179769926238370) (lf 3408183)) (node (node (lf 1220629) (lf 9371729702649489375262) (lf 1220629) (lf 1220629)) (node (lf 8657575985) (lf 8707800029585975410702) (lf 8657575985) (lf 8657575985)) (lf 1080994218402152620) (lf 3359091)) (node (node (lf 6510092313) (lf 9372062987713613070400) (lf 6510092313) (lf 6510092313)) (node (lf 6376005711) (lf 7305793455477668479024) (lf 6376005711) (lf 6376005711)) (lf 974951) (lf 136352529055772)) (node (node (lf 15906218149) (lf 891802890870874148) (lf 15906218149) (lf 15906218149)) (lf 15101255833) (lf 70926084087873) (lf 1116999922454822970))) (node (node (node (lf 13355901063) (lf 1026930675867746376) (lf 13355901063) (lf 13355901063)) (node (lf 12953526453) (lf 8707745983091911983112) (lf 12953526453) (lf 12953526453)) (lf 15369543845) (lf 3342661)) (node (node (lf 954862087250813074) (lf 8264925063722461151272) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 954873085387358340) (lf 8191147083631627206676) (lf 954873085387358340) (lf 954873085387358340)) (lf 8657969201) (lf 3391869)) (node (node (lf 10773348927598900822020) (lf 738665109102297096) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12396716473473078771784) (lf 8191246189211708604484) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 8523833403) (lf 878300894658461736)) (node (node (lf 1450033) (lf 936847140595564592) (lf 1450033) (lf 1450033)) (lf 6376087579) (lf 3326217) (lf 1026930679290298440))) (node (node (node (lf 1179780) (lf 9150368770466037219352) (lf 1179780) (lf 1179780)) (node (lf 16980074669) (lf 8191020979543525720078) (lf 16980074669) (lf 16980074669)) (lf 16711999657) (lf 3424597)) (node (node (lf 10268876937) (lf 1144016571477246010) (lf 10268876937) (lf 10268876937)) (node (lf 44535120453641) (lf 7674638252865355120666) (lf 44535120453641) (lf 44535120453641)) (lf 2056439) (lf 107214464483380)) (node (node (lf 6912548903) (lf 999897532694511624) (lf 6912548903) (lf 6912548903)) (node (lf 6107603027) (lf 1062971566440939614) (lf 6107603027) (lf 6107603027)) (lf 16980549869) (lf 116561320181844)) (node (node (lf 132504104607917) (lf 1062958375723958342) (lf 132504104607917) (lf 132504104607917)) (lf 1826911) (lf 3277083) (lf 1080981571400237142))))) (node (node (node (node (node (lf 286727) (lf 1035951072684589152) (lf 286727) (lf 286727)) (node (lf 132504104607889) (lf 1062971569863491678) (lf 132504104607889) (lf 132504104607889)) (lf 69825364451359) (lf 3178789)) (node (node (lf 1216014782356905990) (lf 9371954879332323426328) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 105565599989932) (lf 7231817309306648477710) (lf 105565599989932) (lf 105565599989932)) (lf 16711983273) (lf 3424599)) (node (node (lf 50031738724379) (lf 1144030865128407124) (lf 50031738724379) (lf 50031738724379)) (node (lf 14027399367) (lf 8707745992987516633114) (lf 14027399367) (lf 14027399367)) (lf 1859795) (lf 131954482741360)) (node (node (lf 15503515811) (lf 806234502782550030) (lf 15503515811) (lf 15503515811)) (lf 1531270608053633044) (lf 8658083935) (lf 139651064365182))) (node (node (node (lf 1409359877) (lf 1144046259834699888) (lf 1409359877) (lf 1409359877)) (node (lf 9002839869819446395028) (lf 8191020976244990836744) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8657838175) (lf 3211569)) (node (node (lf 114910844559503) (lf 774711505487986718) (lf 114910844559503) (lf 114910844559503)) (node (lf 17114341567) (lf 792711608333107214) (lf 17114341567) (lf 17114341567)) (lf 200119438671981) (lf 3244397)) (node (node (lf 122606218076303) (lf 8855446057362144362542) (lf 122606218076303) (lf 122606218076303)) (node (lf 745551) (lf 882795695508586532) (lf 745551) (lf 745551)) (lf 16712114405) (lf 1135014318682636312)) (node (node (lf 11879653513) (lf 1112496870032703508) (lf 11879653513) (lf 11879653513)) (lf 14967038163) (lf 70927023743041) (lf 1026927929504596020))) (node (node (node (lf 1105927) (lf 102266125287482) (lf 1105927) (lf 1105927)) (node (lf 1515577) (lf 8707601867903835865096) (lf 1515577) (lf 1515577)) (lf 59930162274341) (lf 3359035)) (node (node (lf 46732801155093) (lf 9298239963929923944478) (lf 46732801155093) (lf 46732801155093)) (node (lf 581699) (lf 6051225691885624573972) (lf 581699) (lf 581699)) (lf 7584145455) (lf 3539315)) (node (node (lf 1297089473536032792) (lf 9372026963314640552008) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 5302181903) (lf 7674737344151785357360) (lf 5302181903) (lf 5302181903)) (lf 2023639) (lf 878307491057238046)) (node (node (lf 401455) (lf 1112503468176310308) (lf 401455) (lf 401455)) (lf 16711852233) (lf 3260675) (lf 963877535526600768))) (node (node (node (lf 9740205143286557491204) (lf 1144039659342381156) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16711688377) (lf 891787501600555016) (lf 16711688377) (lf 16711688377)) (lf 13208400238163494748198) (lf 3244363)) (node (node (lf 5838675991) (lf 900815594529030190) (lf 5838675991) (lf 5838675991)) (node (lf 56629748359175) (lf 8707754996888236507156) (lf 56629748359175) (lf 56629748359175)) (lf 70926083956785) (lf 3359103)) (node (node (lf 125905692598437) (lf 1112485874110955528) (lf 125905692598437) (lf 125905692598437)) (node (lf 132505178595473) (lf 936856483223175236) (lf 132505178595473) (lf 132505178595473)) (lf 17114816747) (lf 963877533915988008)) (node (node (lf 1369129474381430824) (lf 891820490371940420) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 14967070931) (lf 3293455) (lf 1144024269602144328)))) (node (node (node (node (lf 1106053) (lf 1144037463741677664) (lf 1106053) (lf 1106053)) (node (lf 417811) (lf 6051171642093026263048) (lf 417811) (lf 417811)) (lf 105785658228184424395685918) (lf 3326245)) (node (node (lf 87420906365063) (lf 1144001175226662940) (lf 87420906365063) (lf 87420906365063)) (node (lf 138551351476396) (lf 6493992582353198022670) (lf 138551351476396) (lf 138551351476396)) (lf 16711753897) (lf 3277151)) (node (node (lf 119859250970779) (lf 1117024660526923888) (lf 119859250970779) (lf 119859250970779)) (node (lf 13490512009) (lf 8707800036183045177370) (lf 13490512009) (lf 13490512009)) (lf 2007157) (lf 107212584484888)) (node (node (lf 8486285992611741450374) (lf 1112496869630050318) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1745107) (lf 140204511772894) (lf 900827139535339566))) (node (node (node (lf 4630683653) (lf 756688309945958424) (lf 4630683653) (lf 4630683653)) (node (lf 1515687) (lf 6493947543058389352456) (lf 1515687) (lf 1515687)) (lf 15101321425) (lf 3375413)) (node (node (lf 936845489248256136) (lf 1135001674701570078) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12819226783) (lf 8707745986390446866446) (lf 12819226783) (lf 12819226783)) (lf 132507057873069) (lf 3162479)) (node (node (lf 999903581552459918) (lf 9371846811632964010042) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1925327) (lf 891802894763343908) (lf 1925327) (lf 1925327)) (lf 16980549845) (lf 107214463729692)) (node (node (lf 19998916642) (lf 806241100657721370) (lf 19998916642) (lf 19998916642)) (lf 9076798001593970114710) (lf 70926889590849) (lf 1144021519816441908))) (node (node (node (lf 4764803079) (lf 139649520631934) (lf 4764803079) (lf 4764803079)) (node (lf 8120639541) (lf 7674638242969750470664) (lf 8120639541) (lf 8120639541)) (lf 13134604253569890156580) (lf 3350935)) (node (node (lf 83418980840614172431630340) (lf 900814494748966952) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1859779) (lf 7674584206371291693076) (lf 1859779) (lf 1859779)) (lf 1648379043114500142) (lf 3424633)) (node (node (lf 15235063971) (lf 9372081028500401651824) (lf 15235063971) (lf 15235063971)) (node (lf 14027448519) (lf 8191291214212866113584) (lf 14027448519) (lf 14027448519)) (lf 1693423836756623416) (lf 1080950779504255006)) (node (node (lf 385039) (lf 98417297588260) (lf 385039) (lf 385039)) (lf 15101141145) (lf 3514795) (lf 1080971125838446656))) (node (node (node (lf 92919001325703) (lf 8412471985918548705304) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819325083) (lf 8707863076682223829000) (lf 12819325083) (lf 12819325083)) (lf 1108012517094375590) (lf 3178833)) (node (node (lf 10671546503) (lf 1135002775152721966) (lf 10671546503) (lf 10671546503)) (node (lf 7896134315035445444742) (lf 7231862351899992031258) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 132506990543024) (lf 3309953)) (node (node (lf 8412526040113757855906) (lf 891811141637423112) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 132506252353681) (lf 8191291226307494019142) (lf 132506252353681) (lf 132506252353681)) (lf 9372081034554964132026) (lf 1080971124227833896)) (node (node (lf 11216124835161333678120) (lf 999906881429028932) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 16846119067) (lf 3227925) (lf 1035944475614822484)))) (node (node (node (node (lf 1204359) (lf 1135032463510175844) (lf 1204359) (lf 1204359)) (node (lf 1466515) (lf 7674485120582419595272) (lf 1466515) (lf 1466515)) (lf 140202833862815) (lf 3457321)) (node (node (lf 927828394321764486) (lf 117659287601180) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8523358271) (lf 8191093037137563779086) (lf 8523358271) (lf 8523358271)) (lf 1117024664419893416) (lf 3391845)) (node (node (lf 1302559) (lf 1144050656337707128) (lf 1302559) (lf 1302559)) (node (lf 114912455598217) (lf 7674638258362913259556) (lf 114912455598217) (lf 114912455598217)) (lf 8121131061) (lf 878300893584719896)) (node (node (lf 10920688686960707141640) (lf 1112503466699915278) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1745045) (lf 70927023841401) (lf 1080971124630487086))) (node (node (node (lf 11074084997) (lf 94568604368926) (lf 11074084997) (lf 11074084997)) (node (lf 1466535) (lf 8191047997842755108872) (lf 1466535) (lf 1466535)) (lf 15772475619) (lf 3506485)) (node (node (lf 10403111059) (lf 8486285987109820284958) (lf 10403111059) (lf 10403111059)) (node (lf 4362592305) (lf 8707754993589701623822) (lf 4362592305) (lf 4362592305)) (lf 139104396091565) (lf 3309935)) (node (node (lf 6509813785) (lf 9298239982621621616704) (lf 6509813785) (lf 6509813785)) (node (lf 128657491869890) (lf 8707863092075386617892) (lf 128657491869890) (lf 128657491869890)) (lf 16443416757) (lf 123158389325852)) (node (node (lf 15906250925) (lf 806241101328810020) (lf 15906250925) (lf 15906250925)) (lf 14430150809) (lf 70926621089889) (lf 1008913531397734458))) (node (node (node (lf 9597689991) (lf 1026916382216585262) (lf 9597689991) (lf 9597689991)) (node (lf 3825541145) (lf 7305793433487435923464) (lf 3825541145) (lf 3825541145)) (lf 15906676933) (lf 3227973)) (node (node (lf 117110136316053) (lf 1135001675372658728) (lf 117110136316053) (lf 117110136316053)) (node (lf 11953940559313576148996) (lf 7231916391796985692180) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7584194641) (lf 3187075)) (node (node (lf 10773132748219717271556) (lf 806225706286743560) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893165199) (lf 999895882890199088) (lf 13893165199) (lf 13893165199)) (lf 8523849851) (lf 1144021518340046878)) (node (node (lf 104465417232526) (lf 882802291974373424) (lf 104465417232526) (lf 104465417232526)) (lf 1794139) (lf 3211529) (lf 954873085252239432))) (node (node (node (lf 7379454317793297612932) (lf 7084333434206809341976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12953542829) (lf 6493920524759159963662) (lf 12953542829) (lf 12953542829)) (lf 16712081639) (lf 3293521)) (node (node (lf 1677893641) (lf 1080966176693944378) (lf 1677893641) (lf 1677893641)) (node (lf 1646665) (lf 738675009874329626) (lf 1646665) (lf 1646665)) (lf 2023669) (lf 107213659177000)) (node (node (lf 8412526040113757855876) (lf 936823497270362120) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1080987069898670224) (lf 8707863116264642429008) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16980599021) (lf 107214464712756)) (node (node (lf 132504104607919) (lf 135802840416324) (lf 132504104607919) (lf 132504104607919)) (lf 16913268954) (lf 3162395) (lf 1144030866671910996)))) (node (node (node (node (lf 1597587) (lf 1135033563021803622) (lf 1597587) (lf 1597587)) (node (lf 12416622757) (lf 6493920521460625080328) (lf 12416622757) (lf 12416622757)) (lf 9371954918371161129118) (lf 3244331)) (node (node (lf 11879456911) (lf 139649520484380) (lf 11879456911) (lf 11879456911)) (node (lf 4228243487) (lf 7305703364793423233038) (lf 4228243487) (lf 4228243487)) (lf 137454793089250) (lf 3408231)) (node (node (lf 6375596047) (lf 7379562416274619760686) (lf 6375596047) (lf 6375596047)) (node (lf 1712329) (lf 7305793448880598712356) (lf 1712329) (lf 1712329)) (lf 7852564565) (lf 1008913529116033048)) (node (node (lf 97318121808009) (lf 806229005626982420) (lf 97318121808009) (lf 97318121808009)) (lf 1761367) (lf 70927023808625) (lf 878307492533633076))) (node (node (node (lf 1613957) (lf 783718703803252776) (lf 1613957) (lf 1613957)) (node (lf 2023615) (lf 7231862342004387381256) (lf 2023615) (lf 2023615)) (lf 1876069) (lf 3424567)) (node (node (lf 46730922074131) (lf 8265006123018195828766) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953575601) (lf 936826796409225230) (lf 12953575601) (lf 12953575601)) (lf 1135039063399415980) (lf 3391859)) (node (node (lf 1297071879068287000) (lf 9372081002112122585152) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 663631) (lf 7674728336952530599984) (lf 663631) (lf 663631)) (lf 974935) (lf 138551552344092)) (node (node (lf 15906218149) (lf 891811143516471332) (lf 15906218149) (lf 15906218149)) (lf 16711868569) (lf 116061638510497148659695712) (lf 1135014320964337722))) (node (node (node (lf 7305658333200028598407) (lf 1144024266179592264) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416622761) (lf 882780302345797640) (lf 12416622761) (lf 12416622761)) (lf 130307497435301) (lf 3162439)) (node (node (lf 7822230218758660702340) (lf 9297942731852075089960) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1026930679425286276) (lf 8707655917696434176020) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7583965233) (lf 3416479)) (node (node (lf 10773348927599102173188) (lf 806234502379896840) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1513262256791076936) (lf 8707755023276515573828) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 17114833147) (lf 878304193193394216)) (node (node (lf 35737416622121) (lf 999897535378866224) (lf 35737416622121) (lf 35737416622121)) (lf 1827035) (lf 3162383) (lf 1035937878545055816))) (node (node (node (lf 11543904388) (lf 9371729699350954491928) (lf 11543904388) (lf 11543904388)) (node (lf 12953493677) (lf 8707529813608332689422) (lf 12953493677) (lf 12953493677)) (lf 16712081637) (lf 3473749)) (node (node (lf 12416393353) (lf 1144024268058640456) (lf 12416393353) (lf 12416393353)) (node (lf 44535120437257) (lf 8191147086930162090010) (lf 44535120437257) (lf 44535120437257)) (lf 2023651) (lf 109964250185800)) (node (node (lf 6912598055) (lf 1062947927477813256) (lf 6912598055) (lf 6912598055)) (lf 14430150867) (lf 16980549869) (lf 125357413204068)) (node (node (lf 132503030833297) (lf 108863664685126) (lf 132503030833297) (lf 132503030833297)) (lf 69825498701915) (lf 3178785) (lf 1117010368419266646))))))
set_option maxRecDepth 524288 in
private def p20967 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19b262dc6bf0d3d31560e781aa97e71adc2674bb9816a04325bfc043073a0b82377c049010d1bb602480888dbf0d5c02d809a8dbb2e2c36cc1c501151b5e0e281ac8da3072426846c9861a0bc2363c04918a91b160e280890d87001c0d546c1838a2e3a35dc049174509a602b826882ef0cec0bb46938a7e2fca33ec3551771119e29e846685ab0b1416a42d9858a0b6216bc2c505ad0e8629f83a08ca314fc5bf454b8a72152a2a6c5390a990e8e29f83a28b1b14ec2c642eb858e0baa10dc20904350ba616382e88c9b194432646198ca21862333c6d10ccd17ce36885f28c9f1b4433e45cb8c9e172a311c64f0c45183e327860e8bd3193c2f446438db2190a2e2c6d90b89182636c86088d131a4c34446818d261a0234cc6bb0d311afe36f86be8d6b1b7c36e46978dbe1a5a324c6df0c911a4634886ee81d71ad407546af8d6a1bb2330c6c90cc118fe36b863e8b871b5c2e1468b8dae1aba335c6d70d1513d636384f48cd31b1427a46678d8213d2332c6c309e90ca633483288cc7199c19446438cca0ca2320c66b065118fe33183288453190c114463d8c8208a22f9c63f0451171e31e822881d717cc075400d8b8e00322e2c5c50019172e2e5800c8b87170c0064b8f868e2e3a62cc03905bd2eee2a18bba85eb0b2c17a42ed85960bb22c7c5430b1d092612a824884e7084c1394381859a0e0205dc217017505962a2816488df151423742f385960bca177c2cb05dd10f6167843c85b70b2416d42e185920b8216fc2c905bd054610a8150875f151c1d74c15859230525d8c2c917611a3e35a868e98af19542eb45df8dae177c62ac1cf0111312e1f18c4a98a70b2c1818c1497df0d545f74c51865a0fd235bc6910d6d116e229845b0a19313e164839305c131362c384d09723095c5c84b95976a12922eec64f0bb905de17e836082df08a427a8b950c79004e0bb801302dd048e091824498970f842864b6f868a2dba322c2290ca219122fcc6d90bf12f1e164831d00722f1a16ec2c905b93126164804505bd311e3e487d50b421f42622c3df07e917de2fb80cd0dae17aa621c45d02e518b6327862c97f710ac5fd46bf8d7e13d2620c03b016a0382352c43f094917b635286d90ce101b61c183f880d71b642f6400180da000403545ef8d9217ba343c6d10d0d30fe0c081d2827f04fc61ec5f70dae17fa61dc057013a026261cc0570066027403a46058cf2193c3024b6f867e0d245b74c378d46129a61ac0b5022130ce19b8c31859e1432617c033015601f2616c1c503d92ffe5d586a2864f0c9c5ff411387d6044a615c39307e9180635a86008c37186c36b86249853015c04e8096984f0b2401f845d05bd309605a894a984702d41f5810c984318ac33b4c1f8a8e150c20d45fd8d6a17f260ec217042a008a60dc19302ad30662b884a68c571a443154c178022020a60ac043073a0b72355c6910d55304e197833508392f562a182ad17a9164e2a185929823019c607c5df0dae1752336c66d0651303632a86708bb31b242ec4c0b8bc2302636c86a4980f0a9c13382c0980b06940b6426d841604141364c03841609b2374c231045a04a2373c6e90dcd30061ee8121021108f611e82c097ff02cc0844bfd8bc2195636c865497f70e5c1fa4bf98bce022a319c6d10c652fde063821c8c8f1ba4323454f8a72153a318c2af03a117362e6863104392fd6228850c97e703a41bd83a297e32f7c10e4be18412145c5f04bef875610725f6c38f0a192fa615282c097c314e41278be097c706a411d82c08d0714e428a8b7f0a9a2fa43414b91832a08a45c886108c7314e45f145d18ba218e210ec20904392fae2a18bea8cf71b7c33d4beb8abe163a5f4c6e90d952f9e12c853917cd185e35d86168c77084c2b582728ba708a431d85d30d961532367c6d10d9d2f9e0cd854d17cb185c35d86d297c718c42e686cd0a992f862a6821b17bf2f5c3664bdd856604a2097c39701c104ae095823d025d173e1bd85cf0d020e225edc2a705812f6621883f48d7b174c35e84f48beb075c2fa4bd78dbe18c25eac56b0b252f4e2e9863b0451185636886148d3b1ba434e45958a8616525e8c535044d2f3e2af85918a8616425e6c543056216525e5c43106e12f2652182f9147d2f1e1c982dc978b084c2a1856b0a19089e1088226978710841fb4bc186de0fda5dfc0fd00ed2ef634e86e90c21075e374868283ab075411d81d6929b19642f8c6b50be1252e1f2810c926b24d44a5859d12992eee153859297730eac1774bb7837e00f403f4bb58d4e195e3648656874b14fc1d24bb3807601f25d8c03f05bd0bc616582f0975f00fc03f4bad836601fa134c097013201d403980f1055e09a40c14bab8dae186a5d4c2c5088e0b5a310c2c5088e00c416b45c98b9218825d3c031058a0b5c0ae8ba58cb61836348860c83b70d4c0ed461d8db218725d1c1c901112e860448b85970a18725cfc35306e92e76018819305f62e6e02780689733071c0d54b9784ca0b025cac6df0d7d197e36b865e972713642524b918dd218ea5c7c05501112e36159855f11012e2e36b85de97131b5c2fb4b878bf22e1636c85e08c171b243054b8386a602625c0c51b0ae52dfe1bd83a09103150c20b8592830715140c1824484a7150c0b2c18b08dd05860b081650045092612482531101) (ReplayFast.packedGroup 6 0xa6c3224da382fa119e21a84669b430cfc26b83629a970d1c6a546eb89d20dd2111c33f06c1053e375858c802705c4009814f044614325d4c0311752196c2e486ab088e052c5d381af0952086413585710519365e0e08080975b02b45d64d77885e35da696c321006602ac1a78d2d1b2d0c6e019831a9b3f13941b18d9d8bda1292187c02b05fe0b52039cc3b061e01ca6a5c65f171601546a08087073e352a6cdc335095a0fe21b9c34f08620c1c1b94d99809e0baa036c57100d90c0618082dc9b2f0c2c05583729893016c278c2cb0cf90e361828c48870f0e3427883868ca303a43284d95869e0d441d74d938b0e13326c8c6d50a99363e1ef83550835363602483411a1b34340334d8b9a0e0d8a6c4c04f05f6019a6c3c04d17a536160ca8be50a99360e1bd83889b03139c1b2416f886a05ba6bfc05b06ae0bba6bec5870b8123c60aa88f0985b18ac6164d7b8a9a1a5c3664d7985fe0d7a6bbc35106e535d619f84df06c135ce365854a9ae30d041af4d6f82421bba6b6cbb3020135ae20b8d6985661652364c05b0d9131960158c651acd357606b8d5c9acf0bfc01580669acb0d040444c118682012460880889ac7261c024895e98f3084410b8c789ac300ac01489b88ceb194c16a45fd8bfa19d26afc67106c1357629b82269ab70d04045408d80aa0d1c0464d5986820d826abc02f05a9336628b8cd89aab191c36d4d5386760d82600c055009229325c3cb871801354619f863e9a9f13941b14d4d822e0e7c2074d4b822e10726a4c05505d53306050807c81f70454660407380e601d40c080fa999300cc6644d4786a60dca6a2c5870819350e0da80809a8301541744d3f809e0ba22f5cc0d05a90c9e07b8115016603342f58b8b17120c9a69ec00f002e0f94088808304fa0fda69dc6170cc934e60be81989a6f018c5f3456388262eea0c2c023183a061412245618ac2158c19b4d35801e00640ba4d3385f20d7a698c5170a99300e2ae8c029a5f016c1ab80989a5b016417783bd00e534ae1588bce9a5313940bb4d2786820d8468380889a4b157c2c94d2389d20dc2674c12107ba33a40434d2199fa05da68fc1b3010530de1fa83fb07ae15c431f8c36975b00f45d64d1d865e304e609841b0566164268dc14d02fe06aa31ac6170c6933366668bb89a2f065468b844c99f70f7c67d4d1987ca0fd268bc6970c2534561e383f49a2700ec0414d11804e328a687c03f0372020a686cd0106bd342e1f2811099c70b1c6714c7598ea1752283c507093d342663a866e9a0f17a433c4d058c7e19ba639c0b318e5340e67f860f8c1e1ab2680c5dd0cf133fe0a5815a99fb19843394cfb86b2107267ccc09094933de01385d9194533d65c5862499e70d2c08f808a99bb07145c58bab19b933c630e8b9899df005c03b4ced87d604c2675c5e10caa0b52674c5e90cd92ff6015834705f61bbc5fe82d699cf00fc1814bf3838e19065f9864099cb001c034488b823a222a5d2cba502b5338e1a2864298c7318c2524ce18062111c16c4cbd80aa0d1c0434c8f869632c42f083dd058a190a5fdc3df17f509061208130863b0c746474c2980760c6465e430f98520abc61d4269861e0d5c02c82f104d20bba66fc05905960c3c33e4cdd8d86336e1a68ba299b3093c2a54cd7806601f266ac43705e917160a585c499a70fdc1fa852f0ac21432668c05b190f0b2c643410981660422156c56b055a1642667cb8b1296045c3774ccd85560442665c1cf17432e8462a4cc9815206e403f4cc7839e31545c28b8e998b133c661c6b70bcd0c9e02483269983009c0248ca30bae17542fc8b8b064d0c0e1c9830305b931ce1638055023617146394439807e0e4c18c82dc82a3061c21c8150997f111c5c940ff88560fca07dc0ff01f60912619c3df0d0b10ac1fa83f7072a0e3c2bb8c9918651a0616987ca88a713bc24c439185ba0b7c2298390824b18bc10d4109823a0f740844123824a048a334c6810cd10e861bd83a1071219ec3424cbd87360b7261ecc3d028132ee5e98611033532e65c2808a994f047c6534cb78c0217925dfc035177d32d65c58ca6864f046c1938086996702cc0664cb1869a047c0434caf816a00d4656c39701fa036a655c3a7070132a61c982dc994f073c0454ca58092019a651c0f700cd32860e28c6e993f325c2f04c9d837e326e01e808282c7058c0114c99893a126c2864c978c3a31560a58c5481c7038c0ab4c959896143424e8336981f1aec607806499230d2c648445f88be3122071c21901bb038c00880dc992711542288c4b07ee0fd42bb8bec992304840434c8f88ae3162646c457189d322e18282de97eb11545fa4c8985621642643c30d0cf932165c586ba8d8f0d343634c83865e12f2640cb8b18ff073c5c746bb869a1aea194c5fd06510e6662b82d487230e441cc850c98fb11640b84c7b8cbe175263cc03b01c131de223814b09522ffc0d54663888e02cc162814b065219b433185fd0c1e195c084815d01920b62077c0ef004531d65c5808698e717840434c71811a2e140d54c4f807e313a637c14b03550c6e18d82dc98db01640114c6b89c6129a634c3ab05d9319e2f08088801718740e28643001606aa632cc5705ad1b5e0e28ba10dad318e31f86a298bb31740d54c61839e317e0a5844703562ffc2524c5d8c46)) (q (ReplayFast.packedGroup 6 0x133c3588c090c3a12945cc843f0292087c0b9497392e625dc2224e4d81ee0512087c3e5021d392e1d883f89a7731bc5ff8cbe888b071c26c82c50692190426783d907b61ac435c8c090c3a18b465f84a5173236dc0f584450882053469d81989c93391c7204e43888e1292720c2ff06ae0bdc02d82f108c6390452984d7067e321c5288da71846161c52a4e4185fe0d5c17b805b05e2118c7218c8709be39045374e4380b6321c1ab805b05e2118c721833f09ca0d5c02d82f108c6071c26786b1181232fc4208a449c8f0bdc1ab80729c8b302465f4e4389ca390619e8da70cee1adc71fc1c7099d01ce02b809d006601ca71ec191057a07c26cecd9d1b4d38ee71c83f50b02312a71cc3f707f60e546254e3787ca30d271ac335097d38ce2a2854700b60bd26cdc4c31b361302718c33b067a298a717c1b71c2938b61a28d3e9c1b38341af4e2b867a032e1ee863e800b03dc6888005019538a610882130519389e10b82130221389617c83609aa70be46a94e238b060f9421883f68dd702943754da7884a369a710c3350981387e17b84f08cf313ac70a46238c4619e270ec015004205b270dc32f098138661c783f89b9f1a2c3374c4d86923132375c35306461baa5d2c031174933a61a58ce898e70d1c639439186320e426c9cbeb1b9d32e60e78cb89a930d246c94c6585fe3192368c4d90da1306e0148c1a9a830d1c6a04bdf849e2f7a2a5c5ab0a9515b6289854c864f009c193443b887615b22c6c2970b1934c61a38d4884bf0a7412f4cab849e34c2601c29d18050f9e1f38caa972b2e5416b42dd807e0b726aec2611ab9385e19784be9c2b160c2614e13836e1732708ce0d06c1383e17b8d749c1b303416b4dc5839e3712705c20b041a06ba704c0ed0261381e15e81ec8b97160c701456d8ada127a107c341058a083c106804905fe00ac1b085cb0cf1316601f8082862f0c5c62c4c1b841a082460d4e05809e359a6ccc33b05fa36626a3c4311a8d03fe1ef80fe9c070f941fc4e01838201fa6ffc351179537f621883789bf7047c6fcc341196932b607e8cac8bfb0d7c2fe81088dbb1b743374df786aa0cda362c66f171619c430e86c49beb027466b4df3863e1baa6f8c0d300450d7e19e835e9bdf01246584ded86a61af618f8bca86ef10c41bb45738d7a1b6c2b94deb866e30c61668c309bd334f46434109822a0422659c0f7022a32ca6f3c699089d37961898bb08c53071c67f81eb0c1618a26f1c34f1795378619f8ddf89ae0d82613c315184d37760c9883c9bb70ec417642df807e0c5422b82de85b7115c16d4c0f8326303a5d2cba505ad32860c98049005232821afc42506bd350617d8d40995300fc6544dd9862630526ebc34b010d37560c98049194301a42eb861d1941374e05583231aed371608f8cb897bf37145ef8cd89ba302d40854dcf8b2a2f54153828a9b9b15642b9454f84b2153a6e5c6470c5d3726031819a8a9714442a54dc78a3a08726e2c517043516362ce85570b19370e15482729b83152c2b98dbf8d6a1b3265cc34d197231526dac34d1b69097e2ae858c80a7097c29a8169044d014602880530be536f614283f898ef073c63b4dab8dce18422e6c583097d01ee2e6807b185e2972677c0ab1b550f4e1cb83d2995b00d46778cac9b77022c67a81ec98430af41b18c2103d936e6210841e9b6f07ac12881ec9b0f052c5cc49f18b0214320abc3df06a2055a025c04b1b0d07be02d802282af10b420f407b80f62104592407b80f62d0c0c98157155e134c35d81c90bce18ac4f881ee9adf064c4fac6bb039227d2697c34b1add328e0e28c81974627d667a81ea82af055c4fa843116c927d603d835b09dd27c615e8b6c82af055c420c03d0376020a33ec03d037601fa0abc07b02ae19f46a384ee8cfb02842e6c07b09dd0d966808364840b013c17e820486db0e7c205415782ae0c7c6404205840a05da0abc48d164a0bdc03d8b4309a627d44f885cd06da055c5b245cd85ee00a403d8b430326134c420836916ca0d9433985d900d201240278aaf16be34bc0e185de82af00a40c983650ce219dc33986090c5617640f8806900020aec15b80070096013407b815702b6171c29085cc8bbf064c0fcc14b03d6189c30e81aa8147052c2678db1035501ee2ef807b05ee13b45b281f90cfa2d7c17e8a5d014636da33ec4ed16ca0b2c03d82f70bbe016c33e8b69067a0d5c178846309a6328c5b6858706c6308e33b86b70999177e2768b6509a62abc6118a5d1946177a634c35518d136d66da8088999f0eac6c745df86820d8c02485df0cdd328e2768c819b722d92611cc23155d01d602c8074984701ec17b84ed16ca07e426980a9006601d402c8b5f16da10a41a08363190219ba03dc4ed16ca134c0da807b00220094019803b14ba2b8c040809f155e0d0402480fb19462c1c66785d480f701ec04f8aaf06820d8404f8aaf0cde19cc5c585d9184536e62148b6c98eb31d40334c238152297402486ef1962344408b811b16d22b8c6118b069b6f015c01980749b530d3408f85871b5232c26dac5e70d6e13426d9c4cf1b63188c35c430b869e0c2c6d7c05905e136b61a0804906c20816680806883f308140fc80809b5700cc03f4da98bce179435b868f081e0e7c266846305d9369e19e83629823073c6084da58416) (q (ReplayFast.packedGroup 6 0x31ac59a404b800e011c0278b2906ae0c3417884d91732071c1a484631b65001607b802b0552042408a83850bf604fc2ec85ef05760adc688800500960492071c8411666052c0718cf10bad038e2ee8ae902960e5c0c9802b000203cc071860717562e622eec19301ee00044b985d6827f047409f810888eb0bbc222c47505e901ae220806b0b822fec4208445159d17060158621088e064c32e8ba50bba3392222c0f7088a19742ee8d110002013c0c98cd11651111601585c105a901ae220802b08562fec57480f710822ccc0c980010bae1754035865f088a2c3c0938cfb073e0eac7168b70888b2fec57480cd81ee045405985c101991106222803108811116222865b14d6293c420886f14851116535862108832104521435d854e165207acdf500e60cfc07a412389ae0d7207ac4451bbe111407a8123058a19c43378655061e0e0c220464187ca0b8a220c4d718121104171412389ae190452881230ce219543108669908228f2320c33f09ae357c26b865518122fec50f8d570706171a222c0f514a619045a5805b088a0d5c02d833f0ce219bc32a866b061e0e0c643830d16aa0bbc212839f043e2c043548d1915be0ef45ac84ef01ee136c441464181ea210458d8a530c8205dc26d8b588c83013c19f802b0ce219bc33986550cbe19ac2ec830f05ae34fc7028d11070611240738adf0c822d5421286a916b22c042c3811d07ba1032320c3fd074111161af8c8716a903d607a8d7485c730641fc40f581ea0b8a220c3d71aa10b8e42084451aea00ac16286710cee19cc32a862b0d6e176418782d70706147c19f84df038e38fc26886430ab60f5c1be844105c607ac21a853d0326368c4e48c5a8883190407980f70882344c1fc828501b91906702800103262cb2220cad3173a2b9a07ac4450ce200ac32a82d708820c3c28f86730bb219dc35b862b067e03d22e3c3df085630641f944459082171c0d6895d12c21112306c2bd1af9171e4bc8a468b870dec3348d82817f02fc2e141ad89ca18320d5c3570d9103d632a830f0c3a302427282c5038e382c0d581ad1c7e190c2538db703da346c0038559052214f41be8d670d7e03d42e344459aea19bc32f86770ce20cfc27284450caa18843204bbf8c1e196a4b7c62112de196a5dec44717492986108821502e527ee1928c3892f335d44bbc67112e718746c34649838631ba2c6c325177d1116315833f0b1a109422246418d6e18741628643038e16345cc84d1000e1014174460d80620d762238b9482470cf4212835c80e701cc09183430c1a25e417d89fa8c1b0bfc17c897086870d5c719412380e6150427f84f70a8a0bdc1688c39034a118427784908163340c252407380e6196c35581231bea02c450189dd12ea0bec4fc82cb00b6307465f803d138502c66fa812300e6196c058864906862104306897305f619045944973948625be018886f888e183e355860f094919060158193088e33fa2c6c4d90d6e18ac35581c7094e134426781eb03da36dc2c68dab1a71183e2e4860d19fe078463741239bea048c30746298852299a307c2ff05f2183a091cdf51c8101ce1688073047208ac11b84fb0a12048c50189dd1bea25d417d89f90596016c60e803d0076270c23081a9135204040c9844701ee21ba091c2f705fe0be4091897f12ca25bc27282cb00b6321c60e897d007a369c4af8e450ce1048e28484fb05a2015c09189fd013a00cc61c8c1d034a26fc23084470e09048e02b82cb00663072039c0b100e637d41a181230c820bec420862916511abe0e384d08c830d0c09182d114c221045e4862999c217061c185f686872dc417d8a6a8247192416882c51082048c2e082fb179229a451a8031088e0d0c1ee862918c517065308b290056064c2238cff0c161a9c3208e4282471924168812305f62f245348ce106860e0c2e08a250d5331041f28dbd1a2517061c1844700620b141f28d1907f210842b88a6d09c60af425586a70d52182c30086af0b82052c631815d080e0324063814082472984594819319c2111c1c183e507f215c45b984e3057a048c255408f802e252c047807c8c93293c17d8b468c83138c5b9462987ba052c065860718ba078467f407381620bfc17c80730c1f299452681e708d917de2158c44865319c43588da10bee1342039c2f706520d6403945f78b0a36e2194c2f905fe02c46fa8a65149a38c4531832908db2104520444589ca071c2228d9f03d636dc6d18bbd1a710ca621284471b3d056e0188447197e183c0ad40b180b639247238c870161079e0e38d3a816302c40f342a981ee042408a80b30bed079e5358b51038e2104599819318de2eac31281e7057a2dea10fc11d07ba102a0a4c3dd06520422091c1f11812189a058c35705ee016c17884630162048c26a8b5282472d3c4208b17088e1294351868b1a922d4a058c2f706ae016c178846d016229a4091802b09b2064c22386288247210459840cf8c92171a058c46312e602c41a484d9058a071c42084cf0c821ac41ee8c09197e2bc2058c34909b2118c091809b0386074c26782a305521ac435c8c0900d618b465f8dd10056129425381eb05a615c4031810b05160a2405881bb0432033c567412388c6048c0a4834909b2071c26786b10d7230243168cbf03da0af459a4149869200f40d184d9038e) (ReplayFast.packedGroup 6 0x8ac11b806703ba21040d484390a1213ec108886d12be20f44228155109234c4230486d90d208ac11b806703ba21040d484391bba26e417f8d3110da272c4f9c9871ac626d627281c51a4d26ce17f81ac935712e423048698872019c0ee835b015e26ac43489b312d121a64d581c100ce0d6c21c884103ba02bc4d58079136a064c6b08211042e00144f9886909ca31e406c8205076e279c1e48d7e936b07744dc89b3838200124d5c06703ba08d4115821304220b041434869847208ac080823703ba06a44dc8969134a064c07b88691a66267e08a89b090db08ac11b806703ba21040d4843906b6085411c8217000a27cc4dc896909ca064c0148759040a279c02d8023007604044d280f710d9264e5c28c6e85bb0bf4631410f89ca0812044c1c5107d019e033810f1a62022416e819f130e02a4284850b09f614144ab899313360c945e3898d08c20be4223885c92b70b2401f8c1c85bb02244cd89a1130e254c16e82f705fe32a44c642dd92a608dc10a8239042e378433886730caa1764310898d059200fc011804700be34441828c151309067e0d9819e81130b7411a82391a6634e4094899f011217544d58c3b12b526ae699804901ee34446b382f7195226c2044cd331a72267c1a08b8b0cbe26ac08f89b507be30ec4ad8049011210ac5f789b305fa36642638c62935732f437789b312b6255e019888c85bb08d411c8103025208dc11589571a7226ac16e897f187702a46a142dd81f60c9c17b82ff07060b744f949a1836600f463a49578236350c42081b50152344c62c8889022a255c4d289a105fe2ea24f8c14b005a31ca4f7c66f1b41044e1098217022e046c08f89b1022627ba4d7c2150422310a4d1c5c918a9067e0cf89f0821f3114033c10f00ce30ec4b2410f80ce2594019888d13b634e44d18d4513be08d411c8213131204c408f8cbd0bc217e4084810f135d223610a8217059631b2033cd39134635144ef888d0842019c17b82ff19522752033cd4713aa0b2407b8027042a085c01f8023008e019c2eb85d50bf22e2c0848cb1135e023c4c44d47867a35e433885f9021234cc4d74035872e00d201cc05700713516215888c806b00d407e80e29a770014451c1c10105223645189df084a34cc4d7888d022a268c69cc39718f134ce1f28e26911b277c11a8239135e04b408e888c9a63160c0e08e2891470f7c28484fb17f621041fb8e271856268c4db8583135e27544f189e108c2045421484471145346e0028bc713a930ee11b8235042a085c02b803300460cac0e98c3a88ab115464a4d038012354267dc0b504e20442678cda714e1141e281850699db392c1fb48718a6a14321c2c15507090a261ab830d05120ef443843a987522f6243ac58710e9339619683f8990f00ac2c188f10ca6195c31f867307ae2f0c6bc4c75834221ba635c49d04e5318e02781771a02344262ec43914b92ebe0da8bae86330c6416e4bd981722f621d3c32f08560e9c609440d823a04241ee840c87cf00441f342db86320b6a62dc42909b60d8a62bc1b90101312e62b8d10988b027c6a14c418d460e1201cc2c9007230724d6c42906c51dde3bb81550efd17b62f68384935726b44d5824493f7069c4fd41238062048a4f8c03710dd10362fc868d081912c62bb857d096237aa2f8c583027d15ee2bd89f089ef15042a284f709fe17c261cc15517c12fce0248d1097db33b40884bd9871e0e022f5c34d0bd52f2e1ef8bee97930f945d3c39717b123c616b82d5087e0e0c6cd48cf91e2233a5d2c33b1a6519e60db8678973b10a45624309869e0c222e0c351085a17025cac31f06a210bc69149939322264c2864b6f866a0fe2587cb8b0cbe1b22574c34b0bd5272618f8397086231445e549c7885a31124e2c5830981270626d822292f30d341ee81211a8925ce2c18d9a92c30c94249495d855604c2071c21701c50c861908374910709f4701486f842208540b646c9971e131c69846bf863e351a34dc4ed0d790e8607383a086ef0c7c6f1437189da029c1a98376803b084400e430986120dc232ec6ef026e35c232cc0ed0201192612c8d848c0f0b5c5da84a28c03373c62645f188c21252251c4d5094517ae0248c748bbb0d046ac8d07011517061ef8d4a899b135425344a9888e13545ca444189ae129a1c2c4d709490aee2f5836080eb0c4403a42b7872a2fb2144c05b05dd051629d853d099904fe1f283f6817f02fc0334125886a147c22685cf0d3503d621382bd0289038e10880de819b138c703407387b618fa025c33f099d007612e8244800b01cc6fa80f5088200144208b51162e012c5a780cd15fa0f9431086590c02196c2e484470056052c00e81af174e15c4135821907ee043c71b82890842045c56d82b51c9903363108653058a01ae1a480ca80972d4458b86210cb617241ac804b15fa049c4a580170c92026a025cb51162e188432c85f100962fec56d404b8056033200ec2d7176a12a2002c44100d6038c00288410b822cc401582c5072e1aa457883dd0096007407980670bae0d24321401d9a262cc41cb86a915e20f744e389c300760b1406e80db044a0a1400e83f9066a312c59a84e3172a10fc21e846308d22dbc5f94005888201ac07185c1005621044e089c516622b3c0028af1009634442eb8c090caa0b541c18e030ae2)))) (q (q (ReplayFast.packedGroup 6 0x33820acc42b07be12c202ec42b07be0eac2788bef1b1e01745ee406580520192001c15f00060562441c0ad17651b2627c850108c117ae46388bb09922322256c41702591076165841c8877073c45e88b7098a22e220ec34f066d0a2618f8d76802f005c5ab828917f62b821b6ccbd1a0e2e92134c577095a15f46f54043813a09a200bc5eb169a0a245708349002e2d4c21280431606314c5a2841d14aa0bfc1b6441d85122b84021841c86db0a245708c2518a62d1416281171c6e2d4c6848d79154e19c40028655061e0e0c4418c86808717ac5a6828915c2010c6298b448087005c02182f707ba2d4c1a482c51a0a0d7a021c11d07ba2d4c212828915c230545a282c516a60d242f58b4d1766010c52a809d154e2c745ac80ef9aa227ba021c0611af202bc3378d7f0cd60db200bc5eb169a0ff41448ae113c627940218b45058a10ec00b8b03023a00ec5d980a101562a9c52a8b1d009237bc2f480ee887717ac6b040ef954e17ac5a6834f06920b2c1fe828915c219b467483d7160626bc5dc8337016a38dc098843b01dd17ae1448ae10bd630a45a245eb85122b8416383970d522c0c2f58aa700aa33a22f5c28915c22ecc01d88a317b110766578b0285130a2421c8b448767013c645428993c6279416286c914aa0a245538c0516a60ecc17b82fb169a0d3c4318b03069a0c9c0a483830bee2d5a1d9c6c914aa0a2455383b301f62c0a1d9c6c914aa03dc1d986c914aa0a24553802f0bd50ece1f28c0516a60a2455386c914aa00bc4f189e5022e329408f85d516ae10b41a885c11a3210745a683b310c530163648a5505122a9c17f8c051606304c6ab83831a3210842158d09023e2d5a609c6c914aa0a24553804905fe312a602c6c914aa0bfc14480fb154d0a263648a5513c6279407b8c7516a600141448b0308aa30145ab44b185960eac19b849d18250a2617f89e313ca0f946028b5706be19c433986550bb20c3c7028383169a34641fc835709620a22602c35918651b263648b03185e2d4c01782c519ae02745538ca716ae0f7c690842b19be0fd45a6838319d63012653c34102911b266178b531bea2a9c1a086c91ac62d5c212811f163a2d646d08cb50cdd2c7664e8cb916391b266178b531bea2a9c1a083e5005e329c210842507ea2d5c1c18cdf05aa2d3432986571716197c33986c906c1329e6178b531bea2a9c1a08d710ce219bc32a8b8b1aae0e0c68c842b194e2d5a6b1c2f71a422d4c0558d769ac30c1c5a64d2185f234826afc39501fd348666f8b4c929f07046894939854a04c249ac937126a253c49c4cb186be341c6584ca581ee32925dbc0af176d33366588d071b4d2e6e01481931735115608e8454926f161449b426983de09a2154c02705511b461a686d097b3028469049af816a3332022c045135d0fb61f08bd887530fb41d4408f801e023a2a5c2590a95280e0338a028cc700bc3314c238692308a009ca610025334e19a8cd28db3047c1a586d89ab3109c6d443d388620f4a6a4c049039e35926a3c66f17160d0408f86d88dbb0d0426f811f0dba369a684c341009234246bc4d4589da02b461ec31f1bf92e7e27680a7814e2e7a22ac109084a045407b8c3c8097135c02540698052064c034445188a211520bac03f02e9348604f80049a3f0d846808ca49a1b0d0427286c506c133ee17f8122821f064c0874c8b86760bf4686439d98161b02190c0ab06410c0664f86ba80870e74021830098f30d3436c4c7581421afa4aec313195110de17d80f70732329205cc1c70199005e1f2801712ba044200bc34f05960f9419b801701720bc421b843119a525761a780b705960f9419b8c7512ba0bc421b843107ea0dfc669495d802e016c4ae4c75816e35fc177801712bb25744a540b780ba02dc17780f1129525464a789351277253c4a84937927624d44a789369277167c2d38599127525462d98950929f16e42d1894e926f167c2cb8936929f16bc4a7486385960f9421883a9066e34f4669843705e120ee2138587107635a443143ef87de33ea05fc027017d31ce71a83f698df0fac1658df6970b2e140d84c6d89b236ea631c127083d31660198e009887137c19f8362980b046c65e4bdf81ca36946c84bbd8b5e2f7a31ac21b0c6a066221ec49b087927ce04c82af012d272e01e8d1e936b01246eb486d80ce27aa434cd211b312126150856e8c0b016c1ab82f0837f0d040248cca80830854108804102e505b610a8211007a06fc0b6449785fe35d468386ba83df085410b82cb03dd06b64fd800482eb115c64541438c0a050a0a3c0c7028d044e129849680cf34c403340898066085410881bf08b205d2033c067087202240898df512ae06b44dc89bf1396261c17c8055136906b60198215042206ec60241139a6202244ab843900ce06b44f3833b022637d44c6411382960714089805518e106b603381dd06b600140d689fd1336211636081c5132506b627281ad18be0be40e28990811310e403381dd06b6210442281c10112257c4b4897f000a13944a9882f838a317a044c0670872210442281c103ba0d6c04489b913960bfc00289f2811310e44208067108a0704434822b046e07740d48239032602246b68211042e20bc07b89a500760362044c14b032607741ad8237046a0bfc0028bbd03a202244cd484590d2) (ReplayFast.packedGroup 6 0x27e202bc067006a08dc11580570352120c64e8bb1000a27aa02bc9dd046e08d402b81c7006602740e986fb183902ee25b85970fa5022617f8dac806b019c01a4051867e1a8c34581450d5a18b45c581c90da2336c04581ed1b6e0a5c681840700a2156c0a74045806e2982020c4350d3e1a5c227403585320884269803512ea064c4e1804513d601040b68004808325d44ca86bb0bc2302464e818d0d4a280a01ac299006a26545028057038e08dc11a822b00660b0415e81d30f1a307201ac221053200d42698237046a0854108808503920d340ec8041140602244e1803702e610fc4ab8b93073a27e2044c089178e27aa044c15305a2060a020c4d3063a022450289eb1386052c5cc861f0c3a195c3588c4d09a228040208383064a03fc25984b7017501064f582110082055447284b7123a10ac2cd891a808300bc16c40358532088403389a9008200d44ba40418326270c022804113d610fc22c8a03000a2e4c4ca8c850d450a7e3518bab1b0d0a6603389dc84c310fc0c6425f8c3607a2112c055068e328a110c505046e08d42c884ef00ce277450281d3038e088446581bd138508862698237046a071c6c381d3119623845d584b70c4a237c2ce81e8833b2e3c67a80cc832f27ec68d418d807a29820c5c9930d81060e50189dd138627ac0028c5f038a26520b5c419056603c42c98503075d05a614f80e517a5035e17f818280df0124632401d847e0b02009c013003a0a0413083fb01ae0402009c01304fe01bc0b5808281fb253416c406f8026098407e8bd080a715bc618401d802601bc02980fd002601bc130816917c60674130806f002605a45f182bf00a60f3c0c68535003a13fc0c5418d850209fc1e2801300de120c094418b982a11820c4c45909dd061616484bf08c104a65b785cc819f1b2c0c3406f88a609fc13a828104c2033c44d8895112214e412c883301aa224c09482071132097c03786ca82530354449889d11360b04153889f0b2e071c00b40d5854607d4160406f8416132414c817b113e2f4c1de806f112e03a444440d3854607dc16040cf878a114c13f82750502098406980cf1222235c48a890511f6213428a820705822f6c1528919115e15740c440cf81a6114c13f80cf01aa243c09483bd121104a6229827f04c209d447c8559030a062c15281290581062e48b88ad04da192c3438380830b2f6c094c2071095035606780d304fe09d4130812911ee233406a88fd17b6081c42340d58b2e155c06a4129819e146c069827f04ea09842ac812911a6062c46c8597030a2e0436d86470dce10220c5cbdb040e20f2094c5590a3604a40c4c26d0c961b3c0c3c2590a9904a613f8261030e0f24094418784fe0984153806f058222ac10388368253244c45882a50582081c42740d581aa2e02067c3c508a609fc13a88d1120623cc12c8559019e241c2cb8128819f0f1413a827f11e6082c22989030a7209840c583bd00de05e448088a9053609b407480ce82530f1413a827f11e6114c48185111b9a03562a786e081a70f14229827f04ea034c06a88d1120623cc2a585110b5636fc6e640d584c209d413f80d30026146c06a82a703160ef4160817903ba01bc09485ab030a152c12c86d30d9a185c33d86b5032a37340a988f517a202f46c14185919a0894453412981aa062c0bc851b08a6004c13f827504c2235447c89090416156429f837b115a09b4325864d0c2a193c33386e5086615d4250812917a204040a98061032d04a629a80bd04420e2c168846080df0a9c20b806f0b2619441f7810081ab114c13f827501aa245c26484c5031903562d581890dc21b6c36786470dce152c46c88cd0aae102413688a681a7134c1e2845304fe09d414088d7122a241447d82590a2a034c48c859f025235ca069c281078a09fc4828453122a14543c282610a860a9c0c582c102f207745f38061020203540698187030a243426388ee8253191c373812884bf226c2a5889c82530a042ae826d1806097c08183fd0ca217ac4638129098a2312204cc0304be040c1fe86508313146c2044185854606240c2445385020f2c1e883fa814b02940d644099b9a2e042ab88fc8793146c2ac82590b2e3702112c55904da35546e6418d91da04a448541838682347a0b1c0051685004e13f8ae9002502ee47588e705a623a2037c2a515c224e2009c013160609841088101079e08841e8843100de114c108826100260a041e283cf0202034c1108b7f07a20ef4215827500de08945b78b03057e125427b8595003a061c2358331031901be5f182bf0406060c2484013850209841fd80d702020a041fd8d5d006e035c13f838f07960f240b1833107ca0f8c05d806f0025058e14083f680271024009406f806e01bc0b14b0384fe0a047108973078a0fda574c03301052b864fd82c0954f0ccc260426d853609b252ac7390045153e367854e93df2f940ccc25902f606624f2cbd9015d248621286c48ca30a9409641898546062400e44098a8a12521c0c4090ca1042e152810a831b0e042b7850c8317150c153801c82530a8c2a2818b0039042e0948bed0215061e0c3818d1241278e26c84d7167d248606a8df0923f352c2ea48c9858a329a45ec11f15d11b161a086c51a9d22ee48f89210b52248a45bc033013a01fa258c5670b1d057e30f83830cae)) (q (ReplayFast.packedGroup 6 0x1f2210bc333066215bc3ea8c310b2e14ac3e8420d8af215fc61841b18c3a071c0a2864309a20df42ad8665041a082c0d84215884e25e20f7c42b1bd2017202cc059062201da0c6c193031907ae22284c283b7156413641d9970e34ba0d3c67308422e920cfc31308bd065e4f9812c8147071c051418d89b227d2058c4e3016101460e484e50d461ab435580510d1618b433b86d103da16a46d04161839e327c6b240f981ce0dec06383a30bea03e203ac1a700e9055e0e0858318e50296008810c806f029401b8d311405053e1a68cca80ff06e46414037806e0c7c5cf831f00fe029401b8235047203341a8834f0262029c4fe899b140e0bec08f80ad1071029e0568c5680ff0294033807f006e00d411a823912ea25fc18f8b95014e25f44a98131023e1af401a85090a0a08dc11a834f03b611bc2c9843a814b029401b80ad006a30f2080c34d0cd9029603384a10072142427d80a508c2270c2238037036a01fc69c8975045608e44d4810101ee21ca052c9a1006d01fe01b80390a1213ec11b819f1992255c230846f006a069c4b04039807200da02fc587081900e66228ce712b608dc11c805f01522eba01bc299007226dc01a85090a0a08dc11a823900fe259401b888d019a0d441a989df026226242c981d908de047c21d407f807226dc03f8c9d13c101fe01c89b7007a018403f89d5046e08d411c80a513b60bec0a781d902c2017c60e831f0f1d053e01c8057136d029601c89b7007a01fc4ea84a1058a142428282cb03de30744c48161008e0d3424f841d07ae190c633407f8072309c4db403980fe255c4ed807f029e178405289d50072055a052c18d0942053c2f089db046e1424237807f02a613ec168844708c2055c01a8197014a0c8c1bc88650922217417283bb10c106360a785e113b601fc03389e113ba1bac0abcc7f1311053e64b898900ce27741a9807f006a0c8203fc299046e054c11581a912ca01fc01a8509063e055c0c68457029e0b6c24c83c3061211ba0c6c03513aa0ddc2828235172a164c4ef80350a1208dc11589db08de0bec24984b9002e161c4a489470b660b04498416d926e254449f4157863e054c01a815706a602841ba415793c208dc11581a912ca00d428484fb04722624024815708de017c249895b08c1055e01a834f061210bc00b89df09aa35620a7c31508ae124a03fc06713ba33bc4b2814f00ce277403f800f046e08d40e98b8302c2210a0a7c0a113120584024834d1741033635e8035806a311401a84ed006a268403389c300ce2654066834d12b6011c66540cd80ce00d426984eb09da26844ca89eb140631844e1408d823a01162c38427118500d601a8045046e08d405081d31706003c6604057814219f2022c03500ae03340a78045087e27840c689b7088e37944ea4045819a262402289650092053c4f0834d09a605840b6404582c203340a789e113120d3402b8235006a134c2828591011a276c185846308e2133c02283170d6226dc4ea844719f1023600b89e103d6275404686a3094a10fc2238045136d02365c5868b011a313408b815713bd07ae02a89e1069a0c5c21f816d99f2319a0a7c4e9006903360668057006a11e423884e902da266c0c68bb1029e261a0b6c2370a1211bc4ab803509d211c423c846300ae134c0b6897f03920d3426786b1181206345d8895f197e25a20b6c05709a605b2066c035063e03320c1c5a11b6905b602481c902da0a5c0c181ec829f079c4c640cd819a053c11582390422085c080803b025d060e0c98183057a273a0c1c03d030503360a78221006a13a411a8057046e07640b081eb130225fc66e8625019907ae27482350a0a1644269829703da07ac15a81930d761784604821506de089450489cf04c22e4a10ac21510a10a5e6428624844308d411582c112a6267401a84e9046a14142c88057046e07642848221069e0bb4178800f02c2127c112841d0822376c4cc80e30b0e261407b887e844b22ec112806310fe21dc2d4887a844b238446d85a911b908864a9899d006a08d4282859100ae08dc0ec823900be26440b0822106de22ec17d895b131908864a98851107e08560318830829f08540b0803509d20c2c11b823503b2134c110899b133a261c4c8834503ce361c4c68bab0c3a0c5c35186b1087e11fc2688c4d09562664216814e8443058401a84e90616134c1a68221137e27f44ff81e71b0e33744f3861d0d46189418b86b103da10fc268859d095508860b08235006a0c8c11b81d901560c2c285823910a2216417288531aee0eba10ac057006e060e0dd886e82c3071c0e7898880af134c01a847b090612342748057042205841a782f1037634d20b6c1c9069a32020b0c4d3032200d42748237046a0764246847b0906122c02b8c27034a05840c1816c82c308dc11c805f042e26244ea89db12ca0bec0e7878f02c2239a0c1c237046a076411c805f038e054c0c88235045608440f586271812129c01e8c1d05821e643c48bbd0f19053e2cb859b1251015e11b822b035202ac11b822b03520c2c18b82350a0a16440c881d9029e015c0b68183088e261c11289be8307263411289e682db266c11289fc829f26dc4ea89e1088e015e43288570996219a01ac035029e123402b414f80ce277401a819109a626540e4834d1902012402a897512ae) (q (ReplayFast.packedGroup 6 0x152c22b87d101761f2c3e98221179a146421a85ad0e8e0ff422587c90d2a104c0eb87c705ca03a41d2445780e200740f4834508ae18fc2ba83750af320ac2ce88288aeb142c0f185f503d3078c00e84a100e20b3c16587610ee6153c2e785b30b6a094c3b787690eda122423f8d6b179a1d8c3b5874307fa104c28c84350ece112c17280e90d2a075c1d241e3803a142c03882c900360cac0f487610eb6078c3b985cf0b6a1da46b5864c83c701c4285801d03d21d8432785410eb60b2429285750ede169c0f1877513aa15e22bac1e90ae9193e3ad87610592006c195854f0ee216ec2d187690eea2e34326c09b04bd186e2a0820c81771f4422f87d501761f3a1bac5af0b4620b425b882683d3007403881e90f1a0dd41a283c886eb01c41ba879d0a86083411a8bce86eb169c2d1879709161e620f4c01d0a1601c416483750c3607a42a0820d038e275230dc50b0592006c19585430c36083404d89d5038a26320f4c45f0c9a07a43e7464d88be19342d18823096e1e0a326c827096e1e1a30dc2b3179d0dd600e850b00e20b2400d832b068a097c04d822106ea20a42dd85a3101a35ac416437580e218542d7859d1ad620aa110c0710fa61f442cb85ad04421f521a2c3330916121c25d425f839e071c54e41e98faa11ec26587cc820f0af4038401d86ea186c31f82b50a1601c419882c90586007c16581bd04ee044400e8b13163e2bbc12f84dd038e0d140f4878b0e5a041c312401d803e0dd430d863f04ee0cc408882630a160b2400d832b0596007459e8af90296097c3268a9d17d2026a326c34500aa073c638878b020a1cb212fc2a3187d007600e83750c3618fc13b8263056a142c1998331059a0b0411a82a70ade2fd425d84d31b0e071c12f401d86ea098c285801c8c7f0ccc25f8483154d186e1ba82630a16186c16046378666122c24384bc8c3708fc11a820c86eb0dd414187588aeb12dc3ac43758a1601c416782cb0ee615d43b885970b5a1dd43b482a70b2235ac2b587430ebe082c5ed822f048e099412e846f0e221d743b68cab0d960dd40e9875a8aeb01c4285861b0ee61284199847708fe1db4260876b086a146422586990dc609dc3af85590ae9186e3b9876f0b5616643b88c070ee917ae30d85eb0ee5186e3b782630f9d18562d785b5101517d61588c3e8bd716ac3b845cf8ee616743ba457f8a8615e62af8c308abb1f8c3f285970fcd0f261e4878c8a9f153c3b9455b8f2e1e642d5879a8a97152c40f454f8ec216bc3b8454b903a16bc3e645458f861f8c2d787e48a170ccc2758e128a13117c41388230b461f3a27dc1fb0e0d13de19883cb07a20fca267c457104a208c2d787ce893f127c405880d0b562022263c73f0e7616ac39e449f893e20942db8828893f16c42d688228927117c41385a31045117e22f85a70b7220aa248c4910b4e16cc4164491904e1674412446b80c61c8a22fc7d50b3e1f4222dc0630e4d115e22b87d30b561f4222bc5b90b6620a2229c5b91015113638485ab0e1510f613181f2886707246da41d986561af2038c2cb00e2076421e8b73044a10645ec8abf0866005c420844c889f0054041444d908a2cd221ec0151146210421e8017185e0764165844d089e079c59782fb1491113e5ba82fb14e5113661781d9002a1134018896f14e637546608ac4889b0b3c4e789d108620c2a21ec32b0d350d1e34087c483b301c41648b67185e0b240388b67002a07646608ab083b30b2452f843d15ca0d1c584811501660c9c0ec83830bee2daa1a3c2c905962d841a3804f00e22d9c1988015003e01f408880ad04d61b5c00b443d859201c45b38331174d01c603880170867005414c407180e207741ad822509dd106600a807c80e3005445184df08321f840ee835b0e0e10cc00280af00e21c8c21dc015003e020c39d813302761d443e782770462042a219c4df0e0e106416482cb16c20cec1b086730bb221042198b27156202745cd8a5e8833137c16482cb0e0e10645b082fd14be0274558843385960b245b08841108a2c9a20cc1dd06b60b2c17c800516ea2ae4420882f165d098626f8e24847b0ccc0db8260846308c411e4411884a3684204cdf90cdd0fbe0e78d5a87d7098c1018bda87931e6c2d78798877f0fac1ac8c62873b23fc1ce888504ce0a0c13b827f12922284497892d01860df4317864703b62304152885f07920b020f9c2a303e60b021cec3d1073a24b41e5828107f50e761ce88e304960fbc1e583bf1282250c291821d0b9e18da1cec48b128e099c23e894508120e7416044098546131c49143ef8796250406488a0879307ec47f439d8402217a1c7c3df07ed0e2e0c980490682328a1c0c53f04521a241d2437d849a371a062c0c9018a1c5a1bcc20703820a0c27782a70b2215a45e043758a7a05fc0b443238a2e030c5f88caa85270a4c0bd825119750c8635d81c9069a33120d8c51f1c7e10d4226869903610c761d78d95083d0176624805c862f2e2c31f800919b50c562748378861738e471d838f0af50bb62a3854505d90c26274830885e30cfc26f846301450b6e22d8c4e8033160c6498e3907ee11a4196843d00320bc216cc231045a04c215fc0c9043904a62c18128853306d40414107820e18fa14bc3330382098610684be847308340e08aa6844b005445142219ad6) (ReplayFast.packedGroup 6 0x1cc403882cf059a0a6c15c873d0b4616e43a0873b0a860b0a15cc09d0e620a6c03882cf059a150415c87370b7a1cec161c0350af50ae604e87310536150416782c9059a10c4436857a853701c419883f70e7e0fe42d783c30e790a5e41188270b2e2092134c5a1104508ee19883f681d726942bd409d847603ac3c0823b013a03ac27d423b801a01c4164823b01d60762129c31f1bfd08ee26a84db16c908e61e183f88377005403e81fb0105027607582b5001a01c419882c9002a007c11c827f04ee0a0c088823b0582099c1318265098e17ac06c84190376094c04e84e3160e0454571409d802a007c06c82c90e461ea40618acd032610ec04e8a2084a72be408a8ad684770b2400d832b05460a9c152809b04be1e5c3ce85990f3508e607582cf0592006c19582cb04720b0411d82a3054e0a9404d825f08de1e5c3ce84c50f2908e60758071046608ac1338181046f1e1410bc7830b561e02075c0150106106410380eb001a01c4141837903a208361b784ee837b10ac09641a98ea604cc3924181859e0b342bd40bb83fa02ea075c41904ce034c23b8489001a0cc416482cd00360cac165820704622f6c16082a509de026c1b7825f083e0c743c787450f3a1e543c9879108060b945ae40bb840e1be204cc41717a900763bb8758801b142c04c81d5013206f40c080eb001a007428580710592097c3c4879b0f32082412585170b2e16b43ce8793054e16441ae84131ad615ac3c887450f1603a414d82c10a720b3c165822f08de1e540be85d28133003400a809904ee020a04cc00d03020ccc28580bb006a03ac03880990352070426041a986660cc4166801b065606a41608233045e2fd40e9856f1ad6026a04cc01500360cac0e882a717b608bc0e9809903b70de404141d183a2076c40785971019076e2d085ad10590746414882b0b36202a0dec181017600d4006850b04fe097455382c103530ccc19882cd047e0a9c150856f17e9060605d8035001a00740c8833105920cac25b84b305860a043bb89bb04d103ae05d80350a82083405d8541006a03ac2a88c3081d702ec006847f06661304133850b066209dc07540bb817606a2075cbdb0add02ee05d87810472137403840bb8506003611c800d00e2094c00e800d01d61f4412c853900e20b9c05d850b094212dc25a87d30f9608842d685110e8e1f240c0816519122f343e6856b082605f421a87b10f8e112c105829683030b2400d832b0c9a1e32075c2e7037a003400e84a100e20b2c2a080eb006a12dc25a84e9091211dc3e987cb0f861f340be843503021464225879f0d2a09e410b869d0c8e1ec43988da303b60b943a3816b0f8d060616482cb049614740aa8b1f16420bf431a40eb8a820b9c0de8239001a007428582c90f9e07843c680eb041a060411a823703a221b2075c00d0f9e0b9c0de8239003a064403883330592005400d82cb0fa612ec2d880eb090a1f2415c83d1163e01dc0c98a5685cf00343bc42c38042005463e429785361a64074863c82cb0b3c165816484a713743e742398592142c12989d913aa08e2129c2c90a1627644ea820d0592142c4ea89d9059a2fd41658b3d001a00740388253052e1f4c15c84e908fe11c459f87d10a960bf4288817d17cd0ae63e98071099e1f3c23985b10f9a1f2417283bb0f8d0a5e164850b13b2275414b850b003a064416482f705962cf41998331002a006c2748b3f05fa292c03b8265172e2f6c424425384a606a425a877a83530ccc0d44253866612040d4c1c1097d03ae3e180eb090a133a08cc0eb099e12143f040eb890211fc2a2400d8592142c08389d913aa08e403882c90a16041c15c89d713b2274c1658b3d13aa06a400e8251056a06441618015059a006c22c8bf516260d14274848108fe11c459f85450a960bf40be82e505ce292c0cd825300ee1634308827101e62b5c5e98af9016600b408c814b01d600321a2c50b0592041c0d482b5003a064403880150036133c242834500ee292c1ba85b308d61f821bac45b0fc90d1603881a9056a13dc2674253896a0a2a0f4c1e9105a16a440641e98b6a167440741e38c2a20a42dd880c8353142c03882c90352083415e89d483530af44ec41818592060410689d912d6064c4dd418193aa25a40c989b8803b142c03882c90656078c0f48253003a06041e183c71a4621b430d4181835215041ba81810eca122c247847d0fe21f5c3f785bd05ca1fac1dd87e883531504108820c830315042a983450c6e0604164820d037a08d443681a903a31bac0e8437585920b2c4f3820c868b150400a801f0eba0dd43b483d10e22037c063834486eb16a46958774868b0b244d2820c803b07a40f18d2b068a094c0f481e3003a12840388331059e0cac165845f06ea00d40b284570ee2207424687e304d20b24165854713d20b943ff445784aa168c40c88210a2610d46bd844a86eb0ccc25e837510450d1612981e9003a01c4259849303d2078c16482cd0a860ac42af8d25068a2fd2129c01d04a61de212dc25b0ad9094e00e876103d201c425b87cf04a6117c3ea847d098a1f32129c01d03d20a143cf84b90f9614840f184a1059e0b24165854304a60ac42af87cd1a4a10d422586970d9a32ac3e8852518620d165ca886c83d3078c00e84a100e207a431f8345099e120c246847b0a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x14c12e82c080a70ccc198823f0542014a08cc0df019a1f4c038858501d60a5c08c826308f6207c26581f30f3504663b980df0f5a04643b9881702aa20a428b824f0ada1b345eb821a823304643fa80df10521eb428b824f041201c42c280eb052e0744238881f02fa14ec1e283b10a9a1c9c40086cb01ce16245e941198f5a05bc08c877282df01c406f858501d60a5c0068483091a205c169855c8233037c4148517030e1b345eb824f043a032439f40eb8b3e166441440df8b0a01c407580df02320f0c0b7813d02e61eb400683bb079a0f4440087e50e4e0b4c1268817090e11cc3b980f9103d04f6108813c82e701c42cc80df02320f0c0b7800d0f520eec1e683d10ffa1f84391820d049a121c239876f103603e603182e501f105be3fa85990fe1046608c85990b36202208cc8250b4a203206fc48908fe037c40b8585001a0cc400a801b06560b2c3f282d30fea05bc23b848b07960ed4406881f0ee601dc1ba8801083610041728a6281bf11fc01a80eb0b0a01c42cd8119100a04f41e8847f0f4e0f343ee83c30fda005400d801f05961c8406f80c708ee122c40880770ed6018c1a28a2282331224038859b0b0a14ec198801500360cac165811902d605bc3f583cb076a1c7c24587f9083611dc3b4807701ce201c031825705ca05f46d1896d14c61a842c5864482df00d40758585027a0f441e187a302de05540b9416f87860eec3f4847f02de05ce245876482df1c74010801500360b2c0c8806302e601dc52082e508ee1fba0b5c7db07861f5a08cc0710b3600d40758585001a0b4c3ed847709161f7c3b1813d0f4204641dd87d882330554125800d05a614642ab837b0232174410d413d8a820ccc198852b186209d42b74119886a14ec27a820904161e8413a87b281d71614066800d00e21f4c11c859907861f3c3e2847f079a1f2c16987c2819b003403882b5019a16142ce823901d612441e683c308fe1f94070c7f505a6205a066c0cd105a01c407081e3056a20a412a813d102e05ac2a283b91002144c29c8d6b055a1d543df8295041603a42e98071099e0464246854e82d720a400682d30fea15b436586d503ae35ac3aa82ad0f7e05ac1d8880082d714e40748da500e20b3c165817908de152c0bf82e507920e941fe8bcc827b01c415a80e1019a133c0f18785096a0b9c277836f0e1504660be817b0a9605941e440e1819a20b403882cf059a0464243852708e611fc3b98bc5103e0384412825103ca05f43df853d07760f44105829110021c9c0738bd30c22066c1e68374823303340068071102e046409e80e08233033440b800d0232203409ec3cd0fca0b4c1e187f48233033440b800d09121f9416987f5079604f439340cd80e216d4066873702d6033421d800d078604640f483cd02ca077c1dd82b1191235ac2ca85550ad60ff41e8848b02de112c14a82930eca1fbc38e87e904521ed2149c2d30ed6204439087fb0f7208a6128817d01ce0b94105838082df1d8c3eb87dd0e361f643d987df04a205f428d80e70a7e0dec105829102dd07a608c80710b660034106845a823301c42d982b5059e0b34243852708e60f4423f84910fe21dbc391881b07762f14128853d02fa1ff43dd837b01ce082c14882290d120e8c172811882d7033421d8071001a0a4c0b583c31ad612441e6847f03bf1f9c40c82d30fed05ae03885b5059607a4070879302d61fe4245807101c21da4128817b03be11dc23f8489100e20143ed83c705ca0f2c233871f0d4218646e44293819a10ec03885b508ae03843c9874b09161da40ef807101c207a416782cd08ee122440387db0a7a0f1c1e585290e3e2f1407280630f6e082c1494457819a115c21d80710b661d441e881350e45116e1e687e088af033421d800d0042005400d801f079a1ccc23f8a5505a60f0c39a44538efe0b4c3be444b8e9a0b4c3a4443b80e216bc39e42b38566220220bc33107f10f1e006807101c21fac23f829b85a62012106c81305a61fc2066c20d00e216bc03881e306620fe41e2813b0e49031606287a301861c72006c00d019a083211cc1e90faa1f4c2cd87c8819b00342a082cf05920b3419580cc844308440c0c54103010836198823907ed038607088250b7a2032070c5b30b6a202204ec3c7188d003614d809d001a01c407087d30fa216b43e48105025f08843a3410586620fe409983c50e3100360068071013a0384267801503c6020c03e81ff04190266198801f0222026408640eb8af216bc2d1882c81c303840758015050a020a075c015003e04bc04e81050f3e01c404e829b082e0fd43ea85a10f920fc43e280c901d5105e19882c91c4e267c4d243f58a860602082c071059e16ec2d185b9020a0fc41e388090a86157c01a82b6820b0a6c19883f5059e0b24166801f0b0203ac20b8543171a2f142bd810d006a26c43a881050f75105e3fb80c90f5d03ae16782c9059a03aa070c29b013a01c416782c9002a0b3400f87d1082e0fc43f9843b0f56038406480eb934e03aa21dc2850f05105e19883c71016150c2af8417006a30c429783f4883f105c2298808882f16f42dd8822878f0f1c40785a310150f1e2dd85a9105503362bd80cd10d90d7640285bb10290d1617283bb0ff50c7600d832b1ad6025a173c1ff0e150ae616782c908c2121c70e429b813a) (ReplayFast.packedGroup 6 0x2f6a071c1d1084207cc3f38013078605ac3f283d101c507ce06a847d0fbe07443f080710b4e1f0c21e84cb0f1d035606a81e980261f9206ac1e90fc607443f0842108320f4403883c302d6038c3f385a70f86099c06a84c90f1d038e038871b0a4a1f8400a857f042208d401b80e30f42349427380c704a626a20f4c1d10a9212640e887e100e2004c2dc859f0fca1f0c3f381e18a5a0a9c2bf81db845600dc0ee82c083a310641b781d103fe1dea0e8c01303a21f920ebc01503a70a0c04141d18ef606f625b84ee83771fcc3f182d3102906a629685310f4d059e0b389aa83370844298850c833316f4038418f8b7601c20c3c2cf059212cc230417f883e1f243e885b70f9d05e60bc85a50b3e202a0bcc269101105ce292857e82df14bc2bf41658b3e16dc407415585f60be4527413d859e0b341088870825f137c00289e3168504660e381cf1541033606680130fa5037e00980df105901ce1f0807282270cd468e410b8a4e0ae2082c02b1b1103e60e0897281d7148c15f40e7849a2fda031c5a700c5034e22e838c819f10ac5e540c3806e21b2009c571002502ee26b832881230c1c431407787c23862039c503074d018e269893a80a70cfc62d401b869201ca009c23b00260f3c06f805300361ca409987408037014c00d80eb00c60de437881330de5018e075801b0176004c00d836909022a9c277405380a60264009801b01f203ac06f882b0eae059415282c104c609743ba87af09022f840aa881880a7006c07580df00a61d5c1528165046206f2029c0eb0036039c0298bdb04ba0a341bc831d0dd21bd2029c2071ad61bd200dc01301f2037c038801b00a616ac26383cf0e4604cc6b5875080a701c407c882300c6156c03b80530122070411b4091802603e4006807100c211341b589e480ef03e4067406381f203ac03181f50e11018e07c80eb00e2037c00d82a7058209743d582650e4a08c4411801f046e09dc39e87bd018615641be862f0c8e09b43a9844d0122042a009c0f901d6037c0668071059e0b2c009801b054e01dc3f180d30582098c13285eb0e4a018c02981130f31014e07c80eb00e2037c00d82a7058209743d582650e4a033413185eb048e208c0f0817b0336184c5eb80530e79034e07c801300ee033e03880eb019e03e4384407781d601c407c80130b5601dc0388707019f07ec10b407780e216ac07580df01f2006c15382c104ca097439187a919561b345eb84c700a7030c1be401b905616ac413401381f203ac06f800d006a004c131820307d611ec0f982c1105620843ce82a50542014c29c851102fe1d5c3e0848303be14dc3d7824f17be05ba009c0f901d604bc009801b0ee204642888bdb048e099412e87110eba15343668bd706fa030c395401b80361bfc1bc877a803711c41538543006a0034010801b00ee09941de80d317b6063c0ee8207048a03b43848511078a041409e81d7019d04f65f382fb0e061bd4349870080ef11c403b878306f2106203bc0150a22096403b817b027a2f6c12e81730a9a1b345eb81db0dfa0df406186f282e71c4c1bc86f0827b07741038d370de101de288807703ba07dc38a879502fa34da03bc2590a222f6c12e80770f121c542a686cd17ae0df4061872c80ef2f6c11782a703a5004e09780f901d6037c038882b0aba1dd4288825900261ebc03b879d01a60994394854d0d9a2f5c1be80c30e8101de06f812f00e203e42ae877510561444075800d02f601dc132813d058205960fe8786827b096429c82a505421d5c3e083bd1006061c0748da50da901de3ba817b002a006c39480771a6e0774386878706de12d44f2401381be03e44158511006a03ac199833104ba09d429a80d30ade014c3ce8c31058205ec12181dd002634dc394412f806a03e407580df001a01c4097882b03be20642ae87750a2204f4069879d02f605943d78537078a014c39482c103ba34da0b2c15502ca05be1e2872882cb096c03189ee827b2064415877504ca097439487af04b6018c0aa86d3092a185c0b281990f3904be09e8015003603ac07c812f04ca01dc006816f06f20dbc55389e482df04bc12e87090dee1c1461c86fc827b02ec075412f81762f6a07cc23b079a08ec1e180eb01be0034097813d073a077c3fb87af090e11cc1dd83d10eea20844018729049603e2097c0eb04ce06ec5ed412d85361faa08cc2070ded04160bd817d0f2903ae06680eb025e033407587d100e216b43e481050e6103ae066807101d61f242d887cf09121f0c066800d066211fc3e582d30f8a0f0c1fb40eb8786105a073c2a70c75037e06680710b0a037c0e880eb052e04642cb87d102e601c42cb80e704ee1e0a073c0710b2e1eac2ab853b0662007c3de829d02de1cf408880e70ee2098c23d80d3103a132c3cc40e784621474104824b025a1e640bd80e705820a943a9826d0c9618cc2f98133057e03a439287f3076e1ffa073c209045a099439280c31b8e18bc0b480e717a504b6125820905460594069881d04ca05f439280c31b8e18bc3238bd304da039e07387530ffe1054096417381be033403881190b2e1f442c280eb052e097403885970e7a05bc1608231054a004c0d4416f840e1c2208cc41701be03343e980710b0a03ac14b8119040e1c2a08cc58500e2037c0758297006a03343e981190a6e)) (q (ReplayFast.packedGroup 6 0x62419d82fd024a061a0c4c429084a2ce20c3cb27164627042c386770d6e2c4c26f86ae824b013c17e833b00562e9400f83b30ce219bc07b86550cbe0c3c16b812505d106166228a0e83033114548417f885605f62c1838e82f32a444fd8b1282e72c8c0d68a9682e32a0c0d68aee82df2a640d68b2482d70af42b9416792ee310a0b2c0f7117904de5fe813700dd055607b8c10827b00ac02782f9067619c433786730caa197c2ec830f05ae34fc7028d1108920e8209acb0f0ba904ce6808d80825b25dc1b1400d801a1142085c00d1929041e006856081db003419b4023801a008a075c4df12ee354a074cc5517fe110206dc34101b5039e63f8d071bc10396272882e81c730641fb40e18cae069a06fc05502c1036e3608d0704c103666c3862304c102fe19d82fd1c220aec6a98869040a10d428f867302fa176468b82570209006e05f801b0b85035e2f6836081ab137c05a40cd839a072c0728b90818b10fc03f40b5838e177a04ccd1307ca026204ecb41000a2a8a04cc0b5007630d408689af026203b413c80d880e305545a382ff149900de1fe811f1075008626c8320802b0bdc6bf401380a21292006c00d002a004c066401f86762e9467e82ea803b00ac06b4013802a00740098099031d004e0098015003e06a2009c015003a004c60380e90831007e00e841906f2004c00a8784803b037c00ac015003e0c7c00e401f859e0b342a082c303b2005600f801501c6035419880711a2a041a00fc0d50912035400a80e300e20274192812c802b00dc1428037003e03541e780150782036c14080e3004201c41e68509018a12042468170818b14c410882cf059a089c119857a806f03541e780e303ae00dc1e087350e5e1c3c29180e717ae1b341e6873d01d6336201bc0710266035400f801501b20f0406280370aca15540eb842101c60b2c09a80e1079a04f4085816515b20db453b85770009059620c81ff050d04d620c8adb050e07fc070413381aa0f040eb80e3079a01c409e82bd0fa21e7c38c8515049e18e4073410b82161f443cf87b10e3214541368dcb01cd042e124810b0b4604d4394410b8f561ef4291821d1b9609b2070c3cd0a1100de06a8015003e038401b83cf01b20f0408580c500ce26a2085c01f002a036401a87350e5e1cec38784df018e26a2070c13303ae038c20c810b00e214240708287096e07fc4f2413d8fee1fcc2d187c48267084c09982cf059a09cc11f857a82670cc400f811104fa113a085c5410a4a30c2071c0d5064a038c20c858313c9038e0ee803707e9038619280d580e2089406a8035006e059c50184e3057a1f3a06ac01d030200742a0841901aa037c0668c0702ce081c11e40d581c6007406a8419059e0b3400980df019a301c0fd810b051a03842948bc481c7007420c801301c6037c0668c0701d307ec3c240e38442007600e801500e2037c07181d30a11038e071801d01be14b407481870312007406f80e30a5a272c0c340eb8e821cf42d1873081d3038c00e80df0a5a120c0c3807108320dbc04e828305023872071c01d01c603a407540e383ae038a096c419002a01c408382071a7602ba083c1791056059441340eb813a01c2074c0e907e2038a074c01d01be01c400e81df037603542d181d7068d038e06f801d81d6038c00e84990832033407482a704020b02074c0cd04c6126200ec0e907e201c400e80eb01c6035410685b9037503a600e82b501c605fc038401d8a86157c09680eb01c60354074801d0f4e0b4c3d183f1020e01c2096c2cf059a066a083c7a90b6e1e92074c0eb03761f440b782a703b500762af80eb01c60354074816f041a0d1c15380710b6e04b42b1841904320f545cb8283040200745f040e9849e00dc0ee82350456038c03882c101d103ae071854301d6157c0b9813d046a00dc0ee813302d61ea412781070f9e2e5c39183230e75041e0758173020e00da0b5c13302d616e4038416b82d6038c09980eb02e6150c2af813d0f3e093c03880e9846a157c0bf8593171a104c1fe87470f8e03a434183f10f8905ae0f080ea82cf00dc0ee823502d504ce0758173006e077411a822b01c6208c09982c10fa104ce29682cf059207943b881670f0503ae07180eb037a0334009882900260a9c10c8333013212fc0c28bbb056604cc3aa418585921b2470e81a303420b02099c24f06660b3c1fe8413100203a45f0868302a61fd429981848133004c20c82a703f62e5c118873f01321c9c09984ad0ea906f607181a9893e01c2075c0130f5a0334071807104fe08da071c0e301d600d40b9841906f2063e009878481d7038c009841906f21e1420c80e306f200d406a816f08a5038e01a80d50832038c1b780cd0afe05bc0b981bb068e03ac3be81ff037903ae06a82550a1e0b4c0d4854d0d9a2f5c075818e833333845da8e42831f1cd4169873881c700d407181730199038e0c780d5006a1f2c16980e30f89063e01a80d500e2078c2bf816f0a5a0d7416987eb0b761fca0b9c52d0afd038e0b780cc81ab066401a80e301aa07440c781730199063e06a80e30f861f6c0c787e283a31f0c3ed87e70b5201c20ccc0e30f8603543ed81990fc105ae11582c081c707a4141877a81ab07443f080e30fc603543f3859f00e103560e887e101aa038c3f1841900e216e43e1820104c6) (q (ReplayFast.packedGroup 6 0x2ab40df8b22812f0d5c02d83ad0756025a0f7ccbf181631e20c2c587030907a600d8b5e83bf108c6a741db8062076a047cb51084a023c0ef8b4283c3039400b41df823e3422072c43903be2db40ef843901ca07844208a5f164e139405a40e59bea07840ef843901ca1b7455841e587ba04840d141e183be10e45b34089805602220efc1e1000a2b140ef86dd01c9078e50a89b31525032e0658a2c83c3077c272800501ca07846d38671181232fc4208a9a83c3077c49080e483bf2dec42080e5000a2afc1a5811f166a00c422381c50c1e2fe20edc447177e33820ecc6bb1a0e310a0ebc6c51551065e16281970d75074e31882af0481074616281970db1002e00581c50bc2022a0e6c3170da2101c63c41cb8d8a2ab20ddcb6b05fe29c2072c01716fa2de40dd80e510822ce2072c439039603945b541cb83ce2ab2009c4e5088e004a0dec1c9009506ee002843916d5010e019804283532c8c17f8a44834f136405a41a398f2065e2f48100826706e468985831c2638bc420812f026631aa0c7c02b031d050e214811b0286014a0c7c2ff1c21018e0c785831a6201dc2a08233047e150c1608062831f077401c8583036e384c717849d129e01dc4208d430532090c11f812f013e0044098894b04e506266cb81c115d202ba03bc0eb0b0607041978077001a130a0c3c36303030d5c02d8587067a108c3378181184619ac0e184630dbe353417a4185838e05b20c0c4db0c0105f600d8b3c82db05b46c341779b161aea0b6cdb109a101fe17f807e82c70c340b1412786ae049a00cc30d003102ee19f80ba81230d3c0484163989207ba09bc137155a046c5824137823e047454340bf817e005a031c93702da24d403185ab127904d60978273026704bc11682a117a20a3a097c28d051609745e8412780b618141dc82f4812f065c04b41258852139c61040c3823e36ea01cc0390185043e2a883d481d707042e640b381662e8a073c42314bd037e2c784b107c603b206dc0d716d5036663d8e2c81af13844d640c59816129a05fc423168102ce61685e6811f058c552402d805a171200dc841003501ce1ac807280ff00ac706407388560f7c60f8684803f17e4084401b8036007c0398cc700aa135c666843916462fec56682dd147e01fc61d8b1280ff1b045c5866f00a62c9a039c0bf00e601fc21c808f006637d454e80a900f9023e0998c45142501fe26b833b00fe00fc654839305c20bdc21f80d680ff02fc03980c506760b1c06c808f0292023c059811500fe2ab414f842b088203462b8838e80ff37d401681dd09ae296c2fb838300fe071c30f8bab03f217bc351838501a1023e0ee84d701b6023c06f80e192ee369a06fc3e5155a10ac1fb8571053e129a047c4d71bea023c52d8da70ce2187403f408f811e0f941ac842b024e0efc1fb8d2b0135036e5438df5146103665108df514f103161cb84d706760b1c61b84211a9e19c460480c480e7135c039817705ba19c406d8c4501b210e453c40db81b610e456b40db89ae05dc33880d998120e5c062c2e307ae338a05fc4391522060458981a709ae0cec1638d2905ba19bc566839717f61aa459180cb15dd01ce014810e803f006c17c80e705f2128419d82c706b6135c6f081230ce219bc60485f90caa007c09e8a751aae0e0c3208a830212171c54b401f872e2ecc5fd86a917b22a5c0658a828037006c00f807300aa058421c8b2480e7006c02a816101b60be402a8cb1166e2c6c5fd8ad300e630ec5234073805e036c17c80551a2204d405f401f8036007c039407f9b0e04ca039c0df087201cc0d08a3e80e7015419d806705f232c403f81b9199213ac6898a1d148a2924017818900e6136c0628e1080ff0be402a8cb101b6036458c401f8036037c17e805500ce0d6c21c801f00fe06e46898b27030e2b3203fc06100aa021458980af0d822ecc2f18cf71599007e17e8055024a00ac6588429026e10fc06d80bf002e134c0dc807f09862ce42be80728037007c1ad80e1003603ac0c28c45025e37d462e40eb86b6038409e80eb036a2a9200dc35b003e038400d8185116e05f462e418588722aba0becc45025f10e41ad8b43025e02d200dc35b003e03841ad801b027a2ba450d401b9a260d6c00d813d988a001200dcb9d0035038654c8439188a001459240d985f205f4070818e80d30f7c1ac80ec803f06140bf80691992007c06c8c450872284a06cc1b91a260bf40278c4501b234442ec86731382323455840d9991a29e200fc1b91a26332417c8031003e311450c8e0d09d610fc717401f988a006c21484251585006e027803105f20cec1638ba50766007c338866f0ce604f407b853d08ca195432f85d91c1a260c1878d3f0892052c00d406982fe01a406c81a3085210945b58bc714e1068e0b38133034300cc45141338872292a06cc33b034610a406c801680d301a421480d5002d01a617e804f0266005c03484df06c904ce17e804f0342270409986730bb23444646894f15ad04ce099806883430bf40d0833b0852109400b813d04c106262be8d5e80e710ac1ef8c1f01da01cc64c41879a2234044e04185887205fc0c38cc9030206242128125030906266228a96830f05fc21c818703122a440d3cdf5147d06260c481a385f206865d2819b8ce219540c7c5830382228c01288f0830f) (ReplayFast.packedGroup 6 0x2400c81b5010600444a5811700360d6c01c8001003a0844012ccb9148100760b18a14801300640da8d131082007400a8001067e0b14012804d00b604ac02986710cde302432a864307ae364c02f8e2b001228ec2238ce100da128a02fc00105a228dc0d48a2714e2046c22381150286128c2ce888e80a7016c00e84d70002014c678405b9082007400d8001067e016c52085f70706299c6708c0d01ad016e0268019036a020c0078e1e809b210400e84d70036000419f82c50446048c33780cb1482058c5224025803206d468980150036000419f82c5142a0134506401d802a006c00c81b5000200345328a1b1082020c5238011003a28e44a58d0b022e09ac02d401d801a000400c81b51a2628a450d88c902c629ba00acc450031000619f800d06b60bfc015801d1aea077426f8671057630241c189e500021904420835b003a077400689e5000a00044d982ff1aea19bc00d8497058a078c541816300d62a5a000c2ff1aea19cc2ec835b03ba001424b8bb314fe03dc00081930cfa2a62006c00d00f2006c01285f1084221045208015001a01e400d897100ce0582012c079001a006c4b8835b067e019c519894f1b2e288c03b84eb015e299c039842900be298a00ac167003100361ad8d9711460704007800d002a172c2f883b1004a02ba02dc1cf07de052c5c240258b0619e42758e1708e9005600a835b1b2e00340ee80ae802b03bc00c400d9146009419f8067001a134c02d85cb0be20e0c1d880150575016e6cb809f0032019c1ab83431082253c19f8079058a016c5168a1d029230cc522405b89be0cfc0518d8708c6172430286771c1d00360e08583098604a402d8357068600341bf820880f30bfc00e8d750cee1adc26f833f031e00ac15d8671058a128430e8d87036101360b1804c80e32eac62a406f861a0bcc23482b7021e1432026ca0b02922862011c1170175006600e803f06b600645178841147a052c0118a5313ca01f404080111a1609ac13e81af02be380a011c01d003228bc1f2835b1146160c6cb81c10b9617c4008800f015e043400d8093076229346bf807903d5006600e8967007e0d6c01c8103009a0bdc038816314a201bc4f280af1146160c03b80190c0a35fc00884710762008a026c01d007e0d6c0268a5100de27942fe894f143d01be1ee833d003a210451e803f06b62ecc6cb8a1f000a294c50881210cc5013600e8841147a00fc0bf812314a50076026803f00560bfc168835b00fe025c037808f03f6063c15d83610a3e111c33786731716176405f8049041e022400e86ef1a4e05ec12b81950c22184c0b4867b09e602da05fc2d100de0d6c04781fb031e111c0028841151d025e026803f00fe058c04b408f811e2d5204bc35b000a006c5a580cd153d01fe026803f00560bfc1ad807f067e005c03184d30576063c1c1843f01f101e617a847905dd008e64e805b07f6366c093809702a201e4011407f86b6013403f80af1b2d01fe1ad803900e501be1ad8341067a0272026cc45007e0554037804d05fe01fc0cd835e80ff0d6c2758063158501360da803f02aa01bc4208d13003600ac17f80bf01ee03ec03f835f084a115433886770ce6195434885d905aa344400083830a3e01340c882990022051455b8a99151a0f947018111061a09ec4674145888e2a0c3248e030ae22a6c26b814481f72b0467d8a96817f29fc53e80bf14e901be0aa803f05fe012403781b91a2632c40ab8c9b01f5055e17f802b01ee00746c684d30842055a07dc1bf15a101be0248155007e0bfc658806f036603340fa406f9a26326c02482ff196200ac0be80f717e603ec6c685d70842195416a83831a322c440378af282fb012417f8cb115da01bc568415582fe055401f82ff02c6006c55b812313962a4a0aac17f007e006c01582ff019a058c5fd815515cd05162c385be819b135c19f82ff1bc219dc35b81450cde2e2c0918049011200741078d27019a1bba05fc44700fd01be1a082ff088e188403786530cae2e2c339865c816f34441c4403f816e02fc525803f00360c0c52640bf887202dc0be80b7087202fc05b843906b605f40f98b43030e2edc58941f3953a01241ad89e303e608142c2820083e7128454e804903f9061e0df8a9c817f0cfc6688b41002e02fc26d8186816f311405b843906b607cc0ff8a5d09d6018c52f41ff9426296c08f841083e710e405b801b02c6295a0ddc01b14ad04de00d8a6480132e2c51680cb0012324205bcc45016e10e409b801b155105862758076826f006c02489cb02c22c7a05bc35b0072339c05b8137041a2aba09bcd49171619bc0298b6d09d627dc03b40ef89d604ca05bcce7037603bc1088299061a0ea44c78011001e342c4a582ab026203c405b82f308d215ec13882b719c903be26b8a8702c62ab409b812b084a11541ee8a7901de2ecc68981ff0e9d06ee02484d70376272c0f9821187ca0ea41aa83ab085631bc69e8c1f19aa334a0ddc4d700920d040b181370dde2e2c3378de1199a035c0dd41f3999a07ca106c1b909d604cc041800f1c5e160c2f885cb1c2e0ec423a420b87260e441f382da82b30d5c0ac4209888a35fa102c42b199d080e02984db030107f65a181fd1681080612f8db483fb33340fdc35b09c207820fcc35b09b607820fbc1cf189907d60b08b3683e7)))) (q (q (ReplayFast.packedGroup 6 0x34cc048412189ba183208ccbeb0b1e15a41f9411180520124607410f869a073c0a58b850115040e216838e81f7268c32d40f9840e0a3a077cc5500a503a635d85e70d6e065c20286d08003000408c40e7800225d2072c001132d03860008a6a81b7000459940d780022dc206ac00116ed034e0008b5081a3000459f40cf800229a2066c00114b1032e0008b5a817f00045b140bb80022d9a05bc001155502ce0008a24814b000457540a380022b6a04ec001169d025e0008a8a811f0004578408980022c3203fc001146901e60008b0a80eb000457e406f80022ca2036c001168d019e0008a6c80bf0004527405b80022c8202cc0011661014e0008b1680a3000459a404b8002290a023c001159d010e0008a7a8083000455d403f80022a52012c001156500760008a168037000455e401980022afa00ac0011541004e2e0867480130af4059400180120684000400990820022005cad301322bd2004c01500020d6c005801302de00041ad801d035a005400c801b156e337c00480e11581004e01f8341000200640ee8cdf0012004c012812c8027005400080190026351c6d3403f8682005400c801b038a2dd4092801980020d6c00e81ad002a0064552834100362d2c66f8b55084a047c0fc840906c500760058015003a000400d8b5f19be010c5b486dd155d007600a800b000200cc5a180a900ea07a200ac841002a00640fd801d007e006c1ad80010066002c02082c5035a011c6d386710cee19bc604862b1c5632fc0b88a9307ca1904253857107ee0f1454d8e3d00b1011e000835b002a00640fd801d007e010400581e702e5010600d80411b4e19c430e8d87001600045488043163d01060058001155a010c5ae403f8032007401f801906b60054005809d03f601042238d9c8083002c0008df5153900fe005800106b605e40d68a8e803b007400a801903f6369c6fd866e803b005400c81fb003a0d0401283630ce2302472186c5163100961ad842903c100760428001001627b45a0801b16ba0c44028801d0882118c2b88daf065a002c5e181ca80470f7c2158c1f0615005600c8841000237d40118cdf000237d400a801b09ae10ac2fb838f070615c40cc8441137a014454940158002337c00d8b15153e073c00a84471881008e00d83df0016000412f802319be002c58f81d71552108406880e88047006c0058b13167a2a741aa8c5519721874011401d89ae0cfc0e481bd0d721adc31685e90cee07b463c81391a9d006661d8000802b2e2c5d586c31ac9004e66f8b3680172f1c000c001001600540dd800100160054009803f067e006452d8025142600740738046804b000400a800b0032296c009803f004a297a00cc001007e00540058cd11426072400984e5019e006408b82f70bb9005667380150016006c314401580360cfc000803f0026353c33886771812187435b8014803b19dc33786b71716073200ac013000200fc2728d870081002e420801d002a10e4029804b0026000401f84e500920cfc0ee825f03b236d420183ff0015014e00a8439000200fc00984e5016a2a42025c013000200fc2728aad07162c8a00ac8410872005442081ab061a10e400e8d7f073e118c19f8053084a000401f80131a9e19c433b866f18121824315804b0cd6070c36f8117081e102c29d83db07b2000401f801309ca016c0c98c1b094e12940f88519088605aa02dc00104062c9a029c001067e004c59180db000200fc0c9801309ca19dc31581f1057a2daa025c6b70096004a026c50701d900760b1801c808312942538519173238fc0a6804108cd009619f84e50302077a009c013004a04dc00d8025002600046468a56804b004c00ec439000200fc00d80d510822c7a00ac001007e137c00d80b5163d004e0008013002a339c52e4015804a004c00a8ce70002284c51f804d14b6000401f84df03920d0400e404d800200fc1ad84df142607240ee835507be075407680af10b612bc42140478002310c01f4025804a004c0008a5d01a600940098a470002004c0128a5d007e0c141788604804b05d40098841000200fc0e3815914b6137c19f8a3f003b05b42c38a5e8027339c4208012802b000401f81dd06b62eda009c01500020074548803f09be0c842318013061a31a200ec00101aa00fa00ac001007e00545928cd1001202d200ac001007e334419f81ab061a118c6bf839f09be02d45918e3f084a1acc347821f15de0f942c18cec8027137c19f8a9116462c9c2118176801b0f94052807c801307741ad84e701c90006006835b067e00240ee84df000a00744f2800103922ecc009807d0022252c08b82d903aa36ec32c8835027620c2009c0011082004a000c35b0012077400689e5003a005400284df000228646d386711812390c33e8a0e8027004c0128009003a000416882c50352079451640138012007400a8001002607bc4ac812112f50076004801d00360054000816312da004c236401d86b600240ee800d000a006c000801c804b00546868008803313c4634804708c6336c66181bc802b00341ad800903ba00140008a1b002a1b7453740158002003400d816314c9002600c81b506b600e4000801b002a21040418d130022003c004894b1a16045c1378271009a0b640988659048603c402983ed00de0092029ca15075201ba026c0151082) (q (ReplayFast.packedGroup 6 0xe5c5e48431174e047c6f7812b07f60f5c2f08571181213640e4818d0042065c255843503aa22cc1c3851f1bce19fa014c02703ba007c0308001010a04a2013c01f000202f40138dd91106047c4da85e50d1e00a406b810080530004013811f003e26d42f48ba707ae03fa013c01f009200041cb86a9004e01746478074804f0004011c03b0531007e00f80010076008c014839b0636009a014c023000200ec00f834b07fa02145d98099004e02a403a80d107ba0b14321868d01ad009e14c805e8047007c000834b001637644418bc908620e5c6178a2f14960b146748c371802134c1bb401f8002077400f839b1bb2021418d8128803f07740008085003e04a408f8001195e0ff4042812b03ba002c250808509de07540ab401f823e007c1628001174e0f5c0d1401f8002007c08f808507fa04ac6898431072e30bc1fd82830286297a00fcbc9000300046a2800b004e0b1400080230696021408f8149005a13640e4801f0db207442f381ef10820f5c35b8af70da2018c21881d5005100b60008431000230bc00b84270b0e047c1fe8085005a04fc5f58045114a0b645f48659126604ec443402d800230bc00b80270696008c1628149023e0ff4042812b145e01140aa858f096215a420e8afa804f009c6e2800112ba2104593801f1625009e6e28001175a02b4218895d006e2c9a006c00b088e0b1461b8383094a2ed46704001801a00cc0058027010a047c42082990002022c2f085e70c3a1adc077808903de0142006c00d005a047c4e58cb9009500b600580490046009c6f785e1108201340168050809b01346f7400d810a02bc03e8027001600f4006805f0096047c0f7400d809200f40058027058a33a40068075031a023a006c049007a004404280af004e0d2c1fe800d1a16045c0e982ab010e04c42f080f10c3a03bc00580e90392214a013c0270872034400f80ba804f009c21c8c3b0199009e01180270092059417b8ca9139601fa02ec43901a1013600584d50bce1adc0fb402987fa002c250840507fe249445a892710aa03c41b3804d075d008e420805d0046002c03c8acb12ba2b5c162807b088e00a203ccd4500bb008c05180790046272c051402380ba008c15e88410016063456a405d80ba007c052405d803e30bc5154023804601744e58079808e30ec09380b280bb0174011c84112ba01e46a28023159501e66a280790016111c162802300f600a60558a1f023e00a203dc00b06e62b6400b812305f630bc50f40798696002c6a28ad703921364061405d8046028a014c04917fa33a456c80631591008e08f834b00160724636400b8046002c014805d065e0d9c075405d80460c7c02e80231a46002a02ec431004500a601184310182002e01180291a5a0c1c031805d00f2002c537801f14e5002e0058023005201e41bb84d31add01e60148023060e018c02e8d2d0122294c58080db16a900a60118091005201e46178a5280f301e40148023185e2992014c091001600a41808b4a805301ec04880d316aa008c4ae8b4305f600a41f28b0101b737bc2f2868f01af085400b4029801600a40118091174e059456f40d38122008c4ae8b4305f610c41a88bfb07be03d456f407b80462574005811119420bec03d89c901ee2b8a048cd45004501e60e4818b001500e626e8184803f007c36c4023801602440428189193e06e40408c17010a054c1a68d1303ba00e42c1802301a6081c135828f01aa073c0878c7f0dda33cc08d807881ab160c2e5813f12960e5421582d9044d008e14c80110b0606e403b81331c2e090c11f84ff1296008c09840d38b060a2c09782071c5d02460058c9f01221b1c07040918122035408f8cb900150246019800b19be035c14c884501a5022e042834d0115002e420800a80c702441a7830705d9007e2f386b70249002e005801f06a22e542178dd317f60f7c01a8a4715a62c940b18b2d05f603d200fc00b02fe036a005c00b01b602140c480591992012c6f780510bce1adc031400b9a8a007c0058c2f148d002e6a2801f166e2c6c36c85e50d1e17842fc808502b2002c10a8b3a82b3257459289cd0212055457a80911659007e16f801e81830c7c18a401f803e02ac62c401f8862007c5228b2316321aec2f1831f061217643308b2b05f604146a08bf301e60e7c1e98ad0803f007c711843102be03040ac8ac682bf10c45658159872e344c1fd8c51096e1af2060c6d90bca1a3c10a894f15a9007e00f8b13147e0304593401f8862056400f8309162a0304597401f947a258c52086d90122178400f8a2c82b3047c0aa8cbd147a17842f385f90d220424516813f0ae204845244155805e0bec0b241138226055420d41578392136445c415587d2159c076415189ba161c495407f829e016a03cc07f00f105360248432820f134c35e410195f22f2456b4035885a0d441ef8c1f062600d2044c4d5189901fe03f8cdf0111018e03184d303ed03fe1628100806b37fc01a8351072603fc083820a828b02d402d4143884e0af445f40f5923e2fca060c0f7023e37bc65b80f4805b052c223802f058a182432a802d02ba0304670413987ca03b209bca57108a210451f412d819602ec0e2819c811700040454129815e2eca093c049029d03ee07d8ce0824b13740fb4123806212a203bcd3100ed048621381208123) (ReplayFast.packedGroup 6 0x6c00c82df172a01b400b803a8047006c0e0801903aa067c12f84e908b22e54641803b01be054402a401f89d2116464186bc80370064274809900ed006600a801b003e06e46898d0f0031007e00a8189003500560218003002a00c400f8bb3139602ba00fc003003d00560018015003f10e400c40158006007c0118014803f13640218003016a007200bc02100a9001e17d80d90209000e003895d000621040364007800e10c46a2802b002e134c26c89c90d7a0ddc0458c51006e0e0c02782fb0079005e0018d45002e210403c40178862000c4208017017200b200bc2c50c4e189460484a70ae2040c09f802700d601ea003c0030086210403040039a8a000c021895d00a2069c02940039a8a10c422382c500060ce41968351069e2e9c0038017006e012404582fb02921884044865b027e1aac00f4017858a13640ed896f1c860e0c17d86a31a3201340358084800f0b1402180a5007e00cc0ed814907063464043400388620b1402186bd09a6000c05281db1c860e0c3518d19010e01ac2fb803e80071af42698003002e001c01b82fb0245001e00b843102c6018c09580df009202340444003888e076c0c98e430706056c35386ad000e1764305862d00ca000c0f880f3018e086415e80dd0121010e617800a808333bc005403d87323442009c013005f00f4002c01d005e001402d8393005e0074002831900b500be01e801d01ce00bc03980ce805f00bc420804a804b00741ac80cf10820094025403d988a0072017c05f004b0084033401980b600f40a9800b003a010c07b80b1005e045403f8019003606240db8c170b06365c06a80f900ed0066005801d00fa02bc14c81b500222ea44a58d0b05f609bc138802502c600642c780411c1221d2017c05b005e002c00e804301ee020400d8189036e172c2f883c510d5020601e800b003a010c07b807d015e0a640da8011175221ac4a582fb0cb200940b182d880fb020403e8d430022005468581db04fa0e0c701402f80b6002c00e804301ee00bc03f80970bf62e242f785ff19660e0c2fb8041023a05042138018812f010c01e81090082025c017800b003a17dc1c180fd1965025e21f8447003619e40c4403d806200f4005808300fa06cc057405b812e210402d4097813e034404b80b31bea0332059c1530166051204fcd43013e025a059c4dd017500060008a1a8163000407240ad80022ada055c001155d02a60008aa4814b000450840998002262a04bc001016d02460008a80811f000453f408b800229da044c0011509021e0008a0c810b0004544407f8002025a03dc001150501e60008a8e80e300044aa406d80022a42030c001141d01760008a7480b3000454640438002010a02ac0011561014e0008a1280a3000454e404d80022ad2024c001154501060008040807f000450c403b80022ab201cc001158100de0008a9e806700045054031800200fa016c0011535009e0008a96804b0004012401d8002007200dc001003500660008018802b000400a4021869200e2009cdf50017000400c80011876005415e81a10036138c0098325178e32b405b8043005e210401f800b0296183c0ed84a50c060e0c35385f70c1601040ae84270192051a009c001064a068400d8c3b002a06440d2803f00162f1c05b803101620062006c5870692109c206400b800210fc2238bb1016d002656280018042002c00984d900020634024895d001a0d344208009164d000600080211ba62574006801302c604da010c00d00020f7c215801300162104615805b031a033466f812c801b0004005801309b20d342158841001a0004010800b1ba6004c26c834d004e058c5208a4900aa0022013c001001600841a8801309b20d341ef842b00921aec0a685e30b0a058c330841b073e35040048b2e80430004009800b004221042fb838303b6058c03740218026002c26c800108560e3c36085710189000601080130002002c1a684d9004e25742188841185e29140068a5a804f000401080cf178e02fc009800b1082079c02c40219082004c000800b09b21aec0c685e100b230244ae84311646065c1eb80e2802700040098021013a30bc528802d070625745a0802715ba00bc193843715fe018c5a4402d801600840098001013a25745a082c508620d346288107186d009e00580210026000404e895d16820b14218834d13920e5c2698c368043351400080131876033c024814f10820162009c0211a8a004c4e38020802700b40108027070600cc01582fb002500ce0108383001600b46e980fb0cd100b621583df00420d446e9895d004e01545fd808515ae292c07a80f705ee37fc26989c7002e00a41db83b503aa097c43e818310f50086016805d005a2104029842b001600cc03a80211a3100ce016884100a62fec05189f1004d00b6420800b087200cc01b844708560f7c05d802d00e21a8c2664037887230ec1ef842b00160144025805b005a00dc35384cc806f009c17d8bfb008e17645f94033887230ec01383df08562fec0058033008e0144025805b005e00b417d86068067331c013c02702c6351421c80cb07be10ac016800b18ee2104037402d8ae20fda014c11301d9009e013816300d9009e0b18dd31802053c4208b1480430e0c07d401f8ae2128c00b4001800200a400f802703ba02f41fe800b010a))) (q (ReplayFast.packedGroup 4 0x58c5fd8029015a023c1cf8006800300040058013005e02841a980051be6294a009c01b12ba004a00dc01b0002007400584a117b21afc02f401d988a002a002c4ed1bda002a000c00b0002077405080048003004c35f800080170004005801c8003000c00b80008037033402980a100360a2452d401b819a014c00d8a4b00ae28fc0108a5e8037014c1b880cc8023005c00a8038800f03dc003400f991a003c24e850109f2141428184fd002e0f8c2bb810b00d20d4c62281c1129e37d40418d97108203ac4e28011003602541fb83f909a612041e28383003e028c02f809d055201d200fc01706a6016c4a78357004a007c01182fb016a01ba011c0f7038e21e200fc0b5008d003e00b81c1129e020c6cb88410b060044007832d065e386c00d8134801f0704041800f0022005c6228583108234c44a7801f0272380c685826f0936160c013828f0a6e008c11340278582008e11982b6803f160c00f8d9b00460a34145853704ba089a011cdc304e60aac04d401f8b0604d200dc0ed0126043200bc017014e006200bc01903aa007c4a7802d002e01742c181031c46009c095807b022a222a00bc023003600640e08017032600ac6c3861f0c1633fc274843f1c29007e0e0801f003100b60e3801a804707040208071003213a403b40178046) (q (ReplayFast.packedGroup 2 0x6000895d003100060008015002e023a000c0011a8a0062000c0170032001c00280430002018c001801100b2003400440018002001400c84310006004405680a9009e0bec68885d70bb617e4348810900b204fc2b881210011001e00a80170155001600c8dd3003200d41a88001085e000c5ca80ab07be) (ReplayFast.packedGroup 1 0xf0006000421c805a800304f4000400398ea0006000801917920e5c218801717f604ac00a803900b2047408c80450011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20967 : (runProg 6 (evenMask 217) (s20967,get4 s20967 0) p20967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h38 h46 h52 h55 h70 h80 h85 h94 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u110 (R u94 (R u70 Z717 70) 94) 110)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u110 (R u101 (R u70 Z1940 70) 101) 110)
  have u44 := (R u108 Z2223 108)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s20967 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4644,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1244,Z6610,Z1244,Z1244⟩,Z2388,Z3472⟩,⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u78 78) u102 102),Z4988,(R (R (R u70 (R Z297 u69 69) 70) u78 78) u102 102),(R (R (R u70 (R Z297 u69 69) 70) u78 78) u102 102)⟩,⟨(R u94 Z1539 94),(R Z7052 u128 128),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u116 Z2685 116),Z3713⟩,⟨⟨(R Z612 u80 80),(R Z5473 u22 22),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1845,Z7340,Z1845,Z1845⟩,(R u121 Z2939 121),(R Z4016 u8 8)⟩,⟨⟨(R u91 Z967 91),(R Z6026 u128 128),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2112,(R u110 (R u94 Z3203 94) 110),(R Z4356 u22 22)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4708,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 Z1350 94),Z6754,(R u94 Z1350 94),(R u94 Z1350 94)⟩,Z2435,Z3524⟩,⟨⟨(R u70 Z383 70),(R Z5156 u78 78),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u91 Z1580 91),Z7110,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2753,Z3792⟩,⟨⟨Z739,Z5544,Z739,Z739⟩,⟨(R u108 Z1862 108),Z7523,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z2955 57),Z4100⟩,⟨⟨(R u116 Z1028 116),Z6178,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R Z2193 u44 44),Z3270,Z4432⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4792 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1390 91),Z6797,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2547,Z3577⟩,⟨⟨Z469,Z5276,Z469,Z469⟩,⟨(R (R Z1657 u80 80) u128 128),Z7164,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R Z2804 u102 102),Z3837⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5760,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u37 Z1962 37),Z7647,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4188 u78 78)⟩,⟨⟨(R u94 (R u70 Z1141 70) 94),Z6369,(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,(R u108 Z2260 108),Z3288,Z4512⟩⟩,⟨⟨⟨Z141,(R Z4877 u8 8),Z141,Z141⟩,⟨(R u91 Z1423 91),Z6848,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2592,Z3645⟩,⟨⟨(R Z510 u78 78),Z5339,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1763 u102 102),(R Z7237 u128 128),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2873,Z3876⟩,⟨⟨Z910,Z5975,Z910,Z910⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z7740 u128 128),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z3136 121),Z4272⟩,⟨⟨Z1208,Z6482,Z1208,Z1208⟩,(R u110 (R u101 Z2307 101) 110),Z3384,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4660,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6706 u128 128),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2401,Z3489⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z5058 u22 22) u78 78),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u94 (R Z1549 u78 78) 94),Z7059,(R u94 (R Z1549 u78 78) 94),(R u94 (R Z1549 u78 78) 94)⟩,(R u116 Z2690 116),Z3722⟩,⟨⟨(R Z640 u5 5),(R Z5485 u22 22),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u116 Z1850 116),(R Z7361 u128 128),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u121 Z2943 121),(R Z4040 u8 8)⟩,⟨⟨(R u91 Z979 91),Z6122,(R u91 Z979 91),(R u91 Z979 91)⟩,(R (R Z2140 u44 44) u46 46),(R u55 Z3220 55),Z4372⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4724,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z1377 27),Z6761,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u16 Z2455 16),Z3547⟩,⟨⟨(R u70 Z391 70),(R Z5213 u22 22),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u91 Z1590 91),Z7128,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R (R Z2778 u22 22) u38 38) u53 53),Z3814⟩,⟨⟨(R Z771 u80 80),Z5569,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z7531,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,(R u121 Z2975 121),Z4120⟩,⟨⟨Z1036,Z6202,Z1036,Z1036⟩,(R u108 Z2198 108),Z3274,Z4456⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4807 u8 8) u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1395 27),(R Z6805 u128 128),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2561,Z3591⟩,⟨⟨Z478,Z5312,Z478,Z478⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7176,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u55 Z2815 55),Z3854⟩,⟨⟨Z830,Z5788,Z830,Z830⟩,⟨(R u55 (R u37 Z1972 37) 55),Z7655,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,Z3052,Z4220⟩,⟨⟨(R u55 Z1158 55),Z6389,(R u55 Z1158 55),(R u55 Z1158 55)⟩,(R u108 Z2264 108),Z3326,Z4528⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4905 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1428 91),Z6858,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u116 Z2623 116),Z3666⟩,⟨⟨(R u27 Z531 27),(R Z5422 u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1787,Z7269,Z1787,Z1787⟩,(R u116 Z2897 116),Z3881⟩,⟨⟨Z924,Z5990,Z924,Z924⟩,⟨Z2054,Z7760,Z2054,Z2054⟩,(R u121 Z3143 121),Z4288⟩,⟨⟨(R Z1223 u22 22),Z6536,(R Z1223 u22 22),(R Z1223 u22 22)⟩,(R u101 Z2316 101),Z3390,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4676,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6736,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2409,Z3508⟩,⟨⟨Z334,(R (R Z5073 u22 22) u78 78),Z334,Z334⟩,⟨(R u27 Z1554 27),Z7085,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2694 116),Z3756⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z5504 u22 22),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R u116 Z1854 116),Z7389,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 Z2947 57),Z4060⟩,⟨⟨Z989,Z6134,Z989,Z989⟩,(R u108 Z2145 108),(R (R Z3259 u119 119) u128 128),Z4392⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4737 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1381 91),Z6769,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u110 (R u108 Z2472 108) 110),Z3564⟩,⟨⟨Z406,(R Z5221 u22 22),Z406,Z406⟩,⟨(R u91 Z1597 91),(R Z7136 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2788,Z3820⟩,⟨⟨(R Z775 u80 80),Z5716,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u101 Z1898 101),Z7541,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2979 121),(R Z4148 u78 78)⟩,⟨⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z6254,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,(R u108 Z2250 108),Z3278,Z4472⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4816 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1399 27),Z6824,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u116 Z2568 116),Z3620⟩,⟨⟨Z484,(R Z5318 u22 22),Z484,Z484⟩,⟨Z1712,Z7210,Z1712,Z1712⟩,(R u55 (R Z2830 u53 53) 55),Z3861⟩,⟨⟨(R Z878 u85 85),Z5872,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1986 101),Z7664,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u116 (R u108 Z3092 108) 116),Z4240⟩,⟨⟨(R Z1195 u85 85),(R Z6400 u128 128),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u108 Z2268 108),Z3339,Z4544⟩⟩,⟨⟨⟨Z185,(R Z4956 u22 22),Z185,Z185⟩,⟨(R u94 Z1483 94),(R Z6877 u128 128),(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u116 Z2674 116),Z3690⟩,⟨⟨(R u91 Z557 91),(R Z5433 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1814,Z7312,Z1814,Z1814⟩,(R u57 Z2917 57),(R Z3976 u8 8)⟩,⟨⟨Z932,Z5996,Z932,Z932⟩,⟨(R Z2058 u102 102),Z7773,(R Z2058 u102 102),(R Z2058 u102 102)⟩,Z3158,Z4304⟩,⟨⟨(R (R Z1227 u8 8) u22 22),Z6557,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,(R u110 Z2367 110),Z3417,Z4608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4692,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1307,Z6743,Z1307,Z1307⟩,Z2427,Z3515⟩,⟨⟨(R Z349 u69 69),(R (R Z5098 u22 22) u78 78),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u27 Z1564 27),Z7092,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u116 Z2699 116),Z3780⟩,⟨⟨(R u16 Z725 16),(R Z5508 u22 22),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7507,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u57 Z2951 57),Z4080⟩,⟨⟨(R Z1013 u52 52),Z6150,(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u108 Z2157 108),Z3266,Z4412⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4774 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1385 91),Z6776,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 Z2529 121),Z3570⟩,⟨⟨(R u65 Z450 65),Z5231,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u16 Z1616 16),(R Z7144 u128 128),(R u16 Z1616 16),(R u16 Z1616 16)⟩,Z2797,Z3825⟩,⟨⟨(R u16 Z787 16),Z5749,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1958,(R Z7560 u128 128),Z1958,Z1958⟩,(R u57 (R u27 Z3003 27) 57),(R Z4168 u78 78)⟩,⟨⟨(R u70 Z1137 70),Z6362,(R u70 Z1137 70),(R u70 Z1137 70)⟩,(R u108 Z2254 108),Z3282,Z4492⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4821 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1403 27),Z6840,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u116 Z2580 116),Z3637⟩,⟨⟨(R Z506 u78 78),(R Z5326 u22 22),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1737 u38 38),Z7229,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u55 Z2863 55),Z3868⟩,⟨⟨(R Z905 u22 22),Z5965,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u101 Z1999 101),(R Z7686 u128 128),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z3112 57),(R Z4256 u22 22)⟩,⟨⟨(R Z1199 u119 119),Z6456,(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u37 Z2287 37),Z3353,Z4560⟩⟩,⟨⟨⟨(R u70 Z285 70),Z4969,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u94 Z1531 94),Z7043,(R u94 Z1531 94),(R u94 Z1531 94)⟩,(R u116 Z2679 116),Z3696⟩,⟨⟨(R Z589 u44 44),(R Z5451 u22 22),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1819,Z7333,Z1819,Z1819⟩,(R u121 Z2931 121),(R (R Z3992 u8 8) u22 22)⟩,⟨⟨Z936,Z6000,Z936,Z936⟩,⟨(R Z2063 u102 102),(R Z7811 u128 128),(R Z2063 u102 102),(R Z2063 u102 102)⟩,(R u94 Z3193 94),(R Z4328 u22 22)⟩,⟨⟨Z1240,Z6570,Z1240,Z1240⟩,(R u110 (R (R Z2380 u78 78) u102 102) 110),Z3443,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4648,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1245,Z6618,Z1245,Z1245⟩,Z2392,Z3473⟩,⟨⟨(R (R (R u70 (R Z298 u69 69) 70) u78 78) u102 102),Z5017,(R (R (R u70 (R Z298 u69 69) 70) u78 78) u102 102),(R (R (R u70 (R Z298 u69 69) 70) u78 78) u102 102)⟩,⟨(R u94 Z1541 94),Z7054,(R u94 Z1541 94),(R u94 Z1541 94)⟩,(R u116 Z2686 116),Z3716⟩,⟨⟨Z618,(R Z5478 u22 22),Z618,Z618⟩,⟨(R u108 Z1846 108),(R Z7342 u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2940 121),(R Z4020 u8 8)⟩,⟨⟨(R u91 Z971 91),Z6101,(R u91 Z971 91),(R u91 Z971 91)⟩,Z2117,(R u110 (R u94 Z3204 94) 110),(R Z4360 u22 22)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4712,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u94 Z1351 94),Z6755,(R u94 Z1351 94),(R u94 Z1351 94)⟩,Z2443,Z3525⟩,⟨⟨Z385,(R Z5172 u78 78),Z385,Z385⟩,⟨(R u91 Z1584 91),Z7113,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2774 u38 38) u53 53),Z3810⟩,⟨⟨Z761,Z5550,Z761,Z761⟩,⟨(R u116 Z1863 116),Z7526,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z2956 57),Z4108⟩,⟨⟨(R u116 Z1030 116),Z6186,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R Z2194 u44 44),Z3271,Z4436⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4799 u8 8) u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1392 91),Z6798,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2548,Z3578⟩,⟨⟨Z471,Z5297,Z471,Z471⟩,⟨Z1659,(R Z7166 u128 128),Z1659,Z1659⟩,(R Z2805 u102 102),Z3839⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5767,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u37 Z1969 37),Z7649,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 (R u91 Z3038 91) 121),Z4192⟩,⟨⟨Z1148,Z6370,Z1148,Z1148⟩,(R u108 Z2261 108),Z3317,Z4516⟩⟩,⟨⟨⟨Z161,(R Z4888 u8 8),Z161,Z161⟩,⟨(R u91 Z1425 91),Z6851,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2594,Z3661⟩,⟨⟨(R Z511 u78 78),Z5381,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1765,Z7254,Z1765,Z1765⟩,Z2874,Z3877⟩,⟨⟨Z911,Z5976,Z911,Z911⟩,⟨(R (R Z2035 u8 8) u38 38),Z7743,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z3137 121),Z4276⟩,⟨⟨Z1210,(R Z6490 u128 128),Z1210,Z1210⟩,(R u110 (R u101 Z2310 101) 110),Z3385,Z4580⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4664,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6731,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2404,Z3491⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z5059 u78 78),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u94 (R Z1550 u78 78) 94),Z7060,(R u94 (R Z1550 u78 78) 94),(R u94 (R Z1550 u78 78) 94)⟩,(R u116 Z2691 116),Z3750⟩,⟨⟨(R (R Z665 u69 69) u78 78),(R Z5500 u22 22),(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨Z1851,Z7362,Z1851,Z1851⟩,(R u121 Z2944 121),(R Z4044 u8 8)⟩,⟨⟨(R u91 Z980 91),Z6124,(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2142 u46 46),Z3221,Z4376⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4728,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1378 91),(R Z6763 u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u110 (R u108 Z2462 108) 110),Z3550⟩,⟨⟨(R u70 Z392 70),(R Z5218 u22 22),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u91 Z1591 91),Z7129,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2779 u22 22) u38 38),Z3816⟩,⟨⟨(R Z772 u80 80),Z5583,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u101 Z1894 101),Z7534,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2976 121),(R Z4128 u78 78)⟩,⟨⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z6222,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,(R u108 Z2201 108),Z3275,Z4460⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4810 u8 8) u22 22),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z1396 27),Z6819,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R Z2562 u52 52),Z3593⟩,⟨⟨Z480,(R Z5313 u22 22),Z480,Z480⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7203,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u55 Z2824 55),Z3858⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5869,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1973 37),Z7657,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z3074 u52 52),Z4228⟩,⟨⟨(R u21 Z1160 21),Z6390,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u108 Z2265 108),Z3327,Z4532⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4906 u22 22) u78 78),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1447,Z6860,Z1447,Z1447⟩,(R u116 Z2624 116),Z3668⟩,⟨⟨Z534,(R Z5425 u22 22),Z534,Z534⟩,⟨Z1788,(R Z7271 u128 128),Z1788,Z1788⟩,(R u116 Z2898 116),Z3883⟩,⟨⟨Z929,Z5992,Z929,Z929⟩,⟨Z2055,(R Z7762 u128 128),Z2055,Z2055⟩,(R u121 Z3144 121),Z4292⟩,⟨⟨(R (R Z1224 u8 8) u22 22),Z6538,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,(R u101 Z2317 101),Z3412,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4680,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6738,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2414,Z3509⟩,⟨⟨Z335,(R (R Z5088 u22 22) u78 78),Z335,Z335⟩,⟨(R u27 Z1558 27),Z7086,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u116 Z2696 116),Z3763⟩,⟨⟨(R Z670 u69 69),(R Z5505 u22 22),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u108 Z1855 108),Z7502,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z2948 57),(R Z4064 u22 22)⟩,⟨⟨Z1001,Z6136,Z1001,Z1001⟩,(R u110 (R u108 Z2154 108) 110),(R Z3260 u128 128),Z4396⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z4753 u8 8) u22 22) u78 78),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z1382 91),Z6770,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2488,Z3566⟩,⟨⟨(R u1 Z411 1),Z5226,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1598 91),Z7137,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2790,Z3822⟩,⟨⟨(R u16 Z778 16),Z5737,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u101 Z1899 101),Z7543,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2980 121),(R Z4152 u78 78)⟩,⟨⟨(R u70 Z1133 70),Z6258,(R u70 Z1133 70),(R u70 Z1133 70)⟩,(R u108 Z2251 108),Z3279,Z4476⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4818 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1400 27),Z6826,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u116 Z2570 116),Z3632⟩,⟨⟨Z488,(R Z5323 u22 22),Z488,Z488⟩,⟨Z1726,Z7212,Z1726,Z1726⟩,Z2859,Z3862⟩,⟨⟨Z883,Z5958,Z883,Z883⟩,⟨(R u101 Z1988 101),(R Z7666 u128 128),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u116 (R u108 Z3098 108) 116),Z4244⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z6453,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u108 Z2271 108),Z3341,Z4548⟩⟩,⟨⟨⟨Z189,(R Z4960 u22 22),Z189,Z189⟩,⟨(R Z1499 u85 85),(R Z6882 u128 128),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u116 Z2675 116),Z3691⟩,⟨⟨Z565,(R Z5445 u22 22),Z565,Z565⟩,⟨Z1815,Z7315,Z1815,Z1815⟩,(R u57 Z2921 57),(R (R Z3980 u8 8) u78 78)⟩,⟨⟨Z933,Z5997,Z933,Z933⟩,⟨(R Z2059 u102 102),(R Z7775 u128 128),(R Z2059 u102 102),(R Z2059 u102 102)⟩,(R (R Z3181 u30 30) u46 46),Z4308⟩,⟨⟨Z1232,Z6558,Z1232,Z1232⟩,(R u110 (R Z2376 u102 102) 110),Z3427,Z4612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1329 u30 30),Z6745,(R Z1329 u30 30),(R Z1329 u30 30)⟩,Z2429,Z3517⟩,⟨⟨(R Z352 u69 69),(R (R Z5099 u22 22) u78 78),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u27 Z1565 27),(R Z7094 u128 128),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 Z2732 101),Z3782⟩,⟨⟨(R u16 Z726 16),Z5514,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u108 Z1859 108),Z7509,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2952 57),Z4084⟩,⟨⟨(R Z1014 u52 52),Z6158,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u108 Z2158 108),Z3267,Z4416⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4777 u8 8),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z1387 91),(R Z6778 u128 128),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2532 121),Z3572⟩,⟨⟨Z455,Z5233,Z455,Z455⟩,⟨(R u16 Z1623 16),Z7147,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R Z2800 u102 102),Z3830⟩,⟨⟨(R u16 Z789 16),Z5750,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u37 Z1959 37),(R Z7565 u128 128),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4176 u78 78)⟩,⟨⟨(R u94 (R u70 Z1138 70) 94),Z6364,(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,(R u108 Z2255 108),Z3283,Z4500⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4822 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1404 27),Z6843,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u116 Z2581 116),Z3639⟩,⟨⟨(R Z507 u78 78),Z5329,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1759 u102 102),Z7230,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u55 Z2867 55),Z3873⟩,⟨⟨(R Z906 u22 22),Z5966,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z2011,Z7733,Z2011,Z2011⟩,(R u57 Z3117 57),Z4260⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z6458,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,(R u37 Z2290 37),Z3357,Z4564⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u78 78),Z4972,(R (R u70 (R Z294 u69 69) 70) u78 78),(R (R u70 (R Z294 u69 69) 70) u78 78)⟩,⟨(R u94 Z1533 94),Z7045,(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u116 Z2680 116),Z3708⟩,⟨⟨(R u108 Z600 108),(R Z5452 u22 22),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1822,Z7334,Z1822,Z1822⟩,(R u121 Z2934 121),(R Z3996 u8 8)⟩,⟨⟨(R u27 Z941 27),Z6009,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u57 Z2067 57),(R Z7816 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u110 (R u94 Z3194 94) 110),(R Z4332 u22 22)⟩,⟨⟨Z1241,Z6572,Z1241,Z1241⟩,(R u110 (R (R Z2381 u78 78) u102 102) 110),Z3445,Z4628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4652,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1246,(R Z6626 u128 128),Z1246,Z1246⟩,Z2394,Z3475⟩,⟨⟨Z300,Z5020,Z300,Z300⟩,⟨(R u94 Z1544 94),Z7056,(R u94 Z1544 94),(R u94 Z1544 94)⟩,(R u116 Z2687 116),Z3718⟩,⟨⟨Z621,(R Z5479 u22 22),Z621,Z621⟩,⟨(R u116 Z1847 116),Z7357,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z2941 121),(R Z4028 u8 8)⟩,⟨⟨(R u91 Z973 91),Z6102,(R u91 Z973 91),(R u91 Z973 91)⟩,Z2137,Z3211,(R Z4364 u22 22)⟩⟩,⟨⟨⟨Z35,Z4716,Z35,Z35⟩,⟨(R u94 Z1352 94),Z6756,(R u94 Z1352 94),(R u94 Z1352 94)⟩,(R u16 Z2444 16),Z3545⟩,⟨⟨Z386,(R Z5177 u78 78),Z386,Z386⟩,⟨(R u91 Z1585 91),Z7115,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R (R Z2776 u22 22) u38 38) u53 53),Z3811⟩,⟨⟨Z764,Z5559,Z764,Z764⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7528,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2973 121),Z4112⟩,⟨⟨(R u116 Z1031 116),Z6194,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R Z2195 u44 44),Z3272,Z4444⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4800 u8 8) u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1393 91),Z6801,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2558,Z3579⟩,⟨⟨Z472,Z5305,Z472,Z472⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7171 u128 128),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u55 Z2811 55),Z3840⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z5782,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u55 (R u37 Z1970 37) 55),(R Z7651 u128 128),(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,(R u121 (R u91 Z3040 91) 121),Z4200⟩,⟨⟨(R u21 Z1151 21),Z6371,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u108 Z2262 108),Z3319,Z4520⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4889 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1426 91),Z6853,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u55 Z2606 55),Z3663⟩,⟨⟨(R u27 Z518 27),(R Z5418 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1773,(R Z7256 u128 128),Z1773,Z1773⟩,Z2875,Z3879⟩,⟨⟨Z921,Z5982,Z921,Z921⟩,⟨(R (R Z2037 u8 8) u38 38),Z7745,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z3138 121),Z4280⟩,⟨⟨Z1219,(R Z6492 u128 128),Z1219,Z1219⟩,(R u110 (R u101 Z2311 101) 110),Z3386,Z4584⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4668,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6732,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2406,Z3495⟩,⟨⟨(R Z326 u5 5),(R Z5066 u78 78),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u94 (R Z1551 u78 78) 94),Z7065,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,(R u116 Z2692 116),Z3752⟩,⟨⟨(R (R Z666 u69 69) u78 78),(R Z5501 u22 22),(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z7372,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u121 Z2945 121),(R Z4048 u8 8)⟩,⟨⟨(R u91 Z982 91),Z6130,(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R Z2143 u44 44) u46 46),Z3234,Z4380⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4732,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1379 91),Z6765,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u110 Z2463 110),Z3551⟩,⟨⟨(R u70 Z395 70),(R Z5219 u22 22),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u91 Z1592 91),Z7132,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2781,Z3817⟩,⟨⟨(R Z773 u80 80),Z5616,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 Z1895 101),Z7536,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2977 121),(R Z4136 u78 78)⟩,⟨⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z6224,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,(R u108 Z2205 108),Z3276,Z4464⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4811 u8 8) u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z1397 27),Z6820,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2563 u52 52),Z3596⟩,⟨⟨Z481,(R Z5315 u22 22),Z481,Z481⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7205,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u55 (R Z2827 u53 53) 55),Z3859⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5870,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u55 (R u37 Z1974 37) 55),(R Z7659 u128 128),(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,(R (R Z3076 u44 44) u52 52),Z4232⟩,⟨⟨(R u21 Z1162 21),Z6392,(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u108 Z2266 108),Z3331,Z4536⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4937 u22 22),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1470 u30 30),(R Z6862 u128 128),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u116 Z2630 116),Z3670⟩,⟨⟨(R u91 Z544 91),(R Z5428 u22 22),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1812,Z7284,Z1812,Z1812⟩,(R u116 Z2904 116),Z3890⟩,⟨⟨Z930,Z5993,Z930,Z930⟩,⟨Z2056,(R Z7767 u128 128),Z2056,Z2056⟩,(R u121 Z3149 121),Z4296⟩,⟨⟨(R (R Z1225 u8 8) u22 22),Z6549,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,(R u101 Z2320 101),Z3413,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6739,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2415,Z3510⟩,⟨⟨Z336,(R (R Z5090 u22 22) u78 78),Z336,Z336⟩,⟨(R u27 Z1559 27),Z7087,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 Z2697 116),Z3775⟩,⟨⟨(R u16 Z672 16),(R Z5506 u22 22),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u116 Z1856 116),Z7503,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 Z2949 57),Z4068⟩,⟨⟨(R Z1011 u52 52),Z6138,(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u110 (R u108 Z2155 108) 110),(R (R Z3262 u119 119) u128 128),Z4404⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4754 u8 8) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1383 91),Z6771,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u57 Z2490 57),Z3568⟩,⟨⟨(R u65 Z437 65),Z5228,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1606,Z7140,Z1606,Z1606⟩,Z2792,Z3823⟩,⟨⟨(R u16 Z783 16),Z5747,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u101 Z1901 101),(R Z7545 u128 128),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2981 121),(R Z4156 u78 78)⟩,⟨⟨(R u94 (R u70 Z1135 70) 94),Z6274,(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,(R u108 Z2252 108),Z3280,Z4480⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4819 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1401 27),(R Z6828 u128 128),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u116 Z2578 116),Z3633⟩,⟨⟨Z499,(R Z5324 u22 22),Z499,Z499⟩,⟨(R Z1734 u38 38),(R Z7214 u128 128),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u55 Z2861 55),Z3864⟩,⟨⟨Z898,Z5960,Z898,Z898⟩,⟨(R u101 Z1995 101),Z7679,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z3105,Z4248⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z6454,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,(R u108 Z2273 108),Z3351,Z4552⟩⟩,⟨⟨⟨Z190,(R Z4965 u22 22),Z190,Z190⟩,⟨(R u94 Z1527 94),Z7039,(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R u116 Z2676 116),Z3692⟩,⟨⟨(R u16 Z570 16),(R Z5446 u22 22),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1817,Z7317,Z1817,Z1817⟩,(R u57 Z2929 57),(R Z3984 u8 8)⟩,⟨⟨Z934,Z5998,Z934,Z934⟩,⟨(R Z2060 u102 102),(R Z7795 u128 128),(R Z2060 u102 102),(R Z2060 u102 102)⟩,(R (R Z3183 u30 30) u46 46),Z4312⟩,⟨⟨Z1235,Z6559,Z1235,Z1235⟩,(R u110 (R (R Z2377 u78 78) u102 102) 110),Z3432,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4700,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1330 u30 30),Z6750,(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2430,Z3519⟩,⟨⟨(R u70 Z380 70),(R (R Z5100 u22 22) u78 78),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u27 Z1566 27),Z7108,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 Z2734 101),Z3784⟩,⟨⟨(R u16 Z728 16),Z5519,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u116 Z1860 116),(R Z7511 u128 128),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z2953 57),Z4088⟩,⟨⟨(R u116 Z1022 116),(R Z6166 u128 128),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u110 Z2161 110),Z3268,Z4420⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4784 u8 8) u22 22),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z1388 91),Z6794,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2537,Z3574⟩,⟨⟨Z459,Z5234,Z459,Z459⟩,⟨(R u16 Z1626 16),Z7149,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R Z2802 u102 102),Z3833⟩,⟨⟨(R u16 Z796 16),Z5751,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u37 Z1960 37),Z7643,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4180 u78 78)⟩,⟨⟨(R u94 Z1139 94),Z6365,(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R u108 Z2256 108),Z3284,Z4504⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4862 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1421 91),Z6845,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u116 Z2583 116),Z3641⟩,⟨⟨(R Z508 u78 78),Z5333,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1760 u102 102),Z7233,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u55 Z2868 55),Z3874⟩,⟨⟨(R Z908 u22 22),Z5973,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z2032 u38 38),Z7736,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u57 Z3118 57),Z4264⟩,⟨⟨Z1201,Z6462,Z1201,Z1201⟩,(R u37 Z2291 37),Z3359,Z4568⟩⟩,⟨⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u78 78) u102 102),Z4976,(R (R (R u70 (R Z295 u69 69) 70) u78 78) u102 102),(R (R (R u70 (R Z295 u69 69) 70) u78 78) u102 102)⟩,⟨(R u94 Z1535 94),Z7048,(R u94 Z1535 94),(R u94 Z1535 94)⟩,(R u116 Z2682 116),Z3710⟩,⟨⟨(R u108 Z606 108),(R Z5453 u22 22),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1825,Z7335,Z1825,Z1825⟩,(R u121 Z2935 121),(R Z4000 u8 8)⟩,⟨⟨(R u27 Z945 27),Z6010,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u57 Z2070 57),(R Z7847 u128 128),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u110 Z3201 110),(R Z4336 u22 22)⟩,⟨⟨Z1242,Z6590,Z1242,Z1242⟩,Z2382,Z3446,Z4636⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4656,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1247,Z6678,Z1247,Z1247⟩,Z2398,Z3488⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z5041,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u94 (R Z1547 u78 78) 94),Z7058,(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,(R u116 Z2688 116),Z3719⟩,⟨⟨Z628,(R Z5480 u22 22),Z628,Z628⟩,⟨(R u108 Z1849 108),Z7359,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u121 Z2942 121),(R Z4036 u8 8)⟩,⟨⟨(R u91 Z977 91),Z6114,(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R Z2139 u44 44) u46 46),(R u55 Z3219 55),(R Z4368 u22 22)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4720,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1357,Z6759,Z1357,Z1357⟩,(R u16 Z2445 16),Z3546⟩,⟨⟨Z389,(R Z5193 u22 22),Z389,Z389⟩,⟨(R u91 Z1586 91),(R Z7117 u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R (R Z2777 u22 22) u38 38) u53 53),Z3813⟩,⟨⟨Z765,Z5568,Z765,Z765⟩,⟨(R u37 Z1879 37),(R Z7530 u128 128),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2974 121),Z4116⟩,⟨⟨(R u116 Z1034 116),Z6196,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u108 Z2197 108),Z3273,Z4448⟩⟩,⟨⟨⟨Z88,(R (R Z4801 u8 8) u22 22),Z88,Z88⟩,⟨Z1394,Z6803,Z1394,Z1394⟩,Z2560,Z3589⟩,⟨⟨Z475,Z5308,Z475,Z475⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7174,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u55 Z2813 55),Z3841⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5785,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u37 Z1971 37),Z7652,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 (R u91 Z3041 91) 121),Z4212⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),Z6372,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,(R u108 Z2263 108),Z3323,Z4524⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4893 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1427 91),(R Z6855 u128 128),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2618 u52 52),Z3665⟩,⟨⟨(R u27 Z522 27),(R Z5421 u22 22),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1775,Z7262,Z1775,Z1775⟩,Z2879,Z3880⟩,⟨⟨Z922,Z5984,Z922,Z922⟩,⟨Z2047,(R Z7747 u128 128),Z2047,Z2047⟩,(R u121 Z3142 121),Z4284⟩,⟨⟨(R (R Z1222 u8 8) u22 22),Z6534,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,(R u101 Z2313 101),Z3388,Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6734,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2407,Z3496⟩,⟨⟨Z331,(R Z5072 u78 78),Z331,Z331⟩,⟨(R u94 (R Z1552 u78 78) 94),Z7083,(R u94 (R Z1552 u78 78) 94),(R u94 (R Z1552 u78 78) 94)⟩,(R u116 Z2693 116),Z3754⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R Z5503 u22 22),(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨(R u108 Z1853 108),Z7374,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2946,(R Z4052 u78 78)⟩,⟨⟨Z985,Z6132,Z985,Z985⟩,(R u110 (R u108 Z2144 108) 110),(R (R Z3258 u119 119) u128 128),Z4384⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4735 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1380 91),Z6767,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u108 Z2466 108),Z3563⟩,⟨⟨(R Z404 u80 80),(R Z5220 u22 22),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u91 Z1596 91),Z7134,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2783,Z3818⟩,⟨⟨(R Z774 u80 80),Z5671,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u101 Z1896 101),(R Z7538 u128 128),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2978 121),(R Z4140 u78 78)⟩,⟨⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z6246,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,Z2222,Z3277,Z4468⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4812 u8 8) u22 22),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1398 27),Z6821,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2565 u52 52),Z3613⟩,⟨⟨Z483,(R Z5317 u22 22),Z483,Z483⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7207,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u55 (R Z2829 u53 53) 55),Z3860⟩,⟨⟨(R u65 Z866 65),Z5871,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1985 101),Z7662,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R (R Z3077 u44 44) u52 52),Z4239⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),(R Z6398 u128 128),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,(R u108 Z2267 108),Z3337,Z4540⟩⟩,⟨⟨⟨Z175,Z4946,Z175,Z175⟩,⟨(R u94 Z1476 94),Z6875,(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R Z2646 u119 119),Z3689⟩,⟨⟨(R u91 Z555 91),(R Z5429 u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1813,Z7310,Z1813,Z1813⟩,(R (R Z2909 u119 119) u128 128),Z3891⟩,⟨⟨Z931,Z5994,Z931,Z931⟩,⟨Z2057,Z7771,Z2057,Z2057⟩,Z3155,Z4300⟩,⟨⟨(R Z1226 u8 8),Z6550,(R Z1226 u8 8),(R Z1226 u8 8)⟩,(R u101 Z2322 101),Z3415,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4688,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6740,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2418,Z3512⟩,⟨⟨(R Z348 u69 69),(R (R Z5094 u22 22) u78 78),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u27 Z1560 27),Z7090,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u116 Z2698 116),Z3776⟩,⟨⟨Z724,(R Z5507 u22 22),Z724,Z724⟩,⟨Z1857,Z7504,Z1857,Z1857⟩,(R u57 Z2950 57),Z4072⟩,⟨⟨(R Z1012 u52 52),Z6140,(R Z1012 u52 52),(R Z1012 u52 52)⟩,(R u110 (R u108 Z2156 108) 110),Z3265,Z4408⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4769 u8 8) u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1384 91),Z6774,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u121 Z2525 121),Z3569⟩,⟨⟨(R u65 Z443 65),Z5230,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u16 Z1614 16),Z7142,(R u16 Z1614 16),(R u16 Z1614 16)⟩,Z2794,Z3824⟩,⟨⟨(R u16 Z784 16),Z5748,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z7558,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,(R u121 Z2982 121),(R Z4164 u78 78)⟩,⟨⟨(R u94 Z1136 94),Z6354,(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u108 Z2253 108),Z3281,Z4488⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4820 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z1402 27),Z6839,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u116 Z2579 116),Z3635⟩,⟨⟨Z501,(R Z5325 u22 22),Z501,Z501⟩,⟨(R Z1735 u38 38),Z7228,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u55 Z2862 55),Z3866⟩,⟨⟨(R Z904 u22 22),Z5962,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1997 101),(R Z7681 u128 128),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z3106 57),Z4252⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z6455,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,Z2276,Z3352,Z4556⟩⟩,⟨⟨⟨Z191,Z4968,Z191,Z191⟩,⟨(R u94 Z1528 94),Z7041,(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R u116 Z2678 116),Z3694⟩,⟨⟨(R u16 Z576 16),(R Z5450 u22 22),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1818,(R Z7319 u128 128),Z1818,Z1818⟩,(R u121 Z2930 121),(R Z3988 u8 8)⟩,⟨⟨Z935,Z5999,Z935,Z935⟩,⟨(R Z2061 u102 102),Z7809,(R Z2061 u102 102),(R Z2061 u102 102)⟩,(R u110 Z3192 110),(R Z4320 u22 22)⟩,⟨⟨Z1236,(R Z6568 u128 128),Z1236,Z1236⟩,(R u110 (R (R Z2379 u78 78) u102 102) 110),Z3441,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4704,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1344 94),Z6752,(R u94 Z1344 94),(R u94 Z1344 94)⟩,Z2432,Z3521⟩,⟨⟨(R u70 Z382 70),(R (R Z5101 u22 22) u78 78),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u27 Z1570 27),Z7109,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2748 u85 85) u119 119),Z3786⟩,⟨⟨(R u16 Z733 16),Z5532,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7522,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z2954 57),Z4096⟩,⟨⟨Z1027,Z6170,Z1027,Z1027⟩,Z2170,Z3269,Z4428⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4785 u8 8),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z1389 91),Z6796,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2541,Z3575⟩,⟨⟨Z463,Z5261,Z463,Z463⟩,⟨(R u94 Z1634 94),(R Z7151 u128 128),(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R Z2803 u102 102),Z3835⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5752,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z7644,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4184 u78 78)⟩,⟨⟨(R u70 Z1140 70),Z6366,(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u108 Z2259 108),Z3285,Z4508⟩⟩,⟨⟨⟨Z139,(R Z4867 u8 8),Z139,Z139⟩,⟨(R u91 Z1422 91),(R Z6847 u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2586,Z3642⟩,⟨⟨Z509,Z5338,Z509,Z509⟩,⟨(R Z1761 u102 102),Z7235,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u55 Z2869 55),Z3875⟩,⟨⟨(R Z909 u22 22),Z5974,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7738,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z3132 121),Z4268⟩,⟨⟨Z1206,Z6474,Z1206,Z1206⟩,(R u110 (R u101 Z2304 101) 110),Z3382,Z4572⟩⟩,⟨⟨⟨(R (R u70 (R Z296 u69 69) 70) u102 102),Z4978,(R (R u70 (R Z296 u69 69) 70) u102 102),(R (R u70 (R Z296 u69 69) 70) u102 102)⟩,⟨(R u94 Z1537 94),Z7050,(R u94 Z1537 94),(R u94 Z1537 94)⟩,(R u116 Z2684 116),Z3712⟩,⟨⟨(R u108 Z611 108),(R Z5472 u22 22),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1831,Z7338,Z1831,Z1831⟩,(R u121 Z2936 121),(R Z4012 u8 8)⟩,⟨⟨(R u27 Z954 27),Z6018,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u121 Z2093 121),(R u94 Z3202 94),(R Z4348 u22 22)⟩,⟨⟨Z1243,(R Z6598 u128 128),Z1243,Z1243⟩,Z2385,Z3469,Z4640⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20967 ok20967)
