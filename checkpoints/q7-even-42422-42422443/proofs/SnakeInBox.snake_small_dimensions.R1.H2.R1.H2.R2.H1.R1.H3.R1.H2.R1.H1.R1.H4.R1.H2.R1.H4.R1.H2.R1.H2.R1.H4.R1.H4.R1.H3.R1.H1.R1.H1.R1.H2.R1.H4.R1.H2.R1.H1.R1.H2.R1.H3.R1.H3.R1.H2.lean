import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s34948 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3293533) (lf 155655) (lf 155655)) (node (lf 828759099802173576) (lf 1008901983707070510) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5839167571) (lf 1117024661869101120) (lf 5839167571) (lf 5839167571)) (node (lf 132507124990128) (lf 9445525676248111906828) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 95117487743109) (lf 878294296514854936) (lf 95117487743109) (lf 95117487743109)) (node (lf 132503030849681) (lf 1144024266716463128) (lf 132503030849681) (lf 132503030849681)) (node (lf 8255168603) (lf 999897532694511624) (lf 8255168603) (lf 8255168603)) (node (lf 16980599019) (lf 1062939679261327396) (lf 16980599019) (lf 16980599019))) (node (node (lf 50031738740763) (lf 1008913530592428078) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711688377) (lf 8265006123018195828766) (lf 16711688377) (lf 16711688377)) (node (lf 9371950412022486253726) (lf 135801497845808) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304359002305) (lf 9445804944504986124382) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1017911383462019235) (lf 1135033563021803622) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575601) (lf 9298023798844391161900) (lf 12953575601) (lf 12953575601)) (node (lf 8255299691) (lf 693629114774667272) (lf 8255299691) (lf 8255299691)) (lf 3162411))) (node (node (node (lf 11074084997) (lf 3309935) (lf 11074084997) (lf 11074084997)) (node (lf 3020201997) (lf 1135012668878323776) (lf 3020201997) (lf 3020201997)) (node (lf 16443482325) (lf 1144039663100477540) (lf 16443482325) (lf 16443482325)) (node (lf 2056403) (lf 8707863078881247084556) (lf 2056403) (lf 2056403))) (node (node (lf 113261375783046) (lf 878304192388087836) (lf 113261375783046) (lf 113261375783046)) (node (lf 434227) (lf 1080956280014962716) (lf 434227) (lf 434227)) (node (lf 68725987057749) (lf 891811141905858572) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768221) (lf 8781541988576371720240) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1946378253) (lf 109964250529850) (lf 1946378253) (lf 1946378253)) (node (lf 12550840493) (lf 9371720700947792756776) (lf 12550840493) (lf 12550840493)) (node (lf 140752589668572) (lf 1112511167039520838) (lf 140752589668572) (lf 140752589668572)) (lf 9482770506747171569856)) (node (node (lf 125905424130181) (lf 1026904287588679704) (lf 125905424130181) (lf 125905424130181)) (node (lf 1468229559387799623) (lf 9150548925446248644652) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1639378441399468076) (lf 8191147077034557440008) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 15906218125) (lf 131956428898400) (lf 15906218125) (lf 15906218125)) (node (lf 9076798001593970114710) (lf 1144046261109768278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 8707655920994969059354) (lf 16980582645) (lf 16980582645))) (node (node (lf 945853788618670227) (lf 109964250300446) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 516119) (lf 1080969474154692636) (lf 516119) (lf 516119)) (node (lf 8265136760400524181660) (lf 1112518859728715788) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023825007) (lf 9445804919216218685488) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 4228112411) (lf 117661167542358) (lf 4228112411) (lf 4228112411)) (node (lf 864793395117523100) (lf 954873083440300072) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 7315693605) (lf 135805658841168) (lf 7315693605) (lf 7315693605)) (lf 3326217)) (node (node (lf 15503532199) (lf 1116978479159509020) (lf 15503532199) (lf 15503532199)) (node (lf 1794253) (lf 9150422825756193669166) (lf 1794253) (lf 1794253)) (node (lf 9298240007368016167084) (lf 8707854069482969071624) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3195205))) (node (node (node (lf 92919001391241) (lf 107213927612460) (lf 92919001391241) (lf 92919001391241)) (node (lf 1450033) (lf 7084252369413516525592) (lf 1450033) (lf 1450033)) (node (lf 16711852185) (lf 98415686901772) (lf 16711852185) (lf 16711852185)) (node (lf 2089207) (lf 8781713113267584204826) (lf 2089207) (lf 2089207))) (node (node (lf 14429642899) (lf 1026927928699289640) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 9150620974244193681436) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664121374) (lf 806241101328810020) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881518900173848766) (lf 999920069864292432) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6509813785) (lf 1008923977362178134) (lf 6509813785) (lf 6509813785)) (node (lf 12953575599) (lf 1080990365681238056) (lf 12953575599) (lf 12953575599)) (node (lf 131407143297191) (lf 1071986465699643500) (lf 131407143297191) (lf 131407143297191)) (lf 3195163)) (node (node (lf 2751766537) (lf 131952670801960) (lf 2751766537) (lf 2751766537)) (node (lf 7449747535) (lf 1080980471284400186) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735759) (lf 8781343810401557757964) (lf 140203907735759) (lf 140203907735759)) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 3959791651) (lf 1008905282241953844) (lf 3959791651) (lf 3959791651)) (node (lf 14295916691) (lf 9372062987713613070400) (lf 14295916691) (lf 14295916691)) (node (lf 1007733) (lf 8707754992490189996044) (lf 1007733) (lf 1007733))) (node (node (lf 112711552835717) (lf 954870333587488792) (lf 112711552835717) (lf 112711552835717)) (node (lf 132503030833297) (lf 1117024659184746520) (lf 132503030833297) (lf 132503030833297)) (node (lf 104576584825608357357961242) (lf 1153019920025387016) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114816731) (lf 8707854084876131860516) (lf 17114816731) (lf 17114816731))) (node (node (lf 10404369013426366930962) (lf 1144021519413788718) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9150449853405299277976) (lf 1117024659587399710) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338141) (lf 1112511165563125808) (lf 6510338141) (lf 6510338141)) (lf 141304358904001)) (node (node (lf 55528894308389) (lf 139654084452478) (lf 55528894308389) (lf 55528894308389)) (node (lf 17248559289) (lf 1026930677746794540) (lf 17248559289) (lf 17248559289)) (node (lf 16040960235) (lf 8781343808202534502408) (lf 16040960235) (lf 16040960235)) (lf 3326251))) (node (node (node (lf 1543577607) (lf 3391859) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416805) (lf 126457260146790) (lf 59926672416805) (lf 59926672416805)) (node (lf 52232641372183) (lf 1144040762612105318) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 9445795892225754628108) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 963877533110681628) (lf 11879456909) (lf 11879456909)) (node (lf 1482931) (lf 6862963500321660567580) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441861204) (lf 98415686582284) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599005) (lf 1062946276331094064) (lf 16980599005) (lf 16980599005))) (node (node (lf 51129237069837) (lf 1116999922454822970) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980074669) (lf 8412499016312405999656) (lf 16980074669) (lf 16980074669)) (node (lf 15504023779) (lf 1112519963132674118) (lf 15504023779) (lf 15504023779)) (lf 3162371)) (node (node (lf 6641602578041397330052) (lf 711654512695427100) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489772093634) (lf 9298167914032467279916) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104127639781) (lf 891787498379329544) (lf 139104127639781) (lf 139104127639781)) (lf 3359035))) (node (node (node (lf 145137145552902) (lf 3441021) (lf 145137145552902) (lf 145137145552902)) (node (lf 4228259887) (lf 1035953268285292644) (lf 4228259887) (lf 4228259887)) (node (lf 14430150809) (lf 1117024664016584800) (lf 14430150809) (lf 14430150809)) (node (lf 16980549861) (lf 8117459189826991996954) (lf 16980549861) (lf 16980549861))) (node (node (lf 5704687645) (lf 1116999920575774750) (lf 5704687645) (lf 5704687645)) (node (lf 1515687) (lf 1117002669220626460) (lf 1515687) (lf 1515687)) (node (lf 9298167940976408625308) (lf 1112519959240359948) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457138711704186634616894) (lf 1071965570347958342) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10671579287) (lf 16107765955) (lf 10671579287) (lf 10671579287)) (node (lf 1135009372759752860) (lf 131954818482216) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 1099008066820260004) (lf 1112511168515915868) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3260685)) (node (node (lf 15503581351) (lf 774706006990356510) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 131954818531374) (lf 1925327) (lf 1925327)) (node (lf 9298240007367613317292) (lf 8781650052977196253192) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3342661))) (node (node (node (lf 6198790635083801870468) (lf 107215269789760) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 35737416605737) (lf 8264852997332330070040) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711753881) (lf 630578722608611336) (lf 16711753881) (lf 16711753881)) (node (lf 13872528070710259515448) (lf 8191147092427720228900) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7895918115861830975622) (lf 1144021519011135528) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 9298275991627431346204) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 98417297195044) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023841377) (lf 1062971565098647632) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6510092317) (lf 1035951072684589152) (lf 6510092317) (lf 6510092317)) (node (lf 12819325087) (lf 9298275998224501112872) (lf 12819325087) (lf 12819325087)) (node (lf 1108016365720617126) (lf 6051162634893771505672) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3326235)) (node (node (lf 89462576903014139050622984) (lf 810742500590780460) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14966972615) (lf 1135039059975962682) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452463) (lf 738667310071709708) (lf 140203773452463) (lf 140203773452463)) (lf 3342673)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 1342130966160048162) (lf 1035930178541109306) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 8043744303020015894674) (lf 1144030867007455316) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007267) (lf 999876089399083020) (lf 2007267) (lf 2007267))) (node (node (lf 918828892453732493) (lf 1035935126880305176) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132504104607889) (lf 9371657643955939688476) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832853147) (lf 1112473779751305228) (lf 14832853147) (lf 14832853147)) (node (lf 2072701) (lf 8781650068370359042084) (lf 2072701) (lf 2072701))) (node (node (lf 120407194820755) (lf 963877534721294388) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325083) (lf 6862963506918730334248) (lf 12819325083) (lf 12819325083)) (node (lf 70925010313297) (lf 1112519961656279088) (lf 70925010313297) (lf 70925010313297)) (lf 141304224686305)) (node (node (lf 95119098552483) (lf 702645114417414168) (lf 95119098552483) (lf 95119098552483)) (node (lf 1630403) (lf 1135017068803883052) (lf 1630403) (lf 1630403)) (node (lf 16846282987) (lf 8117306057544056471560) (lf 16846282987) (lf 16846282987)) (lf 3211569))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 97318390243469) (lf 139651399680126) (lf 97318390243469) (lf 97318390243469)) (node (lf 14967038163) (lf 1144050658216755320) (lf 14967038163) (lf 14967038163)) (node (lf 8121131109) (lf 8117306067439661121562) (lf 8121131109) (lf 8121131109))) (node (node (lf 1204243) (lf 131954482839580) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 9150359765465805717532) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441811996) (lf 990890333708189708) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17249050861) (lf 8707854091473201627184) (lf 17249050861) (lf 17249050861))) (node (node (lf 6241361933) (lf 1008913531800387648) (lf 6241361933) (lf 6241361933)) (node (lf 16980123829) (lf 7084360464600666636328) (lf 16980123829) (lf 16980123829)) (node (lf 8634112179769926238370) (lf 135804450734160) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3318163)) (node (node (lf 8412526040113556504708) (lf 810733704497758236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512009) (lf 1135039059036438572) (lf 13490512009) (lf 13490512009)) (node (lf 132507057823917) (lf 8781541966586139164680) (lf 132507057823917) (lf 132507057823917)) (lf 3522875))) (node (node (node (lf 84122371432583) (lf 3408255) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879702695) (lf 1135033559599251558) (lf 11879702695) (lf 11879702695)) (node (lf 16711868617) (lf 9372063005305799114848) (lf 16711868617) (lf 16711868617)) (node (lf 16443547829) (lf 999883785980477466) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838675991) (lf 878297596123529256) (lf 5838675991) (lf 5838675991)) (node (lf 1466535) (lf 9371909845535072895004) (lf 1466535) (lf 1466535)) (node (lf 53332690001951) (lf 806241100657721370) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358887647) (lf 8781641079862801956934) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122608365592731) (lf 963886881576763476) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592287) (lf 8265096200508301541416) (lf 4362592287) (lf 4362592287)) (node (lf 134156258156708) (lf 1153042462899437660) (lf 134156258156708) (lf 134156258156708)) (lf 3195157)) (node (node (lf 26940786663461) (lf 1134993977180651550) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173398220994) (lf 1135039059170656302) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 13503584176538450182222) (lf 9445804897225986129928) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3293511))) (node (node (node (lf 7379454317793767399558) (lf 123158389719136) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1369129474381414440) (lf 8486258962213521129496) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1117010369560772760) (lf 806234502379896840) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1153058410315284664) (lf 891802891542118436) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 204809) (lf 963877534184423468) (lf 204809) (lf 204809)) (node (lf 8120639529) (lf 7822194193255813709854) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612319) (lf 999897534573559844) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023611969) (lf 1153051255569743952) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1297089473536049180) (lf 1144037463741677664) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 17114325151) (lf 1080959579623637036) (lf 17114325151) (lf 17114325151)) (node (lf 8121016361) (lf 8117197971152999383048) (lf 8121016361) (lf 8121016361)) (lf 3277089)) (node (node (lf 101716705222821) (lf 954857688666898476) (lf 101716705222821) (lf 101716705222821)) (node (lf 1827023) (lf 1144024269400817728) (lf 1827023) (lf 1827023)) (node (lf 9372026984762365821102) (lf 8781388846397831544844) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3490135)))) (node (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1008911879311720512) (lf 1417261) (lf 1417261)) (node (lf 7852499029) (lf 1144037464077221984) (lf 7852499029) (lf 7852499029)) (node (lf 2023651) (lf 8191345237617185357836) (lf 2023651) (lf 2023651))) (node (node (lf 13892837521) (lf 1144021517937393688) (lf 13892837521) (lf 13892837521)) (node (lf 8855301943827497320592) (lf 7822176177757792567324) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569883) (lf 1112479277309526028) (lf 14698569883) (lf 14698569883)) (node (lf 14020102025499227619436) (lf 891809488611885104) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 981886983818403986) (lf 131954483036212) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953542837) (lf 8264916056523206393896) (lf 12953542837) (lf 12953542837)) (node (lf 15101321437) (lf 135802974240838) (lf 15101321437) (lf 15101321437)) (lf 141303956119745)) (node (node (lf 125906229436579) (lf 837753103238774808) (lf 125906229436579) (lf 125906229436579)) (node (lf 2654292) (lf 1080980470344876076) (lf 2654292) (lf 2654292)) (node (lf 1639378441399517284) (lf 9445471630853560107016) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3375413))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577741) (lf 1008923973939626070) (lf 130304007577741) (lf 130304007577741)) (node (lf 14967038103) (lf 1117024663211278420) (lf 14967038103) (lf 14967038103)) (node (lf 8389566549) (lf 7305703371390492999706) (lf 8389566549) (lf 8389566549))) (node (node (lf 1812127763) (lf 878294296917508126) (lf 1812127763) (lf 1812127763)) (node (lf 12416622757) (lf 1080959578549895196) (lf 12416622757) (lf 12416622757)) (node (lf 139103322218701) (lf 1112511163147206668) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980549853) (lf 8781650074967428808752) (lf 16980549853) (lf 16980549853))) (node (node (lf 14832345229) (lf 1116999922857476160) (lf 14832345229) (lf 14832345229)) (node (lf 12148121757) (lf 8265006128515753967656) (lf 12148121757) (lf 12148121757)) (node (lf 893029) (lf 129754385449040) (lf 893029) (lf 893029)) (lf 3178761)) (node (node (lf 6912548903) (lf 1008892088102420508) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 9372080991117006307372) (lf 876635) (lf 876635)) (node (lf 139104127590605) (lf 1062924286098538504) (lf 139104127590605) (lf 139104127590605)) (lf 3440961))) (node (node (node (lf 92918464454789) (lf 107212585435160) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040468655) (lf 1135043455203901560) (lf 16040468655) (lf 16040468655)) (node (lf 16711950549) (lf 1117024664419237990) (lf 16711950549) (lf 16711950549)) (node (lf 1040503) (lf 8707854079378573721626) (lf 1040503) (lf 1040503))) (node (node (lf 10671562903) (lf 109964250382376) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 9371954881531346681884) (lf 2023615) (lf 2023615)) (node (lf 69825364451359) (lf 1112511164086730778) (lf 69825364451359) (lf 69825364451359)) (node (lf 140203773386943) (lf 9445732873716808532038) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2080612377) (lf 131955624009812) (lf 2080612377) (lf 2080612377)) (node (lf 8523341883) (lf 9150593959243499175976) (lf 8523341883) (lf 8523341883)) (node (lf 6912794663) (lf 1062971565836959838) (lf 6912794663) (lf 6912794663)) (lf 3326229)) (node (node (lf 26940786647049) (lf 109962438246440) (lf 26940786647049) (lf 26940786647049)) (node (lf 129757137707148) (lf 1080987067951611956) (lf 129757137707148) (lf 129757137707148)) (node (lf 140203907735787) (lf 693631313797922828) (lf 140203907735787) (lf 140203907735787)) (lf 3260747))) (node (node (node (lf 17985536013) (lf 136352529252472) (lf 17985536013) (lf 17985536013)) (node (lf 97318524493969) (lf 8412490000317058220056) (lf 97318524493969) (lf 97318524493969)) (node (lf 6376104027) (lf 891811141637423112) (lf 6376104027) (lf 6376104027)) (node (lf 8523833435) (lf 8781541981979301953572) (lf 8523833435) (lf 8523833435))) (node (node (lf 12416393353) (lf 1116999921515298860) (lf 12416393353) (lf 12416393353)) (node (lf 12416622745) (lf 9150359766565317345310) (lf 12416622745) (lf 12416622745)) (node (lf 8265145767599913156766) (lf 1153019921904435236) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926620958785) (lf 9445732885811436437596) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 303139) (lf 1135032463510175844) (lf 303139) (lf 303139)) (node (lf 8657575999) (lf 9371783753541599313964) (lf 8657575999) (lf 8657575999)) (node (lf 197920146898984) (lf 9445363544462503018504) (lf 197920146898984) (lf 197920146898984)) (lf 3227941)) (node (node (lf 6789194545579406164104) (lf 131952939237420) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 22549241934) (lf 9298167925027583557696) (lf 22549241934) (lf 22549241934)) (node (lf 132507192107185) (lf 8117360102938608271372) (lf 132507192107185) (lf 132507192107185)) (lf 3178845))))) (node (node (node (node (node (lf 286727) (lf 3342685) (lf 286727) (lf 286727)) (node (lf 828759099802157192) (lf 131953073455150) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 6107603027) (lf 1135039060378615872) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011731837104) (lf 891789697402585100) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 95118293082253) (lf 878300893584719896) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030833321) (lf 1080987066072563736) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376087579) (lf 1062947927477813256) (lf 6376087579) (lf 6376087579)) (node (lf 16980599003) (lf 1071946878650286116) (lf 16980599003) (lf 16980599003))) (node (node (lf 10404224882845128286226) (lf 131954482987054) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416524441) (lf 1008916278297755678) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 990890336124108848) (lf 1843297) (lf 1843297)) (lf 141304358969585)) (node (node (lf 1351717) (lf 1144040762276560998) (lf 1351717) (lf 1351717)) (node (lf 17248559295) (lf 9371810775139363586092) (lf 17248559295) (lf 17248559295)) (node (lf 909419) (lf 8117261021547782684680) (lf 909419) (lf 909419)) (lf 3195179))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (node (lf 7315234853) (lf 1144019868133081152) (lf 7315234853) (lf 7315234853)) (node (lf 134155184283858) (lf 131956832010342) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056371) (lf 8781650055176219508748) (lf 2056371) (lf 2056371))) (node (node (lf 113261375897744) (lf 878307490923020316) (lf 113261375897744) (lf 113261375897744)) (node (lf 483379) (lf 9150341751067296202780) (lf 483379) (lf 483379)) (node (lf 53332555767837) (lf 891789700019830796) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050875) (lf 9445624775231123537968) (lf 17249050875) (lf 17249050875))) (node (node (lf 6241361947) (lf 963877535123947578) (lf 6241361947) (lf 6241361947)) (node (lf 12550840477) (lf 6641611585233067819048) (lf 12550840477) (lf 12550840477)) (node (lf 1859683) (lf 1062958375723958342) (lf 1859683) (lf 1859683)) (lf 9482770506746634698944)) (node (node (lf 99517413499013) (lf 1035911486843437080) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468220762757849094) (lf 9371909854331165917228) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 132507057873125) (lf 8707655911099364409352) (lf 132507057873125) (lf 132507057873125)) (lf 3408183))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 1062946280693858444) (lf 1117015862554853472) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101255893) (lf 1080989269927690336) (lf 15101255893) (lf 15101255893)) (node (lf 16712114405) (lf 8781442897289941483546) (lf 16712114405) (lf 16712114405))) (node (node (lf 3557007385) (lf 954870333990141982) (lf 3557007385) (lf 3557007385)) (node (lf 93696104730989123072213014) (lf 1026930676673052700) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811344028) (lf 1071933684510515212) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023726687) (lf 990900775847329862) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6375596059) (lf 123158725681248) (lf 6375596059) (lf 6375596059)) (node (lf 1135012671697354924) (lf 1008916278968844328) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 130307497681061) (lf 140749501890640) (lf 130307497681061) (lf 130307497681061)) (lf 3178765)) (node (node (lf 11745419427) (lf 1134992877669023772) (lf 11745419427) (lf 11745419427)) (node (lf 1925325) (lf 7822284274044454305838) (lf 1925325) (lf 1925325)) (node (lf 8855504637150434525356) (lf 8781641045777941495816) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3227973))) (node (node (node (lf 110511187435657) (lf 107214061830190) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189365801) (lf 900805697581842456) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711950537) (lf 98418102820912) (lf 16711950537) (lf 16711950537)) (node (lf 2023655) (lf 7305703376888051138596) (lf 2023655) (lf 2023655))) (node (node (lf 10671546503) (lf 131954482937896) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 1117024659453181980) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424395685918) (lf 1112485875990003748) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9408965512754617893054) (lf 1062970465587003472) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6510092319) (lf 131955758227542) (lf 6510092319) (lf 6510092319)) (node (lf 12953575583) (lf 1117024660258488360) (lf 12953575583) (lf 12953575583)) (node (lf 1108016365720846534) (lf 1112519965682810988) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3244315)) (node (node (lf 3825606697) (lf 1116985076229275688) (lf 3825606697) (lf 3825606697)) (node (lf 6375989319) (lf 1080987068354265146) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735727) (lf 9445426597056309575692) (lf 140203907735727) (lf 140203907735727)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 7181131821) (lf 864793392700719162) (lf 7181131821) (lf 7181131821)) (node (lf 14698602707) (lf 9372081002112122585152) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 8781541968785162420236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 774704907479523460) (lf 963877532842246168) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 106114751733905) (lf 7084261378811794538524) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967087323) (lf 1153057303420731400) (lf 14967087323) (lf 14967087323)) (node (lf 17114816699) (lf 8781641061171104284708) (lf 17114816699) (lf 17114816699))) (node (node (lf 87421711769747) (lf 878307492533633076) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 1135039058096914462) (lf 1531963) (lf 1531963)) (node (lf 70925010329681) (lf 1062947930162167856) (lf 70925010329681) (lf 70925010329681)) (lf 141304358772929)) (node (node (lf 55528894341157) (lf 1135043458626453624) (lf 55528894341157) (lf 55528894341157)) (node (lf 17248559281) (lf 1035937877001551916) (lf 17248559281) (lf 17248559281)) (node (lf 15906726115) (lf 6493992579054663139336) (lf 15906726115) (lf 15906726115)) (lf 3440943))) (node (node (node (lf 2617319431) (lf 3424627) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 16107765904) (lf 59926672416781) (lf 59926672416781)) (node (lf 12618104422856248672278) (lf 136355549610104) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9224480056518695862450) (lf 6493992588950267789338) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456905) (lf 1008913529384468508) (lf 11879456905) (lf 11879456905)) (node (lf 1532083) (lf 7822194192156302082076) (lf 1532083) (lf 1532083)) (node (lf 12839366271999406669852) (lf 76973800554508) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719069) (lf 1071953475720052784) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 237581) (lf 1144021520219095098) (lf 237581) (lf 237581)) (node (lf 16980074653) (lf 8486285992607378423848) (lf 16980074653) (lf 16980074653)) (node (lf 15772459235) (lf 1153030368271532102) (lf 15772459235) (lf 15772459235)) (lf 3195139)) (node (node (lf 8412526040113757855906) (lf 756690508969213980) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7896134315035445444742) (lf 9371954890327439704108) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307900350637) (lf 8117459179931387346952) (lf 130307900350637) (lf 130307900350637)) (lf 3391803))) (node (node (node (lf 145138219294726) (lf 3539325) (lf 145138219294726) (lf 145138219294726)) (node (lf 7449485359) (lf 131956697333860) (lf 7449485359) (lf 7449485359)) (node (lf 15101255881) (lf 1135039062526099552) (lf 15101255881) (lf 15101255881)) (node (lf 16980549845) (lf 8707755000186771390490) (lf 16980549845) (lf 16980549845))) (node (node (lf 1243022086335823890) (lf 1135014319085289502) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 1515671) (lf 1135017067730141212) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 1153019920293822476) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 1153030364848586822) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122606218076311) (lf 136352865214584) (lf 122606218076311) (lf 122606218076311)) (node (lf 1135012671294636188) (lf 1117002670025932840) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 129757741858980) (lf 1062970470351863900) (lf 129757741858980) (lf 129757741858980)) (lf 3293453)) (node (node (lf 15503515783) (lf 963857191340261406) (lf 15503515783) (lf 15503515783)) (node (lf 1794243) (lf 1144024268192858158) (lf 1794243) (lf 1794243)) (node (lf 1957999) (lf 9445732839631948070920) (lf 1957999) (lf 1957999)) (lf 3162439))) (node (node (node (lf 7379382255801213173892) (lf 13423370384) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1369121227842879528) (lf 6420223625954293252120) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1117015867253227720) (lf 1112466082901360648) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17249018101) (lf 8707655926492527198244) (lf 17249018101) (lf 17249018101))) (node (node (lf 1253401) (lf 878300894926897196) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 9372062967922403770396) (lf 4362543145) (lf 4362543145)) (node (lf 123710025162911) (lf 135800692539428) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023841345) (lf 1071978764487606352) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6510092313) (lf 131956429316192) (lf 6510092313) (lf 6510092313)) (node (lf 17114325179) (lf 9372062974519473537064) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 6493884492663606050824) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178785)) (node (node (lf 97318121824421) (lf 837764098355052588) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040714439) (lf 1008916280579457088) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762366017742) (lf 8117306059743079727116) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3195245) (lf 1335431) (lf 1335431)) (node (lf 1342130966965370924) (lf 1116994971833925690) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1744981) (lf 131956429357152) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 1062926485121794060) (lf 2007251) (lf 2007251))) (node (node (lf 918828892453707908) (lf 131954482806808) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7084346957107568115856) (lf 6346436651858344083484) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14967070931) (lf 738667308125552652) (lf 14967070931) (lf 14967070931)) (node (lf 70926889607261) (lf 9445732855025110859812) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 120409073901723) (lf 1008913530995081268) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845889723) (lf 7084324435803647606824) (lf 16845889723) (lf 16845889723)) (node (lf 6510321745) (lf 1153019922709741616) (lf 6510321745) (lf 6510321745)) (lf 141304224686273)) (node (node (lf 99517145063587) (lf 711652313672171544) (lf 99517145063587) (lf 99517145063587)) (node (lf 1728707) (lf 1144024268058640428) (lf 1728707) (lf 1728707)) (node (lf 1126030764565946594) (lf 8191093033839028895752) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3244337))) (node (node (node (lf 1122439) (lf 3375481) (lf 1122439) (lf 1122439)) (node (lf 130304007577765) (lf 1008922874427998292) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134471) (lf 1144052857240010876) (lf 14430134471) (lf 14430134471)) (node (lf 8121131093) (lf 8191093043734633545754) (lf 8121131093) (lf 8121131093))) (node (node (lf 188435) (lf 1116999920441557020) (lf 188435) (lf 188435)) (node (lf 3825639461) (lf 9297933718055750565916) (lf 3825639461) (lf 3825639461)) (node (lf 139103322218715) (lf 990868891822161932) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050845) (lf 8781641067768174051376) (lf 17249050845) (lf 17249050845))) (node (node (lf 10537361549) (lf 1026927930309902400) (lf 10537361549) (lf 10537361549)) (node (lf 12953428125) (lf 900818892795314216) (lf 12953428125) (lf 12953428125)) (node (lf 1876069) (lf 122057803939920) (lf 1876069) (lf 1876069)) (lf 3326211)) (node (node (lf 8412526040113757855876) (lf 837755302262030364) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490503816) (lf 1144046258291195948) (lf 13490503816) (lf 13490503816)) (node (lf 139104396091597) (lf 9445624753240890982408) (lf 139104396091597) (lf 139104396091597)) (lf 3350935))) (node (node (node (lf 92918464454791) (lf 3441023) (lf 92918464454791) (lf 92918464454791)) (node (lf 131403519221927) (lf 136355549151352) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430052505) (lf 9372081019704308629600) (lf 14430052505) (lf 14430052505)) (node (lf 16443416757) (lf 1062934181703188506) (lf 16443416757) (lf 16443416757))) (node (node (lf 5838725143) (lf 878300894658461736) (lf 5838725143) (lf 5838725143)) (node (lf 1466519) (lf 8412724189696705167388) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 1112485875318915098) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358887615) (lf 9445723866517553774662) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14966579351) (lf 1008922877850550356) (lf 14966579351) (lf 14966579351)) (node (lf 8523358271) (lf 1080980470076440616) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 1153057309057876060) (lf 1892455) (lf 1892455)) (lf 3227925)) (node (node (lf 22542605918217) (lf 1144001176435408926) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906611405) (lf 1080969475765305396) (lf 15906611405) (lf 15906611405)) (node (lf 13503516619794991923246) (lf 6051225687487578062860) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3162443))) (node (node (node (lf 7379454317793767399556) (lf 125357412974692) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318524526737) (lf 1080956279746527256) (lf 97318524526737) (lf 97318524526737)) (node (lf 1117015867253129368) (lf 738665113665699848) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2056315) (lf 8117459195324550135844) (lf 2056315) (lf 2056315))) (node (node (lf 466969) (lf 1026927928967725100) (lf 466969) (lf 466969)) (node (lf 8120639513) (lf 7895981169550786134046) (lf 8120639513) (lf 8120639513)) (node (lf 140202699579551) (lf 1112511164757819428) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889590881) (lf 1153052355081388112) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1297089473536049176) (lf 1035953271707844708) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 9371810785588751483038) (lf 7822257251347178405932) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8120999977) (lf 8190984947447971807240) (lf 8120999977) (lf 8120999977)) (lf 3293473)) (node (node (lf 97318121808009) (lf 963864887921655852) (lf 97318121808009) (lf 97318121808009)) (node (lf 1958095) (lf 1080980471687053376) (lf 1958095) (lf 1958095)) (node (lf 9372026984762097385646) (lf 9445471633052583362572) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3539287)))) (node (node (node (node (lf 1597603) (lf 3162479) (lf 1597603) (lf 1597603)) (node (lf 3288703013) (lf 1026926277821235264) (lf 3288703013) (lf 3288703013)) (node (lf 761941) (lf 1035953272043389028) (lf 761941) (lf 761941)) (node (lf 2023635) (lf 8707854071681992327180) (lf 2023635) (lf 2023635))) (node (node (lf 13892968607) (lf 878288799225069596) (lf 13892968607) (lf 13892968607)) (node (lf 8855301943827497287824) (lf 8264898035527627112476) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16846119067) (lf 806241099718197260) (lf 16846119067) (lf 16846119067)) (node (lf 14020102025499227619420) (lf 8117459201921619902512) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 981886983952621714) (lf 1116999922052169780) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953542829) (lf 8486276985408123666472) (lf 12953542829) (lf 12953542829)) (node (lf 141302345490653) (lf 990900781685899334) (lf 141302345490653) (lf 141302345490653)) (lf 141303419248833)) (node (node (lf 95119098552453) (lf 109961364504600) (lf 95119098552453) (lf 95119098552453)) (node (lf 2654308) (lf 9150539918246993887276) (lf 2654308) (lf 2654308)) (node (lf 1639370194860933164) (lf 7305703361494888349704) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3391797))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 11611185293) (lf 1144031962760986710) (lf 11611185293) (lf 11611185293)) (node (lf 14430036119) (lf 1135039061720793172) (lf 14430036119) (lf 14430036119)) (node (lf 8389566517) (lf 792718202181648410) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403111059) (lf 878296495940796446) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025317) (lf 900818891990007836) (lf 134702591025317) (lf 134702591025317)) (node (lf 139103053717661) (lf 1062926485121556492) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980484317) (lf 9445732861622180626480) (lf 16980484317) (lf 16980484317))) (node (node (lf 120956816408716) (lf 1135014321366990912) (lf 120956816408716) (lf 120956816408716)) (node (lf 16980025517) (lf 1080969474959999016) (lf 16980025517) (lf 16980025517)) (node (lf 7315693605) (lf 129750358917200) (lf 7315693605) (lf 7315693605)) (lf 3211529)) (node (node (lf 6912598055) (lf 1026906486611935260) (lf 6912598055) (lf 6912598055)) (node (lf 181426532859982) (lf 7084360467899201519662) (lf 181426532859982) (lf 181426532859982)) (node (lf 139104127590573) (lf 1071931485487497224) (lf 139104127590573) (lf 139104127590573)) (lf 3522881))) (node (node (node (lf 110510650499205) (lf 107212853870620) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040452263) (lf 1144050654458658936) (lf 16040452263) (lf 16040452263)) (node (lf 15101239449) (lf 1135043461646352504) (lf 15101239449) (lf 15101239449)) (node (lf 974951) (lf 8781641055673546145818) (lf 974951) (lf 974951))) (node (node (lf 10268893319) (lf 954870334661230632) (lf 10268893319) (lf 10268893319)) (node (lf 1368215) (lf 8486529180390187106332) (lf 1368215) (lf 1368215)) (node (lf 69825364418591) (lf 1071955127940530202) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099734106334) (lf 8781713137456840015942) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 4362330141) (lf 1117009268907638868) (lf 4362330141) (lf 4362330141)) (node (lf 8523341871) (lf 9298167911833444024360) (lf 8523341871) (lf 8523341871)) (node (lf 61029808365639) (lf 1112518865231642718) (lf 61029808365639) (lf 61029808365639)) (lf 3227927)) (node (node (lf 3288670245) (lf 1008898685172187176) (lf 3288670245) (lf 3288670245)) (node (lf 1695823) (lf 1080969476167958586) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 8117261023746805940236) (lf 140203907735783) (lf 140203907735783)) (lf 3293515))) (node (node (node (lf 147337511141389) (lf 138551552508028) (lf 147337511141389) (lf 147337511141389)) (node (lf 132503030849705) (lf 1080959578281459736) (lf 132503030849705) (lf 132503030849705)) (node (lf 8255152219) (lf 98415418146824) (lf 8255152219) (lf 8255152219)) (node (lf 8523833403) (lf 9445624768634053771300) (lf 8523833403) (lf 8523833403))) (node (node (lf 101165338640520) (lf 1144021519279570988) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711622837) (lf 9371720695450234617886) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194654) (lf 891811144321777712) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 14167680482238152835136) (lf 8781713149551467921500) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 811043) (lf 1144039662764933220) (lf 811043) (lf 811043)) (node (lf 4362543153) (lf 900825490133614636) (lf 4362543153) (lf 4362543153)) (node (lf 1925227) (lf 6051225685288554807304) (lf 1925227) (lf 1925227)) (lf 3309861)) (node (node (lf 828759099802173604) (lf 1116987275252531244) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 184724396580942) (lf 9371954901322555981888) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363505) (lf 8191147079233580695564) (lf 141303419363505) (lf 141303419363505)) (lf 3195229))))) (node (node (node (node (node (lf 286739) (lf 3162463) (lf 286739) (lf 286739)) (node (lf 3959808045) (lf 1135002773273673774) (lf 3959808045) (lf 3959808045)) (node (lf 14430150867) (lf 1144046259633373248) (lf 14430150867) (lf 14430150867)) (node (lf 140753663541424) (lf 8117459182130410602508) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 95118293049477) (lf 878307490654584856) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751766673) (lf 1080989265095852056) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586587) (lf 1071955126732570632) (lf 6107586587) (lf 6107586587)) (node (lf 16980598971) (lf 1153011673150914596) (lf 16980598971) (lf 16980598971))) (node (node (lf 10404368998033204142098) (lf 1116999921649516590) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711622825) (lf 1144024267119116318) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051153) (lf 1112510066051481648) (lf 53332690051153) (lf 53332690051153)) (lf 141304358969537)) (node (node (lf 29140078370853) (lf 136355549569144) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744817) (lf 963880282963492908) (lf 141300197744817) (lf 141300197744817)) (node (lf 876643) (lf 8191047997842755108872) (lf 876643) (lf 876643)) (lf 3244331))) (node (node (node (lf 90169349832837) (lf 3482023) (lf 90169349832837) (lf 90169349832837)) (node (lf 7315234829) (lf 123158725263456) (lf 7315234829) (lf 7315234829)) (node (lf 1761367) (lf 1117019164847833190) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 9445732841830971326476) (lf 1859795) (lf 1859795))) (node (node (lf 113261375897734) (lf 109964250284060) (lf 113261375897734) (lf 113261375897734)) (node (lf 417827) (lf 9297915703657241051164) (lf 417827) (lf 417827)) (node (lf 68725987057693) (lf 1112497969007476748) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180253) (lf 990888681219424304) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1946378253) (lf 1008913531397734458) (lf 1946378253) (lf 1946378253)) (node (lf 16980074677) (lf 900815594260381736) (lf 16980074677) (lf 16980074677)) (node (lf 6913040483) (lf 1112518863621029958) (lf 6913040483) (lf 6913040483)) (lf 9482770504547611443392)) (node (node (lf 125906229502117) (lf 131951597060120) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468229558850871302) (lf 1080987067414741036) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 139104396091627) (lf 8781442887394336833544) (lf 139104396091627) (lf 139104396091627)) (lf 3424567))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 1135030261064368224) (lf 1433647) (lf 1433647)) (node (lf 14430150857) (lf 9371972933313251541088) (lf 14430150857) (lf 14430150857)) (node (lf 16712114389) (lf 9445525683944693301274) (lf 16712114389) (lf 16712114389))) (node (node (lf 5704491033) (lf 1008913529518686238) (lf 5704491033) (lf 5704491033)) (node (lf 1515699) (lf 1035937875927810076) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811278492) (lf 1071955127001006092) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 69826438225983) (lf 999907975236288582) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596055) (lf 125357748936804) (lf 6375596055) (lf 6375596055)) (node (lf 1135012671697354908) (lf 1026930677478359080) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 134706081079461) (lf 140754065293392) (lf 134706081079461) (lf 134706081079461)) (lf 3195149)) (node (node (lf 15503515811) (lf 1144000076923781148) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 8265006131814288850990) (lf 1695939) (lf 1695939)) (node (lf 9298240007368015970476) (lf 9445723832432693313544) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3260741))) (node (node (node (lf 110512261177481) (lf 107214464483380) (lf 110512261177481) (lf 110512261177481)) (node (lf 35737416622125) (lf 8264843990133075312664) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101141145) (lf 630578718045208584) (lf 15101141145) (lf 15101141145)) (node (lf 2023639) (lf 792723699739787300) (lf 2023639) (lf 2023639))) (node (node (lf 14429708439) (lf 1116999921246863400) (lf 14429708439) (lf 14429708439)) (node (lf 4362543157) (lf 1135039057962696732) (lf 4362543157) (lf 4362543157)) (node (lf 123710025195735) (lf 891811143516471332) (lf 123710025195735) (lf 123710025195735)) (node (lf 2105473) (lf 1071977664975962192) (lf 2105473) (lf 2105473))) (node (node (lf 4362313753) (lf 1117010368419266646) (lf 4362313753) (lf 4362313753)) (node (lf 17114341567) (lf 1135039058768003112) (lf 17114341567) (lf 17114341567)) (node (lf 1108016365720846502) (lf 1153052358504087662) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277083)) (node (node (lf 3288670217) (lf 1134999474738790440) (lf 3288670217) (lf 3288670217)) (node (lf 7449731143) (lf 1080990366889197626) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485287) (lf 6493992581253686394892) (lf 140203773485287) (lf 140203773485287)) (lf 3260753)))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1335429) (lf 1335429)) (node (lf 7181131823) (lf 954865385248292922) (lf 7181131823) (lf 7181131823)) (node (lf 14430134419) (lf 131955624050772) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 9445624755439914237964) (lf 2023669) (lf 2023669))) (node (node (lf 918820095555379332) (lf 1008913529116033048) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 132504104607913) (lf 7895918118056491204636) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832853203) (lf 693631311851765772) (lf 14832853203) (lf 14832853203)) (node (lf 16846119099) (lf 9445723847825856102436) (lf 16846119099) (lf 16846119099))) (node (node (lf 102815008792731) (lf 109964250480692) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341787) (lf 1144046257351671838) (lf 4228341787) (lf 4228341787)) (node (lf 6510338129) (lf 1112518862144634928) (lf 6510338129) (lf 6510338129)) (lf 141304224751857)) (node (node (lf 10773348923201055662114) (lf 1144050657881211000) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 141300197695665) (lf 131954818514988) (lf 141300197695665) (lf 141300197695665)) (node (lf 16846266603) (lf 7305649318299359805448) (lf 16846266603) (lf 16846266603)) (lf 3457327))) (node (node (node (lf 4764803079) (lf 3506547) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 136352864796792) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104419007622332438) (lf 138554572865660) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007157) (lf 7305649328194964455450) (lf 2007157) (lf 2007157))) (node (node (lf 97316510998665) (lf 1026927927893983260) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466531) (lf 8412490002516081475612) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441861148) (lf 135799081926668) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249050869) (lf 1153018270220681264) (lf 17249050869) (lf 17249050869))) (node (node (lf 761885) (lf 109964250579008) (lf 761885) (lf 761885)) (node (lf 12953493677) (lf 1080959579355201576) (lf 12953493677) (lf 12953493677)) (node (lf 15772475619) (lf 1153057307581481030) (lf 15772475619) (lf 15772475619)) (lf 3252619)) (node (node (lf 8412490009117514285188) (lf 774704907478728732) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 9150620983040286703660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104396091621) (lf 8191246156226359771144) (lf 139104396091621) (lf 139104396091621)) (lf 3440955))) (node (node (node (lf 1188972293469052934) (lf 3359103) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 7449600047) (lf 1117018061578109028) (lf 7449600047) (lf 7449600047)) (node (lf 16711950551) (lf 1144046261780856928) (lf 16711950551) (lf 16711950551)) (node (lf 16980549813) (lf 9445624763136495632410) (lf 16980549813) (lf 16980549813))) (node (node (lf 1243039678521868306) (lf 1144021518340046878) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 2023609) (lf 1144024266984898588) (lf 2023609) (lf 2023609)) (node (lf 53332690034719) (lf 1153057303689166860) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304358985967) (lf 8191345269503022563398) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12819095707) (lf 138551888470140) (lf 12819095707) (lf 12819095707)) (node (lf 4362592315) (lf 1135017068535447592) (lf 4362592315) (lf 4362592315)) (node (lf 134155788370084) (lf 1112518865097424988) (lf 134155788370084) (lf 134155788370084)) (lf 3326221)) (node (node (lf 8486285992611741450374) (lf 1008893187614048286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925315) (lf 1080980470479093806) (lf 1925315) (lf 1925315)) (node (lf 69826438324327) (lf 8781713103371979554824) (lf 69826438324327) (lf 69826438324327)) (lf 3211591))) (node (node (node (lf 7379454313395251101828) (lf 116561319952468) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1369129474381430828) (lf 7084306412609045069848) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1008923978503880856) (lf 806229004821676040) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16712114361) (lf 8781442902787499622436) (lf 16712114361) (lf 16712114361))) (node (node (lf 204823) (lf 109964250415148) (lf 204823) (lf 204823)) (node (lf 4362543129) (lf 6346436652957855711262) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 990890335318802468) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023808609) (lf 1153043558988234832) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1297071879068287000) (lf 1117015865977405536) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12819226783) (lf 9372080988917983051816) (lf 12819226783) (lf 12819226783)) (node (lf 8121016421) (lf 7305541231908302716936) (lf 8121016421) (lf 8121016421)) (lf 3211553)) (node (node (lf 92919941079177) (lf 864785696119324716) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695943) (lf 1035937878343729216) (lf 1695943) (lf 1695943)) (node (lf 9372026984762366017710) (lf 8191093036038052151308) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3408215)))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1597575) (lf 1597575)) (node (lf 1342130966965354530) (lf 1135009370343440442) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6241820755) (lf 1117015866312949856) (lf 6241820755) (lf 6241820755)) (node (lf 2007219) (lf 1071933684510752780) (lf 2007219) (lf 2007219))) (node (node (lf 10671497351) (lf 1116999920173121560) (lf 10671497351) (lf 10671497351)) (node (lf 8855301943827497320616) (lf 6862945485923151052828) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846151899) (lf 806234502648332300) (lf 16846151899) (lf 16846151899)) (node (lf 70926889492573) (lf 8781713118765142343716) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 981871590655615122) (lf 1026927929504596020) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16845856923) (lf 900814494748737576) (lf 16845856923) (lf 16845856923)) (node (lf 8657838173) (lf 1153057306105086000) (lf 8657838173) (lf 8657838173)) (lf 141303956250849)) (node (node (lf 125905424130211) (lf 774702708455473176) (lf 125905424130211) (lf 125905424130211)) (node (lf 1859779) (lf 7896161321232462676012) (lf 1859779) (lf 1859779)) (node (lf 1941613) (lf 8707601867903835865096) (lf 1941613) (lf 1941613)) (lf 3260721))) (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (node (lf 11879686285) (lf 1135023663994601556) (lf 11879686285) (lf 11879686285)) (node (lf 14430134423) (lf 8486511196778003169364) (lf 14430134423) (lf 14430134423)) (node (lf 8121131061) (lf 8707601877799440515098) (lf 8121131061) (lf 8121131061))) (node (node (lf 221203) (lf 1135014318951071772) (lf 221203) (lf 221203)) (node (lf 7852171301) (lf 9371720694350722990108) (lf 7852171301) (lf 7852171301)) (node (lf 139103053766813) (lf 1112510063635562508) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527069) (lf 9445723854422925869104) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230797) (lf 1035935129564659776) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980123821) (lf 1080966176425066536) (lf 16980123821) (lf 16980123821)) (node (lf 827491) (lf 135804584968272) (lf 827491) (lf 827491)) (lf 3547567)) (node (node (lf 1368103) (lf 109961632940060) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 9298276000423524368428) (lf 745551) (lf 745551)) (node (lf 139104396091565) (lf 990866690986868744) (lf 139104396091565) (lf 139104396091565)) (lf 3375425))) (node (node (node (lf 92919001325703) (lf 3506559) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819243183) (lf 138554572406908) (lf 12819243183) (lf 12819243183)) (node (lf 16711868569) (lf 1080990369707769956) (lf 16711868569) (lf 16711868569)) (node (lf 9298276040562678857908) (lf 1071941381092147226) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 84023517438318590189256710) (lf 878304193193394216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564839) (lf 1080987066340999196) (lf 1564839) (lf 1564839)) (node (lf 69825364451415) (lf 891811142845382682) (lf 69825364451415) (lf 69825364451415)) (node (lf 140204578824415) (lf 8707863110767084290118) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 14966841503) (lf 1026937276360065108) (lf 14966841503) (lf 14966841503)) (node (lf 4228341807) (lf 9298113868637915480104) (lf 4228341807) (lf 4228341807)) (node (lf 6913024071) (lf 1062971565098647603) (lf 6913024071) (lf 6913024071)) (lf 3277077)) (node (node (lf 2751782949) (lf 774711504548495400) (lf 2751782949) (lf 2751782949)) (node (lf 14832738445) (lf 1144024268595511348) (lf 14832738445) (lf 14832738445)) (node (lf 13503584176538449985582) (lf 6493947545257412608012) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3195211))) (node (node (node (lf 1155085) (lf 126456924602470) (lf 1155085) (lf 1155085)) (node (lf 132503030849709) (lf 9150341748868272947224) (lf 132503030849709) (lf 132503030849709)) (node (lf 1117015867118911640) (lf 806241099449761800) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8523849851) (lf 8191246171619522560036) (lf 8523849851) (lf 8523849851))) (node (node (lf 3825410057) (lf 1035935128222482476) (lf 3825410057) (lf 3825410057)) (node (lf 12953526453) (lf 8264916051025648255006) (lf 12953526453) (lf 12953526453)) (node (lf 140202699514015) (lf 1062947929356861476) (lf 140202699514015) (lf 140202699514015)) (node (lf 70926889590849) (lf 8707863122861712195676) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1297089473536032792) (lf 131956697751652) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1581121) (lf 1080966176693501996) (lf 1581121) (lf 1581121)) (node (lf 197920146899044) (lf 8707493781512778776584) (lf 197920146899044) (lf 197920146899044)) (lf 3326241)) (node (node (lf 101716168319113) (lf 1008900884195442732) (lf 101716168319113) (lf 101716168319113)) (node (lf 184724396580942) (lf 1080987068756918336) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372022478413690945710) (lf 7305703363693911605260) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3440987)))) (node (node (node (node (lf 873787397950718084) (lf 3211631) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3288702989) (lf 131954281414720) (lf 3288702989) (lf 3288702989)) (node (lf 958549) (lf 131956697792612) (lf 958549) (lf 958549)) (node (lf 2023603) (lf 8781641047976964751372) (lf 2023603) (lf 2023603))) (node (node (lf 95668115996806) (lf 878294296783290396) (lf 95668115996806) (lf 95668115996806)) (node (lf 8855301943827363070096) (lf 8412471988117571960860) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 9224371956933029675162) (lf 1112485874379390988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227553884) (lf 8191246178216592326704) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1286173) (lf 1135014320561684532) (lf 1286173) (lf 1286173)) (node (lf 12953542813) (lf 1080958479843557416) (lf 12953542813) (lf 12953542813)) (node (lf 17248821471) (lf 1112510067527876678) (lf 17248821471) (lf 17248821471)) (lf 9482770506747171700960)) (node (node (lf 125905692598437) (lf 954846693550620696) (lf 125905692598437) (lf 125905692598437)) (node (lf 21744091220) (lf 9371900847131911159852) (lf 21744091220) (lf 21744091220)) (node (lf 1639378441399517228) (lf 792708306576998408) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3424565))) (node (node (node (lf 1368199) (lf 3539321) (lf 1368199) (lf 1368199)) (node (lf 15906218149) (lf 1026943870007279712) (lf 15906218149) (lf 15906218149)) (node (lf 122609976631495) (lf 1080987070233313366) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564565) (lf 8117360110635189665818) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161207443) (lf 878297595452440606) (lf 14161207443) (lf 14161207443)) (node (lf 16443154597) (lf 1080966175619760156) (lf 16443154597) (lf 16443154597)) (node (lf 139103053652125) (lf 1062947927746248716) (lf 139103053652125) (lf 139103053652125)) (node (lf 9445872513900345131228) (lf 8781713125362212110384) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1302559) (lf 1144021520621748288) (lf 1302559) (lf 1302559)) (node (lf 16980025501) (lf 9150449844055423057960) (lf 16980025501) (lf 16980025501)) (node (lf 958565) (lf 135805524607056) (lf 958565) (lf 958565)) (lf 3227913)) (node (node (lf 11745435815) (lf 1035913685866692636) (lf 11745435815) (lf 11745435815)) (node (lf 1695949) (lf 1080962878292787246) (lf 1695949) (lf 1695949)) (node (lf 130307497500845) (lf 1152996279988125704) (lf 130307497500845) (lf 130307497500845)) (lf 3547567))) (node (node (node (lf 110511187370117) (lf 107212988088350) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040583343) (lf 1144052853481914492) (lf 16040583343) (lf 16040583343)) (node (lf 16711852233) (lf 1144050660901109880) (lf 16711852233) (lf 16711852233)) (node (lf 974935) (lf 8707863086577828479002) (lf 974935) (lf 974935))) (node (node (lf 14429659287) (lf 963877533915988008) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 9150611967044938924060) (lf 2023591) (lf 2023591)) (node (lf 105785658228184424664186958) (lf 1112519960179884058) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445881521099734106302) (lf 9445795924111591833670) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6509813789) (lf 1135023667417153620) (lf 6509813789) (lf 6509813789)) (node (lf 8523341855) (lf 9371954888128416448552) (lf 8523341855) (lf 8523341855)) (node (lf 131407143526599) (lf 1071978769118249054) (lf 131407143526599) (lf 131407143526599)) (lf 3326231)) (node (node (lf 31338833158153) (lf 1026913083681701928) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465223) (lf 1035937877941076026) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058063) (lf 8191048000041778364428) (lf 132507192058063) (lf 132507192058063)) (lf 3342667))) (node (node (node (lf 147337511141389) (lf 139651064135806) (lf 147337511141389) (lf 147337511141389)) (node (lf 106114751783057) (lf 900818891721572376) (lf 106114751783057) (lf 106114751783057)) (node (lf 6241869851) (lf 135798813491208) (lf 6241869851) (lf 6241869851)) (node (lf 8255266875) (lf 990882084149657636) (lf 8255266875) (lf 8255266875))) (node (node (lf 1269787) (lf 878307492130979886) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 8264925058224903012382) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161129118) (lf 1112497971423395888) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304359002361) (lf 9445795936206219739228) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11208532131) (lf 131956831969382) (lf 11208532131) (lf 11208532131)) (node (lf 8657575985) (lf 8265006130714777223212) (lf 8657575985) (lf 8657575985)) (node (lf 7449976939) (lf 6493947543058389352456) (lf 7449976939) (lf 7449976939)) (lf 3326245)) (node (node (lf 792726454291169416) (lf 1135001673762045996) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 22549364817) (lf 1080989267780206656) (lf 22549364817) (lf 22549364817)) (node (lf 141303419347121) (lf 8707655913298387664908) (lf 141303419347121) (lf 141303419347121)) (lf 3244381))))) (node (node (node (node (node (lf 141839281831942) (lf 3211615) (lf 141839281831942) (lf 141839281831942)) (node (lf 7181033517) (lf 864790094165835828) (lf 7181033517) (lf 7181033517)) (node (lf 14698586323) (lf 9298276011418640646208) (lf 14698586323) (lf 14698586323)) (node (lf 140753663525040) (lf 8191246158425383026700) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 112710479093893) (lf 109964250251288) (lf 112710479093893) (lf 112710479093893)) (node (lf 132504104607917) (lf 1080990364607496216) (lf 132504104607917) (lf 132504104607917)) (node (lf 8255135771) (lf 1112519958971924488) (lf 8255135771) (lf 8255135771)) (node (lf 17114816747) (lf 8191345250811324891172) (lf 17114816747) (lf 17114816747))) (node (node (lf 10404369013426501156891) (lf 1135014320159031342) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622809) (lf 1080987066475216926) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329693) (lf 999897535378866224) (lf 70925010329693) (lf 70925010329693)) (lf 141304358904033)) (node (node (lf 55528357437477) (lf 138554572824700) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953526449) (lf 1008916279237279788) (lf 12953526449) (lf 12953526449)) (node (lf 1007723) (lf 8707556831907562078216) (lf 1007723) (lf 1007723)) (lf 3309867))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 125357748519012) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641470535) (lf 1135033563357347942) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859763) (lf 8781713105571002810380) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 954870333855924252) (lf 9731940489) (lf 9731940489)) (node (lf 417811) (lf 6420241642551826022428) (lf 417811) (lf 417811)) (node (lf 68725718556701) (lf 76971183071244) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599021) (lf 999895880608383024) (lf 16980599021) (lf 16980599021))) (node (node (lf 6241361947) (lf 131954483085370) (lf 6241361947) (lf 6241361947)) (node (lf 12550774941) (lf 7822203205952626606120) (lf 12550774941) (lf 12550774941)) (node (lf 13060772241828668530722) (lf 1071965574978715718) (lf 13060772241828668530722) (lf 13060772241828668530722)) (lf 9482761497348356702400)) (node (node (lf 125906229436549) (lf 1116976280136253464) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 9150593961442522431532) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057873069) (lf 9445525674049088651272) (lf 132507057873069) (lf 132507057873069)) (lf 3522871))) (node (node (node (lf 22541666164743) (lf 3416479) (lf 22541666164743) (lf 22541666164743)) (node (lf 3288719399) (lf 1144037460319125600) (lf 3288719399) (lf 3288719399)) (node (lf 16711868629) (lf 1080990369439334496) (lf 16711868629) (lf 16711868629)) (node (lf 16712114357) (lf 891797393983979546) (lf 16712114357) (lf 16712114357))) (node (node (lf 5704687641) (lf 131954482855966) (lf 5704687641) (lf 5704687641)) (node (lf 1564857) (lf 131954818383900) (lf 1564857) (lf 1564857)) (node (lf 9298154428528259072156) (lf 1071933685114978316) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711704186634747966) (lf 1062958370958999622) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6375858207) (lf 126457260564582) (lf 6375858207) (lf 6375858207)) (node (lf 1135012671697289372) (lf 1035937876733116456) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 134156258156770) (lf 999920075568562268) (lf 134156258156770) (lf 134156258156770)) (lf 3244301)) (node (node (lf 11745419399) (lf 756691608480841758) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 1008916279371497518) (lf 1794255) (lf 1794255)) (node (lf 9298226494919463764140) (lf 8707863076682223829000) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3293509))) (node (node (node (lf 110512261243017) (lf 107214867136570) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416622121) (lf 7084261376612771282968) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711950489) (lf 806221308240166920) (lf 16711950489) (lf 16711950489)) (node (lf 2039929) (lf 8117360116132747804708) (lf 2039929) (lf 2039929))) (node (node (lf 14429642887) (lf 1135014319756378152) (lf 14429642887) (lf 14429642887)) (node (lf 3825639465) (lf 1144046257217454108) (lf 3825639465) (lf 3825639465)) (node (lf 123710025195679) (lf 1112497970618089508) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023841401) (lf 1153042459476590672) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6509797401) (lf 1026943873429831776) (lf 6509797401) (lf 6509797401)) (node (lf 12819325103) (lf 1144046258022760488) (lf 12819325103) (lf 12819325103)) (node (lf 1108012517094375590) (lf 5682227753418909384712) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3293467)) (node (node (lf 3825541129) (lf 1144006673993547816) (lf 3825541129) (lf 3825541129)) (node (lf 7449862223) (lf 1117024661466447930) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994799) (lf 7305649320498383061004) (lf 131407411994799) (lf 131407411994799)) (lf 3293521)))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1597573) (lf 1597573)) (node (lf 1342104577880981538) (lf 1008908580776837178) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14698569875) (lf 1135023667752697940) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 990868890010124300) (lf 2056437) (lf 2056437))) (node (node (lf 918828891648401540) (lf 1026927927625547800) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030800529) (lf 8264852999531353325596) (lf 132503030800529) (lf 132503030800529)) (node (lf 16846135515) (lf 806229005090111500) (lf 16846135515) (lf 16846135515)) (node (lf 9372081034554964132026) (lf 8707863092075386617892) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 120407194837147) (lf 954870335466537012) (lf 120407194837147) (lf 120407194837147)) (node (lf 11585104751532957909018) (lf 6420241649148895789096) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8657838175) (lf 1071955129416925232) (lf 8657838175) (lf 8657838175)) (lf 141304224751809)) (node (node (lf 10773348927599370608674) (lf 1144052856904466556) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1153027620231119024) (lf 1117002670294368300) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040943843) (lf 738665111048454152) (lf 16040943843) (lf 16040943843)) (lf 3178801))) (node (node (node (lf 4764917767) (lf 3539315) (lf 4764917767) (lf 4764917767)) (node (lf 11879686309) (lf 138551888052348) (lf 11879686309) (lf 11879686309)) (node (lf 12618104422856248573974) (lf 139654084493438) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389599349) (lf 738675006653104154) (lf 8389599349) (lf 8389599349))) (node (node (lf 96766755176584) (lf 1035935127148740636) (lf 96766755176584) (lf 96766755176584)) (node (lf 1466515) (lf 1080958479038251036) (lf 1466515) (lf 1466515)) (node (lf 12839492372788973043740) (lf 990868890009886732) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224653533) (lf 8191345257408394657840) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6241361933) (lf 954870336271843392) (lf 6241361933) (lf 6241361933)) (node (lf 12953493661) (lf 9150368779262130241576) (lf 12953493661) (lf 12953493661)) (node (lf 15504007331) (lf 120958292295760) (lf 15504007331) (lf 15504007331)) (lf 3293443)) (node (node (lf 8412526037914533249156) (lf 783712106733486108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489704943750) (lf 1117024660526923820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507057823949) (lf 8707754990291166740488) (lf 132507057823949) (lf 132507057823949)) (lf 3473723))) (node (node (node (lf 145138219417609) (lf 3383707) (lf 145138219417609) (lf 145138219417609)) (node (lf 11142328850567662002214) (lf 131956831551590) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 15101255833) (lf 9298276029010826690656) (lf 15101255833) (lf 15101255833)) (node (lf 16443547861) (lf 990876586591518746) (lf 16443547861) (lf 16443547861))) (node (node (lf 1243039680132513810) (lf 878296496611885096) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 1564851) (lf 8265105201110486532124) (lf 1564851) (lf 1564851)) (node (lf 69825498701911) (lf 806234503587856410) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358985951) (lf 8707854103567829532742) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 14966579355) (lf 139651400097918) (lf 14966579355) (lf 14966579355)) (node (lf 4362592303) (lf 1144024267790204968) (lf 4362592303) (lf 4362592303)) (node (lf 1099008066820260004) (lf 1071977669606621276) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178773)) (node (node (lf 1384489) (lf 1116979578671136798) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 1080987067548958766) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 9445795890026731372552) (lf 69826438291503) (lf 69826438291503)) (lf 3227975))) (node (node (node (lf 7379454317793297612932) (lf 117660831580246) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1369129474381430824) (lf 900812294651707416) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1117015867253227672) (lf 738665109102297096) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17249018041) (lf 9445525689442251440164) (lf 17249018041) (lf 17249018041))) (node (node (lf 1677910025) (lf 954870334929666092) (lf 1677910025) (lf 1677910025)) (node (lf 8120705081) (lf 1080956280149180446) (lf 8120705081) (lf 8120705081)) (node (lf 122610245099679) (lf 1112510065246175268) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023808577) (lf 1071986461069115472) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1297089471254331416) (lf 1135030264486920288) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 17114325167) (lf 8264925065921484406828) (lf 17114325167) (lf 17114325167)) (node (lf 6913040425) (lf 630578719991365640) (lf 6913040425) (lf 6913040425)) (lf 3244321)) (node (node (lf 97318121824393) (lf 109962706681900) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040845519) (lf 1117002671636545600) (lf 16040845519) (lf 16040845519)) (node (lf 8855513644349823500462) (lf 8707601870102859120652) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (node (lf 1342130966965370914) (lf 109964048859200) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 696403) (lf 1135030264822464608) (lf 696403) (lf 696403)) (node (lf 2056439) (lf 1152998479011381260) (lf 2056439) (lf 2056439))) (node (node (lf 11745353873) (lf 1135014318682636312) (lf 11745353873) (lf 11745353873)) (node (lf 8855234388183685070992) (lf 900812294920142876) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14967070875) (lf 738667312688955404) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672658419804) (lf 9445795905419894161444) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 981886983952629915) (lf 1035935128759353396) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1126004372998078618) (lf 7822194198753371848744) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838161) (lf 108863664291910) (lf 8657838161) (lf 8657838161)) (lf 141303956250817)) (node (node (lf 99517413499043) (lf 810731505474502680) (lf 99517413499043) (lf 99517413499043)) (node (lf 21744091220) (lf 8265096202707324796972) (lf 21744091220) (lf 21744091220)) (node (lf 68726792429613) (lf 8781388844198808289288) (lf 68726792429613) (lf 68726792429613)) (lf 3309873))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 15906250925) (lf 1144030863249358932) (lf 15906250925) (lf 15906250925)) (node (lf 14967038151) (lf 1080987070099095636) (lf 14967038151) (lf 14967038151)) (node (lf 8389566565) (lf 8781388854094412939290) (lf 8389566565) (lf 8389566565))) (node (node (lf 679955) (lf 1144021518205829148) (lf 679955) (lf 679955)) (node (lf 11363716797751741530148) (lf 900815593455075356) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123709890928797) (lf 999897532962947084) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980549869) (lf 8707863098672456384560) (lf 16980549869) (lf 16980549869))) (node (node (lf 14832345243) (lf 131954483134528) (lf 14832345243) (lf 14832345243)) (node (lf 16980123805) (lf 900825489865179176) (lf 16980123805) (lf 16980123805)) (node (lf 7315693667) (lf 129749620490291) (lf 7315693667) (lf 7315693667)) (lf 3383707)) (node (node (lf 3154452519) (lf 954848892573876252) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 9372062976718496792620) (lf 876623) (lf 876623)) (node (lf 132507057627309) (lf 999873890375827464) (lf 132507057627309) (lf 132507057627309)) (lf 3408193))) (node (node (node (lf 84122371432581) (lf 3309953) (lf 84122371432581) (lf 84122371432581)) (node (lf 131404458762415) (lf 139654084034686) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101239497) (lf 1117024664285020260) (lf 15101239497) (lf 15101239497)) (node (lf 991351) (lf 1153006175592775706) (lf 991351) (lf 991351))) (node (node (lf 10268893331) (lf 878307491728326696) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 9150593952646429409308) (lf 1564823) (lf 1564823)) (node (lf 52232909938719) (lf 98416626106394) (lf 52232909938719) (lf 52232909938719)) (node (lf 140204578824383) (lf 8781650087062056714310) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 999903581552459926) (lf 1035944475614822484) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228341791) (lf 1080987067146305576) (lf 4228341791) (lf 4228341791)) (node (lf 7449927751) (lf 1062971569863491678) (lf 7449927751) (lf 7449927751)) (lf 3293461)) (node (node (lf 3288670247) (lf 837761899331797032) (lf 3288670247) (lf 3288670247)) (node (lf 15906480269) (lf 8265096207105371308084) (lf 15906480269) (lf 15906480269)) (node (lf 13503584176538181550126) (lf 7305604284502109274124) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3244363))) (node (node (node (lf 17985404941) (lf 16107724944) (lf 17985404941) (lf 17985404941)) (node (lf 106114751783081) (lf 9371702677753190219800) (lf 106114751783081) (lf 106114751783081)) (node (lf 1794139) (lf 1112485874110955528) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 8707755005684329529380) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893321) (lf 131954482970668) (lf 10268893321) (lf 10268893321)) (node (lf 12416622761) (lf 1080958479172468766) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194702) (lf 1112518861339328548) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889394241) (lf 8781650099156684619868) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1335331) (lf 1117018065000661092) (lf 1335331) (lf 1335331)) (node (lf 4362592305) (lf 9150422824656682041388) (lf 4362592305) (lf 4362592305)) (node (lf 197918938923048) (lf 8781280757807751200776) (lf 197918938923048) (lf 197918938923048)) (lf 3195173)) (node (node (lf 101716705222793) (lf 1026915282704957484) (lf 101716705222793) (lf 101716705222793)) (node (lf 184724396580942) (lf 9150593972437638709312) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363565) (lf 792710505600253964) (lf 141303419363565) (lf 141303419363565)) (lf 3490139)))) (node (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 7315267629) (lf 1116998270368809024) (lf 7315267629) (lf 7315267629)) (node (lf 14832804051) (lf 1117018065336205412) (lf 14832804051) (lf 14832804051)) (node (lf 2056419) (lf 9445723834631716569100) (lf 2056419) (lf 2056419))) (node (node (lf 113260302041222) (lf 878300893853155356) (lf 113260302041222) (lf 113260302041222)) (node (lf 1466419) (lf 8486258964412544385052) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 891789696731340812) (lf 1810525) (lf 1810525)) (node (lf 14020102025498824900700) (lf 8707755012281399296048) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 237595) (lf 1144021519816441908) (lf 237595) (lf 237595)) (node (lf 16980123835) (lf 9150359772062875484200) (lf 16980123835) (lf 16980123835)) (node (lf 17248821469) (lf 999907980940656710) (lf 17248821469) (lf 17248821469)) (lf 9482770506747171700928)) (node (node (lf 125906229469349) (lf 1008889889079164952) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 8265105209906579554348) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590572) (lf 8117360100739585015816) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522869))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 1035951069262037088) (lf 130303739076749) (lf 130303739076749)) (node (lf 118211661586583) (lf 9150621006130030886998) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852433461) (lf 8191147086930162090010) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161240211) (lf 878304192522305566) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319140) (lf 8265006121918684200988) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298167940976811344076) (lf 1062926485860220940) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2089087) (lf 9445795912016963928112) (lf 2089087) (lf 2089087))) (node (node (lf 2080595991) (lf 116561655914580) (lf 2080595991) (lf 2080595991)) (node (lf 16979959965) (lf 9371810772940340330536) (lf 16979959965) (lf 16979959965)) (node (lf 827429) (lf 130853897093200) (lf 827429) (lf 827429)) (lf 3293449)) (node (node (lf 11342766215) (lf 131951865495580) (lf 11342766215) (lf 11342766215)) (node (lf 1679555) (lf 1080966176827719726) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167116) (lf 8191345235418162102280) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3178821))) (node (node (node (lf 110512261111941) (lf 107213659177000) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176731410598) (lf 5829873772398985314328) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295834777) (lf 1144052859924365436) (lf 14295834777) (lf 14295834777)) (node (lf 2040055) (lf 8781650062872800903194) (lf 2040055) (lf 2040055))) (node (node (lf 10671546515) (lf 1008913530189774888) (lf 10671546515) (lf 10671546515)) (node (lf 2023575) (lf 1080990364875931676) (lf 2023575) (lf 2023575)) (node (lf 105784551419033653416149022) (lf 1153019921233346586) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445881521099733975230) (lf 9445804931310846591046) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4362330137) (lf 1144030866671910996) (lf 4362330137) (lf 4362330137)) (node (lf 12953575611) (lf 1080989266169593896) (lf 12953575611) (lf 12953575611)) (node (lf 131407143526567) (lf 1112519964743286878) (lf 131407143526567) (lf 131407143526567)) (lf 3162395)) (node (node (lf 3825541157) (lf 1035920282936459304) (lf 3825541157) (lf 3825541157)) (node (lf 6376005711) (lf 1144024268998164538) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058031) (lf 8707556834106585333772) (lf 132507192058031) (lf 132507192058031)) (lf 3178833))) (node (node (node (lf 86321394720901) (lf 878287699444989976) (lf 86321394720901) (lf 86321394720901)) (node (lf 132504104607919) (lf 8265006119719660945432) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376087635) (lf 990890333439754248) (lf 6376087635) (lf 6376087635)) (node (lf 17114833147) (lf 999889283538616356) (lf 17114833147) (lf 17114833147))) (node (node (lf 32437673631771) (lf 109964250431534) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526425) (lf 8264979101420431556638) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918370892693662) (lf 98418102501424) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304359002353) (lf 8781713150650979549278) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15235063971) (lf 1117019164512288870) (lf 15235063971) (lf 15235063971)) (node (lf 11806492703664705568816) (lf 9150449846254446313516) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 893035) (lf 7305604282303086018568) (lf 893035) (lf 893035)) (lf 3457321)) (node (node (lf 828755251310133384) (lf 1144008873016803372) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1728595) (lf 9150620994035402981440) (lf 1728595) (lf 1728595)) (node (lf 140753663541484) (lf 8781442889593360089100) (lf 140753663541484) (lf 140753663541484)) (lf 3277149))))))
set_option maxRecDepth 524288 in
private def p34948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf1c260509584a23dba849c25105c120864048820902f15fc1128816a1231b0c2ea508f87e609642f7508d844a417a845c035006e0b82793c07307f11d063d9874080e71f843a2807680e301c4004807283670b0c3058f270f4506ae0d9800d0355422601e825b0141421e0a482e0a10b12343155037a06e0f8c1f28eeaa10703e403447a785861ef43d3476190821d8283cc497029e41e2840c1e5009d41fe39d874590821d1283ec39307a141ee3a288410e7641a240fc931127a1bb449c47ff8ffe207c3e25079822a41de008809ea0ab1a2436f4f4d83ca01e45b6cf4d04e12da65b48b5b0dda2db23c0d0550f0141d6369825d0be141ce5118a190dda287a838c515095941be164825ea0db1014315506b81d6032a834c1e51e6120a6414860aa0cf004408d5065802606b2831c13d2029418640a8f42a0bf14e47a2505d8ff61f82409c81310821f823a8c8410ea1416e1b886dea0b31d243b88174a0af20c43a94109816a04223afc75f20ab20fc3df47ef90721fba829c1bd04bd4146078901f209f05b4826c75f107e1daa825c033014e0282824c3b71eb540663689018a08f00cc00f80a700d9411628f84c4a08705d4820c7e90eeb1ecc3ba503f87a240f62c8858f0c5540ee09e8170a07309b40b88245027a029281bd0351d920f9c762503587c20f7c76b5033849609b2818c533056206c2817c2b101e202d4065502d80320f42815c6d909f940a636885f0a04f0f44812c3950c55408e0f28dae8e9b1ecc3a65021823e407e1da8fb68ee3207c3b8501d8f2209b23c7c781107e1e3a3fdc8410ff5406e09684aca033147427e5017891613f280ac0a320270294808c033015d403e24586d10a3613f2806c033014e027a805c7e12013145c1fe500783ca09c2802c37d04d9400e3f283fca0030ff41388fff8f2e1f9a7fec6650cc214027fdc4131f593fe61e083bd1fef199433084f69feb14e429f8e949fe70b4431385649fe314fc7f7c1e11ebf3d7c1cd4fed80ee1d0c3a2883f10821d7c39d81050002012a77cc5171df13f9e0908fe71fad1d9640f87649fd717ec2f84fe9886e13da351c6a30d5a18aa7a8c1db1ea13f9e3a1883f0ebe3eda7f2c3bf1fc70abc156801c9fc302842ef8a2a9e9f07947a74fdf825601ea2cec6910b391e5e40487969fbb1b4438e4fdb8fd2200c1fb83b509553f661eb80929faf04ac03b4fd58a260ff240bc07d1e36166a27fc809102d13ee27f83c709f53f4e1e483cf09f13f462f085d907a13e16330836b1f091b7e33086de9f9f0c1410047dd8fba0eea7e6c7c10fc13f2e03c8fc987ee3f1e3a687b30fd11cf6418873c9f8b104c25f4fc39082204a7e0c6450ce13efe1b28709071d3ef622785009f7704bc71e430f854603fc187484f85460c3a426c84f10993ee616b838e9f6f02d40824fb59f5201e23e0c8410f81205640a839a9f671d0c03b4fb1820a3ebe78e87429f5b01dc7d5c3991f531d343d987c89f4f201441f87de8f771eec3de884a8f3b20e43ce47a9909e1ea27d2c1c10acd3e8e069840108593e0632f8f809f4310dc27c4f9f883e18aa7cec65f060a3e027cdc36f0bdd3e6616a82c7040119c632f83050ce13e4e32f86708fd73e4c3f5479f8c9a0afa39ac7350f3d3e5e330867f0db53e56095811f025a376a7c3c6631f0d3e4e427883290770aac3458316906f1ee4412c839106d1dfe3bf882510753e462d881ae9f1f1e6c41a476d8e8a21043b64f8d8e6a1eea7c5c06907653e2632f86431f0e0b2433848278cbe191c17d86708e6f1cdc413860a9f0f14a42b3479b908e1e6a7c2c68b0dbd1e8639b87a105853ca67948f149f0707242ef85689f0319043384f7f8c460b827bec67f0c553dee32882bf85520afa7bcc221044637f27bbce6b044a37927bac84f0fd53dce33f86dc9ee32cfc0664f6f82fa073259fc7c50eab207c3aa4b3d89220452598c2ef05d22cc22a8c663038a14bc2b2454b8a9618442a84b39967e2ce43768b3c9edb0b1c16a81fe9ed7300462d86eb18b93da632785469ecf0c0c1004f65871a0e141704f63886e0eaa7b0cf470a723d7e3e388118aee1cc639888109ebb08fc1eb8023011d3d6e7a18f599e8e205640a87c390621f0a217c65d085d1e2e12782c30f1620e43d243ad87220eb27abc231011d1e36412878c9eab0abc06f8f10840707042b441fd83fa0b241014f53839214a42b24f51844e3d3e03c826b1e9b1d1442087909e97027c050806d00d603941b683031e213d2608e84c69e8f14e41cd4f4580f21cb63a3872d0f860e6a7a1c5390b353d063a48f3f903e1ffa79ec54107351e1e39887869e7716241e8418f8736063c79cc7c70ef720243bd4f37892618aa3c1c8410f053cd624b83d09e333c6403c4f3383b23cc6016804a9e5f160c12582109e5b076c29f818c9e570bfc1c7442b88563ca630587ed1e4f211c41447cb907e1f2a792c1f300d93c8e078816e9e431e0441f87429e3f155c5c54f1d907e1d7a78dc81710121d2a78cc18d0e8e1de641887789e2f128431c869a9e2b10042154f1387de17ca788c66303820b82787c3f301493c360ca81a100393c2e0e4856a98b331642b78b629e1307042b24f078882037423a4c43988615b46234c3f8cb6197461f4bc1869a0d3c5e04f0580820eba781c2e506fd066e0c8819b0039) (ReplayFast.packedGroup 6 0x42ea8e2c5890be141d60bc818c8f4741d43d151c387361f1c3e4877b0e820634001804aa38315fc7ad51bf815242ea8dec5330d22171a79ccf390319459e10f91668f170d543c551bb87ca44328dcd093236f054c04f51b58f820e6a8d9c5290c5546c63e08f46a35f10ec1d54fdd8bf63f728d6c82708dd46ae806836d209546a61f88155201940fe1f5903ea34f0ec442bc3ed00720eb442b83aaa34b00e41c883b11059468e20d90e923431ffc866519f8d2a1454258519d85b6097a8cdd0c31e723cb28ccc5831eb5465e21b8565075d001e05a8179000d465626f87db0ff1464e3e287c90eaa1d048c8d1910199462e016918aa323000402445e5891610dc28c83af0bca13da8c7c4130731463605a914686d71a2c1b586dca317449c8c4d09b21d1461e1f8814f2019461605691838472023a8c0c5570b06174a7f0c0a91fc145fe016912722fb1ce43e59034830307142978180a2f701dc3a5877b044e43ba8bcc519097d45de78e9146a2eb03e407b82e0a1073d2c841502789160f4c28c84c1098a108420f86a52232409a8b9c1431fcd45c686187c90e9a3f5a8b7cf3f22db142423c916b883612aa115c22b20bd45a61f3875ca2cf15fc7a15093813e424c050472d8e5a01f28b2c7591005458e00b80b1035e0ac4065516191b215cc4a5515f84b60974170515d8e861f2c3a58787206a000c797515b806602ac815515982a60554170509386da424a792c021006602ac79250cd8a1243328abc47707a145561f883d0a2a710f42085151827a3c8a8a7c199003945360a184831fcd452e0f0804ea2930b1c0ab51478286120c08251458a3e12fa89ec12b227943e609590f9224d450e12e9014a283160c108513f807600f41705087829a421a89ed0f9227700b4893504da09a05ba89cc51d0db93cd681e8f34a2470e44891513780860b8289ac0b5019944ce2188410a263162479a499181e22642897c1e11e6144b63968076a2571d147eb51298e7a449e07880488e5f1e1c397512587ae08fc0118092a247162484c51219f5241e288fc22700f144761f285570741446e113853f1e8944662c691178b1618aa88ac01300d1444e842862b0b1a0f42888c5330735443e3d28806a21b160c3d2510b87ca4302884cf870bdd441e0e7804aa20b15bc1d25103802e06b2880c74521ff087403c50fd893218aa87dc3d30b7e41f635a86a5210a41f431550f7a1ee41a287cd07f00ed43562c4823321a93cce1138f3321ef41fc03c50f58262106c7d650f387e64032878c41b019943be0bc8f2ca1db0f4c875c6af0b7d3c860bc807d1e423cba874c41b0731439e34885bea1cb1d0c03e50e38e4e1c9433f86e2a1c30dac34586e2a1bf14a42b2503587ca40d286ec3bd0792170a86dcf21042143663bc874700f9435e2c490d58bf2170a869c7650775434629985c2a19f0794025909b073120464088766a19b11e425550cb8f9243263a68076a18314fc86050c78f961efa862c43b01d1430e29f839aa1830e6c2ab87bf0f960e9285fc413019942f63e58738a15b42b485a50bb804608c404550b98812030285bc6d109ed42d605a90b3824e0412858c2e101c7037c071801ca15f193c21150ad8ebe41e2855c179042142a681b87be9e6b0fbc79a50a780720072399c7330fb942962bf87a4a147426c1cd509fa13e0842850c7f90955427e3c487dca11304c403e507988360e7283ac8210ba541461618852a06f11f43ae50358aae0e923e8c5d310421f42815c02103e601a2807c4831f613f8612c80a29f470fac1d547bb8f761a6a7b1c3ed007e02927a5c1ef03ee0b8278ac3ed007e027a783c00304213c0e1f98fe090af00cc7a54847823e4142422c6651e0d21061ee83f8907f0fcc83a483987de40aa418c65d1f4520be10d8f78905b0fa47b1482b8cba3c52334c6570cd110b632e842c8d93196436446cb8cb21b2a363c6590d8d20a62b68c2a856f0a8415b481b869a3c0a406c7d7206d202e1f890788faf0f7481a47bd87de403a3d8c7bd0f611ece41c87d6858720e416140d58f660352399c7b30e651e263d987888efb1ecc3be47698f661da23acc7b30eb11e9642087a4800f2104003477790821dda244c80b09111fc640587f09013211c4144805908e21123d5c8470f55149e40485268fef202442b472b90621caa3e7c8310f9d1d7641f875c8e5320fc39447f5907e206a3edc83f1009182e417860a8fb320b430547d79056182a293c80d0a4d12263fb84888fab1fd424443bb8fb20eea3e9c7d707751e963ea83ba8f471f6c1dd475d8fa60eea161c7a505851d6e3d182c281ab1d7406a472b8eb60352003c72b000d1cce39980068e5f1cbc00347298e52001a7d2c6631f493dce3308f729f07198c7c14b3185e22cc27a9c6631ea5080e3318202875f0e441d743a987220ea2782c3911e091b6e33086da862f0aac18b46e38cc21b8a36ec6610db910461c984108dc3198437040c1855e03022b3c6630acd3c2e3318f0a8ad7198c2b545638cc6158a784c6631e11159633185648ad3198c2b443ab87220eaa298c3950a6106061568180888319942204ff387e6422230ec61d1fe542763868f9c987f195c61f4fb1824a02d47d8807ca1371f0439d509987d60f42842c48f21093e861f48fa08ea720c43a980cc902f14e440b5097877a)) (q (ReplayFast.packedGroup 6 0x17b41b8859126cb13b436f51e783c2479a9b1c50d07f94aa625583df1e7e4aa29b0c7c90e8242028fdc3d523f53ce679c839aa6bf11e48b4535d806602ac91745f387d20fbc2b145ed8be60f242f6535b887213e29acc54707a6108a9abc6770d354d5626892c0a6a7165c34c535183160ada9a7c2f325254d364128668a69718d415b5349824a393a89bc635226d4d1e71482231be54d161b786e0a6871bac9a0c6750d914cfe1b38316a67b201441a533b898e14cc209839ca6731acc26253378cf61b22944c5f925114cd617b8651033e0afa999c53322591cce104820b0e654cc635d85c4a65f05e40c7532d8f861f4a995c87100394ca63218670a64f04e42625325a2560fea991c13926294c860bc8f2ea63f44043f0531d8d7218aa98dc03f00394c560119314a63318ac81e8395241d4c5e011823b011d4c5611d8092a6270bf41c75311825a3c8a987c375069548762c1921ca3cb00b48f28840a61b047c80f83f8a61702bc90b530987fa4c1e3f193058e7a4c0e078804ea59f03c4967530182f209ac3c887970f061f9c10883b707f1175e01f87e70bae208497fc3b90ba14bf621b92aea5f709640549216a0bb417425652f98152024297bc4c708ae131297ac3cd00394bce12c9216a3d347a41fa52f1a2560fe2917c259245d4bbe89583fca5db0024045512ba2561f825f7c6f117dd419600490649047004c2a883ac8fa30f943e892d48f131e2441152eb80720eb285ec5290ac5013685e804ca3cb4794025517d805a45f479852e987aa04d494e52e783da05f40d452b58b064ad2972c5450a8618aa971c667104e15e42ba81cf0a6606aa970c3f1013d175e1f687e70fbe20843ed84e109ba04f421280a5075e09142a985d6a5bf14141ef83faa3fb0f048fe51d18fc21f7c3f187c10f961cf48e8839aa5bb0f841fd502d89360c548165265a4ca3d1a96dc1ad035605fc15e862aa5b30f5c1208090a16711f4859406ba09646ac03552d787a60f3c2d284c6a5ab00b41d252d38e82013a254c3990ffe12a2864c6110845200e25690c910054b4624b843d017e1042967c1d9009d3ebe7d78076905b0e4441652cd8d621702965c38703e20a72964d25100f54b1e245920587a64812962c21125871e2c10a52c181a620aa89bc2e90cd1010602091369f8f01dc7e38840a3f704d48fd52bf80c20c0c95d92bd85b6080295dc06125730c0c07d52b7829e046a95ac6c30ba14ace0a791fea563145c2878ee8a55f122c1f484f6a55b096c1704845908a11aa955c02d0091474e1fb821923a54aa63f283f69f933f2403b509987224262953c52503654a960908076a54700fc1f683aaa543270494fc9bb0ae626aa816d02d02314a7600f808ca5371f841fe5299827a3c3a94bc7470f86430a94ac1cf009d4a4e3198668a52313b4947c3710dc14a361ea813901254a2e16a81c1071e0a4403652898466484a851d0a300914a1e06d80d700394a167e683f6a5072d142ef9258a5031acc261527f823a130a93ec7650fc949ee3a292798fc20fe293bc5f7242549d6070801ca4e715741d75271879e0f1c937c6630cc217d2936c653057d49ae06f801ca4d320144285267899e20aa932cfcd07f148ce91983f8a4c707940ed8d9495bf15c456f4be58ae22f92930c7a91085497e7da8398a4bb0f3c1e3925b8cc619842f55259969230742b98c2aa4af11041d38474a4ab0e4401f882c9fd71b447f544e3827a10942715253826247c4928cf410955493e40c87e10f8243a2926c0390755492e22383aa89931d1c3a287c30fc20e641fb84130a06130e26183c1099149261b6825ea48f122c922c437216d01ae035806d037a45d2921cf3f0961461600f9184a48304e411a8090a47f0c0c0ff523d87ce160c84850b588fa42d291dc7ff095d1da63b48802a4730e643ff84aaa46f15fc10a5235805a0e8a919cfcd073148c60948076a45f0fcc050518587ae4612916c3f3209548ae1d8806f08aa0eaa2e4c827035117062e083c30b9148a62ef922783921592912c497022d488e00e8fe303860b82340c6810d060f42910c35b0d8d487e00480130361487612582129e3714ec78d521b8cf6213a90cc639094e1a6a90bc03f07da028260fc6750d8d306e2ed86e0968f3f4436e4b4598362d2c5a3856d1689306e60f85730ae2306a60fcc250ade307a90acf471eb61f0c1db87e307f1484e2c485c4a42319fc36f520f891648361f783d0a4170f841fc4f138da23c4a904c02d206a1f3c420520786e21b8a88bc411222d481628f91de9eaf008c7ab5203879248067e984f706e21b728ffc48b23b547f61e785c2a3f7124426051f980763d928fbc51b216d47d620f8421223147ce8f88fc7103147c60978076a3df124408c51ed887203a285bc3ef216d445e2e485c30d02445a8f5c331035547a63ae87dea3cf088c3be48198a260fda3bec57f0a76166c83a877d103147963a087e8a3c71b441f791e1891613da8e8d1d107493c660f082211e31477e35784be8f9f1f3c3f151dd8b1217e412c83f31fe644242e151db87e213e278dc59b1e3601e28ecd1d31081475e0169129908244a43f151d587f2474e3f087451fbd47462b78f30a39f146c26251cd803e029c046503f872240fa8e5c7811e79466e0bc919a8f0b1e143bc8f2ca393004403751c7815a) (ReplayFast.packedGroup 6 0xcec261435583060b8c12382b701da032a10ac75d0a661f2c09e8dfd197632fc65e93ff0902377c3d98809029205343d6872b048e0b84a33817d0aa606b41d28219000608541088355109d091e2998cbb197e0b8c1238249074a000c108821927a509262ac856f0eb60ddc1374247848e09243ad472b816600bc07684290e5552569b18dfaa92715fc9ff549181b20b82a47d3a928fe522c6fa548da8021f7aa45c3dd24c952262ab8c22a90b204c420547f80660e44a3f80a7003e3f8c8d354838afe088c855547fa8fe520ca428deea90f2084a2654858a7e500c8d28e20a90751fca428de529063cf2114c539045249941db9060a90b51fc1f68033076246941d685530a725214a018deca90b076c7af547f87da0e44a1e947f076201aa409c81322cd51fea3f8dfd1e8e520e3e187e326c646946fd548186ce097aa3fd3a907da00cc1d891a507560eb471084250aa60f7c28693630fce1f7c41087db28ba377c8a18e27289b160ca26514387da00cc1d883ad0ac20eac21d8391287a00848a1806f03ea3c448439478a8fb005c0d4547b82aa51e612e8f62a8430fb4a1050f1824603c405a90f0a0ef0fc40a7907702353ede08f8fb6a8ef15bc135547584961752a39c0c702dd51c609184aa812b00441ea8135167a0254046546f9e3a4632a36c25d02aa3c3aa35c37d0a1e05c2940c1370a3e4a02a34d369214311e4284812d08364282a33d087012e3dbaa32c51907aa122c09c84c0a8c702ec08d546187aa517e09a8491098d450e07c9175210e450aa2ec1430906137aa2dc48321a646323d5c7ab0eb545b6096916ca8b308ec9e9516f88f204b48b783baa8af124408b54558886131aa29c51f287d514615c93c4a4933c549249216a89f04dc08b544d8496174aa25c137098551260ab810b0039511e09e8f6280d700cc053801f00d551161be8270a73f0f549cf5443a87e130435c9084a88350fc3559084a87f13142618421210950f601980211fc54bde1e383bd25ed50ee12a80a306c60a628a7c1a7229d440e0059102a8730aa415681b0a20f009c8839064a86f4fac08c80bf22314eae01993aaa36f00ec8db54359cfa468c73f5433844233a2a18c47d025212b2a17c53f1c5d50b629f8e82a857053c833d0671e1d50a61c883b310d5509e1e083cf0b89509601e9092a847095405154218cc6199401f83aea5af0f4c2e092d70b8d507e20d92389f573eac03e541d80be01c2a0dd0e90ebe42d2a0cc3e107be3bdaa0bc3e107ba36c26e5c5050a22372aa0ac3dd07be36b2a09c2370d7617029bfd37f21d1504627684f308dd49ae29f81791e71215e33183ae80bf02ac90b82551e2a0fb49ae803303ee215c02f83ad075618740728f1090af07dc055921704aa094478a83ed07224d740198fe310ae4f1c1d786630aa249aaa07c237266145060bc9140a2270f4c889540d825e4332a05c3d30b7e0f3c25f53a5877a4e9291ac3e5246950261ee91d1805a4742a03c551035a07c478854058bfa0fc412c85892051500e9ce9362a8030f7c9ffc4830eb94ff60d5921f051e4fee13d80a0a2d311e42c19168a7f303c4893800101954fde0f893d2a7eb456c07c93eea7e70f841ee8ed0a7e311f423c8e50a7df0fc401980ab2371041e2418143020d3f6e7ed84aca7db0aa41558348a7d70abc15581189df3143477c53e9813e052484953e78a160fda9f2c3f1029e027c13980a4a1b3089c86c8f2ca1fb126c87e4fa987363ea487f53e387324f867e683fca7bf0f049eec3cf0b8d4f6e219862aa7b3003c00d81a8a7af0fc405253d5823a0d2a9e9c2b903554f461de83c90b8d4f3e28b92eea79b183c30f854ca7974f1c1d753c9883e131a9e3c66501ca0b829e2c343021a0d2a9e1c6b124214f0629f9396a77f0a5c14c82fd03fd4ef67b28294a7770494081509187ce4242935c0331e96017c93553b9a73a21029dbd20b276b1f843a291f0a7670e6c9d8cfcd25bd4ebe895920aa75b14cc34885c0a75702ac05052b587ce4ad2915c3dd10313c6e01c922a845b08b478d4f21843a3c828cbc3e9232d17961f485e4a6a318dc9a853a9843e47029c1c3d727054d2e174934aa5cf0084973534386a64d0a99bc359266d49ce1f59272a4830f54920521b86b2486a899c49322653f861f98fe0a74f0fc40aa836f01494c8e1ea9322a4db0be493653a5879217129d1ca5b14461bd452e53a1a73a0fe2998c3d326614e7e2489098a73b3f341cd539b85ea0e3a9ccc6bb27094e5e1cd8fcd24154e5623c84de9f4f3e9c27053938ca2151a7cdcf9b0bd54e463df839aa71f1d0c8f8538da24247c29c5c0f101954e261ee92d4a70f0f4c35d938502ae45e62459178a70b124409b84c6a50b0f8494290c2a34704b48d153838482023a9c0c50908f2494a9bfcfa921114df68ba806ea6f71f0440e53798aae3d7a9bbc557149d49f69b1927d23194dd63f08818a3d315fc8f45373878e027a9b8d0a50fc112ce25983d0a6df04ac8964f1982f214fc78c536d843a3d3a9b5c73710861a6a812c3932049463608f918c94fb032453e4fd387220fb42458519086e0f447e984f7097e17940aa8f72a32308fc2e35135815248ba7edc3b507ed1d66289841b01e204b47ed87410eb246423c9c11f22691de6125907504d61de43c9536988f20f8c3ae53678bde))) (q (q (ReplayFast.packedGroup 6 0xcca509467a2ea01a2a24c2db05aa05f4a2451cba396520a7e6c7371f99466e19c81ae80d74ea40598e1300d6070e740819d8436466a035d467033a007c0538d3900660fc48c391a929424034825806b1ca601a47e6813d08ca114c22f81c3283652747715467803e029c69c803307e63fcc8d58fcd29420676774818da3464c8c77140b3a8fe02cc0ce818ca73b04f4a0d519d85ae46729b4c5411e71173605d801c82e70df428b81728b430aa415681ae833b4ea4a338a4b0b9a292c0ce854b0a7216849ce949a8b4303dc00f80a707aa4a7404781350432523c2d083c707e61a4430088151839067652594a301ee007c05383d5253a023c09a8219291e0f1c1f986010a7216843488815208e067460e481588ca117c25f45a1902a1682525c3dd07be3a722e6d3a928ce292c2e6949b0fc21f7c3e08f3d1cd2398c733857f26d1292e52594a39ffe526e1fa9363292f144c7574a4b8a7200cc053801f00d20f54047819d03360fcc3008a4a833700cc053801f00d20f54047819d253a04d4806948f01be21cc0cd5467814e0fc48d4904b293603e4a4b94a3037a519c0fd549787c20f747508cfb292d528ea4d904708d211941f8900d027a412c8d491870b9a528c668941b1a05528e122917504b6072430094a30a26311c5ab85711891528e74d8eb30afe527e2ab85d326f63d1aa4ec01f07aa122c94e84bf09ee0cf47b9867f035e1aac2a390250a560f42a4dc01f014e00cc034926507ba33eca508e63044641222e6c0a70b99525e7f99174a91f46ac0ab900ca8cf007c053803328ce52829bbc51308364f8a7ffd1b10fc10636059947f0319390690593631dfd293e1f083dd1db517361ea8139253906362e687c30fc6063480683f1149d06362e687c30fc60634527d36310823b520c6c13d0b9a1f1c52781cf230e1dec00f80a71ffe342c72094a11cd614fc0bc818d0432023c1ea941b1d613ffe1f8904b039e091400f87c30fc61f1c3cb83f904d63f541ee8219251a3b3a527c3f1209646a400f80a70066411c527825b0c025272527c0691f9a45d4a4b8d0a8b9b1734053801f201a0ef404782190066027412290f30c020f6c52781cf04063ffc74f93771d793ffe1fc8fff04d5293e300949e8b9b04f4053948f1a46430c73b949b1db618041f0920b0fbe1f6ca4f81ed040607d452790871c9652842e68ed4a943029c1f891a9236e1cdaa4fc0a7003e527aa4dcd23003e029c01983f31fe646ac8ba806903ea1cdc84381531c963b541ef93630fc24c8c3b0949aa91f523c30083dd003e029c1fc8a2b0fc21d84a4e949f0406293ca50854b14963fd62ab8ff4a94300cc00f80a710ee3f8c0fa81ed210e52822e6d3ff0a1a120c2e684e0a943155c730918d1dfd527e515803300d227842348a530ae60e6aa4ec033003e029c43b8fe307e246a48db904b293a152c525949f037a07ec182820314a615b4527549f8a96292c03489e108d215cc529549d8e6e01a47e689e108d20724a4cca530ae2293aa47c01f014e00cc1f98ff32356523c68590c31cd63f3439b815302923adc93e8e408fcb1f949b1548fa45a09141f991ab014e3fcc00f8033291e5264a4b81cf03f60b2c0ab88410fce1e5c13582190266022aa4cc3f3293248b412291ab014e3fcc00f80331f9a07d4033949d210e0aa47f1886510b2031c1cc549d839e0f7442087e70f2e09ac10c808f07aa52749278e58a93b21043f0876107ba526e927918d1de9523e916824507e646ac0538ff3006646dca475499803e029c019806b10d63f8aa47c01f291e525c0e7835507ba21043f3879704d60864946924f1d11525e03491751fc633d40ed885ea91f007c7e6873728cf3f9498b4fcd80d245d415482ad0c2a189c2a381ae816751fca478e0901660d546f74f2982e60df49408e28988700bc79443559082091e7e690c28167523c6fe80b31c4e482c3f3882128fe38241ee82158aae513206ac2d502ad02cea47821504ba096c12283f31bfa51fc7048cbb197e00cc42087e10ec20d5406a85850b0e091c71088410fce1e5c3ad850d0fd21dd43ef87cb0fc21f041ee839901660e6c20e8417028e2024124475b86f6078c137424984921d6c01883a4828f0ddc0a38171018a05ca123ce0907e621043f387f70fc21f041ee924f1886122c70d40d59bfa21043ef87cb0fce1fdc3cb87e10f821e0c3f4824507ba32ec65f8cbd0f4a11dca338e2127fe120423f8ddf07320e6c20e853522ea202405980d50e6e091c17040d5817603a408d842506160e8c0018216816702cc01780ed028a10a406a546788ee310e6fe924f0736386c29987bd0a32181c71484fd06fa145c35f85e918861bea1aac021197a00cc04b917500d207d439b908702a6377c8c68e20842b00cc787948f28fe38241ee88410fc21f7c3b087c10fb60d5410a473783ea07b417043558af60ee409e83f3249e0e6470d84131f6e377c0a78e210a1a138435f85f12502181a10ad48f28fe382442087df00663c3c1ee8cbd042a07d40f690871bbe4ffc8ac8e20842b523ca3f8e090066008442087e70f2e1f843e087830ea21f8c3ef8f0f07e602841ee924f07320e6c70d8413083a105c29a85330f9637f465d8cbf197a1d7410a8e210a32054c0aa814f1bbe02d408f84870e6e20243cc835505c205f40d681af0672) (ReplayFast.packedGroup 6 0x10ae2f28739167e3b8a20cc419082a10aa59fc0f121d2106c0969192901f43a459f90f08e731464078880f1dde4c8c74081d9009e1cec39c87510f963434729814f23fe109421b92351d8d203e28c83d51a7a34e440791270e761d446868e53029e04d48fd8b3d0842107c00c8f349a1b03c408f80b5019a104ca32480f804e00b46868ec68bcb17943e384ff1b72459c6ce45e59e8e36e22cec7710f29066e059806b03361f243a08df71b2e35ba27dc3650dc1066e0598f471c2502ce03580b30336179427d859d101e0f847e191e71cd93f0e1f093231ec23aca244c4890fb116766d283e10afa3fbc6d093630fbe4ffc6be93630fc21f047e1859d2346367a2cecf3d1b16008c1ea8491026a024c1cc82190b393fbe7358d9f07c215f42458fef2646362a7f7c3d51e7a15043e387c309fe1f8c2cc83f50d22140c9934e6b87c2493a27dc19b0bca39ac27d8fef24ca0f7c8f38e68a36307849814fef8336179427d932324ca0f7c7578f61a362211e3f08fd4901f49942f2475fa6c63aba27dce6b0bca066c27d875f007e343429c839b0f861f8c407803f07e610dc1d785531fdd203e7ea8e668ebf1d7c93283dd1cc63a6c79e87c30fc63f523afc847101e1ef409e814f24ca0f747318e391e7a1d7c81046ab8d421aac98c48478a2e0ff43f094090f823cf4731480f9cde3a8c2a0802d01e2428a27dce6b0bca066c7b0803f07e610dc68683af0aa649948d887e1101e0edc3ac8f470a720ff43e385750a06145c27f86671d6a166436890b70d2213ec24b8721027a38f41ba88469ec339ac2f2819b1ec1490e3df8f469ec34c8c93283dd0eb23a6a735c5e503363d847358d8b0a82490ca018da0a487362c79e87c30fc600fc6868fd51b3d39ae9218da107be39aa921c03f1a1a48b69bb8d9e9ec3066c7b085e4a39f43a420d812d24861f127b0d48b1b351676209859d098d39ae991924f1b3d17960cd8f611d7a17949e08e6a9fff050c24184e08bcb17946d14f618336368c2f28e6b07e6368c8eb8e9f007e14fca0193171d6d339e25f84470e39179699187591d6108ee2b083ae84530f7c932419b833608eca1085e504523d848eb8ce69ec3066c11d932328421d648eb8d1c8bcb475c692423b833608ec2f291cf045248b401f83ed1ffe4d8c7ea8f611d0d48b60cd823b0bca473c114922d10823f54739522d833608ec2f28fff239f473c9b1922d1faa3bd2916d1cf245a00fc1f69245262f10dc1d792638aa63fc2922cfd51d1148b67ea88411d9d473e3f087c121861d6474445e58336473c2f24f6183ca3d842a98f28a39f03c49b08f468bcb08ec0cd83d51e0e482c9b191cf007e067474a85e51d1d473e78380f1239e1cec3e0839908264d8c8eb94651da9473e955804f03b239da6a5c17f0a6108ee9d4823a8bcb0e442f2423b833608ec9918f0724163f5477d423b83364c8c1f98f071faa4d8c42083fd1a963b3c77a85030a2e00fc21b947b1dfa42dc1d792730da2125c24984950ac213ec18b862b02a60b8415d823b0d460e241a14207840e09ba894c6ab097d3c1e3f1873d1b2f03c484048138916473a0cdc19b1e0e08a4409936324160fe41fe8fd51b26365c1ee85030a2e36442458d8d248a3662783cf071b9a4f046ca4f0787e63c1c9b18dc71b2a498c1aa853f1ebe36bc2a99049807e3ca621b83ae9e0f091c6ca419b83363c1c1fc821f20913c1e409819a9a1b0e446864ce38daa1a3a0cdc19b1b9a338c905419b833600fc67193631b8e0e447ea8dc11a1b0f542f2c5e5241d342600b81b099c71f843e0932321d237020cdcdaf07ba4c8c9278dc0816701ac059942118d6475c65240b3833602cc6718cd31bfd338e0cd80b3291637d47ff936307fa3f546fd85030a2e37e424592451c011b1636281b299a70f84932419ba75202ce03580af016635d46f78dfd03b247947049217048a20bc98040b380d635d405780b31c4e0f8490587e71042389c6fe824b289a155c0f286011c12278450181bd249102ce6fe806b1aea02bc1f980b30012028404f8245033502ce0358d75015e0fcc6fe80b3048a09747f983f3197a066c78a809f1c12004c01d884123ca0b843f081cf05721f0488881ae833704f43ac80f11c36066c6ef814f1c4214349b193e30fd2104c3ba8f2883371d6470d819b26c60ff471085030916334a0cdc11f01e21f8c3f4819b0e7a1dd4027826902d9334e1fe88410a2e38249228e2883371f843f187610f061cf47db912707723c1a059c0a1242e009c8948e0880d701ac0598d01275234f2059c06b2842198433280b3014e007c0cd8d0d19fa0f746698d110afa48b46718f3d0a821f0c83087e304324d8c1fa808f1a12140c1de83c109ed48b616e82d904be029c82583bd262d334e686801f014e48b48798245027a334c8e58ce299a74c8c11d8d05011604cca0d8cd283374ea4a108d2507ba066c1aa8cf683374c8c9278d4c816701ac6608c9d28425214652406b816601ac6fb8ea903363aaca4d8ea70afa007c053853928fe523aa4dc19b07e2403409e80a7003e461c71d8eab0afa14e4a3f941b1d4951fe1ea808f043241820cdd22d048a066c8e58e64833743cc1f9947f1d4e526c06c91a31d4a14e40cd549b9d4e0fcc8d590f3014e055c974948fa3463a92a3fc3f32356029c7f9801f19fe)) (q (ReplayFast.packedGroup 6 0xaa415681a8a65b0fc40a7809ea64f095c1705319a1ea39f298bc387052539761548e5ca60b4564981c03f03d6158484a52b38a3a42da083c12b01e23f5c89687470a661cf482b804f020e4fe2958c84d0d914ab61c58294a5330e2c14c5283892e14747d0528181b203ea93dc6bf20e61bbc3788a42a48f1e048a051e38c5e4daa8bec2ab0685457611793f6a24344848444cdd99b63374170479f8f3e0d028a3c22f0529450e209811d1f5942a685490e8a20b15f42cc46958d2a1662872c6610bd941ee37b8598a0e30c9408c505fa1ea3b9a7a2c5331e89416e32f86610e49408e23b932ca02b01044165007a6fe3b927d7d0fd02353e7e1c890990be2483c247905a9e7312fc781c4211f3d3af6090814328d53ade34a90709d6312fc26284131d3f04747d54527892204dc262417b82f6149a721d4211a39390609080729a770f848ea4d37824a464c872475b8d66512a0b9c4972855041e0e782b1035501ae0b981071d5201ac1128173020e3aa482f806a820f01ac0b98107045636e40f290ff260a1d1a33ec1e522f9160683d90fe88e3421c7b1410780d6041c1d891a502e611c41158ee91dde0f9c1f68033075a154c7eb94870e9515e60908faf0af111c6035822b00d6041c0b9847122363a02238d1a51dd2508403a914321fe394ca378742884f3c747db437786fa05d2124c39502fe0072108cd351a6645d2083c06b0456041a107c58109021d72083c173020e01ac7638eef043a457403c410782e63b1c23883f300d605cc03a90ff043a1d2c3a187470f2e1e1c3e587c3073614f429a820f020e4052107cd3b1a6e09141f1875b04da09ac1bb856f07420e94214842700060924108820f0cfa20222bcc121228d041e035817321fe1d1c3e1839b0e861f2c78e874b0f2e08741f185791ca604848a38107000244141354579829205342bc41079e3a04849ff820d020d15e6035817321fe087492f84130e921dc4265815723463b8c720837d0af1390692f8413027a132c09591a302e23b8c9588579a5023bc2238c1731d8e390c035817322363a0487f87470f860e6c29a853d043a497c209874b0e621e5c3a180211dd20fcc69e8d3900ea3a7c72083b508e203e407b937f1dc614642458579202a20e49564579827a053c7d88e5288e300cc03781cf0af209ac333824508ea11c427590149d3f14cc01083f31a7a34e401985530ade09c4135837d048a3bc480a851d0da2054c0aa85f50e6e0f3c5a2806f08aa42da721c1731dd201ac69e8d3922363a0487f87470f860e641cd853d0a6a3ac410e853321fe1d1c82b87431e3a1d2c3cb80211dd20fcc763803300ea390c72083b51d3e054c8db843901d2405403280b1017604ac1228e53020a458c0af826c9d3f0fcc69e8d3900663a7c80a809f048a097412d806504da0b841ba837d05720c243378ef09d6300841f9803300c603dc7f9809f02aa3f3274fc13d029e40847294e439a7a34e401985530ade09c4135837506fa091477890150142054c0aa80651ede0b8415c866f00c60c22720c7cb1dd234ec69b83a1074a1094200802f10561fb44048e410b0e1d72720c47b090e3b8c72985192565122615c8308816f02dc05a8488902f089490a417380d639040b98075015e3ac474f927b1e2a3adc1f083df1d72053c7218121102d3ade0358e4102e64994758ce9f275e3af274fce9f211a44ac1fe93631faa140c28b8eb71d62491c75f4e9fa11a368c8eb8e9e82e701ac11581729cbb0bd4170417380d639040b98e5d00ea02bc90b8245043a01e43a287e124163d3c6e64e5d80d601d40578601076628aa4d1c13d204105ce720806b00ea02bc72e8f15242e04f412289a301d6087403c87490e8a1dc43f083f907be3d3c1fe85031b8e05cc7ea84371b9e478c6e049a3843a485c12280790e961d1c3a287970f861f84136826b07360ff42b7816b134a177c4d14e5d80d601d40578ff3076639744cd8f6713b247fc8114e5d843a01e43a587450f2e1f8442083fd1b5e05ac8034e4b8a7e3ce2720c06b1c9639048d2908d246a3ada720c06b045639740358e4b234a44ac7204e5d9c9601ac8d28e5d1e0648d61ef92f09e07446c7474e5d80d6392ca1080750042450c10e83b100660fb41d68f030aa6469403c925f0e961d0c3a3874508261cc478e87c30fc20e6c1fc83fd0a660f7c2818e5d024248d40e780610af2199c23a523587620fb40198f1b25064a6480f4e4b80d6392c8469234a4f7522c6698ea0a46b3a7c8ffc3dd25e1392e035822b1c96293c922806a9c9701ac91a91ff1c964c7c1f993631daa053c24b901920123b72924c21d13dd491693d90fea46b01ac8ff90ff0e8a1f849b192351da947fe8ff806aa46b47fc10e90ff0e8a1f841fc83fd1faa0ed428b8ecf1dba1ef409e8fb0a3ff4c7c42050ad88fa42b28fdd217039249228c9c3e727fd1da683087692169459e87487ff20c1427e09e8f14a0c311f420d9470a09f09148e54fef844641820cdc3df03353f0e1f08dc89e6b45a43ef47cda14a1f322f2c24b0b0605e484f442b8f4a20720cdd37125bd06363808f728167197c239406b80d602cc0cd85e5031a3aa421591e71cc910ae0c685e52646070e59f8ea4831b10ac9d48ee9031a070a6cbc143209e4632215d3a9085534362be83e50eb91ce62be83e50f49) (q (ReplayFast.packedGroup 6 0x374c6f88ded1e93160ca2d4aad879200cc0558aad04aa02741b18369046e1aeca428293266a0d0a556c3c9155a08dc35d940f290a09fc29993cd062e0d0c158932e955b4d740f7918507e2358c1e483db015608dc55694850a660e6c3df87c31e3a1f8c72c918d1c2139661fa93630a2e38926b1cde11bba37646b0c50d250934f68a08de0986b17142e0858b0a99293e0978e58947f0f9481b4a2986964f1409d479fa6f6424225acd611ac60b821ddc66508dd084625a85c683df0eec8ad821103de0954128908d26ba1e7c9d78d391a7a45d23cfcd611ac645d21ddc21103de0914514908d26ba0ec41dd948f149e4bc21ddd37f00f21d1c3a287c30fc2430c9058e94842307bc12a8251145202ac9ae821104320eec8ad802103e64d843cf931707621194234931d08be45d451f8d311a8234646a2841b0aae145461a4a3f947e144c28b8d52947f276c5218571147d1e7e1dd80ab03de456c12a937314511d96299936e8777084401980ab07761d94a3f94d107e2027c09e814f2836401a3b2c3bb03de09449ae8a29076215a4108821904aa01d401980ab0eca0fc48db809f029e04ec095912d137a14cc2b789ab03ee09ec13b86170b820c5c3cf47658eca17f41c5949a8ecb203477c9324877728a41d8821103de0954055935d1e9250cca5983bb07e246dc2458519298a3fdc7a543bb901a501c8b187630eca1f0c1cd942d285e160c24183baa9671aec1e994d69e931aec51483b1042208640f7825526ba3d2413d93b5298a1f8440683f8a76b1d143e0807707360e6408e94b29e931aec1e99413284e528c29984571e9244b2803c2211c5d08465148075006602ac803915b004207cc119936104220fc404f814f27ea11947fb848b298d084680381f3046600849b081ef22b609541288a29015611948ba9373262e533c1085007806602ac80383f1013e053c11b93b52991401e0f7825504a20914514803301564d7411b83b1101a4754a699007025601f43a58787228250d2a69c80d23aa0f4c35d94d5013e534ca6bd38508ae5332a69d4d302ad53567a293d0a9a70b2ca6954cf9df227d2a64c075298f04ac09d89aca98b00cc05583f1013e46dc98b935d07a6122c9b98519270e01a4222800f09ee0f442c686dca9371ac4a5493cd0dc61c8c231871ea6e71aec1e9803301ee117c40a938726e54ed61e9848b0d76146475847818f02430a98bc23729894bde28f86af0e4507be055921703de4bdc98b81f3291e47fca4d522ba76a48aa98bd2f703de0864055935d299d4bde0f78033015602841f88a29262e07cc97b5407844239fa98bc1ef043202ac01980a107e20f1404e921714524d74149836325ee456c010943d01b20bfc22f9299270e425417094d9042308448d18d30a5ef08641e494d929a2521435d853325ee0e6c09b87bf1e3a458e1108e2f231a39fa0f7c0ab006602841e283db211a07bc8ad802103e603ac98b812b00fa1d1c82b87c3073614cc8b1801d02fa531c8ea8d3ca62f00cc05581ef014207cc1e483bd04660a4c7a291eb0b8d4a6685e9406955b08dc2fe929883df02ac01980a107e20f6c04e935d155a07dc0f794d4955b00cc05580a107b6532498b80ab006602841ed94c907920ef4a6b8297052617f47a285c7066e3e040958a93155a15cc55854d7815600cc05083db046e532298bc237262d532e1b180d902ad532684694caa777174426a911c9feb02d49dd4a299fea28a413d80ab145528a67fa825504a202ac9ae807113b24c74514856f26dd4c76331931ca98b17f49fb5247a48e430a9bfceef1d02491ca644ff5815600cc05083f1079202747928ff5298a4dfca6b94d987b64bc2a6bc21929a25214a0786bb279a4cd41468343278a0da418b54d5a3aa534e095807d0e8e1f0c1cd942d0b06430c6758ce91cfe421c69b942ea98b3fd401980ab01420fc41e383bd013a3c94038806d01b2002c9bf8219052e0a4c2fe836302ae5314a6694d11df22892a68c2212869533635d8526a6ff3fd4055803301420fc41e383db242e3c949ae812b23aa01f43a387c30732104c1cd874b10424dfca1690c31cfa39c473f92050aae4ad47424ff5806602ac05083db242e3c94846935d0a96533410194cb2936289c7fa8a28a99b3c9401980ab211a4d74a668219299f0a5c149838b0bfd533605083db299704ac03e87470f864754a64d0c31d01531e055803301420fc4095807d0e8a1f84a6383db013a03e49ae908723aa3bbc7748e530b0634daa63cd5726c634e298ec61d22e91aa6354931ca9370894a4d548f844a523aa62c52108b604dc9c2831f02313be62898ef89eff145477046178c2e3dfaa61c12f19d953066158c230ae22d22a5fd0f51b6952f620f8410a0e306ac8819070a977122c7d054b983e207ac17054b7863a046aa5ac39b073252ce299841325ad52c61ee83f6a95f488c0e382e0a9470f4c2e0942729461312a56c23728e1372e6e58dbf0a163712a55c14b05c152a611b92cca94f4c9c2f754a5879e131aa51c11d266539660908e58a22f47f488b54a18a66500aa4ec2211c61526e1108e76a7c34f841cd54318a2a50c2a47c2211d01521635d83d30b8d51fe1108e7ca8e31aec96b546586ca17c2a15c25104aa45d2993c253264d0ca609b811906524e129fbc38b05394ea618b8342a6c3) (ReplayFast.packedGroup 6 0x2ac05083bd0f0308d404741f783de4d740fb8e1526ba07bc0fb805f1c4e3cf43e187e326c6388c1f8904f275507de02f81ef03ee0fc49d582452782472c70941f780be07bc0fb81df1c2507de02f81ef03be358471041df8a8215f47f741d58b06464a0c7cc91191e0b8202fc05f230a07bc0ef818f03e607dc64c8c9527dd063e01980ab03aa027c0ef814f00be04f48c281ef031e19943308c9919223c948ad941b08ca478465a418f815607bc0ea93ab04a2095402f9185031e08645cb8033013e077c0a7813d27ea45d46e98071283653146f541df80be07549d58255006602ac04f918503de077c0f981f7193232549f4878083bf017c0c78219230a07bc5cb879f00be07549d5825504a246140f7935d1be233240ef479f806602ac0ea809f230a4eac12a805f0f0205240f7818f04322e5c09e8251048a1e7c5d38de9195a077a5d3d35d206e39643f387df10421f6c623917522b642ac5d34c47997248f4666479fa30a2e5c9d58251015617f414e8f650cc6197c65694210f3e53025cbcc95155b00849b0479f994a326465c855722b614342328c468f0307bc9ae815701b2456c6f88de91bda374c81b8f4880bf02ac0ea93ab04aa46140f7935d0f0246dc3cf81f700be201c29f8aad039e4de2556ccc9198a3d2a403cca519424fba3cfc0330156075404f8781029e46dc09e918503de1e7c6568ca91bb2506c8498e0f070e2ab23cfc0330156075404f8781029e04f49d5918503de4d74403827f0f3e3784a0d8aad1c391e7e0ea93ab100e09fc0f78781048a461455691a50f3d2ab601980ab03aa027c3c091b703064eac12a8251031e086428c848b1fee531435d938700e249b48be91748f3f0f8486187c70f8620843f183f523021e7a403c1d501561e048db818f043246140f7803326ba0a749e08cc9198a0e1c849479f8a2638123c0c78103aa4eac122918503de4d74403879f1c29201e403878103aa4eac13d827703ee060c12a818f043246140f78033015632b46548d3c900f1e048c281ef26ba38540ea93ab100e1e0412281ef0f3f46147088e172186160c3cf4781830607549d58255031e08648c281ef006602ac9ae8b9703ee09dc13d8aad0f0233246628d3da7d234f23c0d35d03de46140ea93ab172e2ab413d827703ee095412880330156027c0c78d630292185c90392f70f01358e0c182191a7b52a43589335279a4ea25cbd18503de4d744038aada06e401a403c0ab262d09363b0880709c107568c281ef03aa07cc55681d5039e07bc8c283ed26ba093470a8e03056b14fc9bc424d83de46141f883db031e08649ae824d21ba4e945cb8533056a0e6c35787c30fc63962126c1ef230a0fc41ed916283ab358c69e825504a207bc8c281d5195a32a46f481dfa2ea456a0eacd63236a358c69e825504a207bc8c283ed07e2063c10c81d5049a456c0109361218107566b181df03a9358e69e825504a207bc8c283f107b602ac9ae90951c2a32b46548e111c9645d4861858300e21efc9ff94b31ac542560f7918507e20f6c05590c30f861f8c98b8e58972f07bc0c7821907e246149d2878107e21abc5cb4d3d83de46141f683f1031e086401980ab26ba027414b813d0bfa34f48da90951bd2077c72551b583de46141f8935d1be2077c15a509583de46141f683db07e24d7401980ab013a04f40c78219052e17f472c87df0fb61f9c41082931a7a0d8c5d3915b00424d840ef80d925324254860d175194a32d465c858328d12e9e6f38ded1be6155c28686c3174d34f61ed8b971c2a380c7088e172186155c361850f0f8e1efc41087db174f17441dc84e0972f0f6c8034aad83aa37a20c7d18503de4d740c78aad1e4a456c01081f304664d841d8846508d2117c5cb83f127ea4eac6528cad19923fdc12285570b060f743d1c4770f452e5e15a8e4b174e144c20d8b96974f386428692dd16322e9c3f0857323692ab60f79185031e00cc0558aad1bd237ac126851307e2459c04f814f1ba52ab60c7918503de00cc055935d155a4eac04f8245027a43040a792471c3a43a4a0d87c70f0e34f2860d24705692ab60f79185031e0fc45568e4b9c22468c7074aada6ba07bc8c2818f07e20ad43c0cd611c32144c94242b59c3a468c711424d9bd6468c6f6418f8156063c792915b03be4eac12a937283bf3c948ad83d3078e1aec40a418f8f0212448c281ef006602ac9ae818f1be237a42c181d52756027c122814f1bda143496e87e10fce1f0441083992122104c9028df283ab46149ae81ef1be20f842c183ed07e2379c6f6850d0aae4b743f087e70fbe46ec41087cb2775063e3c081ef01564d740c793ab048a094412a918502f22ab49238cc9198a45d4a598070831f46140f7935d07b60fb41f8818f07e207bc725418f82f2329c70a8cab1c0638442c190c1218614fc935855703aa00bc3e387bf031e077c0bd8787041e1d7415a914108fe09340d94e4ba30a0f6c72591638bfa401e1238e589c970f24a074aad839e392a3c0d18503de02ac9ae8aad2756094412a87811ba637c46f48c99192a0f842c1917528b637b48db8f4b298a01c23c0d3ab006602ac04f813d048a46140f7935d200e1e02855c0ab0762507281bc3e107be388a803d0c30f8e1efc3c38f1d21560ee47db47818f0234f2556d18503de4d741ed83f1155a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6463a4f2584823f625ebcd0d1a06144c30a82ad0c520aa41578c9b015e00cc9158cfb072250f400e8ce100b2108c20d938d17ae06245a84d0d9a1a341c2868f2502723f34668811f1e953f3624893ea9e97341c16782d319a2055c0a18a8e9e9304e435d824127d93c966868d07193601ac1e994cd229a3342686c48b1a1a326c03583d30d7612fc71ad1430989343624586270c2a04e499183d5098a4fac67086b30d7633446898d0b0a9e047c28b854115a532ae01f83ed284207ac0f8915904f1329e1398f6298e705bc09e8c6f9e2a0a047b14c6b8a26143470c4ba7a8aa1312475c52d0ac91336328862a88ff0dc47b1417b99a601345d3805f11d615f48468f470a7246643e387bf0f8a1f243e1821909fe1d543b88741220a332424f86911e3a20846558ca7007e0fb46358e1107ce133408e820f0fa611fc0bd8553075a0ebc2258445098505ee39888210aea4ad40bd91e298d700fc1f68437091614647d083af09ee04f40a785530d7e376481085d0899b0f9c8c68dd9026e1f4c07893f9099a0ac498744cd82da13340ba4c69886631a25d3d08d1c0513562818c2683bf0f1c263404d83be013490493c100be31cc63784d52415174e2c68316871b0e3439341df8ba602a47ab83d51eba013402f920903be39ac6e041df87ca4992026cba703be34345d380f1009a31ac73e4d0d972e174a0efc05f03be363a5d3c5d30152017c7ae91bf1eae0f545d38db91dc631ae8748beda18e33d25d3cba71b6a43a43df8d0d026611f46c045d380be174c5f6917f1add31a605f94bc97db174c71a839f00be45fc0958557076642346dc94bf266608cc612805f0b962fb46de4c6589fa110c2804c43829e029233cc3c90a3210c490045d387ca0e7c02f91ff076648246328c690aae19e46ba857d0a723d1c7af87c70f7e1f0c27f88210e621f2c3f191050ba2174c2ba903526c61b9c1ad86750d9206dc178802f20a119e602f8e6b1ae2155c6348c65073e172c26a92dd0a2e31ac6bc90bd0bfa308a26ac5830aae0f943f087e70fbe1f048dd88210f960e641cd84030ba240d488e841d0a6a19e426a8c4298d7319c63585171dfe35e26a6c3f12371309e24b814f23b530962fe8d4c97db08cc35d948528264f442c593fd0ac6209c6128c27168a1bd41468bec9dff17f46b14e598d764ed2725c7e10fc61d143e0873d00ee0e6406292aa9c6b017c71a8e4b1b1e44f46f44e4b80be38dc8bf8d689c6f0f949784e35a782077a6b1c51f0d5e0f4ca0591f50b7d35861e994cc9ab71aec8bc4d4d8d5e170267ac02d206909e60528279013d09360a1918d09060932660d17922661aa210bc143201d077e0ef8217198120561eb9182842f085c05483e500be36e41eb82390b06023c00492411b6a51a46db83f1265a027c6c0813d1029332659f8e0e9983085c02f91711add326623e81231d6d2e9e0169035218e3d1a10bc02d2215077e2be805f03be363c078908d1bd202a45d394351cfa0fc4096841b101e43a471787c70f8a125c83b814f0f0e1d5418580a3019a09140028216974f42346f48b9781524902479d09b224d23ae8468d6e809b00b40f0804d2069205623e90d32169201e88c94848f3f41040b745939c824d8a0fbc52b0b26183c2a441ef8a2e0fea055c8eb031223ca02fc0ab102a1e7c0f7935d1c2a1e7c9ae81ef00be389c7a387c30fc6331466480ab26c64fd471140aba6ba02ac0fb879f03de37c402f8e952382007c10c808b011e0ef41ea8133201a3a2c9ce8e368f3f07dc02f80ab0f3e007c40388151d022e5c71791990432023c1de83d5201a4e7473e4b97a30e4ba4a1a480799a6201a40ac01f006602ac7ab8f2522b60ef41e08fe5172e02ac7ab83bd22b6403406c91ab238e04cc0ab48078f3e007c0fb805f006602ac4038f571e4a456c1de83c107aa3f94806904b2356094440a8b97a7ea11947fb481581b23f346a691a31ab5201e1f0801f00be00cc0558cf719ea160c4038e8f07e246dc8d48efe900f468ca2d8e8925d238d23cfc1f703de02ac3cf88071bd232b46548f2522b614e41cd87c709fe4414348942b006602841de83c707e2205472548079ac6095412882450f3e35840fb81ef006602ac5cb83f1236e2e9c403915b00d2326464a8f4a900f0f842be81ef01f2527c4034b97972e07cc6604b9780d23d1c8cc87c304321f8c5cb9363197245d26b1c0330f3e02ac05083f1242e07dc0f783e11e8e14e48cc87c70f86086439887e31cb20e2c14981cf03e615dc2ab8de69ac30f842be81f703de00846b08245045237b48d2949f1bcd35860f78033015602841f88cc1845237b23cfc05f03ee07bc7098def197a33048ad942b0042456c79283e100be07bc6608cbd006602ac050809d078a0fc471091a308ca117c07c85831c36425ca2d9449210e377a2cdc5411e7a1f1c27f857f0446166a0fbc79f03ee358c6b04effa1064fba6b1c79f03ee007c05583bd011e34f610c91c08f3f1e7c0fb801f00be00cc055935d1dde430c3e28f3f046a023c1ea8efb0a2645b48308eff265a39823cfc1f70f3e34f46b0d04f209534f60fb801f01560ef4047821923311e7e0fb801f00be02ac9ae879f04a209545d385692782060c2a58ec70aae14fc5244c4787e246da5d3c033072250848558fe322e91e7e0fb801f0066) (ReplayFast.packedGroup 6 0xaa41a083490d620e3a3f2c7e5047e2646013881584c201aa3f2c023055a009c13082d1058a1ef6154820103511ee60f291e482bb05740b08159157d057653f815d14c11ed639792368af308c40664101803e121a066c1f31559009e0138579019a017c08087b523ae319c846922b19061ee463f47b585560abc6508d1f21ea346c24592b70f790406080805f0f6a32c43ac8c668f6b017c1c882ad055e00fc00e8025211a1f94119810721ea31fa080c05f07220ab4157803f003a0094080805f07220ab4157803f003a00941f682d3058a03ec31386150f6a1f940bd908d18ce331407884370a32151c95783af0a72176c54247e580be32f4641822f020d04066408cb70202041c1198d568f7b017c84687bd09161ee489e8cd5024201dc7d6874508261f841fe83d30a06145c25f86af1a551ee63dc87cd8bf21624a0747bd9a4644f464147bb87a6448a3dac48b007e189c16883d32246465a399c62705a2465c6ae455b8da214743914101902e32da013c0cd0af2017c16982c501f602a40138259242e040463c83dd249e490463f410181e20ecc4cd40278152017c15580270a6e32043ac855b1a8d009e31382d1059e0b4c013813d02ae040425ac03f232d040605487b90202013492087591a35040616882cf058a0b4c66e87b91a4e00b405491270e761d8485a92410f79009e054805f05a20b3c16282d305563c543dc802719ba349c6ae83dd005a0fc404f8009102a12d42bf80fb0f7603c489389990e7604043d2402781523c541f0804d1a3e33541f8809f0146009c78a87b900be0b1416982ab01f61eec07880b5134a266413a81010e6626522bcc0cd059e0b4c265857902ae1ed40548fe11e2a1eec0a18cdb009a33523decd4f009a346a3ddcf150f72017c16282d301f603c44c947b58f6a0b3c16984cb02ae14341ef805f0f7a1eec24181430a1a0f7c2658623059e164c65887e519420134662825907e6264436f87cd0bf20ff49b88cbc8f9b17c42f685890aa632f43e6938893230aac28f8aff15fa081457a8237045e32f48f38c948fcb132c31182cf1e2a31bc7b1825904fa1b8c662817b197a1f9497b8cca8fcb1b0c58647bda64a323a3ddc59318cd1ee602f8c85009a31e23dac05f0f6a49f463647b585a60b3c26581570f6a02a478a92df0fc21f8c3b0873d224e46340168cd48f6b1ed43f093628f6b0b4416782c505a61d143b08fd7231a063a2bcc0cd0f6a468c2bc47b784b20fcc2c485f90bdd1ed602f82ab055e12447e6811b023a04d409e850d07be3f24633869b81e205bc3b887e48af3033402f9235196202a42bc8c7f0a1a0f7c26582c505a60aac15480f101f6267c4cb89990a421b9422b8463133a269c0649137107a3e3440d904307ed15e663f82c505a603ec078899a890f0ab41578391214d03362438d07019a140c1ef91a307ee340c3f087450ec23f5c8c68c9b19a2156e09a8fcc890f156c63a84870eb2340a2adcf4b07ba121c9278d028a6f125c83b44878a320332242c1371f99033616782c505522f5c4c88c9b019a0e3c29b85130a1a340c683848b02563f5c3a39057090a26c409b8cd1016a033c209920500d512164c88c9b059e0b140668bd70a6e0e3c2898d030d661434683848b1fae1d0c78e812b0dca318c31382d1053e0aac2bc89b3142a04dc31d8cd11fea042409e8485090e1ef47d0936b1a1e33ec2b5855b142115e65eb8991019a14dc2898d03059e0b141c786b30dca15e44198843226e167c52c871714a915e64c88c9b059e0b140668bd70a6e0e3c2898d030d661434683848b1fae1d1c82b86e5109a4cdc2bc88490b3e29747df8a548b3f18ec9ab457982561b943ce8825226e15e419989c50e0a27022bcc6b30b3e4fb409b8cd10af227fc38289fa8b3f29743828a588af302d4095863b044a088468582b7240a03cc85f4537859e0b141c786e506ea326c15582a9141e282429b8a450cee18ec34d811d0666167c2ca86991092210c41287a9109a15e47eb813b0e9203f43b8884f06ae05c22bcc69b055228241558a0f0dca04dc66880b50af24cdc5238705226e290a34dc9b9025e04846818fcd19a1167e685822513e914de35983371a0604bc4dc40cd9322326c5eb869b019a340c289812f137214dc522833f13ea167c3da8d130d62089468547b58c46185437286bd0b5a29022cfc0cd1a06144c5eb8991193604bc4dc869b0a6e291419f89f5055228241568a3d031633840d880211a1914de1548a090556283c1a68c9b1a0604bc4dc8615058a14dc2cf881a8a6f19dc3da87a9109e03f409d40cd97ae264464d869b05560aa424f80cd141e282429b86770c761edc3dd881a8f6f1854162859f8dca1bd47c98a428a6f291435986bb0c0e2902066cc63053e0aac15485170a1a058c0b581691a26341c359848b068a0d0c09b821919a201ec7d880b50e961d0c3a383b9090a121c27f8f1d20ae3fd406680cb1036104c31f87b90f6e48143d988051a1614dc78b859e8d370aac1548a0b140e286428b85130a1a344c68186b3144219dc31d869b1092210c412884d226e4cdc50f8a230e0628727a5d1a519f526465eb82c505a63d2c09c83d51f9a4a746688c7501f6047c4c84f4b9a06144c5eb86150c52108c20d8a329a1b2f5c16282d318ea03ec078899e97af34346818bd7014e)) (q (ReplayFast.packedGroup 6 0xabc1c8931a876b16241e9920e868b07ec034430d80be01aa14fc21b162908b60ed8c7081db0b4416282ad0f79016e1228f5080a73cbc125878f04d5009e013826100a601aa02cc57f0459014e14f87450fc20d140768777132e009c029805900b6121418683fb0a2e092c6b2430d876a0f841ee8d2719b6511c7d8405b80a626c202cc02704c20b3c162838f053e1d143f0874b0f0e1e5c1a2899705560aa48028d6507c245043ca8cf90d7608f41a14053853e1d143f0874b0f2e0d143bb89970fca009c13082ab05521ac430e884100a609b41358375068608f44cf8391007e485c1f68fe3075a016c057405380a60a7c3a287e1068a009c7ea805880a70a7c3a287e110821ac49b1874b0f2e0d144cb80270c4e0b4415582a900a60d0c1ba826d061a169c25a8d268b4f0a7c3a58797004e265c8194053853e1d143f0805310824d8c3a58787068a265c013823d0b4e1dcc6ae8cf1061a45023b9c3d307e2122c1e883911a4e4f04672430d8496357214fc0ed132e009c130807b223e0a7c08e8121090a264c11e8cce80a70d140768777132e1f94013874b0e8a1e5c3c387e126c61dcc480805300b220641f0830c80b3092c6a74053804e1f944cb87770d621d2c3cb83450f0e1d143f093630ee624041f882610c2a127c1e9848b0a36204c25f8053066627e447b80af287a30d2029c6b10dca265c01382ab05520d0c0298271126e2f6c5e98c0305ce0f4431d859f0b5621245fe879d03120ada029c2ab05521ac41a1823d0e4e1f940138261055a0abc133899d12d629045ab80af00b2014c00e499d84ce09840b582d1058a11840fd8a72920309841368903140602bc0198fe3133a015c28d8a7b02d62f3a3b9cd5d049645045b8823d19e10d163bb87e5004e09842c483450bee0acc3b98485029e0a7c3a287e126c63f546a34345936203b44cb802704c20b3c162838f05560aa435d8345023a01ec480848519be1d0c78e87770fca0acc09e901f1e4d24064cb80ed00f61d243b887770fca009c130851706fa24024d8c29f0e8a1f844d38fd51aa1269e3a2900a920340ec159479587f6206428b8d508ee70b3c16983f3056617c436881568e671b8c38e430d8a2648ac69383f707be00fc39942b387e627c4787429f81da265c4d8802683a3159c2fa40ed8fca009c0768ccb06fa269c28b829f02e204f40e88cb10eee3d8c4c88ca0853f1f940768ccb0a2e1dc480141d1804e09843f282cf058a03b41c78ccb06fa145c4d38777132e0aac15483d30d7612141a28343047a32540e8824b198a162414f81750ee61e5c0ed8270853f0b3c16980f118ce00cc7878157241e146449841d186fa145c8028bbb178a1e5425b87711786031c0ba40ed8fca31843bb89970b2a009c130829f05560aa437286b11202281c24f8485191e28245de890314062efc5e88b710c7602bc186869f047a00cc4248c9505663f8c02c8057165a29ec0e880ed058528263f28a07090a323c4808777004e092c662858907e617c435f86d1196e0f7c286824c940f24043f28777004e09846588513133a092c662858907e617c435f86d1196e0f7c23c92df0fbe1f6c83184e093e34044051499d8c2a18a41548bbd1206280c05780331fc6015c53d8423018e2f32480c7e5132e009c2fb8cc507c2092c4808cb110321f843c19141133a3252480c7e5004e17dc662824b07c21ac43bb899707a61214480850d196e45e44f4c413246524061e989e90916146c5b789010b4e45524f4cc8f059e0b4c65b81570286147c57e49a78fca04744d38fcd023e323a4d3c7e5025a32c23bbc9970fca009c12287770d221aec4d38517200a1e443cb87fb0fce27a46588819076a406a4f4c027132e09144d390050f221d143bb86bb1363098403d911f023a530c11e8992934f1ddc35d86b10d22265c3f28ccb1aa2144c09790890e921d1479f87e11fb51dde168802704c20b3c12f82450fca0b1415582a90eee17dc1c78343047a269c67c8f511995269e0138245132e145c80287970fce0ff23bbc9a7004e265c3f28777133b08f44ce4777848a32540bc81db04d61e443bb8f2c934f265c01382ab0552269c03d911f023a04841a4823d29863f3466749a785a2009c13082cf04be162412289970c4e185415582a90e961d143cb87e104da09ac1ba8343047a15342df83d303b63f54676499f83b63392264d12d00f2047426449978432265c4cec7e5059e0b14013826105560aa44ce8cb107a61aec1a1838f24ee331428f83e12416160c3f087df0eba1f0423b8fc5073126760138261132604744ccc513249e106c1da9238932f0874013499187ba493a3f2c7e5003e26444cac0a727051f960138997132a0b14168802704c21f940fc86270c2a18a4154899918e2086c4ea89e9031227dc2a78f4918fe108c20d89f09333265416282d1004e09843f281f9133a26444c98f49133126760ec821b13a926560138995132f0984120806a932b009c3f282ad055e26444ca8fd9132e007401f899d133e33943dc8026933f1f94013899d03b2086c15682af13223f644cb801d007e0b14168802704c21f940fc83b31629265e16282d1004e09843f281f9132e26760ce8c70932f267494681330436265a4cec8cf03b24a344ccc133132f33b44078cce932b009c130899100fe264e16782c50556) (q (ReplayFast.packedGroup 6 0x49e316869f024a4a7a02ecc59037e0cb402e926d02fa00840d64125824e049470f469f8d3e273407f89b90de6270a4e6ca150de6283a34fc9cd0de62742316c9c1142603fc4e7405d865a0cbc16a82f905ba0aa484583310b823ab456e81bf1e624f442ca8319071e3efc37280a11aae017475a8f2d057e184c31680c101fa1a7c51989d70c12294452c857113c9275e4248843104a1ea44eb921b14b6279c5648a3693af284c4eb8ac914191a7e4e189b3138a0d6434f405d80ba2d1279dcdf9043637aa796c2d505ba3cb2798c3bf079a171a796d22301413c9e01e809e9d834f444e593dd09f906fe198832d27a206f40df8ebe96db43fc10e8b6c9d7f02840308c5895bb1c6c1c7430f86ae0c3a56dd34d10912a8e269835d26812a7e452801c953b2a745518adc953b2b6c54e856d153d2b6e2b8857315b50276019809c9c6b098c4d54ae98c6618e45744c1d909a4cda564c2f125252b165628ac895c3124425f4ad3937226a426989c495872b845614a3b95ae2b4c2b98a9a905320a460e4a358b2a01aa0efc3bd03bd05fe0bf862a946704745198a3493a72d442538b5a93970ef41e084fc89a338d426889d3099e272a268c4d109a628ea75dc36302ad071e1b081c71cb908ee02183eb04752b963798ae49d6b05f40d64ead8e2e209a751c3c3294939be26d92c09c8b2b343738ac89c6b291c51c84db1399380632f86610e39369e5718adf154126f62b889bc958b2a5c2b88ac49acb1044347862a9abb16b42a3477f8cc20d9472e41e985e207a43bf86689aaf0d8433181c91cb935462d783d8905320a46114c5985f203ea568cad11309315e17c805f01f52d7e3738b5c95c32a5c2b98ac895472b842b78aa295a315cc4714acf96be316462b4a91894e12944a94a33894e12945194a8d951a2a4456784db15b12a4626984d115a12a365478a8d099e2a424dbca35137212844db4a35938628d42518a449a9f19ec426824b2441351e2f1825e8b2316441e84d3d908e47c269cd40926c5349e8f8812f20b1348e00f80a7011d18c631886689a3f1a1c36d4d1b87a6122c3578e35258d345620d92529a27194c0d84d0f87e63cea686c6af0985342e6838e6703ca3642683c1db03c2367a681c6250c3e127267dc0d918ab13b40ab4b619eda0a6a5afcc5516be15b45b04c558ae615c462a41f985aa0b1c0fc4cf9814e1caa66ed10d0fc107560ea87429577125c7d04a7d88261e4a3beca7d1b4e33e475a8d131a2a3374756806b0efa39146628ebb02720fc48134a7d99f23ad466e813919f23ad466e83d52399298e53180c514f9298e53180c7157533e667c91a31d7533e666e8cf921d21f1479f8ead0a2641848c38e4499f32cfc6d34cdd99ba3ad487a8e0099bb38040958cf91b4e44f47518fad082633ec75d8cdd07a601aa67cce0119f23aec0958cfb80ee1d143f093631d5933e6700812b234a3a8c7e38eac99e310848bc4bcd80e201b401b917497870974787477d8efa2f3473781e117851df66788ebf07ae3d743be81e11cdd33c65e181e11cde04cc0118d3d01152f365e6912519092f3609a8b3f1d692f0e5e1877d190a2f343e487c30e821f8c7988ea307223ab490593631d8244c475d4bcda1860e647379125026a106c75a4bc387ae01aa3bec77d141639ba3bec1330122086496c877d1d7d1a7e33b869924c2213a34ec1bd1785182634e86090d3d2e8e15482f705c12e7e37e8f9696c71bbc5b14af59ef23dda579caf3173e2bd426d8baa95e72e8c57984cf15f52e8e26884d317452f165e68f6b178a3012662c14319892f3635f8bcc97771bbc5dd472b896a469a0a2c1450e5533b611792ca99cf086c99045318a8614c2503c301140d28861eb8a2098d312646344ce58bfa52a204ac009012933860138d3899bf072c945477984361de266ec03f1fa5175e1f385d68b43168496d4cdb83c249aa66ac68707a133463b680769027125c0a78812999f02a47ab4cc5a31a143408f80f1209932f61f78fea996f521c3f34ca187c2491264dc30d192b029c7ae4247848e0fe2647c53f27c114c60bf855d0a61211e3a28846990b02a40354c81a45e00fc8ee4c79a45e3fcc8fc4c75847e170a638c41b096131b62f58f9b20a9318e22192a298c30df47a64c03848a4db25fec5df1ea52fe631280c097bb466c0d64bdb8bc62f5e1b786dc97a7002c008806c801b004c006806c97a3240412f4bcd9ed62f345e2c6ef17892f363738c02978b1bd462f4bc386da4f1a5dec6e917ed2eee37386ed17f12dc6865839c96df14e429f8dee965b14cca4245e78bce07244754aff8d5e411257ec50508f24aa2556c43309392a163b0918c94ff09049464a7b9cb21f82530c13310152976996814f0a6e00f4a4080a28d57146c24590b70da210c43558ce69447053c27e4a21848228463589276941704cc98a4a0980664f5a297c1c50a5e159a2f2c21b0bc9281e38b8f9293e34e942f840db81b2036c04f49b18dce28824cfd27b148d14c62c58530933b1174925499781be042c85c4993a136430a480c0a106da027a40cc3d30d5e49da409c3ef20310dde28a83768fcb103407080c08fa3147c99c47bd843a42223cec6bd06851e5601f83ed07591e3e5ee82050fa11dde16882c50402169a3b9c3ef2051169e15682a9004608fc0d444b5855a) (ReplayFast.packedGroup 6 0xcbc1ab8465156d0d5e1ab80ff01960cbc18c833105f21ec423289b48f6311944e4838f06ca275413187b093ab1df47228aca939311941488ac68f63081454a435781fe116c065832d065e0c6419882f906ae26b43d88291155d1ec63d58aa715262aa45598ab1071e0d9455a86e70efa353c4198a988f570d8413e838e894f0d8413f838e86af0cb4198835708ca2e421abc0cb065a1eac1ab8baf094e113c5d044a781960cb417c80ff06322ddc33b87b113920d8c253838e93932edc57c830f0f5a1fbc73747b19f7e129e14889fa86af1eac196831905f20d5c5ba8b11094e2de47df829113d5129e22d83310dce19d450243578f5618e4253832d06320be433b8357163a1ec459086e713de486442187a9109a2a323d8cfbf052227521abc6770546195c31c84a7065a0bc44e48357061e1eb43d8884b26ae1b9c4ff877f089e06d416180d308ca2e124ffc32d08ca2e4a4e4c0ff08b60cb419882f913922ae44ff49c981fe0cb417c8365154a0e3c57b8291139127fe5d98afb06c60e3c14889fe957319dc3738a05957a48623d5c45b01960cb418c8331162e2e6c5b982f10cee1eac5ce86e71586281455c87ac8f57116c18c832d16e60a8c0658b9b0cae03fc17c877f089e2a940da8b9515e20d5c18780d30f552b0e22d8319065a2dcc0658b9b0c5e0cc49ab8abd90922ae64128a9893df2c444f78aec954b134407d4a058246486a07fca0501fe1c6c22d8331154a129c2328c0c954b1c6c2328c2c954318cc3178c3a95330bc423286690c6618bc6074a058e360cb41978319157a2abc502820515712816197871b01962b8c02a8d5715be4cd455040ff8e360cbc18c80ff157a03fc54c8a050e36032c197820515722a6e6ab8da681ff1b9407f8a9b158618e4569867726ae212442188250f522134187870b0e361b940658aa516122a3462e4aa58dca2a92569ca9b158618e407f8a050e360e0c37280cb00aa0c6417c8ad30cc6355c72e81b51ef603ec0c1804515b607a45f34adb84c62efa569cbe517cd2b0e38d831906622fa438d86e515861ea44268ad306621c2c38d8c5e95a70cc433d830f24364cdc07e84cb1d762c2a561ca9b01fe1c6c37280cb066220cc5648c5a954b0bc43344a9b8e36116c1988c3b0e36116c18c8be101fe1c6c22d80cb18721b94178862f15b64d5a07fca990e36116c07f8b5295334cd402a40ff86320cc407f4a8da4364cdc07e84cb1d7503fe385871b0dca147459a8a8d01fa03fc75d8aee951b2d9c90d867b0f62212c90c8b64940b1c2c38d86e508b60cb419783190662147c5468aaf17323e5407e8b7517622ecc50292612435281631c8a04951b0be42328055266a411c07d4a519e7608741108e6693e30d9436f49e59d06088470a40cb80aa11a417c933501f6411c06549c586ca1c141c740cb80aa0be47bd933508d21184233845501f6271402889e5065e0cc426181a703321944503865f065a0c6407582b1055227cc9518543274a509c41383830e0a397427b89f1012e457c08b880d1f2a2a3452880770e8e415c54c80cb1ac92a6697a80cb8162032a528ce19249e38424f8cf6f0ac616244f849c5834e4cd432f82a9138a2f3251bc6891e6d015e010805694670f041de836306ca140250ac21f15e9284e00f808a941b4cf49ab4a05a6ae486433a8b7893e70c34057409d86c60d8404e49ef8cee0c3c930935693cb0e2c41349c58706209a02acc5700a926ce4f989fd13d627d44e289b313fe210c2678c1c93a70fa41d9405580aa01aa4e8c04501f526e64e889b9094a128454c49d196aa2d6c2518aa4938b1bcc3748bb6938727941318a049373274c54d49b393fa27ac4fd862f26ad26a61e5801c89a30d8c02f838e83f3124424680c0837f087457a412783f20e3a02bc1ed1d690156196832f06624f7c02a947107a6116c2624055865e0cb462c812700ae0152093c01f1fb1015e17c833106320cbc196805718b24f7c9e885c10232045c00883631cba183415f805f22060e3c75f85f704bd01560df82a905f20cc418c832f065a015c3bf93df27a2049c02a84d113522b4c4e189b3137626b44e289b90cee0d5c31b86e926a649a436444d180aa3164031806106620cb42e0832f1d5a2b0a02ac2a905f20cc419693d127be015c3bf8c59037e049c2e08ead00aa01840318b451aae273a02ac331065a015c3bf81bf05520be49e893df00aa049e1b193c709ee055a02ac33106320cbc19680570efe31640df85c11d5a3b044e88e5d07060e04095805500ce114c09384d11bb9274633284d1197235240948cd8939f014405241bf86620cb42e0871b00ae1dfc9ef93d1139e119462c805706620cb42e082f91cba2b743068291051a274415f405586620cb42e08ead18b20c64197805727be045c96c8f31037e00844e88055032600744f3c7e50182102423549d18042419403641bf85f249b40fd81be939f0d8c4dbcfbd0a41015e15482f906620cb49e880570b820a4402e41bf8c5a049c4f7949d1bb5017616e942480af06fc19682f900ba03ec02b8eb524da0cc419685c105f20b5402e838f065e03ec02b8fd9037e3ad403182dd0552422c38b8add27be0c64a38846b136e1f9408b814f158604ac0968e191c1e37ac4e6c3df048d26de798801d038a2d1234fcd6b03c23792316ca33136d)))) (q (q (ReplayFast.packedGroup 6 0x31ec16282d301f603c453c4283845a189c30a80230462151ca1c41e980be08b20dac51d1fd1033622e84570e4d026e08d813a81030204066821d013608b2066c0cd19c2026c040821f045903360668027013632a4674810f9eba029c3bb40cd81360204013821b19fd026e04086230c2a0b4416782c505a6026c06685f90bfa009c30e8d3f0dba3e4c6a18ce9044232a48c28c7b03fe03ec0f080f114e229dc53a85cf0dde29ac13f8a6c819b026c0408ce1004e088c674409b819a17e430e809a819b009c040821919c2189c30a82ad055242342a38ca9004606c204dc0810432033415585f9004e31ec69f809b1a2e0e440408219004e17e469f85830c4e0b44154803f07da465c9fe8d330a66168c2d783e70736408c1e8409b8b060e7c2ab83b30f1d0206040809b036a017c0f48ce1046e187408783b31e3e1862087c1e919c2026c1418081046e189c16882cf05a60aa41c8803f07da31bc9fe85ad0b4616bc9f683d1232e043c0ab428383d2009c04d8ce10bfa350c16286151f260b3c31180810dba187411b805f18f606d416881ff19d2078458d8b21163e173c3778b0f04fe2c4a0f4c595010217fc0da809b0bfa466467041b5810204060138d3e81ff097c051409d96722da437586f50dee314204dc081004e026c0e782d1058a080467f8d3f05a20b3c019824b04d61e443a28fdf1952007c053825f10c63f8a04dc22d0136020401381e518f606d4300409b845a009c0408601010234fc040861d05a20b3c154824b04be2c8c5878b2b0b622ca42b68b25165e11a422e8a6b018e2c9a040c1e902020a0c2fc85f7004e032c3bb8cff1a86027467480811a2e44bc39f87972889020614181e9020217e416282d10402026c1f58283004e07a408085f90eee33fc04e85f71a860b1430a8f9305a2080401f80810142177c07f4081859e0b1425a8081071e0df45894283a3823382080c0270bba0d5c670862705a207a408085670c2a0b1467f80ad0bf615e47c9854919d214ec52489f7149a0a0c2b880fe8c33009c68b45dd83d2098400f82d1058a00cc053830d1fc63d740da81fb10bd169e0138ca883d3009c0f4835719c2149e8468ca886af17e4116c02719fd07a640a85f7004e350c65481e90196009c6308ca883d306d41be8b6c836b009c15682a9039e076c67480211f2206a2088c56d10f103fe4f189df0ada2772065c02718f502760f2822c8137189c30a85a70a990156279837101ca1b7c310844080a3290c52286e7148d00de62c80ff019601541978319066201443bf85dd006600dc0cf86e50ca200641df83cb0fa227bc08c8f9513d6229c45988b5114222745748ac90942283201bc0330bba01540d38199033e1dfc0288383071603fc0658651065a0cbc18c8331003a00dc33186190c36030407e809b08be4d64293809d02562b1204ec663196a04b4562409b8cc21c7430c82dd0cca1b94261846b00c635442a3859524ee097c26186610cca18b44eb8d05136618244e14037865e0cc407f82f90bba01540cc81a70066007404e83b108a6018c02883831cba032c3bf819f0ca20aa47f990bd06ae06d404d8111184e030401b840f09ee1c246d3411188be130c0318ebb017e0444186911907a23544a4c89e0836b0be41988319065e015406580ff00a20e0c3bf85dd013a0ec40318e5d1fe642f40d3819f1e4e0f1c08b8037135626f44e0409d80a20e0c72e81b505f20cc418c832f065a015406580ff0716177401981a70332067c32882a900da279c05f81e90c3e150c04e809722be4894300873283d3279c05f806d0c56126c08b838b008a025c04c81e91f7e1a3c2d1903d0c0107a60c1871d0d0e40b49ac86e518562d245508bc9171a098c0f449af872a15323bfc32d065e029c509405180be01420c7cfb50739027632882a923660d5a028c09d00a20be43d585dd00aa1944197831906620e3c16c836306ca077c3bf8409136a030204ec2f9013900de7ca84c308be01b401b812b031d26b64d78e35135927be1c983bf098a108a4f5c8ab229d272656a8ae515c526d61b194570845077e0d381990ca20aa40ef477f81fe032c031846b0efe01520efd14f25ea26a40ef477f80a2273c7b18a09078a1104206914e813b017c04e838e8bbb0154268c2f91ef50d5e1548e5d211607320efc68f204903fe02a933513fe01540ef85af05f203fc253835708b60cbc18c83311ef603ec2ee912508ca27244f582d905ba4e141c7812b13dd077e4ff835701fe0154196832f06320be40ef8f7b089e03ec0d389b508ca27aa0efc31905f203fc4ff84a708b60cc41978ea303be0d5c02a8f7b01f617740d3932308ca13444e7945700da04ac01b877f13de17d430149ff86ae03fc22d80550ca20cb4197831906620be47bd844f01f6069c4da89ff284e1ec47ca8aa5022d27fe2a3805508ca032c29494c093df0e040c7c11f031d27ae7ca8521092e489408c836313aa2f4a2eec0550a5203fc17c8f7b089e03ec0d3846519be437c2b385dd24992756148838e93930d5c07f845b00aa0cb4197831906620be41548f7b089e03ec0cc81a7136a27247ca8521092e489408c83630022073472e49c99d46077c26889cf179a0d941c085f50c0926d650980ad251a024c1c78a330a411ec6751933086af032c19782f901fe0d5c2538a9a86af) (ReplayFast.packedGroup 6 0x241c63f46358c6a008400780090a8616a42dc864913a628dc54086b120aa0dc45e14a81a1320eca51bc6b11f2d274e3308a3713a60f42483c21d224118d60118533153616e4483867f0cc206842a185a90c9216b431a92e4920f19fc01185430b5216e4324853315021b6436889071537009c6548fa9020d2a062d485b90342150c32485ad1502530437e8f81058e3dca540c661001e18742f98a3707a118d633f8a81173e3e5c371863529812a0650386b10cfe241c16a82c70ace3e04a604a77a0aa288e16a85671f35281e00483eb0756102c8914907a422003c33086dd146e4832425c04504c218a416282d10eee080442581e52662108c658841b16a5212e168804504c20b14100821d03ca2c7239ac55121be06ba387c5670ad214b436c83ef0be118d616a86d30ac90b06267884d1eea4d0416092668c630bf41468fbe8b9b1b9c33a921885f3190c2a34071920e1bd4482400d83ea0084038800d05f206a22cfc0350b99152624b83f1144514ee31786f30cd10d3e1b0834e86431c3c31141898312281c61742e586d2090e08683168313191c5ea8189150219140638c108313119c60c8189160a090c0b18bf084871914608864717aa19ac0648acd064218c45e541898cd619b43218c210c8e2f543228c110c8230cc121818917e20d8c1c782e505ce2a6a172d35101922e4c1998acc83131914608824301b21904619864717aa190c61082e50a7606245a792bb1461090e06c86411866119c60c84a10cda190c610864717aa185432f87351096032456682430c6a2f2c53b8549185215bc5a742438cd6191c5ea864118660d8c1b48bf117be090c2cf46358cd6190c6108641186618c45f882430a721822318c333063a2a945c944e188f2129688784e086430d8418086230c22190c1908b4f069f09dc1c74321984215bc61792291851090e18384671f02306437b8c32843f087c5c9824317aa0cec10f8b931862090c5ea8631106a20145f88c190df230cc317832106722f7c56684a526ad087e618824317aa18c441e8f8d106a20145f88c190df20bbc1a78c330c5e05a4566832317be0d3433b837f043e1a621a7c33d069d18c65f88c190c6205ac540463197e20bbc60c86f90c622d3c5538b930ae6308417786690c5e15c46178c3318520c945fe8bdf040a2f2a318cbf105de1be499a86311841090e6188c1917e21be489b8bf11832090c1a7c1691599090e41e8f8d18621be41778243069e058c5e58aa91609090e61882ef0c6a20d43cd82b7030605ac540826114624afc5a78aa1030a30bc6108b930b62020c1214aa9812e28c2553d2930ae6304461081a524d92a961028bde869f0d3c1bf4aa18ae630c254dcb4f051628c254cd3290b812a363218a06915f122c262488380820eba301ccd5168d17860958dda8bb344fc05244f581920314441417385221c240b982410c0d0cd644e889f031222b20b9c36505221c241c782c902e602bc19a84fb04be282219ac5e3056505ce27a85e306ca0a44384838f05fa0b2c19a83330636176436f84f109da05cc2f086030bb63f442628a8d115e15c444e4a8d9f2a090464245e186ca1c2414883331e560e3c16584f50bb21b7c27684f1060217847e888951166059c4b645e18e120a4430145d98bc2176436a8a9902ad13d61b282910e120e3c1808f2b066a0ccc27d86dd252213d427884f30c1e2a3254cd02d0c0716dc30344f58d0e1a24148870909f613d43014a958c1e188a546c9ef08dd180e1e885b70c0529e62228b4494ef198c0e482e0942b17ac0e485f093bf14bc2b38395003920be35783d30bfa08cc77f85c5284e151488c841f240906fe50a81bf105e37ba4eec9df13b929d62368fc108e502ce33280b294e316241e983f324b640948428d0e8a9306f42a44a6d847a1702403c23d100d29ae2998ce4949b312462586f517e929261d8855d25d5290e2ed8720845b104c11642b583b60ad2509d43f2886107c35443a98cca198c1d44a0d8fc208649da4a0598a2314c37a8bfa93ff17e490949f78de612842cf49eb86060c1423949e3858e0b2c086815693bf277c5c086e716fd277e37786eb176927765dc8b830dea2eda3d8c6bb0f61275e1e683bf048227042e249cf9382090479849c3938208f479849c18d4e1adc81249bd827251c24dac6bb266216fc10c8f44936714fc83a44ab883612ac3fc87fd0eba1f0c2bd90d120f126ae24b8114914352e414d485590aa2bac3788ad690ab1bbc37c8ad88a37146c68d43ad9202055a021c0430ac20eb2401c53321d91fae1c5871e8fbb14b42b347d188ee507a3c7c51107f91dfe353862a8e6713ac1d7462d87de17dc81444b9814200ec14b943b297112ce25c84b28c4f18cc73787eb0cd1188e1808f928c370d9482a45dd939e02ba2bcc36d216115261b694908a7718ec15b44b7896e1482293c4db06ba39bc9a087f110a90bee32382fb057d039e0739274896b4a1c01b43579a3e3e5c2e242ad82724b62141c691100508b6299818e83d3160c1f287dc820f0a0c6708027020e32a4116823907ae07a404086270c2a0b4416280a91eba32042a681ff186a1874567829d0e1e3e4a083c283004e08b467082ad1e3233a41198106855b07a406542ab9f2a26fa141c0270a4e009c2ca86270c2a0a0c2a78ce90a82088c116823503d2)) (q (ReplayFast.packedGroup 6 0xe443c08e0d1a5a34ac1e683bf072a0f1431a907d1da647c44238eca84570e443c0834f1c1a017c3be822b223639ea115c391069e1e04706805f0efa34b4695822b1dba270c452c5331f5108ae1c8834f0f02383402f822b0ef918d61c8807b079a0efc2e389ff0a663b7c9cb8eca869f1e04452834f0c6a387a1a7c34f114a0f7493c8781199a009c1df839500321d843e08399082633045588e25231a378a452d1ff069f01ec3c08e171a8a350c02f877d043a218403c89f30e8e1f0c4e091111e610ca617e834e80f701ec3c083291c3e0e4470686359322385a194c3910f0201ec7068ccd19960efc1ca8019065204dc6f18e170c6a35e40169127198a03c439d8e250ea229f466046358f0201ec70b83911c1a0c3411e83551be50ca61ca83930f0201ec6668ccb0d520f2c1df84c5098e0ca46f18457023e2292194c39507261e0403d8ccd19961aa41e583bf098e0f341e28aa880f70f2c1df801900f62abc20983290c6a08648ec905e95630efc1ca83930d524e1203dc07b0c6a086403c87450fc2210472b4aaf8432497a03dc07b0432104c92f407b8242086403c87490ee21e045578ab115662adc057807b15692ade1e583bf002a0f1404f885b10da04f419f8339097e21942819472956718d410c80790e8a1f841e583bf15660cfc25f850329622ad610c80790e863c741df8395003235146a1918d19823bb2559c3cb077e131c35d830c956318d410c80790e8a1f844208ee6955f1e0424f813b14c7106c45346358722298c769841b0722298c769812f043201e43a48f3f281a3b6431a8e4d08fa4b242898eca954341843c98161216918d60a7863494c7298c1ca8393072234ac69686a9043201e43a18f1d079a0f2c1df83c51542131428c8ed9231a3934554d02d1e052a865318413072a0e4c1c88d2b1a5a1aa410c80790e8e415c3a18f1d0e961e1c1e683cb064e04dc726918d0f263b640788db31e06017c347877d00d61b5411e8edf19ce39ea531c39507260e446958d2d0d52086403c87431e3a0efc00c93851c9a46346608ed88c6b0f2c31a4a378ae221e213acfa511ad01ee10c805f04ea01ec3a387c30736423451b4275802a0f1413a8289014128de299807b0e8a1f843a48f3f079a0efc1c88a370a2648ac7ed90e71db928de0138a63227a322c51b4a63879a0e541e283911a5a3b7487d8ed2946f0f341ca83c51b9e43ec6e247818f0232141df800f011e08d43c0806a939f3b9c8d18eec8f0309041df800f01261e046a18d4514fe04cc4e78ee71cae14cc83c87c50eaa43c46918dbc824f0bf409349998ade251a3c0c9990f021df24ebc3b310511e061df800f01521e024ccc9d704c226643034a07877e003c047833301192666013800f072229fc792811d140e273c29993b913323b4a4ebc027001e0e4440a8a7f13ae281e69689911aa5230e05383b290972224461815f125d1f4e6458dcf138636623c7c6490a8d16461f884950b21068e0cb81a300391a0e1658fb88d0312443dd463580320454193811a8b77145c9f044a98dae4712157c2af017e4b921f1c6b107c61aec01186910a660e6c3e187e30eca16ec31a8e111c1e11e428384a88c6b1e3c70c85f387be4f9a2ddce251c2e1f4c70f44e5a39e32d21f1c3e30d76008400485a90b7619242d6853310961a041d983e91e510f8e0d0800f0012150c2d485b90b5a0f8c31a86b10d060b141688f81298217cc7c383d109ca0eaa341c6a70b5a06841f18635146e002c97286812982116489946358d62281c1f185030d76008c34886351c1e2a847084635940e0f8c35d8635034e00840d085a90b7619242d68533073644b442587c70f7e047441087cb1552298c2a98aaf0d062a941ed8db525aa3b0a557c553140e1aec7708ee7256a3b92531d4c108b2119c5318c0c955314cc9c64aa5942a3e1c2f54aa188f212a620d84a8940f0f8c281853327c11f4e20d84790a0a12a21f1c3e3140e2a843e94a378cc628da341c5a90b7216b484c925d0d052a86013853307361f0c3f192df10824e34550802319721a0c7034aa18c6a16a42d686811551281e1f187d300460024299939707361f0c3f192df271a388c41688411c151f4e1f186bb0042008c00485ad0a661f4c503882d28324e82503c53327e642f45038aa1272e3b42550cc230aae387472583f8940f36aca448dc28fa70f8c01386350a8616a42d68a070cc61a0c2b383f314290f8e31a85a90b5a1f4c1f18a0787e617aa1f1c7d315421aec01085330aa6198c6978db50d020e6c77087bf0f961a0c76183e325a91a0e2d485b9140e426434192e48fa72a8435d8021001e00242d485b90a662a944168ee51dc20e6c1f387c30b061f4c1f69156954b14cc6da8ee5154a3b0a554c3ef0bd52a965f6839a95431aec0108023001e16a42dc86491542108c203840507a22a942998aaf07de2aa2557c53320f21efc3e592a307e236dc7758cf51d892aa69c68e10954b2a8401185ad0a6611e420986911826141c3588aa4954f48ec83c4aa59c2e41e4098923a954316b420d8c0c8d03198c00785430b5216e42f983d10d022a6e24992e4950312549724a378cbe53024e9c3ed0765241e6008bf50dda301231ac5a90b7619242d685330c6a241c357884a920f0b3c33f800f0dbe3dcc1da884b8042008c083884b18ce) (q (ReplayFast.packedGroup 6 0xd8c464830f0f5a0b0c0ac80c901a622544ad844912c91b2e253867785fe030e0618894856f01ec37389290c161a0c48d83590c760a8433a865907260e4447c8677120a0d8448a84a712fe0b2417182fd05fe0adc12f88e5112a1e642e581b9109a1b2c3d084cb01a211044b2467780f61b9c56288f8856f0b8c17e82b7030a2392323c2eb00e201ec0fd86e712721afc588832f05ea01ec37388b30c160e3c3418363006e23240ac88948c170a4443c41fb80e224ec03d82eb0d7e2c44323860b03f5191e323898105d6211a0fdc071127601ec17586bf162202041e683cb07260bf414681fb0c0e0e3c16c835f1385191e1758071127601ec35f8b11072a0e442b3860b90f60b5416489d4896f15cc4bc42f985520be2200c0c711250bae175840108d2117444b882712ba031c48e4401929a0bae03d86e905d611a4231845d111a209c4a980c712250bae03d86e905d6250c22c893e85d701ec37482eb12850be632f83cd0796191c81283190d1d0bae2338827110e031c486407180f60dd403886bf0dd62c9c17c8ae880e30bac03d83750c6a01c4175898b00f60dd41a7898f126a29f42b888d7157a21ea175c07105d625bc17cc46312990bae038894d08d205ac44b407180f61bdc585807105f20bac5778b1d17b6183c338860a85d70be4585807108b219dc25b8463122a253c2268bdb0c1e19cc34584670ce2236449f8945110e2504490894705d606e431c80d10cba1004151834d254d19de233852512b2224c06385dd904e246217ccb0b00e20be42ee86770f1a118c4a7478d879a0f141c8929108c61e347c485250bdd1e364a488d9128a176c4cc467788c6253c594860f0ce1177603d86f70bba01ec58e8aef0c17182c4b38525849e1492305c8df126a15bc4b445dd904e19c4489864512a6250c23480c7111914969948ab8896f118c4a442f9802a0f14052424f8b620be20ddc39507222b62038c07b0dea0dd400a83c511660d3c57481bb00e224a43458bdb014901c60dd807b06ea1bd41278add00f612dc038807b06ea0d3c43c82810c0901c61ba834f078a01c225bcae906ea0d3c1e285e300e301c443c84b7040a23e225bc28901061772127c07b0dea06ec0af88c8837701ec5748adf06ea0d3c37a839106e22b9457c84ed00aa306c2e585e312521b7c4b28a7d187e01c45e082a30cee06ec127889505da03443d3820511f2149425b895a8a4b1bd431c84010c16031c292891b12ee06949e6424f80f60dd41a78adf15d213b41b88c1b14fa06ec59580d901fa213c58b87af25761e3446b8267049d2cae1b88cfa96530dc49b24b0b9616209c03d86f506ea2b7c5948b2b12b6031456e84650c692cae1c9865308452ca608e807b15be0f2c1df84c708b6059444a4b0b823a01ec37b8b29161613d423389130192254a594c6f506ea2b7c48d80c301922b7422d895a89eb13d448780c311112c2e22c8b0a964f2bbc49e893b0dd224c258dcb1b126d185630a8ad2963b261c37b896a903f2c7440f4b258796006408c8af902292ba657486f50dde263a591c6610cfe02048124b21872a4e4a17cc39505f12c7e2b988de963b2c744b886ef12d92c7637c86f113192c6e4c486f112d52c5e00a83c5013e02842f1929096270e542a34b11930a26243738986961f1bb44c24b0b879619144f74b09879a0f14582c36128c92bee45a88b30de622aa57cc4ed1f0924d61ca83911269235651b887491a3233c46a820511a123de47b89750b2e261a568cad112e92bde1ca801b001e152c2a382bd03512bd61ca839105920bf42b38aa895e32bc457a89710dce25ba57ac6ed0de6263a578c98b131a1ba44b64915872a0e442ef8f0a815702ac0c2818712292bbe577898f0de225ba577c6f70dd625c256fcadf13161be44b74aed879a0efc1ca85c50b7e08f455b4aeb88ae2562574c98d0dd6262a572c07b15be1bd4375929113192b7e37a86f712d92b7644a86f51109270e34792e513852b6e1b180a495b3251c7d288d8926b176c2b14275872a0e4413a893491232244063895695af15bc4714ad38cc219fc8124acd927215b44994acb879a0f14564c63105fa129c2fa4ab195622512563c57112952b161028928958712844554abd872201941d948fd92962534373894e80e301c447e48d791ae239a51bca3710bd2ae61ca801b001e172455bc6430a992ad61d98ab388d201a2558c56d12952abe1028904955326144be857111c5185616286151f2529f653e898091eb23e447a8571119d235e46b86f511c929f64bf86f5126922964c08847931615c447347d3a2ea40aa3dcc94b0f0315c44a34635925a252c37a894c8b0326244c286ef126d0d3e4c389850dea24da115c96b130e1bcc4c2407b84561e0403d8d79069e475c70b407b908e1df42c086070456446c0408635069e01ec4528f310fa627043dc8d448b0308ac423877d069e01ec1e683bf0b02170c2e2853307361f243a09069191632244e045818456211c3be8635069e16046e7484794fa211c4a44a7d908e0e441158635069e0e5453e85f90ac6251c2ab8ef323ae374253ecef123ae373a31ad08d0c69211e1c8822b076518d629c839b0f921d041a7822b0f0244ec6bc434f8f020e44706834f211a3b721a7c3910f0238346968d2b00f60f341df834f0efa270445285c6869f) (ReplayFast.packedGroup 6 0x134c45c406780ce217c43b80672852003c00a806900da1194234818901fa1c8449a88d481fb019c0078015285201a4036845301ee11a4232887b03121b9443b8709006e18ec437865707960f1427b82f10cd220cc41a87a9100a03f444889110582247a07ec3cb078a13dc4b089710a4e2314a6580fd24361734492810d1155224606489f71122248c18e88a891233dd49aa82c1119a24ac45b810d299521be033800f002a50a4034806d08be21b2431c9770ae225ca430c8df0ade259a42ec4cb099e19e446e48599d32155c7554847866620ea32bc65710f120ee1e683bf0b8a2bda3dcc3cd001e00541e28019072228544ef85ea8caf019c32b42e9923226144ac82e926963e3c94944cd872a0e4c15484cc85cf2214173890a8f5f197c330871e8803224c20089188f3326144be856d12e9019e03388768f1b3e942f7406780ce21ea3c5c2cb257919e61c9839101ca1102179c2f30cd10bb617982ed127118ee31d862f1235019e43580670f321e343c5879910d20d4c435806710b205cc3728679079a0efc38a845710f221b49a781651066216c063884d10ca307c19c93350b96171c300479990d605cc38d871705fa1e2c33a86e5072a0e447d280810036003c00a801900ce21d443c932b10b20bcc29d8833109a165c2e7885d10c61a7443784cf266e059c433831d10b5173e2e792208f1705cc3c5817310fa1c1c3c6886b00cf0e44033478d8036003c00a80190f19019e03383b28f1b21a4995816b10b11e2e384887c837f06fc430407180e205cc49d40c382e6030c4c746f78c1e1b7233cc67910ee1b2e00a83c527f519e633c88790caf50a400780150cad19e643d817310ee19de3338395072217ec2b188d48caf2acc036434d869a0dfa323c395156d0bae24682ea8c6b0f3c901463186de351a160c6e90581182e12089bc8bbb0f5c8c845978dd22a8a2b5c3eb1491149618089c488cf1464a5d43218c820c82021c3eb008506361b2818c82e71a440b9435987d63e7a05bc2a7016d0d3e1e09440861f12349e442eb8c4219e20f7c3e103dd083e1f3820e8587047c6cb42b7879e50da143c64f26b1061e0b980711276030c4c78261020e061c4c3418982e621ea0c3c3650cc2006c00a8391052209fc14685db039a061c1d9894c830f003c00a946682e70adc03d8187031208ac0b98291050d05ce00d8173001e0adc03d8187031208ac57886311f7e0bd40d482c906ca351c17585db0586239447c8905123625b413181850a2e3992175c07b030e0624578822b056e0d947df82c91a8e05cc318839507220dac2b5834f05871bcc46f857112d10a1e00d800f002a006443c86f3265505ce15b807b030e0624578822b07960efc00c833302e62bec2628a07063607ee08c8f948313062423282b7018607ec143889905d60c7416142eb81860adc0fd828711320c3c23382eb1256056445b835906c2165c035435991f6081448442eb86660b0e0ac88b6850f07ec18782b7050e0ccc0b9885902b2216a143c2b7061e061c0c48359050e0bac161834f92522abc47c42c3856e06241878359050e0bac7df82f50c62115c49a88d1058615c448b42c38ae222420fdc189061e0adc0078015072207ec2ee8631069e2c941438333063a04dc16185248bbb07ec0c4830f056e030c466846700d6053ca59852083f70c3c15b80c3001e07ec466836308ce1a0c0ab806b0b2e3c9445b85191f29165e06182b7071e0bf447482c9030e26341e683bf07220ccc2e38f870ae2260a233c29110f907ee0c4830f056e003c00a83910c62119c1a7836503f61a0c143833318aa149645d88bd040a22fa233c2b7061e07ec0c483591f7e0bd41a48173162d0d66318800f002a0e441a7c2911f150c3e0c482b7018600544c4844b061e195c4b1834f04c20d6448c8319065e249c45882a308ca224c17980d102b2231c94885cb245e0964145890311c606dc3c5435983120d64232889286b30d640c44401818e25621acc0c715d50d3e15b80c3030e26241b28af5071d0c3e0c3898485d70d943458317063a2c920c4c949030e0adc03d81890c6223f20c4c1870312236449a87b8858713b429042879f7e0b241b28d468313061c47e807a830f061c2318188815702ac47088d30316233a0c4c18708b20adc061818905f2257c48f8467018e22620c4c86b056e0c040c38015078a1eac0528a951651061e0c3894908d211740c385dd030e10044ac4187856e030c0c38287031211a422e8899018e257a143c3011f7e18c4148886b0522003c00a83911569061e15b83010a4a030c1758287030e030c16142eb8c620b0e413891e850f209c4694187839e0adc03d83cb077e006c007801500323efc14382911e6206b4995886510e6218419781870b2e131428a8e88856f01c417582b7110a0b0c485892d08ba0b9a175c071127201ec161890b0de624c431a846508ae2214173c0c7125d0b0e413807100f60d3c061893d0586194449a8acd14f90b0e33082a9204a0d3c49c893514fa2b349e6819f0ae2235a15bc469125907ee1b2883a818701c403d86bf05d62c440fd86e71272191c03d86e70c160adc1af891b071e0c7417f80c311650ade03d86e7123619d432c8015078a24a41ac860b056e0ccc45982c311ca0bf42538adb071d0b0e15082e70d9624140db8677071e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c15485030d220f2c1ca8393064a1acc351811905da14cc7ca912d09c90bb6033801b001e0bb217dc3310c9a0aa41ca839305f60afc2c082cd0c2906fe00c800f06620efc049864d05520f2c1ca801b07261c4423181bf00f60dfc1a981ad057e0c9416681190d523e521a9cabd00cd0bb655e81ac85430cf40dcc08d072206e41d9428da39e33ba0dcc08d00ce019432084650a4e118c22b844b0a760cdc0dc890b123e0a3448d41b98542195c41981b9018e226444a8885051b1bbc03d8711051906e64af8889125e236c4a886330cb20d4c17680d100f61e8438881b9031a255a32bc677018e226444a8657110919de4ad8633226d195e37791368c930e441d94641811a119422b84f5114e227c063887e8c67257c4ad86ef125d189e7718b3f1b711856351807a8b9f4c646f44597804e33a2293c661011a019c1c883b3157a149c29d854f93820c3229dc00f002a00641c882d10102277c55445278c821bf430a44db8cbe0f341df801b001e005400c85c503521c0c19181de89a70f341df83c5205a3e52267c06705120a3c2fe8af6897704cc792434d86360d32229c8db11ca237447488b91662189a1ddc649037d0dfe45b88b30dde228a1aec2cd05b20e3a1adc4d313110d3618e809285e311e42f242439266223c0b288ac82b31c2c0b9806706ca0a141998f2b0d0622d4592889702b2315446541bb8796193c4f74111810627ca06ec16b1129036604180aa811b02344a180dd125a252406c811112961be403d81bb0dfe2534496894b05de1be400d800f002a00640b48163153e23041b8853b107a3e341a689210d16090a0ddc92d128604444a586f900f60bbc00d800f002a00643908169153e0cf4195890d08a6248441b881a822324b40c48111129d06260408703097601c206cc08d01ba24b44a181bb00ce058c46080d92576236413381888377250c496816b110d062604b88fe82231bc403d870d129a044442888050cea3c5c49f816b08c2221a088d3430b2e132c26788c10cf2250206ec08d01ba04440c483650e023cac4a4808115a6192c3208474831303740468943129e2524389807b0dda0c844a5411181ba019c13e828511fe23b418f8205124103764a6817301ba1c244a440dd929a05cc04680dd11b206240888946831306244a681730376253c4a18941099e253433a81730dca252c38e82f1122a14ec47f883306b64ac20c4c94d129e19d40b986e5128606244a381bb12961c7417889150a7623fc419835b109a1b242cb84cb0cf223020ddc717031906264a6817302232b1c38b894881bb25344a7867502e61b940468943039e0bf44a480810e2e06ec4a5862f02220374419884d0b9e165c47f869d1181037689b82f3121a221c06e80368223252c0b986e5128204444298825226e2ac499a890c822319d40b986e500ce173c08888ff012e2302046c08d129104461ae84db268102360c488d90776252c178808d0dca1c6c3888707125a25344a783530c5e19a441e8f8d22c22514088837e811b062446c83bb129605cc4a6808d0ae625121ddc06701020e541c9865f0e2a05cc4a686410c561a1449083bb05020a2447f820511d90eee0b9894d0cbe02044e08606831306244a58715213a05cc4a64189839e06ec333818902e625340468ab08313073c0dd80670dca1c6c3888707125a25344a782ef0c5e19d43348833109a4d0c2e788ff012e230426d8941089e057c4434111811a25340b9871b125a099c47f89150f0102360338081077e1c4432485ad0a9e01ec569894f0dde24b41488337262a27ca033c86b011a118c232806702220624324887283131e3443b818900f6019c1ca83bb0dde35744bb43bb90ee02040338ad3077625ea088c395001e00541c883b300d23e94088887484eb24e456689330ae609d21ddc87700ce06fe1ca8d5c83130234033871110ed023e32f83ba811b019c00783bf0312023c19f808c8313019c0df81890c82149c03d870d10ed062600d8019001e0054995818910d2098403388790df201ec31988650552193456987250d9619da319c18910d221e437c8067226e20f47c6881b10ce0cac0b4885a88a7114c89b86690c66243a2e6c8f911f623bc45d88f105de189a2a7c3950b5a153a0dfc6ad037e149e2938870837f01ec0df806710ee1c3443c41bf8d5a17340df807a8b9b199c0c48067103e19fc56986f90cad06fe03385cd0312114c19e88690dca019c177886d10ca4a4c41a879b2696060c19f86b1037d1ab603386410d5a21e4438807b03121be443446ad8d5a019a3c6c18910d119fe0c48067103e2b4c040896a8caf020449b463b8cbe198440f45cd8312006c0078015003221a442d81692655149e0c4886900ce1bc443b8b2310f903f607e88e889a72c3c4b544bb8c822b4a229c64b072612ec211428d872a0e4c5548ad10cc606343248f7c831b0e541c887b90ac506260c48067051a063443b80670cfe19840e78395072602042ed862b10ea190451b428d90fa21dc0338395051a19246ae428d851a114c43884d310f206242b9887289a7118c435445380f6019c376832110f10a36033871310ed062642f818910ee019c14687130c09062642f8067072a0e440c48fa50e262b2a0c4c85f0f722c240c482fd00ce1c041c74189879a0e541e28391051a09dc3c640fd90ba) (ReplayFast.packedGroup 6 0x66c03d8071001e1b941e683bf0032006e2e3830c803304442ca8608802b066c03d80710dca4d3c061895c801f066c03d8071072a003c323854d011a193c32880150e4e11942004015801e191c04683950a9a194432793cd0a9614cc0cd807b00e2019c1c884cf06a617dc2d883b3217a018c00a880d06860d2c870872108960b9c17293a1033601ec03886e50722114c2e682691cca21640c28916802b003c323808d00ce066c03d80710a960e542a6864f07220ecc031851d06a61c8404985b10bee42f41e583bf228a133c17c88f514a2106c425400f833601ec038806707260e44055808d01b2005404084cf001e0ecc28e8063011e1c8436886cf25ca180200ac0d9011a066c03d80710156019c3938465157a20ec0d28400801f023403383911186023403385330032047489683910766018c1a9819b00f601c426780d901560f2c1e6801b001e03f42fb85b101ba06a400a870706461a3a00ac19b00f601c41c98015078a0e44390846f012611048ce80a481fb019c0cd807b00e2133c4f940dd810214cc1c992e5011e32b428193e080330234033839107660d4c0cd807b00e2133c05583cb077e451400d800f00320be44f985b10352298c26984cd025e468c65c4019833601ec03880ab011a0364267806707220ecc03180190a0602041e583bf228a14cc06e80a727c2383a06ec53300ce01d489689f327c2134c2a28d31204900660cd807b00e20f2c1df91450e42024c17c83cb003204547ca81b881b302340cd807b00e202ac1e583bf228a14cc1e683c50722197c3358b1308a2118c06c8081031217dc81284f7101a03740c19125205a03f49d08e0e81fb44b49d0934881bb066c03d80d900e219ac0468b1300ce2af412784da81b3066c03d80710cd62bb458940ab872a3da42ca864f033601ec03880670726023422f8abd08ae11743908727126a108c24f80ab033601ec03886e50c12212441280c312da037449c40c3833601ec03886e50c5e0bcc33482ef110902ae0cd88a480f7066c1ca801b001e01ec0618187011a0d4c055864f1ed215342d881a9065e06ea055c18700ce05640b9808d06a61c24061807b08260f2c00d800f078a111427b81bf023a0cbc7d681af01fa02ac70880d91cfd02ae07e801b030e05640b9808d06a6003c03d81bf065e06bc20980c307961c241e28391088a13dc0558e7507ba48ca055c0fd00f6104c0ac8173030e023403381bf023a3eb419780c307961c241e2844509ee0d4c05593c10222020c2fb8e2281fb061c0ac81730e2e02341a98709018603f20dfc15902e6061c38b808d01860d4c38481bf01fb03f40ac8173030e0e440338291072a158c2fb806a837f06fc1c8808d1186019a0e6c573113906fe061815902e6061c38b870900f6023403384450796066c1df84c5078a13dc1a9829108260f344f985c70432497c70c8e110a260bb20c3c08d030e06fc03d81cd03360ccc1e683bf072a17147b441cd80f6030c0cd81bb011a06fc0c3c45d00f5056603d819b02b2262c22e808c82b3066c03d808d06a6239c0ac84b7072642ba0acc07b0796030c0cd83bf098a0cbc046818706a6239c1ca84210ae625e42a385b127b21532061c07b08ae0232049c46f282219e203dc0c30126066c03d870b02e605644c3418d837a17ba0c3c19b130d060e0c3895d116a128c4b7407b8126030c03d87050e121b940c181be830f2a4456188a683072c842a5818305d101ee1b2819b00f6056411585250c46061c37b415980ce0a4430340c38336030c03383cd077e0a4414285c48187024c0cd83cd077e14940468353018609040ac85c48187024c292819b01860566384893502e62292061c09303360f341e583bf0b7e17140ac84bf07960064423831b03f622c2049c19b00ce030c04987190e36023455e818d1551024e04680670722024c03183b281270e441d9819b07960a84047806701861c74148835301020f3404990250d1e0c640cd8067079a0efc00d800f06360a240d489f3135e171a049c0670336030c1df82a10e3a0a441e6800f039a1944197832d0126171c4f941cd83360f2c150839101861c7432a846f0c1a019c148835301020e4c1e2838905f227cc2fb90bd039a025c27e919d0881073600d8015078a02940e691590cf10be605380668543066c061866b0336030c324871700ce019417c805f001e197c1e683cb00362bb458989f3035e0a24347902519c2009c47b8ce9066613d419a4289877e003c1a641bf872a0e443cc8fa515a106e644d828d02c221fa0cdc391011a149c0dc82a1033601ec58d863b0102153c1d9419b854206e40cd905b072a0e4c35886a3102a041a0cdc1bf037202341e583950036003c1c983c501020d4c1dd833f067a2f7435886b30d4602ac7fb8cf719de33cc675847903350446144811081fb0bb407e88630ae615bc4bf42ed92ce2c7c4b642a1866e06fa146c8ab111a059449841bf811a06fc0338c8500ce27cc02f8648837f1ac4176808d05420d4c2da800f003616b40d683bf012602040dc85270d22019c03d881f05220cc40df80ab0b9e270428b828c85db0a84040865f13810a860dc852705421ac403d832116350a860dc852706b61ac403d41bf8dca0d6c35d8606837306e40468463067606e400c82a1011a003c1988527037e160403d82fb077e)) (q (ReplayFast.packedGroup 6 0x32cc6b8805f1bf209c40d9802f002a0e8c2aa8559085200c63f487750fc21f042868399083a051a017c50d006200bc9f181e327c106cea5081b284e312041a641e38a6a14f404a8cb3195e1fa43ba850d028f105c0a341b380be37e465a802705c6078c1bd84b304e209bca008219048a376c02b8338828f051c0d9454f847a132229dc50d07fa025429d8547809a0bea29dc7e7104202541ee91a31c3a08546fc44b383c60dec10343d187a617dc1e8445f8b1a12ca1aac58328e907161aa8095038a117c8eb8d6888bf0c340e2809506aa117c2a3853b1bd9151e0e2809506aa26441518dea8a77117c0e2809506aa26446f583d3054e124493e8dd2811b02344ef44db815e2782103c20704e1117e1aa81c5012a0f746f885572412482c6b487e71042017ca268de4869f38941518e1e85f7017c6bb41c5a27a48ac22f82fb038a0d3a22fc1c505f6476410e845e899317dc96641c589920bec0e2948b09b60f4c8ec821921ae14cc9dc44db80be36520e2c1c500d5134e28f8d0c89930bec71b83dd099247cc74544c985f638dc1ee9265038a3a5222fd22b1ccd0d3e02f8d90815b162431640958992117c1ea84d3015a522c04a91d7069e08e497c409588be132404a84da89a7117c09a84da8993134c22fc4c900be117a267c3d71a451326a4589910992117c26791d71b81117e22f84c9004612ec03545278db217c2292c4790a0a417496f4523803e12ea27ec01f14fd136e22f8b97146a136a27ac1790f6913962c78a1289b7136c5cb845e89b701ac272845f2646136c27a91d71b4513d626d845f23ae362c9e0853f1b4a500c1518da089cb007c53f845e89b7136c22f42118b12084415344db84c2134e03583dd074a0fe2266c5c30b8e1ac4302445f87ba13244c8845f23ae499464d804d0999117e26491d71936117a0bfc58905de0fbc2e3822b067a1adc249817f0361117e1cf899100d60ecc264823f224a0f7422f8d8307f24e843f087e70a66208426982151b85134e3b0811d07ae162451082a70b8e371423b833706fa1e94084820b16f5133e1eb8cce899b370419d8dc289930f74932899107ba4e848eb853f1b223a2425bc01f132912d61d989d88967125411544af87e2310a251c5fb1e25071e1b891c4806b004c01a81c70351128602f8dc288bf26446cf445387861dca215c2a3061910661518d748803145c2868e2487970f2c71343d18b1243aa056c0ad2539025604a913481b7029c06d43cd8d5e38046b143cb809a01aa1e2c3d5077f122c1f8822a877747d425f43b58b163c0a1d2c7e10f820dfa1cac5170a1a3c021c9c6b519e10e4611582eb22310dfe35d8241027252d21adc5170a1a3a4a0acc15902c5062612c818886a7196c32e83a0869f01346e6434d8b0e1e921a2c00b23910cee1eb82390152320219cd08705650cd6194838f06c60aca196c3ef24b63cdc115431b8bf64ab217dc22123b10be627384f10e49068e2f880971395003e00781a285e7003c2cf42ef801e1642176c00f0c050ba600784b281c7003c07142e7801e15e2172c00f295d0b0600784b481cf003c07342a7801e343a152c00f22610a8e00783b48543003c8a7428d801e50f2144c00f222509d6007920e849f003c7e84243801e3c32115c00f07a10076007801c83f71e1c67341cd85b600dc97341cb892e52dc4d541c58d76071410c91d8838b4ed43f08840837f02f497241bba8a60d3c3508f03098106e620d87fb0f821e9425790790af646f20d7ccb7241502e605c841881b7003c97483f3235600cc00f90f31fe63d741da81570596036c1a241a58fc21e0c673419b881e4b920c4c66321c9061e3688aa4830b45642ec41838462096405483f3097105ce24591f682c705e4111857f2586520a0aec475018e11ca0adc583049610ac8484159854a0a9c394411186de17a47b940fd83823e1a06ec6af07a6528c10c8eb109920f3c40140d982ba058c0af815b14c9031e327906c818711f47f340ab8dd61bbc52c407380e607ba049c00f06d60ed47c2408d801e07140e5801c80f753047a9925880e3003c82a8cd50dbd00561ee80151081019e0908fba8037290c39340198cba0a8c33d86c710a2214c40487ef0a4610b41cf8566801f019c007801900ca023200cc649011900563e783a4801f003c00a808d0032118c5684019833601ec03880150f5e003c1ca83910e4e1c8c33580190ace158c16886cd204900664ba8ad712f9005603d8019003600540b3816b114500560cd807b00e2005438a801b003203ac146401b83360f341e5807b002a0624040865f00e202341c8866b204a1a3c1d983bf001e017c03583270b8d00660cd807b00e2005438a8189001e1b94046846908a2117444b888d1132223c44588890c7212841608675108614e434b4015801e019c1c8808d06a60ecc031801900f6003c13a808d06a6005403d819b00e21c8449a800f02d621844b44015811a019c1c883b300c60d4c007801500332254447857311010056046819b06a6003c00a88e7096e262a00ac08d08ae0d4c007801512aa256c2b988da802b01ec04683910766066c00783cd077e005449c8019018e246c19c801a803305944594015801e01ec13a808d0722019c1d9806308ae005441a8165100a01ec1a9800f083600640e682428033019c04683910766) (q (ReplayFast.packedGroup 6 0x1624153848d091e050220ec075015e0e7c1d981e501e227644cd878b25710cb6177832c82e30df428a817080ab141c70b404b8096005420e8055227a36d2025c5950095015620e801500aa017c75244c9802a44bc6ce4055802a1654025805500ea09b688d85ce80ab01542ca804b002a107410e90ff21ee1d2c3a38db50f2e1f0c010839b0a66153c299801507e616241cf8ee706fa511413681cf048a17bc259c52f047a06b2235c0af145510762ca90f5009501861be903880ab01541cf83b30b2a012c03a8261002a02bc03081fd05862762030c595009601d413080af073e0ecc11e924880ab10742fb8595009600542598055047a015c2fb803307e63ea41538021010201d41308589073e13241ee846b014a49c42fa848100c113262fb8fa9054e02042358a0924e2129a259d11b00ea09847428e7d23e204bc28a837d0e961d243cb877102e204f41598245043a09b202ac41d0b2a012c7d485f70b1216dc25985210066015c01083bd01020e7c23580a1014a49bc24080610bea0dc402a86df0c42183c21140618a5e159c04680e317f1015602b808100aa0dc40309175235a06aa240c149029a015c240908689670ef4040846b141249bc253c15502a6015c8ac84818e6e4f4a235c39f048a3e0c214c21d21fe1d2c3cb873104d615cc2b792e31759107629985951f52012a1eec3f30bc60d3c05043cb859a197c6a29271094e0e8e10e89dc80c301940308a74874327741348c07177a30221bdcd0304550ce613790548097012c19c805f002a189a19cc04b00d50bce203840b08d5061e0fa819505cd012e19c804b030e0e82161c37b05863672172c01d0183103c060418787ae162400a839f0482288469183b305ca008c89281870bba2e2435b833d035606c4338852f171e15b45c5418787ae09046918777030d0b960fe8b1506f60b94161c19d1b1d061e51080151416061c8c58ea51a623b9c727834d01e20df41618ee0830f0054172818705e50e8600a8df704b608f400a8e0f21d237dc3e4874120d2061a1bdc1e503c239921a9c1e50d3d0d3e1f985e300e20dc4809434d854e0bbc54d404b80960ce600a805f0c4e017c00a833b021333246b7404b8212005419c802d002a070c0f2804b043639f2025d18900950ce610c82e504b60ce41868db8867308641eb8d230436363a12dc19d1bd10426084825a84df0b547c38f9a821300b400a833900d60fcc0168015224a16241eb811d045611dc510918b1d4a3b9c0f2912706fa1cec39f8a0b0ec21e5c7278109040a09ba19ccdf71c1e106c867425b802a096c179cdb51936383a12dc219002a096c172cea91b3a133c6fb425b8432061e00a818719520a343bb8c82830f00540c38d6f1b72008c8748a2109761f146de8d811e7e14548304187802a0e7c0c3825b0a2a326c70984c91c2d096e02b812d006600841f982e50782326c70984c921d2468c8e791671c2e1f1c3e28e110d2237641be87970ee217040a78175141203ac122863104de152428081cf089601ba0c3c12d030e0b9464d8cad04b603f40ca802107e60f0c64d8e130b5e459c7cd8dd905e61cda0c3c5150a12061c6918e131422385a0c3c3f30786326c7098e171c2216bc0c3425b825a096c172cd231c261f44153425b87e60f0c64d8e130b5e43a48b38aa50f8a3cfc8b68dd91c22053c12d86d5055e26aa12dcc9b0276204c70b837d078600cc01083f31c2604ec2a285430b5e16e4874814f154a1f1c5048bc30d7e1b543fb825b22ea1bec31582af00de199c89981cb08ae2932171d3631b8d08361f98c6d054d082e2c68f02840f0b942ec41c586261a3a0d9d2c709160e4c1f8841f223208aa04acbd10141023e42a8abe802b47fc00a40318d42451200ad48b006202540478015009a151c69c8e22802b00c404a83cb0366075c1ee80150062071410386af047a4f7c4f49204840f18140f1c6bb14d9075e2999396836700c400a809507ba27a40a3ce2324fa37840a2c3d32731023ea45809500620054013851909160f2c1f883d307263fdc115911905d6107c9634031811e051402f8031291602541ee8e211aea47449b14145811e017ca458015012a475c20c408f80d600c600a83d3004e071401885f921aa4a242a285430d4a29c2018c3dd07f21f7c04a81c5002a0a8c1e9808f054e11dc247848d09221d7493e803082834b9409fc23d290900c62c283dd07f21f8413887df0f960d4c3f187e70f2e005401381c5012a37546468c910966051497283d11bc60df410381d70061023e3f387970fc21d843ef83d3093e009c6fd8cb9054e11dc247848d09221d749728ddd07a2047c1a78109041608348024015a3ae0052017c51d011e11bc3379158802b025400a89911ae1005600a8991073e017c04a8df910821f9c41083f1038a0f7410a8e1d005e145c70f830d0da216242fb80f3954a153a017c09507ba017c6fc88410fce208410a8e1d0fd21dd43ef87cb0e621e5c3f087c1061a02541cf805f1bf232cc65781c50042132c1ee823d07324f8429984c91c3e0df40178ddb1f2a05c40ba813d027e050407982b3048a09bc0eb856f0f4e0e843f9882a805f14cc0a782b3048a09bc0e7856f0ae606b488192e30a5e072c5ff4015802a02549bb8e18802b4d8c3ef87cb0fce1e5c04a81c50fc214ec1ee91a3195e) (ReplayFast.packedGroup 6 0x9b42cb801a86a717e41f5825909d23d8c8e2828586e24842136c05b0b9e02e602d8067000e02e470180071e3236a2084d0fd2245036e1308107003502e602d80670172036c3e68df70436336c6b740db80ce3c6402d80b901b631ec00d40b980b6019c05c810881b70b0c2b68d9c8173019c02d8f19096236d202dc00704da02e402d8de701b60a8c71685931ce902e602d826d0172019c6b4835906a637942c482a31bda0f7c1fc93a10fce14cc3cb83d11be6521410c94448173016c13680b90b120a8c14285f709b60864a42853307364e843e483df0e9a43fc73444db80f247543a283df0fc24024749441987be142c992428587a616244da426d80ce001c13682851ada106488d8d9a88331f3402d428580ce0a14136805b083235cc340927d1acd10662ca8418895b02bc1d643598172016a142c05b00ce009c00d826d0d020a8c1e982a708ee27346d08d851ea209147b1813d1fcd09b613680071e32016c06d82a31bae3314703426d939a3c6402d802700360a8c0ce8dfa8173009c00dc3eb0b1217e492d83d3007e1edc12c82a7245e15747b1848d051241f487d83590c861714142851f0035016e033805b017235a469e8d908173016c05c8deb246a016c05c8deb000e39cc033826d1cce4c2c1228a511e9d09b605c805b1d0e001c7398deb04b250147b18e8d029e40247208e308173016c69e80071bce02e42828479095a37940f2806703fa132c136806709b512b61f585f904b23d8c8e2813d0d7e155205cc05b1a7a001c6f380b91bda019c6f2930b007e0fac0fe81e5086e0ebc05785df13c102e66f683eb1926325c2fc8259280a3d8c8e28df3027a053c27684f30a2640246e98c3d0fc211f409187fb0ec24f849f184ad216614d405c457783ca15da2b5cc032615016e8b8805a89d317e41f584e88aab0f7c7d383f689d309641538f6309e2471226ec4e90a4102b627983ae80b716440338d7100b607840568df92616091452893008857109426e426d8bee089e057852113b5085e10b87e280b709b402d800700ce3c646d5405b84da019c215805b03c207f405784b480b7001c6cd911f0e961e5c11381db00b651146d9442b9e32001c2c08dad280a36cc20ec9a723e109b60038e0500ce35b40568df503b207f41d98c8f169214442fb8e0c815b498c3db405ba23e1d143f092df1b5a016c05642178e7a46c2033c4b700ce09b406d82a3083a085c717914d1cfd085e20e911b083a019c02f8e65044209b406d806700be38ec1518ea70286107410b87bb08ee3ec220ec26d042e019c06d8dd9054638440a187bb00be37dc654848d08ee508401983f3023e3edc78e876b076215ac7d18043051210ec2e6841c84db10ac2aa806704d91556215806700be399475284b18a7e4e32215c21700ce37a4707853f025a41e420d87c51e7e43348d28e10842f019c02f80071d32380c73882270856036c1518e47042e3b12215c067000e39c402f8e991c06089c76191f10e961dec8774067896e019c2c4842b01b60a8c2aa85871c66048495284b10e8a0d6c94d458787be161a2aac2a301b6374c93e8dec8857019c2aa842a8c030f7c8ea455580be18048d28d3d1d0e0f7c2aa4601a6ee37aa215c00700ce10ac6f38d3d1ce60a8c73a859f87be4912215c05f1cc637942cf8e2b08560a8c2c98e688857017c215459f80be036c215ce6723e60f7c8d28e6880cf12dc02f859f0856446c03345cd884216242fb883f0a3e055c2e640678a7e44b4a01806702420a8c71f45cd8066017c1598bc322be45d43368474875b0eb404f442b8856469421590c30c021f0c3f185cc8c0314fc0ed8f5f0aa60ec43ca442b8856446c02f842b0b3e001c71c9297254910ae0038601085616447024601939a381a2cfc0070c02469406d805f21861f243a6819d0b3d180606d853f21861f243e1874d0fc6180488d94031faa3862300c05f0ebe47c42e6c05f2929167e74d91f11be916462898c8e8b0f47549d08219165916160c083ae8b034ec486145798a2e143476c425b8836096c9c6456d844e447c3a5877b1365156683c87ff22d5155e20d8aa68aab29448ea453b84760b8201ac1f3004200d43e944c98a0e11e4a0f44b187a2206429982190e590f2e84580bd00390a7e11e93d284eb1a9c24e404b825a36d2003c0070bf21624a07804a84b74eb425840db87a614ea003c00701b6012c011823f2519036e06d858900960f4c13a40db8796005402583d301b614ec6ec40db802a0f2c0258e11195237dc0038143231a047c78e876b0ab21072003c04b07a614ec1e580150b12001c6fb8e651c760f1406d84c9053e3a9a003c3d3002a162412d8275000e363c73f8e2f20d20a7e542873a800f0f2c12d8007002a0e7c12081fd05860ecc14f4007802a37a46b78dd9005a41a4003873a84b70f2c06d801504b5151e1209330883b51ac70b43cb883a012c2a38555002a155c019842b051a0f2a2acc3d3054e123c1e885f70a86151453843cb87a60a9c247848d00ea162435d823d027e20642e292e507ba0f2a2abc01507a60a9c2158477092239fc8b98e2e845b0f4c35d8145045a16fa2aad11b0a8f0054025858907a609d47538fd70e863c748c68e3b0a771244153441d802a107489e8d9c895b145434984ac883b446c0258015083a363c63d8c7d07a6)))) (q (q (ReplayFast.packedGroup 6 0xeac1b3801101360d1a113c827178a1df41cb8ef9044d085e00d823d0b82019c0cf865a831b0ddc09285e1271a378a033c01b047a0fac2c483d700ce18cc10b864b1f3206341a5834313c602bc78a426593f228741328a02842f006c1eb80670c6608f42e083eb0b12496c057867b160a0c7410b83890d9a4b9421988830bd2485a2c0c50d292d085e29985211f0a0d2408e865d042e01568968054863b16241f5867b160a0f5c03380af003608f432886330b82496c1e08a150b020e2417086850cd210ec22b831c8d0b18cc1c482e1008202bc11e86510b821c744ce843b063b1044972868f062a0aae18e82aa8b0302bc29085808cff1964520467b87ae019c057801b047a0d2c086c3430276043478a4679989a312c3758bf48ceb087402a4067803608f42e083eb0b12496c130810700ce07c40e382432972010406f827880cf006c11e85c107d6162403390af0c42196c1c5852113e217c413e85819482196452b86e914a9019e00d823d0ca20fac0338261020e17042a285330b12496c1eb85310cea196c1c3838b0c46148433c86770b023e544e483768cf30fac92d8261020e19e411d949108dd19e61f5925b01ca0e9ca53467782760c747d7467580860fac00d823d00ce0984083858924b619a41c3865a8cd301048d782e08cbb02bc520465b84b2451a0cbc5e3032d155e2ab8ee088ff178c23f90548cb33be44e7448787620eaa0cdc3eb007217cc0108487003a066c89140c1854203048914657a2ea0fac01c85f3004201bc7d1819501ce1cda084c3eb007217cc243810885cb00fc17282a686ef0ddc1cb4651801651f2325cf9905fa0632324c6e7189917ae1f5809f120217aa323ca1d14a61bbc52b46419f9e08ec22880428c7727b437a89fc8097010c025463980163422319c027195243d46974631882611ba317c40b080e11ba0cbcbeb04ca2f1a007c01b032e404c071800e8c5b0fac1b69478801f16dc00780c1054d02ae9d180ab1362287a313cb6916be2d6230ac49519c502b61f585db0159183651686e7146118260a68bc28c0728145dd8c4f0dd62fda2f9c66510ad089e29080af044e286413489f48bd702041f592171fe6177c9e545cf9432280413289f4888b11143ca459d87d617a42ce8405075d06363c5818d04010db61b8836d0be1173622b83aa831b3c440c6459d8c963df21cbce17271a3b9a12bd12d072e383c8d08e1080ab383c02a8e10838f17e41f58257038e3d8a2c8c2590529160687e81148aef313462486ef17e915b61f585eb074e14022aac4370a01145622b882c8953085c5268377a25a38949d98e1e848707c40208242842f085c2858505225a387a10bc217225a386219dc5890bf2496c119800b002e02ec05f81a903624b940f894b9264e12a210bc511271a3892033c5f904ae019a049d4b90351019e8e283650529012e9e380411f45006e003858900ce006c10b804b06760904510854702721f3435d94851d96016c0fe82c30766024c5a68b4f0dd61b9c59b8a8d16950cee0258217000e3b0c003804b042e006c5108ecb1ce2019c6d481e106763a6410d812d01e251142ce83768097006c02583d72246123c2c4939f048204e435d948509b7016c18b835b80b60b1c1af8f7b0695016e1a4834705ea3dea025c067042e016c6da8d8f00360f5c89184771442012c6de85150a7e156202dc05b042e006c5108e851cfa0f5c8918477025a1454a0f405b842e016c0ce81c2842f0d6c00d82170546001c2c484db1cea0f7c12094850a664e8226dc35b0036085c15180670b1209043e6948503fa14cc1d984db282a4e8226dc2410f9a28840f0858116290d6e00d82170b120a8c26d824114425214299835b27c113be7348cc51c55136e033801b042e13bc2c4802709b64e7c151819d1b4249f46be44ef80ce006c013821709b607f42774445888a0eba277c5890482521429981391442009c26d81e10ada078410d907515261dec39f87e72296059c1fe44db87ae448c1f582a30b1217e411c89ff24b6206483e855d18d9085e10b801b07ae019c26d8d910a2613bc15291671af513be6c8812d1b26106c57e44db80360cec10b8a2100ce1d6468585551d190f4635b85c6842f006c1eb8067000e28841e882a509b6085c6d58db31afe14448b3421789b6006c5108067000e016c10b8ed31a0e3a6c28b837d0436400210bc2171fa9136e26d801b1442019c2c885cd1b89136e033801b07a20cec0fe83d70b120fbc115849305de28841208027284251ec82485530aba18ac35b85c527be177c2ed8533215e190c7b184ef09ce078423780eb1e56013c04e873f0efa1cc42bb43d180ce006c1e88a211b96323a1e8c01b1442001c26d83d11d9a3b4c10b85f28b0f3a7493e8e3887a3136c00d8a2100ce001c1d9833b03fa0f440ec85210a262d0a26dc01b1442136c03385871a0e3be498445cd8a2e323a2c3c01b1442019c2908a210a26136c12081fd03c22c642c0c21b0adb1df42aad3072011136e1eb912307d6288412085890bf2435c4ff8c6d0d6e15742a643d19d36160474e4359807e09b63ca844b075d02e6931904880b70cec00dc05b017237a40038e7104da1a04717812104da0f4c153847700b6019c00d8007017239c41618de91b1e39943408e2f1fda04f46018f62803702e402d80071ce2) (ReplayFast.packedGroup 6 0x3b6057813b25a2115c51540418032006c11e85310b120104076810f8b86171c04086b70d4e043ca10862a821f124c84c40ed8082015400c80ed0183006c08780c081db0064020801b01c318cc060d421069902f62498a808083015400c801b078202f42a78041015a0e3c1b18838815b0bf414f4041817a006c02a83d70c6600647fc83c1047a02b42d980c1008220e40a8836901bf04ec1a340c187d60ae490f8f290bbe4c2a056c3d700aa02bc00d823d017a18cc00c8ff9078214c41f585890b821adc353862b087a08ec27c836d015a0b840a580d2815b00641e083eb1ff2006c02a83d70c6602f411e85c10d6e14c4353862b087a13dc11d80af0a9e035c14f82b91ece487c237859d018209943be404187d6010421b84f9015a13da06bc8270c8206aa060ca4114a61be450e40bd80aa0f5c00c85af017a02bc61380d2817b10dc00c40558032006c298858904c217e4083805521aa1514196405580360064130810701ae01541f585890bf2496c11e8531078203042e0915d0d6e1a9c315843d0476071c02082e10a2a02f420840c180360064130810701ae01541f585890bf2496c2dc81c701c20e1c02080c1202a10dc28a846504760b8406f86d509da4b9405e90c481bf0e1c1f585890bf2496c11d82e10b720f0406b856d01be052c20892e505561852070c3eb0bf20984083801b047a196c070819f06960cec09d40d787d616242fc925b07ae448c1778a9b21a9015600c84e900360064130810707820fac2c485f924b608f429880550b82457435b86a70c5610f411d915909f1015600d801904c2041c0e383eb0b1217e492d823d0a62151402a83870182035c07686d50c560abc21e8243110617a414b40eda4b62854a5589ca81af006c00c83eb0b1217e492d8055070e0304069cf95027626fa060c261020e09f49828f6280ab006c1308107038e0f041f585890bf2496c32d80e103420654a5c80df01ce13e200cc01b047a015450885210031019e1f58043075219a200cc0550582066400c801b047a28442c480c1224a008c891811d066e1a0c30d85dd24260b942998a8d032a034c32c80670a2e09a40f28b690dd21bcc5b540d381a64f844e740d38c4e4f8413481e50385030600d82c100aa066400c823d14220fac01f86830959006600d823d00aa284429080550582066400d823d14220fac2c480ed0efa00642e185c70d6e1a9c1029123093a102c11d862f1ece06ac832833d075e44942ef8125015e26b200cc01b047a0154508819901da0fac2c485cb0a660aa406086a70b5a127463683ff0816101c2b0818d1eba449419e832b0cb218b49e185f1012e2c1c61b8bd9187a2fd46268be30c7e034c1a88018818301540cc82a9003608f401f80c10c42103c15083530685030600d823d00aa28440cc854505520c7401f849d08461a341a182a101821f9406b846e86a7043418b42a980aa448a0ccc01b047a14c42c48a0b2246508424c849b0c6643f497283d081db0b0400d823d00aa28442c480ed0b86171c35b86a7040a448c24e840b047618bc7b3829f0356419419e912503310a1e839927b133e1be452d40ed8582006c11e805507d6162429983530d221a9c1f185ad01da496c9729123081e102c23b803f0c5a4a8c15093c3062e17c41a0811d02763d7404b82a90aee11a4143435380aa006c11e8a112426448c2a282c108fe0c7404e81a1032a1e2c172431d904e3e4c1a182c70d1a0c5a160c01b00aa4a2411e8a1106a50aa628b850f0aad0a1e5fa8b0702be2a0a10bc21715a903861f585890bf2496c13081070036071c121865a80ab006c11e83eb0b12015435385b90b661ac4070833113e206ac50a85f105fa09dc10040e180aa1ac42d9858901c218b490842699b6e13246da421795c61be456040e187d6162402a85b324b616e435386b707ae0f0400d823d0a62285407086330c56085c21982270f163e645d1921f0756115c31c8410844f0f0488190650b9a104210bc0e1003608f402a86b70b721ac410285b307ae02bc323867e840b209c33881aa834f019c33a85110a16087470c40e18b1201542d983eb013709642f84055803601542fc80e10572069c7df809a837f3e5495041a780aa17dc070882700360ae415e85af0bf202041eb823d0a620fac04d86610bc6176c7c281a71f32220c057820509ba06fa102c65900ce145c33a863b13f506fe50081bd93ea081450741a78cc20fac8328f6f075e10ec21982e10dae18aa04dc0550b5e006c11e858907d602042fc80e10572026c83283d7033302bc2f54125824a04ac6f1410d86d251e204ec9dd0c06027403383a104d22eec3798c0a81c301542d785f90bee006c11e81ab1f324c4c02a85f9003608f41a583d7015e043204dcf990f16080478881bd0be9019e0df85070a223a9a02ac3c1003608f429883eb0b12496c2e0854500ce0aa415c8199034e015418c8b050582010400e809b01c2089c1c741bf9d5e142c75240e187d6496c1c586230a4227c4310828708de038492b94a68137162492d8a150d1e06fc1704055803608f42e08067034e06640cf82b9055214cc1f5858924b60f5c1e082170136089c7c28827068e047429084a906ee015452642278d9a1b4c9728041003a02f4206853a81370aa41f5925b142a17c417382270e461c7c231844d0cd2)) (q (ReplayFast.packedGroup 6 0x1c2c480c107e6148406b8151013a288c52686df071e3cac341862105ea11041a4811d08de104c0bf409d8b5e0d3a020c00f0b12036c020803701da018c032800f021a00d400382a70a4218bc0a8809d0d0603820bfcb7104ae381c57e8e0482133a646fa8d3d1d35010600785890082036e2d883f31549010600d85450c46209c003800f0a66010408685430b12036c1a140ed801e006c01b80070212148406b80ed02a33b2c7698d3d1c19052e2068018821b16241de85af154904262a2802126523e4c07c803300dd00de00d8037021a1624084813e82333b2c70686011db10436991801a8213006c0078037006a001c2a285430a660f4c069c2a7210a32947d48cfc806f003c1d980390036162401b85dd021100de00780070a660ecc01b80d3021a0f5c290811901ae0a9c30d80ec8233006c086852107ae08fc9098007001e14cc069803707660464330824f0d120bcc9724119843e03b45dd8bee81b70a9c87e80da821f1834517410d8212003c1d98038821300d405740ed9832305c3738c1481b70fcc7c2868d062e0b5412e81d08083346468e93b31a4100de00d85450a86197c31180370b5e16c415390fd063900de0078f890b1200dc2de820c806f006c2a28623104e003c2c493a5154a3e141a14035801e006c00385890bf208cc94493a50b820f4c92d85330a8a09bc55286df1f0a1884020802103e6148406b80c101b600d401b85ee806b006c119825304fa00d201bc5430a5e159c0d482db006e038622090af08dd036e52680d39d963b4c9d98ed88183209c31183428083006c00783b30bf24a241e9852101ae304a01cc52101ae289200cc0e70881003e00d8041051a162400d83eb0a620064340804101820f4c01c85f320fa4264247848d25ca171c842802107623c0c3958fa30876003c0c882e4801f162400c83d30b7e0fac02083b125d6177c2e3801b0bba00e401086811e36003c32a404180320a8c020404b8d063e6417e8f111591010600c86810036030402082d3058a0b3c1688777004e041c63d8d3319ae055c10080af03ca050c4e3404180320f4c00d853107d61624a10907d00360064a1085310182162402085dd015e1eec842848f07a616fc781804b007e17aa020c01b284214c42a280408183036c00c404b8cda0aec32a4041a10a1eea00cc019234a0102021c23d28720f5c0bf91248083006c020854f003208f429080d7008602b402580c103e60ca41c78a0106be06f2025c5890036010402180d3015a153c06b852100320fac3d580c103e6012c1b1901281a7449419b85dc8183153c11e85890356440c413833106320cbc2ee93df02323e5451d404380320ec400d80410a9e035c29080190086030407681f307d600e40848021047a50e42f9853125d63e8c07080d281db006c0f9803907d601949758fa301da102c086810f0b66448a087c5890c59043600d823d0b82177c08640ed8036008411e943907d600e42f985310296177c076810d8036008411e943907d600e42f985890bba404c240810d01bd03061f580430082006401c8487003608f401083eb287200e42f985310b120ec49758433029616842ed86a706264f7c34740438036010400c8021047a50e402b83eb008607d406040d38b82034c2ef85cf0ef9012e00d8021047a50e41f580390be61cdc0fa81f30a62162403292eb1f46012c21f814b0bbe404c1eb8a0b0bba09d4891410980360064010823d008250e402b854f07d6209c10286b70cda0304086834281c31adc35393da81a717042ed8602808300648d2801b0a6200642a280210082042411e8a1107d6162429080d30c4603840f981f5032a1a0c1c782cf06be0d9458285ad07d600e42f980210b120ec47d1843325ca1a3c4f389a881c3034c021836328f1035e32c85170a1e3dfa021c01b047a0064010936107d600e42f983b100864df2069c01b047a010400c80d3033e065406b819b0d4e0c4c1a140d780360a340f681f507d60302069c01b008214c400c85450042042400d823d00424d841f580390be60ec40218fa300de10cc3f2917525ca1a9c36b831303be0d0a060c0390be60ec4334405598921924625404180360064020802100723f942dc83c107d617cc2c483b1008619a47d1843325ca1b5c0e240418032006c16382c9004200e47f283eb0be60ec432b4019803608f4298858900320304087801b0182153c02a8019008202b41c784371465010600d805507ae18cc11e80c10a9e035c02080190a620fac2c480d301c2052c2d980af086e08ec10081ab20ca0af42f9862b0c2a0c5419181be8297162492d85c101db1adc3bf40e1847a0fac21e823b0402089a069c3d70782006c0608041003208f41f582b9243e034c2d9843704da176c514850081a7030400d823d0572487c02a82cd07ae18cc02080190a620fac2e086b70d4e18ac21e83ab08ae4b447ca813b015e26fa060c0550032006c06980c101c1034e020805500320fac2c483c107ae16bc0768b0501a60e3c38581b481a716241f5801b00aa18cc3258019047a0ae432880af01a604960a781ca81db16bc1eb83c1003203b421b80550c660fac2c48019029602bc092414b86da1b64280412584760fac92d8c4705c103b61eb80550b72006c11e82b906960d0c1f585890b5e496c3198041003203b497283150275) (q (ReplayFast.packedGroup 6 0xf5c86a8007001e186400680571f3a1a44290806f00c60ecc7cc921101ae02aa031c01b00a2035c7ae805700ca001c0078619001a1a44892811d0b120104031806f07ae43540478521047e3e740608197170d01be7658ed90a4a3b4a028c007001e186400686bb000e003c30c800d00ae3e740378051043216d408c852101790146290809d00ae001c0078619001a01bc02880d7015a001c0078619001a3e7414380c180ca02aa05ec0d7015a15da04ec007001e1864006806f00a2015c7ce8f99242214841d9809d034e02ae60a8beb0dde087a037c00f00ae006c0f983b3008217e40038619001a3e744148fa50c4a184421185211089015e00d8041000e003c30c800d00de16d40d58057067a4492047ce991d3a149474d405780360104003800f0c32003403785b520ca440c2d980570b120fcc15383dd006a0084124808d0bea09140d588270c9a186409f833d02a2148406b808f1f2a02ac87e4035876602bc01a84b4813b0ecc5c38b8f0df22dea037c041000e003c30c800d00361624037809c815b48441b8836f05650276031823d027e47f40d581510a420cf48388f95042d01be00d8007001e1864006829f1f01018e1eb8c7480af006c2fc82330b210106003800f0c32003400d85890a8615142d685b9065a001c0078619001a00de2dc85ad0b120fcc153833915490036007801b0b1200341f780370bee1b4407940378036162401b804100dd00de00d80412512015c01b800d00660d34a3682cd071d010602b8037001a006c020806300db00cca368069815a0e3a020c3d307ae006c02b8021006e00341f7800f0b12150c2a2810d0b7a16bc33086d90daa4b94020806d27361944019808d071e17bc09282ff062e01a41a480970ced01b602f805680c717e411985c080af006c006858900ae01bc151800f0036001c29980c080af00dc00683ef001e006c2c48057006e003400d80630bf216bc2db81ab20ca0bd4a36838e80c7006c01b800d14da16241f78b0524b6003c1d983d70036151455286230daa4b94218846b07de09643db8f8705b60b2407d85d909da11ca02bc0570bf2012a02bc5890c9608cc13b81eb2212170201bc00d006e17dc2ad4037801a01b4151801b00c6162401b85dd001e001c0a8805700de17e41e085b7013a197c33080db19f902760f681f5006651b41f78737030a456421c85e30a01015e00d8589006e015c037c23d0b8d015e003800f00da003400d8589006e177403182a3006651b41f783c10b6e015c330926f1ffa025c04e405780ae45d48818033094e0a7c8f682e080c7006c536803780da0034007801b000e01bc02f80df006651b42a2854300420fbc2c4925b154a0cb436a85bd25ca010407080371fe6519a01bc03328da0fbc2c4925b154a1b5497280410862150c2a2832d0b7a02f406982a300c6033401b82a0819b194418480cc81c3209c22e8651226501be036800d001e006c003805f00de037e2d785b1069a348c32f866119fa34b406dc3a3194901be006806d006651b4151801b0a8a150c01083ef001e162492d8aa501a60cb405e86d50b7a4b94020806f22ea05f400e8431006f102401b40d38b120f5c196406d801e0ecc00682a30036003c003858900da177406985f902a202bc50b837d0211034e00d858900da17742e0823308d501b600d800d0546003c003853300da16bc060c34d1a32390c696851127c101b600d85450a8600342c4832d07ae16f4235800f0f6e03f42c84035944e06ac41385731459003600d823d003600d42fb85c124ee16249d2925b001e09bc08686cd25ca03040208021001a1c14385838900da033400b814b081211ba066d25b04de0104010908b00d20a8404692e70bde0b8404b843501d101b60e69174808300840fa819507961cda006c01b006a17dc2c493a524b617040079277021a1b34972826f07ae509c40c800d019a00dc22584510e4d00de20882af0081003600d80c1004200dc01a85f70b124e9492d85c1001e49dc08686cd25ca09bc1eb9427001a00cc03780d30e4e116c22780f900d9034e00d92e5060e118422a806d882203dc157915f02ae404a006c02100da003484540c1806a17dc00783b3006e49dc1eb846a80830c5c06f4037806a17dc2e0801b001e0e2c32d80fd0f6d00d6020801b006a08fc01b83d31a4500d601a823d003501c64138602806b01041e98035001e006c00385890b8e14cc2a1854501a5010601b801b192a006c11e8041003600dc0108035001e001c2c485c100ae4f4401980710142240404f82451f0602ac8ba806903ea2b241738193145102ae6528cfd1a3234746908429276501c601b8033008200d400d8071015a1eac1c783631e1d01c6003800f006a010401b801b0066170403886611f0a178c7878347090204ea038c15101ae1484301882701564f5403840ab97562df43758ba880e301c410e8e070992381204ec1ab104e02ac0a840719d3237d45258fc880a338343be821d02310106007801b0b12150c02085bd0b620fcc1538a7715490106020801b006e00841f980331fe60284480809f00a219848ba818700d1014601b804100361514007800700e2148406b805102a101c601093291f26172407c91148083006c2a1800f0b12010404e85bd0b620fcc5118070813b01047c2801b0a8a150c2998035001e) (ReplayFast.packedGroup 6 0x1f843a287830f8203cc6fd8ce71bda075c0f14061802a145c75c8e231cbe3b5c09092a51f921d2c3a483db0f2e1dc401f821d00c102ae08480ab04720f4c07382390d76503ca0993230272016c1ad85d2821301040868e111a6a02aca0981091ca20484999410984c2041c11b8108821b02ac1e98261020e010435d8237281e504c086811d0f620c3c3279119025632e2086c007008202aca098533272e504c299912d1c4503f63f0920a81c30f4c35d8237281e509c1dd40ab8dca035c29080e1015503e6091916b22ca43c2074cef70eb23722055c6e501ae010402a8ee11c2208dc09791f11e82096a02ac007008201540558e6b1c3102ae0208007015a0156711841d1ded0106055804100aa028635d8f4901d2197c0934055808202ac02a80fd0d860f9c05086bb028a358422c80df043208f409380f9090a0432093c6e5059a0b643308119871e2f1206fcd61028a1b9422c84850d760f4c003835702120d745e240a180aa02ac02080fd01be0f9c36183d3047a028407ccdf701a637a2050c5830141037e07e83e70d860f4c28793310af603e4050c3e70d86143c06f80a11c7503f60038eab1a7e350470a80fd1caa042408bc219021b05148fa822c82130f4c35d8145026e4cc42e0830f0c9e446207ecebd0eda4a92020c0ab00aa010206dcca71e2901065cb94130a66503c2c5858d04c2041c28780db0d860f9c026804126de03e61268dd880830514a5980411e064a8c68c40df8906050c25240dba81e162c2c68261020e001c6a08e151e0605148a68e5481571b94290850f00aa001c06d80df0d8602ac1eb824106ae3132055c0550dca148406d800701be1b0c28780ab06fa3a940538df681bf143c0038ee51d5611e41be80df1a2a385206fc479000e35041eb8241025a45b42ac87f90a663c742e085c3231a1adc72a8133056e0c7c55f40db8dca14842878055000e08dc06f86c301b5037e37280ab189a0dd47cb9345149a2a6414a40db800e468c77240a7a2d24e3a02ac6e5000e009c06d826100aa0df405386c301be14842a380e91a3e0b3416c838f1809029e00a8055004e001c05380e901ef508469440a781b60df402a83d704c2142c37280070a4229045fa8241014e1a0c5d293630fc21fec07b8a0b00df049c076806e81ef3aec583814322da396a076c7ab06c241ba02ac0db07be03b49b187e710420154361835481e70f4c03c8077043204742e09427267501569b187df0fb61f843a2826106fa00541ef850b000e43fc705805500360f4c00386bb23f602bc1d892a3084a110ca2e93851bc1015637280ab17ea1afc35d8d6100aa37841808143071e0d8c58340ed81b61b94003852126c6037c3f086c30e8a1fec87f916d1c39036e1ef841901b603b40798139048227a43d840f3800e37fc1ef850b002a0fec0668df481db036ca50941281bf142c37280de81d3151c09c824123ea1ec2073c13525f1036e20c850b0dca001c29080e901ce3acc06d8dfe81d3142c37280e70a16038470e875905f5039e36180df989a02ac37090e109f61b6c7cb837906e22f8c3398a4d01be2c1a070c0a91481037e0a1815f109e005454187ad08aa11843f78c3d106230da06dc3d70482348c3ac8da4819b0fb401f86c307be142c3ef80c70bae1f6c12285531ec6138c1d740ad825601ca050c3e70d861b94003824b043a033405080ad090608f471740d384960282066c3e702b5031e1f6803f0a160f9c36187e70fbe175c41087db0aa642441d783b9085503061258bce817b154c00d40ad86ae2eca050c5830142339a055cc4d09f62fd2050c7890ba902769e08dec811f2cec5b18b66811b15dc48386f90de23172037cbcf04c62d5a036c569105101a608a8117064a1942032c5f327b60eba031c9e1143a099c501405d8dc21b6c163860f1f25015e1f9825d0a4d0146a1084708097147c1e6404387d206d2018c48f0061010633280c6806f0f4c57f400d85a2003201ac49322a5006e1f68358801f0f4c1c9400d85b60172003c007001e186400686b1000e003c30c800d003600d401b8337224900de01a8007001e1864006801b008600dc020806d0036001c0078619001a00dc020803500860fcc1908589076601440258056806f006c003800f0c32003401a8043006e018c02b82fd0669018e1f98589160a01a202bc5b523d50146325925880870fcc2c485f904660964582925b066212e42f8828b242206ac020c5890a8615142d685b9065900d600d80350046010411f8051000e003c30c800d07ae449419e81ab21aa348c0378042806b0144151805107de0104003800f0c32003400d8589006a0084019806328da015c03285b305de0a9c24981ed03ea186404786b70119023e68c8e431a7a3292046c1850c563e0c6a5406583da07d4019946d00c600841f7858924b61cdc8ac8185188e0194414852f0bd2039c280823d23f9015e02b85b50b6606ac88182a5067a02347ca8a9c80af12cc567403580ae01441f78041000e003c30c800d003616241d9846b0b6a16cc22f822b092600d43c58f9900de1adc31580af1a96157c7c18ba3243e0282037c2cd05ba0802031cf811f3a0a7a02bc05107de16242fc925b003608cc003800f0c3209643db859103821c3c0f8818480a3006c028804107ae08fc8928211003601040289125023a))))) (q (q (q (ReplayFast.packedGroup 6 0x964981915d00a103d63ef820f0d8a175a077c107045205ec40b94211c4603c47a39265242a03cc12c87bf0f9208642008f631e3a1d042fd813d2042452c0278ddd1bda073c0a493032779031e66e920a816f031c90540478092041c00a8047016e38246928fd70e8a1f8490590091db63b7412c85fb08a61aaa05bc015102e05ec705825901e23d1c90a80f30f92086428b87410319011e02383f10092041ca1080b701de4ebc28c81bb086e119c1b88c27027a04ac89680770a661d0c3a28f1d0fc203d412c930322ba061207ad30d1cc103be05b804901e203bc71382591ec604f40a78ddf023e06ec3688e290a2e1e7c80440ef87e20f8428c81bb086e119c82486bf184e04f42a9920b1bbe1f843f3811f016a1d8441092ff020902de024881702f602dc12c8f63027a053c0dd86d124ca3d1c07987bf0a2e3c748108de2816f49947a380f30f7e140c78e843708ce309c09e90211bc1011e00a80b7008e382478c8e76816f00941f88049007e02dc07a93af2092060400e80ef04b23d8c0a7812b0fca01dc0b987450fc23c648048e9681eb37bc0788b6f0736426c8a540b7809200fc01283f1102e05ec05b82591ec641245b7814f03020e6c00e87c30fca1f8c0b99009268e4852023c015102e05ec6f38ca3193e011a077cf191d2902de6638df11986011e11181791e7a02dc9b487c70f7e03bc07a804703a61e1c0ac415b835a1cf494a40b78a823cf411191cb21461f1c8e181b700521e1c0b140919dee001c77a40498092005405b8091000e4bec3ac8ece812302dc024810726ee056c00a80a901223b3c7668f5d280614fc739409182b602a478a813d0122061c8df8f5d023a3bd40d3869a81233bec77b83d7047214349b180910fd204743ba8f22830f02a40ad818707ae064e96c81330325056e3ac80a9002a056c7678ed11eba4f04739415b87e202a40e680230462056a0e6c1c31d1603c44c9914a838702a490b8251048a0fc41f0818707ae41242c1855311d61e8c1154187a7823a2205bc049020e02dc7b081c325f63f8400a8ecd030e15fc0a68e49291a4d8a0e1cfe1002a05547b08187a26a00ec00980090152096497d8e43038646fc11894b903520cbc14940b7830e1d6405b40e3807e3c540bf83ad075e154407141c5807e0fb478a83ad01ca161407141879ec20fc400a80490152041c7218235038a008c0c3815b1da1061e1f0920b27421f8c299873d22ba061a0e2ccd30b363a2a0c3d1071a9902dea0c92648093041c05b80491a7a001c40b8187039a0f7c77a4187902e001c00a8ecf04b23d8c72183f3029e054c8248a4f0ac201dc8ac87450fc210dc8048efd0bf6147485b8f650cde0be2024c0b704b2001c00a81c503a207747b18513027a03cc65d8cbf1c420f7c9d992df0a7a14d43f087df0fc61f043ed873d0732061c13884150fb21fc4216802901de01220eec015000e381c1ef847925be1f848528e0883a3001c70d82291c3107169bb801507e6001c70d8e05209249947a385390aa60edc3e393e109fe1cc428185170b3215d470f86910cce3f7205bc1c5020e02dc69e801503a24ebc768936f0a6614fc74581dd246a3bda0eec233195606ac88182b103ba396c09592a503bf02d43a39057271507760a78c6f13560cf42e041d7844205e486d807883a34ebc77d41cd834e4c9205bc1c5020e4ddc00a8cb3195e38747028e1b07c20fb490593c1272e1f843f387df1bd648cc299853d0a6a1d4441082330b061d7420181cd1c3e033470c8cab209206ac2a982b10ba21b043d980b72716047c3ea41cd9c3a29ac9cb41cb8a660a0c2e041c7a6ee38720e2c81719a63d8470e4197832e35da0e1d1e71ce50706a598d6118c60512070c5fd0a3e03820dfc3d307da122c22f822b0b16146421b8f03258e18d20dec6bf0377146497e40d585b603520b1c1dd02c506d62e393d10be644620d3c50d1de9069606681ee834337fc0668dfa833f47ec1d7419b8bce3d4c2664199802a36c20cbc17b1ae9064e78a83ed007e064c1d641959bbe3314710419385b603941d7856511d60dea0c8c66f03fd063e1c39450831b013c70681cf0635061e1ef8505272905fe1f6803f087610dc1d6415f86d6046a0add2f3242e32ac82485511ea606b20a8d031019d052e2e381358d620422094c0b508fa048c2ac9079215a05847b84127802a381208bc47d02524944918410d8f0a339a069c6c301a5042630380070c0903ce29c93e0803f007c67c40e98a3e06ea00cc47508e6101400c40c19416396a055c5e7075d02868578d13084501be0d292dc80831b9402080ab00aa01bc753837d0142035c2908ee117ea09040968ad502660cdc9f885c10a661562037c0550156028428b805507ae02ac02086e5000e14841208ba50182148c505813301222b54074837d00de2fd2074c12d1d5d0306074851707ae1b9412083e101e60df45208bf501da0302079ce3f1d5e048c07940e987ae090469180e881e711f425540558156010400380551dd6384475380e786fa092c10e91012039037e3f380618aa6521a02ac0e700c20104055805507a6009c35d80df028a358409b8219047a104c187842108b2049c88c85bf0a66063c0f78dfb034a37b2073c0610082015401380071c46357c055811701bd018600380410156018402a86bb03de) (ReplayFast.packedGroup 6 0x4003810502b64c8c1bf87c90f861d043f183f907be4b3c748415b820a00fc1f68085016e011c0008261000e388c057921726c61f843e08399233a104c0a283ac820b508405b8027000e06fa060c64f0a990216000920b0fce20841f0923308264e8429980b707a6098400383ed007e1aec0a2860b010a08f49ef84bf289a02bc2a992171e2a0ebc8ce84eb0759021600083e1274214cc05b92330826182c0a286bb007e0fb41e98261000e021410c93df004a12fc0578f1523f61ccc0e240b7816e0864023800104c2165400383ed007e03f43ac8e1d07ae086c745802301823314048904903ca154c2a8819b1ebe00747b18533220605540d882f71ea903f600080dd9e0e482a05bc0470002098400383ed016e1d6470e824107ae03c406e94192102412439d819d03361d847458f631346030206ec0f107f21f8c39e9080816f0004042c3e124164e843f387971042092ca3b944c808f000410e8085008e01e43a287e11a76005400393631dae146c8048ede810b00040238ca1002a001c69e8ed0808f01d400082610ad500a60018001020e00a40238085016e35cc1ef92651ae902de042912b01f902160428d73000e35dc1e98237034a00ac6bc40858d7608dc039c007276a1f849b1920b1b91011e0148003000201cc0428d711ae6144c02340858002000c0148073016e00a4000810523e101ce0398d711ae6001c0428d7680e7001c06e8072810b3cd404240739b7e370c0d28dbf1b8a29aca0140298006000408380730052056c21b848b2566058c6ba8d790a7216ea0b1d08d279e373a0adc0290a3210dc6138197211a37346c381599c82482a039c003000201cc9bb80b680e710dc003807326ee35c46e183e1025613547e44073800e4ddc6b88d831b8604840394147829e3c52039c073225a29ac6e241058e8a1f8407ed08d05c503d69b18dc881e735b48468dae81df45a4850404787be011a06ed1f10e8a1f8404240cd82f636ba05bcd71211a3702042c51325be3f0c1fb408388ee11f411583e91afd011e23c91e91ae9000e03580010006011c9918d8b000e4f046d24047800248b2001c06b0002000c6cf8d6b000e36940238da10b2635f424883d3002a366c05783ed007e06943be91fb0d5e0ebc02ac137174d011e00380010006367c00a8d9b18ee0332001c0011ad647c43a387c3000636940038f471b45000e00093b71ad50006000806b008e000400380030efa18140204047808e00040038003009201541e980150d5e48cc209945f0b0e000400380030092011c1fc87e10f82430c041912509dd020e00080070006012402a8047274214cc91984130d5e48141e793df0bba021404181c4808f000400380030092005402a80471bea3a74055d3630a1a1f847e582191cb1011e00080070006012402a80af015627a428f86af242e00fc1f683d3000e2b8402340aba42e091400380490efa02ac6ff8395264902ae0038049241602dc91987e10342104c3a292a5028a38fa023d19d0759000e02a80ab078a16342c5800109160f4c0038015020e000c67e8519008e3c0c8ef40ab800e005402a800101563a840038d11019b041c0df40ab87c2000400a8055000637d428d812b1f92145c3be400380aa001c083800280ab000403580550002001c1eb87591d660f8405585811d5e0fdc3f087e30ec21cf4078918d009e38f45058d0a815700043ac805501e2005474d843707d2001c759803f075e15449e093972416399c29987e3004608fc0ad409d87e200fc21b80ab1ec501560008055013a37e46fd806b26c6001c3ef91691bfd02760008055013a48d4757409d813a01248f94055800202bc02a8df90a2603340798dfc819b000400380151bea0fa48fd904880ab34f402a809d800e01aa02aceb3002a3a6c01f932d2416390471e404987c20f7c75c404789160f141f88046805717f43578c250a3e1714a138e01097e14ac105400180922e5c02481070002001c015801500aa203404e857907ee1f843ef87450f821f6c1cc84131fae00542bc8007101a381c7058e0d0d863ffc0a28dd6813b001c40680150bfa03747038ca5280614cc77f40558056001c02a809d019a0e5497740cd81fa1d143e0807707320e6c08e84130a6652b204ed421000e17f406e83e107be3c644178e9080ab00ac0039037013a48cc2098147000e40dc20083f70fd21dd4919841307da50841e98055092231a411591190d6a2b84263801b023a179c8a88f6280ab001c81b840107ee0154066927d1bc50156003903708020fdc3f487751c4a377402a811f01e231ca04ec02b2842001c4178eff0a66500c04e8e2281bb1abc06e850307ee28347e5402b87a6001c24583f1045600ac28d80478a32003c1758ff7223100ae014801507a60fc4245822b0b16001c70583b30ac64f0490593971bce1f9c3f1853304661cc439e8c2501e2013c0e7856f25c62d12014c007000750840df4001808e005400080031daa48d47044003802a205c1148e068003041c02380ef01ea48d46aa8d591e323a3c87c8fd701e204ac0018001005600a43a587470e8a44b43c3873d20ae1f84299804f2716482c0e781e705620fe40d583b704324b1207ace21197632fca0193630a1a14cc3f087e30f821cf41cc863d032a03c48938417009e00ac0148b6f0a6a079c2b780f51c4e)) (q (ReplayFast.packedGroup 6 0x8aa075c0d914be03ac545416ba0ae1e4a075c0eb02d607d65348b0102ca2a3a0f9c12102b107be091812f038d07b6673808a81c70fb407141a387e6068a076c27d01d903e623e80f88073147c01c41eb899601020aec3e504290036164800c816702cc0ae418587e206120f3c41b1541000600082c283bb00044f241db80023bba0ecc00118f9074e0008e1483a3000470941cd800235ba0e3c0011bb1070e0008e16837f00046a041bd800234d20dcc0011b7106de0008e808367000476341b180023ba20d7c0011de106b60008eaa834f000475241a5800234020d0c0011c1d06760008ee283370004773419980023b820cbc0011c2106560008eec832700046db418d80023baa0c3c0011b7506060008ee482e70004779417180023a9a0b1c0011ca5056e0008e5482b30004717412980023942093c0011c9d042e0008e56820b00046c040fd8002391a07bc0011c7503d60008ec881e7000476240e5800236a206fc0011ce103760008e0281a3000476140cd80023a62063c0011a3102de0008eca815b00046da40ab800236f2048c0011b39022e0008e7e810b0004732408380023a12039c0011b1d01be0008e7c80c300046f4404980023a0a013c0011bed00560008cac801f520408d400180c201bc0038595000201cc02f8015001e009c69e8ed1234a167c0484027802a01bc00380011d663a848f991a50091003e030806f000e01cc000805f0066003c1f691a507624a8c411843b004e008400e8083010a4c7c1fe408580de0f4c0038503072a1abc10e81f91d61020e0378007246a3ae2013c06f000e009c88d8e9107be02aa013c06f000e39b44e68eb8801f0184037800700e6005407b800f0fae47541fc821914f5003e03783d3004e001c1f8800f0916146c1c8407380c201bc003800100e6020c0428c9b038d020e0ce8082810b01bc00393771d15020e000805f00de001c25b8dfe80e70004019806100de009c00383d300e6005407b808307da007c8d283b1206e388c951879510460fe4123850d084a10cc3ef8df10fb60084a2e801d1bc2124411585e722323d8c35a810b174d020e03780070002382c64d819d1cf101ce000805f00c201bc00384fd1bfd01869d78061000212dc0374061800201cc03083e1010646941d88c6b0f2a037c1fa408380c239ac093407380de000425b80610002017c7358df880c301bc00084fd00c2000402f83e100de031c23b9233272e104c29992050212078a030c07307c2000400a93c1241601846f3407380e601bc27e800080e7000402f803300de0f4c1f0800700e61f843ef87c10fb6430c6f28021002a37d48d283b107da37ec0d092a30f2a208c286877d084a154c00e86af0a3e51742eb80c71baa136423b8ae11606265c01b40738002017c64e806f07a6009c96e93630a2e37ec0d9877c80c30ec43f380610f2900ae1e9802a80df0c340004055846a4fda029c41b0251011e1ea8f5680731084894402983b605e410d805280071b443b985ed079e0e9c85b4001808e20540238003005201cc03780030052000411a92fb01520fcc89a8fe1001200ec1d9808b0266055ca1d85fb0071000603780290006000402a80471b9237341ef80a9248212842bf916e80df000c014804700de01ce642924080df00040018029002a01bc6d580a914c2144c8b38d7e80df015400080030052005497d8db1007e02a453092e12482362409e941b094100a600a80010052011c0794055808e205402a80030152490466980fd008e4ddc6e04055808e205400a8001008e000c01480cc8003011c40a8000808f001c023805503320154023801500de01cc0418d6c80e701bc0398491026e00540238055006e02b46d9407380de020c023801500aa35fc0ac8d6c80df015400a80471b56001ca0b807307ae090428980851afe04cc50592d91b1a02a40378002810b04b423e81b926e901ce023801500aa35b4003941723e636aa02ac073008e001c02a83ed190e0f5c01380b71b1212ec099800b010a12440a291ef04560c541da40b780e6011c003805507da321c01380850272409c93e8dc8810b01cc023800726ee370a039c05500e6020e1d2920a80e7011c04193771b7e01cc02a83d726c61f843b08783231a360c5058ce71b21020e03983e9007e10dc1d7855307c206ba039c055000e000c03983d70152064a039c05507c2000c21b83e907ae0e7c0238595000e00fc0548ccf075e298490b81c30bce020c0634055808e001c02a8d77010a1aec05b8dc907be143402391d300e502de003804700aa02146438027037d0216003804700aa35dc0148261015e16546e191f1025e144c3a487450ee23cfc3f0808502e205bc6e886b101ea0e7c26584370a3a291451c80d1085e1fb4402938d22d618dc23d8698810b00a413080af213d01560148261015e011c00383e1016e0f4c042920b0fbe1f6c35d80dd1ae614341f6803f1e2a47ec1d7813d084a039426f83ad08ee015206ec029016e482c3f3882107c206f41aa4085816e1aec04240b7808e02dc9bb8d70816f32840144085a416283469d4047800e000400a8085016e011c07e932306fe39e43e480f103b24b4a023c085008e02dc1e98015000e382c1f0920b24661f7c20986bb028a375c2c1940122f2381a05bc0850002005400380dd26ee3b42042c085016e) (q (ReplayFast.packedGroup 6 0x1ce05680ab0122001c0c381d9019606d4014807304ea082c09f41b58a66104c05581b5039a02b499180730122001c0148186836b04ac5b840ab8156001c11f803f07da08dc05683d30d760764065841f08420a240da8529088902ae0ec80ad019602ac05683d30d764e140828007030e04d40c9d179032502ae07080aa83db508406341e988be0ed20dec3d7003d05ae94b8076803f00140b0815d02d6461c64d801f00be03bc0b880f3056a022a0aed0f502b905ae24f811682bb05840ae80ef032d0576002816102d60fc424b822b02ba1efc874415d829e02743fa81bd1fae009c0ae80dc837b1d1c3e190e882d7127c02f811682c305ac0b080f52316127c056830d21ea12dc0e9416b8836127c0b08b3f015a007c8d281d3270206320b0c49f000e0c3408b4005800a02e40b5841b0172127c135830d000e12dc0b081d282d7127c40780ac8173127c0ad8007061a02b405c918b01f902e6003806b02c64bec84681c6800b468c0028129017243d40e340b9800a0fc424f816b00be013466780ad01fa02e40ac416b893e01ac25b8117967e02b2002c49f04d6203c056830d096e05ac0028197234a045c06e40058b96127c0568005082605820b5c50902861da20b0c47d00ee3f9c929874702c205aa050c01d08120282086c133237d039e2fd825907e648bc0518c79007605344504031841a001602f8005006206b41868583037a05c41f3814528b603da018c005061a0f4c6ad805f01ce0c34018817302120102073c031021a0874002858301ce0c3403c8743037a06548c98145021506f6002830d07a6356a073c0e7021900c6186800504a600c20bbc21d00f21d2c3c381bd19ce07ca018c30d000a147c08683d3258e48142698031023a05dc0de917b009106f603b874b0f0e1d0c2c18227232607b20bbc005091a0f3c086821d051a08f409f92e50cca0b7c16c8661037a055c579410d800a08b42d38015061a0f4c086806102ee481401883cf091a05020bbc22d000a0c341e9805f038604246ad8040821b08b410d8179021905460e180d387ce034a002c22d008a03b400281790262086c0a8810d821a074a0a8c005045a0114076813102f204bc86c41318066017c01381ad025e08842c1807d0e961d0c3c39169228205c412283f1234a02940668a3f03d1001602f8005045a09340134005808a03b4127821f04b60874098830d0f7a1d2c3a187470f0e45a482b8f2f03da00140bb8021047a04bc0a8413184b608740a7849702624224880874b0e8e20743c39057243a0c2c08d821d1e5e05dc00291a50516057406f428b861a002c10e823d02a3106c0a8912084b708b40778197234a0374874825b0f8d087e127822d008a03b410f81c708fa03bc0cb91a504c703748dd828a843f093c2c1804501da087c3de87430e8e1d2478e90571e7e4d7c0f38128843f46943de874d043e0c3410e812f045a08f409d841b1555093e11681d3049b011487a80ec845b12dc186420d800e0c320f4c05f02e2053c07b41a98256047c0e341358d860f9c287824c81db06a40c040e58a46009c0a28413025608847d540c382b6013407e40b382f60632056c0b3037201ac056841b018602a407290790f8a3cfc096805322da467c08281930156051c143823e81cb02cc29c81b88187106c0dc81cd02620832059c29303260fc40038187015a08b4059810500a614cc06183d7048203b4115858b0a7e01cc01180e5086e00fc1d791971e123ad2072c0e5022f0f9413140eda3fa04d49ef40c3816a04b420d81cd23e2045c061874702c21d4a059c0ad000e061c1498193045a106c0598009097607a2059c14f095e4cb405780b306ce04cc91240b3849e10dc00384af092e0fc499680af07ae08ac2c58f0b0862032c0ec911908be10e412f9053059203ec076851d0cd60ecc06580b3168903b624b83f1265a02bc00384af07ae117c0a78091015603b436e837d18ca04245f9424f892e053c1f88007184e140428e836b0a6e046c057801107ae4e9c22f86dc845b0fc4003823f009a10dc01f83af21d21efc3e28f1d0eaa3cfc0f3824f029e125c257928327ca097463782551ea63dcc2e041e981220734057821d0f7a1d2c3a1874d0f0e3c7490e8f2f0616001429b810508fa42cc0f4813d04590a4e056800701de061a145c81d02b90a1e7f9825909464bcc3ee8cbc85071ac412085c084d704b408f8126835306a40d3805f015906a605681a90b2a0c320d4c0ad05060674019824b005201bc0108c9b034201e4880874b0e8e1e4440e878720ae09ac0ae8f2f039e034411e800502ee0ec40d4801d068a04ac158906a850702b440a821d0432133c0d0426f84de08aa13bc3cf0b1616342d28f3884eb18943088543100d09c61b5922484df18d427b84950d0e08aa132cf5904c909a61b0836f0e45099e2be909084cb14e4882424f849e03f2131c583215109761f4855484b720840ae4039806200e4315425782563eb2129c4912409093e08291a5025109260ed804d0365091e0e8817b03a5090e0e9804d01b908fe02f8187009a039211cc18d009a03ca116cf1501c908a619385370275089e79081588447071c03080dd08fa0f942f2421f82b2037c23e81e8842f1f0410acf4703a108460fc813709c9083e0cc918d024d083629c8b7084031aa4a2541f98922) (ReplayFast.packedGroup 6 0x1b400d9217244e187c371871f0d2209948e7818080db0ecc03640d5819602a4130810700be3fcc12c80e701a708d49df40318362067423c8030819707b40268189037d031e02f8255070a2d82009c0cb01520984083805f01a6006400f80131eca095414d829904623db200fc0a91fe600341de83ed003d0066054803b0292031c9178f15077a007a009c0a904c2041c02f8f6505c219bc53080c9245e4bcc12c80e70012004c14d923f0031034e130810700be0ecc4e9803f028e4bcc00680c712020322067c303060a11ba065c38b20b503261708f650cde438a063c03b0292027a062ca8914e615c4543409387e201fc623813b029e125c29b932d04523ff419180090026024a060c0eb01b207d40b3816914cd02b68c98fb28157054c9ad40a1823600449d3409da9720a7204ac49f234a045a048cb3f001d023e03b907f210101961e18064810b0b6c01d809480ff0554a1140058dba055400240658da2068a02dc0f11a4d010e2848238805307b402681be8017031c0d2867d037d0006000800b07ae1a9c2c682410b8e001c25b801d015a02449e68ccf015500761f8845e801700042c6824126464f34a42400187ae0004120928d055a4c8c09c86bb001600741e383c927a2016c26d401d80020904946800900160f5c5cb86bb02724c8c7a4801d03f251846b091ef0b160c44060858b0d761704021834b0ca600a415f40438e360e3c014c2cd1e05007635d801d25ae00a41a483470ca60bd415f4029a67e0c5c1b480a4803b1aec26d400586de028a000c0050b12000400e401f8122013400f80d0803b0f5c00f80d1096e02b48bf809080030f5c2c48091096e09042c583c90002168c2d4801d008600a4054943b0dc60192014c3d7003e12dc01480ac80cb12dc1eb8ccf01524c5c3f5800d0321010e01f80ad079241248cb8f531e120b6c16492ad01f6007c0d380f103ca29ca00ec5a90b4600fc2c4858b079e0f241eb80650082412421b9255232e02747a9826f05920b54948921708c602a408c4001a84200fc25b82410b12162c1e783c907ae0214824843724aa465c04e861d0aa23c2491382db05920b540a7921701f60c5c054801d00ca04241379291071e170422b8463011e1adc88b91030001007601f82410d620a0c02187030e1250441a3899700fe0072042c4b7015a0f5c2c48091048202142e080a10bfa02ae00f8029834e03c4014908100de1cec5058761041d02861eb8589012201940de8199026a049c505813300de4b6406980a9034d021635885a50082019600f819a80b708ac04c8114800b12dc056824107ae016c002813325b202a40328084800b0f5c00283ed25464954556822a800b0f5c0038091000a45fc068409182c20602032ca0b026600040fe8a9700ca2d0401080c080cb03240628b3309a229ba02dc4b70482001c1eb89d3076608ac01f942100ca282c099849709324b64054800103fa021429990af00b609b404886b10b5a035c0208b510836066a048c007137201bc0c08779034d016e294805a810b052c2e1405b8c3a43f491386b7014a171c089805a80cb12dc1d99421007e0f5c4e9822b000e01942499049086e154c30e8085215e3d4c86f8529014a0b2431584e72502190c237408587ae12dc4e9822b08ee0ecc05682410b86171c3588109199e31bc09e801f00de049c29f8fb703c22042032c03f093a340c309862900ca489c2b280d5014901ce01f819e8067025401d815701fd00c6096941e8043189486440178cde0e32007c073045a0244039803300be00c400b800f07e2053c24b84af00420c34042825f20a607240508c650156358461390af088e29e2055c49708ae14741a2815e8143125c0a783f10c42101461391390a01021624b814f07e200cc9d38c648043116c2248c26801f01cc1868021002e003c04880730062104c042821d24bd021602f808501ca04c40764021832e02440e983e7001e0184039805f004e005c186802105e203b2010c491026e00dc0a84017801e0244039805f0352005c01081d3004e01840e38197231a07ec3b3402180e600c4209805f004205dc07b808502e202d42418143231a3ec43b190570f86033c0c5839c804302440c6914d02b5005e048801701da01cc18683d3006206a400783f10a320efc245845f0b163fdc78181070202165c79085a6802f003c048807300be005c0e980270042065c8d282228043005c0f7809103a601cc0188413219a45a43fc401783de01cc7fd8030801f01cc00780310826095a007c073051a024402f8031002a02ac074823d001e03b409b841f08421aec1e980ca801f01cc074823d015602440e980210066017c018849f0142007c00b817d01de0f040cb814f001e12ba074c30d00e5032e13a80e9223204242e240ab80e60c340e38015051a02440188413015603b420f8421100e0f4c0d491190a6602d41df839d032e45dc3df40ab838e02440e980730062104c0f7847d01560ec48d292a3032e10941f390cd028614248ca40ab838e11f4039805f004e024413181d281230834039c09100e602b45cb81b9039a08947ef874b09fe02b42bf8b97039a08947a1409180d601ce05686bb07a601cc9c28091264604e4120860b098e016c1ad848f062d024603980ab0122073405683d30d764e140828007030e160c10e8d370325)))) (q (q (ReplayFast.packedGroup 6 0x3a018c519050e019435540038026074400481c7048e09640189255042a1f1479f804f0342048c23e8eb703861474001404f8026091c0078031042a1f1c3988261020e09647b18015086e08ec8ac83ed2092154c0e88539007e49cc28c81bb0daa3c0c7f88575019e0184333846f05fe451a018c009038e065c2418013048e09647b1813d042a109c3df401f85964522009c26100020054003810704860fb400981c30062007c1e983bf03d24b1a018c0010062065c00981c319ca14cc00081a1000e074c8b493908063098400080130386005408380e08027000400481c700261b94003800104860fb421b809103420f4c245851904dd007e04881a08027001c0e98135032d00461f890168013004400480a9226a04cc11a92ec8013004c00880070012003c06e802d003323cc10a401783a2479c03040138022002497d800703a215fc12c8f6304c2041c00782150a723d6c8f387c70432018427f93030b320144348818e8023004c1308107005200441f6803f002e053c0a4801f000202a45cb8133021a424c06b80310a960e1c00c401f802e053c09e80110012004c0e181d3048e065c28786c307ce160c0e084e10341005e0088009002631bc78a80a90386091c02080db18de3d8c1f68013092e412402d8f530b810046004801300be090c00080a9172e17fc1d98a610166004c11c850f0a42304a004c0110012001c072800e80230044004800700ea031a008c00904b23d8c09e800f0022140c09580f1009d00460048c6904b250841f9801304c2041c10883c31fae1d1c3e1918f026e124401f84af28420fcc10084c30aba03142fa40098026002409b801f00224a3c02e807500ce007c00b80130bfe42340ed86c302562b9a02ec0110052002409b801f00264a3c2488261020e0f4c6b086bb028a0c3c5d3845708b210849519119016607e404c810e8023002400883c907da006c11b8765290900460048137167a004404f80a504fa0a0413c8013003e1244a278f8500ea01c402e8bc500ce52cc03d405d80ba04dc59e8011013e00a40528273050209e405f849104c2041c17486bb0d5201a40fb852d159d01c603a800900ba04dc59e8011013e02941398281048a09e40588013003e1244a278f850616003c413844d08b2118c32881452546020c112824880bb1244a278311026e2cf4008809f0052098408380bb014a0944170827d0502004c00f8f851ac2019c04683070181007e00983f1029e14641389016801301d4130810701aa007c1f8814f092e00a402e81f104f20044004803b02360c44103405d892e053c117801300ba0dac064811b0022194425793a70572094430b8bd680bb01740148497029e0fc40098261020e152412e850100e226dc059844d01420454092809309122f1414085d8814308bc0a780e70022194425792e106320282073c497029e14dc912811b00221944257832f01430a045e2405d8052125c0a783f1045e004c130810700ba140421c8071297201a6034832b067a194408d407184aa0e04188837280bb125c0a7836b01423dca02dc3f1209209740888f62803f035411780750026148406b805d00b61a44038819b0302066400f86c303d61adc2d68a47040a31141478c510ae62d72038d1f1025e1d2479f8c7080b7039c02e801301ae1484038819900b60652038c0e700ba004c03a80d70a42035411780e90336007c0f58c6f01b201c49e240e988364e0202dc00f23e21d243b8805b26220dd409e8c6f0cf1039e00980d7047201b423c8d1480bb004c290805f00ba4d1494786e10db63d8c16b82c70c4208e403680fb088218c49c040d581220352041c0e9005a039c076808301d613d4045408389ea020a076c1b70b0605e4397821281d71b0c1338b0d1882207426b873881d303d405b80f30366037c13387892905039e0ed804903ba13d2059c013016605ca033c01300ce05ca06cc27f0522485a062cf85050a419a059c04d016d007e00f819c80cf05ec0d7404f99a205ba00bc0b30361004e0098b9700261acc00b401ba11a092200bc01b002e17ec0738246802f004c28f801b04c2041c02f800f002e036401f80e7048e085412c860901e21f247b1805100ce1d0494085610476114402781cf0189039e009851f02563eb4209875a81b3006c00780d901cb44f484681b281b3003c06e80f10036003c95582170e75006e009851f1ac1004e00d85fd0bf6004c12380c7a11a031c0ce409d82d606da00dc00f0036053c28e881315762cfc036401b8026006c0d091a3032d006e04e801b01b2067425881b681b3001c06a91f10e861d1c3e190c3011645a402440d5801e3c64037401b81960274130810701aa06740038233003601b206ac013018e001c11980d50472010c23c812f039644b206ac013018e08cc13081070196006e00d8f6302920534a5c92ac80370984083800700363d4c67240c98292518a00dc25104aa00fc1f6801b075e10ec06440c787b2057204ec0130b2a0f64846815d034101b60c0804d01a1007e0bd81808027043400985fb02660e2c000854b0152202c00c81b1033a03bc0ed4019815214e451389bb143605a40b28a3d08ca2682009c0a90002098408380130196035400c801f1eca01b40548f5704620ef4a1d809c80db017c281851d0062032c13081071eca031c2a582e10cde) (ReplayFast.packedGroup 6 0x124400f810718d23c0c01c8030807f003c0168001001a005689e8014807701140074031805a009c020803080670fb40bf803a8007000c019403b800601ca01ac00314b9002e001800a8063000c3be402f80064c2a016c00300d500ae001919c8053000c057402780060422011c0030359008600181a6803f000c0d2401b800605c200cc00304bd005e00180f6802b000c0664013800607f2006c003004d002604280038006002400b800d02b6001c8468162801b005c1308107001a001c0df801b002a0632006c019001a004c0d8801ba29a000a00cc003002e42340ed40178b9600a4001807502f609840838009002a00640d8801702c500662e5802904c2041c00a80090036007c00c81290e923cfc3a390570e863c741f6802103ce0662010c237000600240948121001e0984083802b032a01040b5912d005a022a00fcfd7000500662e5802904c2041c00a801b0e961d0c410801907ce000c1f68261020e00242c180a70eba049c23b83d30456162c2c68f03240a042c02086c304ee02f42e8401b8b9600a40018261020e017400a80170471006600180178b06048405640158006002400a8017211a006c0b18121003244b40b587470a6606dc82b8cab00060484007822f205e06aa00dc01b003e14cc048853f282601ba00fc00307361f243a6802100ed006e0018075001232ac00d8533035244b200dc2330b8247f40d58331053a0a5404b8fa10a3a016a00bc003001e44f4006805d0006006c0908015002e05ac024401780321d2479f87470f86000c11991110b821a44a098ce501a250c405b40158006005c8468014802f007c010800302d6005a010c3f10006002408e812d0242409c09340178bfa00341f88049012a31bc00b806e803f000c00f839908260e6c0108075001208cc1f8853327fa06a4158800f03be0062010c00d0012017404a8c6f024e054c0aa9386803f000c03a80090f921d340d4807680334a94001401782aa0f4c24582ed037500561f880030012058c09092a502d644b43a381b70a66415c0018121002a003a006c3f1001e000c0048007001a004c0b1812100ee44b40b587470a6606dc82b8015845e008a006c0150b1e0f0c00680cb04c2041c0038003001242340b181211f5a104c00b82590062013a00ac259000e0fc40018075211e026c00a801f0a663e1c2948f630f1e00642768f6907b249fc896401f84b2032c130810700ae00540c2915d000e000c004801f02b201640b1401f8006001c090908d013900561f8809b0daa423c12c877300ae032c130810700be0b242b0855f0bb213b427980150c56007c32283b300be4a04236401f8196098408383f10136017c12c82c900ae176427984ed003e4a04239401fa11e017c2b083b2802b13cc27686131f264a0400f400d84b2032c130810707e2003403f8185050e028c979805f002a00642c78021070e0a6a010c3f106060c147d293670bda13cc00fc3b308e500661f8822b09e2026a00ac3f104b2028c979805f0786026c27684f3070e0a6c1d989ea80274234001c0130006005400c8b970b3600240078159101e01ba00ccb97002f007c0ce40158006003c00980168007000c0098021048e00bc00c92f3051e31bc09e930301b207442bf85fb03860fcc1178009038e0984083800f01e200ec9fe86510a6600fc3c98413002a1d8c3e18214802b02d408f8015231a3edc081819708ee0c2c01a8341068612f435c903e807f047c3ab905709fe1dbc0b7907b02d900ee05a811f002a0ac415c938b22b21d3ca378196805f004c001802103a2091c2bf85fb03860fcc1178009038e003c0d08123193220043fe84ff20ae1a54016c533004740bc9fe40198026000c01080dd0026000c0108019001d0086004800f0152011c85d811d0042008c068806d033a049c0168fe10afe02d409e8f471eb61efc78e87290412040a011c0210012008c07e804d0171008e0548f57077a0f0c0178021008e003c011803b008603e201dc5fb1fc2035c09e8768805f198c330802904b217d2011c0a91eae0ef403f8c47001a098408394b905c251642998052804302a47ab83bd001a008c1308107007e508497d92170076353413d82b90e6a412200fc009001e203c0b140038026000c5cb80a9005e0024010803b038a0fb478a801f001a0984083803f12024f1c1d68f0525f6017c0ff88eb0aca184430f8d03057e0c5c1158089010e02a402a86bd069100ee97d80a900120142017c02f0042032c13081070076060c406824900ba524c921403b8042032c0548261020e0024030824907e63f8489a8ff3003e00ec170823528750186017802100c22034024805d29261efc79e40498092013406f40618042032c0548261020e002402f82591fc2018489a402f8042032c0548261020e002402f81b1005e08e412c8fe1226a060c030cff3003e00ec1708ebb16c100be054800925f600bc028c02301c500be90b82452396022a010c0cb01520984083800907e2311c03f800d05c201449208ced046a0e1c14e82f706060c142a58061007e3c540bf91970c22187c0108317005e1e72030c05f0406275a02ec0090185014605483f1001a032c130810704b2060c054805f01a5013e28c848b098245e41f880ab0012330419b833f0fca0a547ce92bb08dd000e001800f01ba006601680130032)) (q (ReplayFast.packedGroup 4 0x26001808107a60efc2458519002a006a002c00f003e000c0038027000a50841f6808107a6147c00d81f90065001600381d322fe0372001c00700060014007800902e5001600080070006004c00683d3043a0064007837d025603c400f807d0e921dc40ba816d0a06143c09e818d002200740024019801e0026006824b000e000400f8008802700340e9800f0046092c004c0f11406269400c802b13a1000e006800f0002007c0048003000e1aec1e992f70a3e009411e85ab077e004c9e686e304d2018a004c001001e007c02585a7001e1aec2e0821907a616fc2bd81e3000e01e43a587870012165c0254009801a3ccc00681d719ce091490b80f480070e0c00380010d760f4c007801f0a3e35840128333115e00dc1e38009000600f41d640258002147c6b081a90d7638041e994270b8a17048a2858d0b1614cc2098f0316e2169a011c01f001d006616482c7003100860228024803f01140144013808a004a00dc3c304ed002ea10800a802f023c006400587e2001200ac3f11fed003601d8015004200b400090f5001900560168001001a003c00a802d000200340958077005a007c00b802f0036001c0ea8022805f0fb4016800107a60efc01785e72091007e0168007000200fc1f6801f005200d200fc02d07a60fb40fc858d0b16) (q (ReplayFast.packedGroup 2 0x3a002c0090d76130c209800104ae0012004c001000a003c0068491091a123c001808100360024003811d00ee1d0c78e8141003e0084071913d01e6463407e400d8006020400d83d3001a104c00080050022086435d9485098a14cc08e8b708023000400283d3001a104c35d8e9f098900360019205004d) (ReplayFast.packedGroup 1 0x1802d0002003c0028b3f0341001600780f1005a000400b8003025604b40d04003805a000c002851f004d001600380050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34948 : (runProg 6 (evenMask 217) (s34948,get4 s34948 0) p34948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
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
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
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
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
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
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h34 h36 h38 h52 h56 h71 h74 h80 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s34948 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3747,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1040 u116 116),(R Z4819 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u57 Z2067 57),(R Z5747 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2908 u104 104) u116 116),Z6981,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z285,Z4060,Z285,Z285⟩,⟨Z1237,(R Z5020 u36 36),Z1237,Z1237⟩,⟨(R u37 Z2290 37),Z6010,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3136 121),(R Z7543 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z634,Z4396,Z634,Z634⟩,⟨(R u91 Z1427 91),Z5261,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2434,(R Z6464 u104 104),Z2434,Z2434⟩,⟨Z3294,Z7848,Z3294,Z3294⟩⟩,⟨⟨(R Z878 u85 85),Z4704,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u94 Z1634 94),Z5462,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u37 Z2714 37),(R Z6771 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1101 21),(R Z4857 u8 8),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u108 Z2155 108),(R Z5778 u36 36),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2940 121),Z7028,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z4144,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5084 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2341,Z6066,Z2341,Z2341⟩,⟨Z3187,Z7658,Z3187,Z3187⟩⟩,⟨⟨(R u16 Z673 16),(R Z4476 u36 36),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u94 Z1531 94),Z5326,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6584,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3313⟩,⟨⟨Z925,(R Z4745 u8 8),Z925,Z925⟩,⟨(R (R Z1786 u33 33) u36 36),Z5485,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6824,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 Z1141 94),(R (R Z4885 u8 8) u56 56),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2222,(R Z5834 u56 56),Z2222,Z2222⟩,⟨(R u121 Z2973 121),Z7340,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4216 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1372 27),(R Z5144 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2377,Z6092,Z2377,Z2377⟩,⟨Z3213,Z7687,Z3213,Z3213⟩⟩,⟨⟨(R u16 Z727 16),(R Z4560 u36 36),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u94 Z1547 94),(R Z5373 u36 36),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u34 Z2560 34),(R Z6624 u104 104),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3359⟩,⟨⟨(R u91 Z971 91),(R Z4765 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1891 101),Z5529,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2801,Z6871,Z2801,Z2801⟩,Z3633⟩⟩,⟨⟨⟨Z184,(R Z3992 u8 8),Z184,Z184⟩,⟨Z1201,Z4910,Z1201,Z1201⟩,⟨(R u108 Z2265 108),Z5879,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7395,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4292,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),Z5184,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2406,Z6354,Z2406,Z2406⟩,⟨Z3262,(R Z7803 u104 104),Z3262,Z3262⟩⟩,⟨⟨(R u16 Z784 16),Z4624,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1584 91),(R Z5408 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2639,Z6702,Z2639,Z2639⟩,Z3443⟩,⟨⟨(R u52 Z1005 52),(R (R Z4795 u8 8) u56 56),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1961 37),(R Z5676 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2840,Z6930,Z2840,Z2840⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1047 21),(R Z4831 u8 8),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u121 Z2100 121),Z5751,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2915 57),Z7006,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z292,Z4088,Z292,Z292⟩,⟨Z1243,(R Z5051 u56 56),Z1243,Z1243⟩,⟨Z2299,Z6026,Z2299,Z2299⟩,⟨(R u121 Z3143 121),Z7554,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4420,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1446,(R Z5307 u56 56),Z1446,Z1446⟩,⟨(R u16 Z2439 16),Z6476,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3299⟩,⟨⟨Z898,(R Z4720 u56 56),Z898,Z898⟩,⟨(R u94 Z1645 94),(R Z5467 u36 36),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u101 Z2729 101),Z6777,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3835,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1108,(R (R Z4863 u8 8) u36 36),Z1108,Z1108⟩,⟨Z2188,(R Z5782 u36 36),Z2188,Z2188⟩,⟨(R u121 Z2944 121),Z7035,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u71 Z382 71),Z4160,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5090,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2350 u38 38),(R Z6070 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u94 Z3194 94),(R Z7664 u104 104),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z680,Z4504,Z680,Z680⟩,⟨(R u94 Z1535 94),Z5334,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u121 Z2516 121),Z6596,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3317⟩,⟨⟨Z930,(R Z4751 u8 8),Z930,Z930⟩,⟨Z1812,Z5492,Z1812,Z1812⟩,⟨Z2784,(R Z6848 u104 104),Z2784,Z2784⟩,Z3589⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3876,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u21 Z1150 21),(R Z4889 u8 8),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u108 Z2253 108),(R Z5847 u56 56),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2977 121),Z7364,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z478 10),Z4244,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1380 91),(R Z5154 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2381,Z6096,Z2381,Z2381⟩,⟨Z3234,(R Z7774 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u71 Z761 71),(R (R Z4576 u36 36) u56 56),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u94 Z1551 94),(R (R Z5378 u36 36) u56 56),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R Z2589 u116 116),Z6656,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3376⟩,⟨⟨(R u91 Z980 91),(R Z4769 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),(R (R Z5547 u36 36) u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2805,Z6876,Z2805,Z2805⟩,Z3641⟩⟩,⟨⟨⟨Z188,(R Z4008 u8 8),Z188,Z188⟩,⟨Z1212,Z4930,Z1212,Z1212⟩,⟨(R u108 Z2269 108),Z5955,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3075 u44 44),Z7507,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z560,Z4312,Z560,Z560⟩,⟨(R u27 Z1398 27),Z5190,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,(R Z6370 u104 104),Z2414,Z2414⟩,⟨Z3267,(R Z7809 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u16 Z793 16),Z4656,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1591 91),Z5415,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2645 u116 116),Z6717,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3449⟩,⟨⟨Z1010,(R Z4800 u8 8),Z1010,Z1010⟩,⟨(R u101 Z1995 101),(R Z5703 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2850,(R Z6951 u104 104),Z2850,Z2850⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4844 u8 8),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2112,(R Z5760 u36 36),Z2112,Z2112⟩,⟨(R u121 Z2932 121),(R Z7011 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z297 u69 69),Z4104,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1247,Z5072,Z1247,Z1247⟩,⟨(R u101 Z2311 101),Z6040,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3158,Z7559,Z3158,Z3158⟩⟩,⟨⟨Z657,Z4440,Z657,Z657⟩,⟨(R u94 Z1476 94),Z5315,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2449,Z6488,Z2449,Z2449⟩,Z3304⟩,⟨⟨Z910,(R Z4733 u8 8),Z910,Z910⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5471 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2740 101),Z6800,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1133,(R (R Z4867 u8 8) u36 36),Z1133,Z1133⟩,⟨(R u108 Z2197 108),(R Z5787 u36 36),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2948 57),Z7314,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z406,(R Z4176 u56 56),Z406,Z406⟩,⟨Z1307,Z5099,Z1307,Z1307⟩,⟨(R Z2355 u38 38),Z6078,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u94 Z3199 94),Z7675,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u10 Z689 10),Z4528,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u94 Z1539 94),Z5341,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2537,(R Z6608 u104 104),Z2537,Z2537⟩,Z3326⟩,⟨⟨Z934,(R Z4755 u8 8),Z934,Z934⟩,⟨(R u108 Z1853 108),(R Z5504 u56 56),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2792,Z6854,Z2792,Z2792⟩,Z3596⟩⟩,⟨⟨⟨Z172,Z3882,Z172,Z172⟩,⟨(R u71 Z1180 71),(R Z4896 u8 8),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u108 Z2257 108),Z5851,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2981 121),(R Z7372 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4260,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),Z5171,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2389,Z6246,Z2389,Z2389⟩,⟨Z3245,Z7785,Z3245,Z3245⟩⟩,⟨⟨Z766,Z4592,Z766,Z766⟩,⟨(R u27 Z1559 27),Z5383,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6670,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3413⟩,⟨⟨Z990,(R Z4782 u8 8),Z990,Z990⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5582 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2827 u56 56),Z6883,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3649⟩⟩,⟨⟨⟨Z192,(R Z4024 u8 8),Z192,Z192⟩,⟨(R (R Z1227 u8 8) u56 56),Z4947,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2273 108),Z5974,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3100 u116 116),(R Z7531 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u16 (R u10 Z576 10) 16),Z4340,(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨(R u27 Z1403 27),Z5213,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2424,Z6382,Z2424,Z2424⟩,⟨Z3274,(R Z7816 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4672,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1598 91),(R Z5427 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2656 52),Z6725,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3472⟩,⟨⟨Z1026,(R Z4804 u8 8),Z1026,Z1026⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z5716 u36 36),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2856,Z6957,Z2856,Z2856⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R Z4852 u8 8),Z1095,Z1095⟩,⟨(R u34 Z2134 34),(R Z5773 u36 36),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2936 121),Z7022,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u71 Z335 71),Z4120,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1251,Z5079,Z1251,Z1251⟩,⟨(R u101 Z2320 101),Z6048,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3180 u30 30),(R Z7652 u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4456 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1527 94),Z5320,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u108 Z2462 108),(R Z6572 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3309⟩,⟨⟨Z918,(R Z4739 u8 8),Z918,Z918⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R Z5477 u56 56),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6805,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1137,(R Z4876 u8 8),Z1137,Z1137⟩,⟨(R u108 Z2203 108),(R Z5811 u56 56),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2952 57),Z7334,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z417 1),Z4192,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u94 Z1344 94),(R Z5111 u56 56),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2369,Z6084,Z2369,Z2369⟩,⟨(R u94 Z3203 94),Z7680,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u94 Z717 94),Z4544,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1543 94),Z5366,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u52 (R u34 Z2553 34) 52),(R Z6618 u104 104),(R u52 (R u34 Z2553 34) 52),(R u52 (R u34 Z2553 34) 52)⟩,Z3351⟩,⟨⟨(R u27 Z945 27),(R Z4761 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),Z5508,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2796,(R Z6860 u104 104),Z2796,Z2796⟩,Z3616⟩⟩,⟨⟨⟨Z179,(R Z3976 u8 8),Z179,Z179⟩,⟨(R u71 Z1184 71),(R Z4901 u8 8),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u108 Z2261 108),(R Z5863 u56 56),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7385,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4276 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),Z5177,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2398,Z6276,Z2398,Z2398⟩,⟨Z3257,Z7790,Z3257,Z3257⟩⟩,⟨⟨(R u16 Z778 16),(R Z4608 u56 56),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1566 27),Z5400,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2604 52),Z6679,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3420⟩,⟨⟨Z1001,(R (R Z4789 u8 8) u36 36),Z1001,Z1001⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5634 u56 56),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2834,(R Z6924 u104 104),Z2834,Z2834⟩,Z3666⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R Z4040 u8 8),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1233,Z4960,Z1233,Z1233⟩,⟨(R u37 Z2278 37),Z5994,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3117 57),Z7537,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4360,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1423 91),Z5219,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2430,Z6398,Z2430,Z2430⟩,⟨Z3283,Z7836,Z3283,Z3283⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4688,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u16 Z1616 16),Z5453,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),Z6730,(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,Z3491⟩,⟨⟨Z1036,(R (R Z4809 u8 8) u56 56),Z1036,Z1036⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5736,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2889,Z6976,Z2889,Z2889⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3749,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1041 u116 116),(R (R Z4822 u8 8) u56 56),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u57 Z2070 57),(R Z5748 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2909 u104 104),(R Z7001 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z287,Z4072,Z287,Z287⟩,⟨Z1240,(R Z5038 u56 56),Z1240,Z1240⟩,⟨(R u37 Z2291 37),Z6018,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3137 121),(R Z7544 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4408 u56 56),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1428 91),(R Z5270 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2435,Z6470,Z2435,Z2435⟩,Z3295⟩,⟨⟨Z883,Z4708,Z883,Z883⟩,⟨(R u94 Z1636 94),Z5463,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6773,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1102 21),(R Z4858 u8 8),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z5779 u36 36) u56 56),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2941 121),Z7029,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z4148,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5085,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2342,Z6067,Z2342,Z2342⟩,⟨(R u94 Z3188 94),Z7659,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R u16 Z675 16),Z4484,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u94 Z1532 94),Z5327,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2488,Z6590,Z2488,Z2488⟩,Z3314⟩,⟨⟨Z926,(R Z4746 u8 8),Z926,Z926⟩,⟨(R (R Z1787 u33 33) u36 36),Z5487,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2780,Z6826,Z2780,Z2780⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1144 u85 85),(R Z4886 u8 8),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u108 Z2250 108),(R Z5839 u56 56),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2974 121),Z7341,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z471 10),Z4220,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u27 Z1377 27),(R Z5151 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2378,Z6093,Z2378,Z2378⟩,⟨Z3219,(R Z7770 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u16 Z728 16),(R Z4564 u36 36),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u94 Z1548 94),(R Z5375 u36 36),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2574,(R Z6626 u104 104),Z2574,Z2574⟩,Z3372⟩,⟨⟨(R u91 Z973 91),(R Z4766 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1892 101),Z5533,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2802,Z6872,Z2802,Z2802⟩,Z3635⟩⟩,⟨⟨⟨Z185,(R Z3996 u8 8),Z185,Z185⟩,⟨Z1202,(R Z4911 u36 36),Z1202,Z1202⟩,⟨(R u108 Z2266 108),Z5907,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7503,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4300 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1394,(R Z5187 u56 56),Z1394,Z1394⟩,⟨Z2407,Z6356,Z2407,Z2407⟩,⟨Z3263,(R Z7805 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z787 16),(R Z4636 u56 56),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1585 91),(R Z5412 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2641 u116 116),Z6704,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3445⟩,⟨⟨(R u52 Z1007 52),(R Z4796 u8 8),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u37 Z1969 37),(R Z5689 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2841,Z6931,Z2841,Z2841⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1051 21),(R Z4838 u8 8),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u121 Z2102 121),Z5752,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2929 57),Z7007,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z294 u69 69),Z4092,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1244,Z5062,Z1244,Z1244⟩,⟨(R u101 Z2304 101),Z6028,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3144 121),Z7555,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z645,Z4428,Z645,Z645⟩,⟨Z1447,(R Z5308 u56 56),Z1447,Z1447⟩,⟨Z2443,Z6482,Z2443,Z2443⟩,Z3300⟩,⟨⟨Z901,Z4724,Z901,Z901⟩,⟨(R u94 Z1647 94),(R Z5468 u36 36),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u101 Z2732 101),Z6794,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3837,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1111,Z1111⟩,⟨(R Z2193 u44 44),(R (R Z5783 u36 36) u56 56),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2945 121),Z7308,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u71 Z385 71),Z4164,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5093,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2351 u38 38),(R Z6071 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3196,(R Z7665 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z4512,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨(R u94 Z1536 94),Z5335,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u121 Z2519 121),Z6598,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3319⟩,⟨⟨Z931,(R Z4752 u8 8),Z931,Z931⟩,⟨Z1813,Z5493,Z1813,Z1813⟩,⟨Z2786,Z6850,Z2786,Z2786⟩,Z3591⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3879,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u21 Z1152 21),(R (R Z4890 u8 8) u56 56),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z2254 108),(R Z5848 u56 56),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2978 121),Z7367,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z4248,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u91 Z1381 91),(R Z5155 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,Z6098,Z2382,Z2382⟩,⟨Z3237,(R Z7775 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z763,(R Z4580 u36 36),Z763,Z763⟩,⟨(R u94 Z1552 94),(R Z5379 u36 36),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R (R Z2590 u98 98) u116 116),Z6662,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3378⟩,⟨⟨(R u91 Z982 91),(R Z4776 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),(R Z5550 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2806,Z6877,Z2806,Z2806⟩,Z3642⟩⟩,⟨⟨⟨Z189,(R (R Z4012 u8 8) u36 36),Z189,Z189⟩,⟨(R (R Z1224 u8 8) u56 56),Z4938,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2270 108),Z5956,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u108 Z3090 108),Z7509,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z565,Z4320,Z565,Z565⟩,⟨(R u27 Z1399 27),Z5191,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2415,(R Z6372 u104 104),Z2415,Z2415⟩,⟨Z3268,(R Z7810 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R u16 Z796 16),(R Z4660 u56 56),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1592 91),Z5416,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2646,Z6719,Z2646,Z2646⟩,Z3469⟩,⟨⟨Z1016,(R Z4801 u8 8),Z1016,Z1016⟩,⟨(R u101 Z1996 101),(R Z5710 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2853,Z6953,Z2853,Z2853⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3811,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4846 u8 8),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2117,(R (R Z5770 u36 36) u56 56),Z2117,Z2117⟩,⟨(R u121 Z2933 121),(R Z7013 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4108 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1248,Z5073,Z1248,Z1248⟩,⟨(R u101 Z2313 101),Z6045,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3161,Z7560,Z3161,Z3161⟩⟩,⟨⟨Z660,Z4444,Z660,Z660⟩,⟨(R u94 Z1477 94),Z5316,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R u16 Z2450 16),Z6490,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3305⟩,⟨⟨Z911,(R Z4734 u8 8),Z911,Z911⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5472 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2748 u85 85),Z6801,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1134,(R Z4869 u8 8),Z1134,Z1134⟩,⟨(R u108 Z2198 108),(R Z5788 u36 36),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2949 57),Z7315,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4180,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u10 Z1321 10),Z5100,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2358,Z6079,Z2358,Z2358⟩,⟨(R u94 Z3200 94),Z7676,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R u94 Z705 94),Z4532,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1540 94),(R Z5342 u36 36),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2541,(R Z6610 u104 104),Z2541,Z2541⟩,Z3327⟩,⟨⟨Z935,(R Z4756 u8 8),Z935,Z935⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5505 u56 56),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2793,Z6855,Z2793,Z2793⟩,Z3613⟩⟩,⟨⟨⟨Z173,Z3883,Z173,Z173⟩,⟨Z1181,(R (R Z4898 u8 8) u56 56),Z1181,Z1181⟩,⟨(R u108 Z2258 108),Z5852,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2982 121),(R Z7374 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4264,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),Z5172,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,Z6248,Z2392,Z2392⟩,⟨Z3246,Z7786,Z3246,Z3246⟩⟩,⟨⟨(R u71 Z768 71),Z4596,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u27 Z1560 27),(R Z5386 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2594,Z6672,Z2594,Z2594⟩,Z3415⟩,⟨⟨Z992,(R Z4783 u8 8),Z992,Z992⟩,⟨(R u101 Z1939 101),(R Z5604 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2829 u56 56),Z6918,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3661⟩⟩,⟨⟨⟨Z193,(R Z4028 u8 8),Z193,Z193⟩,⟨Z1230,(R Z4948 u56 56),Z1230,Z1230⟩,⟨(R u108 Z2274 108),Z5975,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3105,Z7533,Z3105,Z3105⟩⟩,⟨⟨(R u16 (R u10 Z577 10) 16),Z4348,(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨(R u27 Z1404 27),Z5214,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2427,Z6384,Z2427,Z2427⟩,⟨Z3276,(R Z7817 u104 104),Z3276,Z3276⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4676,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1603,Z5445,Z1603,Z1603⟩,⟨(R u52 Z2662 52),Z6726,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3473⟩,⟨⟨Z1027,(R Z4805 u8 8),Z1027,Z1027⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z5721 u56 56),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2857,Z6958,Z2857,Z2857⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3818,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1096 21),(R Z4853 u8 8),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u34 (R u10 Z2135 10) 34),(R Z5774 u36 36),(R u34 (R u10 Z2135 10) 34),(R u34 (R u10 Z2135 10) 34)⟩,⟨(R u121 Z2937 121),Z7024,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u71 Z346 71),Z4124,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1252,Z5081,Z1252,Z1252⟩,⟨(R u101 Z2322 101),Z6054,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3181 u30 30),Z7654,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R Z670 u69 69),Z4460,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u94 Z1528 94),Z5322,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2464,Z6578,Z2464,Z2464⟩,Z3310⟩,⟨⟨Z921,(R (R Z4741 u8 8) u36 36),Z921,Z921⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),Z5478,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6820,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u94 Z1138 94),(R Z4882 u8 8),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u108 Z2205 108),(R Z5812 u56 56),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2953 57),(R Z7335 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4196,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1348,(R Z5117 u36 36),Z1348,Z1348⟩,⟨Z2374,Z6089,Z2374,Z2374⟩,⟨(R u94 Z3204 94),Z7681,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4548,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u94 Z1544 94),(R Z5369 u56 56),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u52 Z2554 52),(R Z6619 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3352⟩,⟨⟨(R u27 Z954 27),(R Z4762 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z5510,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2797,(R Z6861 u104 104),Z2797,Z2797⟩,Z3619⟩⟩,⟨⟨⟨Z180,(R Z3980 u8 8),Z180,Z180⟩,⟨(R u71 Z1193 71),(R Z4902 u8 8),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u108 Z2262 108),(R Z5869 u56 56),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7386,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4280,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1390 91),Z5178,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,Z6286,Z2401,Z2401⟩,⟨Z3258,Z7794,Z3258,Z3258⟩⟩,⟨⟨(R u16 Z780 16),Z4612,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u27 Z1571 27),Z5401,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2606,Z6680,Z2606,Z2606⟩,Z3425⟩,⟨⟨(R u52 Z1002 52),(R Z4792 u8 8),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1958,(R Z5659 u56 56),Z1958,Z1958⟩,⟨Z2837,Z6926,Z2837,Z2837⟩,Z3668⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4044 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1234,(R Z4975 u56 56),Z1234,Z1234⟩,⟨(R u37 Z2284 37),(R Z5998 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3118 57),Z7538,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4368,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1424 91),Z5221,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2431,Z6458,Z2431,Z2431⟩,⟨(R Z3289 u56 56),Z7840,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4692,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u16 Z1623 16),(R Z5454 u36 36),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2700,Z6765,Z2700,Z2700⟩,Z3495⟩,⟨⟨(R Z1037 u116 116),(R Z4810 u8 8),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5737,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2894,Z6977,Z2894,Z2894⟩,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3750,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1044 21),(R Z4824 u8 8),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u121 Z2093 121),(R Z5749 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7003,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z290,Z4080,Z290,Z290⟩,⟨Z1241,(R Z5043 u56 56),Z1241,Z1241⟩,⟨(R u37 Z2294 37),Z6022,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3138 121),(R Z7545 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4412,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1429 91),(R Z5276 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2437,Z6472,Z2437,Z2437⟩,Z3297⟩,⟨⟨Z894,(R Z4712 u56 56),Z894,Z894⟩,⟨Z1641,(R Z5465 u36 36),Z1641,Z1641⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6774,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3521⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3830,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u21 Z1105 21),(R (R Z4861 u8 8) u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2170,(R Z5780 u36 36),Z2170,Z2170⟩,⟨(R u121 Z2942 121),Z7030,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),(R Z4152 u36 36),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5086,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2345,Z6068,Z2345,Z2345⟩,⟨Z3192,(R Z7661 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u10 Z676 10),Z4488,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u94 Z1533 94),(R Z5330 u36 36),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u57 Z2490 57),Z6592,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3315⟩,⟨⟨Z927,(R (R Z4747 u8 8) u56 56),Z927,Z927⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z5490 u56 56),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2781,Z6827,Z2781,Z2781⟩,Z3575⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z1148,(R Z4887 u8 8),Z1148,Z1148⟩,⟨(R u108 Z2251 108),Z5842,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2975 121),Z7342,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z472 10),Z4228,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1378 91),(R Z5152 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2379,Z6094,Z2379,Z2379⟩,⟨Z3231,(R Z7771 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u16 Z731 16),(R Z4568 u36 36),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u94 Z1549 94),(R Z5376 u36 36),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2585,(R Z6628 u104 104),Z2585,Z2585⟩,Z3373⟩,⟨⟨(R u91 Z977 91),(R Z4767 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),Z5535,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2803,Z6873,Z2803,Z2803⟩,Z3637⟩⟩,⟨⟨⟨Z186,(R Z4000 u8 8),Z186,Z186⟩,⟨Z1203,Z4914,Z1203,Z1203⟩,⟨(R u108 Z2267 108),Z5953,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7504 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4304,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1395 27),(R Z5188 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2409,Z6366,Z2409,Z2409⟩,⟨Z3264,(R Z7806 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u16 Z789 16),Z4640,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1586 91),(R Z5413 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2642 u116 116),Z6710,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3446⟩,⟨⟨(R u52 Z1008 52),(R Z4797 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1970 37),(R Z5698 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2843,Z6947,Z2843,Z2843⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1057 21),(R Z4840 u8 8),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u121 Z2106 121),(R (R Z5757 u36 36) u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2930 121),Z7008,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z295 u69 69),Z4096,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1245,Z5065,Z1245,Z1245⟩,⟨(R u101 Z2307 101),Z6037,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3150 121),Z7556,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z647,(R Z4432 u36 36),Z647,Z647⟩,⟨(R u21 Z1461 21),(R Z5309 u56 56),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u16 Z2444 16),Z6484,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3301⟩,⟨⟨(R Z906 u2 2),Z4728,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1650,(R (R Z5469 u36 36) u56 56),Z1650,Z1650⟩,⟨(R u101 Z2734 101),Z6797,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3840,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,(R (R Z4865 u8 8) u36 36),Z1114,Z1114⟩,⟨(R Z2194 u44 44),(R (R Z5784 u36 36) u56 56),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2946,Z7311,Z2946,Z2946⟩⟩,⟨⟨Z391,Z4168,Z391,Z391⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5096,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2353 u38 38),(R Z6072 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u94 Z3197 94),(R Z7666 u104 104),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),(R Z4516 u36 36),(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨(R u94 Z1537 94),(R Z5336 u56 56),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u121 Z2525 121),Z6600,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3322⟩,⟨⟨Z932,(R Z4753 u8 8),Z932,Z932⟩,⟨Z1814,Z5500,Z1814,Z1814⟩,⟨Z2790,Z6851,Z2790,Z2790⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3880,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R u21 Z1163 21),(R Z4891 u8 8),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u108 Z2255 108),(R Z5849 u56 56),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2979 121),Z7369,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z4252,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u91 Z1382 91),(R Z5156 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2386,Z6100,Z2386,Z2386⟩,⟨Z3239,Z7782,Z3239,Z3239⟩⟩,⟨⟨(R u71 Z764 71),(R Z4584 u36 36),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1554 27),(R Z5380 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2591 u98 98) u116 116),Z6664,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3380⟩,⟨⟨Z985,(R Z4777 u8 8),Z985,Z985⟩,⟨(R u101 Z1899 101),(R Z5555 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2817,Z6881,Z2817,Z2817⟩,Z3644⟩⟩,⟨⟨⟨Z190,(R Z4016 u8 8),Z190,Z190⟩,⟨(R (R Z1225 u8 8) u56 56),Z4941,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2271 108),Z5966,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3094 108),Z7510,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 (R u10 Z566 10) 16),(R Z4332 u36 36),(R u16 (R u10 Z566 10) 16),(R u16 (R u10 Z566 10) 16)⟩,⟨(R u27 Z1400 27),Z5193,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,Z6378,Z2418,Z2418⟩,⟨Z3270,(R Z7811 u104 104),Z3270,Z3270⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4664,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u91 Z1596 91),Z5417,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2649 52),Z6722,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3470⟩,⟨⟨Z1018,(R Z4802 u8 8),Z1018,Z1018⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z5712 u36 36),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2854,Z6954,Z2854,Z2854⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4847 u8 8),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u34 Z2122 34),(R Z5771 u36 36),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2934 121),(R Z7014 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4112,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1249,Z5076,Z1249,Z1249⟩,⟨(R u101 Z2316 101),Z6046,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3172,Z7564,Z3172,Z3172⟩⟩,⟨⟨(R Z666 u69 69),Z4448,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 Z1483 94),(R Z5317 u36 36),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u16 Z2451 16),Z6492,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3307⟩,⟨⟨Z913,(R Z4736 u8 8),Z913,Z913⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5473,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2753,Z6803,Z2753,Z2753⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 Z1135 94),(R Z4874 u8 8),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u108 Z2200 108),Z5797,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2950 57),Z7317,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4184,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u10 Z1327 10),Z5101,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2365,Z6080,Z2365,Z2365⟩,⟨Z3201,Z7677,Z3201,Z3201⟩⟩,⟨⟨Z706,Z4536,Z706,Z706⟩,⟨(R u94 Z1541 94),(R Z5359 u56 56),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u52 (R u34 Z2544 34) 52),(R Z6612 u104 104),(R u52 (R u34 Z2544 34) 52),(R u52 (R u34 Z2544 34) 52)⟩,Z3339⟩,⟨⟨Z936,(R (R Z4758 u8 8) u36 36),Z936,Z936⟩,⟨(R u37 Z1879 37),Z5506,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2794,(R Z6857 u104 104),Z2794,Z2794⟩,Z3614⟩⟩,⟨⟨⟨Z175,Z3885,Z175,Z175⟩,⟨(R u71 Z1182 71),(R (R Z4899 u8 8) u56 56),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u108 Z2259 108),(R Z5853 u56 56),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2998,(R Z7375 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z534,Z4268,Z534,Z534⟩,⟨(R u91 Z1387 91),(R Z5174 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2394,Z6258,Z2394,Z2394⟩,⟨Z3251,Z7788,Z3251,Z3251⟩⟩,⟨⟨(R u71 Z770 71),Z4600,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1564 27),Z5388,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2597 52),Z6677,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3417⟩,⟨⟨(R u52 Z993 52),(R Z4784 u8 8),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u101 Z1940 101),(R Z5616 u36 36),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2830 u56 56),Z6920,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3663⟩⟩,⟨⟨⟨Z247,(R Z4032 u8 8),Z247,Z247⟩,⟨Z1231,Z4949,Z1231,Z1231⟩,⟨(R u108 Z2275 108),Z5982,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3106 57),Z7534,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z582 16),Z4352,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1421 91),Z5215,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2428,Z6390,Z2428,Z2428⟩,⟨Z3277,Z7834,Z3277,Z3277⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4680 u56 56),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1606,(R Z5450 u56 56),Z1606,Z1606⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),Z6728,(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,Z3475⟩,⟨⟨Z1029,(R Z4806 u8 8),Z1029,Z1029⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5734 u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2858,Z6973,Z2858,Z2858⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3820,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 Z1098 21),(R (R Z4855 u8 8) u56 56),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u34 (R u10 Z2137 10) 34),(R (R Z5775 u36 36) u56 56),(R u34 (R u10 Z2137 10) 34),(R u34 (R u10 Z2137 10) 34)⟩,⟨(R u121 Z2938 121),Z7025,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z4128,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1253,Z5082,Z1253,Z1253⟩,⟨Z2325,Z6056,Z2325,Z2325⟩,⟨(R Z3182 u30 30),Z7655,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z671,Z4464,Z671,Z671⟩,⟨(R u94 Z1529 94),(R Z5323 u56 56),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u108 Z2467 108),Z6580,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3311⟩,⟨⟨Z922,(R Z4742 u8 8),Z922,Z922⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z5480,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6821 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u94 Z1139 94),(R Z4883 u8 8),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2207,(R Z5819 u56 56),Z2207,Z2207⟩,⟨(R u57 Z2954 57),Z7337,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4200,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1351 94),(R Z5134 u56 56),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2375,Z6090,Z2375,Z2375⟩,⟨Z3205,Z7685,Z3205,Z3205⟩⟩,⟨⟨Z724,Z4552,Z724,Z724⟩,⟨(R u94 Z1545 94),Z5370,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u52 (R u34 Z2555 34) 52),(R Z6620 u104 104),(R u52 (R u34 Z2555 34) 52),(R u52 (R u34 Z2555 34) 52)⟩,Z3353⟩,⟨⟨(R u91 Z967 91),(R Z4763 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1889 101),(R Z5517 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2798,(R Z6862 u104 104),Z2798,Z2798⟩,Z3620⟩⟩,⟨⟨⟨Z182,(R Z3984 u8 8),Z182,Z182⟩,⟨(R u71 Z1194 71),(R Z4903 u8 8),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u108 Z2263 108),(R Z5870 u56 56),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7389,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4284,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),Z5180,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2403,Z6288,Z2403,Z2403⟩,⟨Z3259,Z7795,Z3259,Z3259⟩⟩,⟨⟨(R u16 Z781 16),Z4616,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1572 27),Z5402,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2632,Z6682,Z2632,Z2632⟩,Z3430⟩,⟨⟨Z1003,(R Z4793 u8 8),Z1003,Z1003⟩,⟨(R u37 Z1959 37),(R Z5667 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2838,Z6927,Z2838,Z2838⟩,Z3670⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),(R Z4048 u8 8),(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨Z1235,(R Z4981 u36 36),Z1235,Z1235⟩,⟨(R u37 Z2285 37),(R Z6000 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3123 57),(R Z7540 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z618,Z4380,Z618,Z618⟩,⟨(R u91 Z1425 91),Z5228,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2432,Z6460,Z2432,Z2432⟩,⟨Z3291,Z7841,Z3291,Z3291⟩⟩,⟨⟨(R u65 Z859 65),(R Z4696 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u16 Z1626 16),Z5457,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u37 Z2703 37),Z6767,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3496⟩,⟨⟨(R Z1038 u116 116),(R Z4811 u8 8),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5739 u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2900,Z6979,Z2900,Z2900⟩,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),Z3752,(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨(R u21 Z1046 21),(R Z4827 u8 8),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u121 Z2096 121),Z5750,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7004,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z291,(R Z4084 u36 36),Z291,Z291⟩,⟨Z1242,(R Z5047 u56 56),Z1242,Z1242⟩,⟨(R u37 Z2296 37),Z6024,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3142 121),Z7552,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4416,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1430 91),(R Z5294 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2438,Z6474,Z2438,Z2438⟩,Z3298⟩,⟨⟨Z896,(R Z4716 u56 56),Z896,Z896⟩,⟨(R u94 Z1643 94),(R Z5466 u36 36),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6776,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3524⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,⟨Z1107,(R (R Z4862 u8 8) u36 36),Z1107,Z1107⟩,⟨Z2181,(R Z5781 u36 36),Z2181,Z2181⟩,⟨(R u121 Z2943 121),Z7034,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u71 Z380 71),Z4156,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5088,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2348,(R Z6069 u104 104),Z2348,Z2348⟩,⟨(R u94 Z3193 94),(R Z7662 u104 104),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4500 u56 56),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u94 Z1534 94),Z5331,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R Z2511 u33 33),Z6594,(R Z2511 u33 33),(R Z2511 u33 33)⟩,Z3316⟩,⟨⟨Z929,(R Z4748 u8 8),Z929,Z929⟩,⟨Z1799,Z5491,Z1799,Z1799⟩,⟨Z2783,Z6828,Z2783,Z2783⟩,Z3579⟩⟩,⟨⟨⟨Z149,Z3875,Z149,Z149⟩,⟨(R u21 Z1149 21),(R Z4888 u8 8),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u108 Z2252 108),(R Z5843 u56 56),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2976 121),(R Z7362 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z475 10),(R Z4240 u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1379 91),(R (R Z5153 u36 36) u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2380,Z6095,Z2380,Z2380⟩,⟨Z3233,(R Z7773 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u16 Z734 16),(R Z4572 u36 36),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u94 Z1550 94),(R Z5377 u36 36),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R (R Z2588 u98 98) u116 116),Z6654,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3375⟩,⟨⟨(R u91 Z979 91),(R Z4768 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),(R Z5544 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2804,Z6875,Z2804,Z2804⟩,Z3639⟩⟩,⟨⟨⟨Z187,(R Z4004 u8 8),Z187,Z187⟩,⟨Z1206,Z4926,Z1206,Z1206⟩,⟨(R u108 Z2268 108),Z5954,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3052,Z7506,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z558 91),Z4308,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1396 27),(R Z5189 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2412,Z6368,Z2412,Z2412⟩,⟨Z3265,(R Z7807 u104 104),Z3265,Z3265⟩⟩,⟨⟨(R u16 Z790 16),Z4652,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u91 Z1590 91),(R Z5414 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2644 u116 116),Z6715,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3447⟩,⟨⟨(R u52 Z1009 52),(R Z4798 u8 8),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1972 37),(R Z5702 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2845,Z6950,Z2845,Z2845⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4842 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u121 Z2109 121),(R Z5759 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2931 121),(R Z7010 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z296 u69 69),Z4100,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1246,Z5066,Z1246,Z1246⟩,⟨(R u101 Z2310 101),Z6038,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3155,Z7558,Z3155,Z3155⟩⟩,⟨⟨Z648,Z4436,Z648,Z648⟩,⟨(R Z1470 u30 30),Z5313,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u16 Z2445 16),Z6486,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3303⟩,⟨⟨(R Z908 u2 2),Z4732,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R Z1657 u80 80),(R Z5470 u36 36),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u101 Z2738 101),(R Z6798 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3841,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u94 Z1132 94),(R (R Z4866 u8 8) u36 36),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R Z2195 u44 44),(R (R Z5785 u36 36) u56 56),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2947 57),(R Z7312 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4172,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5098 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2354 u38 38),Z6077,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3198,Z7673,Z3198,Z3198⟩⟩,⟨⟨(R u16 Z686 16),Z4520,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u94 Z1538 94),Z5337,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u121 Z2529 121),(R Z6606 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3325⟩,⟨⟨Z933,(R Z4754 u8 8),Z933,Z933⟩,⟨Z1817,(R Z5503 u56 56),Z1817,Z1817⟩,⟨Z2791,Z6853,Z2791,Z2791⟩,Z3594⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3881,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R Z1173 u7 7),(R (R Z4894 u8 8) u56 56),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u108 Z2256 108),Z5850,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2980 121),(R Z7371 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z4256,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u91 Z1383 91),Z5165,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2388,Z6238,Z2388,Z2388⟩,⟨Z3240,Z7784,Z3240,Z3240⟩⟩,⟨⟨(R u71 Z765 71),(R Z4588 u36 36),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u27 Z1558 27),(R Z5381 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2592 u98 98),Z6666,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3412⟩,⟨⟨Z989,(R Z4781 u8 8),Z989,Z989⟩,⟨(R u101 Z1901 101),(R Z5568 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,Z6882,Z2824,Z2824⟩,Z3645⟩⟩,⟨⟨⟨Z191,(R Z4020 u8 8),Z191,Z191⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4942 u36 36),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2272 108),Z5973,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3097 108),Z7511,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 Z570 16),Z4336,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1401 27),(R Z5204 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2421,Z6380,Z2421,Z2421⟩,⟨Z3271,(R Z7815 u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4668,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u91 Z1597 91),Z5424,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2651 52),(R Z6723 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3471⟩,⟨⟨Z1021,(R (R Z4803 u8 8) u36 36),Z1021,Z1021⟩,⟨(R u101 Z1998 101),(R Z5714 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2855,Z6956,Z2855,Z2855⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4849 u8 8) u36 36),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u34 (R u10 Z2126 10) 34),(R Z5772 u36 36),(R u34 (R u10 Z2126 10) 34),(R u34 (R u10 Z2126 10) 34)⟩,⟨(R u121 Z2935 121),(R Z7015 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u71 Z334 71),Z4116,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1250,(R Z5078 u36 36),Z1250,Z1250⟩,⟨(R u101 Z2317 101),Z6047,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3179,Z7565,Z3179,Z3179⟩⟩,⟨⟨(R Z668 u69 69),Z4452,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1499 u85 85),Z5318,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u16 Z2455 16),(R Z6570 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3308⟩,⟨⟨Z914,(R Z4738 u8 8),Z914,Z914⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z5474,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2771,Z6804,Z2771,Z2771⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 Z1136 94),(R Z4875 u8 8),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u108 Z2201 108),(R Z5798 u56 56),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2951 57),Z7318,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4188,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1329 u30 30),(R Z5105 u36 36),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2368,Z6082,Z2368,Z2368⟩,⟨(R u94 Z3202 94),Z7679,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4540 u56 56),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1542 94),(R Z5363 u36 36),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u34 Z2547 34),(R Z6617 u104 104),(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3341⟩,⟨⟨(R u27 Z941 27),(R Z4759 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),Z5507,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2795,(R Z6858 u104 104),Z2795,Z2795⟩,Z3615⟩⟩,⟨⟨⟨Z178,Z3891,Z178,Z178⟩,⟨Z1183,(R (R Z4900 u8 8) u56 56),Z1183,Z1183⟩,⟨(R u108 Z2260 108),(R Z5857 u56 56),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7376 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4272,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),Z5175,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2395,(R Z6262 u104 104),Z2395,Z2395⟩,⟨Z3252,Z7789,Z3252,Z3252⟩⟩,⟨⟨(R Z773 u80 80),Z4604,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1565 27),(R Z5399 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2600 52),Z6678,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3418⟩,⟨⟨(R u52 Z996 52),(R Z4787 u8 8),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u101 Z1941 101),Z5618,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2831 u56 56),Z6923,(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3665⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R Z4036 u8 8) u56 56),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1232,Z4951,Z1232,Z1232⟩,⟨Z2276,Z5984,Z2276,Z2276⟩,⟨(R u57 Z3112 57),Z7536,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4356 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1422 91),(R Z5218 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2429,Z6392,Z2429,Z2429⟩,⟨Z3280,Z7835,Z3280,Z3280⟩⟩,⟨⟨Z830,Z4684,Z830,Z830⟩,⟨(R u16 Z1614 16),Z5451,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),Z6729,(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,Z3489⟩,⟨⟨Z1032,(R Z4807 u8 8),Z1032,Z1032⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5735,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2887,(R Z6974 u104 104),Z2887,Z2887⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1099 21),(R Z4856 u8 8),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u108 Z2144 108),(R Z5776 u36 36),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2939 121),Z7026,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z4140,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨Z1254,Z5083,Z1254,Z1254⟩,⟨Z2329,Z6065,Z2329,Z2329⟩,⟨(R Z3184 u30 30),Z7657,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z4468,(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨(R u94 Z1530 94),Z5324,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u108 Z2473 108),Z6582,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3312⟩,⟨⟨Z924,(R Z4744 u8 8),Z924,Z924⟩,⟨Z1765,Z5481,Z1765,Z1765⟩,⟨(R Z2778 u38 38),Z6823,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1140,(R Z4884 u8 8),Z1140,Z1140⟩,⟨Z2211,Z5829,Z2211,Z2211⟩,⟨(R u57 Z2956 57),Z7338,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4208,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1357 u74 74),Z5141,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2376,Z6091,Z2376,Z2376⟩,⟨Z3211,Z7686,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z725 16),(R Z4556 u36 36),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u94 Z1546 94),Z5372,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u52 (R u34 Z2557 34) 52),(R Z6622 u104 104),(R u52 (R u34 Z2557 34) 52),(R u52 (R u34 Z2557 34) 52)⟩,Z3357⟩,⟨⟨(R u91 Z970 91),(R (R Z4764 u8 8) u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1890 101),(R Z5528 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2800,Z6869,Z2800,Z2800⟩,Z3632⟩⟩,⟨⟨⟨Z183,(R Z3988 u8 8),Z183,Z183⟩,⟨(R Z1196 u85 85),Z4904,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2264 108),(R Z5871 u56 56),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7390,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4288,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1392 91),(R Z5183 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2404,Z6290,Z2404,Z2404⟩,⟨Z3260,Z7796,Z3260,Z3260⟩⟩,⟨⟨(R u16 Z783 16),Z4620,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1580 91),(R Z5404 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2633,Z6684,Z2633,Z2633⟩,Z3441⟩,⟨⟨(R u52 Z1004 52),(R Z4794 u8 8),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u37 Z1960 37),(R Z5671 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2839,Z6929,Z2839,Z2839⟩,Z3689⟩⟩,⟨⟨⟨Z284,Z4052,Z284,Z284⟩,⟨Z1236,Z5005,Z1236,Z1236⟩,⟨(R u37 Z2287 37),Z6006,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3132 121),(R Z7541 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z621,(R Z4384 u36 36),Z621,Z621⟩,⟨(R u91 Z1426 91),Z5251,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2433,(R Z6462 u104 104),Z2433,Z2433⟩,⟨Z3292,Z7846,Z3292,Z3292⟩⟩,⟨⟨(R u65 Z866 65),Z4700,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1628 u30 30),Z5461,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6770,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3512⟩,⟨⟨(R Z1039 u116 116),(R Z4812 u8 8),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2064,Z5744,Z2064,Z2064⟩,⟨(R (R Z2906 u104 104) u116 116),Z6980,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34948 ok34948)
