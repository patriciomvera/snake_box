import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s21607 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080734260) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 6641602571436743295004) (lf 15503581351) (lf 15503581351)) (node (lf 6376054855) (lf 122058407919676) (lf 6376054855) (lf 6376054855)) (lf 16712114389)) (node (node (lf 774704907278172292) (lf 107213658914856) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1396149973103722518) (lf 7822284277342989189172) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 69825498701911) (lf 70927023726687)) (node (node (lf 51129505521691) (lf 1117009268907638868) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115557138605) (lf 8707601870102859120652) (lf 106115557138605) (lf 106115557138605)) (lf 59930430971941) (lf 3211535)) (node (node (lf 53328528793629) (lf 116559910174766) (lf 53328528793629) (lf 53328528793629)) (node (lf 1035945575395639430) (lf 8560181047596826542106) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13429734148749317144620) (lf 3244369))) (node (node (node (lf 1204359) (lf 15436636262) (lf 1204359) (lf 1204359)) (node (lf 3959808045) (lf 8412670146501176623132) (lf 3959808045) (lf 3959808045)) (node (lf 6510256153) (lf 130855843250256) (lf 6510256153) (lf 6510256153)) (lf 136905574121656)) (node (node (lf 10403111059) (lf 1035935128356700206) (lf 10403111059) (lf 10403111059)) (node (lf 12953526453) (lf 116561655234644) (lf 12953526453) (lf 12953526453)) (lf 1144037465621479582) (lf 1148555359906676926)) (node (node (lf 51131384569869) (lf 126456924340326) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362592315) (lf 129751768203276) (lf 4362592315) (lf 4362592315)) (lf 128108608643271) (lf 3178785)) (node (node (lf 123705863938201) (lf 123158187999296) (lf 123705863938201) (lf 123705863938201)) (node (lf 1925315) (lf 114359947362336) (lf 1925315) (lf 1925315)) (lf 62129856929839) (lf 3318163))) (node (node (node (lf 1543626759) (lf 1135014318682636312) (lf 1543626759) (lf 1543626759)) (node (lf 59927477723149) (lf 8486276979910565527582) (lf 59927477723149) (lf 59927477723149)) (node (lf 16846135515) (lf 8781650087062056714310) (lf 16846135515) (lf 16846135515)) (lf 2072701)) (node (node (lf 10268893319) (lf 878307492936286266) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393243) (lf 9298167936022699835476) (lf 138001394393243) (lf 138001394393243)) (lf 6510321697) (lf 70926889525313)) (node (node (lf 990895282853224588) (lf 136349643374616) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819226783) (lf 90169483231246) (lf 12819226783) (lf 12819226783)) (lf 66528037642341) (lf 3391797)) (node (node (lf 55528894341157) (lf 136353804124246) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731143) (lf 129753378816036) (lf 7449731143) (lf 7449731143)) (lf 1144045712696983726) (lf 3359091))) (node (node (node (lf 13490135173) (lf 1116978478823964700) (lf 13490135173) (lf 13490135173)) (node (lf 130854635823270) (lf 9150449846254446313516) (lf 130854635823270) (lf 130854635823270)) (lf 12839492372788973043740) (lf 141304224719069)) (node (node (lf 10404224882845128286226) (lf 105562445316160) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723570860061) (lf 78074720927756) (lf 68723570860061) (lf 68723570860061)) (lf 141302345474209) (lf 141303956119745)) (node (node (lf 122606352326807) (lf 123155906297886) (lf 122606352326807) (lf 122606352326807)) (node (lf 1153027620231151776) (lf 90170288537626) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 1117020815994978472) (lf 3522881)) (node (node (lf 125905692565637) (lf 7084252369413516525592) (lf 125905692565637) (lf 125905692565637)) (node (lf 15034097864) (lf 1933420) (lf 15034097864) (lf 15034097864)) (lf 2007267) (lf 3383707)))) (node (node (node (node (lf 155655) (lf 12886040640) (lf 155655) (lf 155655)) (node (lf 10920940896786378440740) (lf 8264916049926136627228) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 122060220809414) (lf 140750105870396) (lf 122060220809414) (lf 122060220809414)) (lf 16980549813)) (node (node (lf 7527046286980775231620) (lf 878300894926897196) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564839) (lf 8265006138411358617658) (lf 1564839) (lf 1564839)) (lf 105785658228184424664186958) (lf 141304358985951)) (node (node (lf 33537051025421) (lf 1026943873429831776) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472877) (lf 114358605185036) (lf 139101174472877) (lf 139101174472877)) (lf 134706081112293) (lf 3178773)) (node (node (lf 35736342732825) (lf 102266661453876) (lf 35736342732825) (lf 35736342732825)) (node (lf 127557309112518) (lf 8560280126788628873242) (lf 127557309112518) (lf 127557309112518)) (lf 139104127590573) (lf 3227993))) (node (node (node (lf 1335435) (lf 16644595832) (lf 1335435) (lf 1335435)) (node (lf 1342130966965354530) (lf 9150593952646429409308) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 12691900407449786155032) (lf 129757136912476) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 8389615675)) (node (node (lf 3557007385) (lf 1144021519413788718) (lf 3557007385) (lf 3557007385)) (node (lf 12953526441) (lf 1117015866312949856) (lf 12953526441) (lf 12953526441)) (lf 6510338141) (lf 70927023841377)) (node (node (lf 103914386186381) (lf 136352529055856) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341807) (lf 8191345237617185357836) (lf 4228341807) (lf 4228341807)) (lf 131407143526599) (lf 3260709)) (node (node (lf 1008894837821505688) (lf 139650862661696) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1053962173263921290) (lf 129753110380576) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 69826438324327) (lf 3359079))) (node (node (node (lf 1171591) (lf 878296495806578716) (lf 1171591) (lf 1171591)) (node (lf 130304812884109) (lf 8412724190796216795166) (lf 130304812884109) (lf 130304812884109)) (node (lf 14967070875) (lf 9445723872015111913552) (lf 14967070875) (lf 14967070875)) (lf 70926889361469)) (node (node (lf 10671546503) (lf 107214866874426) (lf 10671546503) (lf 10671546503)) (node (lf 1126004373065261210) (lf 1117010363386036310) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 8657838161) (lf 70926620958785)) (node (node (lf 34636831121435) (lf 102265050841116) (lf 34636831121435) (lf 34636831121435)) (node (lf 70922862567457) (lf 103363622961166) (lf 70922862567457) (lf 70922862567457)) (lf 128108608659657) (lf 3359031)) (node (node (lf 99517145063587) (lf 15033303136) (lf 99517145063587) (lf 99517145063587)) (node (lf 7449731087) (lf 120957285662756) (lf 7449731087) (lf 7449731087)) (lf 70926084202601) (lf 3408249))) (node (node (node (lf 109962438164612) (lf 878296495940796446) (lf 109962438164612) (lf 109962438164612)) (node (lf 4094107701) (lf 1117002670294368300) (lf 4094107701) (lf 4094107701)) (lf 139103322218709) (lf 141304224522429)) (node (node (lf 120407194837147) (lf 1135012668542779456) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738221912093) (lf 6936669403027247153164) (lf 35738221912093) (lf 35738221912093)) (lf 1153045214564941984) (lf 1157564758855778496)) (node (node (lf 105014032031887) (lf 139648580960286) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630403) (lf 120956614574106) (lf 1630403) (lf 1630403)) (lf 909419) (lf 3227975)) (node (node (lf 8412490009117514285188) (lf 1026930676404617240) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295916691) (lf 122059750096976) (lf 14295916691) (lf 14295916691)) (lf 1859795) (lf 3309953)))) (node (node (node (node (lf 548883) (lf 14228676692) (lf 548883) (lf 548883)) (node (lf 11342766245) (lf 6862999529118679597084) (lf 11342766245) (lf 11342766245)) (node (lf 999917328870719638) (lf 120959567364166) (lf 999917328870719638) (lf 999917328870719638)) (lf 9298276040562678857908)) (node (node (lf 1216014783430770703) (lf 1008900883859898412) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1515577) (lf 1117002671636545600) (lf 1515577) (lf 1515577)) (lf 123710025195735) (lf 141304358756543)) (node (node (lf 4093911069) (lf 1117015865977405536) (lf 4093911069) (lf 4093911069)) (node (lf 139100905971869) (lf 103363488743436) (lf 139100905971869) (lf 139100905971869)) (lf 1062977070778040484) (lf 3326229)) (node (node (lf 10625756967207516225564) (lf 138550545711156) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 876611) (lf 90170691190816) (lf 876611) (lf 876611)) (lf 1135037413930598572) (lf 3244381))) (node (node (node (lf 1597603) (lf 17047249022) (lf 1597603) (lf 1597603)) (node (lf 3020201997) (lf 9150611967044938924060) (lf 3020201997) (lf 3020201997)) (node (lf 6376104027) (lf 130856782774366) (lf 6376104027) (lf 6376104027)) (lf 16980599003)) (node (node (lf 10182836931263069306884) (lf 954870335466537012) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 16711622825) (lf 1117019164847833190) (lf 16711622825) (lf 16711622825)) (lf 6510338129) (lf 70927023808577)) (node (node (lf 121506840682637) (lf 1135043458626453624) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523341855) (lf 9445723834631716569100) (lf 8523341855) (lf 8523341855)) (lf 1044962122311188646) (lf 3457321)) (node (node (lf 1008911880453062808) (lf 17047289982) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 15906611405) (lf 8191345248612301635616) (lf 15906611405) (lf 15906611405)) (lf 110621361578709332567638062) (lf 3195245))) (node (node (node (lf 10134610055) (lf 837755301926486044) (lf 10134610055) (lf 10134610055)) (node (lf 129754989961356) (lf 109962437984296) (lf 129754989961356) (lf 129754989961356)) (node (lf 1810525) (lf 8707863122861712195676) (lf 1810525) (lf 1810525)) (lf 114852675792889672658288700)) (node (node (lf 1253401) (lf 109964250579008) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 1144037459111051360) (lf 35738222026805) (lf 35738222026805)) (lf 123710025212113) (lf 141304359002337)) (node (node (lf 52229017165839) (lf 117658213859356) (lf 52229017165839) (lf 52229017165839)) (node (lf 141300197744801) (lf 129751902421006) (lf 141300197744801) (lf 141300197744801)) (lf 128108608430249) (lf 3391803)) (node (node (lf 125906229436579) (lf 15301738596) (lf 125906229436579) (lf 125906229436579)) (node (lf 184725470322766) (lf 140748495257636) (lf 184725470322766) (lf 184725470322766)) (lf 62129722695761) (lf 3187075))) (node (node (node (lf 1155211) (lf 1008893187278503966) (lf 1155211) (lf 1155211)) (node (lf 134702859460773) (lf 963864885774172204) (lf 134702859460773) (lf 134702859460773)) (lf 139103053717661) (lf 139104127525053)) (node (node (lf 8043492070650799079562) (lf 123158725681248) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 95507501207548606221221916) (lf 8191048000041778364428) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 6778806307) (lf 3383707)) (node (node (lf 7010483411371519295630) (lf 136350717116456) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12027736550504854511682) (lf 8117414153830718210074) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16846282987) (lf 3162443)) (node (node (lf 3154452519) (lf 9150539907251877609496) (lf 3154452519) (lf 3154452519)) (node (lf 8043744303020015894674) (lf 129757136912476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121131109) (lf 13087506460)))) (node (node (node (node (lf 1204357) (lf 15033172035) (lf 1204357) (lf 1204357)) (node (lf 128105521160357) (lf 9297996768450533867548) (lf 128105521160357) (lf 128105521160357)) (node (lf 8120967255) (lf 140750776959046) (lf 8120967255) (lf 8120967255)) (lf 141303956185273)) (node (node (lf 95668115988618) (lf 1135014320024813612) (lf 95668115988618) (lf 95668115988618)) (node (lf 4362543129) (lf 9298167925027583557696) (lf 4362543129) (lf 4362543129)) (lf 140202833862815) (lf 1153061709118554334)) (node (node (lf 51131384602653) (lf 125357412712548) (lf 51131384602653) (lf 51131384602653)) (node (lf 9298023808194401697948) (lf 114358605185036) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1892455) (lf 3277083)) (node (node (lf 106113677910169) (lf 125356808634426) (lf 106113677910169) (lf 106113677910169)) (node (lf 1794253) (lf 120957017227296) (lf 1794253) (lf 1794253)) (lf 1135037413527748780) (lf 3162463))) (node (node (node (lf 303109) (lf 954870333587488792) (lf 303109) (lf 303109)) (node (lf 7315234829) (lf 7822176178857304195102) (lf 7315234829) (lf 7315234829)) (node (lf 6107586587) (lf 8191291226307494019142) (lf 6107586587) (lf 6107586587)) (lf 17114816699)) (node (node (lf 10182981059645553180676) (lf 1116999922052169780) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 4094124059) (lf 8265105231896812109908) (lf 4094124059) (lf 4094124059)) (lf 53332689952801) (lf 70926889590897)) (node (node (lf 990879889489084556) (lf 1144052856904466556) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114341567) (lf 84671925010446) (lf 17114341567) (lf 17114341567)) (lf 66527500755045) (lf 3309867)) (node (node (lf 124255955353763) (lf 14227996756) (lf 124255955353763) (lf 124255955353763)) (node (lf 6376005711) (lf 1343524) (lf 6376005711) (lf 6376005711)) (lf 139654017663206) (lf 3309935))) (node (node (node (lf 13356032135) (lf 1008892087766876188) (lf 13356032135) (lf 13356032135)) (node (lf 7449468943) (lf 9297969755648862617644) (lf 7449468943) (lf 7449468943)) (node (lf 68725718556701) (lf 9445777922907221852254) (lf 68725718556701) (lf 68725718556701)) (lf 139105067180253)) (node (node (lf 101165808427158) (lf 1008911876090257472) (lf 101165808427158) (lf 101165808427158)) (node (lf 33539064504365) (lf 1144050653250650224) (lf 33539064504365) (lf 33539064504365)) (lf 123710025113761) (lf 141304358772929)) (node (node (lf 88521357615247) (lf 136349911810076) (lf 88521357615247) (lf 88521357615247)) (node (lf 141300197695649) (lf 6936696432321592819738) (lf 141300197695649) (lf 141300197695649)) (lf 136904835670185) (lf 3350935)) (node (node (lf 125906229469349) (lf 17046683760) (lf 125906229469349) (lf 125906229469349)) (node (lf 123159329734856) (lf 1704016) (lf 123159329734856) (lf 123159329734856)) (lf 1007733) (lf 3416479))) (node (node (node (lf 147336437276676) (lf 878307491728326696) (lf 147336437276676) (lf 147336437276676)) (node (lf 134152768102564) (lf 8265096203806836424750) (lf 134152768102564) (lf 134152768102564)) (lf 9298167940976811278492) (lf 9445872513899808129212)) (node (node (lf 1286173) (lf 138551888470140) (lf 1286173) (lf 1286173)) (node (lf 139100906021045) (lf 87970325725196) (lf 139100906021045) (lf 139100906021045)) (lf 15772442787) (lf 3260685)) (node (node (lf 8191210140077751713934) (lf 125355869110316) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127008023060679) (lf 122056126218266) (lf 127008023060679) (lf 127008023060679)) (lf 68727060930661) (lf 3293515)) (node (node (lf 11745435815) (lf 7822176177757792567324) (lf 11745435815) (lf 11745435815)) (node (lf 16376307922) (lf 130857453863016) (lf 16376307922) (lf 16376307922)) (lf 8389566549) (lf 13087604776))))) (node (node (node (node (node (lf 155653) (lf 13087703092) (lf 155653) (lf 155653)) (node (lf 15503515783) (lf 6862963500321660567580) (lf 15503515783) (lf 15503515783)) (node (lf 122609976631495) (lf 127555966140476) (lf 122609976631495) (lf 122609976631495)) (lf 16712114357)) (node (node (lf 918820095354028164) (lf 1116999921246863400) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1564857) (lf 8265006135112823734324) (lf 1564857) (lf 1564857)) (lf 53332690001951) (lf 14093889002893577404478)) (node (node (lf 1946378253) (lf 1135023667417153620) (lf 1946378253) (lf 1946378253)) (node (lf 106115557138589) (lf 103363488743436) (lf 106115557138589) (lf 106115557138589)) (lf 107598678076773038304280612) (lf 3244303)) (node (node (lf 35736342749209) (lf 123156980039726) (lf 35736342749209) (lf 35736342749209)) (node (lf 14027399367) (lf 8117504225823265783834) (lf 14027399367) (lf 14027399367)) (lf 13429788193594314407980) (lf 3260753))) (node (node (node (lf 1335431) (lf 1138800) (lf 1335431) (lf 1335431)) (node (lf 1342104577880981538) (lf 9150539909450900865052) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8120868889) (lf 140751448047696) (lf 8120868889) (lf 8120868889)) (lf 140754200363192)) (node (node (lf 14161207443) (lf 107214061568046) (lf 14161207443) (lf 14161207443)) (node (lf 12416622761) (lf 1117009269243183188) (lf 12416622761) (lf 12416622761)) (lf 1144037465621446814) (lf 2105473)) (node (node (lf 88521223397517) (lf 1117019164512288870) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592303) (lf 130851279847436) (lf 4362592303) (lf 4362592303)) (lf 131407277777095) (lf 3211553)) (node (node (lf 123708011454621) (lf 12885819456) (lf 123708011454621) (lf 123708011454621)) (node (lf 1925339) (lf 120957017227296) (lf 1925339) (lf 1925339)) (lf 69826572574823) (lf 3342687))) (node (node (node (lf 4764852231) (lf 1144021517937393688) (lf 4764852231) (lf 4764852231)) (node (lf 103915460010125) (lf 774706004842872862) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832853147) (lf 9445777909713082318918) (lf 14832853147) (lf 14832853147)) (lf 70926889607277)) (node (node (lf 14429659287) (lf 954870335869190202) (lf 14429659287) (lf 14429659287)) (node (lf 138001528610971) (lf 1026937270790029396) (lf 138001528610971) (lf 138001528610971)) (lf 70925010313297) (lf 70926889394241)) (node (node (lf 1302559) (lf 92369446043676) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 1163278) (lf 17114325167) (lf 17114325167)) (lf 62129454227497) (lf 3424565)) (node (node (lf 88253503491431971867082756) (lf 139652339056726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302181903) (lf 130852890460196) (lf 5302181903) (lf 5302181903)) (lf 62129856946281) (lf 3539315))) (node (node (node (lf 13490266265) (lf 1116999920441557020) (lf 13490266265) (lf 13490266265)) (node (lf 130853629116558) (lf 9298023798844391161900) (lf 130853629116558) (lf 130853629116558)) (lf 12839492374438441811996) (lf 141304224719037)) (node (node (lf 10404368998033204142098) (lf 107215269527616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738221977645) (lf 8117206980551277395980) (lf 35738221977645) (lf 35738221977645)) (lf 141302345375905) (lf 1157564759124410592)) (node (node (lf 105014166282383) (lf 125354929586206) (lf 105014166282383) (lf 105014166282383)) (node (lf 1153027620231119008) (lf 90170288537626) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1925227) (lf 3547567)) (node (node (lf 125906229436549) (lf 900814493674995736) (lf 125906229436549) (lf 125906229436549)) (node (lf 5839167571) (lf 1949806) (lf 5839167571) (lf 5839167571)) (lf 2007251) (lf 3408255)))) (node (node (node (node (lf 286727) (lf 13087801408) (lf 286727) (lf 286727)) (node (lf 1333122667058085924) (lf 9150359765465805717532) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 122060220809366) (lf 8560181066288524214332) (lf 122060220809366) (lf 122060220809366)) (lf 16443547861)) (node (node (lf 1171471) (lf 878304193461829676) (lf 1171471) (lf 1171471)) (node (lf 1564823) (lf 9150539925943575281722) (lf 1564823) (lf 1564823)) (lf 105784551419033653416149022) (lf 141304358985919)) (node (node (lf 51129237069837) (lf 123154631360608) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472861) (lf 120955675049996) (lf 139101174472861) (lf 139101174472861)) (lf 130307766132901) (lf 3195157)) (node (node (lf 53330676293657) (lf 105565196386356) (lf 53330676293657) (lf 53330676293657)) (node (lf 745551) (lf 8707854079378573721626) (lf 745551) (lf 745551)) (lf 130307497500845) (lf 3277145))) (node (node (node (lf 1597579) (lf 16912572540) (lf 1597579) (lf 1597579)) (node (lf 1342130966965370914) (lf 9298167905236374257692) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1549304248956272664) (lf 130856648556636) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 8523833403)) (node (node (lf 5704491033) (lf 837768496066019380) (lf 5704491033) (lf 5704491033)) (node (lf 12953526425) (lf 125357748256868) (lf 12953526425) (lf 12953526425)) (lf 53332690051153) (lf 70927023841345)) (node (node (lf 121506572230797) (lf 138551552344176) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341791) (lf 8560280119092047478796) (lf 4228341791) (lf 4228341791)) (lf 131407143297191) (lf 3375401)) (node (node (lf 8265006124671624773784) (lf 15034024032) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14832771277) (lf 8117504229121800667168) (lf 14832771277) (lf 14832771277)) (lf 69826438324271) (lf 3408231))) (node (node (node (lf 1237127) (lf 878297595318222876) (lf 1237127) (lf 1237127)) (node (lf 103365704188044) (lf 7822257249148155150376) (lf 103365704188044) (lf 103365704188044)) (node (lf 14698569883) (lf 8781650092559614853200) (lf 14698569883) (lf 14698569883)) (lf 68727329366077)) (node (node (lf 14429708439) (lf 1116999922454822970) (lf 14429708439) (lf 14429708439)) (node (lf 137451571470490) (lf 1144031961552912470) (lf 137451571470490) (lf 137451571470490)) (lf 6510223393) (lf 70926084087873)) (node (node (lf 52229017165851) (lf 105563585773596) (lf 52229017165851) (lf 52229017165851)) (node (lf 11806492703664705601592) (lf 120955809267726) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 128108608659625) (lf 3424567)) (node (node (lf 125905424130211) (lf 136354475212896) (lf 125905424130211) (lf 125905424130211)) (node (lf 1712209) (lf 122056797306916) (lf 1712209) (lf 1712209)) (lf 62129856913489) (lf 3424633))) (node (node (node (lf 900812294652477572) (lf 878300893987373086) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 4094074917) (lf 1144024268058640428) (lf 4094074917) (lf 4094074917)) (lf 123709890928797) (lf 139104664527069)) (node (node (lf 102814874558611) (lf 1135014321366990912) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661785629) (lf 84671790792716) (lf 33538661785629) (lf 33538661785629)) (lf 9445746397716005126304) (lf 1157563659344150720)) (node (node (lf 122606218076303) (lf 123156577386536) (lf 122606218076303) (lf 122606218076303)) (node (lf 1728707) (lf 122056126218266) (lf 1728707) (lf 1728707)) (lf 16040960235) (lf 3260743)) (node (node (lf 8412526037914533249156) (lf 109961364242456) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698602707) (lf 130855843250256) (lf 14698602707) (lf 14698602707)) (lf 137455329886418) (lf 10201686040)))) (node (node (node (node (lf 548899) (lf 14362435670) (lf 548899) (lf 548899)) (node (lf 128104447402149) (lf 7084360458003596869660) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510272597) (lf 122059079008326) (lf 6510272597) (lf 6510272597)) (lf 8658034793)) (node (node (lf 9961593105864873598982) (lf 1026927928967725100) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362543157) (lf 1144024269400817728) (lf 4362543157) (lf 4362543157)) (lf 123710025195679) (lf 140204578824415)) (node (node (lf 6241394717) (lf 1135030264486920288) (lf 6241394717) (lf 6241394717)) (node (lf 139100905906333) (lf 8117414146134136815628) (lf 139100905906333) (lf 139100905906333)) (lf 1099005867797004452) (lf 3162395)) (node (node (lf 10625756967207516209176) (lf 105565599039546) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 876635) (lf 1310752) (lf 876635) (lf 876635)) (lf 1067481769849749676) (lf 3277149))) (node (node (node (lf 7158066364012550996100) (lf 878287699444989976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234853) (lf 1116978477548830748) (lf 7315234853) (lf 7315234853)) (node (lf 8255152219) (lf 140752387571806) (lf 8255152219) (lf 8255152219)) (lf 16980598971)) (node (node (lf 10182981046451145162756) (lf 1008913530995081268) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 16711622809) (lf 136352864600176) (lf 16711622809) (lf 16711622809)) (lf 8657838175) (lf 70927023743073)) (node (node (lf 121508719763613) (lf 1144050654123114616) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953575611) (lf 9445777877827245113356) (lf 12953575611) (lf 12953575611)) (lf 1071983720075411622) (lf 3162411)) (node (node (lf 303139) (lf 117661971955796) (lf 303139) (lf 303139)) (node (lf 14832738445) (lf 8707854082677108604960) (lf 14832738445) (lf 14832738445)) (lf 110621361578709332299202606) (lf 3260781))) (node (node (node (lf 11208351879) (lf 864776899690758172) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763625100) (lf 1117002670025932840) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 68725987057749) (lf 8781650099156684619868) (lf 68725987057749) (lf 68725987057749)) (lf 141304224768237)) (node (node (lf 270361) (lf 954870336271843392) (lf 270361) (lf 270361)) (node (lf 35738222026797) (lf 1117018059967430756) (lf 35738222026797) (lf 35738222026797)) (lf 141302345490653) (lf 141304359002305)) (node (node (lf 52228882915343) (lf 123155772080156) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557171361) (lf 130851414065166) (lf 106115557171361) (lf 106115557171361)) (lf 136904835899593) (lf 3506491)) (node (node (lf 99517413531813) (lf 136354743648356) (lf 99517413531813) (lf 99517413531813)) (node (lf 1513271053890756686) (lf 1540156) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 70926084186193) (lf 3219847))) (node (node (node (lf 1171595) (lf 1134993976845107230) (lf 1171595) (lf 1171595)) (node (lf 103366442524836) (lf 9298167914032467279916) (lf 103366442524836) (lf 103366442524836)) (lf 9298167940976811344076) (lf 9445872513900345131228)) (node (node (lf 8043618172539944263818) (lf 13422911600) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557187765) (lf 8559982881516640485388) (lf 106115557187765) (lf 106115557187765)) (lf 15504023779) (lf 3178765)) (node (node (lf 8191075032088930599054) (lf 13423181868) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12027664488512300269574) (lf 8560136011600552755226) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1941613) (lf 3195211)) (node (node (lf 6912548903) (lf 8265105198911463276568) (lf 6912548903) (lf 6912548903)) (node (lf 761941) (lf 130856648556636) (lf 761941) (lf 761941)) (lf 8121131093) (lf 10604339230)))) (node (node (node (node (lf 1335429) (lf 15033983072) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 7822284264148849655836) (lf 15637749925) (lf 15637749925)) (node (lf 6510272537) (lf 120960238452816) (lf 6510272537) (lf 6510272537)) (lf 140754200461544)) (node (node (lf 783713206178758790) (lf 1144021519279570988) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8120705081) (lf 1116998268758130752) (lf 8120705081) (lf 8120705081)) (lf 140202699579551) (lf 1153061709118554302)) (node (node (lf 4093878285) (lf 1117018065000661092) (lf 4093878285) (lf 4093878285)) (node (lf 9298023808194401632412) (lf 120955675049996) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 61029942616135) (lf 3293467)) (node (node (lf 123705863954585) (lf 12483166266) (lf 123705863954585) (lf 123705863954585)) (node (lf 1925325) (lf 122056528871456) (lf 1925325) (lf 1925325)) (lf 1957999) (lf 3211615))) (node (node (node (lf 1155205) (lf 1008913529116033048) (lf 1155205) (lf 1155205)) (node (lf 33538124849165) (lf 8264898036627138740254) (lf 33538124849165) (lf 33538124849165)) (node (lf 8255135771) (lf 8781587036667273412678) (lf 8255135771) (lf 8255135771)) (lf 16846250171)) (node (node (lf 5838725143) (lf 1135014320561684532) (lf 5838725143) (lf 5838725143)) (node (lf 11585104751533025091610) (lf 9150548947436481200212) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 70925010329633) (lf 70926889590881)) (node (node (lf 990895282853224602) (lf 116558433779736) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325103) (lf 6936696425724523053070) (lf 12819325103) (lf 12819325103)) (lf 66528037642343) (lf 3326251)) (node (node (lf 1351717) (lf 136353669906516) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 114360215797796) (lf 7449747535) (lf 7449747535)) (lf 131407344877742) (lf 3342703))) (node (node (node (lf 11342651527) (lf 1008913529384468508) (lf 11342651527) (lf 11342651527)) (node (lf 11142328850567594819598) (lf 7084387488397454164012) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12839492374438441861204) (lf 9445795942803289505896) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139105067180221)) (node (node (lf 1269787) (lf 1008913531800387648) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 1144052852273938544) (lf 33539064504349) (lf 33539064504349)) (lf 141302345490593) (lf 141304224751841)) (node (node (lf 105014166282395) (lf 138548935098396) (lf 105014166282395) (lf 105014166282395)) (node (lf 869299194305118368) (lf 87971265249306) (lf 869299194305118368) (lf 869299194305118368)) (lf 1117020816129425608) (lf 3375425)) (node (node (lf 125905424130181) (lf 138555109113976) (lf 125905424130181) (lf 125905424130181)) (node (lf 123159329734856) (lf 1802332) (lf 123159329734856) (lf 123159329734856)) (lf 1007715) (lf 3441021))) (node (node (node (lf 147337511018500) (lf 954870334661230632) (lf 147337511018500) (lf 147337511018500)) (node (lf 134153036538020) (lf 1008901981559586862) (lf 134153036538020) (lf 134153036538020)) (lf 9298154428528259072156) (lf 9335178535360133824700)) (node (node (lf 2214830107) (lf 963886881576763476) (lf 2214830107) (lf 2214830107)) (node (lf 103916399599773) (lf 8117288045344570212364) (lf 103916399599773) (lf 103916399599773)) (lf 8634112179769926238370) (lf 3293453)) (node (node (lf 1318945) (lf 11543642156) (lf 1318945) (lf 1318945)) (node (lf 127008023044231) (lf 127553684439066) (lf 127008023044231) (lf 127008023044231)) (lf 62129722662957) (lf 3342667)) (node (node (lf 15503532199) (lf 8412471988117571960860) (lf 15503532199) (lf 15503532199)) (node (lf 134155184283858) (lf 108864268189756) (lf 134155184283858) (lf 134155184283858)) (lf 8389566517) (lf 11543863340))))) (node (node (node (node (node (lf 286725) (lf 12483387450) (lf 286725) (lf 286725)) (node (lf 8486285992611741450374) (lf 7084324429206577840156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211661586583) (lf 129754989428796) (lf 118211661586583) (lf 118211661586583)) (lf 16980549861)) (node (node (lf 918828891447050372) (lf 1135014319756378152) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515687) (lf 1008916279774150708) (lf 1515687) (lf 1515687)) (lf 69825498701855) (lf 14093889002893577273406)) (node (node (lf 4093878299) (lf 1144030866671910996) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472885) (lf 1146892) (lf 139101174472885) (lf 139101174472885)) (lf 130307766132963) (lf 3260687)) (node (node (lf 53328528793625) (lf 11677859886) (lf 53328528793625) (lf 53328528793625)) (node (lf 15638012103) (lf 8191291202118238208026) (lf 15638012103) (lf 15638012103)) (lf 139104127639725) (lf 3293521))) (node (node (node (lf 1597575) (lf 1597552) (lf 1597575) (lf 1597575)) (node (lf 1342130966160048162) (lf 8265105201110486532124) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 8120967193) (lf 122060555403356) (lf 8120967193) (lf 8120967193)) (lf 2056315)) (node (node (lf 14161240211) (lf 1116999921649516590) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 1026943873765376096) (lf 12416622745) (lf 12416622745)) (lf 1144036915530088606) (lf 70927023841401)) (node (node (lf 103914654638235) (lf 1135033563021803622) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362592287) (lf 140746884644876) (lf 4362592287) (lf 4362592287)) (lf 131407277777063) (lf 3277089)) (node (node (lf 123708011454617) (lf 136352327729216) (lf 123708011454617) (lf 123708011454617)) (node (lf 1794187) (lf 122056528871456) (lf 1794187) (lf 1794187)) (lf 62129856897071) (lf 3514795))) (node (node (node (lf 4764917767) (lf 711654512359882780) (lf 4764917767) (lf 4764917767)) (node (lf 130304812884133) (lf 9371720695450234617886) (lf 130304812884133) (lf 130304812884133)) (node (lf 14967070931) (lf 8191345275000580702288) (lf 14967070931) (lf 14967070931)) (lf 70926889492573)) (node (node (lf 10671546515) (lf 1008913531397734458) (lf 10671546515) (lf 10671546515)) (node (lf 104466222637210) (lf 9150593984532266614870) (lf 104466222637210) (lf 104466222637210)) (lf 53332555735073) (lf 70926621089889)) (node (node (lf 18144022454295) (lf 94568469331996) (lf 18144022454295) (lf 18144022454295)) (node (lf 17114325151) (lf 122055320911886) (lf 17114325151) (lf 17114325151)) (lf 66527500738601) (lf 3473717)) (node (node (lf 88255274414894044026257412) (lf 125359358771296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7449862223) (lf 103365099356196) (lf 7449862223) (lf 7449862223)) (lf 70926084202605) (lf 3252619))) (node (node (node (lf 92369178378372) (lf 1134992877333479452) (lf 92369178378372) (lf 92369178378372)) (node (lf 130854635823246) (lf 954873083708735532) (lf 130854635823246) (lf 130854635823246)) (lf 139103322218715) (lf 141304224653533)) (node (node (lf 10404369013426366930962) (lf 1116998270033264704) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738221977629) (lf 5903651734897633214476) (lf 35738221977629) (lf 35738221977629)) (lf 1153045214564942032) (lf 1157564759124410560)) (node (node (lf 122606352326799) (lf 10604118046) (lf 122606352326799) (lf 122606352326799)) (node (lf 1153027620096901280) (lf 1261594) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 7449976939) (lf 3162439)) (node (node (lf 6641602578041397330052) (lf 7084360455804573614104) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430150867) (lf 2097280) (lf 14430150867) (lf 14430150867)) (lf 2056419) (lf 3441023)))) (node (node (node (node (lf 548871) (lf 1638595) (lf 548871) (lf 548871)) (node (lf 1333122668064743462) (lf 9297933718055750565916) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 118211594469526) (lf 8560280145480326545468) (lf 118211594469526) (lf 118211594469526)) (lf 16443547829)) (node (node (lf 1216014782356905990) (lf 878307491996762156) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1368215) (lf 9298167921729048674362) (lf 1368215) (lf 1368215)) (lf 105785658228184424664121374) (lf 141304358887647)) (node (node (lf 51131384569883) (lf 123158389456992) (lf 51131384569883) (lf 51131384569883)) (node (lf 103915996946589) (lf 127552744914956) (lf 103915996946589) (lf 103915996946589)) (lf 134706081079461) (lf 3227925)) (node (node (lf 10625756950164884652056) (lf 123157382692916) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 876623) (lf 9445723842328297963546) (lf 876623) (lf 876623)) (lf 139104127393965) (lf 3178845))) (node (node (node (lf 1335443) (lf 16913031292) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 9371954881531346681884) (lf 1417261) (lf 1417261)) (node (lf 1549304248956256280) (lf 127558247841886) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 17114833147)) (node (node (lf 5704687641) (lf 878304193998700596) (lf 5704687641) (lf 5704687641)) (node (lf 16711688377) (lf 1117018065336205412) (lf 16711688377) (lf 16711688377)) (lf 70925010329693) (lf 70927023808625)) (node (node (lf 121508719730843) (lf 139651063988336) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341883) (lf 8707854071681992327180) (lf 8523341883) (lf 8523341883)) (lf 1071984270166999238) (lf 3408169)) (node (node (lf 1008911880453079196) (lf 16644636792) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15906513101) (lf 8191291205416773091360) (lf 15906513101) (lf 15906513101)) (lf 110621361578709332567834702) (lf 3424615))) (node (node (node (lf 1368199) (lf 810733704162213916) (lf 1368199) (lf 1368199)) (node (lf 129754989961380) (lf 1026930677478359080) (lf 129754989961380) (lf 129754989961380)) (node (lf 16846119067) (lf 9445732879214366670928) (lf 16846119067) (lf 16846119067)) (lf 68726792364093)) (node (node (lf 14429642887) (lf 1135009370007896122) (lf 14429642887) (lf 14429642887)) (node (lf 137451705688218) (lf 1117015860944175200) (lf 137451705688218) (lf 137451705688218)) (lf 8657838113) (lf 116061638510497148659695712)) (node (node (lf 18144022421519) (lf 13423050780) (lf 18144022421519) (lf 18144022421519)) (node (lf 11806492703664705568800) (lf 122055320911886) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 136904835915977) (lf 3522871)) (node (node (lf 99517413499043) (lf 138553498501216) (lf 99517413499043) (lf 99517413499043)) (node (lf 1513271053890756686) (lf 127554355527716) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 70926084202577) (lf 3449251))) (node (node (node (lf 109962438312070) (lf 864777999202385950) (lf 109962438312070) (lf 109962438312070)) (node (lf 11363716799950966136868) (lf 8265096202707324796972) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 139103322218701) (lf 139104664527037)) (node (node (lf 120407060603027) (lf 1144019867797536832) (lf 120407060603027) (lf 120407060603027)) (node (lf 68723570810925) (lf 7674539165976971395084) (lf 68723570810925) (lf 68723570810925)) (lf 1153045214430625952) (lf 3318163)) (node (node (lf 122606218043535) (lf 125355600674856) (lf 122606218043535) (lf 122606218043535)) (node (lf 1859779) (lf 130852219371546) (lf 1859779) (lf 1859779)) (lf 15906726115) (lf 3293511)) (node (node (lf 8412526040113556504708) (lf 7896161310237346398232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430134419) (lf 122060555403356) (lf 14430134419) (lf 14430134419)) (lf 2007157) (lf 13087473688)))) (node (node (node (node (lf 1106053) (lf 14362894422) (lf 1106053) (lf 1106053)) (node (lf 15637749927) (lf 9297969746852769595420) (lf 15637749927) (lf 15637749927)) (node (lf 8120885333) (lf 129755660517446) (lf 8120885333) (lf 8120885333)) (lf 13872528070710125199416)) (node (node (lf 86871016292486) (lf 107213927350316) (lf 86871016292486) (lf 86871016292486)) (node (lf 8120639541) (lf 954868681635692608) (lf 8120639541) (lf 8120639541)) (lf 140202833862871) (lf 140204578824383)) (node (node (lf 33537319477261) (lf 1144037463741677664) (lf 33537319477261) (lf 33537319477261)) (node (lf 7084401006900703232156) (lf 8560136003903971360780) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1099008066820260004) (lf 3195163)) (node (node (lf 88521357631641) (lf 116560715481146) (lf 88521357631641) (lf 88521357631641)) (node (lf 1486246157188972610) (lf 108862389141536) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1135037413930401964) (lf 3293533))) (node (node (node (lf 106501) (lf 878294296514854936) (lf 106501) (lf 106501)) (node (lf 4094009357) (lf 1144000075715706908) (lf 4094009357) (lf 4094009357)) (node (lf 6241869851) (lf 129757942218856) (lf 6241869851) (lf 6241869851)) (lf 17114816747)) (node (node (lf 10182981059645553180690) (lf 1026927929504596020) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 9150449853405299277976) (lf 139651399532656) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 6510338081) (lf 70927023743041)) (node (node (lf 121508719730829) (lf 1144050657881211000) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575599) (lf 5903651735997144842254) (lf 12953575599) (lf 12953575599)) (lf 1908841) (lf 3195179)) (node (node (lf 11208532131) (lf 123159530176596) (lf 11208532131) (lf 11208532131)) (node (lf 15906480269) (lf 9445723845626832846880) (lf 15906480269) (lf 15906480269)) (lf 110621361574202983892762670) (lf 3309933))) (node (node (node (lf 13355835527) (lf 954848892238331932) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 6862999537914772619308) (lf 1433647) (lf 1433647)) (node (lf 53332555767837) (lf 9445732885811436437596) (lf 53332555767837) (lf 53332555767837)) (lf 141304224768221)) (node (node (lf 10805780631) (lf 963877535526600768) (lf 10805780631) (lf 10805780631)) (node (lf 35738222026781) (lf 1135032458745348196) (lf 35738222026781) (lf 35738222026781)) (lf 123710025212065) (lf 141304358969569)) (node (node (lf 86441664369572614550798358) (lf 125354795368476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 141300197728441) (lf 140747018862606) (lf 141300197728441) (lf 141300197728441)) (lf 136904835899561) (lf 3522875)) (node (node (lf 95119098552453) (lf 16643981424) (lf 95119098552453) (lf 95119098552453)) (node (lf 1513271053890756686) (lf 129754989428796) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 70926084153425) (lf 3375485))) (node (node (node (lf 1269899) (lf 1144001176099864606) (lf 1269899) (lf 1269899)) (node (lf 1098981675520925860) (lf 1135001672419770412) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 8265136760400524181660) (lf 9445872513900345131196)) (node (node (lf 8043618171440365453450) (lf 13423370352) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187757) (lf 9445426597056309575692) (lf 106115557187757) (lf 106115557187757)) (lf 15772475619) (lf 3195149)) (node (node (lf 8191210140627843104918) (lf 116559775957036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027736546106338197510) (lf 108861986488346) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 68727060930667) (lf 3244363)) (node (node (lf 3154436131) (lf 9150548914451132366872) (lf 3154436131) (lf 3154436131)) (node (lf 134155184283858) (lf 140752253354076) (lf 134155184283858) (lf 134155184283858)) (lf 8121131061) (lf 13087522846)))) (node (node (node (node (lf 1597573) (lf 15301959780) (lf 1597573) (lf 1597573)) (node (lf 15637881001) (lf 9298023790048298139676) (lf 15637881001) (lf 15637881001)) (node (lf 8120885273) (lf 127557308317776) (lf 8120885273) (lf 8120885273)) (lf 1153058410180968632)) (node (node (lf 1204243) (lf 878304193596047406) (lf 1204243) (lf 1204243)) (node (lf 8120639529) (lf 9298276011418640646208) (lf 8120639529) (lf 8120639529)) (lf 1144037465621479638) (lf 1153061709118423230)) (node (node (lf 6241361933) (lf 1135032463510175844) (lf 6241361933) (lf 6241361933)) (node (lf 9298010295745849426076) (lf 122055186694156) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13208364209916567371814) (lf 3326235)) (node (node (lf 123708011454623) (lf 136351925076026) (lf 123708011454623) (lf 123708011454623)) (node (lf 1679499) (lf 8117414157129253093408) (lf 1679499) (lf 1679499)) (lf 62129856929895) (lf 3244383))) (node (node (node (lf 1351813) (lf 107212585173016) (lf 1351813) (lf 1351813)) (node (lf 59927477723173) (lf 7084324430306089467934) (lf 59927477723173) (lf 59927477723173)) (node (lf 14967087323) (lf 8560280150977884684358) (lf 14967087323) (lf 14967087323)) (lf 16846119099)) (node (node (lf 10268893331) (lf 1144021519816441908) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559963) (lf 1008922872280514644) (lf 105016045559963) (lf 105016045559963)) (lf 6510321745) (lf 70926889590849)) (node (node (lf 8117414157133615939724) (lf 117657945423896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 87970459942926) (lf 12819325087) (lf 12819325087)) (lf 62129454243881) (lf 3440943)) (node (node (lf 55528357437477) (lf 138552693194836) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465167) (lf 120957285662756) (lf 5436465167) (lf 5436465167)) (lf 139654017663150) (lf 3441009))) (node (node (node (lf 13490135175) (lf 85771236016156) (lf 13490135175) (lf 13490135175)) (node (lf 131403384938639) (lf 9297996777246626889772) (lf 131403384938639) (lf 131403384938639)) (lf 12839366271999406669852) (lf 139105067049149)) (node (node (lf 32437673631771) (lf 1026927930309902400) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860085) (lf 5682236762817187397644) (lf 68723570860085) (lf 68723570860085)) (lf 141302345474257) (lf 141304224751809)) (node (node (lf 122606352326811) (lf 139648446742556) (lf 122606352326811) (lf 122606352326811)) (node (lf 1153027620231151800) (lf 8117288053041151606810) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1117020816129425576) (lf 3408193)) (node (node (lf 99517413499013) (lf 139654620758136) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027423944) (lf 1818718) (lf 14027423944) (lf 14027423944)) (lf 1666398940121808978) (lf 3539325))) (node (node (node (lf 147337511141389) (lf 1008913530189774888) (lf 147337511141389) (lf 147337511141389)) (node (lf 466983) (lf 7084387492795500675124) (lf 466983) (lf 466983)) (lf 9298167940976408625308) (lf 9445872510601273245884)) (node (node (lf 18143888236557) (lf 1008922877850550356) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100906021037) (lf 8191075021639542636556) (lf 139100906021037) (lf 139100906021037)) (lf 1876069) (lf 3326221)) (node (node (lf 18144022470681) (lf 136350985551916) (lf 18144022470681) (lf 18144022470681)) (node (lf 963880284776317062) (lf 129752707727386) (lf 963880284776317062) (lf 963880284776317062)) (lf 68727060930605) (lf 3178833)) (node (node (lf 11745419427) (lf 756690506821730332) (lf 11745419427) (lf 11745419427)) (node (lf 16376365269) (lf 114361826410556) (lf 16376365269) (lf 16376365269)) (lf 16980582645) (lf 13087637548))))) (node (node (node (node (node (lf 548869) (lf 13087752250) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 7822194192156302082076) (lf 1384489) (lf 1384489)) (node (lf 122609976533143) (lf 130854501072956) (lf 122609976533143) (lf 122609976533143)) (lf 16980549845)) (node (node (lf 918828892453707914) (lf 1144021519011135528) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1515671) (lf 9298167918430513791028) (lf 1515671) (lf 1515671)) (lf 69825364418591) (lf 141304358985967)) (node (node (lf 6241361947) (lf 117660831318102) (lf 6241361947) (lf 6241361947)) (node (lf 106115557073053) (lf 108861046964236) (lf 106115557073053) (lf 106115557073053)) (lf 130307497681061) (lf 3326223)) (node (node (lf 53330676293663) (lf 138550143057966) (lf 53330676293663) (lf 53330676293663)) (node (lf 15638077641) (lf 8191345245313766752282) (lf 15638077641) (lf 15638077641)) (lf 139104127590605) (lf 3342673))) (node (node (node (lf 1204363) (lf 16644137080) (lf 1204363) (lf 1204363)) (node (lf 1342130966965370924) (lf 1008892085954936860) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1549291054145634328) (lf 127558113624156) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8523849851)) (node (node (lf 115459056910483) (lf 1135014320159031342) (lf 115459056910483) (lf 115459056910483)) (node (lf 16711622837) (lf 123158725001312) (lf 16711622837) (lf 16711622837)) (lf 1843297) (lf 70927023841393)) (node (node (lf 121506840682651) (lf 136348770959472) (lf 121506840682651) (lf 121506840682651)) (node (lf 8523358271) (lf 8117504218126684389388) (lf 8523358271) (lf 8523358271)) (lf 128108608413863) (lf 3326241)) (node (node (lf 864779649745649816) (lf 138551351017536) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1925259) (lf 127554087092256) (lf 1925259) (lf 1925259)) (lf 69826572574767) (lf 3391845))) (node (node (node (lf 4765048839) (lf 756690508633669660) (lf 4765048839) (lf 4765048839)) (node (lf 130303739076749) (lf 9150539910550412492830) (lf 130303739076749) (lf 130303739076749)) (node (lf 16846151899) (lf 8707854109065387671632) (lf 16846151899) (lf 16846151899)) (lf 70926889492541)) (node (node (lf 14429642899) (lf 1035935129162006586) (lf 14429642899) (lf 14429642899)) (node (lf 137451705696443) (lf 9371954913417183887446) (lf 137451705696443) (lf 137451705696443)) (lf 70925010313249) (lf 70926621089857)) (node (node (lf 18144022454287) (lf 98966515908636) (lf 18144022454287) (lf 18144022454287)) (node (lf 1581121) (lf 130851414065166) (lf 1581121) (lf 1581121)) (lf 66528037642281) (lf 3522869)) (node (node (lf 95119098552483) (lf 126458870415456) (lf 95119098552483) (lf 95119098552483)) (node (lf 6375989263) (lf 108862657576996) (lf 6375989263) (lf 6375989263)) (lf 62129856946257) (lf 3375481))) (node (node (node (lf 109961364422788) (lf 1135014318951071772) (lf 109961364422788) (lf 109961364422788)) (node (lf 1071961176664227982) (lf 1008916279237279788) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 123709890977949) (lf 141304224653501)) (node (node (lf 102815008792731) (lf 1116999922857476160) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311925) (lf 84671790792716) (lf 68723839311925) (lf 68723839311925)) (lf 1013431976714698912) (lf 1157564759124213952)) (node (node (lf 122608365609119) (lf 136350046027806) (lf 122608365609119) (lf 122608365609119)) (node (lf 581699) (lf 114359544709146) (lf 581699) (lf 581699)) (lf 893035) (lf 3211591)) (node (node (lf 8412526040113757855906) (lf 7822284261949826400280) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14698586323) (lf 120960238452816) (lf 14698586323) (lf 14698586323)) (lf 2056403) (lf 3539327)))) (node (node (node (node (lf 286739) (lf 14228217940) (lf 286739) (lf 286739)) (node (lf 1333122668064743460) (lf 7895990175650529263644) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 122060220711062) (lf 8560289152679581302844) (lf 122060220711062) (lf 122060220711062)) (lf 16443416757)) (node (node (lf 1216014783430647814) (lf 109964250415148) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 104465954029718) (lf 109964048597056) (lf 104465954029718) (lf 104465954029718)) (lf 105785658228184424395685918) (lf 141304358887615)) (node (node (lf 2214830093) (lf 1117015862219309152) (lf 2214830093) (lf 2214830093)) (node (lf 139100905971885) (lf 129751768203276) (lf 139100905971885) (lf 139100905971885)) (lf 1099008067021611234) (lf 3277077)) (node (node (lf 87046201075363972919820312) (lf 12080513076) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 745539) (lf 9445777885523826507802) (lf 745539) (lf 745539)) (lf 1135037413930598604) (lf 3195229))) (node (node (node (lf 1597587) (lf 17046790270) (lf 1597587) (lf 1597587)) (node (lf 4094009381) (lf 1026906484464451612) (lf 4094009381) (lf 4094009381)) (node (lf 1794139) (lf 129757271130206) (lf 1794139) (lf 1794139)) (lf 16980599019)) (node (node (lf 5704687645) (lf 878307492533633076) (lf 5704687645) (lf 5704687645)) (node (lf 12416524441) (lf 126457259884646) (lf 12416524441) (lf 12416524441)) (lf 53332690051105) (lf 70927023808609)) (node (node (lf 103914654638221) (lf 1135043454868357240) (lf 103914654638221) (lf 103914654638221)) (node (lf 8523341871) (lf 8781641047976964751372) (lf 8523341871) (lf 8523341871)) (lf 1071984270166999206) (lf 3424553)) (node (node (lf 1008911880453079192) (lf 16913072252) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14027432077) (lf 9445669802431304302624) (lf 14027432077) (lf 14027432077)) (lf 110620845065368920025317422) (lf 3178861))) (node (node (node (lf 1630343) (lf 878300893853155356) (lf 1630343) (lf 1630343)) (node (lf 129753983254668) (lf 1035937876733116456) (lf 129753983254668) (lf 129753983254668)) (node (lf 9224371956933029675162) (lf 9445777915210640457808) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672658419772)) (node (node (lf 7895918115861830975622) (lf 1144021520219095098) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 1135030259722092640) (lf 1548349) (lf 1548349)) (lf 70925010214945) (lf 141304359002361)) (node (node (lf 34636831121423) (lf 116558702215196) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115691421857) (lf 127552879132686) (lf 106115691421857) (lf 106115691421857)) (lf 136904835915945) (lf 3359035)) (node (node (lf 125905692565667) (lf 139653010145376) (lf 125905692565667) (lf 125905692565667)) (node (lf 184724396580942) (lf 129753378816036) (lf 184724396580942) (lf 184724396580942)) (lf 70926084186217) (lf 3473785))) (node (node (node (lf 109962438312068) (lf 954870333990141982) (lf 109962438312068) (lf 109962438312068)) (node (lf 103916265447589) (lf 9298113870836938735660) (lf 103916265447589) (lf 103916265447589)) (lf 139103322218653) (lf 139104664395965)) (node (node (lf 6862900449933387776138) (lf 1144021520621748288) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570810909) (lf 8117261023746805940236) (lf 68723570810909) (lf 68723570810909)) (lf 6913040483) (lf 3547567)) (node (node (lf 122608365592719) (lf 11275206696) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630279) (lf 103364428267546) (lf 1630279) (lf 1630279)) (lf 16846266603) (lf 3342663)) (node (node (lf 8412526040113757855876) (lf 8265096191712208519192) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14698569875) (lf 127558113624156) (lf 14698569875) (lf 14698569875)) (lf 8389599349) (lf 10470121500)))) (node (node (node (node (lf 1138821) (lf 15033524320) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 7084387479601361141788) (lf 12416524453) (lf 12416524453)) (node (lf 5839167513) (lf 130855172161606) (lf 5839167513) (lf 5839167513)) (lf 141303956283625)) (node (node (lf 95667109314694) (lf 1116999921515298860) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362543145) (lf 9150593972437638709312) (lf 4362543145) (lf 4362543145)) (lf 123710025162911) (lf 140203773386943)) (node (node (lf 51129505521677) (lf 1035953271707844708) (lf 51129505521677) (lf 51129505521677)) (node (lf 9298023808194401697964) (lf 108861046964236) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1099008067021611172) (lf 3244315)) (node (node (lf 123705863954589) (lf 123157785346106) (lf 123705863954589) (lf 123705863954589)) (node (lf 1679555) (lf 114359947362336) (lf 1679555) (lf 1679555)) (lf 9298226494919463764140) (lf 3342685))) (node (node (node (lf 2483134469) (lf 878307490654584856) (lf 2483134469) (lf 2483134469)) (node (lf 7315365933) (lf 9298275991627431346204) (lf 7315365933) (lf 7315365933)) (node (lf 6376087579) (lf 130857722298476) (lf 6376087579) (lf 6376087579)) (lf 17114816731)) (node (node (lf 10182981059645553131524) (lf 107214464221236) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1531963) (lf 1144050658216755320) (lf 1531963) (lf 1531963)) (lf 70925010329681) (lf 70927023611969)) (node (node (lf 846764701413228684) (lf 1144052853146370172) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953575583) (lf 84671925010446) (lf 12953575583) (lf 12953575583)) (lf 62129454243941) (lf 3244331)) (node (node (lf 15235063971) (lf 125358553464916) (lf 15235063971) (lf 15235063971)) (node (lf 5436465223) (lf 9445732852826087604256) (lf 5436465223) (lf 5436465223)) (lf 140203773452463) (lf 3285391))) (node (node (node (lf 13355901063) (lf 954870333855924252) (lf 13355901063) (lf 13355901063)) (node (lf 3154436111) (lf 7084360466799689891884) (lf 3154436111) (lf 3154436111)) (node (lf 68725987057693) (lf 9445777921807710224476) (lf 68725987057693) (lf 68725987057693)) (lf 141304224768189)) (node (node (lf 12416458905) (lf 1008911878976176192) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311931) (lf 1135043453861691504) (lf 68723839311931) (lf 68723839311931)) (lf 141302345490641) (lf 141304358969537)) (node (node (lf 88521357615255) (lf 10469900316) (lf 88521357615255) (lf 88521357615255)) (node (lf 141300197728417) (lf 9445777878926756741134) (lf 141300197728417) (lf 141300197728417)) (lf 128108474212521) (lf 3195197)) (node (node (lf 125905692598437) (lf 16912449648) (lf 125905692598437) (lf 125905692598437)) (node (lf 184725470445649) (lf 1622086) (lf 184725470445649) (lf 184725470445649)) (lf 13577380161132323242088) (lf 3391869))) (node (node (node (lf 1155085) (lf 878300894658461736) (lf 1155085) (lf 1155085)) (node (lf 134153036562613) (lf 1144008871808729132) (lf 134153036562613) (lf 134153036562613)) (lf 9298167940976811344028) (lf 9445872513900345000124)) (node (node (lf 8043618172539877081226) (lf 136352864755832) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916399665325) (lf 6936696424625011425292) (lf 103916399665325) (lf 103916399665325)) (lf 15504007331) (lf 3244301)) (node (node (lf 8191210140627843104910) (lf 123156845821996) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 98531217821735768159698950) (lf 120956614574106) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 68726792478765) (lf 3260747)) (node (node (lf 6912598055) (lf 9150593950447406153752) (lf 6912598055) (lf 6912598055)) (node (lf 14765695186) (lf 130856782774366) (lf 14765695186) (lf 14765695186)) (lf 8389566565) (lf 11275427880)))) (node (node (node (node (lf 1138823) (lf 15302418532) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468516) (lf 8265096193911231774748) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8120967253) (lf 129756331606096) (lf 8120967253) (lf 8120967253)) (lf 140754200461496)) (node (node (lf 221203) (lf 878307492130979886) (lf 221203) (lf 221203)) (node (lf 8120639513) (lf 1026937276695609428) (lf 8120639513) (lf 8120639513)) (lf 1008928926708973726) (lf 1153061708313116862)) (node (node (lf 6241624093) (lf 1144039662764933220) (lf 6241624093) (lf 6241624093)) (node (lf 9298023808193998979228) (lf 127552744914956) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 131407277777123) (lf 3490079)) (node (node (lf 106113677893785) (lf 138550948364346) (lf 106113677893785) (lf 106113677893785)) (node (lf 1794243) (lf 8191201133424225517600) (lf 1794243) (lf 1794243)) (lf 69826572574827) (lf 3277151))) (node (node (node (lf 11074117765) (lf 1116999920173121560) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 900814494077648926) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832853203) (lf 8781641079862801956934) (lf 14832853203) (lf 14832853203)) (lf 9372081034554964132026)) (node (node (lf 10671562903) (lf 864793392365174842) (lf 10671562903) (lf 10671562903)) (node (lf 138001528627387) (lf 9150593983432754987092) (lf 138001528627387) (lf 138001528627387)) (lf 8657838173) (lf 70926889525345)) (node (node (lf 990895282651873420) (lf 123155503644696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325179) (lf 90169483231246) (lf 17114325179) (lf 17114325179)) (lf 66527500754985) (lf 3375413)) (node (node (lf 55528894308389) (lf 123159664394326) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989319) (lf 122056797306916) (lf 6375989319) (lf 6375989319)) (lf 139654017630382) (lf 3482023))) (node (node (node (lf 11342651525) (lf 107212853608476) (lf 11342651525) (lf 11342651525)) (node (lf 104465350049934) (lf 864785693971841068) (lf 104465350049934) (lf 104465350049934)) (lf 12839492374438441861148) (lf 141304224719085)) (node (node (lf 50031738724379) (lf 1035935129564659776) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064438813) (lf 5903597691702104670220) (lf 33539064438813) (lf 33539064438813)) (lf 123709890896033) (lf 141304224555201)) (node (node (lf 88521357582479) (lf 117658348077086) (lf 88521357582479) (lf 88521357582479)) (node (lf 9445602264933595545760) (lf 8191075029336124031002) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1117020816129196200) (lf 3440961)) (node (node (lf 125906229502117) (lf 139654889193596) (lf 125906229502117) (lf 125906229502117)) (node (lf 15034097868) (lf 1900648) (lf 15034097868) (lf 15034097868)) (lf 2056437) (lf 3359103))) (node (node (node (lf 1206988891270258692) (lf 1035935127954047016) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 516135) (lf 8264979113515059462196) (lf 516135) (lf 516135)) (lf 1826911) (lf 2089087)) (node (node (lf 33537319477275) (lf 116561319690324) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100906021021) (lf 90169349013516) (lf 139100906021021) (lf 139100906021021)) (lf 59930430972003) (lf 3162383)) (node (node (lf 35736342749213) (lf 138550008840236) (lf 35736342749213) (lf 35736342749213)) (node (lf 1035937878814244998) (lf 140747824168986) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 68726792429613) (lf 3211601)) (node (node (lf 15503515811) (lf 9150341751067296202780) (lf 15503515811) (lf 15503515811)) (node (lf 1761367) (lf 120958896275516) (lf 1761367) (lf 1761367)) (lf 16712114405) (lf 13087653934))))))
set_option maxRecDepth 524288 in
private def p21607 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4403a817b00e605cc24b8d07030a21cc5f286db104e1f7c3f548738d46322467048719a1a1d42417c07500e633b23a8c185027a05ec03a80710ea221c441788e9166e21b2417cbe5027a20bc3588ce7104e243c41548718ea22f940c283a509422d14438886d0d6e21d23a8c185074a1d440bd807500e2204c57e84d302710616573813d02f60614665887310561b444f8487382f60614665813d16d61b4426b8b4510e52dae09e882b17ca243c66b8826966f2d144f884d1066204e44294ae7830a05ec6658ce7101127c60bd8cd309d9243e1598c888fc30e741ef47518942204a24dc07500e60cdc0b8c0cb02e1061624d8808827b04f440b87510fc206143f547e190261d4409e817b0fc1204e0bd807500e605cc5b5418580e605ec03a81850fe60cdc0b880cb0836204a3f0c2ab0fc203623f1c47906611f860158029002e007c06189f08ea304f40bd8817101233a40c58d070fd6062605f80d8827b04f40c48808827b1d4409e818902f61f8457387e3121e1fba3f1c3610fc61fbc181846b100202b44074ae782fa1faa3f0c13d02f61f843fdc363051603623f1cc6b0fdd1f8609e8be5055a0aac3a88b45104e1fac352882f092a1f7e20e88128ea3343c3f9413d831204f4404433180ea01c46858ae7022e2da209ec6e10db21a8c687817b00ea01c43f9882f1046209c59b8b450662189c2f784d30d0a1f7c3f187e10fb21f543a887fb027a32e43f7880505c2344606e82ba8ff70b3c328864f0afa1fec18382f50fde201408082ba9a1f06240bd807500e605cc24b8d0f1026202419b86e102e2209c05f841d0fd5343e0bd818919f22022683c07500e63416143828302e133e603a807319f106260bd818917ca1aac6828ccb105d341668387f283131a8c6838d0502f601d403880730fe6332c0b9847f105e189c68683270d0a1fac3ef818905321f843f7875b027a0b3c1a54d0d80ea05ec03980bf02e20a0c06c4d0b81fa04045854d098fc21f7a683cd05068e05ec03a8071028604e457e475d8eba0d2a682cd0509a62f9436088229a0b34145b5c7f3168b01d40398b3716d6051c5a24b3780ea01cc0a58151166d34160bd807500e6332c0b984d317ca1aac4174d03886e054c0714c6b826620243f582ab18d63406145836299ff1bcc3e8871319fb027c0714cfb8c02329267cc33706c60a1c0b84cf781c633d663e86f299e715644fb4cf1819633be1f2840c99db0d0412f828d02e133ae3cc87d10ef91d863b087630fb9126e0bd8075005600a400b801f00e633a40b9849b068a05c44f8881703161faa674c7f3030e205a673c7f303061faa3a1c7cd0e851d3e3f0874e99cb07e412f8283043d338e1a0825e99a711bc57ec7ef19a61fca56fc07500e601c457e8ae502a62b7a670c809104e1ac44174cdf83f614c2493c335124d337628285ea99b70ac4658492783f2097a485c5550c3923962f3867691c30d0c2dd48d791ae242c49386c911c1235e4728cdb0d8a235a66dc6c70d92242a66cc60904f11d1e08f8aee8ddf1bbc3a34cd790121b1c4114cd58c5a1a62669c17f101133460838b5a995f11bc0d18cae999f0c141508ccd8c1209da657c07500e232ba3dfc82b0d7a2022398c7bf0e61332e03a8073093205ca664c75f0f971f343e54cc78c0a19da65cc07519713316316867499871cc43df87ce8e830a8413b41778e821f220b9c173051605da660c10715c932fe0c686f50fa61c8a5afc2b916bd32f6304867699771bbc3b04cb986660b123e0c603054e1872378c6f10f82177265bc4f30a611d763ae87418fb21d0265ac6390d3932ce3af872f8f9a1cba3d4c7e10f5132c62fe861c995f0c2c09e4cad8c1a09e2487c07500e204e2472c8e50d96243a655c6390bd532a65f0864517b524ce1188233161d24be49789330d56239257fcbc104722bfa395c7a90fc21caa653c5670b050996316869a84c7098c1448264840b06d4102470f8f6e1c3a652c3e507f119f622180f08cf319f42ef8678994718cc1654ad981862b5e1f2840a8a2f17fc4fa451183fe13dc29743658a22178428b436186ca0a0c1b04a9b95362b5c3558ad8994301c412383b5007e02123a5c28906b91cf6156862284b7096c140873d0f9a1d2a1bfc36906fd27de158862287fb27dc145869e87ef0fdc2f183fc993f177c2f383f4993b031463749f78816179c34c49f5856218824f8c0bf017a127c1d2803293df27bc4f889f5082627da64dc2b30c4527ce159862093df27b44f9841513dd27b620c841f13d932660398096992f17fc30d4c958196126c1a2840b0bce1a72649c073012a025c034806701960d041578c6e98eb01c463a47338fa21cca3c9c6f90e731edc3c946ed8dda1ce2648c56b0751323e22285ea991b15ac2c947358fa61cd263ccc790e69322e22483a8991317f430f47658fa21d923a4c2810e7e1f843a44c878e661f443794c858086023a641c21b00d132061d683dc98e30d143168c708dff1f4437f4c7f81aa0a3a63ec7d10e2531ee38a8c798fa61c0263bc7b50f421bea63ac3af010931ce280858098e31264368869c98df07ec1474c6d867e18e416441db8396076c0194c6b8556067c06c4c698b6e319e100853298cb07ec2974c638a6e13bc2814c618186102a62fc29305a20d2a62ec4ef0a3907560e381d50065) (q (ReplayFast.packedGroup 6 0x36a662585eb0ade0ea26d3c5690ee531262b58c489b330f1c6cc4da5854e187a6d1c02d03d11eae15382768897112c2f545038f561e842814da18762163c69ec66b0cb2312c69e85ea9b3f0cec6864d9d8286366e0818cfc9b33054c0464d978f36122a6cac65f0bd5364e1d88d918cca163a3e2c6fb0de61bb437f87c48d431c0437a807c867f0cfc31c86a099bb142466e4d8f89e614ba6c6c6cf0ced362e04a8051051d362601d80849b0f1c641ca4d858c1e1f7a6aecd5d0f1931fe06b8c7e9b07101c0674d6f886235ba6c0c48b0f3e1daa6bfc21b00c935f602780669af71a3424e4d79813e041c07140c9851e031606280c9006535de38c8705011935d60ad80f5058e34342f385df07f211ea6b9c09318f208926b8c1b3044935be254845c8f231e243c84d6d802a02526b4cd69044935ae6a480649ad31cec24d4d6784b208926b2c1b50065358e2c1839308bd2cde2248b3686ef14641bb4d5d98fa10d46ae80e29ac3047403e4d47823a351a6afcc7d086a03946aec0110ee1356e21a8d209ab3146c1ba4d578f721db26aac4010fa501fe21b807e9927015404d4c5f8dea310601a807a93db18e419f82c68fd3054c68187d9801202323ebc52306fd1f4e02183728fa3015404a47c5811e002c11247c38092324a03fc03500fd1ede1db83d08ec710944f6437786ce0dda1b8c36706e10dd61b3837486e70d9c1b947598642317a3a6c74d076e31023aac7630ea91cee3ac873a8e3b1d6438e47118eb21c42383c7590e0d1dce3e987728f4f1f643eb47a18fb21e9a3ccc7a10fd11e2e3db878a8f131f143c447698f8a1da23b8c7d10ee11dde3e887988bbb1f0c2ee43958eee0e523bac77507291dce3b983948ef31de41ca47718ee20e526a9c07500e605ca67bc12301060e640784c85878632123f1c32f0fc51fee1f687fa92170ac4485467d80ea19f2079c07501e503be03a80ee81eb01d407a40f780ea03da1c0c3690701026e039809a81e301d407843f186d60fc2043c071010d02260388088810301c4040437d86d20df227dc36d09f502560398094810b01c4042408380e2020a28bc5550a2d1e7e3db879e80ff040c04f8cf700fd312e2208c4a9aa3184c4ea4d4f88020e541b987730fa61d9a3dcc7a10f71353634085b09a93012c6a44d4b847201ea6a4c04d051d290603883b31481351e11c807c9a0f10f426a849e8e571cac104413180e20ecc0988d068dfb1bf43ac878707a101be3bf86f500f101b6036801500dd35161d584dd07bd350e326845e83df086414741e783de006c0f3409780e6014c12e80969a83181433d4c4b887e17aa61cc00f01c91d3661c83bf0782312a10ec21d051d0a0614087630e991c563e987148abf15842af84f30a6534fe69f8af715d204045894d3f9a7e03f408b8b709a7f2e740858b588deb1f4c37a4d3d86d60ea269dcbff0c8a30225c3cb87165204345784b87821204845c34d398c6e1a7269bc64d0b052b96572811501fe04645774ae59a6e04840868ae49a6f2bec0848b5c8f670e341c5864d0f6534d64d489a10d5e26920b8c34102e11f361d783de8f5b1f343d64d3389b61a343734d3187ca17aa61dc2ab00c91ece3d985828b7f095428c85be8e271c4c07247a58046079238fc7a50e3d1c4e0078228831f1c4c61d818e9a5f0fcc22e4d2d817e21d2695c45d1a531e3c3bf47b18f621f4c3bf4d27823601f2385c7d30e15349606980b29a47032c206470d8f8a1c32690c09f01c933a62688ce89a3f07e41304c3b8fa21c823a8c43d0ea11c9e3ac8726813301cc04c4c39988230ec1e28c3898830eec1dc8c409a3b0eac26f83da9a370ebc68cc4d907bd345e01783a8966f136c59b4d158d2e1282689c03d01ae085c0374d0f8d1a16f2686c633058d342e1b685ea9a0f00ec04147578fa61d5a67fc2ab06b533e627183de99db0eac26f83de99d30eac1ef4ce7875e338626b83de99af1d6437e4cd380923262392c7b70e491e3e3e9878e99970ae44cf4cb989960f5a3d9c7b30e72117a65ac43d0d1a134c2504caf899e0f5a626c071189931ae0398c4d80920252520c131010528fe51f83791481312629185ba96d703f467f88e88e331edc38c4b4589962e8a59bc68d0941195e32b86630bd52bf61a88359051d2b9e25e84cb176127c634686e2926f1e1c3cb83cf07161172497c92f126e12c425e8c54926f24bc62484a9189924be25984c9097e3112476cc6f06fd23a601a810f00f121d60348067055e0362439c15f02c60a3a438c1f318b91ed63d087b490270e8c24f47fb818e102a3f5c33f19691f8e31386a70b4e1a0a3efc2a504ed1efe49787bf11d21a9447647bf8d621af449b477b8f7e209a3a8c4d508f1126e3bd8394892f01ec198c3cf030b1bf43ac878683030ce41ae417d84be08042dc413d827a20ac0be818502f60c2c198836082fb05f40c2817b09360604198c331030a05ec36984971025126e198813d074a0e743f18864866304f4415817d030a05ec36f818199f21fca0bec18502f62d1424d87ef030205f419888170fd6134c15587fa89372d140c2813d093605ec24b882b06161b4c1b0449b830a04f4657882a892f0e94250849b0939062e3e987b0830b06143a8849702f601d403983a502e612740658d07102e20240c580d90fd5125e09e882b10e2) (ReplayFast.packedGroup 6 0x26c1c082550a3216ca754c1970fa13a9e2558e029b5f0eec1dc8c3098c70e646314d178776171c1e942c180ea11341608d168fa70f0c3e947798a160ed41238c8c8e33010c37f87651b5e023a1cac567046e0ae41ca87790e321bb4072800f1cb1021e1da8249010d3a960248d2d9a5a31aa708cd55008638443b740e3886a04040714ea3823212bc2188d429cdf0f4c3d885808fa71d9437f80430fa602341ff8e6e9d4313441ed4e9f8a16164274ec3af1cc521d6033837d018621d274dc449080602941f84e998cce1642194c329045137461d78dc49503015c6e84185806a01e40c287b6943702fc24f43d589920f524f2c6131545278650d89e101562792198c33100f127960548a8093c327944f049e786d20ea24f2c9e5015e279a74bc05506f93a56155835e9d27030c2064e91877a0f4a68bcd1701e925464ac894f082a2542747c0151bb53a364ac841f12a52c3e1db8b0389960f3a580c02d03d52aae25c83ce94fb376c0324a6387861f4a50dc9e1142602b450d4a57877a0f3a502c499068a1a7a500c3b3026a0222175c40b08350ba60da839f074a00f4026803285bf0ba417582df14f90b961728a5314020b445024a5385ca0b5416d8a56949f2aac529853b149d296e1dc8a5589620f3a501c5230b76097c02a840b07010b965018a5505ca296a52ec23b047208dc581423b84762c3a52cca5914ba08d41178b0094bb08dc52cce8d14c629641688a5c9d1b3a3452d82dd14ad3a3616b82e714a93a2e0828b64817b030405e80329d130ef40474e87826619a423b47e998fa1bfc1e387e89d0b1c643c14e838a0a312a740c0431c8939fe06380329cfb14a41c04bd58c1e09e211dcbd504762f0273dc6610c1611da318c32303e218c273cc3bd0121024e02183c3012539de2588e0387720f52562c3bd07a12aee1d183990b1d2ae62fa8e028ddf1bbc3ee47bd8f961ef2558c74f0fa92aae2a3853d156127be37f8c848ec731ec681441b93de1d8c555841b082e2afa555cabb08422b123b1c4230ec6107455c4a4d949a39dc5558545156539de2a18547155929365288a530a82293273ac3f31cd539ce0a183ff091d38a671483d29ce305ac6354e6f8286127a736c10b086a038a735c11d13ea1e4c22e447d88620ee43b9437580860dd223bc477073211f2734c34104c1399e1d780829ccb12f41e74e5b8dea1bfc72d80789af310d46bc4d6f87e635ba731c38307b51e5e38e87969cc3056404a4e5f82b231aa72ec18507a535d66ba80f09cb700040464e598ace08a272bc3cf0efe395637a89f5806a047403c4631852e18c22ccc55913e916462c8839b0b31394e22480f2996700cc0fe828e8c630834659834c8c5f18bc31883a8865f0cbc3414e5182c60262727c385009e1f5a63bc0370a0231da726c0551931189e31386829c97177c2f1849508160a2c34e4e4986221f7a723c6090fbd39161de83d11c56023a721c56b0b293906316869c9c7f0eb41ec4e3d887a0ea271dc3bb0b960f423bac3670ee938e643885cb1c461eda409c11700de389a34dc813093a0d1434d4c638746164a3d0c127088611d2396cc630f421cb271bc61519920d2a71ac4d31af5371e6e3877e99af335c49b4e33822e01e206fc7350dea159c11c877300fa01ec06f8005045138c61ca873908b537ce01a8103013e01e437986f70eca1c341b98df3083602ca6fbcd6f086237da717c66509c211e41d1858e9c5b095404c4e2b8e0e1e1a714c7710ef9389e26283ce8eeb21c42b287749c4b1df41e64e238ed21e0263bc58118ee01ea710c7b71c3f061403d4e1d886a1dca0b2c1650941317e1e88c5f0efd386e26984789c330a9406c4e178ad616f270ac7070935383e3068e0e859318cc1644e078ace126c38e873b1c0d0ca6194825a9b4f0f046d3416d82da0252703ce0701c5384e02183c301191dd63b487749c231c1c6e64e0f83be09d2706c5670ee5382e626834119a538260b78c4c844b159c1124d0d81ea343407847c3809e1f0a6ffc03b1bfd381e00782249c0b191426384629c070a5430a4e0184b2321233ec28d04c105a60b4867c9ab3027c6ac4dff8256020a6fec16b189937ee3d3864e9bf3050c0c6470582a212bc3824df78e720e526facd6718f232126cbc7151b2d34b669680669be7104c1b947178ed21c5a6f8c1ff09ee06e23e1c37d0f860dfa6f7c0cb081d087610a821c9bdb0f143b8479d81fa10dc0a5848b0f361e7438a876901c600241b94deb8e221e5a6f4c16d02de0a3a6f3c3ed081937960a1809482d305a41d480f50c760b1a6f1c43d08e5378620183f09bbf03440c64ddd83a200ca6acc14b086e038a438c3c11ab11cae0f9872b10e135de21a81471aee038a6edc02303d534961f98d249bb331e40484dd7880a0fc26eac3691921374e0a884b50e0b37340c687250e09374602c828e9b9b0f1c6e64dcf813e02ca6e6c1510119372e04e80f6991715ac03a8c8a9a1b0cf46864dc98e02371e37a88e89b8b00ec0414dc38e1e1be26d2c6031b4935fe01e8d7e9b83180c13b4db9880236e26dfc16518d536f604b887318d536ee27084789b730f0428d83709b6f1bd403d4db58ade15b42f5427b8c1a09ea6d9c09f0206340a6d8c1e503d2143413b4daf86ea095428c85ba9b5b10041b94dab8462359e2b481b31acd))) (q (ReplayFast.packedGroup 6 0x181428a4f8787763e1a758c2a1051d320e01e8c829cc300fc75840219cc20082005c00b04493e2e26a843d1a293e262db855c9f0f15942d74e61802a3982787cf0f1d4d1ec63d883cc9d63090c758416386fe1f44293816302be3e1610e8c7f00d93e0e66781ea9f031b4c1324e4d8f0239da659cd8504ee182423b487380e60da472687d102c621cc65982011eff1fec1c04f7d807a035c7a74f7b866a0d727bcc54907013dde19c869e8c7718ec1654f758a560e0270dc43d1c353dce3768d709ee315942c14d638232358a281c6930c7d13be27785030a39064639381909e3710c478d4f6f836a07aa7b6c30d03d53dae06c80649ed30fdc20d467d851619f2050c0a100653d9e146828501b13d9610b8211051d3d8e05f828e9ec3159c1198d70872b10d408683949ebf17442e38bf89ebb12e45734f5b805a079267ec0fb19f9117621a810108b93b561d98ed483df084c0f74525814203da102c5250409361e21b8d871ab13d6607f839496bb040c087811d16b937760f18ddc9b4700646d1416d80a205b27abc399074616525cec11d02362e721eac3bb0b9a0f5270fce1f07a12ede25584c3176d36a61d88da89eab050c2474f538776172c1e64f518ad6343a6f6c4310ad237b25c2c43508622e1262ac4b9099e31527a7c21700c9112e226844a9c0712e47014f4d8746165a7a5c77f1d4d3d26309842c9e8f01ec1dd86fc9e8b007401881e49e8709bc0f34f418bbe17942894d8b90e6362a79fc13906293cf618b80e7063d3cee3338e409e730ec433881330ea135361e28d4c9dd718142894ee9870e3202717c68113b1384627281ac9bb33bf43be45ab871a16aa3bac3c10ee9060e08681829aef04046bb479d877e1e725cfccd5173d294e12c8dd887870f0c70842df85be294a63bc3b11c5d0a5611f8c7682ef0a540bb4d83875e33e200bcc97002d0e3e35c8eea8027004c1c74d558786355202bc0571b051c8e1da87229b3f0cdc6cf4c5d8a6e3172757c2951dd118ae01e8eae86eb0f0c1ba432d865a18aa743c4e11d0d2cde0ae8b369ab7041c6ad4ed787663b5a5eac2a517a939263048e48921717fc4854f378ad208a24efc9dd13521af44ef4e478762391a79ac4d91e193cce1c183dc9e63110c09384789e5f1dfc52bc4cb14ad3cb610d806c9e5710c42454f2987063202793c14301ed3c962d3848c8b5710c425585a10b563a9c675cceb0919238647085b89e470e0c68e44f389e6152c6324f218ba20f4278fc03b01013c760ae8449024a03c2391c249010902ce00487230e1602ca78dc4b508020efc2454e6998d639a46694f198566187a78bc3bd1cc93c5626585b29e272aac742ce851ab121d601d804f070621d2788c4eb13553c3e706877e9e1b0eb41ef4f0b88ca0ea2784c3b909560f3a555c3b91555342e1b58d0a9bf303e46fc4f078cfa05d20b4c12b08860ebc0388e67003200740b44d5981f635626e7c0fb1b9d3c1649f841d137d3c0e300861a9e031e3c0c5845d0726160277fc3bb0b8e0f4277ec36708620efc3b84cd7897a27d408e83f319ad3bee1188c5e9df30ef4713477580861dd277bc3e508113a560cd80668f6f17443db4d9f83323a5217ec2fd1b3d05de774817715713bd61da80889adb35b47334d6586d201646b24dad877e36b2779c0c301b12e7e34f87eb06720c6a5afc07516bd2d665ac8153173d194631486509a7f17dc31485790c9d2cb6081810716592b965728d3e98bb07dc2d28c5c9de317c42a28eef853a18520bec3a700e605f41314179819605e2776c6c717c938de14b85470bea1b1c71b4eeb8bde151c30a4ee98bea09b213ac60904e930e636e82ad19112cd603a807316760ae459a48cd8bfa186a45fc3430d3d22ae19d85bc802f00a400b8da513ee07aa113c8bf11560b9c46642238e6631f41138223072630e26ecc3c91bb2359a423c8470a8e2182342c66908f118ae31586849dcf0a8c30681d904f13b963018ee486bf0cdc1af4ee5854e1882771c2a70c0609d238cc3c30e313b8611884968c1f01d403881370342183c09f4e478ce21652307c3a5073a0a9409982771c8e183c2394edf86d20dac7494d039036205c0194181855a1b5c0c047a3993627dc03647078e0e1e8a049c1531a0631ec0494edd860e0d8276dc03d04de085c0f24ed980763ac276bc1351d913b5609580889da712f41e9466f8cde17aa768c44509393b3e4f981b09d9b09bc10c81e49d9300fc7644ecb898a0f4a67bc03f04860212010c159012a008467b4ec984860222763c0550fa20df40a183ff09153b1615282729abf371c1e945b381a606322d6c0550f0a16cc3dc83930b591d5e027806885e3010c4384183857215a46af40b1813e1c2c38a8757016203840c182f09d870fcc4c040e5886a0392694cd2908bd3b061d08032829b371c1eb4041808205340464ebf8c061f7a75ec0230a220dfa3b7c04310e21dbc38383c9011d1eee39d87ba9d770e0c75cc04f06fd3ade279852c990f08c46d58c871ac1395601b823100f531d601d8c7487233954380438f871e00441c880e505721c6e38d86ed0451039615c810d01c937fe1d98dfe9d6b02840ab80f09d670a8c1394eb1825e0202757c211036a07923c9c79300f93ab628685070bd53aae72e89f48b671e143be87b90eee1234244814307fe) (q (ReplayFast.packedGroup 6 0xcec1f084e3034213643d187fb18c2075401985e30bce0724339831f05be29ac6048a43147d27962f48c6084e709cc1d783ad049d1f5e0ce87d68b6f1b1c35886bd15b509ce1c182730b6e0a2c141833506820cec4f289e38706013c1be83ad07560ebc1cc8067035e006427184d901ee102c09f85e30bce09e46a545b784e621cc1d583f707063aec50583e109c6099c3d189e287fb16dc1fe42678402148c13349e394d2299421189e294170e0c4f2c1a107c109ce4398ebb04020e0c027837d141627940a1827318fe1f5e027806d034e0aa413387d7043d09ce1d583ad05060cd41a1833b147a09cc0d681a705be138c26c8c61181219e42f1861f147e29ac521c6ad0d6a298251fca5f14ea1aac53b4a0b8732282c1a0833b01e5282e4398ebb0402097a4f2c8731d7614641c1804f06fa27941f084d9141628f6141834f067633624f2c87313c9282e0bc8a3e93cb3aec1c1820104c6097c67185b705060cd419d8a43147a3e64522827305be1ad460448739d7608041c1804f06fa0eb41d583af1b7e397c635903502be102c43985e30bce0a3c63f806d043a0aa415882a31f320f843398ea9049e0b3452c83191812297450589e5207e3fdc5b849e587ee303c50b89e4941740f46bd8a0aa07f40fc4a2504f962e010c570504d847e2ee2825c3b5203516ce25a85b28e0b044c3824c7b82a635e463d8e129dd727d408e8eea9f2710c473a4d9b82060cc267ac0351b3633d47c9504989620f3c7118d549b7719946dd40e581ca1e32823c001022600246924a0184922802071c7150dfe038a822c04f06fe13cc0344fc98e021d9c3bf8fc8a0870b740bb4fc99f922b12736c09f1cd93b263338e4289ef04a476441ff83fe13dc2985041828e384a6c0c3c7080236045314a35855a17fc370861e944f06941558ef2942f0fcc5ff42e5946a28cc3578a2685bf0b9416f8a1714220b4c5094a1785c60b6450b503f820640f2060c0bf0182025281ec2df15d32c4c0838ae8a0771a944d350399f7e273a27dc56d09f540de2e98c089af7184c58a4cf1887a35ec6788cb4a06b32641a080949bb700f46ed806aa06700f40f482a31eca3524050503187621994721502f87e630a239dc3ed018e029a38ec6010c3d1c4e38e873b0e2540b601b8fa29a9719cc18b40df8dea352c00380de852b174401b823f052a0e3470f502b80aa0dfa814c14318d5409e30f855ca04b38ac7005023825e021a810c56b076238f280fc4011029407610f8064931b265c4c682dd1399406e0918dc480bf201440082d11011016e02f805b0065406645b82d11191405e1238d88932700ec391498b9316264c16e89a69cb71dfc72d877ca027050c78a41c5836600e40e24773a0261df477c45758f1e0ef42628101086a3b2c3b9857508bd405607d8f14a0271bfc63e80e29e5f3cbc474501187623752198c0350661287650e82dd142d403e4a4894705a2252a77ac2491de9039663e80e4a01b14246d44fdb82323f6a805c6eb0dce1864348828e95af2b5c23d44f589ea14ba804c60d0bd5401e0898b1a994b182c6524ed38f6a1e147695005806e204a741c5091d053d1e11f8f46a00703f45bb4f4b88fa3d2a659c2a5196504b61d8812c9b970adc0a18dcaa003133c2e683d684572c943408b1c801f003c1154fff853a08227fec11f1fb719342314e559fb63952737c2331cdd365e21b8d971b353fee47486f50efe2c3a737c5670a0217447374ff99ad209546694ff7823a3584775ceeb0df112ce1e0868109661004247407f846201fa2cec3710b3a39da7fac77f1c7539362e58e4d1b713fce03282850311070e2a181c29c9b1da47264e859d0a39da7f8c0c3081d3cde0d98f369a4310dc08282b90e3706cc2b4822f0e3634827f7c23504622f120e2c26b03893f6e37a8fda9b0f0d9c6c34fed9b8e2c0a775c7391add2b2e3408aca8e530db41cb83a10b2a3bac2c9470f8e1e1ca27f5c10316e13cf618f8f3d02713fa60af887291cb178c4724c558b960612337c0f701e20494163412d8ce204b232ec65d0cdd31162628c54898f131c6224e5d9cba01ea557c0f7027d294626b8f0c949f293c5598aaf0a7e29427a4c95712961ad44ae47d9897e3d22071c1470fb2038a7f3c7690e6d3f96027838306f92afe55f86b915793f8e2688f0c9fc31004563c4b30d022b1a7efc3a308f53f761d583dc9fb71dfc5814fd9888a12927ebc38506f93f5632985ea9fa719c41d885969fa305447094fcf9b4a187c2ff81ea9f9b0ce42de4f2f8dea3cba3abc3830ead3f2e23583f69f9332142d283749f8f03d405285ea9f8b322430f860108f53f0e3b286f2840b014c1024fc18572396400780e09f7f19fc69a86b10d6e272a7dec12102122e0a7ddc44f07513dc63238f709f7312dc1e64cd98636336418a4fb78286394a7dac7b51f413ece540840707013ec62e98ac49f5f137c1d584789f5b046c6064fab8b9e27427d4c43108b53e9e2e98fa29f4b13641f04f718b8a3dc27d1c3bd1c3d3e862b285c70b053e7e2b285c70b013e7612c87c58f8a01ea7cdc44b01ed3e6627183e09f2f0e143ab4f95872e0f7a096c443025a11e21ecc3ab09ba0f626f1c3ab09a2378a7c9c10300f13e4607e806e9e8f171c7a3487380923df401e8dbf10e53e3e0248f7d1b7928be2a28a2e9f1b) (ReplayFast.packedGroup 6 0x1aec4ad47c9873a0e9c2cb4755890e3d34250474f823a27d46e180b885c303bc18283010b2103be07782e104223b122fccd03104e107c40742e1999e0b822f6c41f10510b861528dc10bda0b845db899d054a03bc144835b034a2edc20f899685c317b415280ef05120d6c0d28b2906ba1a8c0cc875508b217e417086290ca21f6c3ea87cb0e9e09dc30687a70f92107c51d8ef114911f2615280ef05120d6c0cc89668f4f0cac6884755854a03bc144835b034a27344af85ed9b0a26f415280ef05120d6c0d28d85136a2ca415280ef05120d74351835b03322edc6c284570f4e291c545832b01ba0b8431482bb0eaa1f7413b85ed0ca11e9e5948457054a03bc144835d0d460d6c0cc8bb71b0a17bc51c87a70a8a151c13b860d15851e9e35184570bde3bbc3e487a7132a19461708650947328e4525832b01ba0b843148a650ca12ca675f80ef054a0a241ad819f034a36145948952865f169c1974b2998b6253a077c0ef1b0a2ca41b081a5033e253c6d28e8c98b7107c4ac4b29854a2bf406c44af895e12ac5cb4ae7876a163a077c2a515d203ba4b4c4b115cd03be07c8eb1066e32445db8d85054a09dc6678cb30bc628244b480ef01e6394c00c8399010631842418c0102362ca24b4c0f9196625a2504c0f918b628224b4cbd3020a2da24afc41f13b5121e1cc84a08907121c24189690902257a5c3cb871801120e2418485138534fe04a825e9a770a945744b15962a2182697c0591ee92c5642a841f10b12bce5798b15021a2caa574c1a501b107a60da81e88e8f1d1c574811d1fd52ba63a38ae8971304240908b8897ff2c5408e8c0c937f2ffc08e8b1092c30e6c7ef4487939e26fc243896099eb301481b8bfc99b3142c2b04a2d945634ec6024a2b8c92191c61442e585ca28ac35f86a7145928ae51b86c5145514be6b2852e99230ce475844fd89fa33646484747823604143a34cd98a8a15044404c91910624a42a1891a98b7116422b89b4981f0ccc1634bb7854a0ccc13b85df058d2836504895308a6253a504c95b137a11544e645c797c6171c5ec4a07941228342298a06975310dc67a4ba782a212bc2188d8096e300dc24b4b5982a210c41de84c50e021dfc3cd80911e4a3b2a5a8c1430e4e4052059c1511ba602cc2d94a759be6366a438c04310e2172c53a4b3b91c239022bac61b192e17f42c7408d877a051c6bb808d00221c0437f877d0ae92bfe7098a6309060f3a56dc1d304e92b162f885410c291a6631a8698956f01cc648440f8fa20254028840e956b0ab47e245f58bea2ae46fd87c88a0b14146da865f0a121642282c5930b2a14242828fd4955b14046134aa38e2a1cd47e04a9d84b223b254cca9d174d2a1e54382d115312a862f485e5089d13e601881b90bd2179427c8fba953b2a745d44a9f96b22cea54ec50117212a6e2a78cde9527166c633437b8ff600cc1bd80cd081d1dce1de8772952305840b38f64951f16f42dc82010a6129de19b835c94eb388c56247198fa60e8c38c4a6b82a216ca3b0c6c105ae0d2c3b08d3e94d318a43278a6595620aea13ac2a304e929861a58cc9157124ce4998afe94bf2aac7158dcc94bb0ec46dd42058426081252cc17b1eb929562628bb6948b0d9c6d344fb8a0e13ea521c3ab1d4128fe0b38f8a871f0a741c740c7818e379a2d6c3c50b5902c608880b0947b18d41d44a27875e0f72505c4bd1a5d27be1dc877d14a91dc61de9048801b0f1c37f8771001a37324f5c5c71f0d038e3bf80e30ef927a6282900c89f706dc29484fa87bb0e1c1ee49e391c2097a4efc5b911c234e24bfc2391f3925e61c38f9890e70a2c12f43bf98d6012474a439192f625fc2bc897884cf2f845ef85cf17c908ae1c884d9094e0eb41d583af04562c846148f93185d08ae1d58bdb10e60e4426c84e3094e099c1d7839b07e608ac5ee837784723fda115cb25163a191421883bf0802116c3c687650eee3cac24481430cfe08ac6358b23209e0ddc2dc487384ce2f5a1c8c26717ae0e444ef83ab13c6397c6358bdb07ee050c6df83f3023a27a4439904d1ac23fdc3798b7918fa39b2439c0491efa21ca4f4c195129d278e5a1825513de0eac5ed86f30722351c4ef439187560eb46148267182a277c1c88b511b7e397c6358c2f16fa050c25483bf0802365a1c8cc2904aa0e4464249df875e2c12476c2f10b5f355c2d7487384e600f46b581f91b16097a2d7c5c30a3615941e085ae8faf0fcc5ed47a396ca2f740a98b4280473db40f4401b8046006c03443fda06a098218dc3f3163509ce19a8341035d099e1c183e104e621cc75d82010706013c1be83ad0756138c26c831b00ce00f413381a3066a1f5a133cebb0706013c1be84e309b20ff41d783ab075a0804139831b00ce00f443988ed04ce0d943d189eb13c6282c4f483f713bd27a61fb8541153e108c4f44a0b87ee2acc5568aa30af640ba4f5c9eb156e2acc35a8a9093d727ac35886c7156927ae54986ad151d278e5e68b33047e316a4efcaa1084627aa476c04f0706019c01e8273045a0a2c14183410676278c0d3431b845a035c0d08a2718fe31841a1833b0bc6179c30f8673063609dc16f8c090b6f277c4768a9b0b6e40ea476c6ad0d6a1a9c54e42738706013c1be83ad07560e5c1ce8273190600f4689806700d2035447683350686)))) (q (q (ReplayFast.packedGroup 6 0x1b044984df38d8e24426f3cbe51ba720a435c882c9b9b03d45744dc39b861ae436088630346239a6e1c8671262068c36388ea8e531ca43168eac94df0e841cb8a6e884b337c410441986d60da4414842508321fb474988149b8300c400e8025005e340a6ddc267104936ce66e858e9b4f14ec29e888290ff151c43f4d9b83f614ca6c5c8210b4620c26c0c50b0495230645782dd118135ee444888d05b222ba444c2d305a222226bbc8e7106e107446a4d57872e00740414d55872e007404283070105038e26280e29a97200c16888069a8f14d41c4880c91f704bc733483991fa240438bc36b06d2109420c88391d2623ea2f6c5ed1a0507766d987171aa907360e681dd006534061438d009a83013c7eb4a1d84b239e250cca1d05a20b9c50c4d3b80ea110c8084d37886a041c5054d2b87ee0fc2688c3ad19f133c60528eac99a30a1413b862a8a4b055c2924ccb87723ee257dc5d517c9028657d811101412ede2d08cb70b712e762238eac91ef0a2429888e091e714446c781ea903b2074479854111ed080e02782030a610d7e682835e96270abc5db46cf8c5a17f436786748413082413f834c95f72e74050811f15f52bde319867a914b229c35e88a480db085c01e806d00360a940f240a18142043c0898b1281432e7457b404b80ea012c05047ab85560cd43d5828f01861292664c33506c50b262c48d4081cf039c19e82c899830c3c56d4cb383a63aca656c2a906b932460cf8cfe991b0aa41ad4c798a8207040bb4c7785420c041ad4ac585360d346648ac498b710f423c46fd8dfa01f2628ca810701311e300899896b3040c57c80fb15d51c1e150830106b916862dc82010b7907fe0ff853106da00ca2cfc431077a13145ac847d0b42167c04887070919038e1de80e307a52fd62b585b8955b30a45568bc897e3334c0fc8e6897db0e641ed4bd595862ada5dbc1f90f552ece122859097330ef472e468589c21a125aecb5d14b92e2e3008ece939b27344e586bd13412da61ab8d3296bb3a0c63b410382062d92596c2311c4116be2d78db896530e1c1ed4b0b870e38fa577c2391f452ba6081811d16ed2b0e21f83a513d12ac625e8f52951710f42698cf108e529ce15082a903d529be38f85948b03159c119858094db0e5c00e808494cb181c1fa47538ca6197c685471f8cb619b468542bb83e23ffa0aac32b0576055438f8752949715ac1d685749493112407847c584b208cc6fa42258aca0ef411c82590f8a001400080ef0449291e027838500d528ee2018380947311141d44a3780e200ec1bd4a29a06a05d2512c3ad191914ae02c852b06fd287e69583cc941b00f410d8f9689170edc20084b1091502f605e80d89413159c11b8d36940f196c2f549c38ad6139c68784ec8e930c943a4826c88db11b4785499f8d9e39024ccc2ad0c391b8615686e10e3903261a080c88f570d047b1426d8bf60b9c13646038c023c6217fc3011d890a9e30187aa84f3180c1538278819b033473f42c985fe0b223c1c69919aa16522d4c135010d16762008393071a12c42ce879f0912167c2d48e771c460dc22cec401071a1dac3c1859c842b0854026804b1f0908560338069042a31fa4c8c46907e9126e2b483c109351f7612c803704621f123eac53b104917e61168d6688ab098404c43918d0210044e14305875e33da179c2d102ed06663268cca81df31e4744406193220b444cf405d9a7601840778303060a0a9470c834f195a3b9c0f1819905e601744cc42f388ee18341fc836b087e0fa423c839d1bb906661fb82a501de0bcc1818e1903320d3c0308cad03a2078c1c88d3b06ae0c0476c85f9140e0c145f287dd161611543ea8a0888ab040c5b48e5301e634e422a4a09943e289420a8a28940f3b7c6a480330ff6394c39d49999a9201a22fcc027003e0fdc2fc44af973612bc5cc499784722c124bec36d0742258a3eac7d5146e1afc51949738c7e342a4b3c38706c9258e1cb85950a29257e0a18098901f203c58d461f8c3e401c57c42e196ba0b8457780fb15f51e9e31b8c8e8e9f2bac0838b1a80c303bc180806117aa0a940f4895f01b107a601e81e88ca300fc040445782263342030c2a500c20362170c113198101860778303060a06943ee80ef05c2115c4b3806116163984328406181de0184180897285c3259c17080ef1c32069418183050fba2fc2328c2331779187e08e810f1745120e01a874e88af34ec22b4459866e0cd404c4457872203bc180897d01de0c0c18287dd072201844b382e101de0c0c18289ab129a26bc22b8199090615fc22c89d28907259c170810f1765115e18182f3059e120c2bf845701e6394c1cc8c51021e0f6c5d98c4706ae12dc5fa445780ee115a241c9d31332258c35d85ef0c521e9c558865088af2cb45c5445589062fb21c8c60301de0a944cb861e80c30184077830106060c14152839115d211521c8c06112ce0b840778301060a0e445f840619a76115c4b382e101de0c04181806101022fc411c8b0a88b3107c4db445781de0c0c18287dc88ab281c22b845514e5115e22c845714d9265e1ab80d888ab1154537497d92ee25f420f8974932b0e9c76049679a7603bc181830508ee2f54180803d12ce07a610881e892cf03bc70c895f869e31fa407d00317451f765048a0c8fb7041c0818b308fab) (q (ReplayFast.packedGroup 6 0x941b4830b06c60a2419a8339066e16f404d887f0a66228c45488a10b462f8a185c3610a12083c5f28031003a0ab4766830b1aaa1c7a185c397003a0c2c04489330e0d1c7e4998899112e1ae444a470786da0dac185865d0c3e21222bfc7f1100602a43f64509841e36ea27ec9190afe24aa1e0cae90e9d0ac630383f884fb067c0324275916e20f405688fe81bb03745b7420f87420e5c27e82750b1d082e107827d041509d627e82b104ea081c5f283a1072e0db4018801d005634f438f83c111ba238c2848bb903d632f43168da5113d14260dd81bf1cfe22ba1e0c71f17a60e5c1b683a1005634f427e83c106ba0ce41998508878300c400e82a114e60f045dc450997a60e841cf8025005e0d747bd83370b7a026c07b8dc289fb13f45ef8be50a162ee4284871f0b12223c5e9450997ca0ac427e8bdf068e142447a88f1146a379a284c4fd17be0dac2848be507420e7c1cb836d005e154c2ca8de7125224ac352892d067232ac38388c9116e0b745e98249060e2c1442f80f502050d1e46885531bf50ac627e8be5068e0ac45ef8835109521de2a988f890970ac442548359bf6154c47c86c111e91d2e7108dfa856313f45ef8be50e960ac43048d0b0c5a0d1c73342b18e3e0e841cb836d00560ac469e83f7142e2042158c275040e0ac41d0839706da00ac5dc8d3d07832f6c1fb83c08e9709d410383a1072e0db41b5802b0bfa3694158871f1a7a0fd45e98bdb17720f061f9826b11610ac6018801d0a1607aa13ac88304ea17f41d0839706da0dac0158c891b4a243c15888351a7a21dc1fa887a84eb22cc44182750e962f941d0839706da0dac1b488cb078231a41a185930aba156c7208cc111be1b24363890d092a241c20a8887910e23fa46fc36b125222e4365891111be221c48048df815a018c41f43c197ca22cc1e08e66919722cc1e08be51cce220c3a5836b1ced22ce1e0887911062f9447188b3118e3862459c3c1110621e4471827517ca0d0c72088b3118e239a459c36b0d8a236c24a88d5082a234c443c6071321220e1e0874b17ca22cc1e0891717c909d61e08be504ea21e444188850d822202441cbe5078209d443c88830bfa220435a8ea9110d220e43c88830d8e220244fce1911c509d61e0874b17ca09d4465871f113a227a465c2750e3e232a132c34504c9232e1e0874b17ca00946d9889d10fe026c46588df12621b243588913140a24e246fcbe511be1af43558a051269232e5f288eb11ce1a9435d88ef140a236a13ac3c10e962f9413a88b39bf622761d083970aaa163a43fcbe304b22d0a13acbe50e960f0443f8923072e09d44f686331946342c80d85fd1c322f4c6d388e284eb21fc5f2874b0782248c44e827517ca2f4c4058da7177222cc365901891670e5c00e8083032e22ca463c2b1191122765e9802f073e03dc1d0880b11962d942a782b90b76231c44e88c90b4a2f8a465cb650572232c36388c89247092c4528cc719be223444b82750d62226c4f6888b1af62f4a43fc74b10fe142c1d083970b1e27b45f286331a1617f4491487f8e960f0443f850b07420e5c2c98adb1ae5370e5a18be316ca096415c889c9b4f0d245c94d7390163326403880318730b445e9487f8a16212e1d083970b1d0f063a583a1073e0e5c1b587f9055230e41e0835d06720ccc6d343c19872337c1228bb9005e1d2c3fc8c3919be0bd41cf830701ea08b41b48bd716ca06cc6648db317c60f0443f8b4287830f042b4804304b235cc44e80dd10953326154833503f2332412f8dbd1a3d36ce1d083970b76152c2c74da78c7e36ca66fc3a1072e165261cc7f9055230e438f835c998f0e841cb85550b2530e619c8c3914df2f94491c82510521ab441848b384d622ca48bc88110f21b0444248df8d7a1b0c488487b815a21ea43fc02519311d2e27e8bde8e530a143a5457586da0da446f8cdf10f114f624a840889fb14d41d083970aea2f9441285350a7a0db41b4887f1bf6386438f8cc711ee337c27e872911b923de4918541122d21fe29a8be5104a17245f188f70baa2f6429e836d06d229bc14282a90a6221fc49148f787420db41b488f694df2f941cf801d005e0d8c1ae88fb0e3e29bc5828e6d05ea0c1c6e184df1b9914f675f853d1d6214d475f853d0a7e14641d08da70a763a84473891b11c216ec154835d03f229bc0eb821e9b4f2f9475f853d0c2624a229fcda70a7e24a229ec5351d263acc15688e30a7a21e275fc53507420e5c2ba87291d6314e429b89288e530d1c5f28eb10e513ace1588e928e5314d41b589291bf6246c70c85890e513ac63098be49d5318b4685426d852609b2452cfef1609227e452889e9d430da45f1851b17ad3a562ff85128a7f14fc4404e9387420e5c658861d0bfe163a663c3a1072e0db40158d3d0c5a331a746c231205939fe5f28cbd1dc638fe3168e18911f08bc71f8553111d38fe1d0839706d6164c71f8e778c5a33726fdcdfb125624a435e88e29cdb39b448889130d722432431c86710be1ae44314e6d9cda24ac36289309cdb1afc35d892891e323c447c86bf11e939a63168e679c3224b435889289cbb22cc35b88bc9c7f226c44a86ad112d386670c86b50d8e24d2711ce230d6a1b0449c4e23925a1aac4954e218aa623d270cc8ef0d5a239a6fdcdf511d61ae44734df58d8e) (ReplayFast.packedGroup 6 0x23521f1c607068f0dac1fa40dd81360374457834707ee234c2118415106e3b7c46a434797ca026c011834711de1abc46d846905610d1e3168d0b0c0e0ac605788d281bb2f941b586b10562008c07c820f072e007406e8679015a0d1c041861e868f008c07c839f005e0d1c07a8f1d0fd50d1e07c8397003a0b5604183c081bb008c07c839f072e11d41f180f9073e00bc0568c7101e231b41a380dd115a02bc46140dd85aa03721a3c86b015e21ba056c905015e22f2055c02301362f94473846b068e11a448080ad17ca008c04d88e708d611a448084ff015620fa27fc60906da0dac32e87de85f3182431982f90ce90d1e1b58a65041e19e401180f907420e5c00e84ff05820d1c1878089078113fe480820f004619cc30480ac868f2404056c0af1171008e01182a1015a1fc404d8be5068e37ec36386c908de24321a3c023054202b43f88be5068e11bc235c5c512210d1e011809b1bf62f92011c023054202b43f8820f17ca0d1c23786cf0aea1b2c35a8914868f11ac1a382a10136083c5f2836d006200746d281eb0d7e17fc36086b688d72f94150820709fe14f2011c64305422f943f8846b068e1afc360809b041e0db4018801d004617fc35bc74b0a1d190e1508be508d614f61a386bf0d8214f21a3c34704f20d1c15080ad0fe2083c5f288290d7a20b45f2846f0622182466283de868f026c5f283471bf60d1c15080ad0fe22f9423785c51be624322e2c6cb0d9224a21efc3df122a1ac448843df8d921adc49a434787be0d1c27fc7f1015a11bc1508be5118e13fa2bac92d0d6e243227fc8810d9621f2235c0ad07c70db41b5865c868f0f7c3f880ad08de0d1c150820f17ca17f41b6836b0cba342c36786331cba06fc5e282d1118a1adc46743df868e0f7c45d88f907c633cc44243e385420a4c1078be5037e2f3c1f18bcd0a9a24ac49285c50e550f8e5f285cf12550f7e1a382a1015a1fc41078be507be17dc36186c11c4622dc4868515037e11ac4838bcf04da23fc1f186430e7e1d14378873109fe082a1efc2a117ca1b0438e4347854202b43f8820f17ca0d1c1b6846f07be3e3448486c912350f7e1ef89090d9624621a3c2a117ca0d1c48e86c112310d1e5f2820f06ca026c15083df1bea1d2a150c09b101502b63f8809b041e2f94018801d015a0d1c475867906220c4c15081e503da181448586731c7e238a150c09b068e23ac107867906260a8444643478136083c5f283470dc20d9446e8aad0c8a30d447185370a8615d2370cbe5041e0d1c3708a2d013621241ef88dd109e21e40df81bd0e9d213e2ac88d090932f943208833813637ea3a7c88d061a22ba1a3cbe50c82026c6fd86411b4a026c471820f04ce2f94018801d068e23442ac81ea815b2f9405686c110491c7629e88808dc32f3c3228bc88a7b33cc47a451586d60da429e40ad8fe2026c1078be500620074056882d0cf20c44189851503da181473486728a2b083c33c83130a2a1aa649987fc8a2b083c33c831314d90c2e3068514838308cc5dc40ad8fe2070418586bf015a0c3477140ad8d7e1aa445d820f07be247444281bf179202b430183f3120502b61b580ad0c020fd2056c841015a240a1efc36d07bd1afe107836d0d7e17fc43b850e8d7f00c400e8da503d61aa667988f886170704107889906161aa448e892b0af62f82354c031003a242c6d281e487bf17fc28a430b8382226410782a083831fc41078be50cf2070435a8311062600c400e85fd05de07b444a82a1872e0074042893283831fc4107867906220c4c018801d0bfa0bbc0f686730c5a226c45e82a1123e15ec0e042ef86da143c28a85551e890a862fe820f0ce618b449642758c020fe204dcbe5073e0e5c04d827503460bbc19c82a10616135455a8e4110c50c2e150809b04ea068c35f820f17ca19e4516886685431afc04d8275033a068c017839f01e20bbc4128339072e00740418be506ba0a8418583c109aa3902177c09b04ea068c1cb86bf041e0e7c1778679156a29ba177c09b04ea068c017839f033a03c41cb801d01061afc1078be505de28b43a3886685df068c1cb839f08f61b846e98929125a1a94495427597ca0bbc424871d0e9e0f7c13a890d125a11c4354892a8e9f212438e86bf041e2f9433c8a2d1256244c359893884eb026c1778849033e1afc153827507bf21241cb83df041e2f94419874e9093026c177819f0d7e083c5f28e6d0cf211c4424884f122220ec21188fc909f1b144144849921a24a420f88fe8e3b1afc10786cf055a0e5c5f2839f0e3a11cc516882c85df1afc107839f072e0dac1778679056211d2419c6bf10920ab41ae42ef8d7e083c5f2839f072e00747368479055a0a9c04183df05de1d3c424835c85df217c49588b705de26fa35fc09b17ca0e7c017882510ae0c0418382f5061203d46aa830b873e0e5c35f81a5061611ec3708dd286171afc1e08863109e0c2c41946bf873e0e5c23c83c110ce1afc42d485794da083c3fe884b932e2f82424c3a1106b0cd47e6474f8e9e174c2e28c208e9f307c2e68c36838307045e7471f8af2224a185c6e1015a215a04dcbe5073e00bc1b0830b1dba0bd418480f501360d8c156850910c51c1e41e80a9116d14265c980fb16c9026e1d08025066a0ce419b85bd013621fc45188a90d4e229a185c3a106da))) (q (ReplayFast.packedGroup 6 0x75c14b409b813602242b9882d0152094c0f940a9813602242b98397003a0934042409b8152026c0fc82a9043e0cd400e802501ba155c106806681bb20b414b80888153022441680a903f60a5a054c29d00461bac06e809b0dca0d0c05481f9004a0c640cb8d3e81bb0374143829d01520c5c04d80230dca0d0c37580890ae607e4012825f012a1264180429d905a02242b982ff03e707cc41240dd8136008c372834303f2087c06e828e83e715f43fe40dd8046026c372834303f2097c4168089003a009404a8d2d01820a742ab81f301b902a604480a919660c342b981d3072e007417a427f86da0c2a054c3a106da09fc0ec860d12c502261d0839717c2163c2ca808901520a8c70740a9872e0e845f0882d004602a42c781fb0dca02244f682ed17a6022604d882d004602a41d0839717c2163c0fd86e506861bac2ca829f03f2009469f8d1f053a1a1c044830f041a15fa187c36d06d64022044c49906d602241878cdd043d0c3e18683df032e0b3c01186a3050e0abc0ba80db1aee201c1908a6886030bfc1278319025204bc0ba42ff872e007417d82f58106093a176c3e1118102a604d81f9053e0aa410f8535105a008c35183a1072e007401280a90b1e165444e85571052019c17f880305da0b3c17a85f50c52201a176c335003a0094033838f049502a60fc82a9043e0cd41cb801d004a0bb40418d55071e03e41ad80670152156420c42ed849e1aa214fc82d00461a8c1b6836903760a7c0fd81d703b2209441487fd10060bb40bb85350a76109214fc3a1072e163c5f0420d83f200945898d3e81bb24a406e89068417082c1068928852f207c2bc8824841b082c49085391231082e47b85370a76246a082c5c717c1026e1d081050b7a05fc41688310ffe209441080230d4e1f8c3f287ad0f96317440f81fb0dca1b8c41485ef0a76185455c829f10061fb40ec860d034a25f404d8c7683f7155414b4105820a0ce4011869104161b5441681fb1015082e082836d06d60ce4011868b0bd61a3c416830f0ffd041601181050db21b5c180417f86da0da46cd4105905a008c1d08031003a0094017880b0ffe2094106817f03f6041436a85bb10423e5468185a517d612e45fb41fb8ffe209419180230d460e841b68369105217bc14d834d0b7607ec29885350aa2152c30a87bd04150d3614d85ef00461a8c19f880705ae1d841a5881f0ebe13cc3e588210a7618520bfc80b00460db41b5868d0d1217ac18786d50932125441487f5102a05fc3f88fcb082a2042106c82d00460834204880c861f2094011839f072e00c400e8025005e1bac68181050c02208423988110b4a114c5f9420d8ffe202c41283230046009464c83a1073e0e5c018801d005e1044106834d0dd6340c08285bb10420cfc2d2880717d62fdc16b84ab17a60c3c5f9434d80461a8c1b486d5105217bc14d834d0ebe1f2c6a3861488230da459e8b95173610447ca8515203d10465cd8b9706d21dc45ca44098822009401783690712102410e806309321254067441189ae3e52204c3691f2a1bac2ac8388877f20e41df8423084224421dfc83b077e20fa1fac36b06d2032c20843df8bf617bc45c438f872e00740418d5519210c06018801d004a00bc17bc4191a050a761b583691a450a5e1d0839706da0f7c2ff81d70b2a143a13fc27f11321c7c44a427f89fa15f42bd891c841b138c7ca420b8a6a209401186a306da0da440f855b0af214cc2cd85d683e715e440f41f1905220941c785470f8e342410680230d460db41b4827f03e207cc14e87ff104220c4633859b0c4d06f641285350ff2007401280690aa6153440f88210bee15e410581bd037e1ff4401829703763b8a14bc30105ee202c403829706421d82105c72d04150a761b6836903e207cc3ff8c691041083614e820c87c30b9c16b88ac841b0834661838e87bf0db474a43c187461a6a160c2c11d49026e19c809a85df17fc17743bf883e1c5a187c1330d090be61b58a388577151c15d42d586ce126a160c3bf07c1081612e820485630ce47c042a1850e3eca13ac1131a49083e01b8f46820b0db41b48a9a81bb107441e40ad82a62d6a055c1f70ffd02a66e081a30fe1026e1d0839f066625ca044c2fb13d9008e01180f90112026c05580dd04ea02a41fb80ac81532f9406e82a1004602ac35588bb020a02a442041058112037405588bb0046180c18740dd81ba02242fe802301f20e7c1cb836d003a0dac01780831a16197431980f502062c440828aea81bb02242fe802301f2083c1d08397003a19e433982c105a9026e055809b05f2037445788eb0112008c07c820f17ca0db41b58275145a0c64655860105610be604485fd1d510376044802301f20e7c1cb80dd0c0611ec17c80230156022406e860311760c3e057890281bb02ac01180dd004602ac5f286c10e0d09d61cf839706d609d423d42f997ca083c65440dd908202a445d40ab9b4a02265f28833004603e41078be5073e00bc05580dd0c120be407a8ea901121ac41ef830f078213fc234884308462412187c0f91aad02263048ea9004603e404d820f17ca0e5c00e88ef0d5e236c1fa8089061e19e43ef8469106e108c46943f581362f943048ea911de1abc46d802f004603e41cf820f05f203d41b5836907822d6427f846909aa20dc4698409082e) (q (ReplayFast.packedGroup 6 0xc9e00e862e864b007471e41db803a076a191c01d0751075600e81d48067007401943218d2a18fa187c68d09cd0c3652a8bb4861708c46b84301848a3a7a17fc0a31d590bf61178d66853300741d88ab715860a620e2c5d118e5070e0e181c485ef1ccc3b28d710b7e0dd217ac7631b310bbe2e882e282ab38047158efe8177159c1db8367079e1dfc3be87351c1a11f437f8765045210cc7098a6301760552176c77f0f1e34da171ced314110b6e00e8dff1c16012401d8c4d012e01c4650902102ea0a1c060825120390b5600e8c4d076a2adc0748dc4859718f416542d3886212ac22f401380260e52168c25512bd0b261f78eac85771c340014251803a15ac1da8ab700e240841288ac30a3e2b9c6c98b3b17e90a8e2b4843505721c4c16a40ef845e03ba14ec3390da6390214dc43d1c690a661258c62852f06cc119856706523d8213fc1211a85094600e856b00e60ec45ea8da0847b19342c187b30f6103be12c80ef1acd08ee3298d94843b1754657420d87d60fb46ea852e8417182c6984209886a2daa0ffc4e7139102e63cb8cfc816b3aac1c58e6a800702e400180b480df01bc80041fb85ba0b6c4ad41f9803a34e451e869c83e727442a289d483e30d9c2188d4e837f03f43509040837b0d5c375417f9772045611e8bd281cf0454120807c81bb21fc64240ab90fe27aa054c1510b3d02260fc85ba810b10c41dc8f0e8063097c2dd402f8bf609b4377864e805704a477a4025924e16f2011c21d0ac10076011801d01120db41b586a30db61b4410680250a3200ac14d802f0c12021441288311b160c9c018834b0ea617ac31286330d06201c3f282d30f961ff40f880e6810b14641b685350a7e082c0ec851280631d6c684875f0f960834193802b05360094044801d0d4618542ec85f30d06168c0fd402f803a0224368883100560094351802f100600c43f287cb0faa2ae2018c20d064e00ac14d80250a32007404486d10d4620946c588070a761a0c55c8a610bb61f1c17187a90ffa147417e80aa805f0834193802b004a146400e80890db61a8c401829b06da0b443ac8a610ebe14d410587430c0a144c0dd8eae8057007404486db1051009600e80890db620a4412802b004a20840178031041a007404486d10d460db41b5883110061fe41938ab91c6e1f3c1718d4b0e621ff431982fd0bd61ffc30280dd057500c6017820d003a022436886a307420db41b5817f0a9616f432b80311006207c3fe82e318f100c6106808905fa3322017c01d01121b44106860906da0dac2f58633053a18943518369005e1f1c6848831065e1a0c54987fe805f0224304836d06d617ac32a820d05361a8c30a85f3193e2042012c01d01121b44012402b803a02243688535004b00ac410401d80620074012802f1a0606fc5f28089010a19543308d0a813718b42fe8d8c810b026c018802f003a00946818397010a020c04480a91006392466080648153022400e8397010a020c18984190bfa02a4405808906da0dac5e985eb05a218cc40340e783e6207a04dc0a9101606f4044823b06262f4c04481bd047609fc5f2825102f6026c3a980890626201c412863301ce2bdc16487f50bfa207c1928ac51051026e13f8be501120b440ff8753011206f411d83130cf618b4412827f011206f411d831304a606ec168825102f600c400e8025005e340c418809b10060cb47248cc103e61f943f387ed0ff2207c3978cbb0532150c104423b84fe2f94044836d06d6195c3a9823b0c122bdc14b429f85722d9a11dc36b04fe2f94044836d0cae2f4c3a9825102f606f4018801d11120a7c2fe82ef15ee07b411d888a853f0dac0548be501120db432b8bd311121d4c018801d0dd23aa430281ed053e08ec44a889305460c94562423b85c608ec45b857b11690a8e44580e710d10a7e45c82e3112d0a761938321119d0946128827f837e206a128c08906da0dac5f2865704fe02241b6836b04a218cc2f5425184a2083414bcbd30ffa0b4c403425197ca02243a9825084ff02242fe827f1052206c5f280a90d92202a13fc089037a198c0a041ff8112182440141bd811206f40ff86070bfa0efa0ffc27f015206f40d880890fe20db41b5865703fd09fe40d81bf17c90836054880a83e317c429c8614837f02a440586cb104906f60448031003a00940178d031dbe0f8c40a8413102102a60448ccf03e2022405488110c0e06fc3f8801d006200940178803068e11a468181bd041a0ccc40382db17a508360f88089015220443038be506ba0ab475488290d5e20c20f8c1f1011202a44088607037e1fc41cb801d01060db41b5820d0bd6197464f41bd811200740188025005e06f2106c36d06d60d840ffc5eb073e00bc319865501ea2b920fdc36b110d06fe04480a906d62044303847107f500ae1b68369005614b2054c023011200c400e8025005e1b7c36e85ec813702a404d41bd8dbe1b7417b40a988fe12041fa8814811306fc0548ee5011206f441641f383be09fa0f8c357004502a605481bf81121fe40f8882c8153022405485ff003a009403480650aa627ca054c089006200740f583a1072e163c0df80a9178106fe04480dd8ff2200c0df881e81530a5c416409b890a1fd2015c3a1003a00ac012802f06d216840ff85b8811320b4044809b015202240f9882c8153) (ReplayFast.packedGroup 6 0x3be00183b7030607045dc8bdf006e0a045ed80ef17c24134111849717ba132c151cdbf17250a065dc8269806e0ea20e0c1c11685088e1db839e83830704001818304d22ee45f08771006e15ac5ee8223072d09a60c1904d0ee22ee45ee8037072d096e7f68b9284673fec5c94223845a391c45241c197b6335c0c1c003160905263388e42811b110c6ba4003800637fc04640b187aa2f92001cbdb0006060c0584003816201dc0a48003083215cc0e08b43082210c421241f58486107a0e0c7b70efa1d942e883b701163a041ba82550a3221fc17785bb17a60e6c27b41498162398420c80210246406c1cd8b43076e010c0a4825510fe15cc5e9864d023e159c4ad82a30cf2343c5ee41498796023c72286ff0ba61df45f28f090292171a052c0a501ed037621884ab1a523a9a058c0b117b502ee1fb83f3129d02c6058808d076e02ec5dc80dd1726389c3bf8b4303822f8421282d5086229145f141c1876e131473740dd80422d0a05dc08d00ee000c0108b43016301dc05d8b93000602c45ed83b71c4e1df437f80431c72022c06e804314be02345f083b5069a2f720aacbc1069a2efa058c0770176000c5c987b70ba21dfc0c5815501622f220aac4c5076e05167378bb881b714041f98f008177051405d815517c502ee0a28bdb177215cc046812302f6036c0e081b31e3e093416780bb098612ac5f28149966e2f720a2c145076a2f820a2d01b011902c62808580811b2d9421983b306922f4c22b808d1e2603ec1f0817b076e0d9c11985671eb208dc15c843b087202c40a28eff0efe1df455182d10445051605e8bf681630ae411b80fb168e3bfc3bf877d03161cd455182231f423e7c1148149028a07d432584f1000a17740588269050108ce5e98457011a0f841db859b16060ae411b856701f61dfc3be87351546088c1148149028a07d4002825b04d202c20e2c567046607121f0c3e108ad02365f08ca108ae00ec2198a0117a603fc046817b076601c404f8bb9007209ac2368b431b120b6c1168be3057202c47fa446da0820bd43818bdd0ed20d1c1788be2811b115c0bd80770306023222bcb93026210ce20c8bda885b028c7b24411876e0d9c2088be088330edc1768b64882704bc77a42ed85da3992208ce0d0efe1eda041c03b076a1c8c09d808285eb010c17a43a1868e2f72151cdd91e110a66223832284a304341514003811a000c1288b04850b1f5c4da425197b62e4c12882851e2e1df437f8e1302860edc1b3877f1c1a10bc3b287850f321e3c2b38419098a298c1ff8bdd094a044c33f868d17ca174c3228e05082a1b32142cbdb17260edc713877f04a20d9c2b38e1d08fa10cc5b24251850a1de45f04177888e15c41914003811a05dc1288b9300062d0c0aa8c2a84a302340bb8183172609445708413164509465c98b2f08222b8a0c1cca117c105de046817703062c120ffc2451d31000e0dd83f30005060e5ed8b9307961314650810503fd05de0468b051726060c0bb83b70796171c76587870e4e37f422b9013189905de0c18b930796171c65c8dfd189a1e1c5a88b768007132c1db83cf0efe1e3c7ed87810f12044c0698e05000605dc2164183850a2e4c26583b703060ed412883cf0f0e37f462680490e4e2df40a18d7f0202377a0c1c3b7194230dc6148dfd1c4e33dc5be877d03063012142cca1186909461da8c2881df0ec42b5836b05323a0c1d0408d960a02340778285172609441e18bdc84a32f7c210825116850a161d98071068e0a12235c56b1b2103be04680ef0ae610821f0c46b14ad0a161f08d8881df2f84046828517c6010c5dc803b140203ba235ce2b2081108621083b307c309341a4c1351b890a165a18dff017a0f820fecbe506922f4a05ec03b00e238240248cd304c2347c14281fd017a0192210c3b31b110f866268cd31c163c1a1e8c6ab13b10e5622c8c8c85ef012c147408d87c22c145f08b9317b610845dc808d072a0f4417b44538c9a1314765877f0f1e062c6b14395825207040d9856708322f7478b82b78efe1df439a86ff1cb2384c15b8fb685ef10841e587c50466159c6038419180211241ca82f719e90e562b3841918021f146038233072902365c98421008602345b24421977210845a18431076e0d9c0e081b30ace3fe2210c42108672d0c212cdfd17b910865a183b706ce01245b28101086a02540a18cd304aa070470343d182260f4220fc1291e3d0f461358002872b0edc1e5839507a10bde3468f1705ee1df220cc3b706ce10c470a8fd0800713141f980d3126e1c4400143958efa0e5417b4413876e40947134411a04a2c3a1f0cbdb07c22c12204c4330be90f861f08b9287f709ac1f983fa87c300ec26283b71c4e1dfc3c78bb908122f4c77a87d702520f82204c77f0e1604643eb826b07f7034c00143f5991e0c8a1f1c77316c903be0778bd281bb03745a943e188ba2d921efc72302750efe1de8c5e875312f477043a18ce2163a1cfc4b1092d0e5e1db807b092e1bcc2538718872b1a3427687d2871f0c9c22741cd897a2dc200ec01d0399012e00e804a80b7007402d437b803a11b2062c01d0189032600e80c8819b007406640bd803a02f21b6c01d146d0dae00e8ab686d300741bd434d803a322a1a5c01d20650d1e00e9020865f00744f4432d803a3772194c01d1b51))))) (q (q (q (ReplayFast.packedGroup 6 0x34ba134c3451c8108762258dd482d70ee467583ce827b0ffc24440ff8092025c139819080ff2f645dc80ff00fe0b6c09e407f960a01fc07f836f02d6393c5ef803700e609a41a38bdb1c661bd43bf821d17ca0a647a8426997ba2d947c88a5a832328a404a407f81fe0a8c0b580ff009202540a1807e82d7064407f836b04d205ac04c829984aa2f6c5828117006e08c403c88130df60e347b94269832203fc1b58bdd17b609a4582419181fe397c5c940ff81fe2f620bcc26b07e6034c24140ff96860dbc0c8817905322e4c03883470076280469d8bdd17a603fc5b2429982f22e4c14c83e317b50a660c8817906de2e4c1da856b00e2279c1da834d14b20a643be86ff0eee2f741de842f02a239e424682550cfe385a14ccf1717b506465a1819106160a641b78191160a0c2c1de8d3b17ba2d943d18aab01fa396a185c179172506460c88b4b03220dbc7278b4f0826109c18d8191168200dc71988130df61bd41c686ed0efe08745aa8f5104aa0c2a213c19115c1104e0c8817916790c6e0c8817915c22cf45a08b4b169a09a601b83b91025064613483bd03222c6c72a8bc8832309a418d83bd03210c6e13484c502f210ec2098f170ee61e043c38aeb0f121c9c18d81430c3e3c5218dc449093e0ffc18d80d3084d10ee21d8c2509722c6c5e48037077a3b8221dc43b022e0ef478b88131cb600dc0a88bca88772c7478b8a5f0efe0004004870b04e9104e1348f170efa1bfc3bf870b02f2270c12a90471d1109a60bc8b91174605e457c83bd04d10e5e08885b2849700ec01540ff81fe1fa44f7417982f200ec0e6c4130262412c5ec81ab97a62f6c0728b6482f32f645a1836f039a393c027824b02f22c145ef8bb915f63a320bcc67102663ce469d829509c20d5c73d86e70dd6144c4f9868f1cfa05e40d5424b86de073469d8e4f114a2c141cb834709aa092c818889109922f921cbcbdf114a2f741cb8afb205a2f145b1843b17a107360e68b4288d734bc1474457884626d20e6cb0517b607341188bb8839b07345dc443b82120ef425b87e91c490dbe1b78bd6839b0ef40e64439850e102a219c13f0e8e1fba072c09f01c909ce0249035050e030410f8d6a811b33c4046420189b615ac687868d17ea0804139825e85031dfc3c7828080ff2c145b2807f17b9107e062828e883335240518032838706cc117826b0072070a072c0e51a6d02361d88127011910461ab84e487fb199c5b443f5848a3d0a1b5c3b108860daa00fc01f005235fc3ef81ea87c3110c03a856b07620c8a1eac2451c850ea60868aec87431a1c37142db82620b6a1cfc7250b6502b60a880ac872f092c81842d582ce34520bbc17707e904f616a80830076104c1da813d06d50e464f68e1686df000c5ec43319e822a8422785e30a250bd631686d10ced09763688e40846705044a18cb3128d06164f185ba83072edc7a080df0d39057e4fe89fb0a8227fa0a4c96f12da15044b8413d80e601246698c4d0076371412e80e9027636fc0af84f900660fbc05340ef87ee0c6c4a740df851232dc47040b1876209140a440058f4e128a001c18306de037c001811d0206046c0878bdb17a62e4c3b88bdd1e3a05740638d068007037c0588573000a060c00183b707962d0c01a810f17263e3c42585c71c3d037e05880ef03060edc1e58035030a0cc403c80df0b8d03be00280b103060edc1e58b43030a171c7c7825a81632f8417a83b1027a166c0c18005016203e408d810f02062e4c2218eb514ba2f4c5f282450ce23ce45ee8ad7173e0e42058c2f5027a060c002803500f21bcc37a86ff0efe0e5c1198e01168601246bf80ef016108ce1198182872f04f41cb8bde85eb0bd40c1811d17b50bd60c182f5172600d403c86f317b61bfc09e83671bda38045ee8dbf16850e5e62a818285eb2f6c0c18035076e204a177c11d1f590b461fe8c98827b2f8409e8be317b60bbc1688b4285df00140c183b71f1e2e4c0c8c035102504f6002818317c606445a18183008604f45c983b7006a0bbc5e9811b066201e406fc4a70de61bd438c80df17b90bbe79c877117b904f609e8a5f074106462b583b100e63e3c1b583471726110421f844317ba3ab45b284b915560a5415b80fd02961e1c0fe8190846b08d437e42d183060edc08e89f506621bcc25384ab0e322f7215bc2451fa50a6609e8346852b0ec4235428189563ea2111c019160105562b7829881df2d740ca8c6a800b00140c140df876e1c043b3877f15fd001666b822301de0edc140804310e21dc40028573177a2f0c1d8815514ea2d82002c2810ee2088c0778003076e24cc5e08bbf0ba21edc70f86fd0efe001407c80df056e2d82140c223076e0a045de8b3f052a2efc6df825a852b0ec411180ef1c9a296c5e1877d06d61ddc217902909150a0611180ef00060edc4998bc10ba2317a111ccd7052a043c5c9811b020603bc11185d505022f945e98bdb09c204b214ac0ef044617542e58281006e0dbc03c86f50efe2f6c5f28be30762296c3328a8b17b90a06077829517c1088e01b8b2c841f027c17a40ef81de2f8c0018b05076e083c5ed84bd1cad083e0018b05177200dc1db822317ba083c5c984cb1dc1083e0018b051772083c5f080371b7e3ce45a188a51b6e3f22111c003160a2ee401b8231044507066a682d10965) (q (ReplayFast.packedGroup 6 0xf8a075c4cf14aa12dc5d840cd950a2aa45338c79154d03263ed810315e9029e343868f1d5a2a0401980a307da11aa04dca59095d022636286b313b9012e4e489cb0a8e25aa00cc07f19420062012c2a318450066012807f0a1a00f402d804f0ad600643a0883504463df41ae804b033e069401e850d00b6022403a87470549022663f82a70c55012e03f804f007a01940e58f65009604fc3a3843307ee03344a84019804a0064044405b93e6013c28b80648033013c03f803d0a1a13ec2b58f8f1efa09dc07580d5003204fc0ca81a100ea02941cc858b01ea018c0f981da803303ac06a807f009e00640e5806304be0df402d83ed0136029a00cc0eb00fe14340278f7d04ee13ec2b580c90c56006463f841308da03da064c50d09f615ac2c58589014a0322075c07f009e3df401e850d09f615ac032821103960b0c09f8075014a012c22581db0b0e0a3c67880eb06410b0e01e81a704be04340628f648137072c28684fb0ad6112c04d42a7839e162c2c483a105310a961fb8b148533013c01e80330592375207ac075003203d212fc3f700ea1d1c3eb88548467013c01e806b06fa072c0668f64844700f41ad8cff1e9d087623a8bd2840f1bac18786e48363201440082dd105506a64d183d113ad006600c8f5a81ef0b7c5e940ed8d4a2b42052c0750439028607b852502b63d9204dc217007a012c7b280a5021a03ca017c5b717c90096027807f007a00942b5802f054e028466682770b22177c0e9809b053201940a481410342067c24689cd17a6121436286bb13ad028601e8217054a019204dc2a703a60524177825e805f01fc01e80250ad6026c2c9859118c607b41ce802d0142050409f8f8f005e03d2050c07f03ce164466d8c630ad634343a3846d128a255c4aa894712b225242a082d91805026e03f803d009e00942b581a9042e071c050809b027e03b40258bd3014a0182050c361071a32b204dc56b01421d1c2368957129606c436386c11e92256404d895a814301fc0e38217040e00f42b5804b1eca02940868e531c220284119894b187225220d8cc09058e403a0d4c07f007a013c0128065193605245ef4159884e056436386b513b905664ea86b113b103c64eb89d50d7a268a052c2990c720b0c2d0828e805f15ac086815d02b239042d08ce30b79009603f8025009e00bc157821100c60df40618ef315fa009403f802f055e018c027837d1de6030c75c856b014a197c32989f306160a643fd840b07d631bc0868aaf00fe13ec24b8747129902962b5858f0b2234cc1ce87fb03a900be03f803d004a022406a802f15fa01747b7402f804a01fc04480f1027e06840ca802f0cbe194c05240f180fe009404484fb01e2197c24b89f30e8e057e0af8bde81e3013c2b58abb1a6603c4153801d0dca1fec3478d2f18fd03c62b5858f073a3e3c07880c98e8e11b42458bd2811302840a083f70fae253a017cabb0dd61b9c153868f0d0e088c33740258ad601fc012865f0ca600f4027806500ce085c10883f7005e3e3c0c2837901920bd40448ce30da6385a064c217199a013c01e84fb027e03b463181ed0bd600b41f840898cbe15ac17a81b119c61b4470b402f8ad60094329807f007a013c0328217199a0a6432f80670b3202840a0802f0da6138c1ad402f8d4606ec4aa8957129625644a389490a820bca012c56b00fe2aec2c78591073a08b401e804f00ca019c10b821103aa071c0e9802f1f1e06140648025035e06a41a88089009604fa012c56b00fe085c1088185019208042538025034e03e409f80eb00c20f3a012c6d9004903260868c9c805f01fc0e981c7007a084410b856b0142050406484b30b32177c14c802f191a1b5c271c3350b7900be351807f037615cc01744b38dd61b8c3478c8c819315ac4e184e701921a3416d44a380c22f4a24dca4d17bd0bbe1778bfe81db01d42b5858d01da0752052c4fb0ad6112c2f5829901490bbe177811f1655125e2b5865f0ca6112c14c8fc681db03b44f343918e7600ca12fc3f70fae2f7c5108a230a8a27e20f9cf6506fa34543fd40f59aca03dc4f682990b7a0b0c12f40f1807a15ac75a80f104463d9408681f301e503c607880f51aca338c1c8446d93da22ac16243cf97fa30041dc846d079d12365998c5719ae313a245ca191422285416b8a12890b26744ed82d7134912060d48a7703610d161a281f888eb24bc21d4471888e140a236c77f0dea01f458841fb935e26b435289b08213302408481fa887710ec5438a8c887710ec17382dd151110ee53f82d71505109e4d189a50d5a26a2209c10d1f3607ce1618298803b163c2c8839d003905260a481f30a8e150c4e943e38b42097c2de40619316018416b82e713110d6637586871b29042e5798b8916e6042c60642f58352069c36f82f506b10dae1b58bfc875305f42de41fb928e07ec4a4438d86a23dec19c8e1686b33dec2de402f928e25244ad894b143218a40174341821a1a5c16d410d868a0d042de4089995a0d6457e8c6f01110426084810d16610426090810917190dae7de83a9164d0c6e22580f0861b211c42e430b8d1a136c374410d821a2bd20afc15f0616151c517430b9466150c51842db8b720de425242c78236047c59842a3988a0c32140c2811e110a664f688ab058d0a3636182d7181109ce0c2828d0816) (ReplayFast.packedGroup 6 0x9478840a781460a0c1458057009e01fc01e8f6a8147029403f801900d607fc02b802509d609140f484fb0ae6166c0538f65017e1644336865b0bd6028c6318d2a817f013c01e81bb0186032c03383791a7e271c4e589c5130607dc29c85f109dd029e03f801900d607fc02b802509d600f412281e9009e13ec1fa81e71b460a3c138899300ca02fc2c88311063609da052c07f0032091403581ff0585015e03f8019048a01ac0f481ff09f602941fb82c301ae029c0798c7f051e058402b80a305b103ce34b8167019a17ac2018fd8819b15ac32d82bf08e10296052807f00d60064122834f03fe1cf403f81e918fe0fdc49784e50193272c22b893e814b01fc00c806b03fe139405240a784e219b430840a580fe13ec00c806b014a03240ff892f014d03261228075024a032413881c908960d2c15e815b01e50326092803d048a07b418f8315005a19b415e831b02ae3d92053c0a7014a01fc01e804f0032091476c806b03fe03d406480cd03920594019873b06fa018c7b441658f920c4442c40cd80fe006403581ff048a03d405380a5007a3e3c0f482cf0ad60fdc0b280630199059602781af00ce338c20d8379192a1702066c0cd154903d605389a113961b1c4e440a780fe029400c806b03fe27da052c07f00d60064122856b0b260e6403f806b00320fdc0ff824503ce1f041388da309f615ac05280a70cb617ac47083f106f2126a053c07f00d62ecc00c40a580fe0064122806b009e01fc01e81e918fe0192035c07f007a006412284fb0a1a029c76480a501ea01ac64b84ed02ca085c0b5836306720cdc16484a082d701fc1228ec90a1a13ec2b5817682cb09142b582c913ce00a403881e505c205ac18182a480d703d403f80a700320914764856b02ca01ac10b80eb906a0d8a035c07f003209140538ec901ea14340b28999007a15ac0be828b05060ce419a85c1009e0fdc06c806b06f206d2012c02501d607cc2638bac815b02b45a68ba5028e2de2056c0ad167a052c59c417d80fe006412280a71d9214340b2899901ea13ac68083631db60aac0148dd502fa3ab41f583e7083505f62f38c9f05d5059603f8019048a029c76480f509d6013c01e816503b2072c485817d032e0a640138d531a061fcc4048827030e1b241518bae832f196c15f831682fb01fc0e5856b02fa196c79d83a9053105f603f82451d92242c0e581d9062e1fac0ed819a82cb01fc00c8245014e3b2407a84eb09f6143401e80a50ad6325c0b2817d0516078c32d8ead11c22f9446b8dd5041a0f9c0cb41e380fe006412280a71c8506d6275819781b2106a0bec07f09f614340528165048a013c2b581970cb63cec75685a10b7a0a3c05182cd1b1205f41968f3e832f0f5403f4165807a0914141826f032e196c1668315194204e207ac07f0a1a029c00c82451d92059430e80f503c60d3c0da856b01aa0b247b289e702c2009c02b41b5869e06d20f1c07f048a3b242b582c913ce009c1fb8de11d5a196c34981db8f7e2f920b5c2451d9215ac16489e7005207941fb859511ae0c440648b1481eb0064053816b00fe3e3c1a780f4836b00f4027824501aa019207ac2450ad603d42ca416b80fe006412280a71d9213940b5419b9baa18f414c4197848a079418b8029059a18f46ea416b8032029c03f82451d9224bc28681650c3a3e3c27d80a517ca235c81c8dd50cfe10bc0b54165992e035a053c07f0a1a00642b5839d0732161c0538165032e270c276868d0b42066c3108207106a1eac11982db1bd2338a0cdc0a702ca01fc00c839d0732161c01e819709da14341aa805b040d065e286804f007a091427d856b032e20d406a819d00ce019416d81db1eca1a4c17f4197809e00f40cd81d903b60c5c18f81a1032e019c16d8341085a32aa0cdc04f007a01a40328341033631fc16d84951a5d035e10b826f06a6035c15a4165814e161c03f850d003215ac0b281e30c4206d441a89f106c50b5620380a31a5506d603f8587076a0e64286824509f60b540ec81b485ab013c01e806501b20ab62038a1a83c701fc00c80a702ca00f40278587076a143412284fb042e09bc61d81b5863e0c5c1fb8f3d0272121c74d8caa82cb0e641ce83fd05aa059464b86931d5a100c697849f18fe078c0b08f65051e0d4c15a40a780320b7c053841109cd029e03f850d055a18842b582df106a00f42c38399073a0bd41b186e3014e1a1c0da42f580fe143415680190c420b7c2c38357125e0bca06ac0d500ba18ac63f42f386ae0bca156c2df00320ab41aa835305e903b656680ed159d0bd649784eb0b0e0bce5f283f70fae2afc56042df80fe00f42c38399073a143416f862105e6139437280a70d0e1a3c0dac3f7005a06d47568dd7051d0bce03f850d05be18842c386eb125e0bbe4e68be485bf013c03f82df1efa139a16fc07f0b0e00f428682df00b61baa16fc07f003209142c3826f062e0a0c1da856b0fd60f8c7c78f3d0fa10b662c8866d140d05de0bb882310123bb4413410d821a1a5c25240f181e20b6436086c713b50b664d286b9134d0b262228b9c858f0aa41fa42c38f8227dc0f341e384de07440f1841e82cb0e642b585a1090e16f40b28ce2854f2e4c5b28e8517b909de170895282d72f643d1816b17b9097e69a8fbf20721b244ee41f3897612b45d540f59e76))) (q (ReplayFast.packedGroup 6 0x19c432c808d194502264c2897b0442266a02dc95912ae1ab44ae404b99aa012a013cc1d0b92308200bcbe5000a005c28580270762163c34c856f060202246078bd317c6016c2e68bd880b7275c4ec805b0d4a36944ea408983522f64017c5cd17c5009e00b800506022f945e9826310fe2f6c3248986804b000c5eb4017805e009c1d8805d0112311c002802501463ddc00b405d87620e8c0524025804a00bc002802701421ca41d8804f007a3df41ae828b014e01940cf81a500ba11dc4798ad90701029e0eb81c70b1e265427a8f7e81431ca400283b10b223d5c2ca85071b1e15bc044820b009e0e02044c473034611ea017cbe501e20064002802e804f009c1b740638f4a3df202dc99b13ae0b744c7404b89ca01fa016cafb0b9a2fe200ccc970031009e6508025004e013c0168f7d125e13941ae8bd305160ccc02581d31319012e01e806500ba2632016c03d009e001401280270e7a16447ab90451efa139401684f300b60d741c083330ff6028409f402d8b221434283803d000a3ddc01280b100ca00b40e8819f1b3e035418d833302120b941b58b87021612dc2ea80ec804f0094013804f007a012c0e381d3042e0844272821d01120cf40d681af00c604fc75c837d00ea0da2025c005005e098c0bd892f09ca27344c189a112d6012c318408985ee0b12017cc9713ee1f0401e804f03d6144430d86230702178c21c40278b2214345f2861b01e1009601782450b22143400280890762391c09989610f060e9c6da8f030712029c1a780270049029e12285910712001475b831f0b6e07645278c4318b2313c3b88b56814730640018c22805f09142c8850d1eae001404483b11c8e04cc4b08783074e36d42b7847907d23c0c0178353069e06743378a81059a0cb418e4089848a16442868089133224bc27282f2811309142c8850d0c3624bc27282ee80ff01fc04489d50d5e276203fc9cf13961ab44e4406d8c7611b2035c0491afd01a6525800480c30a4c3a4405f8d4628b202dc3610552018c24040598bc2179433b4057807a1f046588e8f05660192014ce8f1ef9009e01e8217039610647b24025807a01a40368d48803b012404a903500e600f414380c1018a071c6b540198f820e244fb8c9b1bb50016002836e802f0e240fd400580fe001400b852317ea18b42b588e10a1613ec00c82a10d1a07bc2ae8da50bfa3a3c51d85ea803315ac29188e117ea142c62484fb1c8209744cf86d31f120d6410c81ef080a314200bc0050ad601fc285852317ea0c044f688e1002e0a8434681ef0aba36940c084a2802f00142b5807f0a16163c1ce8e9f0a462fd418089ed11c213ec00b86870032061410980591a5e15743fd8181003a128a00cc52300aa08141c087fb03aa157430c8617051e10142f540178a46238434e85e70bbe09cc29188e100aa08141c08a030ff60a1c0ea9026800b001400c834700fe009433280170ce234ec65186590cd6009c039843d09f617ac2018de108d2127c0148d0506be0182014c56b0032013c00280250cb219ac03f84fb0bd6100c21e8347004e3784234810d093e34bc01e8c7f15220192012c00500320d1c0398d3b004a00a465a829b02e23d42014c00500320d1c03f8025105600a400b8809104e1af45f24025800a0ec403f8019068e01cc0278d3b0ea23df40128201032a32d2012ca3f1e720d740354019809e01fc0028019004a1994338805b06c1009600c804f000a01fc2b58025005240c441a8245044500a603f80570009009600c804f00fe00f400284fb004a0a54818850d03ae312c13e8a5c804b01fc0278005003215ac0129011004e00a402dcf7d071a0d72014c03d0762091415b8133069e11ec23c80d5033a019465280cf1ec9009603f8005076215ac0524019800a34ec05180a700e600643328ca30052354c0124029809e001400c866b00fe13ec32c85eb0146029c69d8ca30cca0e940148027007a15ac7be801700b6018423483f1199a10140f58f6511c20de440e805f1805018646b8ccd00be302202dc0050cca01fc00b8d3b194600a40278589016207645f288d708de03da00cc0a7014601fc01e80051a7615ac00c8295206211b428681d703be03246a987f300b6208c4048061104e1fdc4008805065638da064c005003201fc14a903103be15ac0518d3b014e11b42708bd3044e10ec14f80bf89622f7200cc0a7014601fc00283b10ad602fc2cb80c903a60064604880910560b9c400401980fe005c3df89ed0031032603f80050762028c05383a5017e00a4027803d03d601943078d8508f502fe03f850d014e186c3bd8be481633df401e8db0814f01fc00283b10ad613ec69e89e7014b110421f8ead0b1d028e03f80b1000901ae1a38f3909aa28fc40b82c5100a20244158d330519015e2b58361048a391a012c7f3101220140fe8b3516b62a7c0a98b5e803306c45e9400580fe15ac00c806b03fe015c0128005058e03aa002c07f03fe13b427d80050d2e033405185eb08063b42051c24504e219b418b833d0ea9001603f81ff09da001410b824503d213ec14785910cda196c2f5844505a9001603f803d048a013c27d83f503ce09c403280d90312101c00282ac804b01fc00c806b03fe015c01284eb014a028c14580a7139602fc0318f0508160f9406440bf80fe006403581ff00ae) (q (ReplayFast.packedGroup 6 0x2362041c2bb0e6d004e0098c0a80f31174035cdeb1b9d0036218800c802708dc009406380920e540468064805f37f40414027806617a40dc40198006304200bc019000a009c00b8dbf00d613545ec802f00c501ae00c8027000a01ac01d904b0e462f4c3eb83f717b226e42e680af17e501ae5828bd90032009c002802f17b202d45ed406384c621fc2648a7a80bf173c6a84047993636944fb8c9714f9011611e87b3072634a41e640298c261404569401997c22f6400c8131004e174c5ed80451cc22f4c0148dbf16860ef41714045804e00640988ca917b2174c5dc80450efe011c76c822d0ace160c3d787331ec209546698fb11685011e022877f004e2f6400c813117b6130c2e980291b7e3a445a14045804e2f6400c8bb902622f6c2618ca90ba6062c0228ed9045a329a022c18b0f1e2f6c65481150b060e4c3eb845a80531a8c49784e50d46017c33c8ace803f21fc00f401997c22f6401386a30ba601145828019008e2d0c6df806b1f1e028c5ee8ff117c600a45eb84011595011e0018bd71c9e08945f14019804e174c3518bdf0c26006402380b71685011e5828997077d01165ec80270ba62c145dc904d006e3e9c5a18dbf17ba018c0518bd719961dfc3c2877d0e6a1ee43b287771b5a011402380790aca070203ccb4317c636f4148829680c70ee426480ca80330e2400c8ab2804f2f9403c803b039a009c6df8b43004e136c03c803b00c6033403c8131004e0fdc26d8bd90fae2f845ed8bdf097a174455e406397b201e4098802709b6018c1de800316ea0bb4608407997ca2f6403c8005004e36fc01280c5160a035c79c843d14ba2f4c5a18be317be03e41de85cb0469035e5f18bdf1c761dfc37a89f517b5031626d80c480f32f845ec8027160a2f946df8b4300f2009426d80d7070a350475c84070a4e2bf480586410472310437d8fb517c5035e01a8f5f15dd01e60128dbf166e393c5a183bd006a040c03c86f50efe3c845ef40b587e612f405a40d586fa3af41c840cd870a3e5c10a8eb90d220d442a786e880c7048c224815d00c62922062c3851a823ae420384030a42149c57e823b2015018e063849e804f010c03183b520963714098812f0356009a057c0e516d9009e0218063076a371409780f902623284825800517fa2fac5f48bbb16ce0a7c013871a814312c4050406380c62c12050c4010b3a02ba031c043000a2f6403180490142028c3a68be5017e2f745f18bd70b3a10040578bdb076213843328f3116ca37946cb40af86ce10c47a5847d0ece1e6c1b885a30911028e024838502c502860318bd90086001405083b117ca13843328f31017e2f7c5ee8be316ca3d4c72684370efe2f5c38a8d9d0fa102865ec8043000a1f5c05f8bdf17b636bc5ee8be30b9610c408e8a1e80c7010c03183b117ca13843328f3117ba1e8c5d48b6480c7033c5ee404397c20284021806317b20dbc5ed8dff01460a9a031c04306de11445ec80a300c5010e5ee80a117b20ee409880af1db239841168043018a03345de8bef096239ba066c3b90956032e0a28bde80872f6c1dc843117ae2ee41b38567036607c46b4804304aa334c5a140af82622f6c5e981310c9a1f5c14040a1960a2f745ec80a10772096a051c5d1019a0412050cbdd17b2028c5f280a1160902960018b068143033c1ab866901423a1c01280cb016e02bc72780a4819704cc67d8d411dca0c7c1168b43017e032c5ef40cf9dd62f6a051cbe517ba2f640518bd300062c145c98bd701ce1bd43bf8e030b8e1744066ce4f17bd028e5ec8003014613845828bd70472033405b8253017e25da066cb0504722f640018bd7014613845a180bf01962f7c72785c71391032e2e880351731028e58280a317a6032c5ed40a3961208e45e98be7086212a405140cb847210c425580a2814b04cc270866906ae02843738279014903260b980ad12c9030610d8a468047030401140c5870a350475c8df106d9030637583390dc502de7f487d0816337bc20740af89c204cc1ab80a117163a1a053c11d1add029619f8318814704843c9827e8143138433481bc811b11646484089985a14045e5407f80760e143e1406389ce25a44e4405b816e37ac230401d989a36247058dff003a05d202bc0550d020ee425b877d00ae16b43bb82550a32324c7398380802f005c5ee4027970a10dc5c1401797b2005c35180050052009c016405780aa173425b83c50d021e143be85ad0f721ddc28c8d4d07020e4c09e40298d3e22fc7284017802e2f6200fc2631309005e5ee802902622d0c3518017005200b45dc85cd077212dc1e9877f0e6a007c025c2fd17a5007e34085cd096e0ed4351800504921e0c00f402d800a2f8a014cbdd160a00b40028be30d020ee45a185cd005100b63518017177100a62b482591b561eec2d840278b9a38ba00fc4e515a1005e5f28017005200f40028cd500960ec4338866b00c6009c10d855d1f2e00b42c2801f06f6368412f81b71f05007e10d803d003d009e00b804b0052001466a8057199e001403f846908de016c013898f015e26e2031c01700960014131850b0b12023401380888097005c01480050095015e002801719aa0564014c06300ae086c6448da50051015e66d805680c700f42858589121632c43e08062805b33442c9856d0a65009e0168026811b) (ReplayFast.packedGroup 6 0x15e05a8fc305e101561d68004806f2c140078a270019003e0078b43007e01c42cd800d194200dc025cbdf04b22f844768bd6801f2d0c038859b00761084500800d006e2f7c5dc8bd3001e2f5a022c3831485010e4f28c64806f3f9475d83831d7a290c1b4402d822209ac04182fc80572f745b28e8b041e2f5a012c4df1f5e099415881ac8007000c5fe40238006307a00fc0031841001e5ed8b9319da001a007c04505e1001e007800700062e82003c131000d00661d780710076013c1c1901b01a9003e0018c1a801b000c5ec40079632000e0168007003e2f6c001800b9dd62f72001c0030216003c01283852056149c2908e970016006420384030b9a2f940068bb90436336401186190bd636d46f4828f0ca61a24223863f0676324a006c01f00062f6c0858007006e38cc37c87390dee1e2408b806f001a003c01283851d2e0ffc29a800b0ae61f5c0bc8a0b01a6118c21484090905008e007821b0016185c66c401f8006001c1dd800f021615a400f84b9004a0e1474b83ff00462ee401b823100f61bec37986f50dda1ddc3bf8d711c0609542d38f551925008e00580030216007c012805717ca003c1c28e970796005c01e821b01823364061861901b1007e001810b00e6003c0058025070a40ac74b852117ba01542038403065219ac00c85cd17ca185c26980228033132c079800680230fdc1424007800e0f2c0018017001e002c582807f005e00641dd8bd701422f72003cb0500560f2c00b80071771003e007802c8007000c5a1400f82162f7c2e584cb001e2f6c558877f0efa1e3c39a80111772007c015cca1001500465ed84cb02f60eec0089005160900465ed800316860f2c005803b005e0ed46c48dc517ba139c391822d00c603e41698ded17a6023479b400f8216132c5ef85cb00160ec40078011003f05345824011a02e002a007c17b07762ee40038efb1609001e0018b430796002c002803b017a37fc50080cd17b9000e1e5800b000a2f8c0018007141a0092006c17b098a2d12003cbdf0b96022c1e5800b000a007a001c3cb001600145f18003001e042c0158bdb000e2f72001c043005617345f2800f0b96042c001800b17b62ee45eb8bdf160a0ed46a084030a0a08b41248d6717a61cdc08c870d07f5001e054800d000e00443848274801f012c1de80af0096003c0858bcb02a2372450e404b801e042c0058bb917ba2c140a8803b140203145e9400f801e010e1de80af1771003e021800b076200ac2e68be509a6199462d80f9010200ec5008bd30216003c5b24043805617342e5810b17ca2c3405284d309960e144d5402b805600b600583cb005900ae015804300d500ae0218bb902160ef40058bdb160a038c765803b16ca1dfc01587350095010e021810b1772132c58283d70efe1cd42fc87870e4e02da035c3bd015e2f2475584bd179101167f382fc80172f84012800b0796005c5c984cb008a393c0768be2808b0f2c00b8b93099604245ef40438796005c7978b92801701ac5828045001601fc5a1400b80162f7404d804317ae00641b3808481370114582806b0216002c5ee80e50ace026a040c3b30101026e5a1807f1bfe2f5c6c38b6480d7002c0228043013601aa055cbd314562f9204dc025077a042c25c83d30116393c0a8877d0dfe21fc73c408188860432035c00b17b9011600583cb160a011400b809b00862f745c980e517b6139c1e9877f0f1e062c7518bd300d6090c40c865112ee03e4040406b80d62f7a040cf4b0aee0372022c1310766010c5ee8b9301ca02fc1e987870e4e011476b8bd3003a04145a1404581ca032a005c00b008a2f6c04083cb002e12f423f8b93160a109403f8c4d19a62d945eb814304aa040421a8367076e159c70387d71c5215f47184081897a000c5eb804f1c9e0e141bf8be30a32345c3c287b90155011600580450796005c5ed8b9317be2c142e88081168637f46268b65028610d405c8d3681030f2c00b8b930ee63be45b2877f031628240fa8bd2808b002c0228b0480d707145dc404597b60fdc085804501022f3401c811307e601ac4a7812916f50206085808117722d0c01c8dfd00d62d92040c4bd077a0512022c17f17b6042c1e58017097a00ec5ef85d1049a020409d8dfd01b62d2432681190089036e2e883bd1df2114c3bf8bc50226036a085c3cb002e2e4a06bc3f31ff9016e08f8bcd16f600e41358435013e016a005c10b00162c141d98349076601c419280251c9e158c5e98b9317be08dc26585d101a6035a005c10b160a2f8c05e8b931686132c68b877d0f0e1c9c05b822d10fe002a05bc03b1daa02dc5b2410d825611e2005c6ff0e66002c744410b8796005a084c5d1029901ae1f980d300d634da082c151072d023e12b808e81ef070c38783fa81eb012404a816f1932347c7f9826081e70eec6af40ed9b8e345a009cc3d00262e02070c4490645003e15c81470ad2096450e87010e2a1cd400780e081d719f40c840e787620c8c21f83f90bc2182c6d040e587722f7206bc3d70efe1e1c0c587270b0619043238be5196a37e470d40cd97a634845b240c5845e294a05bc147202902d61208d2680ab0154039832f08063de474b4057a002173402b40438796174c021400d8dfe0032051c009011d00360a880a3001902be2b487dc814716ac73c408d85ae)))) (q (q (ReplayFast.packedGroup 6 0xeb42b5801f006a194c002856b1542113c1f58fe5151e1b44042401f81160004004800f000a0eb42b580550b1e00f40f08507039e00c4045800102e60b8409c801e80630c8c0228bb701be1a1c22783ef00660ba41018030808b3f941b48eba807b022c000817300120b8409c800f000a0eb42b58331006b0c8c00fc0ad108900665db80df1c810026007800500120d1c26887e08013003c2b58005075a00040458173001204dc01e801f06c207f401a832300322ca41bd80551b02163a00cc441000a0eb42b580190b1e1194042401980322eda00fc005075a0a5433284dd003d00f609b808b02e615ac00283ad1fca0e0c75d8e6307b214a41b081fd006a0c8c1bd80e71b4210fc02e827b18c2278201ac85300fe21b2004c00f000a0eb4045800907ba15ac7238245000a0eb4338858f1e822edc06f8d450d39007e23c84771cf60f9c1fc40198d3a02841448cb6801315ac7238245000a0eb4338858f1c9e3f941c18ebb0a56398c1ec85290a26178c725840b10e6385a000c00f00020114003824b0096007c6e88c7510ea03e412380091dd2339c1b081fd07ee1f5c5f98bd317f22f0c07b8a94801300f40038c53078630fa000c00f008a012c00f83ad00ea001c000844901c2158c6158b230c3e13044fa803501a6002437d80190ded00060038c2b000230c2025c00f008a007c7f180071862001c79483c3182d0116007856b000a0eb403a8323088602345ed800117b9010e274808480830e0c6be403d800e30c45d38c16805b0fcc615402b800e2f8a007c02d001e0ecc0068a271ba231d409a8bdf005613446708be51dba07f412684cd0c26011c54b402b805a003c0068dd1026a2f4c43a8dff0055007e003801e806f184c1e38401006d00b65ed800d001e0ebc0168bdd174e3ccc5eb402d944e2f7c5f083af19c200b45f2400f801e2c12016c3f30226034c01640298b9e00a2016c7d90f223812007c00f17c1006e1d58f32803308c40d986ed0e1a00f41148dcb04e9003e0068077001e00644cb80fd037e01f45eb86f307061fa45218bdc8033003c0a3820917b5003e006800f011600641d58d4519d20f745bf80c90b9e2dea00cc07700322ddc09c80ba801f0034007802d17b60eac6a283dd19d2011c00d8c3300be30b2016c00d005a0eac6a283dd19d20d9400d8c3301123eac616402d97b6003e01a8e330df21c9437b870d08a20fdc08b84c100ee034c0168e7507e608fc217894f001e25d201eccbf00f900de1b9876b0f1610aa004c10f006a034c26083f313ea39d424186f30dee1be41c586ff0e1a1c9439c804104ea06340c984630012023c030402d822e130406988e907e6120c37c87250e72064c0c680d71c0a118c149826d029e1d72007c275013a11442608141031a0bec7934007801e001c5c9401380760f7c6e8400f801e010c03b800d18ea034c1238249177200dc5e987d70059003e021800d000e166c0458be110ea37445eb80f90026003c6ff838716ca290c04f887f01262f72009c00d0086001c43a8bd706ce374407c8c75045a15941e4859b01162f6c1fb87d7098237dc0098bdd16ca04a45e980d70f2a1ed4131887f1ee200f453c40438116012c00680430b362f6c0268bdd09a221fc5858bdf0ede01145eb404d81162c1408783c90b36054453587210dfe21fc048404b8792166c0458b0513ea00d437986f70dfe1c3413a887f0145010e5f0807b160900061f9811301a61c1400080d3016500f626b8be4806f022c01b401b821e23a40a8839f0df1006603b8117101d004e08081471aba1172008cbc718f62d8a003c59b0116001c22883f70031001e009817b000e01dc0358017002200f42cd801b00862f6c5eb84df03ba04b45b240438b360044009817b000e01dc035803d002e006c1d6808b17b62f5c5e984df0802046c01581270f42098c43f8ef7141d00f60088bdc803700f450680428033098c43f8ec28027003400d8a270026006c00683af203605ec03b80070022166c00c8025985e2df463d8c148027003400d8a2702f6006c03b8007001a00ec47d83af203604c4008859b0032159463a822d1ba203e41e48025086212a4025864d08be1e543c687b51dfa160c2e18012804b304c5bc82511801006e008802500362c847758c2e803705ec035803d001a166c026821b12f20e1c506801a809b05ec035803d001a00442cd804d00870e0c0278fe51d761d5c0218066809b00940088bdd08620292025cbfb0eea300a012cbe102f601ac0068011010201340258979070e3cb47f8859b17b62f9426f813300de2fb4012404b801a0204025404d82f601ac0038081007a166c02b821b12f20e1c00dcc830036344c0268fcf0abd015e5e98bdf00ae2f5a052cbdf0eea2f5a008c0171a360042031c30700c5011e01e804681430e8c4ef405580aa390a04dca250009023602a834c810b3c3400240839902001203fc07502062b7c03880fb15e201cc0a88adc802301fc0418451002e13644bc8be5097e0042041c017070e34745ed407f960a020c00b807f17be2f5c17887670dea358479a884a8107005c04080831e6a33a4614408399d2309c54e8c1081033c8c5ed407f87063e9203dc565006a01ea035c06b160a2ee46438bda805319140148501119a2b5203dc3c912fd01be5ee8fe117ad01ae5c98ced002d) (q (ReplayFast.packedGroup 5 0x562d48bd2801303ac64c4007801a00542b580010012001a00ac00d076a01c400a82f9003e2f4a012c2d100a205d422a401fa04609241da87cd0b2a199c2744015876a01c41918015000231346e8804919a6002401780e901d500561da807100020c8c0428bd32046021c3918129002a113c00f8094804735640a584bb031d006606380270819005e00b89bb083a24ea00bc417082a2502008c4c101a600e41f98078801f3f745ed400180022d0a003c049206a334c01d8bf1000d002663580491ba200ec0ca8bf100c9001e0328f6704c1001619183c1093a111c31a83228003011422883f70002001c045802d04c621fc4c0400180220004004800f000a408c6768d831a3601c41d6856b11ca412c019400f800a0eb42b580710646346c6c180a1010632842c785490082060a004c011000a000479a80110062004400283ad0ad6005c228802300d200a4004858f004a39041418289013623842988059048a087c007829d04d20062012c011002e008c0348029000a0eb42b584510012163c04d8a8f00b20c2470b85a10116338c1228ce5001e00660008085034e129c068815f023a022c58b8b1f164a413c01b8b1c801300141d6856b030600245db80df003206ec0fc805503be075c012402980223ca40024017802e2f6a011c00100460042012c075027e01b43a3886510ba2144430884d061a1ae482140239a22001200bc001002233b40024011802e00d40008d1b0046005c01a8011075e0004020901b0049008e00b8001002233b461440178046004600b8035144e005c01a800100820ebc80d8cf9007a0114228804b06ca19e4038803f1a320fcc008804d0c8a00a402d8c02809b2dfc0cc8c08802300445e5404b806a005c000812f1ba1010601d8dd10082068474e4045802e0004021cced17b500f601a8017007a000201fc63b05960c8a01ec03f14820fdc1d78cf9060a19e405587d7137900d601e8b050002005c0218fa51a320e0c1cd80350a322f5c1ba87670dea212c6b08bda80872f74000801719da033c582403d802e33b400040359a3208ac2dd4017802e0002015ca99136d00060008b92803f00141d6856b09261264191882f1c2d003e00283ad0ad6026c189858e801315ac00c8183048a0152000c02b001e00140048001003e00d409d824918e900d600780051ba2002200fc00f001215ac00283ad00e20c8c6e88467010900260078031001e000400f803500d200241708139000a0eb42b58085007a1fbc191403d87ee12444a8403594a2001200fc009001e007c0214033871e0c8a018cee90009007e00780051dd2022c000817300120b8409c800f000a) (ReplayFast.packedGroup 4 0x2e4a01ac00d004f1144008401f88620eb4041801f004e0f145f1400987062f5a000c009000100ce0588000803b0074000403181fe0002012c025068d00be1608000805b05a4000402b9ada0002014ccd3000100860108000804f3b1c000401998d6000200bc00119de05b477b4007804a00041a280070131001601284d1087a0012009cce90023000400a8027005a004c6e8803b02760fdc1608305070e259c0088029005500460128001009200b400a8875007605b40138dd102760c1407a809700320ebc670801318ea0c4c03180010582259c1c383f700920044032802f19e6005c4d984231381004606c82b3055e03c40a48c57179a00445c7402f80020124032893d19e6005a016c015004e04e417080ef005a00545c9402d802a01dc013813917b6045c05d402987e62e8a013ce71000100960398000803f129c1ed40159b7e0002004c681078a100428d8db90eda1dac3dc879f0912123c1c981431c5a16d2003c34303f1000e1da8071000e15bc1938ae7000e15bc1da80710002005400f8003064618dc2268327194205547a08c810f9a154c2a485b9004e002427480530dca116401240278002001c00f800319423d0464085530f9a15bc1da8071064618dc1938d11181216dc0d1819d1ad9007e1da865b0ade09242ca4007800e))) (q (ReplayFast.packedGroup 3 0x4c006400380162f5c006800917b60eac0018b93002a137c6888bdd006602145f28007000b10045638be280070b3c0018b0500122f6c338800b001a00045ee8de3004a0eac6a28017000900060058bd700122f6c0068401096a3ba46a28bdf17ca00043ce8be307c22d92005c00d0012006c5ed4009801a009c004800b160900260048b93002231f4006802116ca356c6bc8143005604bc15c8bd280132f7400f8b0500221ddc00680190076050c0178f1b0011007e0088777001a00640a18f1b17ae0e0c00f837717c10046228800d006a00445ee4035806a2c143c680a6806b1e3401a8bdd1ade041c0898b650042) (q (ReplayFast.packedGroup 2 0xc1d58ce9003a00ec6ff8030800b2f8c0008be100162f5c0048bdb001a00a4007838704aa2f7c2d78ce917b9000e0068009008500060088bdd00162f5c006800917b60eac6a2803317ca001c0008b9309be0214002400197ca00445ee800300122f6c006817b000207f4582802d0a122d9406980228023) (ReplayFast.packedGroup 1 0x340048bdb07560f740018bdf001a00245ed8d4517ca184c0058bd70002099c00c8ce91bde2f744258401159229c4023824e800700340048bdb000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21607 : (runProg 6 (evenMask 217) (s21607,get4 s21607 0) p21607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h34 h36 h38 h44 h68 h72 h74 h85 h88 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6453 u24 24) u34 34) u88 88) u98 98)
  have u89 := (R (R (R (R Z6454 u24 24) u34 34) u88 88) u98 98)
  have u59 := (R (R (R (R Z6455 u24 24) u34 34) u88 88) u98 98)
  have u123 := (R (R (R (R Z6456 u24 24) u34 34) u88 88) u98 98)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s21607 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3998 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z980 91),Z5089,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 Z2175 44),(R (R Z7692 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z294 u72 72),(R Z4300 u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5599,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2388,Z3219⟩,⟨⟨Z675,Z4612,Z675,Z675⟩,⟨Z1537,Z6956,Z1537,Z1537⟩,Z2554,Z3384⟩,⟨⟨Z781,(R (R Z4817 u8 8) u72 72),Z781,Z781⟩,⟨(R Z1817 u103 103),Z7366,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2776 u38 38),Z3691⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4032 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1044 21),Z5159,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u44 Z2236 44),(R (R Z7746 u34 34) u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u65 Z443 65),Z4404,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1421 91),(R (R Z5757 u36 36) u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2432 u103 103),(R Z3263 u123 123)⟩,⟨⟨Z691,(R Z4696 u120 120),Z691,Z691⟩,⟨(R u27 Z1554 27),(R (R Z6998 u34 34) u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2623,Z3469⟩,⟨⟨Z816,(R (R Z4852 u8 8) u72 72),Z816,Z816⟩,⟨(R u101 Z1899 101),(R (R Z7445 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2810,Z3756⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4116,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1115,Z5217,Z1115,Z1115⟩,⟨(R u101 Z2310 101),Z7789,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3158⟩,⟨⟨(R u91 Z546 91),Z4472,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1483,Z5800,Z1483,Z1483⟩,(R u44 Z2448 44),Z3279⟩,⟨⟨(R Z723 u74 74),(R (R Z4748 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1596 91),(R (R Z7085 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2658,Z3564⟩,⟨⟨Z901,(R (R Z4880 u8 8) u72 72),Z901,Z901⟩,⟨(R u37 Z1970 37),(R (R Z7509 u24 24) u88 88),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2858 u103 103),Z3833⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4178,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5461,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R Z2354 u38 38),Z3196⟩,⟨⟨(R Z639 u5 5),(R Z4538 u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1510,(R (R Z6891 u34 34) u98 98),Z1510,Z1510⟩,Z2477,Z3309⟩,⟨⟨Z757,(R (R Z4777 u8 8) u72 72),Z757,Z757⟩,⟨(R Z1656 u88 88),(R (R Z7308 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R Z2699 u120 120),Z3619⟩,⟨⟨Z928,Z4910,Z928,Z928⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R (R Z7649 u24 24) u34 34) u88 88) u98 98),(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,(R u121 Z2932 121),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4006 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1011 u24 24),Z5095,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7696 u34 34) u98 98),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2979 121)⟩,⟨⟨Z298,Z4320,Z298,Z298⟩,⟨(R u91 Z1387 91),Z5656,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2403,Z3240⟩,⟨⟨Z679,Z4652,Z679,Z679⟩,⟨Z1541,(R (R Z6974 u24 24) u88 88),Z1541,Z1541⟩,Z2578,Z3412⟩,⟨⟨Z789,(R (R Z4826 u8 8) u72 72),Z789,Z789⟩,⟨(R (R Z1865 u98 98) u108 108),Z7384,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,Z2797,Z3727⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4040 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5175,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u44 Z2246 44),(R (R Z7756 u34 34) u98 98),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z471 10),Z4420,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1425 91),(R Z5771 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u44 Z2436 44),Z3267⟩,⟨⟨Z705,(R Z4712 u120 120),Z705,Z705⟩,⟨(R u27 Z1564 27),Z7022,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2632,Z3493⟩,⟨⟨(R Z825 u72 72),(R (R Z4858 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R Z7450 u34 34) u98 98),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,Z2817,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4132,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1141,Z5292,Z1141,Z1141⟩,⟨(R u101 Z2317 101),Z7807,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3174⟩,⟨⟨(R u91 Z555 91),(R Z4500 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1496 u89 89),(R Z5832 u120 120),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u44 Z2452 44),Z3283⟩,⟨⟨Z727,(R (R Z4756 u8 8) u72 72),Z727,Z727⟩,⟨Z1622,(R (R Z7118 u34 34) u98 98),Z1622,Z1622⟩,Z2676,Z3572⟩,⟨⟨Z911,(R (R (R Z4885 u8 8) u72 72) u120 120),Z911,Z911⟩,⟨(R u37 Z1974 37),(R (R Z7525 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2864,Z3859⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z4196,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R u10 Z1319 10),(R Z5470 u36 36),(R u10 Z1319 10),(R u10 Z1319 10)⟩,Z2367,Z3200⟩,⟨⟨Z648,Z4546,Z648,Z648⟩,⟨Z1514,Z6921,Z1514,Z1514⟩,(R Z2484 u108 108),(R Z3315 u120 120)⟩,⟨⟨Z764,(R (R Z4783 u8 8) u72 72),Z764,Z764⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7337 u24 24) u88 88),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u37 (R u21 Z2716 21) 37),Z3645⟩,⟨⟨Z932,(R Z5015 u36 36),Z932,Z932⟩,⟨(R u121 Z2100 121),(R (R Z7662 u24 24) u88 88),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2942 121),Z3891⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4016 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1018 68),Z5115,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z2222 u123 123),(R (R Z7735 u34 34) u98 98),(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z2998⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4342,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1394,(R Z5714 u36 36),Z1394,Z1394⟩,Z2409,Z3247⟩,⟨⟨(R u10 Z683 10),Z4664,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1545,(R (R Z6982 u34 34) u98 98),Z1545,Z1545⟩,(R Z2590 u98 98),Z3420⟩,⟨⟨(R Z801 u8 8),(R (R Z4836 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 Z1883 37),(R (R Z7401 u34 34) u98 98),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z2801 u120 120),Z3745⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4048 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1101 21),Z5180,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z2278 37),(R (R Z7761 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u10 Z480 10),Z4436,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1429 91),(R Z5780 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u44 Z2440 44),Z3271⟩,⟨⟨Z712,Z4724,Z712,Z712⟩,⟨(R u27 Z1572 27),Z7026,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2644 u123 123),Z3512⟩,⟨⟨(R Z829 u72 72),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 Z1939 101),Z7474,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2830,Z3811⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4142,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R Z5378 u36 36) u120 120),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2329,Z7834,Z2329,Z2329⟩,Z3181⟩,⟨⟨Z565,(R Z4516 u36 36),Z565,Z565⟩,⟨Z1501,(R Z5849 u120 120),Z1501,Z1501⟩,Z2463,Z3293⟩,⟨⟨Z733,(R (R Z4760 u8 8) u72 72),Z733,Z733⟩,⟨Z1642,(R (R Z7134 u34 34) u98 98),Z1642,Z1642⟩,Z2683,Z3591⟩,⟨⟨Z918,(R (R (R Z4890 u8 8) u72 72) u120 120),Z918,Z918⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7530 u34 34) u98 98),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z2871,Z3866⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4226,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1351,(R Z5484 u120 120),Z1351,Z1351⟩,Z2374,Z3204⟩,⟨⟨Z666,(R Z4564 u36 36),Z666,Z666⟩,⟨Z1521,Z6927,Z1521,Z1521⟩,(R u57 Z2497 57),Z3341⟩,⟨⟨Z771,(R (R Z4796 u8 8) u72 72),Z771,Z771⟩,⟨(R Z1786 u36 36),Z7347,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u101 Z2740 101),Z3661⟩,⟨⟨(R u27 Z941 27),Z5026,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2112,(R (R Z7675 u24 24) u88 88),Z2112,Z2112⟩,(R u57 Z2948 57),(R (R Z3980 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4023 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1030,Z5136,Z1030,Z1030⟩,⟨(R u44 Z2229 44),(R (R Z7740 u34 34) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3096⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4364,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u27 Z1400 27),Z5736,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2418,(R Z3258 u123 123)⟩,⟨⟨Z687,(R Z4680 u120 120),Z687,Z687⟩,⟨Z1549,(R (R Z6993 u34 34) u98 98),Z1549,Z1549⟩,Z2594,Z3446⟩,⟨⟨Z809,(R (R Z4843 u8 8) u72 72),Z809,Z809⟩,⟨(R u101 Z1891 101),(R (R Z7428 u24 24) u88 88),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2805 u120 120),Z3750⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4088,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u21 Z1105 21),Z5199,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z2294 37),Z7771,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u10 Z485 10),Z4460,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u21 Z1455 21),Z5789,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2444,Z3275⟩,⟨⟨(R Z719 u74 74),Z4732,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1586 91),(R (R Z7058 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2649,Z3524⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R (R Z4872 u8 8) u72 72) u120 120),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u37 Z1960 37),(R (R (R (R Z7502 u24 24) u34 34) u88 88) u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R (R Z2853 u103 103) u120 120),Z3824⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4162,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1164 21),Z5441,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2348,Z7845,Z2348,Z2348⟩,Z3192⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4527,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1505,(R Z5870 u120 120),Z1505,Z1505⟩,Z2470,Z3300⟩,⟨⟨Z752,(R (R Z4765 u8 8) u72 72),Z752,Z752⟩,⟨Z1651,Z7296,Z1651,Z1651⟩,Z2693,Z3613⟩,⟨⟨Z924,(R (R (R Z4900 u8 8) u72 72) u120 120),Z924,Z924⟩,⟨(R (R Z2058 u103 103) u120 120),(R (R (R (R Z7644 u24 24) u34 34) u88 88) u98 98),(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,(R u57 Z2915 57),Z3875⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4272,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5552,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,Z2379,Z3208⟩,⟨⟨Z671,(R Z4584 u36 36),Z671,Z671⟩,⟨Z1533,(R (R Z6936 u34 34) u98 98),Z1533,Z1533⟩,(R u121 Z2532 121),Z3376⟩,⟨⟨Z776,(R (R Z4807 u8 8) u72 72),Z776,Z776⟩,⟨Z1799,(R (R Z7357 u34 34) u98 98),Z1799,Z1799⟩,Z2764,Z3668⟩,⟨⟨(R u91 Z967 91),Z5079,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z7683 u24 24) u88 88),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u57 Z2952 57),(R (R Z3988 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4000 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z982 91),Z5090,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2207,(R (R Z7693 u34 34) u98 98),Z2207,Z2207⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z295 u72 72),Z4304,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u91 Z1379 91),Z5601,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2389,(R Z3233 u59 59)⟩,⟨⟨(R u10 Z676 10),Z4616,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1538,(R (R Z6971 u24 24) u88 88),Z1538,Z1538⟩,Z2563,Z3385⟩,⟨⟨Z783,(R (R Z4819 u8 8) u72 72),Z783,Z783⟩,⟨(R u68 Z1851 68),Z7371,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R Z2777 u38 38),Z3692⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4034 u8 8) u72 72) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5162,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u44 Z2239 44),(R (R Z7747 u34 34) u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u65 Z447 65),(R Z4408 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1422 91),(R Z5758 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2433 u103 103),Z3264⟩,⟨⟨Z699,Z4700,Z699,Z699⟩,⟨(R u27 Z1558 27),(R (R Z6999 u34 34) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2626,Z3470⟩,⟨⟨Z819,(R (R (R Z4855 u8 8) u72 72) u120 120),Z819,Z819⟩,⟨(R u101 Z1901 101),(R (R Z7447 u34 34) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2811,Z3757⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4120,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1138,(R Z5218 u120 120),Z1138,Z1138⟩,⟨(R u101 Z2311 101),Z7793,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3160⟩,⟨⟨(R u91 Z548 91),Z4480,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1489,(R Z5803 u120 120),Z1489,Z1489⟩,Z2449,Z3280⟩,⟨⟨Z724,(R (R Z4752 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1597 91),(R (R (R (R Z7108 u24 24) u34 34) u88 88) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2660,Z3566⟩,⟨⟨Z904,(R (R Z4882 u8 8) u72 72),Z904,Z904⟩,⟨(R u37 Z1971 37),(R (R Z7510 u24 24) u88 88),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2860,Z3841⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4180,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5462,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,(R Z2355 u38 38),Z3197⟩,⟨⟨(R Z640 u5 5),(R Z4540 u120 120),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1511,Z6895,Z1511,Z1511⟩,Z2481,(R Z3311 u120 120)⟩,⟨⟨Z758,(R (R Z4778 u8 8) u72 72),Z758,Z758⟩,⟨(R Z1657 u88 88),(R (R Z7310 u34 34) u98 98),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2700,Z3620⟩,⟨⟨Z929,(R Z4956 u36 36),Z929,Z929⟩,⟨(R u57 Z2067 57),(R (R (R (R Z7650 u24 24) u34 34) u88 88) u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2933 121),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4008 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1012 u4 4) u24 24),Z5099,(R (R Z1012 u4 4) u24 24),(R (R Z1012 u4 4) u24 24)⟩,⟨(R (R Z2219 u108 108) u123 123),Z7701,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z2980 121)⟩,⟨⟨Z300,Z4324,Z300,Z300⟩,⟨(R u91 Z1388 91),Z5677,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2404,Z3241⟩,⟨⟨Z680,(R Z4658 u120 120),Z680,Z680⟩,⟨Z1542,(R (R Z6976 u24 24) u88 88),Z1542,Z1542⟩,Z2580,Z3413⟩,⟨⟨Z796,(R (R Z4827 u8 8) u72 72),Z796,Z796⟩,⟨(R u37 Z1879 37),Z7385,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2798,Z3729⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4042 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5176,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z7757 u34 34) u98 98),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u10 Z472 10),Z4422,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1426 91),(R (R Z5775 u36 36) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2437,Z3268⟩,⟨⟨Z706,(R Z4716 u120 120),Z706,Z706⟩,⟨(R u27 Z1565 27),Z7023,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2639,Z3508⟩,⟨⟨Z826,(R (R (R Z4861 u8 8) u36 36) u72 72),Z826,Z826⟩,⟨(R u101 Z1933 101),Z7462,(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2821,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4136,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5354,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z2320 101),Z7810,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3176⟩,⟨⟨(R u91 Z557 91),Z4504,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z5834 u120 120),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u44 Z2453 44),Z3284⟩,⟨⟨Z728,(R (R Z4757 u8 8) u72 72),Z728,Z728⟩,⟨(R Z1628 u24 24),(R (R Z7131 u34 34) u98 98),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2677,Z3575⟩,⟨⟨Z913,(R (R Z4886 u8 8) u72 72),Z913,Z913⟩,⟨Z2011,(R (R Z7526 u34 34) u98 98),Z2011,Z2011⟩,Z2865,Z3860⟩⟩,⟨⟨⟨(R u68 Z191 68),Z4204,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨(R u10 Z1324 10),(R Z5472 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2368,Z3201⟩,⟨⟨Z650,Z4548,Z650,Z650⟩,⟨Z1517,(R (R Z6922 u34 34) u98 98),Z1517,Z1517⟩,Z2485,(R Z3316 u120 120)⟩,⟨⟨Z765,(R (R Z4792 u8 8) u72 72),Z765,Z765⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7338 u24 24) u88 88),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u101 Z2729 101),Z3647⟩,⟨⟨Z933,(R (R Z5017 u36 36) u120 120),Z933,Z933⟩,⟨(R u121 Z2102 121),(R (R Z7665 u24 24) u88 88),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z3974 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4018 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1019,Z5116,Z1019,Z1019⟩,⟨(R u44 Z2224 44),(R (R Z7736 u34 34) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u44 Z3069 44)⟩,⟨⟨(R Z326 u5 5),Z4348,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1395 27),(R Z5716 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2412,Z3251⟩,⟨⟨(R u10 Z684 10),Z4668,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1546,Z6986,Z1546,Z1546⟩,(R Z2591 u98 98),Z3441⟩,⟨⟨(R Z803 u8 8),(R (R Z4838 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 Z1885 37),(R (R (R (R Z7424 u24 24) u34 34) u88 88) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2802 u120 120),Z3746⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4052,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1102 21),(R Z5187 u120 120),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z2284 37),(R (R Z7762 u34 34) u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u10 Z481 10),Z4444,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1430 91),(R (R Z5783 u36 36) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u44 Z2441 44),Z3272⟩,⟨⟨Z713,Z4726,Z713,Z713⟩,⟨(R u91 Z1580 91),Z7033,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2646 u123 123),Z3517⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4868 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1940 101),Z7476,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2831,Z3814⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4146,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),(R Z5379 u36 36),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2341,Z7835,Z2341,Z2341⟩,Z3186⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4520,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1502,(R Z5857 u120 120),Z1502,Z1502⟩,Z2464,Z3294⟩,⟨⟨Z739,(R (R Z4761 u8 8) u72 72),Z739,Z739⟩,⟨Z1644,(R (R Z7135 u34 34) u98 98),Z1644,Z1644⟩,Z2687,Z3595⟩,⟨⟨Z920,(R (R Z4891 u8 8) u72 72),Z920,Z920⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R (R (R Z7633 u24 24) u34 34) u88 88) u98 98),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2873,Z3868⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4246,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5492,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,Z2376,Z3205⟩,⟨⟨Z668,(R (R Z4574 u36 36) u120 120),Z668,Z668⟩,⟨Z1527,Z6928,Z1527,Z1527⟩,(R u121 Z2516 121),Z3372⟩,⟨⟨Z772,(R (R (R Z4803 u8 8) u36 36) u72 72),Z772,Z772⟩,⟨(R Z1787 u36 36),Z7349,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2753,Z3663⟩,⟨⟨(R u27 Z945 27),Z5029,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z7676 u24 24) u88 88),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u57 Z2949 57),(R (R Z3982 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4024 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1031 68),Z5139,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u44 Z2230 44),(R (R Z7742 u34 34) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R Z352 u103 103),Z4368,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u27 Z1401 27),(R Z5747 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2427,(R Z3259 u123 123)⟩,⟨⟨(R u10 Z688 10),Z4684,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1550,(R (R Z6995 u34 34) u98 98),Z1550,Z1550⟩,Z2600,Z3447⟩,⟨⟨Z810,(R (R (R Z4845 u8 8) u72 72) u120 120),Z810,Z810⟩,⟨(R u101 Z1892 101),(R (R Z7429 u24 24) u88 88),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2806,Z3752⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4096,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1112,Z5201,Z1112,Z1112⟩,⟨(R u37 Z2296 37),Z7774,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u27 Z531 27),Z4464,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1470 u25 25),Z5793,(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2445,Z3276⟩,⟨⟨(R Z720 u74 74),(R (R Z4742 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1590 91),Z7071,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2652,Z3525⟩,⟨⟨Z883,(R (R Z4873 u8 8) u72 72),Z883,Z883⟩,⟨(R u37 Z1961 37),(R (R Z7504 u24 24) u88 88),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R (R Z2855 u103 103) u120 120),Z3825⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4164,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R Z1173 u24 24),Z5443,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2350 u38 38),Z7850,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3193⟩,⟨⟨Z618,Z4528,Z618,Z618⟩,⟨Z1506,(R Z5871 u120 120),Z1506,Z1506⟩,Z2471,Z3302⟩,⟨⟨Z753,(R (R Z4766 u8 8) u72 72),Z753,Z753⟩,⟨(R Z1653 u88 88),(R (R Z7297 u34 34) u98 98),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R Z2694 u120 120),Z3614⟩,⟨⟨Z925,(R (R Z4901 u8 8) u72 72),Z925,Z925⟩,⟨(R (R Z2059 u72 72) u103 103),(R (R (R (R Z7646 u24 24) u34 34) u88 88) u98 98),(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,(R u57 Z2923 57),Z3876⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4280,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z5568 u120 120),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,Z2380,Z3209⟩,⟨⟨(R u10 Z672 10),Z4592,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1534,Z6940,Z1534,Z1534⟩,Z2537,Z3378⟩,⟨⟨Z777,(R (R (R Z4809 u8 8) u72 72) u120 120),Z777,Z777⟩,⟨Z1811,(R (R Z7358 u34 34) u98 98),Z1811,Z1811⟩,Z2766,Z3670⟩,⟨⟨(R u91 Z971 91),Z5082,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z7688 u34 34) u98 98),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u57 Z2953 57),(R (R Z3990 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4002 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z985,Z5091,Z985,Z985⟩,⟨Z2211,(R (R Z7694 u34 34) u98 98),Z2211,Z2211⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z296 u72 72),Z4308,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u91 Z1380 91),(R Z5610 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2392,(R Z3234 u59 59)⟩,⟨⟨(R u10 Z677 10),Z4620,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1539,(R (R (R (R Z6972 u24 24) u34 34) u88 88) u98 98),Z1539,Z1539⟩,Z2568,Z3386⟩,⟨⟨Z784,(R (R (R Z4822 u8 8) u72 72) u120 120),Z784,Z784⟩,⟨(R u68 Z1854 68),Z7372,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2788,Z3694⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5165,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u44 Z2242 44),(R (R Z7754 u34 34) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3105⟩,⟨⟨(R u65 Z450 65),Z4412,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1423 91),(R Z5768 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2434 u103 103),Z3265⟩,⟨⟨Z700,Z4704,Z700,Z700⟩,⟨(R u27 Z1559 27),(R (R Z7000 u34 34) u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2627,Z3472⟩,⟨⟨Z822,(R (R Z4856 u8 8) u72 72),Z822,Z822⟩,⟨(R u101 Z1902 101),(R (R Z7448 u34 34) u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2813,Z3763⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4122,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1139,Z5221,Z1139,Z1139⟩,⟨(R u101 Z2313 101),Z7803,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3172⟩,⟨⟨(R u91 Z550 91),Z4488,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5820,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2450,Z3281⟩,⟨⟨Z725,(R (R Z4753 u8 8) u72 72),Z725,Z725⟩,⟨(R u91 Z1598 91),(R (R Z7113 u24 24) u88 88),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2662,Z3568⟩,⟨⟨Z908,(R (R Z4883 u8 8) u72 72),Z908,Z908⟩,⟨(R u37 Z1972 37),(R (R Z7512 u34 34) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2861,Z3854⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z4182,(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5464 u36 36),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,Z2358,Z3198⟩,⟨⟨(R Z643 u5 5),Z4542,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1512,Z6917,Z1512,Z1512⟩,(R Z2482 u108 108),(R Z3312 u120 120)⟩,⟨⟨Z759,(R (R (R Z4780 u8 8) u72 72) u120 120),Z759,Z759⟩,⟨(R Z1658 u88 88),(R (R (R (R Z7333 u24 24) u34 34) u88 88) u98 98),(R Z1658 u88 88),(R Z1658 u88 88)⟩,(R u37 Z2703 37),Z3642⟩,⟨⟨Z930,Z4980,Z930,Z930⟩,⟨(R u121 Z2093 121),(R (R (R (R Z7651 u24 24) u34 34) u88 88) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2939 121),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1014 u4 4) u24 24),Z5100,(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,⟨(R (R Z2220 u108 108) u123 123),Z7719,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4328,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1390 91),Z5691,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2406,Z3245⟩,⟨⟨Z681,(R Z4660 u120 120),Z681,Z681⟩,⟨Z1543,(R (R Z6978 u24 24) u88 88),Z1543,Z1543⟩,Z2585,Z3415⟩,⟨⟨(R Z799 u8 8),(R (R Z4831 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 Z1880 37),Z7387,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2799,Z3742⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4044 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z5177,Z1095,Z1095⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7759 u34 34) u98 98),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 Z475 10),Z4424,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1427 91),(R Z5776 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2438,Z3269⟩,⟨⟨Z707,(R Z4720 u120 120),Z707,Z707⟩,⟨(R u27 Z1566 27),Z7024,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2641 u123 123),Z3509⟩,⟨⟨(R Z827 u72 72),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 Z1934 101),Z7463,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2827,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4138,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5376 u36 36),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z2322 101),Z7811,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3178⟩,⟨⟨(R u91 Z558 91),Z4506,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z5847 u120 120),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u44 Z2454 44),Z3285⟩,⟨⟨Z729,(R (R (R Z4758 u8 8) u36 36) u72 72),Z729,Z729⟩,⟨(R Z1631 u24 24),(R (R Z7132 u34 34) u98 98),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2681,Z3579⟩,⟨⟨Z914,(R (R Z4887 u8 8) u72 72),Z914,Z914⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z7527 u34 34) u98 98),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,Z2867,Z3861⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z4210,(R (R u68 Z192 68) u72 72),(R (R u68 Z192 68) u72 72)⟩,⟨(R Z1329 u25 25),Z5474,(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2369,Z3202⟩,⟨⟨Z651,Z4550,Z651,Z651⟩,⟨Z1518,Z6924,Z1518,Z1518⟩,(R Z2487 u108 108),Z3326⟩,⟨⟨Z768,(R (R Z4793 u8 8) u72 72),Z768,Z768⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7341 u24 24) u88 88),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u101 Z2732 101),Z3649⟩,⟨⟨Z934,Z5021,Z934,Z934⟩,⟨(R u121 Z2106 121),(R (R Z7673 u24 24) u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2946,(R (R Z3976 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4020 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u68 Z1025 68),Z5125,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u44 Z2226 44),(R (R Z7738 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R Z3074 u59 59)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4356 u120 120),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u27 Z1398 27),(R Z5721 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2414,Z3252⟩,⟨⟨Z685,Z4672,Z685,Z685⟩,⟨Z1547,Z6988,Z1547,Z1547⟩,(R Z2592 u98 98),Z3443⟩,⟨⟨Z804,(R (R Z4840 u8 8) u72 72),Z804,Z804⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7425 u24 24) u88 88),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R Z2803 u120 120),Z3747⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4060,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u21 Z1103 21),(R Z5189 u120 120),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z2285 37),(R (R Z7763 u34 34) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u10 Z482 10),Z4448,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1446,(R (R Z5785 u36 36) u120 120),Z1446,Z1446⟩,(R u44 Z2442 44),Z3273⟩,⟨⟨Z717,Z4728,Z717,Z717⟩,⟨(R u91 Z1584 91),Z7053,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2647,Z3519⟩,⟨⟨(R u65 Z859 65),(R (R Z4869 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1941 101),Z7478,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2832,Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4154,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z5431,Z1148,Z1148⟩,⟨Z2342,Z7836,Z2342,Z2342⟩,Z3187⟩,⟨⟨(R u68 Z596 68),Z4524,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1503,(R Z5858 u120 120),Z1503,Z1503⟩,Z2465,Z3296⟩,⟨⟨Z747,(R (R Z4762 u8 8) u72 72),Z747,Z747⟩,⟨Z1645,(R (R Z7136 u34 34) u98 98),Z1645,Z1645⟩,Z2688,Z3596⟩,⟨⟨Z921,(R (R (R Z4898 u8 8) u72 72) u120 120),Z921,Z921⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z7640 u24 24) u88 88),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,Z2876,Z3873⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4250,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1355 u89 89),(R Z5504 u120 120),(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2377,Z3206⟩,⟨⟨Z669,(R (R Z4576 u36 36) u120 120),Z669,Z669⟩,⟨Z1528,Z6931,Z1528,Z1528⟩,(R u121 Z2525 121),Z3373⟩,⟨⟨Z773,(R (R Z4804 u8 8) u72 72),Z773,Z773⟩,⟨(R Z1788 u36 36),(R (R Z7353 u34 34) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2755,Z3665⟩,⟨⟨(R u27 Z947 27),Z5033,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7677 u24 24) u88 88),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 Z2950 57),(R (R Z3984 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4026 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1035 68),Z5146,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u44 Z2233 44),(R (R Z7744 u34 34) u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R Z3100 u123 123)⟩,⟨⟨Z406,Z4376,Z406,Z406⟩,⟨(R u27 Z1403 27),Z5750,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2429 u103 103),(R Z3260 u123 123)⟩,⟨⟨(R u10 Z689 10),Z4688,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1551,(R (R Z6996 u34 34) u98 98),Z1551,Z1551⟩,(R Z2616 u59 59),Z3449⟩,⟨⟨Z813,(R (R Z4846 u8 8) u72 72),Z813,Z813⟩,⟨(R u101 Z1893 101),Z7438,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2807,Z3753⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4108 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1113,Z5211,Z1113,Z1113⟩,⟨(R u101 Z2304 101),Z7783,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z541 91),Z4468,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1476,(R Z5798 u120 120),Z1476,Z1476⟩,(R u44 Z2446 44),Z3277⟩,⟨⟨Z721,(R (R Z4743 u8 8) u72 72),Z721,Z721⟩,⟨(R u91 Z1591 91),(R (R Z7072 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2654,Z3539⟩,⟨⟨Z896,(R (R Z4874 u8 8) u72 72),Z896,Z896⟩,⟨(R u37 Z1962 37),(R (R Z7506 u24 24) u88 88),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R (R Z2856 u103 103) u120 120),Z3828⟩⟩,⟨⟨⟨(R u68 Z176 68),(R Z4174 u120 120),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1193,Z5452,Z1193,Z1193⟩,(R Z2351 u38 38),Z3194⟩,⟨⟨Z621,Z4532,Z621,Z621⟩,⟨Z1507,Z6885,Z1507,Z1507⟩,Z2475,Z3303⟩,⟨⟨Z754,(R (R Z4767 u8 8) u72 72),Z754,Z754⟩,⟨(R Z1654 u88 88),Z7301,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R Z2695 u120 120),Z3615⟩,⟨⟨Z926,(R (R Z4902 u8 8) u72 72),Z926,Z926⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R (R Z7647 u24 24) u34 34) u88 88) u98 98),(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3879⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4288,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1364 27),Z5587,(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2381,Z3210⟩,⟨⟨Z673,Z4596,Z673,Z673⟩,⟨Z1535,Z6941,Z1535,Z1535⟩,Z2541,Z3380⟩,⟨⟨Z778,(R (R Z4810 u8 8) u72 72),Z778,Z778⟩,⟨(R Z1813 u103 103),(R (R Z7359 u34 34) u98 98),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2768,Z3689⟩,⟨⟨(R u91 Z973 91),(R Z5084 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z7689 u34 34) u98 98),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u121 Z2973 121),(R (R Z3992 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4004 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z989,Z5093,Z989,Z989⟩,⟨Z2214,(R (R Z7695 u34 34) u98 98),Z2214,Z2214⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z297 u72 72),Z4312,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u91 Z1381 91),Z5636,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2401,Z3239⟩,⟨⟨(R u10 Z678 10),(R Z4636 u120 120),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1540,(R (R Z6973 u24 24) u88 88),Z1540,Z1540⟩,Z2574,Z3390⟩,⟨⟨Z787,(R (R Z4824 u8 8) u72 72),Z787,Z787⟩,⟨(R u68 Z1863 68),Z7383,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2796,Z3696⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4038 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5174 u120 120),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7755 u34 34) u98 98),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4416,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u91 Z1424 91),(R (R Z5770 u36 36) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2435,Z3266⟩,⟨⟨Z701,(R Z4710 u120 120),Z701,Z701⟩,⟨(R u27 Z1560 27),Z7010,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2630,Z3475⟩,⟨⟨(R Z824 u72 72),(R (R Z4857 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 Z1903 101),(R (R Z7449 u34 34) u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2815,Z3776⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4126,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1140,Z5282,Z1140,Z1140⟩,⟨(R u101 Z2316 101),Z7805,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3173⟩,⟨⟨(R u91 Z554 91),Z4496,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5822,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2451,Z3282⟩,⟨⟨Z726,(R (R Z4755 u8 8) u72 72),Z726,Z726⟩,⟨Z1606,(R (R Z7116 u24 24) u88 88),Z1606,Z1606⟩,Z2665,Z3570⟩,⟨⟨Z910,(R (R Z4884 u8 8) u72 72),Z910,Z910⟩,⟨(R u37 Z1973 37),(R (R Z7522 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2862,Z3858⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z4184,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨(R Z1199 u88 88),(R Z5466 u36 36),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2359,Z3199⟩,⟨⟨Z647,Z4544,Z647,Z647⟩,⟨Z1513,(R (R Z6920 u24 24) u88 88),Z1513,Z1513⟩,(R Z2483 u108 108),(R Z3314 u120 120)⟩,⟨⟨Z760,(R (R Z4781 u8 8) u72 72),Z760,Z760⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7335 u24 24) u88 88),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u37 (R u21 Z2710 21) 37),Z3644⟩,⟨⟨Z931,Z5003,Z931,Z931⟩,⟨(R u121 Z2096 121),(R (R Z7661 u24 24) u88 88),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2940 121),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4014 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1015 u4 4) u24 24),Z5107,(R (R Z1015 u4 4) u24 24),(R (R Z1015 u4 4) u24 24)⟩,⟨(R (R Z2221 u108 108) u123 123),Z7723,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4332 u36 36),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z5713 u36 36) u120 120),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2407,Z3246⟩,⟨⟨(R u10 Z682 10),Z4662,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1544,(R (R Z6979 u24 24) u88 88),Z1544,Z1544⟩,(R Z2588 u98 98),Z3417⟩,⟨⟨Z800,(R (R (R Z4834 u8 8) u72 72) u120 120),Z800,Z800⟩,⟨(R u37 Z1882 37),Z7394,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z2800 u120 120),Z3743⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4046 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1100 21),(R Z5179 u120 120),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2276,(R (R Z7760 u34 34) u98 98),Z2276,Z2276⟩,(R u121 Z3136 121)⟩,⟨⟨(R u10 Z478 10),Z4428,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1428 91),(R (R Z5779 u36 36) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2439,Z3270⟩,⟨⟨Z711,Z4722,Z711,Z711⟩,⟨(R u27 Z1571 27),Z7025,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2642 u123 123),Z3510⟩,⟨⟨(R Z828 u72 72),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 Z1935 101),Z7467,(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z2829,Z3810⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4140,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5377 u36 36),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2325,Z7814,Z2325,Z2325⟩,Z3180⟩,⟨⟨Z560,Z4512,Z560,Z560⟩,⟨Z1500,(R Z5848 u120 120),Z1500,Z1500⟩,Z2455,Z3291⟩,⟨⟨Z732,(R (R Z4759 u8 8) u72 72),Z732,Z732⟩,⟨Z1635,(R (R Z7133 u34 34) u98 98),Z1635,Z1635⟩,Z2682,Z3589⟩,⟨⟨Z916,(R (R Z4888 u8 8) u72 72),Z916,Z916⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7528 u34 34) u98 98),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2870,Z3862⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z4220,(R (R u68 Z193 68) u72 72),(R (R u68 Z193 68) u72 72)⟩,⟨Z1344,Z5479,Z1344,Z1344⟩,Z2371,Z3203⟩,⟨⟨Z665,Z4552,Z665,Z665⟩,⟨Z1519,Z6926,Z1519,Z1519⟩,(R u57 Z2490 57),Z3339⟩,⟨⟨Z770,(R (R (R Z4795 u8 8) u72 72) u120 120),Z770,Z770⟩,⟨Z1765,(R (R Z7343 u34 34) u98 98),Z1765,Z1765⟩,(R u101 Z2734 101),Z3651⟩,⟨⟨Z935,Z5022,Z935,Z935⟩,⟨(R u121 Z2109 121),(R (R Z7674 u24 24) u88 88),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2947 57),(R (R Z3978 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4022 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1029 68),Z5127,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u44 Z2227 44),(R (R Z7739 u34 34) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3089⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4360,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u27 Z1399 27),Z5735,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2415,Z3257⟩,⟨⟨Z686,Z4676,Z686,Z686⟩,⟨Z1548,(R (R Z6992 u34 34) u98 98),Z1548,Z1548⟩,(R Z2593 u98 98),Z3445⟩,⟨⟨Z807,(R (R Z4842 u8 8) u72 72),Z807,Z807⟩,⟨(R u101 Z1890 101),(R (R Z7426 u24 24) u88 88),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2804,Z3749⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4080,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1104 21),Z5190,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z2291 37),(R (R Z7766 u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u10 Z484 10),(R Z4456 u120 120),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1447,(R Z5787 u36 36),Z1447,Z1447⟩,Z2443,Z3274⟩,⟨⟨(R Z718 u74 74),Z4730,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1585 91),(R (R Z7056 u24 24) u88 88),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2648,Z3521⟩,⟨⟨(R u65 Z866 65),(R (R Z4870 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1959 37),Z7482,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2850,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1160 21),Z5432,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2345,Z7839,Z2345,Z2345⟩,Z3188⟩,⟨⟨(R u68 Z608 68),Z4526,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1504,(R Z5869 u120 120),Z1504,Z1504⟩,Z2469,Z3297⟩,⟨⟨Z751,(R (R (R Z4764 u8 8) u72 72) u120 120),Z751,Z751⟩,⟨Z1648,Z7169,Z1648,Z1648⟩,Z2689,Z3599⟩,⟨⟨Z922,(R (R (R Z4899 u8 8) u72 72) u120 120),Z922,Z922⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R (R Z7643 u24 24) u34 34) u88 88) u98 98),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R Z2881 u24 24),Z3874⟩⟩,⟨⟨⟨Z247,Z4264,Z247,Z247⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z5505 u120 120),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2378,Z3207⟩,⟨⟨Z670,(R Z4578 u36 36),Z670,Z670⟩,⟨Z1531,Z6935,Z1531,Z1531⟩,(R u121 Z2529 121),Z3375⟩,⟨⟨Z774,(R (R Z4806 u8 8) u72 72),Z774,Z774⟩,⟨Z1791,(R (R Z7356 u34 34) u98 98),Z1791,Z1791⟩,Z2762,Z3666⟩,⟨⟨(R u27 Z954 27),Z5039,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z7680 u24 24) u88 88),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u57 Z2951 57),(R (R Z3986 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4028 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1037 u88 88),Z5158,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u44 Z2235 44),(R (R Z7745 u34 34) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4380,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1404 27),(R Z5755 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2430 u103 103),(R Z3262 u123 123)⟩,⟨⟨(R u10 Z690 10),Z4692,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1552,(R (R Z6997 u34 34) u98 98),Z1552,Z1552⟩,Z2621,Z3465⟩,⟨⟨Z815,(R (R Z4847 u8 8) u72 72),Z815,Z815⟩,⟨(R u101 Z1898 101),Z7439,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2808,Z3754⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4112,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z5212 u36 36),Z1114,Z1114⟩,⟨(R u101 Z2307 101),Z7785,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3155⟩,⟨⟨(R u91 Z544 91),Z4470,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1477,Z5799,Z1477,Z1477⟩,(R u44 Z2447 44),Z3278⟩,⟨⟨(R Z722 u74 74),(R (R Z4744 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1592 91),(R (R Z7083 u24 24) u88 88),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2656,Z3563⟩,⟨⟨Z898,(R (R Z4876 u8 8) u72 72),Z898,Z898⟩,⟨(R u37 Z1969 37),(R (R Z7507 u24 24) u88 88),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R Z2857 u103 103) u120 120),Z3830⟩⟩,⟨⟨⟨(R u68 Z181 68),(R Z4176 u120 120),(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5460 u120 120),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,(R Z2353 u38 38),Z3195⟩,⟨⟨Z628,Z4536,Z628,Z628⟩,⟨Z1508,Z6886,Z1508,Z1508⟩,Z2476,Z3306⟩,⟨⟨Z755,(R (R Z4776 u8 8) u72 72),Z755,Z755⟩,⟨Z1655,Z7302,Z1655,Z1655⟩,(R Z2698 u120 120),Z3616⟩,⟨⟨Z927,(R (R Z4903 u8 8) u72 72),Z927,Z927⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R (R Z7648 u24 24) u34 34) u88 88) u98 98),(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,(R u121 Z2931 121),Z3880⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4296,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u27 Z1371 27),Z5591,(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2382,Z3211⟩,⟨⟨Z674,(R Z4608 u120 120),Z674,Z674⟩,⟨Z1536,(R (R Z6947 u24 24) u88 88),Z1536,Z1536⟩,Z2542,Z3382⟩,⟨⟨Z780,(R (R Z4811 u8 8) u72 72),Z780,Z780⟩,⟨(R Z1814 u103 103),(R (R Z7361 u34 34) u98 98),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2771,Z3690⟩,⟨⟨(R u91 Z977 91),Z5085,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2170,(R (R Z7691 u34 34) u98 98),Z2170,Z2170⟩,(R u121 Z2974 121),(R (R Z3996 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21607 ok21607)
