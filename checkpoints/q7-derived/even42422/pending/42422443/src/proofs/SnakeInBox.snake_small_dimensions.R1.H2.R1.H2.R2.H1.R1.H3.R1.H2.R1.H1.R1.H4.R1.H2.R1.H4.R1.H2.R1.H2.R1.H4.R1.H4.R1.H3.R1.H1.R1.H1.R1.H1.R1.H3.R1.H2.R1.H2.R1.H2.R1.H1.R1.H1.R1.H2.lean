import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s26507 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1008923977362178134) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 1117009268303659066) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 663630) (lf 127552879132686) (lf 663630) (lf 663630)) (lf 2056439)) (node (node (lf 774704907278172292) (lf 136350985551916) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 129754989961356) (lf 12013748250) (lf 129754989961356) (lf 129754989961356)) (node (lf 123709890977949) (lf 8781695098869074690074) (lf 123709890977949) (lf 123709890977949)) (lf 114852675792889672658419772)) (node (node (lf 120407060603027) (lf 9371810764144247308312) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 7305604282303086018568) (lf 1531963) (lf 1531963)) (node (lf 141302345474257) (lf 120959567364166) (lf 141302345474257) (lf 141302345474257)) (lf 3473717)) (node (node (lf 122606218043535) (lf 963886879764824104) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 120955675049996) (lf 12819226783) (lf 12819226783)) (lf 136904835670185) (lf 17047249022))) (node (node (node (lf 1335443) (lf 1144050657881211000) (lf 1335443) (lf 1335443)) (node (lf 11745419399) (lf 1008923977697722454) (lf 11745419399) (lf 11745419399)) (node (lf 134155184283858) (lf 8560280120191559106574) (lf 134155184283858) (lf 134155184283858)) (lf 8389566517)) (node (node (lf 188435) (lf 13423296570) (lf 188435) (lf 188435)) (node (lf 1466531) (lf 12617932860) (lf 1466531) (lf 1466531)) (node (lf 69825364418639) (lf 130852622024736) (lf 69825364418639) (lf 69825364418639)) (lf 9445872513899808129212)) (node (node (lf 6241361947) (lf 6641602571436743295004) (lf 6241361947) (lf 6241361947)) (node (lf 68723570860085) (lf 127552476479496) (lf 68723570860085) (lf 68723570860085)) (node (lf 8634112179769926238370) (lf 140752253354076) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408231)) (node (node (lf 53328528777241) (lf 1008916279237279788) (lf 53328528777241) (lf 53328528777241)) (node (lf 1153027620231119008) (lf 8117504218126684389388) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 59930498072620) (lf 1008893187278503966))) (node (node (node (lf 9597689991) (lf 98966515908636) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 1117015867118256224) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510272537) (lf 90170288537626) (lf 6510272537) (lf 6510272537)) (lf 974935)) (node (node (lf 14429659287) (lf 16644636792) (lf 14429659287) (lf 14429659287)) (node (lf 1515671) (lf 15839158380) (lf 1515671) (lf 1515671)) (node (lf 1144037465621479638) (lf 8707863089876363362336) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 2105473)) (node (node (lf 121506840682651) (lf 9150449837458353291292) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100906021045) (lf 78074720927756) (lf 139100906021045) (lf 139100906021045)) (node (lf 61029942616135) (lf 8781587036667273412678) (lf 61029942616135) (lf 61029942616135)) (lf 10470121500)) (node (node (lf 1008894837821505688) (lf 8486529189186280128556) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 114912455614601) (lf 9445777877827245113356) (lf 114912455614601) (lf 114912455614601)) (lf 567514583058202670) (lf 109962840858670))) (node (node (node (lf 110512261111941) (lf 138549069316126) (lf 110512261111941) (lf 110512261111941)) (node (lf 3020201997) (lf 9372081019704308629600) (lf 3020201997) (lf 3020201997)) (node (lf 14832853147) (lf 7674737332057157451802) (lf 14832853147) (lf 14832853147)) (lf 17114833147)) (node (node (lf 87971199107208) (lf 139653010145376) (lf 87971199107208) (lf 87971199107208)) (node (lf 4362543129) (lf 1112518865902731368) (lf 4362543129) (lf 4362543129)) (node (lf 6510321745) (lf 8707854084876131860516) (lf 6510321745) (lf 6510321745)) (lf 17249067201)) (node (node (lf 52229017165851) (lf 7895981169550786134046) (lf 52229017165851) (lf 52229017165851)) (node (lf 9298023808194401632412) (lf 9445426597056309575692) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 57731273498665) (lf 9445732879214366670928) (lf 57731273498665) (lf 57731273498665)) (lf 1638539)) (node (node (lf 450388552992464930) (lf 9371954891426951331886) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 1794187) (lf 8191075022739054264334) (lf 1794187) (lf 1794187)) (lf 17248936145) (lf 1008911878976176192)))) (node (node (node (node (lf 1106053) (lf 1035951072684589152) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1008916280579457088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15101206729) (lf 7305757407988951777294) (lf 15101206729) (lf 15101206729)) (lf 2056419)) (node (node (lf 774704907278172292) (lf 14228504622) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11142328850567594819598) (lf 1112518860668239898) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 139103322218653) (lf 9445804907121590779930) (lf 139103322218653) (lf 139103322218653)) (lf 139105067180221)) (node (node (lf 6862900449933387776138) (lf 1026930676404617240) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 8781343808202534502408) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1153045214564942032) (lf 130855172161606) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522871)) (node (node (lf 8191210140627843104918) (lf 8412724196293774934056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 70922862567457) (lf 130851279847436) (lf 70922862567457) (lf 70922862567457)) (lf 893035) (lf 1116999920173121560))) (node (node (node (lf 9463472261) (lf 86871619387416) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 1035953272043389028) (lf 1384489) (lf 1384489)) (node (lf 1761367) (lf 9445732842930482954254) (lf 1761367) (lf 1761367)) (lf 16712114389)) (node (node (lf 14161240211) (lf 136351925076026) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 13959299123) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 4649011904371877330974) (lf 8117459193125526880288) (lf 4649011904371877330974) (lf 4649011904371877330974)) (lf 70927023726687)) (node (node (lf 2214830093) (lf 9150359765465805717532) (lf 2214830093) (lf 2214830093)) (node (lf 35738221977645) (lf 8117459179931387346952) (lf 35738221977645) (lf 35738221977645)) (node (lf 7047258149) (lf 140752387571806) (lf 7047258149) (lf 7047258149)) (lf 3408249)) (node (node (lf 432380750814494744) (lf 1144024268058640428) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 1859779) (lf 9445669791436188024844) (lf 1859779) (lf 1859779)) (lf 15906726117) (lf 1144021518340046878))) (node (node (node (lf 10134610055) (lf 14228357148) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962468488) (lf 8412724221582542372950) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6443155480) (lf 108861986488346) (lf 6443155480) (lf 6443155480)) (lf 2023639)) (node (node (lf 14429708439) (lf 15034122336) (lf 14429708439) (lf 14429708439)) (node (lf 1466519) (lf 15972884590) (lf 1466519) (lf 1466519)) (node (lf 1144036915530088606) (lf 103365099356196) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70927023808609)) (node (node (lf 103914654638221) (lf 1026937273742819356) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557138589) (lf 8190993956846249820172) (lf 106115557138589) (lf 106115557138589)) (node (lf 131407277777063) (lf 9445723866517553774662) (lf 131407277777063) (lf 131407277777063)) (lf 11275427880)) (node (node (lf 1335331) (lf 9372062976718496792620) (lf 1335331) (lf 1335331)) (node (lf 114362699792520) (lf 7305604285601620901902) (lf 114362699792520) (lf 114362699792520)) (lf 17114718439) (lf 1135014320159031342))) (node (node (node (lf 900812293645844612) (lf 14228455464) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7315234829) (lf 9372063008604333998182) (lf 7315234829) (lf 7315234829)) (node (lf 14698569883) (lf 8781541976481743814682) (lf 14698569883) (lf 14698569883)) (lf 17114816747)) (node (node (lf 101165808427144) (lf 139654889193596) (lf 101165808427144) (lf 101165808427144)) (node (lf 8120639513) (lf 8117197971152999383048) (lf 8120639513) (lf 8120639513)) (node (lf 53332555735073) (lf 9445732855025110859812) (lf 53332555735073) (lf 53332555735073)) (lf 141304224555201)) (node (node (lf 88521357615255) (lf 1008916278297755678) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523358271) (lf 8117288045344570212364) (lf 8523358271) (lf 8523358271)) (node (lf 57731206381608) (lf 8707908158857985982556) (lf 57731206381608) (lf 57731206381608)) (lf 14362435670)) (node (node (lf 125905424130211) (lf 7084387492795500675124) (lf 125905424130211) (lf 125905424130211)) (node (lf 6376005711) (lf 9445453619753585475598) (lf 6376005711) (lf 6376005711)) (lf 17248886993) (lf 1135012668542779456)))) (node (node (node (node (lf 1597573) (lf 1135030264486920288) (lf 1597573) (lf 1597573)) (node (lf 6912548903) (lf 8486466149786613104704) (lf 6912548903) (lf 6912548903)) (node (lf 14698586323) (lf 8191246159524894654478) (lf 14698586323) (lf 14698586323)) (lf 1859763)) (node (node (lf 42884040736783) (lf 102266661453876) (lf 42884040736783) (lf 42884040736783)) (node (lf 130854635823270) (lf 16577200160) (lf 130854635823270) (lf 130854635823270)) (node (lf 1135030266232520860) (lf 9445471644047699640352) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304224522429)) (node (node (lf 8043618172539877081226) (lf 1117009266021957656) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126004372998078618) (lf 8117288043145546956808) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214564843680) (lf 127557308317776) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3522875)) (node (node (lf 1318945) (lf 8264952087519248678956) (lf 1318945) (lf 1318945)) (node (lf 141300197744801) (lf 8781496932788888633356) (lf 141300197744801) (lf 141300197744801)) (lf 16846266603) (lf 864776899690758172))) (node (node (node (lf 1105927) (lf 98966247473176) (lf 1105927) (lf 1105927)) (node (lf 10920940896786378440740) (lf 1117019164847833190) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 122609976631447) (lf 9445795893325266255886) (lf 122609976631447) (lf 122609976631447)) (lf 16980549813)) (node (node (lf 1879244818) (lf 123158187999296) (lf 1879244818) (lf 1879244818)) (node (lf 846777897163571364) (lf 14765416540) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123710025195679) (lf 8191291205416773091360) (lf 123710025195679) (lf 123710025195679)) (lf 141304358756543)) (node (node (lf 51129505521677) (lf 8264925057125391384604) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311901) (lf 8781587002582412951560) (lf 68723839311901) (lf 68723839311901)) (node (lf 134705812644005) (lf 130857722298476) (lf 134705812644005) (lf 134705812644005)) (lf 3375485)) (node (node (lf 106113677910169) (lf 8265105209906579554348) (lf 106113677910169) (lf 106113677910169)) (node (lf 56080328089606) (lf 8781641047976964751372) (lf 56080328089606) (lf 56080328089606)) (lf 16980484325) (lf 1135014319756378152))) (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (node (lf 3959791651) (lf 9150621006130030886998) (lf 3959791651) (lf 3959791651)) (node (lf 6376104027) (lf 127553684439066) (lf 6376104027) (lf 6376104027)) (lf 113643749955258445950943288)) (node (node (lf 18143619768329) (lf 17047388286) (lf 18143619768329) (lf 18143619768329)) (node (lf 1368215) (lf 1112510067527876678) (lf 1368215) (lf 1368215)) (node (lf 70925010329693) (lf 122056797306916) (lf 70925010329693) (lf 70925010329693)) (lf 70926889590849)) (node (node (lf 846764701413228684) (lf 9150593952646429409308) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139101174472861) (lf 6936669403027247153164) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407143297191) (lf 9445777909713082318918) (lf 131407143297191) (lf 131407143297191)) (lf 11678081070)) (node (node (lf 1017911383462019235) (lf 1008916279371497518) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 127557309112456) (lf 8707556835206096961550) (lf 127557309112456) (lf 127557309112456)) (lf 131407411994799) (lf 1135014320561684532))) (node (node (node (lf 1155211) (lf 136350717116456) (lf 1155211) (lf 1155211)) (node (lf 59927477723149) (lf 12013633548) (lf 59927477723149) (lf 59927477723149)) (node (lf 68725987057693) (lf 8781587012478017601562) (lf 68725987057693) (lf 68725987057693)) (lf 16846119099)) (node (node (lf 261225272941174802) (lf 9371648634557661675544) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 16711622837) (lf 5682236760618164142088) (lf 16711622837) (lf 16711622837)) (node (lf 8657838113) (lf 114361826410556) (lf 8657838113) (lf 8657838113)) (lf 9482770506747171569856)) (node (node (lf 88521357582479) (lf 8412490009113151242280) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341855) (lf 7674584201973245181964) (lf 8523341855) (lf 8523341855)) (node (lf 15638257833) (lf 9445795942803289505896) (lf 15638257833) (lf 15638257833)) (lf 15301959780)) (node (node (lf 95119098552453) (lf 8265006135112823734324) (lf 95119098552453) (lf 95119098552453)) (node (lf 7449731143) (lf 7674584203072756809742) (lf 7449731143) (lf 7449731143)) (lf 140753327947984) (lf 14228717763)))) (node (node (node (node (lf 1597575) (lf 1135033563021803622) (lf 1597575) (lf 1597575)) (node (lf 11342766215) (lf 9371954901322555981888) (lf 11342766215) (lf 11342766215)) (node (lf 14698569875) (lf 9445624756539425865742) (lf 14698569875) (lf 14698569875)) (lf 8389599349)) (node (node (lf 95667109314694) (lf 117659824472116) (lf 95667109314694) (lf 95667109314694)) (node (lf 434227) (lf 11006271524) (lf 434227) (lf 434227)) (node (lf 69825498701911) (lf 120957017227296) (lf 69825498701911) (lf 69825498701911)) (lf 139104127525053)) (node (node (lf 33537319477275) (lf 8264898035527627112476) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026781) (lf 108860778528776) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772459235) (lf 122060555403356) (lf 15772459235) (lf 15772459235)) (lf 3408215)) (node (node (lf 35736342749209) (lf 8265006130714777223212) (lf 35736342749209) (lf 35736342749209)) (node (lf 869299194305118368) (lf 8560181039900245147660) (lf 869299194305118368) (lf 869299194305118368)) (lf 1941613) (lf 116561320050716))) (node (node (node (lf 4764803079) (lf 125354526933016) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402149) (lf 1026938377012543574) (lf 128104447402149) (lf 128104447402149)) (node (lf 1108003719927611542) (lf 7674566195271317061658) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9298276040562678857908)) (node (node (lf 2080579607) (lf 1736904) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123072213014) (lf 15570108467) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699612375) (lf 8560280130087163756576) (lf 140202699612375) (lf 140202699612375)) (lf 9445881521099734106302)) (node (node (lf 6241624093) (lf 9297969746852769595420) (lf 6241624093) (lf 6241624093)) (node (lf 106115557187765) (lf 8781713103371979554824) (lf 106115557187765) (lf 106115557187765)) (node (lf 1062977070778040484) (lf 8560181066288524214332) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3359103)) (node (node (lf 123705863938201) (lf 8486511174787770613804) (lf 123705863938201) (lf 123705863938201)) (node (lf 963880284776317062) (lf 8781650055176219508748) (lf 963880284776317062) (lf 963880284776317062)) (lf 1135037413930598572) (lf 1135001673426501676))) (node (node (node (lf 21991843241990) (lf 117658348077086) (lf 21991843241990) (lf 21991843241990)) (node (lf 58278008946722) (lf 9150621011627589025888) (lf 58278008946722) (lf 58278008946722)) (node (lf 6376087579) (lf 7305757414586021543962) (lf 6376087579) (lf 6376087579)) (lf 1121531563521933496)) (node (node (lf 2214797321) (lf 138552827412566) (lf 2214797321) (lf 2214797321)) (node (lf 1515577) (lf 990906279244038224) (lf 1515577) (lf 1515577)) (node (lf 6510338081) (lf 140748495257636) (lf 6510338081) (lf 6510338081)) (lf 141304359002305)) (node (node (lf 990895282651873420) (lf 9150611967044938924060) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100905906333) (lf 8191048000041778364428) (lf 139100905906333) (lf 139100905906333)) (node (lf 9076870068535266164902) (lf 8781641085360360095824) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 12483387450)) (node (node (lf 55528357437477) (lf 1008922876441264174) (lf 55528357437477) (lf 55528357437477)) (node (lf 7114276942) (lf 87970459942926) (lf 7114276942) (lf 7114276942)) (lf 17248936173) (lf 1135014320964337722))) (node (node (node (lf 229389) (lf 13423181868) (lf 229389) (lf 229389)) (node (lf 130304812884109) (lf 1112516660705427468) (lf 130304812884109) (lf 130304812884109)) (node (lf 68175962783772) (lf 8707863086577828479002) (lf 68175962783772) (lf 68175962783772)) (lf 70926889492573)) (node (node (lf 405355854314037266) (lf 7084360455804573614104) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 12416524441) (lf 7305550239107557474312) (lf 12416524441) (lf 12416524441)) (node (lf 123710025212065) (lf 129754989428796) (lf 123710025212065) (lf 123710025212065)) (lf 3457321)) (node (node (lf 122608365609119) (lf 954865386858692648) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114341567) (lf 8781388846397831544844) (lf 17114341567) (lf 17114341567)) (lf 136904835899561) (lf 16644595832)) (node (node (lf 99517413499013) (lf 954868686601584698) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449731087) (lf 108861181181966) (lf 7449731087) (lf 7449731087)) (lf 2056437) (lf 117661972848726))))) (node (node (node (node (node (lf 286727) (lf 1117010368419266646) (lf 286727) (lf 286727)) (node (lf 8412526040113757855906) (lf 9298167921729048674362) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6443114574) (lf 129751902421006) (lf 6443114574) (lf 6443114574)) (lf 2023651)) (node (node (lf 85771370446980) (lf 138550008840236) (lf 85771370446980) (lf 85771370446980)) (node (lf 1062952877763625100) (lf 16577151002) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510733455517) (lf 9445777885523826507802) (lf 121510733455517) (lf 121510733455517)) (lf 114852675792889672658288700)) (node (node (lf 120409073885339) (lf 116561655562264) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124059) (lf 8191047997842755108872) (lf 4094124059) (lf 4094124059)) (node (lf 123709890896033) (lf 122059079008326) (lf 123709890896033) (lf 123709890896033)) (lf 3522869)) (node (node (lf 122608365592719) (lf 1008922876038610984) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325167) (lf 122055186694156) (lf 17114325167) (lf 17114325167)) (lf 9150634525732254580904) (lf 116561320017944))) (node (node (node (lf 1597587) (lf 1144052853146370172) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 1117010368754810966) (lf 15503581351) (lf 15503581351)) (node (lf 16376307922) (lf 8707854072781503954958) (lf 16376307922) (lf 16376307922)) (lf 7852564533)) (node (node (lf 221203) (lf 14228602938) (lf 221203) (lf 221203)) (node (lf 1466515) (lf 16577429564) (lf 1466515) (lf 1466515)) (node (lf 69825364418591) (lf 140748226822176) (lf 69825364418591) (lf 69825364418591)) (lf 9335178535360133824700)) (node (node (lf 33537051025421) (lf 6862963500321660567580) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064438813) (lf 129751499767816) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 127558247841886) (lf 1876069) (lf 1876069)) (lf 3539303)) (node (node (lf 53330676293661) (lf 1026930677746794540) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620096901280) (lf 8191291194421656813580) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 68177036656684) (lf 1116979578335592478))) (node (node (node (lf 10134560903) (lf 102265050841116) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160329) (lf 1135030265627770976) (lf 128105521160329) (lf 128105521160329)) (node (lf 8120885273) (lf 7674584209669826576410) (lf 8120885273) (lf 8120885273)) (lf 2040055)) (node (node (lf 10671546515) (lf 16913072252) (lf 10671546515) (lf 10671546515)) (node (lf 2023609) (lf 16577822828) (lf 2023609) (lf 2023609)) (node (lf 1008928926708973726) (lf 9445732852826087604256) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70927023841401)) (node (node (lf 103914386186381) (lf 9298023790048298139676) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399599773) (lf 7305550241306580729868) (lf 103916399599773) (lf 103916399599773)) (node (lf 108203214782563847118798886) (lf 9445669823322025230406) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 13087506460)) (node (node (lf 1008911880453079196) (lf 9150611975841031946284) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 128106595147913) (lf 5903651735997144842254) (lf 128106595147913) (lf 128106595147913)) (lf 16040943847) (lf 116559910625326))) (node (node (node (lf 110512261243017) (lf 139648580960286) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315234853) (lf 9298276031209849946212) (lf 7315234853) (lf 7315234853)) (node (lf 14967070931) (lf 8191246166121964421146) (lf 14967070931) (lf 14967070931)) (lf 16980599019)) (node (node (lf 101165808427158) (lf 136354743648356) (lf 101165808427158) (lf 101165808427158)) (node (lf 8120705081) (lf 1153049059969204328) (lf 8120705081) (lf 8120705081)) (node (lf 8657838173) (lf 9445723847825856102436) (lf 8657838173) (lf 8657838173)) (lf 141304358772929)) (node (node (lf 52229017165839) (lf 8264916051025648255006) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298010295745849426076) (lf 87970325725196) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 66527500754985) (lf 8707863122861712195676) (lf 66527500754985) (lf 66527500754985)) (lf 1638595)) (node (node (lf 450388552992489509) (lf 8486529190285791756334) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 1925259) (lf 8560009904213916385294) (lf 1925259) (lf 1925259)) (lf 17248919785) (lf 1008913531800387648)))) (node (node (node (node (lf 1138821) (lf 1117015862219309152) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855876) (lf 1026930679088971840) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15034097864) (lf 8117414147233648443406) (lf 15034097864) (lf 15034097864)) (lf 2056403)) (node (node (lf 1171471) (lf 123156980039726) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 10737836064) (lf 131403384938639) (lf 131403384938639)) (node (lf 139103053717661) (lf 90170691190816) (lf 139103053717661) (lf 139103053717661)) (lf 139105067049149)) (node (node (lf 8043492070650799079562) (lf 1117002668952191000) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1126004373065261234) (lf 9445426594857286320136) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1013431976714698912) (lf 140750776959046) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3359035)) (node (node (lf 8191210140627843104910) (lf 900815594528817196) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11806492703664705601592) (lf 140746884644876) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 909419) (lf 1134990678310223896))) (node (node (node (lf 11074084997) (lf 92369177608216) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 1117018065336205412) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376054855) (lf 8707908115977032499214) (lf 6376054855) (lf 6376054855)) (lf 16712114357)) (node (node (lf 945853788618670227) (lf 138550948364346) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103916265447589) (lf 13960110160) (lf 103916265447589) (lf 103916265447589)) (node (lf 4649011904371608895518) (lf 8707755003485306273824) (lf 4649011904371608895518) (lf 4649011904371608895518)) (lf 69827243663455)) (node (node (lf 4093911069) (lf 9297933718055750565916) (lf 4093911069) (lf 4093911069)) (node (lf 35738221977629) (lf 9445624753240890982408) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315693605) (lf 129757942218856) (lf 7315693605) (lf 7315693605)) (lf 3449251)) (node (node (lf 88521357631641) (lf 1008922876307046444) (lf 88521357631641) (lf 88521357631641)) (node (lf 1630279) (lf 8191345237617185357836) (lf 1630279) (lf 1630279)) (lf 16980484331) (lf 878307491728326696))) (node (node (node (lf 11208351879) (lf 123155772080156) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962452104) (lf 8486511197877514797142) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 65977140822040) (lf 114359544709146) (lf 65977140822040) (lf 65977140822040)) (lf 8121131113)) (node (node (lf 14429642887) (lf 15302557796) (lf 14429642887) (lf 14429642887)) (node (lf 1564839) (lf 17181335680) (lf 1564839) (lf 1564839)) (node (lf 1843297) (lf 108862657576996) (lf 1843297) (lf 1843297)) (lf 70927023808577)) (node (node (lf 121506840682637) (lf 1135023664799907868) (lf 121506840682637) (lf 121506840682637)) (node (lf 139101174472885) (lf 8781289767206029213708) (lf 139101174472885) (lf 139101174472885)) (node (lf 128108608413863) (lf 8560289158177139441734) (lf 128108608413863) (lf 128108608413863)) (lf 13087604776)) (node (node (lf 303139) (lf 9372080991117006307372) (lf 303139) (lf 303139)) (node (lf 1044949476249747592) (lf 7674539167076483022862) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16040911023) (lf 1144009972192886830))) (node (node (node (lf 7379454317793297612932) (lf 117659019165736) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538124849165) (lf 9127223304) (lf 33538124849165) (lf 33538124849165)) (node (lf 16846119067) (lf 9445624763136495632410) (lf 16846119067) (lf 16846119067)) (lf 17114816731)) (node (node (lf 1269787) (lf 6420169582758764707864) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 8190984947447971807240) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313249) (lf 9445777891021384646692) (lf 70925010313249) (lf 70925010313249)) (lf 17249018049)) (node (node (lf 88521357615247) (lf 1117009266424610846) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228341807) (lf 8191075021639542636556) (lf 4228341807) (lf 4228341807)) (node (lf 65977744916520) (lf 8781695135152958406748) (lf 65977744916520) (lf 65977744916520)) (lf 14362894422)) (node (node (lf 99517413499043) (lf 8264979113515059462196) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449747535) (lf 90169483231246) (lf 7449747535) (lf 7449747535)) (lf 140753462198504) (lf 1135014321366990912)))) (node (node (node (node (lf 1138823) (lf 1144037463741677664) (lf 1138823) (lf 1138823)) (node (lf 6912598055) (lf 9371909865326282195008) (lf 6912598055) (lf 6912598055)) (node (lf 14295916691) (lf 8560181040999756775438) (lf 14295916691) (lf 14295916691)) (lf 1728691)) (node (node (lf 351306061715726342) (lf 105565196386356) (lf 351306061715726342) (lf 351306061715726342)) (node (lf 130853629116558) (lf 1112497970349654048) (lf 130853629116558) (lf 130853629116558)) (node (lf 1135028616763703452) (lf 103364830920736) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139104664527069)) (node (node (lf 1286173) (lf 1135023664531472408) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 90169080578056) (lf 1548349) (lf 1548349)) (node (lf 1153045214430625952) (lf 129756331606096) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3375425)) (node (node (lf 18144022470681) (lf 9297969755648862617644) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557171361) (lf 7674737324360576057356) (lf 106115557171361) (lf 106115557171361)) (lf 16040943843) (lf 109961632899100))) (node (node (node (lf 1006706695) (lf 102264782405656) (lf 1006706695) (lf 1006706695)) (node (lf 89464347826474012186542088) (lf 1135043458961997944) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 122609976533143) (lf 9445804900524521013262) (lf 122609976533143) (lf 122609976533143)) (lf 16443547861)) (node (node (lf 3489857554) (lf 136352327729216) (lf 3489857554) (lf 3489857554)) (node (lf 1098981675520925874) (lf 16577691740) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 140202833862871) (lf 8781587015776552484896) (lf 140202833862871) (lf 140202833862871)) (lf 140204578824415)) (node (node (lf 51131384602653) (lf 6862999529118679597084) (lf 51131384602653) (lf 51131384602653)) (node (lf 33538661785629) (lf 8560280116893024223240) (lf 33538661785629) (lf 33538661785629)) (node (lf 134706081079461) (lf 140753327095916) (lf 134706081079461) (lf 134706081079461)) (lf 3391869)) (node (node (lf 123705863954585) (lf 8412679162496524402732) (lf 123705863954585) (lf 123705863954585)) (node (lf 127008023060679) (lf 9445723834631716569100) (lf 127008023060679) (lf 127008023060679)) (lf 15906676909) (lf 837764098019508268))) (node (node (node (lf 1122313) (lf 139648446742556) (lf 1122313) (lf 1122313)) (node (lf 31888924573730) (lf 9298194958719975735382) (lf 31888924573730) (lf 31888924573730)) (node (lf 6241869907) (lf 129752707727386) (lf 6241869907) (lf 6241869907)) (lf 1153058410315284712)) (node (node (lf 2214797321) (lf 123159664394326) (lf 2214797321) (lf 2214797321)) (node (lf 2023591) (lf 1112511167039520838) (lf 2023591) (lf 2023591)) (node (lf 53332690051105) (lf 127554355527716) (lf 53332690051105) (lf 53332690051105)) (lf 70926889394241)) (node (node (lf 990879889489084556) (lf 9298167905236374257692) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 103915996946589) (lf 7305604284502109274124) (lf 103915996946589) (lf 103915996946589)) (node (lf 9076870068535266394310) (lf 8781713137456840015942) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 13087653934)) (node (node (lf 1351717) (lf 1026930677881012270) (lf 1351717) (lf 1351717)) (node (lf 745551) (lf 8781343811501069385742) (lf 745551) (lf 745551)) (lf 140203773485231) (lf 1144021519816441908))) (node (node (node (lf 1171595) (lf 98967589650476) (lf 1171595) (lf 1171595)) (node (lf 103915460010125) (lf 16577036300) (lf 103915460010125) (lf 103915460010125)) (node (lf 68176164135002) (lf 8707854079378573721626) (lf 68176164135002) (lf 68176164135002)) (lf 9372081034554964132026)) (node (node (lf 405340461017030674) (lf 8412471985918548705304) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 12953526441) (lf 5903597689503081414664) (lf 12953526441) (lf 12953526441)) (node (lf 70925010214945) (lf 120958896275516) (lf 70925010214945) (lf 70925010214945)) (lf 3547567)) (node (node (lf 122606352326807) (lf 6641611585233067819048) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575611) (lf 8117306059743079727116) (lf 12953575611) (lf 12953575611)) (lf 16712016101) (lf 15302418532)) (node (node (lf 125905692598437) (lf 9298023803242437673012) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302181903) (lf 8191093037137563779086) (lf 5302181903) (lf 5302181903)) (lf 1007715) (lf 123158725681248)))) (node (node (node (node (lf 1204363) (lf 1135043454868357240) (lf 1204363) (lf 1204363)) (node (lf 15503532199) (lf 123159531028576) (lf 15503532199) (lf 15503532199)) (node (lf 8043744303020015894674) (lf 8117504219226196017166) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121131109)) (node (node (lf 95668115988618) (lf 123157382692916) (lf 95668115988618) (lf 95668115988618)) (node (lf 483379) (lf 12013830180) (lf 483379) (lf 483379)) (node (lf 53332690001951) (lf 122056528871456) (lf 53332690001951) (lf 53332690001951)) (lf 9445872513900345131228)) (node (node (lf 51129505521691) (lf 8412471988117571960860) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311931) (lf 114358336749576) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772475619) (lf 127558113624156) (lf 15772475619) (lf 15772475619)) (lf 3514795)) (node (node (lf 53328528793625) (lf 9150449846254446313516) (lf 53328528793625) (lf 53328528793625)) (node (lf 1153027620231151800) (lf 8707754992490189996044) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 68726792478765) (lf 1134992877333479452))) (node (node (node (lf 4764852231) (lf 86871887822876) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402121) (lf 1117010369560117334) (lf 128104447402121) (lf 128104447402121)) (node (lf 1108007568553853078) (lf 8117288053041151606810) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 991351)) (node (node (lf 10268893331) (lf 15034024032) (lf 10268893331) (lf 10268893331)) (node (lf 1515699) (lf 15570722920) (lf 1515699) (lf 1515699)) (node (lf 122610245099679) (lf 8707854082677108604960) (lf 122610245099679) (lf 122610245099679)) (lf 9445881521099733975230)) (node (node (lf 51131384569869) (lf 7084387479601361141788) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187757) (lf 9445795890026731372552) (lf 106115557187757) (lf 106115557187757)) (node (lf 1099005867797004452) (lf 8781541995173441486908) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3383707)) (node (node (lf 123708011454621) (lf 9150593961442522431532) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035937878814244998) (lf 9445732841830971326476) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1957999) (lf 1144008872681259052))) (node (node (node (lf 2684551177) (lf 123155906297886) (lf 2684551177) (lf 2684551177)) (node (lf 58278008963106) (lf 9371981940512506298464) (lf 58278008963106) (lf 58278008963106)) (node (lf 14967087323) (lf 8117414153830718210074) (lf 14967087323) (lf 14967087323)) (lf 1153058410315186360)) (node (node (lf 88520954929289) (lf 139652339056726) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543157) (lf 1153035865829670992) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329681) (lf 7674737337554715590692) (lf 70925010329681) (lf 70925010329681)) (lf 17249067257)) (node (node (lf 990895282853224588) (lf 9150620974244193681436) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 7084401006900703232156) (lf 8559982881516640485388) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9076870067985174806694) (lf 9445723872015111913552) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 13087752250)) (node (node (lf 55528894308389) (lf 1144030865262624814) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794243) (lf 6936696425724523053070) (lf 1794243) (lf 1794243)) (lf 16040960209) (lf 1144016569262653498))) (node (node (node (lf 360461) (lf 14228488236) (lf 360461) (lf 360461)) (node (lf 103365704188044) (lf 1112518859728715788) (lf 103365704188044) (lf 103365704188044)) (node (lf 68176164134940) (lf 8781650062872800903194) (lf 68176164134940) (lf 68176164134940)) (lf 70926889492541)) (node (node (lf 87421711769747) (lf 7084387477402337886232) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622825) (lf 7674485120582419595272) (lf 16711622825) (lf 16711622825)) (node (lf 141302345490641) (lf 130854501072956) (lf 141302345490641) (lf 141302345490641)) (lf 3522857)) (node (node (lf 87421577519247) (lf 1026930677478359080) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325103) (lf 103363488743436) (lf 12819325103) (lf 12819325103)) (lf 16712016073) (lf 16912572540)) (node (node (lf 125906229502117) (lf 8265006138411358617658) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712209) (lf 114358739402766) (lf 1712209) (lf 1712209)) (lf 2007267) (lf 123159530528864))))) (node (node (node (node (node (lf 286739) (lf 1144031966183538774) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 116561655889984) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6443114574) (lf 130851414065166) (lf 6443114574) (lf 6443114574)) (lf 2023635)) (node (node (lf 94567463469188) (lf 139649520484396) (lf 94567463469188) (lf 94567463469188)) (node (lf 1433647) (lf 936847139119169562) (lf 1433647) (lf 1433647)) (node (lf 139103322218709) (lf 8781713113267584204826) (lf 139103322218709) (lf 139103322218709)) (lf 141304224768221)) (node (node (lf 120407194820755) (lf 963880281621315608) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178124558541550665754) (lf 8559982879317617229832) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345474209) (lf 127556637229126) (lf 141302345474209) (lf 141302345474209)) (lf 3359031)) (node (node (lf 7010483411371519295630) (lf 1026937274548125736) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325151) (lf 127552744914956) (lf 17114325151) (lf 17114325151)) (lf 1925227) (lf 963877532842246168))) (node (node (node (lf 1597603) (lf 1144052856904466556) (lf 1597603) (lf 1597603)) (node (lf 15503515783) (lf 1144031966519083094) (lf 15503515783) (lf 15503515783)) (node (lf 134155184283858) (lf 8707863079980758712334) (lf 134155184283858) (lf 134155184283858)) (lf 16980582645)) (node (node (lf 10403111059) (lf 123157785346106) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 13289021510) (lf 1482805) (lf 1482805)) (node (lf 4649011904371877396558) (lf 8117414157129253093408) (lf 4649011904371877396558) (lf 4649011904371877396558)) (lf 9445872510601273245884)) (node (node (lf 51129237069837) (lf 954857689471877148) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860077) (lf 130851011411976) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315726437) (lf 129757271130206) (lf 7315726437) (lf 7315726437)) (lf 3482023)) (node (node (lf 53330676293657) (lf 1035937877001551916) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630403) (lf 8560226075896518934540) (lf 1630403) (lf 1630403)) (lf 558506284292014124) (lf 1134993976845107230))) (node (node (node (lf 11208302727) (lf 105563585773596) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468516) (lf 1135032464651026532) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8120967193) (lf 8707601877799440515098) (lf 8120967193) (lf 8120967193)) (lf 2089207)) (node (node (lf 14429642899) (lf 17047289982) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 15972810803) (lf 1564851) (lf 1564851)) (node (lf 1144037465621479582) (lf 8707908125872637149216) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 70927023841377)) (node (node (lf 121506572230797) (lf 9371810766343270563868) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021037) (lf 7674485122781442850828) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108608643271) (lf 8560280150977884684358) (lf 128108608643271) (lf 128108608643271)) (lf 10604339230)) (node (node (lf 1008911880453079192) (lf 9371972904725949218860) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128107132035209) (lf 84671925010446) (lf 128107132035209) (lf 128107132035209)) (lf 17114718443) (lf 1035935128356700206))) (node (node (node (lf 756688309476966532) (lf 102265856147496) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4094009357) (lf 9372063007504822370404) (lf 4094009357) (lf 4094009357)) (node (lf 16846151899) (lf 8560181047596826542106) (lf 16846151899) (lf 16846151899)) (lf 16980599003)) (node (node (lf 101165338640520) (lf 138555109113976) (lf 101165338640520) (lf 101165338640520)) (node (lf 3825541145) (lf 76974940848136) (lf 3825541145) (lf 3825541145)) (node (lf 6510321697) (lf 8707863092075386617892) (lf 6510321697) (lf 6510321697)) (lf 141304224751841)) (node (node (lf 52228882915343) (lf 9371720695450234617886) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808193998979228) (lf 6936696424625011425292) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 66527500738601) (lf 8781650099156684619868) (lf 66527500738601) (lf 66527500738601)) (lf 1736843)) (node (node (lf 95119098552483) (lf 9150611976940543574062) (lf 95119098552483) (lf 95119098552483)) (node (lf 128657491771530) (lf 8707583856803861233678) (lf 128657491771530) (lf 128657491771530)) (lf 15906709713) (lf 1035935129564659776)))) (node (node (node (node (lf 1204357) (lf 1117015865977405536) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1117002671636545600) (lf 1368103) (lf 1368103)) (node (lf 49483795292178) (lf 8560136005003482988558) (lf 49483795292178) (lf 49483795292178)) (lf 2056371)) (node (node (lf 42882966872070) (lf 136351119769646) (lf 42882966872070) (lf 42882966872070)) (node (lf 131404458745999) (lf 12013797408) (lf 131404458745999) (lf 131404458745999)) (node (lf 1135030266232520916) (lf 7674584212968361459744) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304224719069)) (node (node (lf 8043618172539944263818) (lf 963886878691082264) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9224227824150620029082) (lf 87970057289736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564941984) (lf 120960238452816) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3440955)) (node (node (lf 8191210140627843072142) (lf 6862999537914772619308) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788228421268288241696) (lf 7305757406889440149516) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16040960235) (lf 774704907143184412))) (node (node (node (lf 11074117765) (lf 94568200896536) (lf 11074117765) (lf 11074117765)) (node (lf 31338833158153) (lf 1135032463845720164) (lf 31338833158153) (lf 31338833158153)) (node (lf 103367511432038389123694614) (lf 8781695092272004923406) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16980549861)) (node (node (lf 3557007385) (lf 13423345728) (lf 3557007385) (lf 3557007385)) (node (lf 134702591025317) (lf 13959618640) (lf 134702591025317) (lf 134702591025317)) (node (lf 123710025195735) (lf 9445624766435030515744) (lf 123710025195735) (lf 123710025195735)) (lf 115457138711704186634616894)) (node (node (lf 6241394717) (lf 9371720694350722990108) (lf 6241394717) (lf 6241394717)) (node (lf 68723839311925) (lf 8117504215927661133832) (lf 68723839311925) (lf 68723839311925)) (node (lf 107598678076773038304280612) (lf 130857453863016) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473785)) (node (node (lf 106113677910173) (lf 1026937274816561196) (lf 106113677910173) (lf 106113677910173)) (node (lf 56080865017927) (lf 8560280119092047478796) (lf 56080865017927) (lf 56080865017927)) (lf 15906726061) (lf 1008913530189774888))) (node (node (node (lf 13355835527) (lf 125354795368476) (lf 13355835527) (lf 13355835527)) (node (lf 3959808045) (lf 9150593984532266614870) (lf 3959808045) (lf 3959808045)) (node (lf 8053850136) (lf 120956614574106) (lf 8053850136) (lf 8053850136)) (lf 8658034793)) (node (node (lf 7895918115861830975622) (lf 16644735096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564823) (lf 936857586157355078) (lf 1564823) (lf 1564823)) (node (lf 6510338141) (lf 114360215797796) (lf 6510338141) (lf 6510338141)) (lf 70927023611969)) (node (node (lf 121508719763613) (lf 9371909845535072895004) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557073053) (lf 5903651734897633214476) (lf 106115557073053) (lf 106115557073053)) (node (lf 131407143526599) (lf 8781650087062056714310) (lf 131407143526599) (lf 131407143526599)) (lf 11543863340)) (node (node (lf 11208532131) (lf 8412580084404233699374) (lf 11208532131) (lf 11208532131)) (node (lf 127556839325832) (lf 8191048001141289992206) (lf 127556839325832) (lf 127556839325832)) (lf 17114718383) (lf 116561320247348))) (node (node (node (lf 900812294652502150) (lf 125355600674856) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59927477723173) (lf 12013600776) (lf 59927477723173) (lf 59927477723173)) (node (lf 9224371956933029675162) (lf 8117504225823265783834) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114816699)) (node (node (lf 32437673631771) (lf 7084252369413516525592) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622761) (lf 8707493781512778776584) (lf 12416622761) (lf 12416622761)) (node (lf 8657838161) (lf 9445795905419894161444) (lf 8657838161) (lf 8657838161)) (lf 141303956119745)) (node (node (lf 105014166282395) (lf 900814494748737576) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341791) (lf 9445453618654073847820) (lf 4228341791) (lf 4228341791)) (node (lf 16712016103) (lf 8781713149551467921500) (lf 16712016103) (lf 16712016103)) (lf 15033524320)) (node (node (lf 125906229436579) (lf 9297996781644673400884) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436465167) (lf 6936714440123032567822) (lf 5436465167) (lf 5436465167)) (lf 140753462198480) (lf 1144019867797536832)))) (node (node (node (node (lf 1204359) (lf 1135032463510175844) (lf 1204359) (lf 1204359)) (node (lf 11342766243) (lf 9150593972437638709312) (lf 11342766243) (lf 11342766243)) (node (lf 14698602707) (lf 8707754993589701623822) (lf 14698602707) (lf 14698602707)) (lf 9224480056518695862450)) (node (node (lf 96217938911367) (lf 13423247412) (lf 96217938911367) (lf 96217938911367)) (node (lf 130854635823246) (lf 1062947929088426016) (lf 130854635823246) (lf 130854635823246)) (node (lf 1135030266232471708) (lf 108862389141536) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 139104664527037)) (node (node (lf 2214830107) (lf 8486466127796380549144) (lf 2214830107) (lf 2214830107)) (node (lf 35738222026805) (lf 8191093033839028895752) (lf 35738222026805) (lf 35738222026805)) (node (lf 6913040483) (lf 130855843250256) (lf 6913040483) (lf 6913040483)) (lf 3522881)) (node (node (lf 35736342749213) (lf 7084387488397454164012) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197728417) (lf 8117459182130410602508) (lf 141300197728417) (lf 141300197728417)) (lf 16846282987) (lf 109964250284060))) (node (node (node (lf 1543577607) (lf 13423018008) (lf 1543577607) (lf 1543577607)) (node (lf 10920940896786378440712) (lf 1144050658216755320) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1108007568553951430) (lf 87971265249306) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16443547829)) (node (node (lf 3489890322) (lf 138551351017536) (lf 3489890322) (lf 3489890322)) (node (lf 1098979476296319140) (lf 14899634270) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123710025162911) (lf 9445669802431304302624) (lf 123710025162911) (lf 123710025162911)) (lf 140203773386943)) (node (node (lf 4093878285) (lf 7084360458003596869660) (lf 4093878285) (lf 4093878285)) (node (lf 68723570810925) (lf 8707863076682223829000) (lf 68723570810925) (lf 68723570810925)) (node (lf 1099008067021611234) (lf 140753461313646) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3416479)) (node (node (lf 123708011454623) (lf 9371909854331165917228) (lf 123708011454623) (lf 123708011454623)) (node (lf 127008023044231) (lf 8560289126291302236172) (lf 127008023044231) (lf 127008023044231)) (lf 16980484269) (lf 109962706640940))) (node (node (node (lf 1610686470) (lf 102265185058846) (lf 1610686470) (lf 1610686470)) (node (lf 58277203640354) (lf 9371981935014948159574) (lf 58277203640354) (lf 58277203640354)) (node (lf 8255152219) (lf 130852219371546) (lf 8255152219) (lf 8255152219)) (lf 9445854497302812360888)) (node (node (lf 270361) (lf 125358687682646) (lf 270361) (lf 270361)) (node (lf 2023575) (lf 1062958375723958342) (lf 2023575) (lf 2023575)) (node (lf 6510338129) (lf 129753378816036) (lf 6510338129) (lf 6510338129)) (lf 70926620958785)) (node (node (lf 990895282853224602) (lf 9371954881531346681884) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139100905971885) (lf 7674539165976971395084) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076870068535266394278) (lf 8191345275000580702288) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 12080734260)) (node (node (lf 29139809902627) (lf 1035937877135769646) (lf 29139809902627) (lf 29139809902627)) (node (lf 876623) (lf 9445426598155821203470) (lf 876623) (lf 876623)) (lf 1144045712696983726) (lf 109964250529850))) (node (node (node (lf 1269899) (lf 102266124582956) (lf 1269899) (lf 1269899)) (node (lf 130304812884133) (lf 1112497969007476748) (lf 130304812884133) (lf 130304812884133)) (node (lf 52782799994908) (lf 8781641055673546145818) (lf 52782799994908) (lf 52782799994908)) (lf 2072701)) (node (node (lf 405355854314045467) (lf 8412490000317058220056) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 12953526425) (lf 6051171642093026263048) (lf 12953526425) (lf 12953526425)) (node (lf 123710025212113) (lf 122058407919676) (lf 123710025212113) (lf 123710025212113)) (lf 3490079)) (node (node (lf 105014166282383) (lf 8412499016312405999656) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575599) (lf 8560027917512914272268) (lf 12953575599) (lf 12953575599)) (lf 15638241481) (lf 15436636262)) (node (node (lf 99517145063557) (lf 1026930678283665460) (lf 99517145063557) (lf 99517145063557)) (node (lf 7449862223) (lf 9445471634152094990350) (lf 7449862223) (lf 7449862223)) (lf 111830139851395718072385586) (lf 136352865214584)))) (node (node (node (node (lf 1335435) (lf 1135043458626453624) (lf 1335435) (lf 1335435)) (node (lf 11745419427) (lf 125358554284132) (lf 11745419427) (lf 11745419427)) (node (lf 134155184283858) (lf 8707800029585975410702) (lf 134155184283858) (lf 134155184283858)) (lf 8121131061)) (node (node (lf 783713206178758790) (lf 138550545711156) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482931) (lf 11006828580) (lf 1482931) (lf 1482931)) (node (lf 69825498701855) (lf 127554087092256) (lf 69825498701855) (lf 69825498701855)) (lf 9445872513900345131196)) (node (node (lf 1946378253) (lf 8486258964412544385052) (lf 1946378253) (lf 1946378253)) (node (lf 33539064504365) (lf 120955406614536) (lf 33539064504365) (lf 33539064504365)) (node (lf 15504007331) (lf 129757136912476) (lf 15504007331) (lf 15504007331)) (lf 3391845)) (node (node (lf 53330676293663) (lf 9298023798844391161900) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602264933595545760) (lf 8781541968785162420236) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 68726792429613) (lf 864777999202385950))) (node (node (node (lf 4764917767) (lf 92369446043676) (lf 4764917767) (lf 4764917767)) (node (lf 101716168319113) (lf 1026943874570682464) (lf 101716168319113) (lf 101716168319113)) (node (lf 9076798001593970114710) (lf 8191075029336124031002) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1040503)) (node (node (lf 10671562903) (lf 15302459492) (lf 10671562903) (lf 10671562903)) (node (lf 1564857) (lf 15570231400) (lf 1564857) (lf 1564857)) (node (lf 140202699612319) (lf 8781641058972081029152) (lf 140202699612319) (lf 140202699612319)) (lf 9445881518900173848766)) (node (node (lf 88521223397517) (lf 9297996768450533867548) (lf 88521223397517) (lf 88521223397517)) (node (lf 139101174472891) (lf 5682236762817187397644) (lf 139101174472891) (lf 139101174472891)) (node (lf 1099008067021611172) (lf 8191291226307494019142) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 10201686040)) (node (node (lf 123708011454617) (lf 9298167914032467279916) (lf 123708011454617) (lf 123708011454617)) (node (lf 1035945575395639430) (lf 8707908114877520871436) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 567514583058399310) (lf 1144021519279570988))) (node (node (node (lf 110511187370119) (lf 125354929586206) (lf 110511187370119) (lf 110511187370119)) (node (lf 1417261) (lf 9298276029010826690656) (lf 1417261) (lf 1417261)) (node (lf 14832853203) (lf 8560136011600552755226) (lf 14832853203) (lf 14832853203)) (lf 8523849851)) (node (node (lf 101715631349897) (lf 136354475212896) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639541) (lf 1112518865097424988) (lf 8120639541) (lf 8120639541)) (node (lf 53332689952801) (lf 8117504231320823922724) (lf 53332689952801) (lf 53332689952801)) (lf 141304358969537)) (node (node (lf 1302559) (lf 9372062967922403770396) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697964) (lf 8707556834106585333772) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1908841) (lf 8707863116264642429008) (lf 1908841) (lf 1908841)) (lf 12886040640)) (node (node (lf 55528894341157) (lf 9150593962542034059310) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925315) (lf 7305631307199385174030) (lf 1925315) (lf 1925315)) (lf 17248936169) (lf 1144021520219095098))) (node (node (node (lf 2953019405) (lf 117659287601196) (lf 2953019405) (lf 2953019405)) (node (lf 129754989961380) (lf 12013649934) (lf 129754989961380) (lf 129754989961380)) (node (lf 123709890978005) (lf 9445732849527552720922) (lf 123709890978005) (lf 123709890978005)) (lf 70926889361469)) (node (node (lf 102815008792731) (lf 900825488791437336) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622809) (lf 84671522357256) (lf 16711622809) (lf 16711622809)) (node (lf 123710025113761) (lf 140750105870396) (lf 123710025113761) (lf 123710025113761)) (lf 3440943)) (node (node (lf 105014032031887) (lf 1035937876733116456) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325087) (lf 108861046964236) (lf 12819325087) (lf 12819325087)) (lf 16712016041) (lf 16913031292)) (node (node (lf 125905692565637) (lf 9298023806540972556346) (lf 125905692565637) (lf 125905692565637)) (node (lf 6443114574) (lf 120955809267726) (lf 6443114574) (lf 6443114574)) (lf 2007251) (lf 123159530987616))))) (node (node (node (node (node (lf 2281848838) (lf 1026943873429831776) (lf 2281848838) (lf 2281848838)) (node (lf 8412526037914533249156) (lf 963880284305670208) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 786513) (lf 140747018862606) (lf 786513) (lf 786513)) (lf 2023603)) (node (node (lf 94568470126730) (lf 13423198254) (lf 94568470126730) (lf 94568470126730)) (node (lf 7449468943) (lf 1112511164086730778) (lf 7449468943) (lf 7449468943)) (node (lf 123709890928797) (lf 9445795899922336022554) (lf 123709890928797) (lf 123709890928797)) (lf 139105067180253)) (node (node (lf 120409073901723) (lf 1008916277895102488) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001528627387) (lf 8707556831907562078216) (lf 138001528627387) (lf 138001528627387)) (node (lf 141302345375905) (lf 129755660517446) (lf 141302345375905) (lf 141302345375905)) (lf 3424567)) (node (node (lf 8191075032088930599054) (lf 1135023665605214248) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1581121) (lf 129751768203276) (lf 1581121) (lf 1581121)) (lf 7449976939) (lf 1008913529116033048))) (node (node (node (lf 7158066364012550996100) (lf 85772107743256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 1117015866312949856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16376365269) (lf 8781650056275731136526) (lf 16376365269) (lf 16376365269)) (lf 16712114405)) (node (node (lf 14161207443) (lf 125356808634426) (lf 14161207443) (lf 14161207443)) (node (lf 4094074917) (lf 16577511494) (lf 4094074917) (lf 4094074917)) (node (lf 3542202753600629358622) (lf 8191201133424225517600) (lf 3542202753600629358622) (lf 3542202753600629358622)) (lf 2089087)) (node (node (lf 51131384569883) (lf 8264916049926136627228) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860061) (lf 140746616209416) (lf 68723570860061) (lf 68723570860061)) (node (lf 59930430971941) (lf 130856782774366) (lf 59930430971941) (lf 59930430971941)) (lf 3539315)) (node (node (lf 432363708182921240) (lf 1117002670294368300) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 1728707) (lf 8781587004781436207116) (lf 1728707) (lf 1728707)) (lf 68177036607532) (lf 1144001176099864606))) (node (node (node (lf 13355786375) (lf 13423050780) (lf 13355786375) (lf 13355786375)) (node (lf 1044928033423917192) (lf 1144039663905783908) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8053850198) (lf 103364428267546) (lf 8053850198) (lf 8053850198)) (lf 2023655)) (node (node (lf 10671546503) (lf 14363033686) (lf 10671546503) (lf 10671546503)) (node (lf 1466535) (lf 15973376110) (lf 1466535) (lf 1466535)) (node (lf 1144037465621446814) (lf 9445777888822361391136) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70927023841345)) (node (node (lf 121508719730843) (lf 1117002669220626460) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557138605) (lf 8117206980551277395980) (lf 106115557138605) (lf 106115557138605)) (node (lf 131407277777095) (lf 8781641079862801956934) (lf 131407277777095) (lf 131407277777095)) (lf 13087522846)) (node (node (lf 1008911880453062808) (lf 9298276000423524368428) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 127557309112518) (lf 6936669404126758780942) (lf 127557309112518) (lf 127557309112518)) (lf 16040943791) (lf 1116999921649516590))) (node (node (node (lf 900803497552822404) (lf 13423149096) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7315365933) (lf 9298276032309361573990) (lf 7315365933) (lf 7315365933)) (node (lf 14967070875) (lf 8707755000186771390490) (lf 14967070875) (lf 14967070875)) (lf 16980598971)) (node (node (lf 828750302635278472) (lf 139654620758136) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639529) (lf 7674476113383164837896) (lf 8120639529) (lf 8120639529)) (node (lf 70925010313297) (lf 8781650068370359042084) (lf 70925010313297) (lf 70925010313297)) (lf 141304224751809)) (node (node (lf 86441664369572614550798358) (lf 116561655611422) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592315) (lf 7674566187574735667212) (lf 4362592315) (lf 4362592315)) (node (lf 65977744932964) (lf 9445732885811436437596) (lf 65977744932964) (lf 65977744932964)) (lf 1736899)) (node (node (lf 99517145063587) (lf 9371972905825460846638) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436465223) (lf 8781370833098833657870) (lf 5436465223) (lf 5436465223)) (lf 17248919761) (lf 1116998270033264704)))) (node (node (node (node (lf 1335429) (lf 1135030260728823904) (lf 1335429) (lf 1335429)) (node (lf 3154452519) (lf 1135023667215827008) (lf 3154452519) (lf 3154452519)) (node (lf 14430150867) (lf 8117459183229922230286) (lf 14430150867) (lf 14430150867)) (lf 1859795)) (node (node (lf 42884040613894) (lf 139649654702126) (lf 42884040613894) (lf 42884040613894)) (node (lf 104465350049934) (lf 10738393120) (lf 104465350049934) (lf 104465350049934)) (node (lf 1008927827197329564) (lf 8191093047033168429088) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141304224653533)) (node (node (lf 8043618171440365453450) (lf 1008922874964869144) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126003273486450842) (lf 7674566185375712411656) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9445746397716005126304) (lf 122059750096976) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3506491)) (node (node (lf 8191210140077751713934) (lf 7084360466799689891884) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691421857) (lf 8117414146134136815628) (lf 106115691421857) (lf 106115691421857)) (lf 15906726115) (lf 837755301926486044))) (node (node (node (lf 90169349832837) (lf 95667712540696) (lf 90169349832837) (lf 90169349832837)) (node (lf 57727112224777) (lf 1144039663100477540) (lf 57727112224777) (lf 57727112224777)) (node (lf 122609976631495) (lf 9445777878926756741134) (lf 122609976631495) (lf 122609976631495)) (lf 16980549845)) (node (node (lf 28589181566994) (lf 14228652096) (lf 28589181566994) (lf 28589181566994)) (node (lf 134702859460773) (lf 16577593424) (lf 134702859460773) (lf 134702859460773)) (node (lf 140202833862875) (lf 8117504229121800667168) (lf 140202833862875) (lf 140202833862875)) (lf 141304358887647)) (node (node (lf 33537319477261) (lf 954858788983521308) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311917) (lf 8707800026287440527368) (lf 68723839311917) (lf 68723839311917)) (node (lf 130307497681061) (lf 140753058660456) (lf 130307497681061) (lf 130307497681061)) (lf 3539321)) (node (node (lf 123705863954589) (lf 1135023665873649708) (lf 123705863954589) (lf 123705863954589)) (node (lf 47284235067398) (lf 8707854071681992327180) (lf 47284235067398) (lf 47284235067398)) (lf 139104127639725) (lf 1116999921246863400))) (node (node (node (lf 13355901063) (lf 136349911810076) (lf 13355901063) (lf 13355901063)) (node (lf 7181033517) (lf 9371954913417183887446) (lf 7181033517) (lf 7181033517)) (node (lf 1794139) (lf 122056126218266) (lf 1794139) (lf 1794139)) (lf 8121032761)) (node (node (lf 1253401) (lf 16913170556) (lf 1253401) (lf 1253401)) (node (lf 2023615) (lf 1112503470458011718) (lf 2023615) (lf 2023615)) (node (lf 53332690051153) (lf 120957285662756) (lf 53332690051153) (lf 53332690051153)) (lf 70926889590881)) (node (node (lf 121508719730829) (lf 8412724189696705167388) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472877) (lf 84671790792716) (lf 139101174472877) (lf 139101174472877)) (node (lf 131407143526567) (lf 9445732873716808532038) (lf 131407143526567) (lf 131407143526567)) (lf 13087637548)) (node (node (lf 15235063971) (lf 116561655742510) (lf 15235063971) (lf 15235063971)) (node (lf 1044949476249747592) (lf 8559982882616152113166) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 140203773485287) (lf 1008913530995081268))) (node (node (node (lf 900812294652502148) (lf 126455112319016) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59926403915789) (lf 9127780360) (lf 59926403915789) (lf 59926403915789)) (node (lf 1810525) (lf 8191291202118238208026) (lf 1810525) (lf 1810525)) (lf 16846250171)) (node (node (lf 50029859676187) (lf 954848893110288408) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416622745) (lf 8781280757807751200776) (lf 12416622745) (lf 12416622745)) (node (lf 6510223393) (lf 108864268189756) (lf 6510223393) (lf 6510223393)) (lf 17248821441)) (node (node (lf 122606352326811) (lf 8264916056523206393896) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228243487) (lf 90169349013516) (lf 4228243487) (lf 4228243487)) (node (lf 15638257865) (lf 8781713150650979549278) (lf 15638257865) (lf 15638257865)) (lf 15033983072)) (node (node (lf 99517413531813) (lf 954868686198931508) (lf 99517413531813) (lf 99517413531813)) (node (lf 6375989319) (lf 7305649321597894688782) (lf 6375989319) (lf 6375989319)) (lf 140753462165712) (lf 1144021520621748288)))) (node (node (node (node (lf 1335431) (lf 1117019164512288870) (lf 1335431) (lf 1335431)) (node (lf 11745435815) (lf 9298167925027583557696) (lf 11745435815) (lf 11745435815)) (node (lf 14430134419) (lf 8781541969884674048014) (lf 14430134419) (lf 14430134419)) (lf 2007157)) (node (node (lf 86871016292486) (lf 14228553780) (lf 86871016292486) (lf 86871016292486)) (node (lf 1071961176664227982) (lf 1153057305031344160) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1826911) (lf 114359947362336) (lf 1826911) (lf 1826911)) (lf 139104664395965)) (node (node (lf 18143888236557) (lf 954855490448588828) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738222026797) (lf 103363220307976) (lf 35738222026797) (lf 35738222026797)) (node (lf 7181492323) (lf 140751448047696) (lf 7181492323) (lf 7181492323)) (lf 3547567)) (node (node (lf 53328528793629) (lf 9297996777246626889772) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197695649) (lf 8191246158425383026700) (lf 141300197695649) (lf 141300197695649)) (lf 1126030764565946594) (lf 116558702665756))) (node (node (node (lf 2617319431) (lf 14228324376) (lf 2617319431) (lf 2617319431)) (node (lf 92919941079177) (lf 1008923978503028822) (lf 92919941079177) (lf 92919941079177)) (node (lf 1108007568553951382) (lf 6936696432321592819738) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16443416757)) (node (node (lf 3489890328) (lf 139650862661696) (lf 3489890328) (lf 3489890328)) (node (lf 1098981675319574692) (lf 16577708126) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 140202833862815) (lf 8191345248612301635616) (lf 140202833862815) (lf 140202833862815)) (lf 9445881521099734106334)) (node (node (lf 6241361933) (lf 9150395794262824747036) (lf 6241361933) (lf 6241361933)) (node (lf 68723570745373) (lf 8707908112678497615880) (lf 68723570745373) (lf 68723570745373)) (node (lf 9003074085041039229092) (lf 8117459208518689669180) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3539325)) (node (node (lf 106113677893785) (lf 8412724198492798189612) (lf 106113677893785) (lf 106113677893785)) (node (lf 1035945575462789314) (lf 8707863078881247084556) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 139104127590573) (lf 116561320181804))) (node (node (node (lf 2684428294) (lf 14228373534) (lf 2684428294) (lf 2684428294)) (node (lf 58278008963116) (lf 9150612004428334268512) (lf 58278008963116) (lf 58278008963116)) (node (lf 6241869851) (lf 140747824168986) (lf 6241869851) (lf 6241869851)) (lf 1153058410315284664)) (node (node (lf 204809) (lf 136353804124246) (lf 204809) (lf 204809)) (node (lf 9076653869361316282518) (lf 1153057307581481030) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8657838175) (lf 130852890460196) (lf 8657838175) (lf 8657838175)) (lf 17249067261)) (node (node (lf 8117414157133615939724) (lf 8486529180390187106332) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100905971869) (lf 8117261023746805940236) (lf 139100905971869) (lf 139100905971869)) (node (lf 9076843046387410583718) (lf 8707854109065387671632) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 13087703092)) (node (node (lf 29140078370853) (lf 1117002670428586030) (lf 29140078370853) (lf 29140078370853)) (node (lf 876635) (lf 6051252710184853962766) (lf 876635) (lf 876635)) (lf 16040960233) (lf 1135009370007896122))) (node (node (node (lf 1155085) (lf 105564659515436) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 936847138179645452) (lf 130303739076749) (lf 130303739076749)) (node (lf 558499136593936412) (lf 8560289133987883630618) (lf 558499136593936412) (lf 558499136593936412)) (lf 68727732019293)) (node (node (lf 405355854179819538) (lf 8264925054926368129048) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 16711688377) (lf 78074452492296) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490653) (lf 127555966140476) (lf 141302345490653) (lf 141302345490653)) (lf 3375401)) (node (node (lf 122606352326799) (lf 900822191330246696) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575583) (lf 8707601870102859120652) (lf 12953575583) (lf 12953575583)) (lf 15638241449) (lf 16644137080)) (node (node (lf 125906229469349) (lf 9298167918430513791028) (lf 125906229469349) (lf 125906229469349)) (node (lf 6375989263) (lf 103363622961166) (lf 6375989263) (lf 6375989263)) (lf 2023669) (lf 138551888470140)))) (node (node (node (node (lf 1597579) (lf 1144050654123114616) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 136353670561912) (lf 15503515811) (lf 15503515811)) (node (lf 14765695186) (lf 8191345238716696985614) (lf 14765695186) (lf 14765695186)) (lf 8389566565)) (node (node (lf 1204243) (lf 105565599039546) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 16577232932) (lf 1532083) (lf 1532083)) (node (lf 69825364451415) (lf 129753110380576) (lf 69825364451415) (lf 69825364451415)) (lf 9445872513900345000124)) (node (node (lf 4093878299) (lf 9150341751067296202780) (lf 4093878299) (lf 4093878299)) (node (lf 33539064504349) (lf 122054918258696) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772442787) (lf 130856648556636) (lf 15772442787) (lf 15772442787)) (lf 3457381)) (node (node (lf 35736342732825) (lf 9371810775139363586092) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620231151776) (lf 9445624755439914237964) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 68177036656740) (lf 116561320067102))) (node (node (node (lf 4765048839) (lf 94568469331996) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160357) (lf 1035951073825439840) (lf 128105521160357) (lf 128105521160357)) (node (lf 8120967255) (lf 8707583863400931000346) (lf 8120967255) (lf 8120967255)) (lf 974951)) (node (node (lf 10268893319) (lf 15436677222) (lf 10268893319) (lf 10268893319)) (node (lf 1515687) (lf 16577790056) (lf 1515687) (lf 1515687)) (node (lf 140202699579551) (lf 9445723845626832846880) (lf 140202699579551) (lf 140202699579551)) (lf 9408965512754617893054)) (node (node (lf 103914654638235) (lf 8265006121918684200988) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399665309) (lf 5903597691702104670220) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892455) (lf 8560226107782356140102) (lf 1892455) (lf 1892455)) (lf 13087473688)) (node (node (lf 864779649745649816) (lf 9371954890327439704108) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 128107132035271) (lf 8781695091172493295628) (lf 128107132035271) (lf 128107132035271)) (lf 499957839600140334) (lf 878307492130979886))) (node (node (node (lf 110511187370117) (lf 136350046027806) (lf 110511187370117) (lf 110511187370117)) (node (lf 4094009381) (lf 9372063005305799114848) (lf 4094009381) (lf 4094009381)) (node (lf 16846135515) (lf 8781496940485470027802) (lf 16846135515) (lf 16846135515)) (lf 8389615675)) (node (node (lf 828750302635278472) (lf 138553498501216) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543145) (lf 1153057309192093790) (lf 4362543145) (lf 4362543145)) (node (lf 70925010329633) (lf 8781587017975575740452) (lf 70925010329633) (lf 70925010329633)) (lf 17249067233)) (node (node (lf 18144022454287) (lf 954855490582806558) (lf 18144022454287) (lf 18144022454287)) (node (lf 9298023808194401697948) (lf 8781343810401557757964) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 66527500755045) (lf 8781650092559614853200) (lf 66527500755045) (lf 66527500755045)) (lf 13087801408)) (node (node (lf 450384154677518370) (lf 9298167915131978907694) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 1925339) (lf 7674566188674247294990) (lf 1925339) (lf 1925339)) (lf 16040927441) (lf 109964250579008))) (node (node (node (lf 2953019405) (lf 123156845821996) (lf 2953019405) (lf 2953019405)) (node (lf 129753983254668) (lf 1153057303823384590) (lf 129753983254668) (lf 129753983254668)) (node (lf 139103322218715) (lf 8707908122574102265882) (lf 139103322218715) (lf 139103322218715)) (lf 68726792364093)) (node (node (lf 120407194837147) (lf 9298023787849274884120) (lf 120407194837147) (lf 120407194837147)) (node (lf 9150449853405299277976) (lf 6936669400828223897608) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345490593) (lf 114362497499206) (lf 141302345490593) (lf 141302345490593)) (lf 3391797)) (node (node (lf 122606218076303) (lf 1117002670025932840) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 114358605185036) (lf 17114325179) (lf 17114325179)) (lf 15638012073) (lf 17046790270)) (node (node (lf 125906229436549) (lf 1026937275756085306) (lf 125906229436549) (lf 125906229436549)) (node (lf 6443114574) (lf 122055320911886) (lf 6443114574) (lf 6443114574)) (lf 2007219) (lf 138552693776508))))))
set_option maxRecDepth 524288 in
private def p26507 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x62c00f819b032206543bd83510db20e7a0cdc18b003e37543bd419587c213140cd84c08317062c0ca8487032201d403983e1030e130406482e10eda1d740d280e30e79121e00f877b090e065403a819100e6061c25a82e103161b7c70686e50eee1cec39e46df8d8238043218d88890f38d40ca419980ea01cc70541958316007c0c8807500e2065424381990fd21b7c3ce41999c1a007c1f0878b1c5213243bf86cb0c9206643bb87690ef51e2e3d387a50d961e8c32187690331121e0ca8e0d03160f842628e290f421e7436687a6832b062c1f08487032201d40388713032a13dc0a946df9c52368c27a86ed02a61e420c5c01f032201d403987e10dae1b7c3f4880f033a1e2c0c587a48fc306443f08def003e1dec7168da38322381428947e19c1a13c470487e08ed30bf46c44487898a1c4a0cdc07500e60ddc064818482af0de437083a0803f055c3b68487003e066c39e401f8e26121c0ab8191003d1c4e0c8807500e6061c715419b80e6064403a819b0e8a0ddc0c280c908821da200fc2f5003e038a259c4910dd9007e00f801d0016004c0608da2890f055c0c8876d0eba381c0d282e10e7a0e2e05e80e282af0e2c0ab875c87170e2c0c884b30e26121c6e787408e27064c39e44b38e2606442598e1787420b340714df18eee1b0c3bf44b38e26383417b82f5071638a43bb873d0d861dfc259873b88861da21c5c38b0e891ce603983751be11c4e0ab86ef0eb91bb603a80710d5b38c45a7813118990c1614d80ed060918f614d83048717055c0c8807500e6061c25a838b0ed21d741bb86ed030a1ddc05e84430e790e2e0c88157033e1d72170c07500e60b0415e8184833f01d40398e1682af06440ab8e0d0d8e067c6f7877e833f38bc3a241578d8238bc713819100ea01c403987451bde061c24b877f0c7a197471a83690d5a1cf439c819f05c21cec3a0871302ae0c4c1c54e3580ea064403980bd030a38ce15e80e29c63045c08d8b809c5f389c1c3819100ea01c40ae8153032938b620487609c4f389c71684f71c1a066436386d10efe1ddc3228da70af61d82716ce271c571d14714c07500e638a4627815f17fd38a603a807302c2058c5e24e27832201d40398def030e13dc70686c70efd1f9e6f087e69c4b190c17d86549c4711640b280f29c430b341d04e1f83760e7a70ec0a301e5121e3a084870ec9386e34c84909c3318a46e14e1786ee0e8416081849c1b38340388e1580f22e2a6d6c5811b59384e222873c9c230324707c40f0871383603a8c5700e204745c54e0b87020a3c16881849bcb01cc6f247158e2a1c5c39b4e09832201d400f801d0016004c0398e07030e12fc1c281851b461db40d2873c9c0f1d140ce876c83331d140cc873c8e171cec385478b901e06943c54e05891206563a081950e89380e03a807300e22dac5a68165167d37fe2b88dfe9c031d743bb86cb0efd37fe10d85569bfb0dd46fc47cb8c860bec3e545798c8615e432a469b8c861f2a316c62d0b621a6a6fdc377074137e610b828e9bef0bcc382c37907351bde11882b90e0a1bda6f6c13916ad1c0e1bf8dec8de71bcc3814195832a1d726eac489037637526fac29d06960bac31882b29bab01d40388dd49be71dec368875c8df31c9437c4df187420afc1474def80ea01cc25b81869bdb01d46f5c29f0cda0c426f4c071050201c400e800b0b66081c13d4de78b6a1a8215bc29d056d37962e682929bb701d414f8dda9bc70a7417582b28dff1bfc3944de19bc2203c36887e09bc31b3c36a87e8831702f41c28184830f061c166818a9bbf04845a64c3d860630f26eec6310d3d376e1b983089bb3190c31582f10ca91bfe39a86fe9baf19b435d47db8446172c2ac47cb8c4a19523ddc7cb0f7609343ed4dd586a2055a6e9c60d05ad374631a82b49b9f01d403881529b9b0a7c322866d0c290ad614e82b4903f09841318b869037206c40f86c70fcd372e66a826916dd3726369881a9b8f09a42c485a2852b198435c429385260b2c14a4dc5839a089a6e1c40f08453706230810a8d4b05b40b4810f053e0c2c30082d685630a7415846a18d4a17e43504dbf853e199c1874da58c92030420784368a7b0a7c18445398c8636921d1c647043e14742aa40e98a7217ec29e40e181d20b04070439f87460af41cf4dbd936610fc4db4dbb8c6614d26dcc9990d9626fa6dbc2f9049136d60168d98810b01c413b802d010936ce17982491b630b2c1cd46fd85ee196a144c28905721bf4395870687770e941dd4daf8c8636b617d865a9b570bcc17c81c4884f19242e283e5082a12e43358437059a1aea20fc41f0bfa109a125c5f90c161072123c247057e092a6d4c2fb0cb1368e05e80bb09860f8401349119b4624426d3c2fd0cb5369617e86589303260c21f89809b47243c486c43f1219368603980989b3f189c3294d9d819212fc1c284370c161aea6cdc073012e0264034806701920e0417c8d7c9b3301c40424d978a4a16826cac22f00ad364e2c683e49b23118c30a4d8f88ce0f926c6c67f0b49362e01c80569b13189432b4d878a52077a6c2c5890b411c1639d87049b0700ec0474d81848201a26bfc0db05ad35f6323821b05ad35ee1bf866d061935e617a81b701c5156e111855a9aef086c2aa4d75818210da6b9c5150a8507c60f281f1004d) (q (ReplayFast.packedGroup 6 0xede1d283b6813b01cc04e46b78c8a1ada188c29f06210c3e14f830e8d7f191435f46b98c8a1ae2085c0750215106e1d3841a810f01c4043408180e2020232cc6430cb1195632186548ca7190c32946bd8c8a1af2055c2a301550ace14e82b28aaf191c2ab455b8c8e156a2a9c6470aa535d63238d768aab191c2aa45598c8e15621dcc3a5077114861d4852083a30a840e8409780e6025a041c07101051e963248d74886b192421a443d8c9210f221bc649086d10ee324843a8c0f181c3d24e9f84d23a7608e807e9d3709a474cc5891b2d3a5e06b8e9580660152742c45f1d09170635485c08f3b116c27c879c83ab07540574e9388560eba748c16f09850b9610782e49d1f09bc03d4e8d80aa0234745c0cf02ba07023f0c0430fc13a26134807a9d0f13b41fe47e1808a0b5a37bc0710fc10b9602b805505ca1bda702c26900fd11de038814b1c0901be06b805480db01b4004806e847f19fc23b420b847e0b5a101c20b001e080a04cc07300960a2c04c4e8588ba18526afc00501ed34f669e83ef07e2357a728c24305ad30e661c812f1ca130e65b3812318713a0e15380b48e130ae438b87089d033a04093813318713a06657811918d939fe17983989cb32ea472c807c9ce701cc233817f1ce539f673e8b6516a2046c5c74e7d9cfa045c0988c5a9cfb32940928c369cf70e9c1f24e7984ba365a73bc0391cd135ee14f8d7a9ceb116c2474e738216005404b4e718cd61aea737c67d1c5539b615e82909cd70f34205430d853e0df41864e6981b201526f7c0711bdd2d365a6812f023204cc5ab4b4d9cd204ec0938b4c9cd32da40918c3a9ccf0c0c44f4e658c1216542ab85d49cc705140c24e61916e22c436488b2887319241d384389cbf038c15f82909cbb04d409c8ba09cb7070c0e082f50735396609a8ba89caf03640d44e558cea168a729ce5301ed1c6e00b82048deb1c6c37a4e53800a0962728c11916a9393e142815d01353936098807c9c97139423a4e49817a1da2723c01907c9391609a807c9c870e6416680e49c8304ec03e4e3f87aa365a71ec13b00f138466c486af098219247084e3b81aa02c271cc4c10c92032421c4e37814603da47cc8f9064223ea6ebc21705211ece03987b30986025c2078dd686170a7c18542e188b60b8271ace3107c9383e3248e0e9c6316542c986149c5f034c716c0a30161026e039809a9a830c0c07b4d3d9a9a35041fa8d3c9a9b0fac1f48d4c9c57138c5214e2989c611ca713c5030815385e038814b1bdd1e8e27f87a29c271ad42624e0b80f62d0a704c6670615381e1d486149c0b00a40414df985ea0e626f8c4d108ed37be0418087005a09f26f2c12300f937860208da081f30c0c05180f89baf012421c4dd588c6373e32484389b9301cc3f38009012d36b627784069b47116c2624d8988b61abc27b84c49047139c203481b89e6101a407c62f0d391fa603887e8901701cc3f447ed89da101a3f4c041012d1f9e03987e18296020a3d9c6490c8a13223d3c6490c8a13023d2c2c70c2215523d1c6af09890e5e14785d487230e441cb82d68f430a8c15080268f3b05dc261479187fe1e3e1e984748f1b1e2c3c684d509c2359a3c6c78b1ab613346b0478b89ae13b42718d548113006c00680888eff04a403c476980d2019c17c80e28ea305c40ba82d68e7b0f7c26145c58b8a0f9239dc0c5086d1ce6322837f1bad1aee32286ba8e270bec12446ed853a0bbc1594195853e065232dc81b0cb61fa436187ec8cb71b2c36888228caf1f9c6f08dc91015121e16082bd031d0c266f9877685c313e4248419586fa0c220c9c6430cad062e0c58075032a3834243877b0cb60b8426581bb036a064c3a0874507260e3c3768759053e1c0c188877f0c0217e436186570eed1bb603a80ed18961b961f6840285c31dec0ca8e0d07c201d4038876d05c21b1417b877f0e060de46f2875907361d4437284910e8211c45c0811d18991b961a6824d0e99196e3bd8487032a38340c583e100e62fec32d876d05c21b1427382f70efe2ff41bc84910dbf05341cd465b80e201cc5a08075178a06ec08e87408967190c6d644879c5a102c3bd81951c1a067c170c7770d9e1db20cfc64305ee15ec32d419b8c86196a0ccc1990f1e0c943c64199864e0cdc3d9419583160e546ed877b0eb2064c0cd81ad0e8a1bac3bb81990329066e3b6877b07c212443a08471064e33ca0ccc39503261db46ed875901da1d040db8e12832b1dec03a8071188e0c8419287550e9a09ec14081ef03f61d243b885e30aca31420c9cddb0eb201d40dd81b50e821d1419380ed188d062e0c586ef003e01d461a8e0d033e0e7c39c819307420dcc3a287510eb203b41268741069a1d320c9c18b03260bdc6f8877a83271c0c1bc8def03261d120c5c01f00e62f6403a8c350316059464d81950e060de40c9c01f00ea30d40388b63003a002c0398759060603b46498741069a0d243a6824d04c21d446458df90401062e00f807317b201d43a28187033e06640ca86af0ea20a1c650401f803e1dec0c9818b03220d44170839e8327064c0c58191090e066c170c2e10316064436c81950e25121e170801f07c212cc3cd42e1803e1dec0c9818b03221ba40cdc19f0e89064e0c581911c52066c3a0819703261bb43b6873d09ee0bd470b419b9c52) (ReplayFast.packedGroup 6 0x401631b82b4a00709c41378cc89f0333e41358cd496eb21fc43e843f110128865ba852b1779241e5108f81120e10fc4854f81888611045134a21944224142228a2283fb07f4074409380760fcc0494e8389aa10161f484048e6318747c046f38de61cda385c70b0e6129060518e82947700ec0198b18946f013c1dd4911826a01e2320c9110c8228ec2208a408c8319042218a36a00310ac5c14fff8b0e0fac1ec4d7382ba130a079cd7301e53ff60bb890c9ff719fc23d4ff988ae046c7254ff784e201ea7fac03b07613fce1c08290818f031c05e806689531aa42544ff1801a020a7f7c1411b513a462338e909fdb19fc23c4ed988ae3b627f5c3c108153fa61f7842b1ebd3b460b5809686df05ac40542e59da2042a02bc0331d42023402b805506de02e41724fe789aa0ffa7f2c58904b13f8e01c83ae9fc313841ff4fdf81a604547164fdd801200542308145021e36a4040849106fa0d143924fdb840208142b98dd88b0316046bb4fd98b963f5e11185549fab119c0864665804e1e8410e82d68cc7198c33283e49fa7002400b82089fa30a340ba809a9f9f0f0c0238d4c9f9b052c2474fcb809a3682518c6d70706173414a43698d8e0da41c64a2b8b921af2514c5c50d7125fe2fb8605084525f631886ec92f728a44bf897d0abe25ea514ca2b0aca158c5144a2b946215845154fc99b2e0f542004fc787da10027e2c6610d7537c62288df09f87116c1f24fc187d610027dfc3850d7d3ef62678eee9f770514043473d8e7a13041c286b88e031be43804fb982823ede230848e9f6b13dc76d4fb388c2043a7d8c1251f5f115c23a4f1d88ce3c727d6cdf504053eae08e80789f530ebc22080b09f4f05dc04b4fa58c1e165a7d1c0d701613e7e1318f9e9f4313a41ff4f9f8b123e7629385a09f37116c2604f998396077a7cbc4f7092138d61d28e349f2b0bbc0714f93807201ba0c0c181012d3e4601d83f301193e3e21584a69f1b1fa41c08de09f17060c3f44f8988520ee27c3c58904a93ce60878f3902151cce02387329f0b00a47b84f838cf213ac23d4f8185ba0aa27bfc2871b053df616882909ef7028c71d417d82fa36a27bcc0d31eeb3dd405848f18d5223c27bbc491091e18bc33186149eeb000402a466d81463d221bfc66d06fe1ae27b9c461031a0df40874f71828a020a7b7c17f0fd13db638e86809ed70a1c0494f6982ba0242724ce4900cd3d9e0198f3c8e670ee439983ba9ecb032421d4e51847639427b1c4591ec30fd41ec4f5f88b205842534f5d86f60c2a7adc13100f13d66145828d05ad3d5e0c182d69eab105c6e74f5389a63bba0bec17d07ca043c337830a9ea3116c2464f4f885e106a7a6c1ed004d3d2e15e81889e93058477a41d583aa001a7a3c45702be03ca7a2c017040d3d0e1d28d929e83098403f4f3f80a20b5a79ec3f702c6023279dc58d1b1f01d46c74f3986fa1c92413c0d3104d362e1178d8a9e6f0bbc0734f3581b23a52799c02901053cc613b802d01013cbe051811d01613c4e3158f129dc700ac7714f2d8c560aca78fc42b1e3d3cae17982449e5305dc4054f2781323c963a8880a9e47116470e4f218a0a124278fc3f10a820eb278ec16f0215388e051811d1c453c6e10082050a660aca2b5c64d0ad53c66010809f04020a940594f1784c201f278ac2611d6f162c75b4f1385e2064a788c24710cd3c3e01082049e1b0bc41594f0b84ba01ea390c4690c291c1e39087070a5939ee34986871d0a39ec30a4f0986f61c92783c58b07b1387608e8e1c9e0b04dc03c4f0384c201ea780c15d0fd13bfe1bf866d0d7d3bf61fc8ea29df7025c02482d69df3103c21b4ef78052366277ac45901e53bce01c8ea987e23aa2778c6370dd93bbe22884749aff03746bf4eed88660332763c4511d8d3bae08980789dd30fe401d8ea89dcf18bc34f4ee589c611ea771c24100c93b8629585a49dbf104c0554edd808e019a76dc6af09813b66051812101e53b5e22c8ed2861b19c41864ed58186031c0134ed38b120f62768c16d021e3b3e18587250c1617e421184929d9b052c0434ecb8b123ab22cdc59b08f13b2600a8066876f151c1db4ec7899a11d2762c047004d3b0e0e580069d8310ac2244ebf8012025a75ec52b0b413aee3f080649d73161c1ec4eb7850e3ad60e582549d6709a403e4eb18c16373a757c1cd004d1e8e23387a280fb04dc03e4ead88ae0f62755c4571c6d3aa62a083b09d4f10ac69e4ea580660232751c033050e023a750c033011d399638a86829c13013404e4dff8cda0dfc1854d9b82ca388c6b9c001011935362a383ba9a7b00ec1d7490d809a025a39ac429075d1a9603a86a48e6701046cd472b8c023992393c3e70801194631b84228c831114486463f8c7e35ca2a1c63f0a8510b6320842c855318ec328429985320aa2392c29f1c111c5e69e83e71a991c4638b87108df71c5c37d42b98e560ae238fc7250e3d1c7639a87328e0f1cd438e45f58e4e17d215cc707057137de03a8073030d370609e80829b070fcc6c1419f8dd6067a39dc6471bfd15e620b873a852b191414a42fb85f615e23edc6470fb51b863708df69b5301d46e04d9d8c8a36726d3c6431b4d367e3218d9e8dfb190c37e4d778c8636a2086c0750219042603a8108821f01d4087411180ea04421dec3a50779))) (q (q (ReplayFast.packedGroup 6 0x38fe0158e3f22773a0c64d4e3f89de3dec74183fd1a46313c71f825d04ce02040a18cf4a27336b45b1513786f60a42146c183051a382208dc11b1c5d42660bf9099022144d622b811b08e908e614681830139082e11c820a9b8b029408845498a923712899c145226311840864ff3921a3fcc7e5512f828e043269ec041005234f2896c143031144ae039804100561e82894c041009a0f3261dc11d025204dc61d4f4d83fe3d32787c00d1e1d449e14e82a1041106060248180a24b191c324804d0779448e0b5810ca087410c2dc4ca5826e04d46524cc3899e139c66151218c8e0ef288fc3c700d13f8e1f88fe2a23b11641ec4f6188a2162c7b04d4787d60f9c6a34c6f88ae114463740f588b2058407a511b853a0a7c1b1511985460a7c0874d6789ba13cc6b3511782fe025a88ac5410d5210ac52a5113828205ac84c8da8a22308f4032510f8c66108a390c46b0e4144361ef85b8a2170fac7f051098c9a1132883c631056544161e883baa20705dc04d51018022009410050ff8556080a87ec5f90c1214ea77dc7511df543ee32480c905ad03f61ae80fd06c90e76175839ca1f31a640a682e08b830fd42e050f7825e01e287ac91119e142c628481c28e2b1b1c38a4de584ca3792138c27100fd3d1e08d8f468f6724343d94f9d8c3e42c21c6c6d1071918761378f9c8b370f5c2cd42dd85ba187212bcd9f04ad425e27f90969d4f0fcc7534eed809e3bb2827c02b209d3fd61f98ff4a023141480847a382de1e8a755c1211d5543ce1a490a0a00b0bbc80245798c9215e217dc62705f543c647388b70da223a2877c461206943b62c58258a1d70fb474350e988c2050424850e78d32437a872c24100d9438e1e08e26a1c3116c27c848e80ab00e402a50df88c2051c249440387d6100a86ec12d1ea5436e0b78467027e042a86cc2791b31435e4058ff31bc143561f68fe0a1a70fac81450d184ba3662144c029008e0f0414450cf82260c32866c41f1091432e294886ca1930f9c1ff4e8d80663a3223fc47f07c940961f49024a18f0f94703c3a71c0d4316069819100a6430e07088369ef704547bd417d828a11840388083001a00440be466d822a19b20d4c1d70351430613b85b89eeb034c0968f74a17f18a432950bd88a20fbc1ec50bb8072329a186c0d71ee9041e083830ca173134c85bc451094d42d61f68fa0a167103c21a4ebf8366019a398c4511ec11bfe12e8eb68c3b187437f87309d5f3afc0414e93874a01447574ca787de3a4a2e9c5d307c91c5632e871506d130f603a8c3c986f30dc0b28ca68d07197c3414e7d823a04845d74b4d969a39f2858c32f0b3a1a02857c61b0aca0aa617382a88b0318a42c0438d85c6186418d865f071a1c5638a86808afb15f46d7461d8c3a0a62073c0bd01cd2f0e03a807317b60c0c5e150ad829a429a855c6250ca542a61c186bc9abf0dec1884257803a002c7898daf040d094e12b825307ae357a853c6910921429631b8dc2a1470bb431a81f7056935361df8d4c873b0ddc1ce50a18c6e378a84fc37b0a7925f603a807102a206e44be81589c37053470d509d839607824bec3e105de0534159897d0c6e123284dc3a5074e40ba382c76f0eda009a36ec2f70dba1c12721c2f5036e390a84cc015012d14e63148538a12f1ac40bc84c4a12b107c46450939b4e36bc036509185f20b5a847c34d073d42360b587e89f1f11447c7508b80560aac11e8200a11300a48285087829e41e2842c1450101420e033857f00c942061ca898e8d2f1a5c30a507b88b641ea83fc463098141f60268026a0f713d42625079805a41e2718c6151c620ea47e14d73805a09cc6cc40f788ae0c0c07b80051ae541e61398080a0ef012c1485075809a24341dc815d0852129a839c4fd081541c60bb8dc8a0df0bbc158506d81aa069a835c58b0b7d41a60238068a0cf162c75650658aea03a2831c6a11185418606c88c11b4e20d238dc0090e35417e00b83a3077541061f89040a0bb1aa452f505b8782416602383baa0af102446e5055819e132c0e240f78606049c07b5053814a05a4085505182920202827c237039a0802826c5330a5e1852825c4cf080941261ca85eea08f0bbc072408d87e60232822c279010d39260208e49101508fe09984d308a208fa6b9c0f51c9e094a69ece490fd1023601d8d3d011a10a46b94d9580663652821c3df0b56124a820c039076140fe33a859ea07b13d4205503b881e1da6064843685bf17ec212428980ce0ee4060876883530f5412a8259050a0dac04e828902ba0b7c0d44f3f809e3cfa81cc1451f6d40de05e84c2943f193450f5035874a0f92752c3ed1d4940ce08b8078a06301341dc502f8182373a7a2c0091e8940b61f69028a0570f9c814c4ef07fd409e0108206a04b13741ff50239e8a0192078c30301e1408606a8836a03f15fc123501d862e224a80dc3f31a79406609a826b84d601fa80bc55f117d12de25b9015870a1af2807c14f010118ee31d82e901720ae2800c4370c81265e1538a9a932b0a7c14e900e932740045be498f829a0d824c6c98d133a264c18a8996931b26344ca8321131d263618d832d1319404e05f80bb004d40460a686910929403e0a683950d220d7a806c1ef0c71366e1fb8d9a967b028c59e500b818a009a804c54d0779401e32386450ba9) (ReplayFast.packedGroup 6 0x2be29580ae9ca3115c09084749593005433b8ac91ca23e5c5928f9900123e9c815ce83163d3e666e087e715fa452c58e4f979e5200a423b8dc11cd339a48258c4f2296349a734cd19189a347c22c8ffe9ca32b245918f2908ee34c46928f611a392b267348ac91ca200240168da11cf22c4a728cac91b821f9c57e8b1d08ae39440268b1907ce3b4a728cfa7163e0fa47694ac99fa2026401480410fd205c47cb847720962acc5588d7f1ca22b240324f979e52010455b8ab51afe39440d38d231f3e3342734cb2308ee1fa48468d1d02ba395e76c8c529ca335fc72880649c6b3b6463f4e319a3634042a08d1e95932acc5588d1b227a3e7c6674aad84e64142554c6490c8a131a36cc3bb121a152c0ba81711ca235fc0364677802a10041f583e917122e0c33b8f59170119de33b87ed171519de0bb8d8886d71b6414a42b982d63fba12cc635056508b677882b30c621252115c073074a3f2c48681750ea2199411181d58af20ef20d3c04101a200ac8a28065074a4494486823722561d42068c02b01ba4442059c217048900de1ba839a806b0dd41484015834e00dc0598b1b1a26325c5648ccd0a5600546868035015f09b433f85890b4900d62958aa9155a046c2c4826303963e6475a85a504b208ac116836b0cee18f438682b90142034401a812d03a900566898ccd0a560054687866d189638c4678826d01a60a9c09580af03c138c60a284610a56162413181cb0b4a09640f0867506020a94248913306be132c0ae83871cad00566898ccd1ef6312c0bf81451b52005473c809c9593325c58d8ac91eea3432564cc9715922c6a704c5870e6102be00280ae9593421c7cb8cf0958b161c1f883d88a63115c725420b8dde0e7a0d4c12d11dd02ce01b8b7e80ab0de435e4037834e44e402a81f308020fac650820b19ae0fac1f38d09009a2b24562808b01a639a402d8003000200d401b84ef035202ca105c3eb03e6328410583eb210e33ec1f581f31f2e3282105cf751a3d07ce7e08b2480ab015489d902b00aa07cc1058c952176326a105ca952051015681590d300e6082c02a804d224a07cc6458e791c12455c21784bb096a14c454683a51f86164c867405580aa206e3938c9480ab206c02a902907ce342c6c4817f1e011526342868d1c61082e8699159009a07cc8ab820b0a633d6464c40f7824e03da105c589210e324c133820b051b365c64e420b80e60e94026802d0f424494217845b1c6a10cc146820b0a62152415691491f95456681591591f2632528acd15922b60f9c7ba8d00a2b739dc7f08d00a2b3421c73b8f9719dd01567ba80d300aa3402815cb0d205607ce02681f322ad40ae586902b1631434e64f915921a634c28accb23193e03642778e771a0e01348ab84290891455e1dc83bd0a8e0f428aac551077903d608c830301e9454e08f8e36a2a3035c22450cfa19e3dda8a6c1cf0a413e5e0958f789eb313842034f5788b63e5a760c5870b452a7e27b848c8e0f1acc33945438ac2145628a87070a852a0e7e08b8883e710a42778772834f069c54181f295230a446f04a83958600a46f087e9050a05745418ec11d6a2a7a541cac31546378414287e915222a0c0bf8f85156e08fc5594a8384ce2a4454181191dc70c0c1294ec1a10e09cc559808102863b6454141f394e6069e0d38b7f03e6344a72fced91a1907ce6f0828503e638fe75a8ccc83e71fa464b80411c7e343c72f80bd21ba3b8c6868d110a4a07ca72fcd0f1f1a1fa464b81891f0a43746864e3f9ede3dec62544038806095269ec4d908561dce06a84488a933d6404e85491ead0f567bd8b54834f01041ea8e3f0052069c3b98c95229a322c8a280cf1a7a397c7604d3d992a0f9c69e9151078d3b067608c9aa2a30ff427685dd1945453e61a815d1db1453673c8de0a297115c7ff4f7d859a3df2760c4d51d81452610380250b8e0f928a2c0671dc60f1a6a0c4591a81420e096847a9c5b3dec62b47739c5a420c54a87729cdb0afc73647738fd23e3405e81891f0a1dca16ec32d05b9432629590d0a1073dbc27790c91e01397e6f081811f16397a780cf7b189138b60148cc18082019c84183c6995702940134c3f853a0a841034a9587ce0fa4681477387fa40942748d1883e7010401480651b3207cc799814500e61fa454a80c30ee607c254acf8d03121fa20d3ce3f07aa01048a281a719560f9c54a8cc109aa10ac76080cf1dc6451c65d84511e02129a54aca95005201047b78f8b030230fc7288065019e38b20d3c3d51c7e069c8128d2495ab3dec62941a783023e2c8a281a71ca240ac56a41a7808200a403287e902ba3dbc067902909de0f9c0d3811518cd451e0148f331b32053c13e5145878e34f28a1c2d1057e038a8a0c2cb031144f611e823705ad39e61428eb49c7f0f545be83e720522d8a201c003194d0f560208073074a38fc89c80290fd237843d0873307860f542014e2d9e66044c71643d5850a0f5475a8c8a87ab00a489e84ef07fa36641ea8e78a27b0a146698eb58b12098c75a50d18b0e168271fc04122721fa46f08e3f0807327c277807301aa3dec2248c53085205fc20183bd1a4a34c42e890dd21de347271fcde11a7a0f0c01580411c7e3dbc89e8c9d0b12149486885a0a27f3dec628513d89de03547bd84490852100c1de85cb18a9)) (q (ReplayFast.packedGroup 6 0xc0c75551198d323e6283ec22f14d910862108ac10c2217fc16382bb20fa15741249119237614ec54d8a6d0a5246f6117886ca3770a8414e802d04ee080288cca71223246e67e38a7ca233037c14f8f051562448c7d58a80927709d449d507da0fa3f04563507da0fa2b0284cc149208941f62eb8abaa04301cc15082a3074a41f2762c14122312b2e2c68fc288432b042108acb14e23b1447f807a9f4314a454d4ec58842037c13a893b14e23c145584acb9582108453889111541108606f8085005201dc2108a9a951b09140324997914a226c19088de928704f4799442194e23ccc86c813d15421084540493b853e0a7434c814d06c5108614f829d084123fe1308a9a91f709d41ae48f98aae17523c7c4e90f1e3e82476c02921b120ae06c882a91270a7c14e88559126227c19088b4906701c401481a481e3028c0784421854e0c0c448440581a620da0d2c2a105460e9476240df834a2ad406f84cb080906960d28420904f119c84c4421951a17fc15d8613059210840719020834b037c54682c5057613dc1d08acb01aa069406f8a8d05760b2407188269063250c190893a904f0a7c14e8827154220cc1af8147106120ce244911910633dec5404827853e0a741c488f911f623fc18f848911d9069654682bb05920a74071819d81aa20c206fc0df14e21dfc546418584d22b0206fc82715420b1415d8399151a0a7c14e80df156213a4452889b062a22c206fc2c50576209c1cc8aa1151a04ac8dc801f05420b2414f829d054605148dd8891114a227c3ad8997033a069401688551066009c0c2804101bd46ee16282bb104e0e645508a8d025646e40a28303150146e614f829d1086210418a8844904f2a3415d82c92372053c88c8f33150229b406f8115104d46e65468ab109d217fc3098425119146de13c80809e8f028c7a3511988c244628dac4372367182c7d24ef99df2124a8d8c51b0aa946be0948e04a35b18cc6e14ecf828a3dc4230800d0216043c1be8ecea35719fc760422d85de08b254fc45b153d46a615380b6a1db097c87651a790e641bc41650ed860643b28d2c67f2105468e326842b149946862c383f10b7d12ae1f886a909ae10ac255505d8c9a41728cfc065057e0e2a8cec60b0d3926464c8896f03b626da060c0c1087543b60e590eca337098c2d040b5814602d26a0c0a3023e35028cccf7b16bd2b7630181d093832b7476c8a8892e327044b885631385078e29481e298b7047462d519789b23fa2115c1710455465635488e0a13b0a9c84e5193817a062278cc6991e314646137807ea31f1a4478c46978d161a5a6b3c4e91acd35562758d54a31b358486e8d5a9ba718046e9518b8bf6165a8c4c135023a2bfa8c3c633083a183c29d510989c644228c2c64d09e211328c1c6ed0401460607281c6a0ab3b640518e5102ba41540584665808e0f041dc40a98152108a110c66504420b5a481c0d7120545fe1328cfc9ed30a1c7b4515789ea455a352c6a5021545f609d8df18cfa37c2527c4d70d52293a8bdc67d08f539d627a8e74a2f3118c264517787860ee20d0c1a11d2945d634c85b8a2e7181420e50438d32410a0c6c37d031945c614e82a1040141a61e09068a2df3c1466e516d87f2024275cc29d1d7145ae3538e610d961b3446e516988da0f921fec4db07f933ae295852519d5459e33c8ec0a2cb005c00780668ddb18d43765163823a25528b0cf3f08660ef28afc4e71ca145762818490a2b7161c2cf515987ae11ca8abc45b0119454629585a6a28b0f0c83442538606048c1294f51857e039278cc461028e12420d3d12515a1016e27a8f50802b005403b915100b6335440f914480b7454400a914504ba1dfc64f81a71646035c03c8f0500b6047468e822918a63c6415c41a7a2a2344c79481a71a4a033c06d84d5089208ac2158d069e33003478c51519d120052115c04101a200ac79483a5224a44ac115514b808236028a4c04101a23c9a8a2c07b002944e62c38d96a2670ae46255131828244c2392c4511fd90cf61b9833d0e49448e0a08461224544461f7911ca1a7054424a4f49822e3d22846c11d18913e660a684949f2f047463f4eb985d60b5a6c0c02b1b012ab60168aac9c7f01341dd80ef9f96088c7f940159c7e03bc00a8eb91896397e7cc8dc09c7f3e5c75c8e5f001200b40778e3f1b41397e0778f971cbe423404d8e3f850a38fa846c0ef002a3ae45568cf11cbe3e5c3f3809b050a343409382671dc5397e00a815d1d721f9c0778e5e9f2f03bc6894eb981de2dfa734c0d7024202c26a3c4f908b6384a564c4d11ca1259e1fa83e68cef05dc04e40ef802a19dc56490d312ce03bc004802d1f323e9c741908c816b0a9c08f80b487cf116475c40efa1a6259c6e087e71cd21f9c6e090d312ce014c0bb8ffd07920f9c02983c91a3e31346a3858701dd259e4b38009005a3e9c6d082851f2e13540299151085210ac8ab8eb51995259e4b38e830fce370468c90cf189d259e3f3805302ee3ff41e4896707cf138420f8a1b09fe0ff41e983e708e619e468549678fce37046268d0107ce1624077c41f01ae028c4b383d901de02c2869d0d300123e9c7418d24a1a737043f38c531a3a433e27081210f2142366688d27189e14ac2c385a1229609747668d18a0a309f47664f9980123b427cbceb519a1) (ReplayFast.packedGroup 6 0x33d40488ea719dd02466498bf70a3633d42cd809119f1146e00f8aa31542116c27a915719de0f0482d9035008e0ee428d842f1dd63dda7d4ccf507d2444c8e84f498bb633ea74ece9d188d3bd606c84e5089210a474a903117ed3b0e67e855d09fa324c32690609d5317947748cf69c8f1dfc7238b7a9d3305f47064e479ef6311c0be8a319d2e2fda3d9c4f508b605dc881907b0f6628c402d4e2d82c612aa399cf93162d024600f816307ee3cf47c88091000233bc7a48c4708c23d0c1438cfa8b3733d42cd8cf321c61dfc649459b88a20f0409b9191199200ac3998bf700fa0fdc2cd83d89b970f046e54e0d9ef6311a6e5ccf519de0f146dd8cf51c1a372c5bd4e0d9e66178467e84d71c1a324c0a5894319e638568f58c469c1b3fa46238f8521ba33ca6e5cdcb0bb643ba6e5c3c519ee176c74c8cf89b7733bc67b8f1f19f5364e020809900ce01a41c080bf2121085610a80269aef424c82d90691aee17ec2f08d749a6b19a435b4d338856135c2234d2f80e6364a694c12120a910ee4868097009210ea68bcccf1a17346c1178b1c942f0e941e649f793ee0c5450b4ceb896a3d9228fc02503a2183c304851f22d133667238da0986f30dc5ed43b58af2009c1da80cb0875328e67e83031905315e0ed8cd2980f1a1c2d58693218d27a60b98179227926d627e81770302026c4da89e91b9d2c9e1318eb6940b058c83640f9940a2c9c07c8e97180d0ec63178dc281f3281459380d719d6328c1d88d212226315c7978b8b20e21f9c6e48d29001200b40ae84591b42336407c828519fa426475a8d3299d706448bf83b11a4238b47b8817d028a3d5401690451b42336473c8d32940b3b0c1d88d211a16315c5029113180d28161d88d2108ee2e2c5028d171a16315c1f683b11a4201ec1ff8079099604d46758f1919f9342e1d88d2108ee3eac5c54a05876234847068dcb1a162814694845b09ea3b0c79484771c4e301c5c583c500760fcc6978e15242210a47548e91098234d462b85c50bb6047405183a91a6636ec7d48525100d3b0e1d88d21194645fc7c28e2c9b970ec469090e3051245fa502ca050762348468583ef08563a9c1d78c070002202c0ae8ef518ae3e14889917e940b0ec469081131e662e2c8bf811d21c6315c68591131b950ec61d892151a510ec690983b11d8647d490c43b1994648741d88d17216a13a46038e511ede315a1d8d21d194604b477b828904ba342c50283c51a5e38ec72580d509ca001400083d307ae11341d885630abe361c2d08cd904ee34ca502d21d1e663bdc8478ca3025a11bc205841f099603547bd8a0508f602dc62b832d028633f290ecca31eea2c9a90cd21920e6487290ccf29180e484c90c921d9a2e3ca486a8c06a43300a41e08dc12431486e0518fa91ca1486662b8d0b242f028c728803b07e63ea290ad0dd194611449098ec7024204e462b8cfd1cbe301c1fb83d90b1242646994ec3964e484c7ba8ca3061a044c090813918ae33f40b784671cbe042c5568c07013e3b0c66c52139e0a2e2a8bfcb8b0efe328a70ac48f1c2a3f340a68b8b19fa45fc7224e15891e044c6518e15207238b2908c3c12036342a6e5cea7180d35c62098411021d33ae1348d3293d3182c2319003098926d626184c708ca400a4d8c70b0c790b762b281db05b925966758d7086670a7417682d6864b0c9418e8335066624f2192c32512660cdc4f64325864a0c8c49c4963866a0c944f4481f903e372a4b0c9611362258c25189be92c326d44b0849912c926d624d849d13690c5e18b832f065227b27c0cf8116f547ee2958cd2a1df09948fd4dab8d9636aa661c07521dd0e362748cc286cf0d9c1c64733a0421cca900c4f924011536297854ca3ab0bdc8ea4d4782f2351a8a5c3c522953d560048f70818b03147aa4f7787be3dda907c66907c912de25b90a9013548362e484c0a417416c014857120d139a60518e68a3d30fbc8f45209874a171c2e583e5077a117421b52078c9a481606a844ca407138423a520188b63f328ffd1fb00f547f624d8cf49fcf0fb47f34efb81323f4477d51fb84d233e28e4c085002915360e7854d239147e606b882c9d8700cc76142df8c1e0b7a052c04f014a0ee40648da8a3b307048ec81c2a3ef19e433f8cfca3eb044c7994ec9801a3b2275fc80b00823afa8f9c667062104ee09d826aa00717341c186b89f03400c7c051f1802e003c03451ef87020a428f6c60f0f4936ae36186c9142d2dde179803694432884292852916ed121e2438daaa0db136483651eb899a39428d8c41f117117462e88223236147a621584cd216d3c863478f208e4b04e439245198a3214da8f3c279201d47960a18e72a3c7445c0bf8827009644dc04d4fef82de3fba8f0c6290cb1477633f91dca3bf13a472851dd84ce168a8edc17f098910e627a845b030201cc6f085cd0b8e130421c8fc2a3b30bd40725079828641e28ebc0410139147610f851d0aad475637585730ca90b7636882dc8e030a643808232a3a715cc6cf51d1a052324a05fc0bd017e025a5a8cb8f02422d428e7c78d1191473636188b4a39745ac47051c98b1e14827a8c2d11ea1471e06180fb1dbd384622d8e10870336841c08096a38b12bc1f251c380560814176913d0fc232aa8e0c417018a02aa8d0c541234146fe02683baa377)))) (q (q (ReplayFast.packedGroup 6 0xe82116c21506960b2c177822d07421bbc256422d842a0d2c0de84ac842b0bbc116821520de1c4611b80e4842b37d410a4305892e03042aa421585de3cb410a425986da0c1210acef1119e0bbc11682cb073206f477888c90f2a0bbc11682cb07361b041cc81b1042a3bc4238825912d628041b680ed064e197c31e87110e6e0acc30b868284b31e5423882ef045a0b2c1cd86c1073206c410a8ef10c32236c451856504b20c9c04842599de20bbc12c89fe91471b04238861905521ca438e88a30d070c9c34148db92be25e41b680ed064e197c4d886828f2b08b417782cb073206dc77888488f271e4c3ca80268b37236c2cd895891b7236c48d855f1239236e2b1856512ad0e4642888530d86213a119c2e7041e08ca116c22d1de20e441cf81b710911d4636786c512b90e46177829d0ea20b3c1c880e290c715742ab897a841706f410547b992a2253c2b28918845b0bbc3dc822c90b328f42388a44845b044c3a883770f22085477882ef056637d411685fd095a21640848fd5001a020c3d2855519ea04d45d54859822608b442c44ad895a233a42cc091023e31322aac55511b6218c24c8858923f33f467a84db19e1236e24d849d11b51d4617787511d71094e13282528e670bbc39948d385de1ee23ebc05122a91ee60de80e28f37073410247358e6a1e6c09b8c5a8f371cd45a846eb8dd637622aac8e111a6128c42d43239d2615520ccc1990f721f5c191879a8f2319141bc8eb88ea317dc1594735826a047c6f64733856617f4055459b92b6158448f453194ca298c3628a56895b11c4464424f8096025a10ac2ef06e60acc2fc830a823719fc09c894a81d7086410a40c79fae0ef2048c0eb19ea12b46798091209633c2048c4ad19e603ac67a8451018e2c5c26684750226046c664809117ee0fdc1ec851b16f601ec1278ea08a3700b40414091818e2c5c0758cf5095a33cc85d8cef0122324c026890d1da2057476c8c468237031c58b80eb19ea12b467990bb19de114426684750226024464981371ca2035c5bd8c470892020c72f842900122fdc1dc8033077e046c67b44ad895a134e67880eb0a3512b60638b1714620244649850301d633d40399113188e12b4026890d1f9605c49048cfb12ce33e42f38cfd2152135c8ca44ad99de03ac67a80c721762c5a121c7351d2103ae06380eb0e6633ba08dc22f00b103ae0488c931ffa031c5188b16818f090c67880c70122324c0758e27078a33dc8718cef02362dec27e8f2917ee406c774842919f63a442ed8c471d3e33e2075c11b16f6031c0488c93048633c427e8f2917ee33cc03d80eb188e3a44214901b19de0f0476190ee81d703ac22b8f2f1c3a056474542438122324c0638f291f8e2fda063c0c70122324c2698bf7048633f467a811b16f62a8c55084d7095a01b406e8f2719f61aa41b7880b1bc2311c0d581b32152458a256c0911926134c5fb811b16f62a8c5508dcb19e23f0467d914906de12b466444d3848633f40638cf509ae43ac6788dcb00da033c7538cef008e3e242244243848633bc2cd8530848733d408d8b7b048633c47f38bf71e0a33cc03c8fa9023a311a121ccf5075617a42f08dba818f02446498aa31542090c0158241047a08dc67b851b19e2372c6bb815d018e1d4489e8bf702da311c3c88091192628cc67790e309a535de28d8cf11b96090c1208cf70056202c5fb8e0d19fa28cc67780471aee019c1dc8da5143d28ce67e8cf70122324c7548cf91c4e33cc3508679212619345194e0d8a3633c44058bf70486090467b87918bc233ec2cd8ee919dd166e2f38cf90236166c5bd4243848614c6678851b9d0633d2256c2611d39090e0488c9315462a8425682430476146c2988f2517ed14c6677811b16f6372c0488c931d523e0403e8e2719e5146e08d8b7b0b36179467c44ad9b96024464984ad17ee0dbc4058c4702ba389c269ced919e512b66648dcb02362dec0488c93095a33bc8718f1719e512b66648cf70a52046c75482831f0203a44d1411b8122324c23b8cf302362fdc7948e5f1c2a33d208dc091192600a408d8dc1188e028c23b8cf31e66044c82a8e5103763fac0588cef0882406a08dccf107da024464984771fc233ca048c09117ee1dfc5bd811b1d3233ca048c091205a33c2048c08b023633cc0c884ad162e134c0488b7a89a7046c6798f851c1912b608d8e4719e5046e28d8cf102362fdc256879107820f146778cf71dd233ec2f0851b19e212b43c884e5078a33dc9038cfc895b14c467784ad1dea2c5a256c51b19e2134c67a853119de011c1dc905b003e046c76183a5081613ec25683e50b8617ac9058d8116f63e047264ec397ee179c2ed85e5081633f467d8cf71d86193458b909305260a1c4eb45318a3633c408d8bf71d5233e42698cf50a3633c420584fb19fa19e4237906289a714c458b811b17ee058c26983f71e9233bc02383b9085242da7a4c11b1d4e2fda754cea91e9114c608d8f6717ed046e08d90dd19e9046e00f811b022641842988c46a0c3418488b411b8efe2dec7998e73162e046c623506180324182836c5cd0521418688b817f104e119c025809b226e0dec1858fe98b2a0f9228dc51b0f233dd458b451b89d21e4428d8b7a8f2313a4014808302261e42775c4e90a3704c43c841df8a5208bc0ef40918a36) (q (ReplayFast.packedGroup 6 0x3bdc12441dd81be29c40428a9a81bf1a742cc842103ba037c55541dd80fa097c55040df8d3a29c484c855d05761a742f382c50c1a176c35c807d04ba0b1c148860703a6091414f829d07420d742d880df0bfe1a8a06fc29d01be07640ee89728bff157434e85db0c0e0aec16381d3048a17fc2f38655058a0a446f0907d10dd1a7634e8ac08c2318442ff829d0a6a080a34ec26300f9184e02691048b7f13e40bb8da28547158462b422d8a4a47ea06fc2bb0bfe19544ba89cd13ca279c4f186cb0ac62b8a049c6cb1189023e1e2840a80fb023c11682c7058a2a4403e808f045a0b1c53680930bca2aec7f982a2812708b403e808f0b7e01ec53880930b422b02049c0730c22183416382c50c261a745608093081614ac54d802d0522165c041809b19b212c424080ff08d9024e06f85230afe024a34ec5e5010a3e8455d45bf8b162b1a151cac7154a224c82040df8a4a2aea049c76501bd023e53e809314da00cc1168ac707f21a8c0474093845a1a8c1168ac70d3a2b042c38a7d07f20b1403e860d0e5e2aec2f486b901262a9482d853f0b7d024e07c8ac10b0e0a7c1518ac501261704227815d156a044483d8a8108ae2ac2397cac70aba181c82d8ee915491a7611682c7058a0a5c03e860d0bfe0aec2f285e70c0e2aec35c80f90caa1a8c34e840911162234364888e8467186411986c30df61cbc1544893958e150455246a3958e0a1c53e469d93aa262c4eb85b30abe274a31ac02d04e6449a29bc5972069046e36186c513b9037e2958a9a80fb08b455584210b3217b403e8313158e18342ff86130a6e037c55886a3084a046a06fc42101be141476084210cea12442278ffe8a6f08b455584210b3217b403e8ac701be044c29b8ab1029601fc5384537a356108203ecaab01be02444ca8395156201f45638aab08420a7c14e835f0a4f19d4760407d829201f4538422d845a176c44e422d958218d455d822d1f922aaa116c8ab0c6a08b42f088d305760b1c12486110bfe1a746b98537153641f4293886c8d3b03e430685ff058a0aec14f829d07361a74550867b0972224a46ec6d119f9234e31a8aba915718d430885ff0576234c2ed85e115822aec32a88ab01f1234e11688d30e4e2aaa469c833154922ae32685350a4a238a44ec59910e31084555486f90e221bc2af886c8f2329342048a228ecb00b461f46358c6a46e42eb85df002918d62ef8aaa8973227418a88aa845b01ec5384215897239c20c9c8dd11be1b0c4704081a08e234c040821506920d2c0c984950c6a108c22e84908327107c14e82ef042a0ce41a48f9503620e3c0408dd103da07fc0c988d3072a0d1c84487651292428c1a580f9045a2acc5c087e100d21e442ba8d1b0c9a213a3c8c11d189a3f540868e710f212526324909b0fc2009c2bc8fd523811d9620f8764924b0474627491d874e124421245198b521462339c6731c0d245e1e280e891b70dd41d048a79702228e1308cce90c30de435d468398761a0c5ab811516d121763358d90810302048234305971619e45c34081842a0d1c04090050c6e0c14177829d0b06038c1c791731afd160e01585828f2b21840ec879481030bbc04080e28d0704b46ef4081842a0d241a581bd045a020210dc121169d020610a821b0d060c140408b81155a211a040c21501020d1c43c421b860a086c10a8f95037a0d241a5822d1a39211e1318cce8d07234c341470b86ee0dd48eb4683842a0d1c43d821506920d2c116819301020c1410d821506920d2c45d884711861a0c0d8870b0b3a232a385c305043604a465d468386920ce418986830b3a1c2c7ea8d630252102c65d8d57072a136c690470b80ee228a341c8e3114e217436786190cbe09643858682914739f463947918aaa34620c9c62b042a0bbc3c881928103020410a834710f5020682388d311460c1410d8215068e0d2402f80811a3a09a45c048a3842a0d241a5822c90b321644a44861924a26bc23889aa8f2b261c4c18471122d1e461ca80e28e6f118422e80aa8e2300a4807430591a6411c10a834906961254802834700560c142c1c2370f350c1610a834906960ce414e87911f2a06c41c78d7f072a44c4554830484370a74177821506960ce41a4834704361e442c180e3221a06f40d8838f1afe0e54086823b0609160e10d8791042a0d2c1a3910d06920ce479b81bd03620e3c1ca810d04763ae4182c6430c9215545438adf0b060c12256cae5170a08bc5b7422d895a212210dd047043608541a3822d200a07340158204845b08541a58347045a1bbe2c685b88dd7048408e8bb28b07160c37580ed10961b3c42846eb91561b3c452458390b61b3c4304305909e22a4076885e845b08541a5834705de0b2c1a486ef045a0c1407143e387c616e2182d0430596152c0d88395209216e420583e307be16441e08a29098a0c1442484ad1a31152e1ee85b8845b08541a482ef06960d1c16586ef0436178c2f285d7074206c4116879b200a410c15a85f90d72473c11dd10d098908b6177822d00560392116c215068e0bbc16585e3074206c42eb85e506921bbc10d9005056a410c2fe85f90c561ae4072805f0b06152c81784c7239d086e177821b0e22401210dc215068e0d2410d9043045a411c11d80630dd6346c4609017117908b610a8349045a2122377c1bd0dde) (ReplayFast.packedGroup 6 0x1d8c511c3a50af610241e349e593ca03e2314c629083928663148422923b0f6c314891c94230dd4147455387520e942a94a018c5e108a408ca01104a1b344084a018da61b1c40949cb9396207436a881083bb18bc0ee482190421b1c40e4295870a0a524ffc57f0ec5279e03283c893cb1b443bc49cb8da21b4c40645538b92154a40cc2bf1b610b6e32286611c0d0a6616d8298902f14b417988db0ba91f1e36187788f7f0e944e547b18f8e1efa3d5c7ab0f6114ee1d4802500223f6c313853a8fcb0bec10047af8fca20623d5c7ab0da21eba3f2c8170da21f923fac7df0fea1b443fb49e385e6236a4eec3a7074a1de4222843f0e7e40bc3b549d7804a004400c80230e09274e31b82b68c8f08b44e943978c8e0b3c1698645072d27560088d99069a020a4e9c52919d92736063807893970f1c3b149c9874a0f243b149c78b0e08b42d049b18292020a4d5c0a31f45267e20f8766933b01cc2328fe883f307ac0fc802693370b047104995808e45da418c831127b0c54196893c931701d42308f42930f17f48ce441b883e106a4bcc28722d925d609f816f1fa925ce2718e5092d7139c8bd495f85f63f6a0b4c1691b890ff61f483fc913b25ac095895e8e531b9c2ff471f88c6413238ec465209917ce03e8e848b3b32d409e8ba88437227410d8b808a5b0bcc0ab41d983b2167430f8565215e1cb4394871f0e3a14b42f98f9c92d732944af813916d1138664c84e1192d1f260968b808f8f1f2436887c692cf1b5c14a495f92be04a40968b8e92bf32945b2495d80ea010c655495b88ce476a4acc37706ea026a4abc2f30735253e0db8df89297189c8ea494588b612424a0d20f145124860638b5682cf03b40b34915895e0da2380c62303b61c021a3c2eb068e0e6a455c4090aea0f1a449c51d0aae0ea4013488f88ae313a355c2670121193e19089208c67224c44745a78a4a169a2a8c6f11f7e070a08ec505214d031e06388ab023a312a063c11d026e031c62641a3889e4572063ce890252047461a81350226031c0d190e30aa2319c8ab8ea718f115462a8869901211546281915d092a0f7c22e84230c663c2c2dc41a3834604a408e8c350a0625140899189160a2c1c34c90f922ba3e64581845f0bce176c58590bf0d6e2c2426b905c83472514094811d034630d2254c503011d031e4a28129023a30d406381a38a06023c2f28b06818f04d408e8129186a251408981a30756438c58280c715e1068e09a811d025230d44a2894b0226068c5808bc918ce202c79486990bb6057463185e722ba31a41fa8c6b089e135c25441a38252047461a894503462c145e78f971282202c2ed815d0bce32042558c82834704d408e8129186a25144a581a317a243e42ed8bcd1e3e2f4a0d1c129023a30d44a281350f66068c63c8f1f190a1784643864d1a65068e28187b302261a642ed85e722ba3e6422e845f217e10d435b8559034631ec2a88c888ab315643ed82251b41068e2a0864f161631f40d1880a8c9f19345338a690d8a29620d1c541085629545288a4b14a61b14355864b0c9e11140d18915036228424a5caff178e33e487185e51bc2202c79485db0bce316462e87db21523d9467a8c5f222a33f24a2ce9711560474625889d0252047461a8135022625144a58bc50f6642ec492494b978a031e2ae850300e61ecc6238c49009a24347e58171241225248ae849508ba108c31e85fb018d252634c86910bd5251644e8129023a30d428189490816252c4a28e8918fd252e1df8c48929304745e2889d0252047461a80d70f66252485d8c76929304a408e8c350f6617a449280f90856135c22449458bca31424a0c5e50f6631da49fd0bf0c9a135c82b48ab9156227247fd10f2219238e52f8a610da22862455c129023a30d409a88ab1f82317c7418e8918f643e464248ab80f6047445585d911a71fb407c48ab84d2314a44ec11d026e3132449c893133a1b0c4cd48938d961b1c4e3488f9396267c36889c8911b0bac179820690e316248cd480f802236623b4c6890d2a381a23cc1390cfe11e41eb859e8e1f198c40746f585960af4124463d89761da20b3c36d0c7a059c37a870e8463083c118486f86220d7a419c45b21591d96233810a8c3b161c30e4251808e0f0c03540078146001c1288eaa8e5f118c1f246a38d4625044a286c9127d1a8e351895d0d9a2542351c6cb0daa255234ec3810311154626b91a280a301442a883ba8c6b00ac12091448c23404c071460d8b124772303c1b1071517fe17b865486d30de473841a3834611c473283688533188419682988aef1194260439d86ae3772178c34907390b1e3158f0c856b18ac17882b48197032c80542a1a026020210cc21903e10a7e0a7904484530fb41f58b4a83bb121420e4185827211d206fc1371d8d027653b8833159901f606f8ac1013a2aec03e825d030a2a6c134826714e2024401686350aee45c20c2c69d01bf027455d85990bca21c204ec07d04ba061406f88ff04ca1664210855d058e0b1415d82a1053e0a7455580910bb6179c1488ac703ba09245368201040600242d8835d22360e840d6809d1dfa29f20eec55d030a16642108aab0bb6181c06f807d04ba23fc015905b22e2449c44982290a4615a20c2c0df030a01f206fc55d01be077403e825d058e0aec5388a9b0c22))) (q (q (ReplayFast.packedGroup 6 0x1b6e0088fc28d4f004451446818022363a2e2c0110b89109e008842687cb00441f241f1802207c2013c011004d199e25e82348cc3117422f904d2219197e1c68cbe8c7b4064048462b9222024228ec51d0ba918a627386e48bbb00447c28f8d008200a43f4809900e202145658189058202fc2eb8a8c8ac300443f48d2f01fe3cca24ec671061d111620c904c883b162c22b83031ca50f6e12f8eb68753097c84e43a78b12099c2d043a588b63ed2195c5d901f10c8e76c8c34863f073c10442e7882a105c7a1832285b700545ff42a9941a282421f8a06853b1b1c36588e485330c8418f8850844b00441bf8acb0e71087e008821f044a009a11ac0111ce2483c35d4227818e01fa022c045044d08364dc89b70ac225ba02ac32d00a907761368090817345bc5b840558c420a643798680804b3a046784019828646da008c76705ce02e43af899f00aa004424587668023267c02a83db0e86123c317801901f21a4434280250eae0cac03e8010804b01544cf86850d1a1a441d483a7053a1854161910680470c0c62540198ede02e43af80550d9a19843c04011804a008c00880190e0a01541ed83a9074e0b6c30a87810f4e08d467a40b980aa37d405c80550ece18bc15487430022009400c80230eae10742428705041a07741b9875b063e02420eec0b900aa1d9c31780f907360aec17b82db0ef21b243c040b9817201543b3862f00220aa404180250032008c1a58395069e1d3c0ee8705083a1a6440f87e513b902e602a87670c5e0aa43a1801101060ea41d380b9069e1d3c03e820d074a0e8416786150d2e092a1d2c34f06960b0c17987692202207a106c0550022009400c8023041902e61d483a7073e0e942228615057602e2222c2c3059e0e621d2c3db0046199c342810f16990b9e02a81dd874e0772154c055074e1d9c317848b084908d631e849c841b1ba4373862881db099404840b9858a0e6202ac4450022006402a806500d202e42bd85390ecd02e63bc80b9088a01540128023002200643828065213610fc3b540b9888a004400c8055017201a41d28409078e15742ee856f088a1d2c3be861901721b0402a805305ce0aa439686f9046a083431580ec8c7f14a42958d2a80ab1df402a89c90bd2285c3b1463d892e126432f876a893b12743a3462b803218aa31dc28717f5181e8dd8c4a888b1df402a863d088a1024280841f0fe1160616082d10491111602a863d0816181c222863b0d4d111622285810f061fe422087fc888b1b6c31f8801088a200a36dc7870f1210fc3c246a787b60e9c1d284350ce7373c06484c48c0f18f420589ff0c0d197e1d383a5019210f2328c053079918fe2218441101918f64ff87be8c771b6c01280110032008c314462ba3de0a4a314c9dd0e09189e2958d128c0f018c50b42c987be1cf2108c2c904210db61b68e488ae70e0c836454b865624f208ec14d023914ee1d3872e88e313dc41943dd8c8a21721b6cebf08150dae197896285e306b4178433b85ea181a193c0bb0e650b8e312872885471b8c48a429b882a18f212cc37906d5015633a805484630a748e14211858245820edc4f71c21059e096878e81731df402ac0f902ce015401280110032008c3bc86cf0e09015605c805503b60bd411881570f01076e3b18409017201540088019074a076c29689e683b708c43c04167854602e2076c20f04221f1202ac0b900aa03b40dd8627037a3c4c3e6879881db015411883db074e0e9407682cd058a0de41bb837305c60e3c40987dd0f521314315843d0fa6201419091fc81db015417b839b03b6059c1a389d5069a015448e802306760f6c08781db004a004400c89d701da067c3c940ed88e224840cf87cd03621e7c07687d483b70f6c0a6849082cf0154407853b0a96059c1a487e5103e1edc1d3862882cf08c402a853b0a96059c789836282cf203c01185530fca207c3de8a3307b902e60ed875e80ab076c3af80f90ef21b3c118802500220064011870501f21b3c2b9811303220f6c01181b5037a042c3a387810e7e01541ee875a80ab02e41bc829b0cbe0c9c1b6825902ce1c3424b863b00aa28ac2e6877504261d4a2b9c9d703761d0a2a9c37305d60ce41cd43dd86f237aa118c2310efa1f1c07c42e387ba0f6c16783730ce508c611882a3833e189c3f842318d4e076c07c87e314461f7a0edc0f9070e076c35386c70fc6208451187f683b70e1c07c82a3104a1c0440e87ad102a076c2ae855f0aa61eba0edc2a3104a03e438089cb070e207417187ad102a1fd420483a7074a15cc2e6863f0f621c8c37d83c70ffe15fc32887ab0fa2076c11845738546209407c870113960e1c40e82e30f5a20543fa8409074e0e941bf87d907920f1c3ff80530ade15fc32887af0f5615cc3e8463f8b7617342e487b10f5e084c31f47ad81f20e1c38087f50e0203e44e583a511551c0615187ff0c4f0e9c50c457d8af642fa2b9c56104220c5438042a393ca03e436987eb102215f42b982a3100e14ee313853a8ae715ec3f942a38a461eb401280111bb2154c10387cf0546202229dc2fb0ae614ea313c5b30c4d1fae51889e48f9b1f3405687828fc720443f787eb0d8a1f8a410c8210da21b2c41246618c8a198403e8e06883b0e9c20e4a33a1b61ce2313c3a90c4e15cc29a47e5804a00443f282089463) (ReplayFast.packedGroup 6 0x1e3a050c4e51c761dcc90280a1085a19343258f6d0e311e3e7a98ba2823303cc1228c9681e70914407807101e60464379878f17b1046612280f317b204645fe91df1789046637d878e81e720443f688091316203c03886f30052479c2c69035089e0fb40489025189e057c08c80f290230914404880f00e21bcc89d480f8fda0914407898b1f8e20845ec90331789203e404880f10223bac5fe4811901e20240b38b46901f20241228bd71e062cfa404d02d1011147e00e851e9013091486a8c988fdb203c122808d0fda2024408881b00e216343798681181e477c5e44811811a20247418c10901309143a947ed811a332c04682450ace1d4c70545af871221122b3c26116f900660148018894f01ec5be43f7854e02421d4c07b1719091612280291e66044c3c18477128601c42c683a9206a113c2ec83f719e2181c68643f787ee480c3f68ce287ef024407c896b148231321d4c2451e66044c0148783128602341d48cdb19e2290463043a9848a11dc4a1808d1a02433c6244245875220242d782450bb233344c58fcf1a222fec29490f9008e03e46258d0f0c9a0fdc26b845902ca129c21483bd0a7e159a2d7c3a916fe02e478b8d0c848b20247e783a919e243d45b8824517490ea64088fc7075243e42d743a990423f1c404881113160ea2410cfc7168120767818cd2902b04dc40048138a12107c8e7481190221f4486a88a300f520465a090d51701203e0468cfe901b09846654809811a2df40468f031995201e60990d51a8920160ac87350e81200e6668d871a2120062688eee8fff3ebc5ac43a9818e3d044888bec85cb050417242458a520ea2075c0eb04891ff613a90fe8ff3198c6ee47f188c21c023f7cbc517fa46ec04847eb827237c2285c50b0fbf107c3c68a1a864705443a0408d8646021404687ee86471f7c19142b7856e18dc34984928fbf1fac046872716fe33345fd85d70fbe177623b85dc8fd70234393858d00762dfc03886db1a1e1fac85d8b1a8fd7343c23b8f3d192d02363938aaf0fd601f43f88f03199a45245fd808d1d4e343a046c7270fd601f43f88aaf1e0633348a48bfb011a0c8a3f8c7270efe325a3f5c7271f262c6a3f1c1791c2515862688ba8851715843c080290f060a2c38043238bae0c8c3938d0c8fbf1c9c68886e39b162c6a191c7270dc62c6c68883231b2a333478287e50fe200b47988783027a181c67846e38e4e0c8c78287f100521b8c67891bb1896250c37d8c9721ba343a371c7830032325c7a38c4a86471664782832318060c8c2ed872717f50c8e3ef8015170e0c8c37187eb1cbe1fe43f18cf88ff3397c0a48eaf02ba1fe471a8d688ff3091c0748e570ff11fae3f58cc51cee2cda3f5c24701d21fac3fccce10fef345c86547eb993e3dd459146e38bc200b46b98db50a3633e43718dc10fc734748dd8c528dc7423c3508d1d193e33e41c488b50cfa3dd459d432380e600a402086e31016057477b83231b8226c413e89c122910c8e799880b02ba3bdc3f180e904fa050c20f83230fee1fac46585291c690c8e1918cba8fef3dec63947eb9db231123f1cf331bc2202c0398d7302aa03fc2e383e48fbf1f8c3f885db0fbe1c0439383ab010a0a2c1e58f110fd31fac58d428b80e601046f087e900523ccc14580ff02aa3ca40b8851f0feb009c3f9c41901551f7e39383ab04f23bdc1e58085048e25b43f587de8fe3176c3f7c72716fd1fae688822f19991c7e38087290e3d1f8e3f587270fc6014c12387ef0bb603a466a8d2b045e18fc43647ef80a61c9c1d583cb00a6091c6668d11045e219a3f1c25d0fc61fbc77b85db16451fbe2ed881e8fd709743f58db516811fae12e87eb1b6a176c5c347eb8e4e47245bf47e59eea325a3f1c25d0fbf2c6c77b8b7e8fbb0f7426347d9802a30023eac3fb1f8e1e22302d1ef1b4118068a4860122921c04794860506de11b23e9cf051a391f467828bfc874f14941d347cf84ea45d23e6cb410f8f3ba45c247c5801a409a3b3c5910ecd087e10f8892886b105421a47bf89920f7c2ea47bd88be0f923dbd0bb16911ec619688948f5f3a1c07c47ad9d062e0a3d5c8a700f51ea615391a6811b116c27c808c85cb118417247a1828a146a2d7ce8317fd02260a284611e3212442d780891e7102a60548f388f3f37fc08647999b2a33523b1c76307fd1e4e7e08c048f1f40945ff4789802a300a3c3c14f1e651e1668e8085199d1e0e0a491b68f0300a486c815501051df638d911e8ef30f2c43347759d0634623b7c091072a03e23b5c13d1e391da600a8af68ecf11941f2476389963a3220ec12708391d7e33a8f5701f11656232859507c91d6e379801489bb13cc26e8bba8eaf14847424753a05a206a1c4c0f9071202423a7c02900e23e2c0208de10522375c15f821d0c2201923a5c2bf04411d1e03886da8e871c2c73f473f89e61374674473d818a0442399c9e307420ddc04d472f9b220f920fcc11f1869004600881f88e5b00444ae472980222672391c01112811c3e008870e8433004410c447f802211fa386c0111da9088600882208543004415040cb8022032a308c0110c2103ae00880ea8e03004469743b580220ed237dc0111e751be600891c48463004411846f380222b2a374c0111e991b9e008912a8ba700442e946e380221e82331c0110cc5)) (q (ReplayFast.packedGroup 6 0x115242ec85d08ce1422449c0190bb2217c1bb81b507360bac17b82031e8a37a47a18107042a21d622a816f1097210c3c68996908733f448f81928533212c42188410532247a22ac73508a921966ff885b853a03e22cec0190bb2217c4328875038a05642c6885a84bf0564089825f0b3922462038cf090eb056403a858d01fe40d2439c8770da2220a426c075100920f6422883d109a2144427883f0da20762436c28b19f9219600c85d910be071c0df88650e6a05bc28448658bb21d047a184b10a11217e1cf889d02b6211441e884d0e820e2404887f910a20cb442082c7109e1b442b28cc68ff316d43fc820290bb042c08685530f89216e3408508862b193c18a40b9883e0f4445c405187a2014405c48578b32108453b8f0515b121566788cf520963f1c6054833883e05642ec8749003220c4080910d1e1e04446ff823b0f1a1e3c07c410180ea16340088101206920c603a807d0a9a163431c88258e4240d2408d1c1004d139e27384db1f8e307a2cec07b0b39203e418893312720c6c49a45159b66380407c421384261452405c8a911ca0c6c459429da1e20a748e688b290131d2403e81bf0fca154c38386148947239c42f84a311ad115641e884d1086213c42888530aca1152401c843109e21441b388448237277c08d89e08f73011c40142339232254c4a889550f7208cc49848038b9236741de47ed870a08d23f2c42f08c60ef42e484c88e0f119438342158b9208541de40f58b9203d23d5c8c311821b0c462475190a21d44425478f91c636ac52e86c714291d2632491208e7f18e43904719a24a0e5a34ed16b21e1133e2678cf08cbf27e44f78321141d193e327831d2039193e4488329113d184e81091488acf159c4fb8a028acf159c196832113f5159e4f5831b13e1158667a8cfd09b6472a267ccf519fa136c45d44b990aa12e418d832d112110b61e8805087fb20c449b893512720d9c499438797523c146ad436b974215845d143258e42042a18bc3251256193c491428b826a04e45d94127824e26341b589f3063a27f212fc0791776412c5d94127870e0c5c4c640b9a1f63cfc1dc40259ace197a00cc025011a33fc2eb80b9024e01c47a1845f0b1a330c00c8279029e1a648ba825f0622097c15e83731ba20d9212fc36306c20bac6e84019804a006405c81270b1a330c0388f43093a33c43f4824707a20a2c62541278bae049c00c80251635049e05c8025024e42643f28d0c824f0094666802519e200643f481cb04be200a012c5d7004a02340938cca85170c0c4bb40258bae02e401280710de6049c14585d921323a0c647873f080d0a2e09380b900e23d0c2c6802519861274379809119a2310418183fd0515049e00c80b9004a049c03886f320550ff60a5811f1085049e00c8247024e08bc12241278bb202e403880250de603e41fe8d22804b009466780b9004a049c84c85d9085a101a093c08d004a049c66541858ce20c2a093c025199e009409385d90c262faa093c025024e02e47fe85d900e23d0c37d849d030910b627384e9192106161cf8091191631041c48e66824f009466780b9004a01c47a1844f19a2133c0c28090804b006404685d9004a1bec216812716522cac8af8b00824f10b405c8127011a34047ba85668b2b1a5430a4567a132206a093c127085a006404685671652023400c90d515f1159e2eb80b9011a006421680250df601c42ca8091061e159a325cd37209633d22b3cc490606159a093c08d085a009404887010df6113c6808c49024e480a2b3c2471a0a08bc4324025811a0094216c0190ace10b458e8629a1aa2bda309c62901f1159e00c80b90ace01c47a185d707a240c425d890c81e703cc58e4567885a006458e904b163d10b621680190bb2175c123856704891776369831b19f9159e68b822f01f218a460044558d86328a216c0190bae3f2c2e5861282333f1c5fe40f38272024205cc0f302322dc40468cdb0172262c06380f3023210b2229c3851f8902e608c80f301710f563908f42862b21cc43a831510ed09161e88866823303cc7818b7e81e7023408c8ccb02322dbc079898b139904662eb81191e0603cc00c8247095a1d243798b8282671bcc1e8876081e703cc09987ab16e504ce0798f0516dd03ce78180f281eb12fc1de40f39702412c07980f502663ff45c14133809a2e0c5b19117026503d686a8b408033091400c808d01ea332a145d0251915091600c82450bba0a2a195c69d012d091600c80f301eb3f3c0208073101636847a1829b01e904ce7fc8b4e82330ff419541179db22d6a07ad0091fb20ef2079c08d0ace028603d808d16f900966808a951fc100663f680f30032262c08c8025189600a48f380710de633c407a8d0e804b04643f6801901e6091401280a1003e1bca050c98b030e262c0508117189502864c58b4516aa2e8c0af87451e86136442d847d10ad009608c87ed0032262c079807907a900660798d0d014200a40798245003204cc08991b7004904ce3f6858d014201c481a844f1c96046200cc11901e6028400c8cf102661fb42c68071206a113c72540a181e6028466e8f031741028608c80f30fda3f3c0508f5b1749028608c80f3025a0284216c07916e102862168497023202342cc8e4b08a61154272847b01aa46a4050442d823204b403c811901e6) (ReplayFast.packedGroup 6 0x1f9418d438784ea17642c69171058e40d400d841f1e9e413434486b3067f196c07c41b7803209d4844854d0a6600ac05580470e92163408381f7046e01f42d880f5058e0d7482687e31b9a15dc2198dd2820f09d42ec858d22e20b1c81a801d0402107c2d880f5036e41340838707067e1e5a1b5c019009e176429980b9065219541b58509003200ac02385d9070e07a43c6838d042a006c382438d8bb21e3410cc5b104310e1e1c7801906e700ac023874904ea45c4040806486d71764284836a82073d0c338810286d716c400c804f04ea176405c878d0a660ca432a9089054608543c7878d080e0e1a19ec27504020d7400e83110ce23d0a194cd9f05ff08f4155839301ba0bfa190c433014e106a18dd04d060e44f218bc433206d020606d8081209e35fa18ac33f0e0d03d62178463098640d4260801301e90b1e231871c856740d4151c1b701f10a6617987fc851737646d7820284bf0bcc0844219832603e20ffce6122d6472c36a88e683eb137c2688cae83d7230c45d86d3115906de005801d12be195a0d8c4f3071a136c65b41a59bb23894101418f90e622020b6c88b10fe09344524159818e2d82084c6f50b0209246be82170ba9041e37589211e0a2d82027c019010a013a012c025231a32d2082c41f0f2d040e02387490056069401384451e85040637487f31e8502ae023874900ea0694055404f8032013c299854d0b1a01f42d985b10e3202ac0ac87350202378c4268f43093a0c5c0484101809e16c42d985d9003214cc08182c7056607b40ff86ed05820af4082884d0202071c0df8f430962063a082c073009a1fd43804103809e16c42d9884d1e861274093809082032d340b68851108a237442740bb8eb21d54190877a815701d41ea4051925a24a43648926809f013c0238749003200ac2ec884d02060b1c0289107056617f431b80bb0156056c0ac810103ce009c396823101f6041442d81b71c3e08ec80041058b921ad40ea41018032013c01585d90206213405d80ab02b6011c0289107058e01940db81ab037220ca055c04700a20acc2fe9107058e2134015810103ce009c08280ab23820b341de80f90736172414e410583ce011c0289107221a0b1c4268749046204140d8855306ee0432082c7b90f3d04060238051220e44342c182c70056019478781010e6a227c41e41018d4a0e2c08540bb8032011c028802b0b1a07bc0f580111e86019415083270176041408086812162038a081c84d009e011c3a48019005617642c68107040636bc084815b02b2184c7a18681020614243c6885510fe229418e889a8213006401582090042080c11e884d0dde198c10a8ee703ea0e6c19e837702121cd442441f583ea097c37d821884bf14243c691ca820f213403e804f008e1d2400c85d90a9a16d47a1810702b605640688721083e066c31c41078bb2013c42682151e8616d403e80470e9200642a6810703e210646d781b112ae0b3420f873f015506c614e81b0842b011c2e484270779041e2da8019009e00ac03e80470e9217642a68065040e007420f8da71e8620c431c8735093a11541ee850905310146015823d05de0192027c5d900a221343318ddd1e8616d40278db30b1a041c0ac80ff02061a04486831510a9041e02786f5109a01447a185d90b6a00643318ddd1fa608546d78db303ea041c10cc735108a213c3658852820f17640278db300a216d442686631bba07d437a8f4300323f4c10a869f0bfa36bc2c68681020e08640df8db70f4a1f5a10cc89d0a1e1a8a083c107062a33c4284856083eb33f4145884510820ca441f41b39cba33c2028c5d9009e36bc6d9886500a205640ad85d9009e36bc37a8db30b02213400c88570b1a1c640d9910d03ea04440068021041210b419941f581f605bc0b5885509720bb40f381f51e7e009a0d9c58d03de1a0425c8235053a33f2028c5d9009e36bc6d9884d0032215c2cc81b1053a37fc02887350b5e200a0d8ccfd051606c4422885103de0cb442040519b5e1bd46d9801900a204347ea910d046a07bc14e84b919f906c667e828b02db2114428832f107d014637a80190b1a1c640b6910d021e0034010820905da01420b6c6f51b6607bc7a184b9020a199c67e82190e260a72027c84d0bb2006442f804f1b4e1fe40b68e430362082c72d82cd06f20dcc04084550f8a04220b6c0190bb2013c6d3885f02da05640d581b3221a3c3c4328110836705b40ac80751e86040c2c686810032097402785d910be06e40c8884b1016097c0d986d50d9e22d20d9c8a511620c6c46f416d809e00642ec885f02da44341018f0f058e20f439a810b021e06cc6ff869d10d905b602780190bb2217c0c8859902da1cd46d38741100612747a1416d8032176442f858d0d0242c403a8f430b1a006438c804f0bb2217c42b816d020e041433382a305de3cfc00842a38032176442f804f0366369c43a404f8032167402785b51f59013e2ce80190bb2217c2c682a302b206b470f8075121a201412e804f1e861a0416381031096265c07c84e700f60daa425c91f1121201688682031e1e154c088404f803217642ce82a302b201d470f858d1e861a04081846906d2201408090a1009e4002402c5d910950a8e2ce80190bb2217c44981c110ba20147a1849d05461bf422a489f858e0bac2a9839b06f2))))) (q (q (q (ReplayFast.packedGroup 6 0xf840838123003a011c015820700ca25f4778849282b342942464107820e013a091c01102ae16cc00c85330ca600740358047009e262c09181f702b2049c1848cfc82b335ec42d412381a200ac78d401182ae01ac02387490032013c4c5854d0b1a39ec81a845f08ba3a1482685d9218216e424e80110a22048c12e80910a22159c0a8880f187201ec26e8b6b09ae2db2008c01900d600ac02387490c26013c2c6854d1cf640d42ec8e8502ae262c0c8845f008e1d2422e904d0b72127412e90c10b3206bc04881590c6e004419391c1036e132c32041b7880e39145bf41598c72120c23e83fd0ace06dc08f8158836f13b406384d7174506be22f80470e92117482685b9093a09748608dd9217e06dc67e865f1cb206bc26a81bf9f8e30a20dbd0bf1bb2024432f818b035f159c240880f0a960c6419889ec8317135c2768d0e82af01ac02387490032013c2a6858d0f9e1a642ec853323a63a147a187771be603e2099c88d073e351c1cd406b809e04cc03540ab8de643e427c8d470eda14f43ac875d0ef617642ee406b80fa176400c804f015601ac2c681570586236c80341578b1a0e7c3e785330d321534082ce8503163d0a04ec99b0dea0bcc6be881680d701f42ec80ab009e262c00c854d0b1a027403581051cf601cc6fb8dbf0e8a1d743ac8389178630d461b81651879041600c804f1316027403580ab0a9a163408290c1020e3a1424e851107a2133c25c81238c6e434a083c98b1e861c046fb875d0e8a0e2461a8e03186e048c19141058032262c035854d0a663a147a187011bee1d143bd875d071230dc196832f0eaa07ec3a6409d8156013c00c854d0b1a1f3c34c8533013a190c32291250e920a740188a9715be3cf453f40ab809e00642c680ab0f9e1764083810505760b141cd4105809e02ac2ec8107003216343e78db3020a17f41e881af07360b3421b83b91e8a18dc45c41058156163402780190f9e17640838db3020a01ac2a68e851bc637a47a14107803202ac082804f131616343e7806b0bb2064408382c5036e1a4c6df8156836f041c15e804f015617640cd8019058a04142c687cf0322262c2cc81b70bf20c3c1e881b0836f0064027898b00d6153474281571e8635ec19f410780fa00640558105009e262c2c687cf00d617640c8854d036e07bc2c08daf020e0f8422e8e851ce239ec21b863902120f4423e9031090d041e4c5853d0b32041a0dbc01901560414027898b0b1a1f3c29e806b0bb206442cc81570d260f440d7819b0363228445688c306ce23020d7c5fd05820ab421b8f450771055e00c804f0a9a16647428653020f3d0c3bb87590eba0d9c2da877a820b0064027858d0f9e01ac2ec854d0b720a2c03e8e7b0016007410286f51f8a1452035c2cf00d502e605d809081570064299804f0a9a02ac16782c5013b3a1404e40ab803214cc027854d00d617cc04ec3d10ec23d0a035c58d05a644941479006809f00642a6804f04ea02e401580470e9201ac2ec9127013a02ac289810705320e841bc8377020a08ec3f28594820f00642ec8513005609d489380470e92153408386b5020a055c30a842f20fd055e13a82af0d2a0d741be823a820f00642ec8513020e08f40158275224e160c02387490a9a0b5c219821102ae1a54344861508c60c820abd10d2419041e00c802b04ea449c023854d0ffa080c157806501c60e2c21987dd062d040614c85d911b60a642ec827503a616341018f0f1bb237d419c83492182443408781570d0608ca04ec019017200ac027827500d6449c2c185d9008e1d242a6858d0156107c14582ff013a041c6bf82d7020205cc7768021041237d41a48808820f1ad40bc81050c2a10bc8bc41058b1a1a241838706820300ac13a91270b06011c3a4854d0b1a35fc16b81731dda008405382090c2a06fc344831481571764409409d855e1a5431c406b8172011c3a480190056013c2a685330bb202ac04e806b0a26040411e810507420b141bc8377058e1312082c01904ea176402387490b1a01f416385b10565040613a858d22e20b1c81a801d00e20804341810706920412035c09d003202e429985d90a1e04042ff802500d608f41d08379043101ae00c85d9013a14cc08085ff017200ac2c681af059a0af41bc83750baa011c20f80e300d60ecc0f64025804a06c40fa8d55196106be00c804f04ea02e401591710bb214cc08085ff013a143c023874913360e8484582f5003a3d0c081904d082a104432041038c16092c8004101809e02e408085b1003209d42ec82fb03d207dc1ae8739067e040a080c5b10032013c13a80b9013a17642a68533005602ac6cf81b7059a06bc287804705460854080835c842b006402782750bb23d0c05c8215059a367c0159171013a011c3a4854d0b1a0dec18385d5209a0b9c20881ed8a1e038c32041b78b6200642a68533005602ac0d782750bb2143c023833d054607b408080cb083e184432041af805609d415e82ab067a1a24188835b010a054a04ec0190a9a02e4299802b0156013c13a85d9011a1664194865506d606bc1c781b70636108404e8ad9150a2b6c1b9c4e31f610c6e02387490b1a0204163913d206a05cc00d8eec836f0e3c1b941af803200ac0238749036e0e1c03e85b10b1a011c3a482c7206a006c0fb827506ca0d740dc81af1dda) (q (ReplayFast.packedGroup 6 0x48c2878025010207fc2e6816c824716640468011006e005c0828357024614242cc808d002200dc00b81010f9607fc22981c2820b14240088019011a166401b801702020414015804f0412073c00e8599011a004401b80170d121a540b44093944e024c50441698b32023400880370b1a0e5c1f286150822473a082c7cb07961bd47e288c1115a231436580f8820300640088599011a00dc00b85b5009e064c055c3cb0156219a066cfc5070a032e1c1809a80ab0974253404f8b32023400880370b62005a01bc4211599005e2ec8105002200642c6804f019a16e413a803701f2032c0088019009e0154066802b223e004c00b8f45054201b207ac0411e5208e41cf8299074102ee6a18fc71831015602a8011079e033437e801903a616642dd88c1117a02ec30d85cd0b92221c0da88be806f20642ff86dd05ee17ec01b88f880ab00441e58054819b176406640a7814e1852066c1050201029e11e8237227a27a43f08d7f0862029c066404f8032013c07a80730de60044046871f159e069c4118ad680ab0064299852f009e074c2cc80548203013c2c688ad11861d8407c83e503d61b1c25788c4815722f41018dd9118202862b28d0480ab01541ee87610b89013e2ec80a1003202ac07a87f1009e010413a80f91b420e042e6810106564524068864307360a72080c041012e0e04039802b05820b5405f870d03ca3aea065c6e10f5502ae07c80ab0b1a16e44a58011078e032a055c58d014200642dc80f90a6614bc6cf829d0c8a3a1418485c48143006404280ab04ba004405040ab8032013c0158011011a040405581a482af26fc4cc86c7137904060cc858d009e014c0088019011a055c39c85c9031e05a42878025073e205c08041698e72063c43085f90c160de4322910d0246064c370913d02d210943c581af0692076442441b58abe084a0d7c363037623220c7c1b71bb2048c0c7810706c2044c0da419380561df20abc08d0022163400c858307c600ac0df81af036237640f38397032637641f1812302ae041c1c7834904620e440ecc0c7172a04845a941bf811a004400c812305160a720dbc12711f633c47e38c08836b01e45be41b18b1a08246fe851c835f1634787871b043e28442ea4107820e02420ccc019009e00ac00880f5033219140d2c3c71b25066602780f50032004404686011b3e064e28780250326020207ac08d002203d20abc88111061b0c442410784ca2df2082c011078d03d667f80b99f8e2fe2040cd49173e3d6c656406b882e01aa027c0110032074c2c685990b760f2c02785b9010217242e688bd118602e430f81ef020d02e61e588bd0ec2225431182350dea041a040c011079603e43d58dd90dfa006400883cb01e9013e00c85330a5e004402783cb03a616342cc876100aa191474283e480ab02ec6ec85ff00a9013e00883cf017200642c6804f218200440468081020a1ce41bc88610c12055c13a89571032218c0cc8d5082af17344438879049a2282082c0b901771eac07c40818172166405d80190172163402790c100220234040825d04ea1eac0824081811a00440278081017216340ab80f50031055e0ab88c311821eac456887903b21de20cccb991a8a352c8be8d3882af0bb408441239a923c145cf41059a922e7c7208cfc817300441e78dd90032163402790c10022023408287390172097413a86dd09720ea2082c019009e00440e985990b76041417b85ff0c2e17ec14582751b66206401b8557020f22f43bc8887041e150c45f41058032376407ac1d30b3201564618895118a22b432e86c700a902e66ec81a5040617e437a86ba810328b450580810d8e28ba027c08d0022020402783cb0172032e3b087ab06d2171205cc04f00220f2c2cc80b901771ce40d881910a1502e604680110102013c14e40ab959e2b448258ad2809f16cc00c85330caa0b642ff8dd900220f2c0468599009e230c45688950a160c4c1ae862103221ce438a88c4809f230c45687b1009d02066a18d492096353a035c0cb0879013e3258cf08023175c03e804f00221bcc035801901021a1c349801b08b6011c3a4854d0b1a18547a7848501e9020603e85d9009e0044379801901021dec05c82570eba1ddc36880f88103013c00c801100d6011c4c580d10bb2351c87c839b0155004603e806b008e1d2400c802b009e15342c6801101021a4c34c8e7b003a16c42da8de30411020600880810bb202e603580470e920064027854d0b1a0e7c3e78533020902062ec801900d600ac0238749009e00442c681071e86006c0408ddb01a21bf41cd8037059a0de41bb80bb0416387c0328ef9024607bc05c412383321eec67a8cfd09461b0c3bd40bb808e03441cd83790dfa376c248848d108643cc05d4081805609d43e7814d071e124c2488081036a01948d680cd2279041e008806b008e1d2400c802b009e15342c6845f08ba3a1482687cf0b721bf4083820b08fa403403241078032013c0358011008e1d2422f845d209a00ac37e858d0f9e03441cd82cd086e0ddc1b486130aaa041c0df8d60820f062c0c9401180d6041c00c8011003a055c01585b10b6a082410282ed220d041e2ec801107c201c40ab80190b1a041c09185b9035e07bc0db8cfd0eba1dec1968754836f006412b865b1bfe02e20d7c019009e01ac0ab801100e2) (ReplayFast.packedGroup 6 0x343c78f8d1081730054049c13f0052024c0fa80b902d906be33d867d1a3905b609f8029035e002c042816c835f344c0de8aad199a189c438416da1b207ac048413f812606dc09f85e311a504fe04981b7001606bc5fd8b7f1a2a04fc0b686351e2a33320b6d0f91a1e05b45fd413f812606bc0db8d0d0bc603e4271800b1a2a2dfc7d88c4b027e0a4c31d841f026e24ba0dbc1b7104207b40db81af012602e47e785ed1e1607ea0f6c1b703da3d645fe41ed9f8e06da0d7c1ed035e002c10541af835e208410a81e99fee02420d7c09116fe3fdc6894093812607a4108800b035e11dc10c41af8422002c2cc81e9044a00a44a1808521b236643f7809104ba06ba112c1e901260844005821984521002108c21103d2024c4108aad2112097410a8213845a3612108c1e90126084423b8820842307a40488213042208567e38c02842307a41088118842734ac3068d1a83d3024c5bf81e90122084c005808503d5084e0498b7f1a2207a404884771a1a344c108c52508f107a60148aad0f0642246668d1304ba189c6c240938c56024c0f7821103d2084c00582051f8e1f42109c0930c5608440f4807b1f8e09a43c441e983de084c005820503d1084e74d8d12842330047e38d10841f0fac6024209a1de01ea049c0930412082e7e387928413024c0058fc717d63a3c3c442078056447c11b90d6840b1a3c282807d04ea43e4824811d131e3bfc22f845d221a1bc4321904c8403103c24641fb8a0a0f0c0a69011072a1a444ca9059081e263c1b2856d0a8a18dc6e686f0819b07bc348839520220534282807d1e52071c4bf80dd0a72401479380cd0de107de802845f10dd0746013860f03a106c60d88fca83eb011c1e191450ae20eea0f7c5f1001617ba0f6c09112222dfa0f5cd1517f60f6c66641e99e0a34320f3d0f90c5502e639380b883ab369c7898daf1b3e408a0d7c1af1a3e3adc3c241afa37606bc75b8c40839f056410141bf87260e3c16b41bd99e211dc68689430c0d06ee1dc905f102106de5bf8e891a2506d627f845b02de3fbc06284c28363011c149890d1fe606ac10b8064835f433c62a409d8122027420e8fbd189d02767de8d268047343c6258023013a38da0d3cb8517122e0c78f8b7c834b3d845c1419980820f0c89286d883273a0c693910b1a31063e0638474822f045c5d64185828602420b6cea719fd02a60a28461207202a4248416984820942054c68d015104ce74b8ae68247306c74b8b2c8213105420b810e820b08ac4864101809a3fcc07781d51d2503d67b2843a819b3bfc1af40558e16253a010c02100a902ee094812d176102ae0638bb102422d7a053cd350d6e19ac1f240a18efe328204ecc6f08b231b2049cf03199902361ed80908103061429e807507c9002e2eb800a80d713949024055801a01aa027cd9f051500de3739148804b1c0c112401980fa301a00bc3f91ed500467fe89b48017176400c80850b3202340088037002e013c34c802500320154379800b003a04cc3798599011a004401b80170d3216dc1e381070f6901562cc808d002200dc00b804f0d0e009443080f9078e00442cc808d006e005c2da8699020e16640468011006e005c171858d0f6a269c4d4847f0d922682027c0250b3202340088037002e006402780810b6203d400c8599011a004401b8017009e01cc04085b1004a0b8c2c683cb1a0a16d402a87010e5204042c086f5013a041423180cc810300642cc808d002200dc00b8025009e01cc2d8808100aa18041798732810300442cc808d006e005c02785b100320094039858d0e020da412f80558b6a080c1a587f8809f00942cc808d002200dc00b8019009e015401585b1010208dc2da80a1069606c432280930a5902862da8b770dc21cac6ee81b0812700ac34a868906960e3c18f80a6810316c401585b5024501560468011009e166401b8017004a0b8c00c858d079623043b085b1117a028443382f31b66160437a81090d2a1a246be86a7229a0f72027c08d002202042cc808d002200dc00b8019004a0154015804f0b6a0d2c10483c722ca142c0de87de80ab0b8c2cc8037079623042d888bd00aa1de417985810dea35f445f855f1a0901562b288071a7d009600c8085004a16640468011006e005c02a86990de6041c1e385b50f690156012804f0b3202340088037002e0064049802b00aa01cc7948041015608e468280bb030244f40d38a751eb62a4a05dc5b50ff2080c78786fb06ae087c341859a80ab00441e38599011a004401b80170032013c0128093005616d409187cb0b1a22b446080550175048e2c68203040a18c41cb801d039e1d9c3974093804a013c2cc808d002200dc00b80190b1a024a082c5b50bf61a5439d81071346269c2af89a482030b0c1698248819b18548a6854f0fb60ccc7e9867681571a6c3e586250ffa1ca434f4093879622b407c85b5015601543e588c080ab1d8436a86cb11761be44624025803202140468011004a166401b80170d320202012c08d002201540128599011a004401b801901260334300850e819b00940808599011a004401b801701f203342cc808d002200dc00b87cb03fd024e2cc808d002200dc00b80f902021f2c37a8fc50a120f2c3c58092804b023400880250103041c2534025811a00442cc8037002e04043e581050682))) (q (q (ReplayFast.packedGroup 6 0x22458d42cf811211dc58d42c781122dfa162d03f05c10b0e89c825d1b6a345c02c41bb80e200a402383c1128606ea110c335066e0882107c0710b76438c37b8ecd0296140c004802d0e920b1414f820f0bce0b0c2d985b50122029c07c8495217e1d4416382cf023e3142167c64d0a5214c2163c11f18810b1612e89c71a56300c3cc8b22858701d4230801921d10aee14a84c085670a8c5fe8ee91a350a8e04482a3056633fc15b8c9485672df4151c0890f9a0a8c68882b719390a8e04282b305460ade23b85031cd50ace0448c9700461b8c66642ad8d5203e2153cee91e3e2d22146cb47051a2eb214cc299193a34ac37b8ecd005a09744e3429985320a8e7748bd8853311dc766825d22723bcc59141fb89ea116c83d84c102e6383c6e781fb130e016a147c0890046325a044cfc11b5a022208cd12514e902261fd8119001602240118ca0842b3c0c645420b816a2d7a08cc1190fa906be7538b9a82333a2408c416d812206bc07c416788c20a620b0c16112d1046610a83fb002a082c0b6816704160fec08c416d87f602240118c9902da1b945ec428d9dd22e52105c28f04160a8c393828d210e0a9c1fd801501122fe45f58fcf1f3e1f62153c0710db60224388825d0b0a365c04487531f9e40b464e428d80e21b6c2c2828d07f60054393808901222fe47e782671b2e1f62146c0710db61614048902d0112206c7e7826705190a8e6d6828f16c50a867bd8c4085330514248428f81120fec01141eb823e3b8a0dac1b51fde05bc0f5837f018a131a145c041012e060c6d08dd7233e0a42136cc41232e3342135cbff164e334212fd1c11d25095e23383e484a317441f2424d8a8e0edc51b84368477161472a420f80e2116c1f2858f0ece052c27c8f2105921e9c1074229854e04ac05b41f3850e3b8a0cec67b021b09b48a84089811207cc114823b15fa05140ce90871626072c0868b2304c63dc40068fb306023f920cec1f30452022411d8afd028a37bc048808903e608a411d8afd028a3cc4589824d054e118415b819d161909360f98229011208ec57e8f71001a0b9211dc23b011240aa11dc089047208a404481f320e23f1c57b42399ef62c32115c0710ece05fc8f288271eba026a114c089163a0fec1148015011218a2114c089163a02241fd800b22162c92108cf7b15f907ce0448ae5021a022409fce891645043604483fb001607ca044c8d3011204fc1148211021904fe11583fb01120054108813f00e201f422d84f7047208ec6c483a50d5e1b6c3d380c9081e38642c985490de23ddc1bb8e6284770fec044801501ae3a543c942398422068606b90c2827f022410a8089045604fc6c4815d07f600540d08e8907f63a943c441a19d4a2d0209fc21107f6022400a813f150601e41ff879303423f046504211811208ac1088215029601c403e845b240211c417081db0d1a1a141f282339f4a108a108c08904220856114840084230fec0448015045608446c487a302ba10041e983ed168238745e2421187f600545418079022608543c9420b87f60054105410d87fe13548148c9a81433df4195408987f6002c044821108010226050822b04660fec044800b027e40a474b8bd8811308ac050823308b60fec00587471f8232842778f7b0ee63de462a8429022602240bf810d09ee0094264423388b60fec005814b20e23c8409f87ae81430fec00582331f8202845c4423384560fec00590f901223f044888b88845708cc1fd822b002a08e464c8f3517f908e61fd801521aa08ea115c3fb001608e468f83eb046608aa11cc233047108ee0b38bd884730fec005910b02ce3282119cf5904661dd211bcd41012108ce7ac87271a023ff474b8bfc84633a2468e422ba0523262114c3fb07da0fa416d42258016005208cc015023108461f583e91a4d076e0a582e1240213e422d80710f4e1c3c10881da8443035c05b4219860631ca10ac3ed0ec50676070819c842301c436d85930296480427c82e11eee1c3c21783a4841f10bc7bb420780e6116c88185d30b7d08161438d2c83f7053487041f58b9e0ef20f7c2d1228107b606b883483d705bc89841bd86f602020bdc04d121a3f2c7f9838102f603ec3a541b7883a313a0d8c46f0435069e4928b828333036464f419381de0ef20b6c46f07f605b20c5cf7d009a44940398291057e088c1de85790441042e2bc843708d2042a0b6c4e909c104fe1f6820e820b05fc48640cd87b633d204ec66f013902e61ad82ef038d0206185866f0101027633883e480ab01043a1805500c9024e7b78780804702e4005859901263ca4066802908ee250c84c8f331b32024408981b104ba008c660809d019e46a43c240cd8172002c0498f2900fa04fc0b6818b020a06640668192831704fc05c80931e522a540c585e30f5d062e0b6813f0172002c0498f29032607bc05c800b01260814066416d827e024c79487ad0126062c082809102da04fa0c5c13f031602e42f180f901263ca454a8e86831702e400580931e52069c05c800b027e024c0488041040e05b609a8f291d0609ac668413f812601f45bf862b027e04140cc890d019a0dbc0ae8d0d1db2312a09fc0931e52343c05c800b1a2a0fd467f813f0bc603e4354842b031620542248d0d019e3304252800d08b244ca09fccff0172002c68a80931e52) (ReplayFast.packedGroup 6 0x2e1c2c3852b0b3d0c760cc8017063a0cb478a8f05199d0cb65c28b6f1b2a2b9218ec31d1e2a334c774826d19950c765c28ee916fa09b61e0907284b7138c07c42159d4e2e7a0f5ce9103d613120ccc19906063c5419f4199802e06647818f0505fd066605882fb07f20a1c2c583db1ec2072c12d8ead09a60cb418089750679005e74b846f002e06647818b12833311bc00b8199051e12a410a419988de005c40e83f91d4611bc00b819904da0c745898b0d0a0618f487c8f19018e2c7c6cd8afc863b0fe47518b130c3a2c8a136c3f905aa0d5c7504199833211bc78a80168333334c0cc8c8b04b3438c01141999dd2332a0cbc033016206641368e9704b2064407081450b760354143829311d625e40b18197163e13d447b426d83320d7a12cc1910b76088607080d505260d5c4174199811a066490583c51e663e1481e814f063a09b4665419980520664183833523ce09620cccb27060d02360468199180206641b4908701222bdc1108c031e6205147bd8bc48443149489c822122b50da677b808504ba0d6e89c8c0283330d6c84385bb06be0514149819101c2024406a819886bf3dec74b8afc86b73bdc7c2808504ba44fc7bd913918a50666095828711d502360468c0117d606440cc824715ee0364117852901c223cc11480e905b70a7c04841999e66053c18e8bea811b02340cc8f35164106660cc82db1e6a0fe418e91e7029e00347bd8afd1ed236a218ec2290121066616d80e9048e06644e382639e6a2c8a0ccc529032203841318b23033208bc47942db9e6a2c4a122c24706b60912046c029228e479c7c2808d054109661ed84d284530354114416981aa20e2058c0b11701046e13190c8816300cc16380b116820b8c5a082590bca096416d905b0a8a00ac0b486650b76007c08d87a50c16117429b411b8bd203e4278801f0a8a16ec27a86db0ada0a4c2cb82870cc619a408d42e18a02463a16dc259078a2df42f480f905b638b45c142db81f213c42dd84f505260a1c4e8425984b22d02086c7c10219096601585bb03e6199482d83a304b2007c1da4259878240f20f9c2db170902c601980b116823cd457241eb86fe1cf2058c2c700662d0405885e507f202c45c38b6f03d6199482d85e9085214fc07c84f10a56161c06a915b0b7a1b0c22541eb96fa3a9c8ab8b8281632d043e380b116fa03543328429089213c40ebc5e701f102c63e38b7d20b60f0429f8b8501d22e1c5b7863f01aa161c48480b1200a28720d1c4f5128906768f68d74821b199482d83c120be40f41da40b18b4227d40eb8568814703540958e3b016e001412a831d04b500ce00b8c990066005c051833117fa02c4016851b1ae636d46e0811304ba02440f98c4c8163333c05890990292021c12e90c91a3902c666785e50bd23474048816d0219028e5c080178066005c5b180a30161059e27a8e750e1e2512051c2d92416028a058cb6301620b645ee8167207a2f84215819d15e6038406b89052166240a0cec2d917ba059c81e8be11f0a30d4799814f1a822f6a0b3c3c51f262bca0b2ce75128a18bc6e1825881630b64058903d024732547538c9a81630f14051c5e90bca02c4016851b1ee2044c61a80a31f462c32058cc8b01f2327c0ce852b012243440a7825d010d005e0198123016207ac2f285bb029606ec14a801715ee2fe485d8bfe802f16ec0a581bb1d9a0974041800d052a146c2818a3b05c209f400b8fb3068a059a00bc1a31a4a314c0b2801683470fe42c38ee10cea068c1ec42e199a23a9c66542bb96323a9c58f41eb82661bdc766800d04ba0aec84c84d306ae0b940f583208577052c28d82e11d9a097486482b282673a5c16a40b1806602c409942598576130a0ddc29508b617a42f2825903f502c609185bb052a2b941af8b4301ae1edc14a845b037617a42f28b3d03f6096408980b086bf0d7c14a836797060d867538b7c86bf2b9414a85bb08b606ec2f485e503f6096408989ab169d0a561df8e2684b3140c8ae829504b2070a0d9d0e91f721a4c211841305c9022604481b286b702243f44357811218ea1a5c089174d0d260448cb286830224573433f81122d9a19ec08916a90ce60448b2e866f02246ae43358112344a199c0891a290cc60448d0c865f0224557432d81122e8a194c08916610c9e0448d5886470224687432181122f2a18fc08918e10c6e0448c428633022462543178112344218ac08917250c3e0448cfe86130224587430781123332181c08919190bfe0448cdc85f702245b842f38112337a173c08917bd0b860448bf08587022457d42b381123072146c08917f5083e2158a24826702245a28033024604ca0ddc4f908b60504829816f23b1048e25480228067083c64c820f024606ec0198c211d2e2cca019cbfd163a00cc58e841f01ae20dc1618f511b6e1e14685886883772d1c74b8ae88247083c68d8123051a3bdc2dd81bb041e0acc68042b785262222159c25d041e0acc89c8d1c851b083c091828d05330f048d8428d851a083e091820f05322f64151ce9716190a665b1828905460a2414c8c94841f048c170807d041e0ada170c2e116820b8e74b8ae485c32e140918b4121c60b6e7748b7c859f3ba45cd412381120b3c0918089059e008c65742cf859e0b660448c96859f0b1c044863b17f60fe475082ce85ab)) (q (ReplayFast.packedGroup 6 0x166458e802900ad065e23781310f9102be237841f050e16ec04582b68147394418c40579b321bfc3c240439d2e02bc0218b2300ae3e1456a4057815e010c74b8b23066a3ccc00b8d1d09ca3fe462981430512420c16785e902d9010e0578077003e005c045805708de02340cb802d210e024405181e905123ccc7c283c5048240f48728d8123e2030402186110bd235e415e82fd05de0e2429e82a9091212e20f4c0af00ae028c23780770116065c00f8e9703d22c7c10884f5210e051411bc0a902cd07a623780770116065c843809102562812051c46f00ee022c0cb90870122161c1ab80a280af02bc74b801703d2015c58e82891dee3ccc18a825d1ef631342f4814302da3b0202bc12d09ca44d405781e9083e3a5c00b8ec700ae085477b827304634694048421589ca2c7c57e80e120f20354048890f0cfe13ec350891280af161c27291351d2e005c0838f3300ae02440a18b271881041e20f8afd01c22c4c06a852b11de050c08341e9883e16ec045833109ca44d4096831900ae02440a1829306ae24ba0d7c24b05be165a057c08b015e11bc0588129015e022c2378079016102be00b808b083e07a405880d5015e16ec14281ae83d33d6c11841b7810a065a0d7c46f083e222441b9143052e0b347194107812207746c640cf9d12327a066c41f106d015e27291a4802f015c7828016815f0a1c44440579d2e02bc0668085019a041c0578057011606bc5728017099a11bc045841f020e015c2dd80cf05260a1c3e189d90a0e029c10a86a913b506be2dd8aeb019e17945cb82a71769033600b846f015e064404585bb033242640668293035e06dc09e8287083e03cc49741b7819a06bc04580af0322066484c823715f906be045819103323ccc0898ec7002d033605781910116066484c8057035e033458a41af811602bc0c881992132015c67a80171dee250c12e81b6820f3a5c076c02305a9005e74b80ed002e2c72076c1070a0606440458033015e01e403d80c71e3203b2083c133002f16ec0578191011600cc03b80170046179402b80cf062a008c28185bb015e0644045803300ee005c0d78057019e07a40838f191c4631220f4cea7035f008c0578191011600cc03b80170bca16ec02b80cf067d02be02b8191011602bc03b8033035e07a428d81131d8e34920f4c08b032202bc03b80331ec206bc0f4808b032202bc03b803300ae2cd46728e6918f204f437f8086835f022c0c880af00ee00cc2c387310116064405780770066015c135802d0a3635cc6e08113035d09ae045805704d507a60458191015e01dc019805700523ccc4a189b1022607a4136ccf903e73b1c8dd8c7883d33ccc0898ec7035f33d44478fec815f07a40578e97164502be0f98f05015d033e0158635019d02be0f481910116005c02b8bb7015e18d40d740af83d2015c0c8808b002e00ac05785bb019e09ba0f9c0af03d207cc129cd1d21c63a9c68341f380ae34920f4ce8903d2161c02b8731170507a60c8808b1d1200ca0cec3c521c9033e1e080470cca416c834819d00cd02be05783350116064403b803300ae382419140af83d20b1a02bc0af04a6015c2f290732132179c27e808b032201dc019846f00e2033c07c809109c619f420f83cd148616ac81a844f08e502be02b8253019e04fc045819100ee00cc1fc80af20ce314a057c05704a6022c0c88077006602bc6b98149010e09744e385e922ce03e2057c58700ae094c045819100ee00cc067813f07f20f6422b80910cfe02bc2d1825d1b6a31020b7c1391f4504fe27e816f08ce04f482991d880af015c0458f0503e5015e129813f0322022c0cc81f3019e179402b413f9d2e022c0f980cf027d094e0678132840b38f426941e99d120cd2067c08b0322033c03b8033005207a40428aad0046366427e8feb1b8241cc12e83c501220b3c8dd867f0b4e31420f4c08b0322033c03b8033005211dc0118d9909fa3fac4d89073083e0f1404881e9059e179c2da8e6f01f107a60488587045a19fc2cf4055869a015205cc3930171075601581d480430fbc7c7401b803600820d2c5db0015015e0e983f9034a2c8455e8ab900ad069674b8b1d034a079c59141a58b0e07a4292814d0589033e0f98199040a033c23782ad0045033e120802b0b76008c27e83c50bd241a471390e5034a033c7978c4c840b07cc102802304da16ec14984fd08de107c75982cf0bce03e4271828713b108160f980230b76081487183c1083e0a4c14389ce840b13f42dd8315036a0b8c87c8091020e3ba4628820504a5041e04881071c890b8e17182ce862b346c7748d0085c716ec2f5847103d10b3e6838ee91a5509be1678bbc83e70b8c0f9826d004507ce058846f03e609bc156c4fd0bd20cf407c426f9efe0c520f5ceb31a0d06960b7846703d5066600b81991e2a322a0cccb63002f005c0cc826f063a15741fc81a5055a3c0c5898a9d1532015a0d2c1a501610c76156831d1e063bf4589431d848e02c45c184ad170a2dbc2668529063a141c2b580f8863b26248c38982855b0ab418e8f1506590cfe6918ee91a050cb606f8cd0863b3c5466742ad87f202c45c18451099a0f64753858716fa2e1c33284290bce0ab4252426f863a066400b84fd0bd2179407c832d04de0cf6271909484df333c68e826f21910cb60588b6f060a) (ReplayFast.packedGroup 6 0x2cec5838ac91669045659d87eb166900760458005000e370408a8009008e178406780f9003a035c6a691091a55045600280071286033c59140fd9e66044c002894303e5022e0678d1d0116011c00380050bc2033c23b85030bbe03a41238d2501f233545918d2b09ae18fc117898881db1a840b68e2b01f1011e067804701f9033e02b85e1019e11bc20f80ed0d4247dc46740ed800e015c0028149010e0974067808b0bc203e433c84e30bbe08b48ac85a481a300a4799821103723faa067c08b00ae001c00285e1019e414420f86a1108e09f40b689ae819f00140a4808704ba177c109408b800a001c02b802d0dee107c2f08d730d4205b44674045a3760c6a009c41f143e03e2003ce97000e022c02b80cf01da04540098005003a13f42f080448027001471385e1122e00142ef8d0719aa18fc3b880d100250456002805721c60a62076ce89019f033c5c340db8cf238a2068c45b0b8a07ea067c0570bbe2dbc7cf8b84800f001c045cb231d12022a003c007011501160028d071a3a03e41f9803b09c63ec41218c52803b341c009cea71a49001e02b8e8900260a64002801d09fa341c68e83f300760ebc03d84291d22001c629401d819e349475381ea80270014237850321c6178403e80cf03f6116c6a386450b9a17242e28013003a034402280db02e6070436f81c4819f00141298d24808b44f402282d681172e1c572808b00ae177c5c283a70121022e02b80cf083e028c5c28b810b12149404581b6819f001402b90e30bbe05340028b8506c2162429282c51705015e74b80ed0009011e0118005800a005c6508047022a00142ef8c9c808f011c00282a2808f06940238057022a3bdc12e8005193e14942c48f9f191635cc2f0816d0b49011e0d28047019d022e33c859e80af005c0028ca11d2e015c045800502462c3427a80710de6116c7998289029e057e2f085c5014a13044c3840f00b5022e74b80570246001404582891619048e002828f0611015e00b800500ae328208ac00505b1042603a846107c9015e02b89cd019f00145b1408b800a048a02bc00508c201d41f2858d16c6011e0678005802e011c1148005164a3f7c62a40058116015c0238005021223b40aa4109811608a4084408b808e015c089822900f2058a02bc229008e005c02b8f3301c2022c08a81f48117005c114800500ae011c0af8f3301aa0384045816503a9057e00b819680af0014114804700ae057c0c6816588b6179c0b2415f808e08a40458187002e057c0cc883a80af005c02b834a831b1a0c86640bb8d0607a2023c229008e02ea0c2c017164902ee00b8f351649011e0028047045201d405d8ef7051206142d68256830b005c6848ea71a4d02ee00b8332808f08a4023877f0309011e1148047002e02ec03c8229020f005c5c44047808e08a4095801700f22e22023c229000a005c0c6804709ea3c643bf8b90808f1dfc114818d002e022c5c88107028e011a0c6c017031908a60d28004830b005c0c241f581aa07d210ace4519f108461e08edc822b04b408a8c7483eb107c47741e982a643320eac18702be20a2083c017020e2ee20b2c4f502c9058e00b919882bf057c0b18c7a833304a408a8b5e831b1dfc1a540b18162102a0b4c5df079a40f2085ce750762068a052c4f508b638e483d40a3878a22e2023c3c10cca02942bc8f730215001600280a3008e005c08481339d2e2c92084c0171f0a3dec62a4047808e04242ef81328213042402380a3003e00141af86db028a05a40c684f5046d063628d824482d30514070845b210e091427a8e7503463f74348862f0ca6370c48384c103ea0f32084c04706be011c0518199000a022c0a2816903aa0efc12683b7014a04240c6810a83ab28ec03782ba82d305a4048812b140a3de458f416984c6028c002908701d2421c11680e102d1066679a82d4808f001405180470bbe3ccc77b8f85029e44fc0cc84f50bc203e4847838904fa13c432681d51429066600280a3008e0a247c28f7b189e3a9c62440478146001419a8047003e1b6c2c2845b005203547bd8319028a421412e8199062e3f3c1878f911b063fd480d815d050a14fc21485c50f7d066629291850ebe1692023c32309b200147538f7b0ee60c3c18c8429008e330c2e183bc81471dfc00b8b89058e177c0518b84832f3dec18f41859e6a2bba083cea7173903f674b8338816f08a418d40058efe005c0028d311a3e2e2400b8f35164a3ccc2728ff92106315433f8184800b001419885df1a36028e06a9185036d001608384e50efe065c20f8ff9000a314c19a8f332106050c2f0816c800b13940cc80a301aa04b486e90831c7611d405b83230cea19fc04f8005089e0a9426981430eca043c477833b060203f412e8fe483333fe427285df033235cc11841999e66044c7fd8091028631447cf8c40820f1dfc0cb8f35025a107c59182d509ca3fe486e8475042a0f5c0834197970203540cb84e5058e4374841844908ea2e0c1828429089e06620dbc5e101f1066627d8eda821b1b6c2e1905a8163178428640af828e024202bd033063d010e06a87a8802f015c021808b015e00cc03b81991d2e005c2dd82d9161a326401580b1193a3ba464a83c105260a1c08640b18bca0b6202bc0170086022c05780cf0065010e05780431d2e022c3bf80b1036e)))) (q (q (q (ReplayFast.packedGroup 6 0x186417490bd081a1c2428b85f480471dfc021802309a605bc0228787058d03b61698adc8087061c00a802309a61dfc1a0829f01d9008e011830702da0b1c097807f04ca0b1a011c17303220b54088802300863e1479980290916366402a831303a6008c4e981110972065484f91d6852f01cc36d4043852e0c4c0e9827b0626074c021429784c20b1a149c0150221008e0888225004500160028bd4851b00146114287800a305213ac005180509ce0028be484df00145fe426b800a2bda131c005182d09660028bd284af00145e24253800a2bc2126c0050641092e0028bce848b00145e64243800a300211bc00517d508c60028af4845300145f4421b800a2f62109c005168108460028bd0841700146104205800a309a0fdc005180907e60028c3283eb00145f341f3800a30320f5c00505cd07a60028c1083b700145ff41d5800a30920e8c00517f107160028c2c8383001461741b9800a2f8a0dbc00517ad06d60028bf4836700145f74199800a30c20cbc00517e5061e00282c2830b0014159402380460b1c147818521ee134a0c2c0450222005401182c7051e439c81983188047044400a88ed09a605bc014802302e63dc43a7817b863235041914173808a05be112811082db47240884045800a0112062c0c503a2373a0b2c28112c1058634890df153e062209ac8c7119a110c41b4111800a0a32076c0050ed20306002800b008902be00980af207a001406080f901da04442f48c00822300147c28b41000a179c601826906b503b600280c101f214045ff85e9180203b48718f1f17f103b60028bff178a2f640c384d902c103060028bff0d520fd426b80c120b6199412c853f085203b466185850b7903b60028bd917fe3d7c5e240c1800a2ffc26b86a907ea2fe421580ed01822f1422c84a481db00145ff8bf908561aa436085bb202a3d9451240c1800a3e145a0846117fe135c35486c10b7603b4048813501821af477f82cd057a044489880e31d910306060850302822552060c00517fe2fe42158bd9073e03541c489010182284a076c00508c22fe421586a90d8216ec0a3912f1b520dfc0628a4f129a140c0948bd8815f102c28080f91bc20a14713903d06da00a40578165193603b464f41658816140407c8de1050a40f40b28b8301da2e1a0b2c5bb207a46bc6928d3d1c7e341a057c40b0a021794849836d005600a42dd903d096e03e47138de1015e32746918d3d0cda3414628905b0ba2330a057c64d146a1aa464d8b8319a23dec0949019189e02bc4a34013963a0cc40b28d1d0bca346c0b685e72126004a0b6c00506620f0468083f117fa059468e85e50b7638c46f0828520d505960028bfd066237841428165078a0f0468d91a11a0105960028bfd06620db4014802b1702333c8c8812904360dbc64c41638956393c0764153877e38fa096c12d07c904ee2c385410b7904ce0468032825b0b2407e84c08247182c23280fd0ce6130207ec4650cd20f92076c5870b810346292915a819f04f47f8876a819b09a419a407580ea2092049cfbf0de102260028c2a80df206401a4045851a0114198404781c20332022c045002a011c04488ed00dd022616c804701c201bc06a812d083e23bc7bd8143063101be16c8f5b058d015e1a1882702a5011e00a804700e60ccc03e82c7065e015c01480931e661e040bd83230e2e1144783405789a60b54037800102dd011e3bf82d8808b0cc400a80451e0a42641634045802a011404280470112008c1868340808f0814198404589a6008c0228329064e0bcc09d834b1cbe39a418f404589a6011c02284d3058e397c8768318808b0bfc17d8e5f0089011e269804702760cc2023c2651c820bfa01dc1431e6500760a5851a802f03441444007825607e2002ce97003a048c782800500ae001c00b80cf00763ccc0898047000a23b44a18007002e058c0b240cf81a22e2201dc46f00ae001c00280170075007600e80ed000e005c59280cf139a001402b90e3019e140c76281411f6e43a44bf862f0846183c209832502ba01ec7c8880c819f001423b8007002e2de40678b910416001423b800700ae438c28181b506cd033e002847700ae438c06740ed800e005c68f80ed000a011c02b80fd0a0606cc4e640fd8a061a6413a893b029a3e648ae897f0cc103b6023808501f9033e023800521f20d9a023c0ed000e001400b8133008e35b40678029128626c4642813fa37633e2023c13301da011c0028023005203446e089b1027d059600380171a76485c62f413f800e005c00e813f02c746ec62a413f800e005c69d8c5f07e63b2a099c0ed000a11dc0234123800e0612083c60f0b2e14ea076c12301fa001c00b810701d9048e023800500ae438c0038017020e354c75391571add00ee5ce8ea7177213f401d41158dae1302083ce8901f900ee0038017176200ec1f98005203610a47488b5f0156486a07ec007020d03b67828d6c819f3a5c59c4047800e005c099401d802e347c003c1a5008e001c00285e1019e007427e80fd08de107c076800502923ccc09f8e97167625cc58340fd819e001c002801d00fa03f40ed8d1c81fb033c0038047000a007427e80710292347422d808b821617147cd401d808e001c2f080cf0116007467c80fd1d2e045200ec01d0116011c003800502923ccc2f080cf1d2e) (ReplayFast.packedGroup 6 0x60c0c08eb10195061e0c185bf008905de0c38ffd0302375484b910302ee093c0c18290830f3e9c27f8177098e1ac40c190772205060e11285e10021033606682c6820300b4039810082df01cc00c848c82d3140c70d41638db6171c7e5816880930b440248604828b150452d412f82fe209c8f281bd0135032e35c81830195047603d821282373a2419b4051808600fc0ea403784ce099413a80430425003e04987b3222601cc03e8313018202647e88051006e1f9c00e8dc90012003c0fe81711b42172c2e3852107ca113c22e811d224a2adc553811b158504760a68503037e1a5c09781c680a3444c03e8ecd00a1024e889850300fa0974766881f023a2e1c53980930d55047612e8ecd103e444c281807d04d243bc5618093829a030477d8fd1072602e415583110d160d92028c5030126178408e82071fa201cc11a80f91c4e177c0a2805114e505167e8814d1df60e4c05c816f23e618ca028c093023a140c2f082071fa201cc11a80f91c4e177c0a6816f018e014208ec5df042609d474d824282370fbc7694093829a024c13a825703f6030414a81d107e2046c8398ed703b5046e14a81d1078a09ac0dd90bb03b503060a685030bd6252408e8f57072a117c205816f0aa1024e0a68503006a05d408d845f0622024c2f589492101024e08d845d08be0f7c281840b0f660a541e285e90afe15bc2ba80f902c6207c06081450125058e38d8203229a181415782d30c2905162c4881f1d7a335c0b18cca8237140c0a68073091e45741f2862f0d1608ca060cd251a4e432466840939a0e42ec59140378a0601f406080930816024413f814d006e452c2ef857f0aea00d408d915d06aa0d3c7a281c71ea2181201ac24f013600d40e1411b84fe140c20580370ade15d41ef914d00e617a43d985df014e15ec2bf8295229605340ae817502e2046c6d08f4505560d1c8c0411b88ba113c07c814d05220b4c34b8751034e05b40a28c531c3a046a0a2c17b028a069a0bdd08d16f905b61f783f51a1100de13f850308161ecc0b791291b42025c0b6912900e603e42f585cb0b8e0f9414d83bd079a00dc2fb8603157e2adc5538ac30a6a149421584d7149105be0a6819f038e369c29c901082db1a4408e85e1072a1bc422f80ae828b42ec76b8afc825f0534281915d03ee3e6208dcbb715da42ec5cd4093842602440a6850302361a442f4811d0bc23d5c1ca901108be070c0e385390125046e13a811b03f6177c713812f0cea371a097c24301f2053428181a31f3224fc0ed411b829a09d428185bb0236068c0ed840b0bd60a541e281d1217609aa08dc25d0a4d0306889821323fe140c8748fb902820d146b8850321d228047dc40b7810a046c0058071016e03041a48c3521da0c0a060c0710236010c060907102f502de7bd8071023602da095c05301c1046e060804300e20c4c0be40959efa0254195860501f6087401340e7870608d2038c07105b602442c882790d1216e406080850bca43f2038c2db00e102860508da080e301c404840af9f7e032c35f4071808602bc2c69099208a43640a180091b4202840578043025e436400480971b4242642c7858d00e217947eb83bd096a12fc7f985e7057e37ec0cd81ff01f101c60578043025e4364004809702ba41140a18da11abe0e0484c8279010a163c2c683df00e2156c07386051bae16a415f85e70bca16ac39188db06ba0ad468f812b1941039e097804321b200246d080af208a050c6af804321b200246d0858f0b1a156c04b815d070241140a188ed213209e404283df00e218146eb82bf01ce16a42f385e50b561c8c46d835d056a046c8a7812b81f204ac275897b08121e3a08dc0131a2e20ac08d412f815e163402240af818201c41f280af0a7611a40978090826701340c9412f8086426486c800906560b440d28604815f01c41f281a50122010c476904521b2050c004846d012e12c425d840b0bca02bc1e6412b9db2314208dcb11197232f47798ca8815f064c021c1a5008607ea046c07100e6084a021c043010a08da021c0af00860a7c1374043811a086c0218ef71eea09aa057c08d0122086c09580431dee3de4135408da132024405a82571b82033c00681db05ca3d84137407788de01dc099404384f209dc11b825d0086090c0e5852907ee0782021c5e5022100fe088803d807a09ac01f8f75006500fe10d803f019e00cc70481da807f095c019803d1cd209aa019c11b007a01dc019826f007e08c428d81451ef6094a01fc077006609bc046803f023608da01fc0d9210e064401e803f077e17a41cf838901c223f201fcf9303a100f677b825d00a6161c0218013007a00fc2d2867f012100fe799803b0292095c7bd821a807b044401e83c50a4a090a01ec04302223bdc12e802900e200f4839840b09f614ac2918053002604442929167036a00fc0e0403d808600f42918053002604447998113002e00a42c380710a4a14ac0578dc1036e00fc0dc40af815e3b1c0f440af87e23b1c7568244807b148c02980430026044400b802900e20644295803d1ae600fc2728525234a07ca021c11100a601dc2378033011a0f14057403f878a09040ce8d8123e218441778f44807b06cc69e81968043084c099820a800310ac1f784cd08a2329c1d68021094a111c2248473000200f401f83710cba)) (q (ReplayFast.packedGroup 6 0x12028d0ef0d562e1a021c105000900f60c08dce8077001401d84670b8e03ca01dc00502fe026a01bcc9f04d22d8a01ad1170009007e27a845b002205440d1810b0229005600e8005052e13d409181830b2e041c01080a500b61ac44b3400f803e003c002801d006a00540b14035803a1d6c0024015800a00740868438801f005401a8c9b034a08240d285df001e001201ac00b0235005600281a5002a00ce0d28b83000a326c2ef800f1c2d007e68c8011193100760398004802f0f040034005806e00cc002800700223dd410d4005830e005c20f8111000a178401984fb003e004400e8089038a00f40c2401d803a044401a827303ea01e401e8212806b139406a8e3b0ee601ac3fd8a1b121e027c21483c100be01740318981043e158c51f40058066004400f8005003a3b9411484e508f5001600e80351ef6010c33c91f7000a00ec0b340438112022c0cc403584e619e4114401f806a084c00f855d002e028a01ac0330022044402185df006a07d401e8272806b007c0888033011e13ec2ef8043003a09d4088803d1f0607e200fc017083e001c019801101c2101400f8033806600dc0ed8ec7022200742ef8034806700dc0198ec703b500ce088801d000e00d406b85e10066090a01bc01704dd00ce88480f8803b044c09b8f330425005e00b8111006600dc10d827500a2084c23b814b003a00f4003823703f614ac2ef824301d2091c11781df03c6246c00180ad00b10146019801700a101de03f80c721d208ec084405180f600de12e821b04ea3b340bc4033802e044410d803304ba00dc28181690d32446422e88fe8067010c08e401788de044400b81fb0efe084c021803304e9005e028800701a6005c3bf821300ee04440ed84d91a7a1dcc0e88429089a023407c864d04860efc1db408d82221404054407780ee19b412b4051802e0144088877f04263e142ef85e100ee19b4125808b000901de7bd824480a30144021813e80a3005c08880770efe084c905808d02223e14905846f006601441439197042101de03b813f8efe084a03bc19102220a2403b808d84c634f4102408b81aa461200fc0110435005e008821b022213d43bf808d0426010c00b83ab003e023c7c28f3300ee053c0458f7b04b1022e27a845b02bd007e22d81110efe023400f80170756084c02184f50bc2171426080a50216053c0bb4037806e024200bc77f0426010c13a845b02221dfc046821309ea00f400b813f0226022a00bc111003e005c131413f8292044400b81d081473c1420f81110146082a09ec737091d00fe31286588043183c2fd8422803f008400f855d006a07ec01f8213008600cc03b828c807f00443bf821a803f007c010c1fb002208840f5401f802200d40fd801f03721dfc010401f802200d40fd800704de086c00f84f508b640f42f4812d077e10a47f181d0806b06140fd8035008600fc003846f083e035c09e827301c206a209ec0111ec2014201ac1fb02ae04f40888035027d055e0fd8113008600fc13981499ef2001a01ac03f008605240a18211007e010c7bd8272804b140c04d824f006a10ec2b9814d02c9001e003807b004a09a459141478bf2462a0a2c4f502fe256c1278573013504be4dd90ab02ad027604e8310825316440794007800e2b92079c07307c902d63548144804b09ac05a802501e31bec8f14025804a2c7458f80f1004a2c7405a826b14d629bc0b5890d00022c62012c0b504d60b542f387f122262c34079839f071204a40128826825309ac8898b0d164a03e40398b1f014e1aa407080d5120103ce0038ae505aa09ac8898b0d02521fc459280f91e32051c07084f5096e03544788b1e816b02d40798b1d034a0b5413585e701f2001c5728afd018e08e434c85e700e60044281814d014e179488c90bf0ea103ce16a80f3161a179c07c8011163e134457e8457000e063c57240f3800e3d6c57240b5800e18ac572400784d6001c5918071016a2c748dd8afd1cbe08ac078cb0d21ba2c7a05ac007164609ac0428b1300e20c4c0be80b515f9001e13580f1000e02446b9814f16260654041400784d603c4189817d15fa001c592858701e62c4c29581dd0b4103ce078801d047103c658e826b0326024439291bb163e04bc57e400785aa09ac0c98197012e09ac048815d0b32001c0798b1d01e22bf472f812f161a08fc58f400784d6024470b817d15fa001c07841978012366412e85890bbe365c59041939ae62c4c1358193032b002473c8da08327020c4d8814f02862c3458e8ff915f902a617080a8819f3fcc12f8132810315f43a84011810200440678187808606167828212819f061c040801104ea033c12b8185042600f40fd8e510bc2096a0c2c1251c09033e00880cf042609d403d8011019e05e6134821282cf01e4109413f808600f409f8210810302040b3801102f2084c23880431c2d05e60b3845b010200447448179030a3c8487c814109a637941264179802209d42f3808082cf00441374081802209bc008845b09f20204046821300863f340a584910c5e3b340c38167069e070c0bc87231b8613020c3c0110221020674480808307116c0968123020e060a040c01103ce09d2012c02501020df483d41839b9e029416686b882ef261c1004045829a02e2008c04502ee0042022cffd030601140c3879d02ee) (ReplayFast.packedGroup 6 0xf7c08e804d0086011c05785e70b220afc05d80f92006066c34e4047803e0214000800b00ea057c1df80d1019211bc02180cb00a6407c023863f01ae08bc0d7898481af002c000804d077a10a40af83bf193a0364272844881a316a407440c98086032c00f8053000201d40af901f001610241df804d077a02141ef806b019200d4068852918a23dec64e40d18016000403a815f081202141ef804301a21244089804d077a014c035801f077e407c06580c9006a035c6288e2f1939035e000807502be014c00f901f237a032a068c0cb0002002c03a801f00a6057c80f83bf0fee346a064d03b091a346c68b8d19193214a426c89888087032c000806b0016013403a83bd0192007c029815f203e10241df808507be004421b903b0bfa123428c80431a36345c294898480870044000806b008e002c0268075077a032421b860b1f7e007c042815f077e17f428c84092076032c029901f2366002c2f385ad0ca6010c0d6879510b1032e00f8053000201d40af901f001610241df808507be0474035804d19a6032c05785e70b5616442d482bf2006066c02180bb103206b40b2915d2132166c6208ccf024a2dba065c047003e335c000800b00ea057c1df8cd3081201341de808507be16140358cd501a219d40658cd1002200d41508c8a819710a40ae849707ea3d8c81d8c41091a059466790b919150216000806b00b201d602380ef000101660268058808f000401cc11d0b8e01d200fc001003e01ac0d281830002007c06580d70016179c07c81a50bca0214035804d02ae0474057812d02e2375c15f85ad0b5216ac0cd8f0f04061a741788553008e043c01c40d7834a01340ab811d0296035c00c812d0266375c2d685a9039d035e0c1806a8197002c00f80010bca02d6204809e803f0004026800b003e35340a9401f803e000408e85c70002007c03ac11d00d601342e58059877a0a6c09640478022008a021c6f10d3a03e201cc03917023eac626403983623b1c7348c4e8047014c20f81a0803f00040a5807d0266012400f8043086e17f430791b300e9007e0008023001601ac099829b009a055c0248053025a051c6e191b3086e00442f5804702c2007a011c02d02020164067401b81fa032a000cf93003600040058d031a02004464a81451e01006e00090bb1a02002c00d8023192a04d42ef85e5189205b468483e71a0d008e85d80011a0219b43bf8c4916fa1e847678f5519960a7c0838e791a0d006e85d80011a02006c07c80530016341401185030812038406b89030c9a42fc485402380a639ac005401b801617a42f085e71a0a05b46848d070b0e44e488e825d18923eec1348b7c801b2e1407180b5171100060068001001a11bc029801b008e340a00dc46f001639dc02a8c9a801b00440068f931a05003600d811f001a312409091bb1a5220043b7400d8036047c0058451002200e41f783af001a200423a80f9093612642f385e11db2314c2f48c550276314200dd0bb1e0a2df2000d0dd192a2a3c5458000801b06c409081391892313c03883ef08a23b4c629400b801a002c0b9400d80a6008c147400b852602dc163800b1f560c62005c2930016006c08e8059052602dc163800b00fa1dfc16c815102920dec006817880371184003829300160ccc1878e7705b200440a8814902820c8c77f801b1e4203e43548007061e39dc16c801106460f24107411b87ea046a0c1c29b026502060a680811f3102be0b18180812b02bc334846b0219009622d8434800b0094002401d800a007404a40a181420012057c0af000904ce0998004813b007404e4145828a0012065c0cb0009054e0a980048303181400240cf803a033c002409381260012080c101000905be0b7800482ff00740c140f181e20012091c01d024503f600e80fc81eb03d4002405780ae001208cc119000905f600e86da82f3062c00240eb803a03aa053c01d014d03be077800482ef3bec0024175865600120b8c01d0e4505ae4ac800482d300743864167803a18420b2ced10009058e38080048033007400c40bf817e00120afd1bf0009055e1c0800482a3448c002414ba24a00120a4c2b9000904fe7f98004826b444c002412d803a40d2094cde10009047e72f8004823b3f2c002411ba0ea001207bc0f70009045600e86628133026400241119ce60012025c04b0009043600e83e4821700740f8404180820012013c01d004d026e04d8004812f025c00241079b420012082c16b000903ce0b8800481cf05d4002404d809a001201ec005007a03d2071c5590009034e069800481ab001415f82ab1e8a1812069c79b0e361812024c04900090316002804b042e368205dc2bf05960e82054c01d000a1fb4073809a814b00143ed8da081471f245b1409f800a007481891bf1f96243414d8250811f007427a845b0259023667c8139023e31ca044d1111ec62e7203fc45922a501e61608f4a80e7007435f86690f7901ae486800480c744a4002405f800a11ac094405d8c8e259202ac01d000a011c020805d00220a24014818100763ccc0aa8d730516026406285e10f023bdc1a9835900aa00141b68917083e010402f8065096604d202fc41f01c60bf417c88af00be236443588d711aa0b7444c405f883e1024466843f1191011e00380d70022011a02ec011017600ee01d8059a3c6))) (q (q (ReplayFast.packedGroup 6 0x304020801700ea055c00980d8806f41941418037136e26cc6de8441138626b429c88f4802739b46eb8281003e419400980378a4a0854510401392e247844d6400d800201040ab80d9034a375c0018503034a0004020809701e6036409a8181043a00340158047004e06ac76f813c801b000c71380010082005c03a8503034a060416980d9043a00dc2f380bb1cda066c0ab8135013a0044018800d00261a744c78cfd0562049a027cbc11c3a320a006c0030a0600040d2804904f601040c082d31c4e005c03a80d9043a00dc2f380bb0022055c018813501f202040d3817b09ae031c006403780fa1a4c2d585b10eae0062009c04102ae04d404e80d9034a39b42f38097035a01bc8ae83631ba24432001c0110006179c00080410bca025c0b2809f02ba069402480370026045c02780f906e631da027c4cd23d23ec46324013802635aa01bc003000200440208165034a012404b815d006e004c6b28c751e462ec201bc0030002004402081650bca179c04f81a50092025c0ae80f909c600dc02780ab03b23c7c76c8b58809f3b1c3ff403789c63ec409b8ec7189d000e00180370022010c5d78001176e010426681651ca22d72024c041012e055c06c802900fe020a01bc037000201240008041012e05740b280111db2313a024c037009e11442668041012e05940ae805123d207640248017023501467638036809f1664001404983b200e40554037800216640208165006e00d411340378b3200b45c04033912e02b441b40058086001200fc02d05020044031810702ae06046eb81cd003e194401580472306035a00fc1070302088c04b8049026646d402c40058526389c0c88011005a00d400280330072177c03e865101b200541428177006e0462002c293003e00b41408589002200d40278b83000a039c85d80d90056168429180d6809f0004064809f16f9007e1498049005a162471381350a06004406180c1019215ec2bf857501ea03540298641003e0434227804f172e02245a9404fa1762b145dc401580560052021c03500f500de2c4840280631734039402d80060a4a00ac0d10109000e00180010029008e02a850c802b010406c80290176055c2ef8dd700c9000e00180230002010406c8029012e020c6cc8f71017a053c0ba803102fa00b42e38014805b1e840168039019d008e0018037006201540008022806f000c01b804300aa02c401c8650808700dc00180550202107c0958651120500de28d802d0006010406c8097006e015400e40378006178404c8d730a360554020809701b203fc072403184fa013a011c0410052025c0ab80831b3202f48964003800601a4000809e8007008c01b8011006a000c68180111a3200c422b8011008603dc5628cf501b635cc07c85e119cd00c608f8011189d000e011803500a20fbc21583af000600c47c38285020d0146028802d0a36016c000804101b2025c0ab807f9bae06ac023405b8bbe00042f080991b6a146c016811f0082036404b80f30356011c08587f301c9014600880f50046162401b841f00a2178405485df045a03a45238a39093e12841ec40519a023d846844037806e1bda011c05100463b3c70b805b005a36d4000804101b2032404b8157017a06240be903d0b8e005c00a405b80a2008c70b827d1b3200a401a812b23f1008e0288023023e015467c805b18e6358c10c807e80b70144011811f011a015413640238046016a042c0cb008d016e020809700523664028827d019202f4041815701b2016c08f81ab008e375c08585c70fe6043202dc0d9050a010404b803502aa03fc07d810d004e16140e4825480a335cc00080410052025c04189b1029e050c02a81ef02ea147c0b4403584ba00d4027cd99006f00040144035806a09a401a87d3006e0334028881f04ba000402080d90056060473682d3042e08740428167008d00de0668051103e097402785e101f2000456180c9010a34ac0458036809f00d468e804f1a4a00447ad8036809f037c01ac04f006a00dc008800117022e0c020816503623b1a01ac04f03222e0400080411ff22d3c01a8b8301463b1a027c04f00b5021603e814d026a140c02080c902ae030404e80b902ed016e0668037103e00040648092809f013c5c1803b01d5013e0668051103e097426c804f01f20b843368b4e809f125c00086c10192027c5c2804f01ea264c3268790804305f427a8123010a165c348802100b503ae7bd8b4e81870a5401c80c0817b0b0406180bd02d2011c0f280ea81cb043405785c70bd5038e1cc830b024d03860208097020a03768a1840900d900fe01f91e100b5032601580c90176019206cc041020d035e6eb80d2813f005c04f405380a60392017c053005d019e0298248800f019c003406580ca001a023c047000d01b6036800681a3037400340cb847a001a064c241000d0186030800681770f1400340298052001a015c02b000d01060208006814b36e4097408589ea05fa02bc05702b5006e00d80a680eb15bc05240698bbe054a033c04100cd01960208068808f010403240439d6a000400382850251007e0a391b308450006000800b010a161403a815f077e032c02186750b5618fc00f859f1a55007e0218001001601d40af83bf010a16ac065863f003e0344029901f2379010e005800100ea057c20483bf010a) (ReplayFast.packedGroup 5 0x1c02a800a804b001c02a8007001e0bd417b899b0a1a040c43040218d821734053401380160084442802510ee1b34009887e804b0084442801f00161b0400782f710f22204364840910fd0086360801b8152006c35a81710b9a12f404d401f800e0066001800a8027102443c4011800e004402b400d86a20e7a003c001000e00340028292800f003414980070082055c06c80bb0bbe06046eb802e800f010400c80bf000e102c00991430301006600c80078a0213d40208157012e03640068409000e17ac2e38108803303640208157012e0034016840b013e006407a801f04fe00ac05e80470026375a00fc03510fe20b4220887c8033003401a802d02fa171c8d98e6d004200f401f828116e9003600f801900161794328800d025607b200cc00b0bca02d40a5801f004a069400c8132803f007c006c00d0015007e00f800b0bca027a00fc041034a009c00585e701b2055c0c0801f1bae037478c402fa28601b2013c027005e179c005402f80160e7c07884610082069406c801d00be025408680af02ae39b42d685ab018a450c070869d008e33f401582b101c5009e020800b0bce007e0d2801e804b069405b85e70bca0a7c76780010082012404f801f812e028400f808e800f464c03c800700da00ac059401f8c9233ac012803d081e05ba00cc04d02ae01ac08e81a50536043400c81590b5216b409f8dd709221234101821d238e00bc013401d8bca0364736819a802f012c0208fd30e360bb40334015820e025c01480831b32007405e816301fe05d2009c0390ca2018c06c85c702fa04240ba400f82d60e82002c0030002007c0068041012e05740ab801101b200c471380bb0a0604d4237819100fa004c04c85e1001e039401a844f00a60014027805109ae05dc0688015008e09fc79580a4800b000c000801f0026178402080d91c4e02ec04c80e5089e003404b815d026a01f400b8015000a05dc5448e1d14f5005e0008041000604d404b80f3003e004c2f080d91c4e02ec04c80e50fe6014c0138157013a003401a8011002e03d4281807d04fe03b401b804502ed014e006800101b2000c00f8013006a0644237800f0bc2389c020801700ea004407a8157006202ec281802b00c2419413f8053041a016426b805c80b326cc24c89c480a7000c000801f01b2004c006802b04fe389c83280610bc2010405d809901ca113c01a8135032211bc007809702ba055c00880310a0601f4027805119a6135c0bb80a505d6264200fc0290ded004e0018e27026a000400680bb0182007c01a8013044e2ef44e38bbe80a32b8403b8a78803f02ec00f40138006389c00080bb001a)) (q (ReplayFast.packedGroup 4 0xc20f90c4800700040c88041001a000c002802c8007000c2f38009000e107c01a827f10f5002600081910056036400485e10005002602081570302375c8a180468007000c07c4001800e0064004800100162d8c01480311b31002e021800303ae002a004c003001603e42f380070122327c0168b63113a09c2002c5e50029000e360800b000600d40d28001003a002c002800100120362006c00700a9002600480030d8200d40d2801b1cda003c14e4009800609740048035001a026406280110b62034a008c009000200aa006c007001a000c01a81150d820974004862d034a005c0c0400d8016000c2f280348013001c00f80030012003445386750022001c275847b1c521ab4228803b17050046275813108f500365b18261191500260038003006a045400f825d0d8236640438071001200341ce8313020e3c243274003800e002c0018013004a0044003800b00aa001c01886c10a1a02a401380071bcd00460128013004600bc008800100420362017c0230d8202a400381110319008e003800b0d82008c003841f11a222bc36688c8804f009c45b88b50d8a22c2013c02711d21b4c47040278d8e1b3446f40258026002c360908f02d60e7c0078347069e0bdc17a8025004e00ba018c279005900be003841f0d8214340198750804f) (ReplayFast.packedGroup 0 0x1c0b980070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26507 : (runProg 6 (evenMask 217) (s26507,get4 s26507 0) p26507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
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
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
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
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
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
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h34 h36 h38 h44 h72 h74 h85 h88 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u56 := (R u120 Z2859 120)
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
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u149 := (R Z3517 u193 193)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s26507 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4624,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z930,(R Z5677 u42 42),Z930,Z930⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R Z7114 u24 24) u88 88),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z294 u72 72),(R (R Z4810 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R Z6246 u24 24) u88 88),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2359,Z7393,Z2359,Z2359⟩,Z3180⟩,⟨⟨Z651,Z5011,Z651,Z651⟩,⟨Z1447,Z6770,Z1447,Z1447⟩,⟨Z2475,(R (R Z7654 u24 24) u88 88),Z2475,Z2475⟩,Z3568⟩,⟨⟨Z768,(R Z5382 u42 42),Z768,Z768⟩,⟨(R u91 Z1596 91),(R (R Z6976 u24 24) u88 88),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2693,(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4728,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z979 91),(R Z5761 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z2166 u74 74) u108 108),Z7159,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6450 u24 24) u88 88),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2399,(R (R Z7432 u24 24) u88 88),Z2399,Z2399⟩,Z3208⟩,⟨⟨(R u10 Z678 10),Z5089,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1507,(R (R Z6825 u24 24) u88 88),Z1507,Z1507⟩,⟨Z2537,(R (R Z7677 u24 24) u88 88),Z2537,Z2537⟩,Z3786⟩,⟨⟨Z790,(R Z5466 u36 36),Z790,Z790⟩,⟨(R Z1657 u88 88),Z7010,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R (R (R Z2776 u38 38) u56 56) u182 182),Z4226⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4755 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,(R Z5799 u42 42),Z1031,Z1031⟩,⟨(R u44 Z2230 44),(R (R Z7308 u24 24) u88 88),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1381 91),(R (R Z6482 u24 24) u88 88),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2429 u103 103),Z7480,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3264⟩,⟨⟨Z701,Z5145,Z701,Z701⟩,⟨Z1533,(R (R Z6889 u24 24) u88 88),Z1533,Z1533⟩,⟨Z2600,Z7774,Z2600,Z2600⟩,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R Z825 u72 72),Z5494,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1851,Z7033,Z1851,Z1851⟩,(R (R Z2830 u56 56) u183 183),(R Z4382 u36 36)⟩⟩,⟨⟨⟨Z183,(R (R Z4782 u8 8) u72 72),Z183,Z183⟩,⟨(R u21 Z1101 21),Z5852,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z2311 101),Z7362,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4888 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1400 27),Z6692,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2446 44),Z7554,(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R u120 Z3299 120)⟩,⟨⟨Z728,Z5214,Z728,Z728⟩,⟨Z1550,Z6931,Z1550,Z1550⟩,⟨Z2651,Z7811,Z2651,Z2651⟩,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R Z908 u2 2) u146 146),Z5571,(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R u101 Z1902 101),Z7077,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u120 Z2893 120),Z4526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4656,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R Z5710 u36 36),Z934,Z934⟩,⟨(R u120 Z2054 120),Z7119,(R u120 Z2054 120),(R u120 Z2054 120)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4817 u8 8) u42 42) u72 72),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1173 u24 24),Z6284,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2371,Z7397,Z2371,Z2371⟩,Z3193⟩,⟨⟨Z665,(R Z5015 u36 36),Z665,Z665⟩,⟨(R Z1494 u85 85),Z6777,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2482 u108 108),(R (R Z7658 u24 24) u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3579⟩,⟨⟨Z773,Z5397,Z773,Z773⟩,⟨Z1622,(R (R Z6980 u24 24) u88 88),Z1622,Z1622⟩,(R u37 (R u21 Z2710 21) 37),Z4112⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4734 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R Z5774 u36 36),Z989,Z989⟩,⟨Z2170,Z7166,Z2170,Z2170⟩,(R u121 Z2975 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4846 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1329,(R (R Z6461 u24 24) u88 88),Z1329,Z1329⟩,⟨(R Z2406 u175 175),Z7455,(R Z2406 u175 175),(R Z2406 u175 175)⟩,Z3219⟩,⟨⟨(R u10 Z682 10),Z5099,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1511,Z6850,Z1511,Z1511⟩,⟨(R u34 Z2557 34),(R (R Z7681 u24 24) u88 88),(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3859⟩,⟨⟨(R (R Z802 u8 8) u144 144),(R Z5472 u36 36),(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7015,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u120 Z2780 120),Z4252⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4759 u8 8) u42 42) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1040 u88 88),Z5817,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R Z7334 u24 24) u88 88),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4869 u8 8) u42 42) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),(R (R Z6487 u24 24) u88 88),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2434 u103 103),(R (R Z7501 u24 24) u88 88),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3270⟩,⟨⟨Z711,(R Z5159 u42 42),Z711,Z711⟩,⟨Z1538,Z6896,Z1538,Z1538⟩,⟨Z2627,Z7786,Z2627,Z2627⟩,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z830,Z5507,Z830,Z830⟩,⟨(R (R Z1866 u98 98) u108 108),Z7059,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R u120 Z2837 120),Z4416⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z4790 u8 8) u42 42) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1105 21),Z5867,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z2320 101),Z7368,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4903 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1404 27),Z6725,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2450,Z7560,Z2450,Z2450⟩,Z3306⟩,⟨⟨Z751,(R Z5270 u36 36),Z751,Z751⟩,⟨(R u27 Z1560 27),Z6940,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R (R Z2670 u36 36) u56 56) u180 180),Z7837,(R (R (R Z2670 u36 36) u56 56) u180 180),(R (R (R Z2670 u36 36) u56 56) u180 180)⟩,(R (R Z4018 u8 8) u72 72)⟩,⟨⟨Z913,Z5587,Z913,Z913⟩,⟨(R u37 Z1960 37),Z7081,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u120 Z2902 120),Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4668,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z945 27),Z5727,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2096 121),Z7140,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R (R Z4826 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z6304 u24 24) u88 88),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2379 u102 102),Z7410,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3200⟩,⟨⟨Z670,(R Z5026 u42 42),Z670,Z670⟩,⟨(R Z1499 u85 85),Z6787,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2486 u108 108),(R (R Z7663 u24 24) u88 88),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3596⟩,⟨⟨Z777,Z5436,Z777,Z777⟩,⟨Z1642,Z6990,Z1642,Z1642⟩,(R u101 Z2734 101),Z4146⟩⟩,⟨⟨⟨Z88,(R (R Z4738 u8 8) u72 72),Z88,Z88⟩,⟨(R Z1011 u24 24),(R Z5780 u36 36),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2209,Z7171,Z2209,Z2209⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R Z4852 u8 8) u72 72),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1354 u74 74),(R (R Z6470 u24 24) u88 88),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2412,Z7463,Z2412,Z2412⟩,Z3247⟩,⟨⟨Z686,Z5108,Z686,Z686⟩,⟨Z1516,Z6861,Z1516,Z1516⟩,⟨Z2582,(R (R Z7685 u24 24) u88 88),Z2582,Z2582⟩,Z3873⟩,⟨⟨Z809,Z5481,Z809,Z809⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z7025,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,(R u120 Z2790 120),Z4308⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4766 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1047 21),Z5829,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u37 Z2278 37),(R (R Z7339 u24 24) u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3074⟩,⟨⟨Z570,(R (R (R Z4875 u8 8) u42 42) u72 72),Z570,Z570⟩,⟨(R u91 Z1390 91),Z6580,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2438,(R (R Z7507 u24 24) u88 88),Z2438,Z2438⟩,Z3277⟩,⟨⟨(R Z718 u74 74),Z5175,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1542,Z6921,Z1542,Z1542⟩,⟨Z2639,Z7793,Z2639,Z2639⟩,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R Z878 u85 85),(R Z5544 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1870 u98 98) u108 108),Z7065,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,Z2845,Z4464⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4796 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1115,(R (R Z6054 u24 24) u88 88),Z1115,Z1115⟩,⟨Z2345,Z7375,Z2345,Z2345⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z639 u5 5) u141 141),Z4920,(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨(R u91 Z1424 91),Z6732,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2454 44),(R (R Z7635 u24 24) u88 88),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3313⟩,⟨⟨Z755,Z5321,Z755,Z755⟩,⟨(R u27 Z1572 27),Z6951,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u120 Z2680 120),Z7850,(R u120 Z2680 120),(R u120 Z2680 120)⟩,(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z921,Z5601,Z921,Z921⟩,⟨(R u37 Z1970 37),Z7087,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u120 (R Z2911 u88 88) 120),(R (R Z4556 u36 36) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4704,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z970 91),Z5737,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u121 Z2109 121),Z7144,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4830 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6353 u24 24) u88 88),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2388,(R (R Z7428 u24 24) u88 88),Z2388,Z2388⟩,Z3204⟩,⟨⟨Z674,Z5081,Z674,Z674⟩,⟨Z1503,(R (R Z6820 u24 24) u88 88),Z1503,Z1503⟩,⟨(R u121 Z2519 121),(R (R Z7673 u24 24) u88 88),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3718⟩,⟨⟨Z783,Z5457,Z783,Z783⟩,⟨(R Z1653 u88 88),Z7005,(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z2753,(R Z4156 u42 42)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4745 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1019,(R Z5790 u42 42),Z1019,Z1019⟩,⟨(R Z2220 u108 108),Z7299,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z2998⟩,⟨⟨(R u27 Z518 27),(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1377 27),(R (R Z6477 u24 24) u88 88),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2420,Z7475,Z2420,Z2420⟩,Z3259⟩,⟨⟨(R u10 Z690 10),Z5125,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1527,Z6881,Z1527,Z1527⟩,⟨(R Z2590 u98 98),Z7701,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3880⟩,⟨⟨Z816,Z5489,Z816,Z816⟩,⟨(R Z1813 u103 103),Z7029,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2804 u102 102),Z4362⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),(R (R Z4776 u8 8) u72 72),(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),Z5844,(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R u21 (R Z1067 u5 5) 21) u149 149)⟩,⟨(R u37 Z2291 37),Z7344,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u44 Z583 44),(R (R Z4881 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1394,Z6606,Z1394,Z1394⟩,⟨(R u44 Z2442 44),(R (R Z7511 u24 24) u88 88),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3294⟩,⟨⟨(R Z722 u74 74),Z5180,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1546,Z6927,Z1546,Z1546⟩,⟨Z2645,Z7806,Z2645,Z2645⟩,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z896,(R Z5552 u42 42),Z896,Z896⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),(R (R Z7070 u24 24) u88 88),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165)⟩,(R u120 Z2887 120),Z4508⟩⟩,⟨⟨⟨(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R Z4803 u8 8) u36 36) u72 72),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨Z1141,Z6088,Z1141,Z1141⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z7389,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,Z3172⟩,⟨⟨(R (R Z644 u5 5) u141 141),Z4980,(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨(R u91 Z1428 91),Z6739,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2465,(R (R Z7640 u24 24) u88 88),Z2465,Z2465⟩,Z3512⟩,⟨⟨Z760,(R Z5354 u42 42),Z760,Z760⟩,⟨(R u91 Z1586 91),Z6957,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2688,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨Z926,(R Z5654 u42 42),Z926,Z926⟩,⟨(R u37 Z1974 37),(R (R Z7109 u24 24) u88 88),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2931 121),(R Z4592 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4640,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z931,Z5691,Z931,Z931⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R (R Z7115 u24 24) u88 88),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168)⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4811 u8 8) u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1147 u88 88),(R (R Z6248 u24 24) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2362,Z7394,Z2362,Z2362⟩,Z3181⟩,⟨⟨Z654,(R (R Z5012 u36 36) u42 42),Z654,Z654⟩,⟨(R u21 Z1455 21),Z6774,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2476,(R (R Z7655 u24 24) u88 88),Z2476,Z2476⟩,Z3570⟩,⟨⟨Z770,(R Z5383 u42 42),Z770,Z770⟩,⟨(R u91 Z1597 91),(R (R Z6977 u24 24) u88 88),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2697,(R Z4088 u42 42)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4730,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z980 91),(R Z5765 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z7160,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R (R Z4840 u8 8) u42 42) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6452 u24 24) u88 88),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2401,(R (R Z7433 u24 24) u88 88),Z2401,Z2401⟩,Z3209⟩,⟨⟨Z679,Z5090,Z679,Z679⟩,⟨Z1508,(R (R Z6826 u24 24) u88 88),Z1508,Z1508⟩,⟨Z2541,(R (R Z7678 u24 24) u88 88),Z2541,Z2541⟩,Z3792⟩,⟨⟨Z793,(R Z5467 u36 36),Z793,Z793⟩,⟨(R Z1658 u88 88),Z7011,(R Z1658 u88 88),(R Z1658 u88 88)⟩,(R (R (R Z2777 u38 38) u56 56) u182 182),Z4242⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4756 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1035,(R Z5800 u42 42),Z1035,Z1035⟩,⟨(R u44 Z2233 44),Z7312,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1382 91),(R (R Z6484 u24 24) u88 88),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2430 u103 103),Z7482,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3265⟩,⟨⟨Z705,Z5146,Z705,Z705⟩,⟨Z1534,Z6892,Z1534,Z1534⟩,⟨Z2616,Z7775,Z2616,Z2616⟩,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),Z5496,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1854,Z7053,Z1854,Z1854⟩,(R u120 Z2833 120),(R Z4386 u42 42)⟩⟩,⟨⟨⟨Z187,(R (R Z4783 u8 8) u72 72),Z187,Z187⟩,⟨(R u21 Z1102 21),Z5860,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z2313 101),Z7365,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4891 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1401 27),Z6698,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2447 44),Z7556,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3300⟩,⟨⟨Z733,Z5215,Z733,Z733⟩,⟨Z1551,(R (R Z6934 u24 24) u88 88),Z1551,Z1551⟩,⟨Z2656,Z7834,Z2656,Z2656⟩,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R Z909 u2 2) u146 146),Z5572,(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨(R u101 Z1903 101),Z7078,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u120 Z2896 120),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4662,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R Z5711 u36 36),Z935,Z935⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z7122,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u121 Z2940 121)⟩,⟨⟨Z300,(R (R Z4819 u8 8) u72 72),Z300,Z300⟩,⟨Z1193,(R (R Z6301 u24 24) u88 88),Z1193,Z1193⟩,⟨Z2374,(R (R Z7399 u24 24) u88 88),Z2374,Z2374⟩,Z3194⟩,⟨⟨Z666,(R Z5018 u36 36),Z666,Z666⟩,⟨(R Z1495 u85 85),Z6778,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2483 u108 108),(R (R Z7659 u24 24) u88 88),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3589⟩,⟨⟨Z774,(R Z5421 u36 36),Z774,Z774⟩,⟨(R Z1628 u24 24),(R (R Z6981 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u37 (R u21 Z2716 21) 37),Z4114⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4735 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,(R Z5776 u36 36),Z992,Z992⟩,⟨(R u44 Z2175 44),Z7167,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z455 u74 74),(R (R Z4847 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1344,(R (R Z6462 u24 24) u88 88),Z1344,Z1344⟩,⟨(R Z2407 u175 175),Z7458,(R Z2407 u175 175),(R Z2407 u175 175)⟩,Z3225⟩,⟨⟨(R u10 Z683 10),Z5100,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1512,Z6855,Z1512,Z1512⟩,⟨(R u34 Z2560 34),(R (R Z7682 u24 24) u88 88),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3861⟩,⟨⟨Z804,(R Z5474 u42 42),Z804,Z804⟩,⟨Z1765,Z7022,Z1765,Z1765⟩,(R u120 Z2781 120),Z4272⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4761 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1041 u88 88),Z5818,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R u44 (R Z2246 u42 42) 44) u172 172),(R (R Z7335 u24 24) u88 88),(R (R u44 (R Z2246 u42 42) 44) u172 172),(R (R u44 (R Z2246 u42 42) 44) u172 172)⟩,(R u44 Z3066 44)⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4870 u8 8) u42 42) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1387 91),(R (R Z6490 u24 24) u88 88),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2435,(R (R Z7503 u24 24) u88 88),Z2435,Z2435⟩,Z3271⟩,⟨⟨Z712,(R Z5163 u42 42),Z712,Z712⟩,⟨Z1539,Z6899,Z1539,Z1539⟩,⟨Z2630,Z7787,Z2630,Z2630⟩,(R (R Z3988 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5508,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1867 u98 98),Z7060,(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u120 Z2839 120),Z4418⟩⟩,⟨⟨⟨Z191,(R (R Z4791 u8 8) u72 72),Z191,Z191⟩,⟨Z1112,(R (R Z5981 u24 24) u88 88),Z1112,Z1112⟩,⟨(R u101 Z2322 101),Z7369,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z618,Z4907,Z618,Z618⟩,⟨(R u91 Z1421 91),Z6726,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2451,Z7563,Z2451,Z2451⟩,(R u120 Z3308 120)⟩,⟨⟨Z752,(R Z5282 u42 42),Z752,Z752⟩,⟨(R u27 Z1564 27),Z6941,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R (R Z2673 u36 36) u56 56) u180 180),Z7838,(R (R (R Z2673 u36 36) u56 56) u180 180),(R (R (R Z2673 u36 36) u56 56) u180 180)⟩,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z914,Z5591,Z914,Z914⟩,⟨(R u37 Z1961 37),(R (R Z7083 u24 24) u88 88),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u120 (R Z2907 u88 88) 120),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z954 27),Z5731,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2100 121),Z7141,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z326 u5 5) u135 135),(R (R Z4827 u8 8) u72 72),(R (R Z326 u5 5) u135 135),(R (R Z326 u5 5) u135 135)⟩,⟨(R (R Z1197 u85 85) u88 88),Z6316,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2380 u102 102),(R (R Z7423 u24 24) u88 88),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3201⟩,⟨⟨Z671,(R Z5027 u42 42),Z671,Z671⟩,⟨Z1500,(R (R Z6794 u24 24) u88 88),Z1500,Z1500⟩,⟨(R Z2487 u108 108),(R (R Z7664 u24 24) u88 88),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3614⟩,⟨⟨Z778,Z5441,Z778,Z778⟩,⟨Z1644,Z7001,Z1644,Z1644⟩,(R u101 Z2738 101),(R Z4150 u36 36)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4739 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1013,(R Z5786 u36 36),Z1013,Z1013⟩,⟨Z2214,Z7172,Z2214,Z2214⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R Z4856 u8 8) u72 72),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1356 u74 74),(R (R Z6472 u24 24) u88 88),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2414,Z7466,Z2414,Z2414⟩,Z3251⟩,⟨⟨Z687,Z5115,Z687,Z687⟩,⟨Z1517,Z6870,Z1517,Z1517⟩,⟨Z2585,(R (R Z7686 u24 24) u88 88),Z2585,Z2585⟩,Z3874⟩,⟨⟨Z810,Z5482,Z810,Z810⟩,⟨Z1799,Z7026,Z1799,Z1799⟩,(R u120 Z2792 120),Z4322⟩⟩,⟨⟨⟨Z141,(R (R Z4767 u8 8) u72 72),Z141,Z141⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u149 149),Z5830,(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R u21 (R Z1063 u5 5) 21) u149 149)⟩,⟨(R u37 Z2281 37),(R (R Z7340 u24 24) u88 88),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u10 Z576 10),(R (R Z4876 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1391 91),Z6584,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2439,(R (R Z7508 u24 24) u88 88),Z2439,Z2439⟩,Z3280⟩,⟨⟨(R Z719 u74 74),Z5176,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1543,Z6923,Z1543,Z1543⟩,⟨Z2641,Z7794,Z2641,Z2641⟩,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z883,(R Z5545 u36 36),Z883,Z883⟩,⟨(R u37 Z1879 37),Z7066,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2847,Z4468⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4800 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1138,(R (R Z6056 u24 24) u88 88),Z1138,Z1138⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z7385,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,Z3155⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z4946,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R u91 Z1425 91),Z6733,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2455,(R (R Z7637 u24 24) u88 88),Z2455,Z2455⟩,Z3339⟩,⟨⟨Z757,Z5327,Z757,Z757⟩,⟨(R u91 Z1580 91),Z6953,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u120 Z2684 120),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z922,Z5606,Z922,Z922⟩,⟨(R u37 Z1971 37),Z7090,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2923 57),(R Z4564 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z971 91),(R (R Z5754 u36 36) u42 42),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2112,Z7146,Z2112,Z2112⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4831 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6354 u24 24) u88 88),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2389,(R (R Z7429 u24 24) u88 88),Z2389,Z2389⟩,Z3205⟩,⟨⟨Z675,Z5082,Z675,Z675⟩,⟨Z1504,(R (R Z6821 u24 24) u88 88),Z1504,Z1504⟩,⟨(R u121 Z2525 121),(R (R Z7674 u24 24) u88 88),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3763⟩,⟨⟨Z784,Z5461,Z784,Z784⟩,⟨(R Z1654 u88 88),Z7006,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2762,Z4182⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4751 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1025,(R Z5793 u42 42),Z1025,Z1025⟩,⟨(R Z2221 u108 108),Z7301,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1378 91),(R (R Z6478 u24 24) u88 88),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2421,Z7476,Z2421,Z2421⟩,Z3260⟩,⟨⟨Z691,Z5127,Z691,Z691⟩,⟨Z1528,Z6882,Z1528,Z1528⟩,⟨(R Z2591 u98 98),Z7703,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3881⟩,⟨⟨Z819,Z5491,Z819,Z819⟩,⟨(R Z1814 u103 103),Z7030,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2806,Z4366⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R Z4777 u8 8) u72 72),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u149 149),Z5846,(R (R u21 (R Z1068 u5 5) 21) u149 149),(R (R u21 (R Z1068 u5 5) 21) u149 149)⟩,⟨(R u101 Z2304 101),Z7347,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3103 u108 108)⟩,⟨⟨Z596,(R (R Z4882 u8 8) u72 72),Z596,Z596⟩,⟨(R u27 Z1395 27),Z6626,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2443,Z7531,Z2443,Z2443⟩,(R u120 Z3295 120)⟩,⟨⟨(R Z723 u74 74),Z5184,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1547,Z6928,Z1547,Z1547⟩,⟨Z2646,Z7807,Z2646,Z2646⟩,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z898,(R Z5558 u42 42),Z898,Z898⟩,⟨(R u101 Z1898 101),Z7071,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u120 Z2888 120),Z4510⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R Z4804 u8 8) u42 42) u72 72),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨(R (R Z1142 u85 85) u88 88),Z6092,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z7390,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,Z3173⟩,⟨⟨Z645,Z4991,Z645,Z645⟩,⟨(R u91 Z1429 91),Z6740,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2469,(R (R Z7641 u24 24) u88 88),Z2469,Z2469⟩,Z3515⟩,⟨⟨Z761,(R Z5376 u36 36),Z761,Z761⟩,⟨(R u91 Z1590 91),(R (R Z6971 u24 24) u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u120 Z2690 120),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z927,Z5656,Z927,Z927⟩,⟨Z2011,(R (R Z7110 u24 24) u88 88),Z2011,Z2011⟩,(R u121 Z2932 121),(R Z4594 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4648,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,(R (R Z5708 u36 36) u42 42),Z932,Z932⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),(R (R Z7116 u24 24) u88 88),(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168)⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4812 u8 8) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1148,Z6262,Z1148,Z1148⟩,⟨Z2367,Z7395,Z2367,Z2367⟩,Z3187⟩,⟨⟨Z657,(R Z5013 u36 36),Z657,Z657⟩,⟨Z1470,Z6775,Z1470,Z1470⟩,⟨Z2477,(R (R Z7656 u24 24) u88 88),Z2477,Z2477⟩,Z3572⟩,⟨⟨Z771,(R Z5384 u42 42),Z771,Z771⟩,⟨(R u91 Z1598 91),(R (R Z6978 u24 24) u88 88),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2700,Z4092⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4732,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z982 91),(R Z5767 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z2168 u74 74) u98 98),Z7164,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4842 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1307,(R (R Z6458 u24 24) u88 88),Z1307,Z1307⟩,⟨(R Z2403 u175 175),Z7438,(R Z2403 u175 175),(R Z2403 u175 175)⟩,Z3210⟩,⟨⟨Z680,(R Z5093 u42 42),Z680,Z680⟩,⟨Z1509,(R (R Z6827 u24 24) u88 88),Z1509,Z1509⟩,⟨(R u34 Z2553 34),(R (R Z7679 u24 24) u88 88),(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3830⟩,⟨⟨Z796,(R Z5468 u36 36),Z796,Z796⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7012,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R Z2778 u38 38) u182 182),Z4246⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4757 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1037 u88 88),(R Z5805 u42 42),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u44 Z2242 44),Z7317,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1383 91),(R (R Z6485 u24 24) u88 88),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2432 u103 103),Z7483,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3267⟩,⟨⟨Z706,Z5147,Z706,Z706⟩,⟨Z1535,Z6893,Z1535,Z1535⟩,⟨Z2623,Z7783,Z2623,Z2623⟩,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),Z5498,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1863,(R (R Z7056 u24 24) u88 88),Z1863,Z1863⟩,(R u120 Z2834 120),Z4404⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4787 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 Z1103 21),Z5861,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z2316 101),Z7366,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4901 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1402 27),(R (R Z6719 u24 24) u88 88),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2448 44),Z7558,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3302⟩,⟨⟨Z739,Z5221,Z739,Z739⟩,⟨Z1552,Z6935,Z1552,Z1552⟩,⟨Z2662,Z7835,Z2662,Z2662⟩,(R (R (R Z4014 u8 8) u42 42) u72 72)⟩,⟨⟨Z910,Z5574,Z910,Z910⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z7079,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u120 Z2897 120),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4664,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R Z5714 u36 36),Z936,Z936⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),Z7124,(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),(R (R Z4823 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨Z1194,(R (R Z6302 u24 24) u88 88),Z1194,Z1194⟩,⟨(R Z2376 u102 102),Z7403,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3196⟩,⟨⟨Z668,(R Z5021 u42 42),Z668,Z668⟩,⟨Z1496,(R (R Z6781 u24 24) u88 88),Z1496,Z1496⟩,⟨(R Z2484 u108 108),(R (R Z7661 u24 24) u88 88),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3593⟩,⟨⟨Z775,Z5431,Z775,Z775⟩,⟨Z1629,Z6983,Z1629,Z1629⟩,(R u101 Z2729 101),Z4130⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4736 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1003,(R Z5777 u36 36),Z1003,Z1003⟩,⟨Z2196,Z7168,Z2196,Z2196⟩,(R u121 Z2977 121)⟩,⟨⟨(R u10 Z471 10),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1348,(R (R Z6463 u24 24) u88 88),Z1348,Z1348⟩,⟨Z2409,Z7460,Z2409,Z2409⟩,Z3234⟩,⟨⟨(R u10 Z684 10),Z5101,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1513,Z6857,Z1513,Z1513⟩,⟨Z2563,(R (R Z7683 u24 24) u88 88),Z2563,Z2563⟩,Z3862⟩,⟨⟨Z806,(R Z5475 u42 42),Z806,Z806⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),Z7023,(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,(R u120 Z2783 120),Z4288⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4762 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1044 21),Z5820,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R Z7337 u24 24) u88 88),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,(R u44 Z3069 44)⟩,⟨⟨Z560,(R (R (R Z4873 u8 8) u42 42) u72 72),Z560,Z560⟩,⟨(R u91 Z1388 91),Z6570,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2436 44),(R (R Z7504 u24 24) u88 88),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3274⟩,⟨⟨Z713,Z5171,Z713,Z713⟩,⟨Z1540,Z6917,Z1540,Z1540⟩,⟨Z2632,Z7789,Z2632,Z2632⟩,(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),Z5536,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1868 u98 98) u108 108),Z7063,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u120 Z2841 120),(R Z4436 u42 42)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4793 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1113,(R (R Z5982 u24 24) u88 88),Z1113,Z1113⟩,⟨Z2325,Z7371,Z2325,Z2325⟩,(R u121 Z3144 121)⟩,⟨⟨Z621,Z4910,Z621,Z621⟩,⟨(R u91 Z1422 91),Z6728,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2452 44),Z7565,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3309⟩,⟨⟨Z753,(R Z5317 u36 36),Z753,Z753⟩,⟨(R u27 Z1565 27),Z6945,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u120 Z2678 120),Z7840,(R u120 Z2678 120),(R u120 Z2678 120)⟩,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z918,Z5596,Z918,Z918⟩,⟨(R u37 Z1962 37),Z7084,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u120 (R Z2909 u88 88) 120),Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4688,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z964 91),Z5735,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u121 Z2102 121),Z7142,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2945 121)⟩,⟨⟨Z343,(R (R (R Z4828 u8 8) u36 36) u72 72),Z343,Z343⟩,⟨(R (R Z1198 u85 85) u88 88),Z6338,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z2381 u102 102),(R (R Z7425 u24 24) u88 88),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3202⟩,⟨⟨(R u10 Z672 10),Z5031,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1501,Z6801,Z1501,Z1501⟩,⟨(R u57 Z2490 57),(R (R Z7665 u24 24) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3619⟩,⟨⟨Z780,Z5443,Z780,Z780⟩,⟨Z1648,Z7003,Z1648,Z1648⟩,(R u101 Z2740 101),(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1014 u24 24),(R Z5787 u36 36),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z2217 u108 108),(R (R Z7295 u24 24) u88 88),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R Z4857 u8 8) u72 72),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1357 u74 74),(R (R Z6474 u24 24) u88 88),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2415,Z7467,Z2415,Z2415⟩,Z3257⟩,⟨⟨(R u10 Z688 10),Z5116,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1518,Z6875,Z1518,Z1518⟩,⟨(R Z2588 u98 98),(R (R Z7687 u24 24) u88 88),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3875⟩,⟨⟨Z813,Z5487,Z813,Z813⟩,⟨Z1811,Z7027,Z1811,Z1811⟩,(R u120 Z2794 120),(R Z4330 u36 36)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R Z4772 u8 8) u72 72),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),Z5831,(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R u21 (R Z1065 u5 5) 21) u149 149)⟩,⟨(R u37 Z2284 37),(R (R Z7341 u24 24) u88 88),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3100⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4877 u8 8) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1392 91),Z6590,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2440 44),(R (R Z7509 u24 24) u88 88),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3283⟩,⟨⟨(R Z720 u74 74),Z5177,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1544,Z6924,Z1544,Z1544⟩,⟨Z2642,Z7803,Z2642,Z2642⟩,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z885,(R Z5546 u36 36),Z885,Z885⟩,⟨(R u37 Z1880 37),Z7067,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2858 u103 103),(R Z4476 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4801 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1139,Z6068,Z1139,Z1139⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z7386,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,Z3158⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z4960,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨(R u91 Z1426 91),Z6734,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2463,(R (R Z7638 u24 24) u88 88),Z2463,Z2463⟩,Z3465⟩,⟨⟨Z758,Z5334,Z758,Z758⟩,⟨(R u91 Z1584 91),Z6955,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u120 Z2685 120),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z923,(R Z5611 u36 36),Z923,Z923⟩,⟨(R u37 Z1972 37),Z7094,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2929 57),(R Z4580 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4724,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z973 91),(R (R Z5755 u36 36) u42 42),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z2164 u98 98) u108 108),Z7149,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z352 u103 103),(R (R Z4836 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6355 u24 24) u88 88),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2392,(R (R Z7430 u24 24) u88 88),Z2392,Z2392⟩,Z3206⟩,⟨⟨(R u10 Z676 10),Z5083,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1505,(R (R Z6823 u24 24) u88 88),Z1505,Z1505⟩,⟨(R u121 Z2529 121),(R (R Z7675 u24 24) u88 88),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3776⟩,⟨⟨Z787,Z5462,Z787,Z787⟩,⟨Z1655,Z7007,Z1655,Z1655⟩,Z2771,Z4210⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4752 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1029,(R Z5796 u42 42),Z1029,Z1029⟩,⟨Z2222,Z7302,Z2222,Z2222⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1379 91),(R (R Z6479 u24 24) u88 88),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2424,Z7477,Z2424,Z2424⟩,Z3262⟩,⟨⟨Z699,Z5136,Z699,Z699⟩,⟨Z1530,Z6885,Z1530,Z1530⟩,⟨(R Z2593 u98 98),Z7771,(R Z2593 u98 98),(R Z2593 u98 98)⟩,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z822,Z5492,Z822,Z822⟩,⟨(R Z1817 u103 103),Z7031,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z2827 u56 56) u183 183),Z4368⟩⟩,⟨⟨⟨Z176,(R (R Z4778 u8 8) u72 72),Z176,Z176⟩,⟨Z1095,Z5850,Z1095,Z1095⟩,⟨(R u101 Z2307 101),Z7349,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z608,(R (R Z4886 u8 8) u72 72),Z608,Z608⟩,⟨(R u27 Z1398 27),Z6664,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2444,Z7540,Z2444,Z2444⟩,Z3297⟩,⟨⟨Z724,Z5191,Z724,Z724⟩,⟨Z1548,Z6929,Z1548,Z1548⟩,⟨Z2647,Z7809,Z2647,Z2647⟩,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z901,Z5569,Z901,Z901⟩,⟨(R u101 Z1899 101),Z7073,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u120 Z2890 120),Z4512⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R (R Z4805 u8 8) u72 72),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134)⟩,⟨(R (R Z1143 u85 85) u88 88),(R (R Z6122 u24 24) u88 88),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2356,Z7391,Z2356,Z2356⟩,Z3174⟩,⟨⟨Z647,(R Z5002 u36 36),Z647,Z647⟩,⟨(R u91 Z1430 91),(R (R Z6767 u24 24) u88 88),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2470,(R (R Z7642 u24 24) u88 88),Z2470,Z2470⟩,Z3539⟩,⟨⟨Z764,(R Z5377 u36 36),Z764,Z764⟩,⟨(R u91 Z1591 91),(R (R Z6973 u24 24) u88 88),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u120 Z2691 120),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z928,Z5661,Z928,Z928⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168),(R (R Z7112 u24 24) u88 88),(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168),(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168)⟩,(R u121 Z2933 121),(R Z4596 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),Z4652,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129)⟩,⟨Z933,(R Z5709 u36 36),Z933,Z933⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R Z7117 u24 24) u88 88),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R (R Z4816 u8 8) u36 36) u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u21 Z1164 21),Z6276,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2368,Z7396,Z2368,Z2368⟩,Z3192⟩,⟨⟨Z660,(R Z5014 u36 36),Z660,Z660⟩,⟨Z1477,Z6776,Z1477,Z1477⟩,⟨Z2481,(R (R Z7657 u24 24) u88 88),Z2481,Z2481⟩,Z3575⟩,⟨⟨Z772,(R Z5388 u42 42),Z772,Z772⟩,⟨Z1606,(R (R Z6979 u24 24) u88 88),Z1606,Z1606⟩,(R u37 Z2703 37),Z4096⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4733 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z985,(R Z5771 u36 36),Z985,Z985⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z7165,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z447 65),(R (R Z4843 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u10 Z1324 10),(R (R Z6460 u24 24) u88 88),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2404 u175 175),Z7439,(R Z2404 u175 175),(R Z2404 u175 175)⟩,Z3211⟩,⟨⟨Z681,Z5095,Z681,Z681⟩,⟨Z1510,(R (R Z6828 u24 24) u88 88),Z1510,Z1510⟩,⟨Z2554,(R (R Z7680 u24 24) u88 88),Z2554,Z2554⟩,Z3841⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R Z5470 u36 36),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7014,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R (R Z2779 u38 38) u56 56) u182 182),Z4250⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1038 u88 88),(R Z5806 u42 42),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R Z7332 u24 24) u88 88),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4868 u8 8) u42 42) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),(R (R Z6486 u24 24) u88 88),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2433 u103 103),Z7485,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3268⟩,⟨⟨Z707,(R Z5154 u36 36),Z707,Z707⟩,⟨Z1537,Z6895,Z1537,Z1537⟩,⟨Z2626,Z7785,Z2626,Z2626⟩,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),Z5506,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R Z1865 u98 98) u108 108),Z7057,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R u120 Z2836 120),Z4412⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1104 21),Z5866,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z2317 101),Z7367,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z616 u108 108),(R (R Z4902 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1403 27),Z6723,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2449,Z7559,Z2449,Z2449⟩,Z3303⟩,⟨⟨Z747,(R (R Z5268 u36 36) u42 42),Z747,Z747⟩,⟨(R u27 Z1554 27),Z6938,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R Z2668 u36 36) u56 56) u180 180),Z7836,(R (R (R Z2668 u36 36) u56 56) u180 180),(R (R (R Z2668 u36 36) u56 56) u180 180)⟩,(R (R (R Z4016 u8 8) u42 42) u72 72)⟩,⟨⟨Z911,Z5576,Z911,Z911⟩,⟨(R u37 Z1959 37),Z7080,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u120 Z2899 120),Z4542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4666,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z941 27),(R Z5723 u42 42),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2093 121),Z7139,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),(R (R Z4825 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z6303 u24 24) u88 88),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2377 u102 102),Z7406,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3198⟩,⟨⟨Z669,(R Z5022 u42 42),Z669,Z669⟩,⟨(R Z1498 u85 85),Z6785,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2485,(R (R Z7662 u24 24) u88 88),Z2485,Z2485⟩,Z3595⟩,⟨⟨Z776,Z5432,Z776,Z776⟩,⟨Z1635,Z6986,Z1635,Z1635⟩,(R u101 Z2732 101),Z4142⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z4737 u8 8) u72 72),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1005,(R Z5778 u36 36),Z1005,Z1005⟩,⟨Z2207,Z7169,Z2207,Z2207⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R (R Z4850 u8 8) u42 42) u72 72),(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨Z1351,(R (R Z6464 u24 24) u88 88),Z1351,Z1351⟩,⟨Z2411,Z7462,Z2411,Z2411⟩,Z3245⟩,⟨⟨Z685,(R Z5106 u42 42),Z685,Z685⟩,⟨Z1515,Z6860,Z1515,Z1515⟩,⟨Z2574,(R (R Z7684 u24 24) u88 88),Z2574,Z2574⟩,Z3864⟩,⟨⟨Z807,(R Z5479 u42 42),Z807,Z807⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),Z7024,(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,Z2788,Z4304⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4765 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1046 21),Z5822,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z2276,(R (R Z7338 u24 24) u88 88),Z2276,Z2276⟩,(R u44 Z3072 44)⟩,⟨⟨Z565,(R (R (R Z4874 u8 8) u42 42) u72 72),Z565,Z565⟩,⟨(R u91 Z1389 91),Z6572,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2437,(R (R Z7506 u24 24) u88 88),Z2437,Z2437⟩,Z3276⟩,⟨⟨Z717,Z5172,Z717,Z717⟩,⟨Z1541,(R (R Z6920 u24 24) u88 88),Z1541,Z1541⟩,⟨Z2633,Z7790,Z2633,Z2633⟩,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),(R (R Z5542 u36 36) u42 42),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1869 u108 108),Z7064,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2843,Z4444⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4794 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1114,(R (R Z5983 u24 24) u88 88),Z1114,Z1114⟩,⟨Z2329,Z7372,Z2329,Z2329⟩,(R u121 Z3149 121)⟩,⟨⟨Z622,(R Z4912 u42 42),Z622,Z622⟩,⟨(R u91 Z1423 91),Z6729,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2453 44),(R (R Z7634 u24 24) u88 88),(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R u120 Z3310 120)⟩,⟨⟨Z754,Z5320,Z754,Z754⟩,⟨(R u27 Z1570 27),(R (R Z6947 u24 24) u88 88),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u120 Z2679 120),Z7846,(R u120 Z2679 120),(R u120 Z2679 120)⟩,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨Z920,(R Z5599 u42 42),Z920,Z920⟩,⟨(R u37 Z1969 37),Z7086,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u120 (R Z2910 u88 88) 120),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4700,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z967 91),Z5736,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2106 121),Z7143,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2946⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4829 u8 8) u42 42) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1199 u88 88),Z6348,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2382,(R (R Z7426 u24 24) u88 88),Z2382,Z2382⟩,Z3203⟩,⟨⟨Z673,(R Z5079 u42 42),Z673,Z673⟩,⟨Z1502,(R (R Z6818 u24 24) u88 88),Z1502,Z1502⟩,⟨(R u57 Z2499 57),(R (R Z7666 u24 24) u88 88),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3620⟩,⟨⟨Z781,Z5452,Z781,Z781⟩,⟨Z1651,Z7004,Z1651,Z1651⟩,(R Z2748 u85 85),(R Z4154 u42 42)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4742 u8 8) u42 42) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1018,(R Z5789 u42 42),Z1018,Z1018⟩,⟨(R Z2219 u108 108),Z7296,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R Z4858 u8 8) u72 72),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1358 u74 74),(R (R Z6476 u24 24) u88 88),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2418,Z7474,Z2418,Z2418⟩,Z3258⟩,⟨⟨(R u10 Z689 10),Z5124,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1520,Z6878,Z1520,Z1520⟩,⟨Z2589,Z7699,Z2589,Z2589⟩,Z3879⟩,⟨⟨Z815,Z5488,Z815,Z815⟩,⟨(R Z1812 u103 103),Z7028,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2797,(R Z4336 u42 42)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R Z4775 u8 8) u42 42) u72 72),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u149 149),Z5840,(R (R u21 (R Z1066 u5 5) 21) u149 149),(R (R u21 (R Z1066 u5 5) 21) u149 149)⟩,⟨(R u37 Z2285 37),(R (R Z7342 u24 24) u88 88),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4880 u8 8) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1393 91),Z6600,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2441 44),(R (R Z7510 u24 24) u88 88),(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R u120 Z3292 120)⟩,⟨⟨Z721,Z5178,Z721,Z721⟩,⟨Z1545,Z6926,Z1545,Z1545⟩,⟨Z2644,Z7805,Z2644,Z2644⟩,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z894,(R Z5548 u36 36),Z894,Z894⟩,⟨(R u37 Z1885 37),Z7068,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u120 Z2886 120),Z4506⟩⟩,⟨⟨⟨Z247,(R (R Z4802 u8 8) u72 72),Z247,Z247⟩,⟨Z1140,Z6070,Z1140,Z1140⟩,⟨(R (R Z2353 u38 38) u174 174),Z7388,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,Z3166⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z4972,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨(R u91 Z1427 91),(R (R Z6736 u24 24) u88 88),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2464,(R (R Z7639 u24 24) u88 88),Z2464,Z2464⟩,Z3508⟩,⟨⟨Z759,(R Z5353 u36 36),Z759,Z759⟩,⟨(R u91 Z1585 91),Z6956,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u120 Z2686 120),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z924,Z5636,Z924,Z924⟩,⟨(R u37 Z1973 37),(R (R Z7107 u24 24) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2930 121),(R Z4584 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4726,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z977 91),(R (R Z5758 u36 36) u42 42),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z7158,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u57 Z2951 57)⟩,⟨⟨Z406,(R (R Z4838 u8 8) u72 72),Z406,Z406⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6356 u24 24) u88 88),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2394,(R (R Z7431 u24 24) u88 88),Z2394,Z2394⟩,Z3207⟩,⟨⟨(R u10 Z677 10),Z5085,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1506,(R (R Z6824 u24 24) u88 88),Z1506,Z1506⟩,⟨(R u121 Z2532 121),(R (R Z7676 u24 24) u88 88),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3780⟩,⟨⟨Z789,Z5463,Z789,Z789⟩,⟨(R Z1656 u88 88),Z7008,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R (R (R Z2774 u38 38) u56 56) u182 182),(R Z4220 u42 42)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4753 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1030,(R Z5797 u42 42),Z1030,Z1030⟩,⟨(R u44 Z2229 44),Z7304,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z546 91),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1380 91),(R (R Z6480 u24 24) u88 88),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2427,Z7478,Z2427,Z2427⟩,Z3263⟩,⟨⟨Z700,Z5141,Z700,Z700⟩,⟨Z1532,Z6886,Z1532,Z1532⟩,⟨Z2594,Z7772,Z2594,Z2594⟩,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),Z5493,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1850,Z7032,Z1850,Z1850⟩,(R (R Z2829 u56 56) u183 183),Z4380⟩⟩,⟨⟨⟨Z182,(R (R Z4781 u8 8) u72 72),Z182,Z182⟩,⟨(R u21 Z1100 21),Z5851,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z2310 101),Z7351,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z612 u74 74),(R (R Z4887 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1399 27),Z6688,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2445,Z7544,Z2445,Z2445⟩,(R u120 Z3298 120)⟩,⟨⟨Z726,(R Z5199 u42 42),Z726,Z726⟩,⟨Z1549,Z6930,Z1549,Z1549⟩,⟨Z2649,Z7810,Z2649,Z2649⟩,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z5570,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R u101 Z1901 101),Z7074,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u120 Z2891 120),(R Z4516 u36 36)⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),(R (R Z4806 u8 8) u72 72),(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134)⟩,⟨(R (R Z1144 u85 85) u88 88),Z6168,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2358,Z7392,Z2358,Z2358⟩,Z3178⟩,⟨⟨Z648,Z5010,Z648,Z648⟩,⟨Z1446,Z6768,Z1446,Z1446⟩,⟨Z2471,(R (R Z7652 u24 24) u88 88),Z2471,Z2471⟩,Z3564⟩,⟨⟨Z765,(R Z5379 u36 36),Z765,Z765⟩,⟨(R u91 Z1592 91),(R (R Z6974 u24 24) u88 88),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u120 Z2692 120),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z929,(R Z5674 u42 42),Z929,Z929⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R Z7113 u24 24) u88 88),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,(R u121 Z2934 121),(R Z4616 u42 42)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26507 ok26507)
