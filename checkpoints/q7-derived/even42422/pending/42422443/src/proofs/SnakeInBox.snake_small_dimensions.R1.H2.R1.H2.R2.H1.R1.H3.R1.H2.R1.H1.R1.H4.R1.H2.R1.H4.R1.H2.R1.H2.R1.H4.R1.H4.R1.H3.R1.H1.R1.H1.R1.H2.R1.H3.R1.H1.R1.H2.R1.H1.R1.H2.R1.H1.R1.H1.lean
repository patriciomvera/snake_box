import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s31331 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201686040) (lf 1062946279417839642) (lf 57349)) (node (lf 125906229469349) (lf 10603986974) (lf 125906229469349) (lf 125906229469349)) (node (lf 647179) (lf 131956832010342) (lf 647179) (lf 647179)) (node (lf 8389566549) (lf 9127378952) (lf 8389566549) (lf 8389566549))) (node (node (lf 900812293645844612) (lf 878297595318222876) (lf 114361021104176) (lf 900812293645844612)) (node (lf 26941189316623) (lf 16644636792) (lf 26941189316623) (lf 26941189316623)) (node (lf 12618104422856248672278) (lf 1071955127001006092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70927023726687) (lf 738667308729532428) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 2080579607) (lf 95666840535086) (lf 129757136781382) (lf 2080579607)) (node (lf 1098977826827436180) (lf 8486529180390187106332) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610177982622) (lf 11811577904) (lf 122610177982622) (lf 122610177982622)) (node (lf 3260685) (lf 8117261024846317568014) (lf 3260685) (lf 3260685))) (node (node (lf 14832345243) (lf 1144030862913814612) (lf 14832345243) (lf 14832345243)) (node (lf 35738221977629) (lf 131954818514988) (lf 35738221977629) (lf 35738221977629)) (node (lf 139104127590605) (lf 129756332187728) (lf 139104127590605) (lf 139104127590605)) (node (lf 3293511) (lf 738671706776043540) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335435) (lf 12886040640) (lf 8781587012478017601562) (lf 1335435)) (node (lf 11342766215) (lf 136350717116456) (lf 11342766215) (lf 11342766215)) (node (lf 14832738445) (lf 1144046262183510118) (lf 14832738445) (lf 14832738445)) (node (lf 974951) (lf 990866690986786824) (lf 974951) (lf 974951))) (node (node (lf 774704907278172292) (lf 878300893987373086) (lf 1933382) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 136354743648356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117661972889752) (lf 1071955127135223822) (lf 117661972889752) (lf 117661972889752)) (node (lf 9408965512754617893054) (lf 140746884644876) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31337759285257) (lf 1144013270727770164) (lf 1153051260938616912) (lf 31337759285257)) (node (lf 1466519) (lf 783718700582027304) (lf 1466519) (lf 1466519)) (node (lf 1876069) (lf 16577691740) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 9530032142) (lf 3490073) (lf 3490073))) (node (node (lf 10551960982613777367054) (lf 126456924258400) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592287) (lf 864786792409727022) (lf 4362592287) (lf 4362592287)) (node (lf 140203907735783) (lf 1153052355081461870) (lf 140203907735783) (lf 140203907735783)) (node (lf 3424599) (lf 140747421515796) (lf 3424599) (lf 3424599)))) (node (node (node (lf 303109) (lf 16644595832) (lf 140748495257636) (lf 303109)) (node (lf 3288670217) (lf 126455514972206) (lf 3288670217) (lf 3288670217)) (node (lf 22549241934) (lf 693629112828510216) (lf 22549241934) (lf 22549241934)) (node (lf 8255266875) (lf 5460875833932270125068) (lf 8255266875) (lf 8255266875))) (node (node (lf 1812111379) (lf 837761898996252712) (lf 17181802624) (lf 1812111379)) (node (lf 132504104607919) (lf 131951596666904) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569883) (lf 1153002877057654804) (lf 14698569883) (lf 14698569883)) (node (lf 141304359002353) (lf 8117504218126684389388) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 12416393365) (lf 954870336271843392) (lf 12416393365) (lf 12416393365)) (node (lf 8120639529) (lf 1117002670025932840) (lf 8120639529) (lf 8120639529)) (node (lf 1108016365720846502) (lf 990890336124108848) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211569) (lf 1071934784022216718) (lf 3211569) (lf 3211569))) (node (node (lf 10671595673) (lf 131956831969382) (lf 10671595673) (lf 10671595673)) (node (lf 17114325151) (lf 1117024661063794740) (lf 17114325151) (lf 17114325151)) (node (lf 141303419347121) (lf 639585917903945736) (lf 141303419347121) (lf 141303419347121)) (node (lf 3441003) (lf 1062963871201493012) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10134560903) (lf 83572212629528) (lf 8191291207615796346916) (lf 10134560903)) (node (lf 33538393350181) (lf 126456320278586) (lf 33538393350181) (lf 33538393350181)) (node (lf 8043744303020015894674) (lf 806234502648332300) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 14020102025499227619388) (lf 7674512144379207122956) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 83418980732527781374738436) (lf 864785695783780396) (lf 8781641067768174051376) (lf 83418980732527781374738436)) (node (lf 1482931) (lf 7084360458003596869660) (lf 1482931) (lf 1482931)) (node (lf 995415378645057692) (lf 1071941381091909658) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3195139) (lf 81373390077966) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539944263818) (lf 125357748478052) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466155454618) (lf 6862972516317008347180) (lf 104466155454618) (lf 104466155454618)) (node (lf 15906726115) (lf 114361222430790) (lf 15906726115) (lf 15906726115)) (node (lf 3350935) (lf 1062971567380348942) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 92369446043676) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231119024) (lf 1135017070146060352) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2056439) (lf 84671522357256) (lf 2056439) (lf 2056439)) (node (lf 3506553) (lf 1062939682347974682) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286727) (lf 10604339230) (lf 999883785980313626) (lf 286727)) (node (lf 6641602578041397330052) (lf 139648580960286) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925325) (lf 139654084493438) (lf 1925325) (lf 1925325)) (node (lf 7852433461) (lf 15838806024) (lf 7852433461) (lf 7852433461))) (node (node (lf 106507) (lf 864776899690758172) (lf 130853695766576) (lf 106507)) (node (lf 97318524477583) (lf 138552693194836) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108007568553951382) (lf 806234502782550030) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 115457138711704186634616894) (lf 8191093036038052151308) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10268893331) (lf 864790093830291508) (lf 1071978764487606342) (lf 10268893331)) (node (lf 516147) (lf 7822176178857304195102) (lf 516147) (lf 516147)) (node (lf 53332690051153) (lf 491571) (lf 53332690051153) (lf 53332690051153)) (node (lf 3211535) (lf 90169483231246) (lf 3211535) (lf 3211535))) (node (node (lf 10537312397) (lf 1026938375871692886) (lf 10537312397) (lf 10537312397)) (node (lf 68723839311901) (lf 9371909854331165917228) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298240007368016167116) (lf 1153035865829670992) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3244363) (lf 8191093040436098662420) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597603) (lf 14228217940) (lf 9445723842328297963546) (lf 1597603)) (node (lf 11745419399) (lf 102266124582956) (lf 11745419399) (lf 11745419399)) (node (lf 6376005711) (lf 1144052859924365436) (lf 6376005711) (lf 6376005711)) (node (lf 2023655) (lf 8191291192222633558024) (lf 2023655) (lf 2023655))) (node (node (lf 7527046286980775231620) (lf 963877533244899358) (lf 122059750096976) (lf 7527046286980775231620)) (node (lf 35737416622121) (lf 136354877866086) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794139) (lf 792714901700608020) (lf 1794139) (lf 1794139)) (node (lf 70927023841345) (lf 8191147079233580695564) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1261038683667218440) (lf 954865384912748602) (lf 9445732885811436437596) (lf 1261038683667218440)) (node (lf 1368215) (lf 9297969753449839362088) (lf 1368215) (lf 1368215)) (node (lf 130307497681061) (lf 15972810803) (lf 130307497681061) (lf 130307497681061)) (node (lf 3244315) (lf 15838855182) (lf 3244315) (lf 3244315))) (node (node (lf 14966579355) (lf 136348770959456) (lf 14966579355) (lf 14966579355)) (node (lf 4228243487) (lf 1144046258425413678) (lf 4228243487) (lf 4228243487)) (node (lf 1144046262788374758) (lf 6051162634893771505672) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3244381) (lf 8191147083631627206676) (lf 3244381) (lf 3244381)))) (node (node (node (lf 10000375941) (lf 17047249022) (lf 1062946280088928292) (lf 10000375941)) (node (lf 97318121824393) (lf 102266661453876) (lf 97318121824393) (lf 97318121824393)) (node (lf 131955422757064) (lf 806241099449761800) (lf 131955422757064) (lf 131955422757064)) (node (lf 16980598971) (lf 639588117598289932) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161191059) (lf 954870334661230632) (lf 129754183729200) (lf 14161191059)) (node (lf 132504104607913) (lf 711654509474201628) (lf 132504104607913) (lf 132504104607913)) (node (lf 51133398294557) (lf 12013748250) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304358904001) (lf 9445669791436188024844) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 12416393353) (lf 107215269396544) (lf 12416393353) (lf 12416393353)) (node (lf 12416622745) (lf 1134999473396383784) (lf 12416622745) (lf 12416622745)) (node (lf 8121016421) (lf 129754184212528) (lf 8121016421) (lf 8121016421)) (node (lf 3391797) (lf 129751902109710) (lf 3391797) (lf 3391797))) (node (node (lf 105563720745112) (lf 138554572824700) (lf 105563720745112) (lf 105563720745112)) (node (lf 11806208975238779568176) (lf 8486367067296275890234) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1085498367919390896) (lf 5682263782215928414216) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 3482023) (lf 1062970468271357972) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 1035911486507892760) (lf 8191345250811324891172) (lf 1122313)) (node (lf 1351112876781576228) (lf 139650460008506) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 7852499029) (lf 98415686418444) (lf 7852499029) (lf 7852499029)) (node (lf 139105067180253) (lf 8781316788803793485836) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 117110136283283) (lf 1026915282369413164) (lf 120952453644348) (lf 117110136283283)) (node (lf 1482805) (lf 9150422815860589019164) (lf 1482805) (lf 1482805)) (node (lf 1135028616360984732) (lf 12013830180) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 3416479) (lf 7674512145478718750734) (lf 3416479) (lf 3416479))) (node (node (lf 15944730714125) (lf 138551888011388) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126004372998078618) (lf 9297969755648862617644) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1126030764565946594) (lf 135804450734150) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3522881) (lf 9445804900524521013262) (lf 3522881) (lf 3522881))) (node (node (lf 88255274378863047984037892) (lf 105563585773596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 21743960068) (lf 1117024661869101120) (lf 21743960068) (lf 21743960068)) (node (lf 2056419) (lf 1062934183581794312) (lf 2056419) (lf 2056419)) (node (lf 3375485) (lf 10335256602) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204357) (lf 11543863340) (lf 990876586591436826) (lf 1204357)) (node (lf 8412526040113556504708) (lf 102265856147496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925339) (lf 136355548954720) (lf 1925339) (lf 1925339)) (node (lf 16712114357) (lf 7674638242969750470664) (lf 16712114357) (lf 16712114357))) (node (node (lf 1171595) (lf 954870333855924252) (lf 14764703804) (lf 1171595)) (node (lf 131403519221903) (lf 15301640288) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711868617) (lf 98415820636174) (lf 16711868617) (lf 16711868617)) (node (lf 141304358887615) (lf 96766418878476) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10671546515) (lf 98965375418420) (lf 1153052355081388102) (lf 10671546515)) (node (lf 93696104730989123072213014) (lf 9371720695450234617886) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1585337444088922204) (lf 1466438) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3391763) (lf 7674584203072756809742) (lf 3391763) (lf 3391763))) (node (node (lf 990878240020267148) (lf 1117010368419266646) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723570745373) (lf 8486529189186280128556) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298226494919463764140) (lf 135805525524572) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3244369) (lf 96766955749396) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 1597536) (lf 96768029491236) (lf 1409359877)) (node (lf 1384489) (lf 125355869110316) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 114361222750288) (lf 7449731143) (lf 7449731143)) (node (lf 17249018101) (lf 1062970467466051592) (lf 17249018101) (lf 17249018101))) (node (node (lf 9961593105863866925062) (lf 1116999920575774750) (lf 122060555403356) (lf 9961593105863866925062)) (node (lf 1369129474381430828) (lf 16913399932) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6376087579) (lf 936830091722645524) (lf 6376087579) (lf 6376087579)) (node (lf 70926889590881) (lf 129751767810060) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10268893333) (lf 102263910301754) (lf 1071986468585324638) (lf 10268893333)) (node (lf 4362543157) (lf 864783493874843688) (lf 4362543157) (lf 4362543157)) (node (lf 134155788370084) (lf 17181335680) (lf 134155788370084) (lf 134155788370084)) (node (lf 3440927) (lf 792711604440793102) (lf 3440927) (lf 3440927))) (node (node (lf 14966579343) (lf 139647305891936) (lf 14966579343) (lf 14966579343)) (node (lf 12953575599) (lf 9297996781644673400884) (lf 12953575599) (lf 12953575599)) (node (lf 1144045712696983726) (lf 630578719320277000) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3277151) (lf 990873288056471572) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1006706695) (lf 878297595049787416) (lf 129753378422820) (lf 1006706695)) (node (lf 101716705222793) (lf 12080382004) (lf 101716705222793) (lf 101716705222793)) (node (lf 16107839688) (lf 936823494652878856) (lf 16107839688) (lf 16107839688)) (node (lf 16846250171) (lf 1062927586780364812) (lf 16846250171) (lf 16846250171))) (node (node (lf 7748434236364146507923) (lf 1035935127954047016) (lf 129754183811120) (lf 7748434236364146507923)) (node (lf 1080969475564880044) (lf 8412471988117571960860) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 68725718556701) (lf 84666422288410) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956250817) (lf 9445723834631716569100) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 85232590831888008332066826) (lf 1116998270033264704) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 1080990365681238056) (lf 16711688377) (lf 16711688377)) (node (lf 197920146899044) (lf 7986528316) (lf 197920146899044) (lf 197920146899044)) (node (lf 3408183) (lf 8191291195521168441358) (lf 3408183) (lf 3408183))) (node (node (lf 12886196376) (lf 1144050657881211000) (lf 12886196376) (lf 12886196376)) (node (lf 11806492703664705568816) (lf 131954818629690) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1007699) (lf 666607515668217864) (lf 1007699) (lf 1007699)) (node (lf 3473779) (lf 1153051256912085012) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1188972293469052934) (lf 1134990678310223896) (lf 1062971568856743972) (lf 1188972293469052934)) (node (lf 130303739076749) (lf 16107700288) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916693) (lf 135799081844748) (lf 14295916693) (lf 14295916693)) (node (lf 139104664527069) (lf 693631312455745548) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 117110136316053) (lf 1116987274916986924) (lf 129757271015484) (lf 117110136316053)) (node (lf 93091568007182266614972436) (lf 9298023790048298139676) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 69825498701855) (lf 98417297031204) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178761) (lf 8781316789903305113614) (lf 3178761) (lf 3178761))) (node (node (lf 51129237069837) (lf 116557561462868) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311931) (lf 864785692898099244) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307900350637) (lf 15839158342) (lf 130307900350637) (lf 130307900350637)) (node (lf 3227973) (lf 693635710502256660) (lf 3227973) (lf 3227973))) (node (node (lf 99517145063587) (lf 10469769244) (lf 99517145063587) (lf 99517145063587)) (node (lf 1468220762757849094) (lf 136352864600160) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1859763) (lf 738665109706276872) (lf 1859763) (lf 1859763)) (node (lf 3539325) (lf 122056126218266) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204359) (lf 12080734260) (lf 1153006175592693786) (lf 1204359)) (node (lf 3154436131) (lf 11275075624) (lf 3154436131) (lf 3154436131)) (node (lf 14832771277) (lf 1117024664285020260) (lf 14832771277) (lf 14832771277)) (node (lf 16443547829) (lf 74771488800776) (lf 16443547829) (lf 16443547829))) (node (node (lf 1206980094170578948) (lf 1116978478823964700) (lf 17180917820) (lf 1206980094170578948)) (node (lf 1071961176731410598) (lf 16912449632) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295834777) (lf 936826793187762190) (lf 14295834777) (lf 14295834777)) (node (lf 9445881521099734106334) (lf 120955675049996) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14429642887) (lf 131953476067380) (lf 9445723872015111913552) (lf 14429642887)) (node (lf 1515671) (lf 900814494748737576) (lf 1515671) (lf 1515671)) (node (lf 15504023779) (lf 13959618640) (lf 15504023779) (lf 15504023779)) (node (lf 3277077) (lf 8781388847497343172622) (lf 3277077) (lf 3277077))) (node (node (lf 52228882882575) (lf 1144031966183538774) (lf 52228882882575) (lf 52228882882575)) (node (lf 95509714816837451367415836) (lf 9298276000423524368428) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 69826438324271) (lf 130857722863726) (lf 69826438324271) (lf 69826438324271)) (node (lf 3391829) (lf 120956211920916) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 1966091) (lf 120957285662756) (lf 2483134469)) (node (lf 3288670245) (lf 138550008840236) (lf 3288670245) (lf 3288670245)) (node (lf 7449731087) (lf 1112466082901360648) (lf 7449731087) (lf 7449731087)) (node (lf 2056315) (lf 9445732839631948070920) (lf 2056315) (lf 2056315))) (node (node (lf 95667109314694) (lf 774711504212951080) (lf 15839510622) (lf 95667109314694)) (node (lf 106114751783085) (lf 139654889193596) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853147) (lf 990873288056397844) (lf 14832853147) (lf 14832853147)) (node (lf 14167680482238421467232) (lf 999876089399001100) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 12416393365) (lf 1144016569262653498) (lf 12416393365) (lf 12416393365)) (node (lf 4362543145) (lf 109962437853224) (lf 4362543145) (lf 4362543145)) (node (lf 6913024071) (lf 96765009772592) (lf 6913024071) (lf 6913024071)) (node (lf 3375405) (lf 1062946278612533262) (lf 3375405) (lf 3375405))) (node (node (lf 122606218076303) (lf 1117018061242564708) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325087) (lf 9298023803242437673012) (lf 12819325087) (lf 12819325087)) (node (lf 141303419363537) (lf 1062926487000285192) (lf 141303419363537) (lf 141303419363537)) (node (lf 3490145) (lf 1071938082557181972) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764852231) (lf 878307490654584856) (lf 129753378504740) (lf 4764852231)) (node (lf 828755251310133384) (lf 105565599039546) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14698586323) (lf 129754385678344) (lf 14698586323) (lf 14698586323)) (node (lf 70926889607261) (lf 6051198665889813790732) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 29139004497941) (lf 1144006673658003496) (lf 1062963873080541232) (lf 29139004497941)) (node (lf 434227) (lf 9150359765465805717532) (lf 434227) (lf 434227)) (node (lf 12839492372788973043740) (lf 990876586591281178) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1157564759124345024) (lf 1153051256375214092) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 120407194837147) (lf 116561655455828) (lf 120407194837147) (lf 120407194837147)) (node (lf 9150449853405299277976) (lf 1144046258022760488) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 7449960547) (lf 122052099407923) (lf 7449960547) (lf 7449960547)) (node (lf 3440955) (lf 8191345238716696985614) (lf 3440955) (lf 3440955))) (node (node (lf 15235063971) (lf 126454038577176) (lf 15235063971) (lf 15235063971)) (node (lf 17248559295) (lf 9150539925943575281722) (lf 17248559295) (lf 17248559295)) (node (lf 2056437) (lf 1062930885046861832) (lf 2056437) (lf 2056437)) (node (lf 3375481) (lf 738675005310926874) (lf 3375481) (lf 3375481)))) (node (node (node (lf 92919001325701) (lf 878288799225069596) (lf 1153051257985826852) (lf 92919001325701)) (node (lf 129754184654988) (lf 1638496) (lf 129754184654988) (lf 129754184654988)) (node (lf 16443416725) (lf 999897532962947084) (lf 16443416725) (lf 16443416725)) (node (lf 1153060609606910172) (lf 1062934183850229772) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 7822230220957885309074) (lf 1144021519279570988) (lf 129756331376710) (lf 7822230220957885309074)) (node (lf 828761849185206420) (lf 1080981568782778396) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 140202699612375) (lf 129754385907748) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326217) (lf 6493947546356924235790) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569877) (lf 131955623551060) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064438813) (lf 9298023798844391161900) (lf 33539064438813) (lf 33539064438813)) (node (lf 132507057823917) (lf 990906273405468723) (lf 132507057823917) (lf 132507057823917)) (node (lf 3162439) (lf 1062934184387100692) (lf 3162439) (lf 3162439))) (node (node (lf 99517413531813) (lf 138548935098396) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399305) (lf 131956697792612) (lf 14027399305) (lf 14027399305)) (node (lf 8389599349) (lf 1062939681140015112) (lf 8389599349) (lf 8389599349)) (node (lf 3506559) (lf 792718200839471130) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155653) (lf 13087473688) (lf 8781442897289941483546) (lf 155653)) (node (lf 99517413499013) (lf 126454441230366) (lf 99517413499013) (lf 99517413499013)) (node (lf 1486246157188972554) (lf 1117019164847833190) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 8389566517) (lf 114358336749576) (lf 8389566517) (lf 8389566517))) (node (node (lf 7379454317793297612932) (lf 810733704162213916) (lf 120958090969136) (lf 7379454317793297612932)) (node (lf 61026184060967) (lf 16913072252) (lf 61026184060967) (lf 61026184060967)) (node (lf 14967038163) (lf 1112519959240359948) (lf 14967038163) (lf 14967038163)) (node (lf 69826438225983) (lf 738667309400621068) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5838675991) (lf 107214061436974) (lf 1071977664975962182) (lf 5838675991)) (node (lf 516153) (lf 1144046257217454108) (lf 516153) (lf 516153)) (node (lf 139652943790238) (lf 12013928496) (lf 139652943790238) (lf 139652943790238)) (node (lf 3293453) (lf 8191048001141289992206) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 117657073090646) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311925) (lf 1117002670294368300) (lf 68723839311925) (lf 68723839311925)) (node (lf 139104127590573) (lf 135805525426256) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342663) (lf 738671707447132180) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 13087801408) (lf 9445669799132769419290) (lf 1597579)) (node (lf 15503532199) (lf 138549740404776) (lf 15503532199) (lf 15503532199)) (node (lf 15906480269) (lf 9372063008604333998182) (lf 15906480269) (lf 15906480269)) (node (lf 974935) (lf 999873890375745544) (lf 974935) (lf 974935))) (node (node (lf 918820095354028164) (lf 878304192522305566) (lf 15972810822) (lf 918820095354028164)) (node (lf 1450033) (lf 138553766936676) (lf 1450033) (lf 1450033)) (node (lf 136353804877976) (lf 806234503185203220) (lf 136353804877976) (lf 136353804877976)) (node (lf 2105473) (lf 792710504258076684) (lf 2105473) (lf 2105473))) (node (node (lf 1261021641035644936) (lf 1144021519816441908) (lf 9445804936808404729936) (lf 1261021641035644936)) (node (lf 1564839) (lf 1080959579355201576) (lf 1564839) (lf 1564839)) (node (lf 827491) (lf 14899634270) (lf 827491) (lf 827491)) (node (lf 3522841) (lf 114358739402766) (lf 3522841) (lf 3522841))) (node (node (lf 10671579287) (lf 16106913803) (lf 10671579287) (lf 10671579287)) (node (lf 8523358271) (lf 1080969475362652206) (lf 8523358271) (lf 8523358271)) (node (lf 132507192058031) (lf 5239505895649074839560) (lf 132507192058031) (lf 132507192058031)) (node (lf 3490135) (lf 792714902304587796) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9463472261) (lf 16912572540) (lf 792723699068698660) (lf 9463472261)) (node (lf 3825541129) (lf 16107552814) (lf 3825541129) (lf 3825541129)) (node (lf 184724396580942) (lf 806234502379896840) (lf 184724396580942) (lf 184724396580942)) (node (lf 17114833147) (lf 6051171644292049518604) (lf 17114833147) (lf 17114833147))) (node (node (lf 82814444134824463330082835) (lf 878304193193394216) (lf 140753461313646) (lf 82814444134824463330082835)) (node (lf 106114751766697) (lf 1144046256949018648) (lf 106114751766697) (lf 106114751766697)) (node (lf 16846119067) (lf 1153057304226037780) (lf 16846119067) (lf 16846119067)) (node (lf 141304359002305) (lf 8191291194421656813580) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 12416393353) (lf 963875882702389312) (lf 12416393353) (lf 12416393353)) (node (lf 8120639513) (lf 1080981569588084776) (lf 8120639513) (lf 8120639513)) (node (lf 135255434215590) (lf 1112510066051481648) (lf 135255434215590) (lf 135255434215590)) (node (lf 3244337) (lf 936826793187917838) (lf 3244337) (lf 3244337))) (node (node (lf 12953313437) (lf 1135033559263707238) (lf 12953313437) (lf 12953313437)) (node (lf 9371810785588751483038) (lf 1144046258828066868) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 132507057660081) (lf 639585918575034376) (lf 132507057660081) (lf 132507057660081)) (node (lf 3539307) (lf 8781587009179482718228) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11208302727) (lf 107212585041944) (lf 1062963872275234852) (lf 11208302727)) (node (lf 26941055082509) (lf 16107651130) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 12013633548) (lf 1744981) (lf 1744981)) (node (lf 114852675792889672658288700) (lf 8117234002149041668108) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 83418980840616371454885892) (lf 963877534184423468) (lf 1062971569662050352) (lf 83418980840616371454885892)) (node (lf 1532083) (lf 9297969746852769595420) (lf 1532083) (lf 1532083)) (node (lf 1135028616763703452) (lf 1153006175592538138) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3227907) (lf 6493920524759159963662) (lf 3227907) (lf 3227907))) (node (node (lf 8043618171440365453450) (lf 125357748936804) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 137451705688242) (lf 6862999537914772619308) (lf 137451705688242) (lf 137451705688242)) (node (lf 16846266603) (lf 114357195898950) (lf 16846266603) (lf 16846266603)) (node (lf 3375425) (lf 8781650056275731136526) (lf 3375425) (lf 3375425))) (node (node (lf 55528357437477) (lf 94568469331996) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728707) (lf 131954281021504) (lf 1728707) (lf 1728707)) (node (lf 2023651) (lf 693629113432489992) (lf 2023651) (lf 2023651)) (node (lf 3539321) (lf 8781388854094412939290) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 9518673074317735018500) (lf 13087522846) (lf 129752707334170) (lf 9518673074317735018500)) (node (lf 8412526040113757855906) (lf 94569274638376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1679499) (lf 131956831207520) (lf 1679499) (lf 1679499)) (node (lf 16980582645) (lf 130851011411976) (lf 16980582645) (lf 16980582645))) (node (node (lf 122891) (lf 878307490923020316) (lf 140749300564016) (lf 122891)) (node (lf 131403519221927) (lf 14362083414) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150857) (lf 9529876494) (lf 14430150857) (lf 14430150857)) (node (lf 141304358985967) (lf 1062939681408450572) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10671562903) (lf 109963243511860) (lf 1153043558988234822) (lf 10671562903)) (node (lf 417815) (lf 1080956280149180446) (lf 417815) (lf 417815)) (node (lf 70925010329693) (lf 1466428) (lf 70925010329693) (lf 70925010329693)) (node (lf 3244303) (lf 6493992582353198022670) (lf 3244303) (lf 3244303))) (node (node (lf 14832345237) (lf 1035945571368353878) (lf 14832345237) (lf 14832345237)) (node (lf 33538661785629) (lf 131952938844204) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298240007368016167084) (lf 1153035862407045200) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3342667) (lf 1062939681945321492) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7158066364012550996100) (lf 14228676692) (lf 1071986464021921818) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 105564659515436) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 98416223772692) (lf 7449747535) (lf 7449747535)) (node (lf 2023639) (lf 1062963870396186632) (lf 2023639) (lf 2023639))) (node (node (lf 1171471) (lf 86870747512862) (lf 15839395920) (lf 1171471)) (node (lf 35737416605737) (lf 138553901154406) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376104027) (lf 806241100255068180) (lf 6376104027) (lf 6376104027)) (node (lf 70927023808609) (lf 1062946278478315532) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1261038683667202056) (lf 954870335869190202) (lf 1071986468451106908) (lf 1261038683667202056)) (node (lf 2023591) (lf 7084387486198430908456) (lf 2023591) (lf 2023591)) (node (lf 134706081079461) (lf 15973376110) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326235) (lf 130851414065166) (lf 3326235) (lf 3326235))) (node (node (lf 10671546511) (lf 136352529055840) (lf 10671546511) (lf 10671546511)) (node (lf 8523341871) (lf 7084387492795500675124) (lf 8523341871) (lf 8523341871)) (node (lf 1080995317913796782) (lf 76974940848136) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3277149) (lf 1062946279015186452) (lf 3277149) (lf 3277149)))) (node (node (node (lf 11074117765) (lf 878288798956634136) (lf 90164651589668) (lf 11074117765)) (node (lf 101716705222821) (lf 105565196386356) (lf 101716705222821) (lf 101716705222821)) (node (lf 14027423944) (lf 74770817638408) (lf 14027423944) (lf 14027423944)) (node (lf 17114816747) (lf 7674485122781442850828) (lf 17114816747) (lf 17114816747))) (node (node (lf 10403111059) (lf 92368305651752) (lf 936845484885590064) (lf 10403111059)) (node (lf 864788446912544936) (lf 9371657643955939688476) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 68725987057749) (lf 16577151002) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224751857) (lf 8191345237617185357836) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1269787) (lf 1026926277485690944) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 1144006672785342504) (lf 16711622837) (lf 16711622837)) (node (lf 6913040425) (lf 135805525164080) (lf 6913040425) (lf 6913040425)) (node (lf 3506485) (lf 1071934784022298638) (lf 3506485) (lf 3506485))) (node (node (lf 10604478616) (lf 139654083993726) (lf 10604478616) (lf 10604478616)) (node (lf 96718788228421268288241712) (lf 1080969476167958586) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1153054011731607728) (lf 6051198663690790535176) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3359091) (lf 9445723839029763080212) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9740061028098481635332) (lf 1035935126880305176) (lf 1062970469345099812) (lf 9740061028098481635332)) (node (lf 97318390243469) (lf 13423345728) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241820693) (lf 76970511982604) (lf 6241820693) (lf 6241820693)) (node (lf 141304224719085) (lf 9445399575458545303564) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99516339658901) (lf 1026927928967725100) (lf 130849266253884) (lf 99516339658901)) (node (lf 33538661720085) (lf 9297996768450533867548) (lf 33538661720085) (lf 33538661720085)) (node (lf 1826911) (lf 16577232932) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 8117234003248553295886) (lf 3514795) (lf 3514795))) (node (node (lf 33537051025429) (lf 138551888470140) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026805) (lf 7084387488397454164012) (lf 35738222026805) (lf 35738222026805)) (node (lf 132507057873125) (lf 122057803939910) (lf 132507057873125) (lf 132507057873125)) (node (lf 3547567) (lf 6051225691885624573972) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414891845003001860) (lf 13423050780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 21744091140) (lf 1135039060378615872) (lf 21744091140) (lf 21744091140)) (node (lf 2056403) (lf 8781343808202534502408) (lf 2056403) (lf 2056403)) (node (lf 3391869) (lf 10335338522) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335429) (lf 13087637548) (lf 999883785980395546) (lf 1335429)) (node (lf 8412526040113757855876) (lf 105564391079976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794187) (lf 139654083887200) (lf 1794187) (lf 1794187)) (node (lf 16980549861) (lf 8117360100739585015816) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269899) (lf 963877533110681628) (lf 14898937916) (lf 1269899)) (node (lf 131403384938639) (lf 15435874400) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430052505) (lf 98415820718094) (lf 14430052505) (lf 14430052505)) (node (lf 141304358756543) (lf 9395732492) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14429642899) (lf 107214464090164) (lf 8191345275000580702288) (lf 14429642899)) (node (lf 1515699) (lf 9150539910550412492830) (lf 1515699) (lf 1515699)) (node (lf 1585337444088922192) (lf 2023494) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3178773) (lf 8117306060842591354894) (lf 3178773) (lf 3178773))) (node (node (lf 1302559) (lf 1135024763170685014) (lf 1302559) (lf 1302559)) (node (lf 95507501207548606221221916) (lf 9150611975841031946284) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9298240007367613317292) (lf 129757271711838) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3260753) (lf 9932603412) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483101701) (lf 15301959780) (lf 11006345252) (lf 2483101701)) (node (lf 22542605918217) (lf 126455380754476) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302181903) (lf 630578718045208584) (lf 5302181903) (lf 5302181903)) (node (lf 16712114361) (lf 8781641045777941495816) (lf 16712114361) (lf 16712114361))) (node (node (lf 9961593105864873598986) (lf 1134993976845107230) (lf 15839494236) (lf 9961593105864873598986)) (node (lf 1369129474381430824) (lf 17047617662) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14967087323) (lf 936847138716516372) (lf 14967087323) (lf 14967087323)) (node (lf 70926889590849) (lf 1071933684510588940) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10268893321) (lf 131953878720570) (lf 9445804944504986124382) (lf 10268893321)) (node (lf 3825639465) (lf 9150449844055423057960) (lf 3825639465) (lf 3825639465)) (node (lf 1099008066820260004) (lf 96761050193968) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359011) (lf 7674638246268285353998) (lf 3359011) (lf 3359011))) (node (node (lf 14966841503) (lf 139651063988320) (lf 14966841503) (lf 14966841503)) (node (lf 12953575583) (lf 900825490670485556) (lf 12953575583) (lf 12953575583)) (node (lf 141303419363565) (lf 7674476113383164837896) (lf 141303419363565) (lf 141303419363565)) (node (lf 3318163) (lf 129752304680980) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 878300893584719896) (lf 1071946878650122276) (lf 4764803079)) (node (lf 6789194545579406164104) (lf 16107601972) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5839167571) (lf 990866690986631176) (lf 5839167571) (lf 5839167571)) (node (lf 16846119099) (lf 8781289767206029213708) (lf 16846119099) (lf 16846119099))) (node (node (lf 1220629) (lf 131952670761000) (lf 1071953475719970864) (lf 1220629)) (node (lf 1080969475564880040) (lf 6641602571436743295004) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12839492374438441861204) (lf 84667093377050) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1157564759124410608) (lf 1062971567246131212) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 85232590957989897477251082) (lf 1116999922857476160) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416524441) (lf 9371981909726180720680) (lf 12416524441) (lf 12416524441)) (node (lf 197918938923048) (lf 16576462908) (lf 197918938923048) (lf 197918938923048)) (node (lf 3473719) (lf 1062963870798839822) (lf 3473719) (lf 3473719))) (node (node (lf 12886179992) (lf 1144052853146370172) (lf 12886179992) (lf 12886179992)) (node (lf 11806492703664571351088) (lf 1135017069743407162) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1007667) (lf 666607516339306504) (lf 1007667) (lf 1007667)) (node (lf 3506547) (lf 9445804903823055896596) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1188972293469052932) (lf 1135014318682636312) (lf 8781650068370359042084) (lf 1188972293469052932)) (node (lf 96768634421388) (lf 136352327729216) (lf 96768634421388) (lf 96768634421388)) (node (lf 121510330785941) (lf 936847138179645452) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445872513900345131228) (lf 693631313126834188) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 117110136348821) (lf 1116999921515298860) (lf 130857722298428) (lf 117110136348821)) (node (lf 101716973625493) (lf 1135017067730141212) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364418591) (lf 98417297113124) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211529) (lf 9445399576558056931342) (lf 3211529) (lf 3211529))) (node (node (lf 51131384569883) (lf 116561319559252) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504365) (lf 8486367059599694495788) (lf 33539064504365) (lf 33539064504365)) (node (lf 139104127639725) (lf 15838666822) (lf 139104127639725) (lf 139104127639725)) (node (lf 3260741) (lf 693635711173345300) (lf 3260741) (lf 3260741))) (node (node (lf 125905424130211) (lf 125354795368476) (lf 125905424130211) (lf 125905424130211)) (node (lf 1468229558850871302) (lf 138551887888480) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1728691) (lf 738665110377365512) (lf 1728691) (lf 1728691)) (node (lf 3359103) (lf 15838953498) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335431) (lf 13087703092) (lf 8117504225823265783834) (lf 1335431)) (node (lf 6912598055) (lf 125355600674856) (lf 6912598055) (lf 6912598055)) (node (lf 15906513101) (lf 1144046262049292388) (lf 15906513101) (lf 15906513101)) (node (lf 16443416757) (lf 990866690986704904) (lf 16443416757) (lf 16443416757))) (node (node (lf 1206988890263601156) (lf 1144000076588236828) (lf 13959299142) (lf 1206988890263601156)) (node (lf 1071953480082833550) (lf 17046683744) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16711852185) (lf 936847138313863182) (lf 16711852185) (lf 16711852185)) (node (lf 9445881521099734106302) (lf 122055186694156) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7895918115861830975622) (lf 1116991672963498036) (lf 8781650092559614853200) (lf 7895918115861830975622)) (node (lf 2023609) (lf 774711501327269928) (lf 2023609) (lf 2023609)) (node (lf 15504007331) (lf 16577593424) (lf 15504007331) (lf 15504007331)) (node (lf 3375385) (lf 9445471634152094990350) (lf 3375385) (lf 3375385))) (node (node (lf 52231030431759) (lf 125353654517856) (lf 52231030431759) (lf 52231030431759)) (node (lf 1564735) (lf 9372062976718496792620) (lf 1564735) (lf 1564735)) (node (lf 69826438291503) (lf 135805659873390) (lf 69826438291503) (lf 69826438291503)) (node (lf 3490133) (lf 122055723565076) (lf 3490133) (lf 3490133)))) (node (node (node (lf 106501) (lf 1966219) (lf 122056797306916) (lf 106501)) (node (lf 31338833158153) (lf 139649520484396) (lf 31338833158153) (lf 31338833158153)) (node (lf 1712209) (lf 806222407751811080) (lf 1712209) (lf 1712209)) (node (lf 8523849851) (lf 1071986462813962248) (lf 8523849851) (lf 8523849851))) (node (node (lf 95668115988618) (lf 878296496611885096) (lf 130856782774366) (lf 95668115988618)) (node (lf 132503030849709) (lf 6346382606463792283672) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967070931) (lf 129754385776660) (lf 14967070931) (lf 14967070931)) (node (lf 14167680482238421270592) (lf 129751767891980) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1253525) (lf 1144021520219095098) (lf 1253525) (lf 1253525)) (node (lf 4362543129) (lf 1026930677478359080) (lf 4362543129) (lf 4362543129)) (node (lf 7449927751) (lf 936845484885434416) (lf 7449927751) (lf 7449927751)) (node (lf 3440941) (lf 8781442890692871716878) (lf 3440941) (lf 3440941))) (node (node (lf 122606218043535) (lf 1117018065000661092) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 131954818580532) (lf 17114325179) (lf 17114325179)) (node (lf 141303419363505) (lf 8781280757807751200776) (lf 141303419363505) (lf 141303419363505)) (node (lf 3514795) (lf 1153002877057810452) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764917767) (lf 109961364463640) (lf 1071946878650204196) (lf 4764917767)) (node (lf 828759099802173576) (lf 13423296570) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14698602707) (lf 806222408020246540) (lf 14698602707) (lf 14698602707)) (node (lf 70926889558109) (lf 81373255860236) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 46731190542357) (lf 810742500255236140) (lf 8781587024572645507120) (lf 46731190542357)) (node (lf 483379) (lf 9297933718055750565916) (lf 483379) (lf 483379)) (node (lf 139103053766813) (lf 999883785980239898) (lf 139103053766813) (lf 139103053766813)) (node (lf 1157564758855909568) (lf 9445804899425009385484) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 120409073901723) (lf 117661167083606) (lf 120409073901723) (lf 120409073901723)) (node (lf 67624059232283) (lf 9298275998224501112872) (lf 67624059232283) (lf 67624059232283)) (node (lf 8255299691) (lf 130849266171955) (lf 8255299691) (lf 8255299691)) (node (lf 3522875) (lf 1062970467868704782) (lf 3522875) (lf 3522875))) (node (node (lf 1017911383462019235) (lf 16107372568) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953526449) (lf 1026930679088971840) (lf 12953526449) (lf 12953526449)) (node (lf 2007267) (lf 8781316786604770230280) (lf 2007267) (lf 2007267)) (node (lf 3408249) (lf 738675005982015514) (lf 3408249) (lf 3408249)))) (node (node (node (lf 110512261243017) (lf 756690508633669660) (lf 9445804912619148918820) (lf 110512261243017)) (node (lf 129753983254668) (lf 15302459492) (lf 129753983254668) (lf 129753983254668)) (node (lf 1098999269653364884) (lf 1112511163147206668) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1139548161054703836) (lf 9445426597056309575692) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7822230218758660702340) (lf 954858787842981934) (lf 1071971067906097222) (lf 7822230218758660702340)) (node (lf 1098979476296319140) (lf 9371909845535072895004) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202699612319) (lf 1071955128611618852) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178765) (lf 693632411967373326) (lf 3178765) (lf 3178765))) (node (node (lf 51131384569869) (lf 1117009268907638868) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860077) (lf 9371810775139363586092) (lf 68723570860077) (lf 68723570860077)) (node (lf 139104396091597) (lf 1112510068198965328) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211591) (lf 9445426601454356086804) (lf 3211591) (lf 3211591))) (node (node (lf 95119098552453) (lf 92369580261406) (lf 95119098552453) (lf 95119098552453)) (node (lf 13960290440) (lf 1117018065336205412) (lf 13960290440) (lf 13960290440)) (node (lf 8121131093) (lf 8781388844198808289288) (lf 8121131093) (lf 8121131093)) (node (lf 3178881) (lf 792718201510559770) (lf 3178881) (lf 3178881)))))) (node (node (node (node (node (lf 90119) (lf 10470121500) (lf 84667093450778) (lf 90119)) (node (lf 125906229502117) (lf 136350046027806) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679555) (lf 136355549610104) (lf 1679555) (lf 1679555)) (node (lf 7852564565) (lf 120955406614536) (lf 7852564565) (lf 7852564565))) (node (node (lf 900812294652502150) (lf 837755301926486044) (lf 122057602613296) (lf 900812294652502150)) (node (lf 61027123601455) (lf 17047289982) (lf 61027123601455) (lf 61027123601455)) (node (lf 14967038103) (lf 1153057303689166860) (lf 14967038103) (lf 14967038103)) (node (lf 115457138711704186634747998) (lf 7674584201973245181964) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 5838725143) (lf 131953073414190) (lf 1153042459476590662) (lf 5838725143)) (node (lf 466967) (lf 9372062967922403770396) (lf 466967) (lf 466967)) (node (lf 139652943757470) (lf 11812134960) (lf 139652943757470) (lf 139652943757470)) (node (lf 3326221) (lf 8781343811501069385742) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230805) (lf 117660831187030) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221912093) (lf 1144024268058640428) (lf 35738221912093) (lf 35738221912093)) (node (lf 130307497500845) (lf 1071971072536854608) (lf 130307497500845) (lf 130307497500845)) (node (lf 3162443) (lf 7674584206371291693076) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335443) (lf 1638539) (lf 1062970468674011162) (lf 1335443)) (node (lf 11745419427) (lf 139649252048936) (lf 11745419427) (lf 11745419427)) (node (lf 1062970472298815628) (lf 1135043461646352504) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 2040055) (lf 129751499456520) (lf 2040055) (lf 2040055))) (node (node (lf 918828891447050372) (lf 878307491057238046) (lf 17180917830) (lf 918828891447050372)) (node (lf 26941189365801) (lf 139653278580836) (lf 26941189365801) (lf 26941189365801)) (node (lf 136353804779672) (lf 9932529684) (lf 136353804779672) (lf 136353804779672)) (node (lf 70927023841401) (lf 792710504929165324) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1261038683667218452) (lf 864793392365174842) (lf 1062971572614840412) (lf 1261038683667218452)) (node (lf 1564823) (lf 7084360464600666636328) (lf 1564823) (lf 1564823)) (node (lf 958565) (lf 1933491) (lf 958565) (lf 958565)) (node (lf 3162395) (lf 120955809267726) (lf 3162395) (lf 3162395))) (node (node (lf 10671579279) (lf 16107266144) (lf 10671579279) (lf 10671579279)) (node (lf 4228341791) (lf 131953073061934) (lf 4228341791) (lf 4228341791)) (node (lf 140203907735727) (lf 5460866824533992112136) (lf 140203907735727) (lf 140203907735727)) (node (lf 3178845) (lf 792714902975676436) (lf 3178845) (lf 3178845)))) (node (node (node (lf 10000343173) (lf 16913031292) (lf 7674638258362913259556) (lf 10000343173)) (node (lf 97318121824421) (lf 136351119769646) (lf 97318121824421) (lf 97318121824421)) (node (lf 22549364817) (lf 9127223304) (lf 22549364817) (lf 22549364817)) (node (lf 16980599019) (lf 78074720927756) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659219) (lf 864783496760524840) (lf 990888681219260464) (lf 10134659219)) (node (lf 132503030833321) (lf 6346391615862070296604) (lf 132503030833321) (lf 132503030833321)) (node (lf 9224371956933029675162) (lf 806234503587856410) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358969585) (lf 1062963870664622092) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1253513) (lf 963877535526600768) (lf 1253513) (lf 1253513)) (node (lf 12953526453) (lf 131952670408744) (lf 12953526453) (lf 12953526453)) (node (lf 135255904018598) (lf 999895880608145456) (lf 135255904018598) (lf 135255904018598)) (node (lf 3309873) (lf 990869989521670158) (lf 3309873) (lf 3309873))) (node (node (lf 12953313433) (lf 136355549110392) (lf 12953313433) (lf 12953313433)) (node (lf 1581121) (lf 7896071256936496496698) (lf 1581121) (lf 1581121)) (node (lf 141303419117745) (lf 7674485120582419595272) (lf 141303419117745) (lf 141303419117745)) (node (lf 3285391) (lf 9445669795834234535956) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134610055) (lf 1026904287253135384) (lf 8781587017975575740452) (lf 10134610055)) (node (lf 33538393350157) (lf 136351925076026) (lf 33538393350157) (lf 33538393350157)) (node (lf 6241820755) (lf 16577036300) (lf 6241820755) (lf 6241820755)) (node (lf 141304224768237) (lf 8191020978444014092300) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 99516071190675) (lf 94567328907308) (lf 8781650074967428808752) (lf 99516071190675)) (node (lf 1466531) (lf 7084387479601361141788) (lf 1466531) (lf 1466531)) (node (lf 1135028616763637916) (lf 1153019921233346586) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3252619) (lf 666610814203101198) (lf 3252619) (lf 3252619))) (node (node (lf 8043618172539877081226) (lf 126457260105830) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126004372998078618) (lf 7084360466799689891884) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040943843) (lf 135803645329478) (lf 16040943843) (lf 16040943843)) (node (lf 3408193) (lf 9445732842930482954254) (lf 3408193) (lf 3408193))) (node (node (lf 55528894308389) (lf 98966515908636) (lf 55528894308389) (lf 55528894308389)) (node (lf 1859779) (lf 1135012667535917120) (lf 1859779) (lf 1859779)) (node (lf 2023635) (lf 693629114103578632) (lf 2023635) (lf 2023635)) (node (lf 3187075) (lf 9445471640749164757018) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 11275427880) (lf 1071941381091983386) (lf 1106053)) (node (lf 8412490009117514285188) (lf 95668786282536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794243) (lf 1135033558256894048) (lf 1794243) (lf 1794243)) (node (lf 16712114405) (lf 140746616209416) (lf 16712114405) (lf 16712114405))) (node (node (lf 221195) (lf 109961632899100) (lf 573500) (lf 221195)) (node (lf 105015240155279) (lf 126458199326806) (lf 105015240155279) (lf 105015240155279)) (node (lf 16711868629) (lf 12013649934) (lf 16711868629) (lf 16711868629)) (node (lf 141304358985951) (lf 8781388846397831544844) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10268893319) (lf 963869285632622644) (lf 130857722298438) (lf 10268893319)) (node (lf 516119) (lf 7895981169550786134046) (lf 516119) (lf 516119)) (node (lf 70925010329681) (lf 2023484) (lf 70925010329681) (lf 70925010329681)) (node (lf 3293455) (lf 738668408241160206) (lf 3293455) (lf 3293455))) (node (node (lf 14832345229) (lf 1035945575126450262) (lf 14832345229) (lf 14832345229)) (node (lf 68723570810925) (lf 1135001672419639340) (lf 68723570810925) (lf 68723570810925)) (node (lf 8855504637150434525356) (lf 1153057308252569680) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3178833) (lf 8781388850795878055956) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 14362894422) (lf 1153051257314738202) (lf 1089541)) (node (lf 15503515783) (lf 13423181868) (lf 15503515783) (lf 15503515783)) (node (lf 5436465167) (lf 98417297514532) (lf 5436465167) (lf 5436465167)) (node (lf 2039929) (lf 9445669789237164769288) (lf 2039929) (lf 2039929))) (node (node (lf 9961448981879698046982) (lf 107212987695134) (lf 130855843250256) (lf 9961448981879698046982)) (node (lf 11215908654132681343016) (lf 139653412798566) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6241869851) (lf 81367887405076) (lf 6241869851) (lf 6241869851)) (node (lf 70927023808577) (lf 76970512056332) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10268893333) (lf 963872584167505978) (lf 1153051261743923292) (lf 10268893333)) (node (lf 9076653869361316282518) (lf 7822257249148155150376) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 134156258156770) (lf 15972884590) (lf 134156258156770) (lf 134156258156770)) (node (lf 3359007) (lf 140747018862606) (lf 3359007) (lf 3359007))) (node (node (lf 14966579351) (lf 138547794247776) (lf 14966579351) (lf 14966579351)) (node (lf 8523341855) (lf 900822192135553076) (lf 8523341855) (lf 8523341855)) (node (lf 1144046262788374702) (lf 6493884492663606050824) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3342685) (lf 8781442893991406600212) (lf 3342685) (lf 3342685)))) (node (node (node (lf 11074183301) (lf 756688309610414104) (lf 990882084149493796) (lf 11074183301)) (node (lf 97318121808009) (lf 13423247412) (lf 97318121808009) (lf 97318121808009)) (node (lf 131955422757064) (lf 74771488727048) (lf 131955422757064) (lf 131955422757064)) (node (lf 17114816731) (lf 8117206980551277395980) (lf 17114816731) (lf 17114816731))) (node (node (lf 14161207443) (lf 107213658783784) (lf 990888681219342384) (lf 14161207443)) (node (lf 8855301943827497320616) (lf 6641584557038233780252) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332555767837) (lf 792718200235491354) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224751809) (lf 1062970467734487052) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 32437673631771) (lf 1035933476740448320) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526441) (lf 1080989266169593896) (lf 12953526441) (lf 12953526441)) (node (lf 8121016361) (lf 4698112051) (lf 8121016361) (lf 8121016361)) (node (lf 3522869) (lf 1152999578522927118) (lf 3522869) (lf 3522869))) (node (node (lf 105563720745112) (lf 139654084452478) (lf 105563720745112) (lf 105563720745112)) (node (lf 11806492703664705601592) (lf 9298023806540972556346) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153054011597390000) (lf 81372987424776) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3391859) (lf 1062971567783002132) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1188963496369373188) (lf 131951597019160) (lf 8781641061171104284708) (lf 1188963496369373188)) (node (lf 130304007577765) (lf 12885688384) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308438262509879316) (lf 98415686500364) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141304224719069) (lf 84671790792716) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 117108525703317) (lf 1035922481624170540) (lf 129757136781372) (lf 117108525703317)) (node (lf 93091568025198314593337380) (lf 900825489059872796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825498701911) (lf 806241101328810020) (lf 69825498701911) (lf 69825498701911)) (node (lf 3547567) (lf 8191020979543525720078) (lf 3547567) (lf 3547567))) (node (node (lf 51129237069845) (lf 139651399639166) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026797) (lf 9297996777246626889772) (lf 35738222026797) (lf 35738222026797)) (node (lf 139104396091627) (lf 122053777408070) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178821) (lf 84672327663636) (lf 3178821) (lf 3178821))) (node (node (lf 88255274414894044227608580) (lf 116558702215196) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 178127595274244) (lf 1144046259633373248) (lf 178127595274244) (lf 178127595274244)) (node (lf 2056371) (lf 9445426594857286320136) (lf 2056371) (lf 2056371)) (node (lf 3416479) (lf 114359544709146) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 11678081070) (lf 129752707416090) (lf 1597573)) (node (lf 3154452519) (lf 13423149096) (lf 3154452519) (lf 3154452519)) (node (lf 1925259) (lf 1144050653250650208) (lf 1925259) (lf 1925259)) (node (lf 16980549845) (lf 1062946278209880072) (lf 16980549845) (lf 16980549845))) (node (node (lf 1155085) (lf 85771235885084) (lf 1933372) (lf 1155085)) (node (lf 131404458745999) (lf 1966176) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711868569) (lf 78073312100366) (lf 16711868569) (lf 16711868569)) (node (lf 140204578824415) (lf 9395814412) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10671546503) (lf 1026919680415924276) (lf 1062970472297889872) (lf 10671546503)) (node (lf 1564857) (lf 1035914782559698974) (lf 1564857) (lf 1564857)) (node (lf 1585337444088905808) (lf 13959299123) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3195157) (lf 8191093037137563779086) (lf 3195157) (lf 3195157))) (node (node (lf 34636696870927) (lf 1135024766928781398) (lf 34636696870927) (lf 34636696870927)) (node (lf 95509714830349899919687724) (lf 1117024660526923820) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1957999) (lf 135805525540958) (lf 1957999) (lf 1957999)) (node (lf 3293521) (lf 9932685332) (lf 3293521) (lf 3293521)))) (node (node (node (lf 73733) (lf 15302418532) (lf 11006427172) (lf 73733)) (node (lf 2751782921) (lf 16107536428) (lf 2751782921) (lf 2751782921)) (node (lf 7449862223) (lf 806221308240166920) (lf 7449862223) (lf 7449862223)) (node (lf 17249018041) (lf 9445723832432693313544) (lf 17249018041) (lf 17249018041))) (node (node (lf 81605370723245044522893318) (lf 1144001176099864606) (lf 130856648556636) (lf 81605370723245044522893318)) (node (lf 1369129474381414440) (lf 138555109113976) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14832853203) (lf 936830094340128788) (lf 14832853203) (lf 14832853203)) (node (lf 70926889394241) (lf 936825693676290060) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1253527) (lf 1116994971498381370) (lf 1253527) (lf 1253527)) (node (lf 3825639449) (lf 9371810772940340330536) (lf 3825639449) (lf 3825639449)) (node (lf 134156258156708) (lf 98418102337584) (lf 134156258156708) (lf 134156258156708)) (node (lf 3457315) (lf 8117360104038119899150) (lf 3457315) (lf 3457315))) (node (node (lf 87421577519247) (lf 1035953267949748324) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114341567) (lf 864790090944610356) (lf 17114341567) (lf 17114341567)) (node (lf 132507192107217) (lf 8117197971152999383048) (lf 132507192107217) (lf 132507192107217)) (node (lf 3375457) (lf 936830091722801172) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1543626759) (lf 878304192119652376) (lf 936838887815823396) (lf 1543626759)) (node (lf 828759099802173604) (lf 138550545711156) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5704933395) (lf 999873890375589896) (lf 5704933395) (lf 5704933395)) (node (lf 9372081034554964132026) (lf 9445372553860781031436) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 46730922074131) (lf 1134999474403246120) (lf 8117504237917893689392) (lf 46730922074131)) (node (lf 1080969475564863656) (lf 6862963500321660567580) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12839366271999406669852) (lf 936833390257528858) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9482770506747171700928) (lf 8781650055176219508748) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 85232590957988797898440714) (lf 1135012668542779456) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622825) (lf 1117024660258488360) (lf 16711622825) (lf 16711622825)) (node (lf 197920146898984) (lf 114354578489395) (lf 197920146898984) (lf 197920146898984)) (node (lf 3522871) (lf 8781587005880947834894) (lf 3522871) (lf 3522871))) (node (node (lf 10699552943005363372067) (lf 1144052856904466556) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12953575601) (lf 8412670162993851039802) (lf 12953575601) (lf 12953575601)) (node (lf 111830139851395718072385586) (lf 7674512142180183867400) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3539315) (lf 90170288537626) (lf 3539315) (lf 3539315)))) (node (node (node (lf 92919001325703) (lf 1143997877564981272) (lf 9445732855025110859812) (lf 92919001325703)) (node (lf 129754184655012) (lf 138551351017536) (lf 129754184655012) (lf 129754184655012)) (node (lf 16443482325) (lf 1112503466565697548) (lf 16443482325) (lf 16443482325)) (node (lf 1153060609606975724) (lf 7674539165976971395084) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6641530511650192507012) (lf 1135001673426501676) (lf 990906273405468742) (lf 6641530511650192507012)) (node (lf 134702591025317) (lf 8412670146501176623132) (lf 134702591025317) (lf 134702591025317)) (node (lf 105785658228184424664186958) (lf 936838887815667748) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3227913) (lf 6051225688587089690638) (lf 3227913) (lf 3227913))) (node (node (lf 33537050976269) (lf 1026937272601968724) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504349) (lf 1080969475228434476) (lf 33539064504349) (lf 33539064504349)) (node (lf 139104396091621) (lf 16577822790) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293509) (lf 7674539170375017906196) (lf 3293509) (lf 3293509))) (node (node (lf 99517413499043) (lf 16107405340) (lf 99517413499043) (lf 99517413499043)) (node (lf 1468229559387742214) (lf 139651399532640) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 9224480056518695862450) (lf 8117306057544056471560) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3383707) (lf 130852219371546) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597575) (lf 12483387450) (lf 8191291202118238208026) (lf 1597575)) (node (lf 11342766243) (lf 126455112319016) (lf 11342766243) (lf 11342766243)) (node (lf 14027432077) (lf 9372081021903331885156) (lf 14027432077) (lf 14027432077)) (node (lf 991351) (lf 129751499374600) (lf 991351) (lf 991351))) (node (node (lf 1206988891270258698) (lf 1144021518205829148) (lf 14764703814) (lf 1206988891270258698)) (node (lf 1071961176731410574) (lf 126459138850916) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16711753881) (lf 936826795805245454) (lf 16711753881) (lf 16711753881)) (node (lf 9445881521099733975230) (lf 15838838796) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1253401) (lf 1135006071473012788) (lf 9445732879214366670928) (lf 1253401)) (node (lf 1564851) (lf 8412490009113151242280) (lf 1564851) (lf 1564851)) (node (lf 15772442787) (lf 14764703795) (lf 15772442787) (lf 15772442787)) (node (lf 3408153) (lf 96766553096206) (lf 3408153) (lf 3408153))) (node (node (lf 10551816850382935736334) (lf 125357412614240) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592315) (lf 9372080991117006307372) (lf 4362592315) (lf 4362592315)) (node (lf 13503584176538181550126) (lf 140753327095859) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3359063) (lf 15838904340) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483200005) (lf 1966275) (lf 15839035428) (lf 2483200005)) (node (lf 2751766537) (lf 13423198254) (lf 2751766537) (lf 2751766537)) (node (lf 184724396580942) (lf 666607515064238088) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389615675) (lf 1153051256106778632) (lf 8389615675) (lf 8389615675))) (node (node (lf 783713206178758790) (lf 810740301231980584) (lf 140752387571806) (lf 783713206178758790)) (node (lf 106114751783081) (lf 774702705234247704) (lf 106114751783081) (lf 106114751783081)) (node (lf 16846151899) (lf 135805524934676) (lf 16846151899) (lf 16846151899)) (node (lf 14167680481138641207360) (lf 1071933684510670860) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 101715094446217) (lf 109964048818240) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120705081) (lf 1035937876733116456) (lf 8120705081) (lf 8120705081)) (node (lf 131407143526567) (lf 1112503468981616688) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457325) (lf 78070023684110) (lf 3457325) (lf 3457325))) (node (node (lf 122608365592719) (lf 1135032459752079460) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 131953475715124) (lf 12819226783) (lf 12819226783)) (node (lf 132507191877809) (lf 9445363544462503018504) (lf 132507191877809) (lf 132507191877809)) (node (lf 3539297) (lf 8117504222524730900500) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4765048839) (lf 963853892469833752) (lf 1153011673150832676) (lf 4765048839)) (node (lf 828759099802157192) (lf 12483035194) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14430134419) (lf 1112467182681440268) (lf 14430134419) (lf 14430134419)) (node (lf 70926889361469) (lf 666609714691473420) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 46732801155093) (lf 837764098019508268) (lf 8191345257408394657840) (lf 46732801155093)) (node (lf 417827) (lf 8412499009715336232988) (lf 417827) (lf 417827)) (node (lf 139103053717661) (lf 129754385825818) (lf 139103053717661) (lf 139103053717661)) (node (lf 1157563659344281792) (lf 5682263785514463297550) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 6862900449933387776138) (lf 13422911584) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11585104751533025091634) (lf 9372062974519473537064) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1630370142700265570) (lf 130853897093180) (lf 1630370142700265570) (lf 1630370142700265570)) (node (lf 3277117) (lf 8781641049076476379150) (lf 3277117) (lf 3277117))) (node (node (lf 1351717) (lf 138548666662936) (lf 1351717) (lf 1351717)) (node (lf 17248559289) (lf 131954818678848) (lf 17248559289) (lf 17248559289)) (node (lf 2007251) (lf 9445399573259522048008) (lf 2007251) (lf 2007251)) (node (lf 3424633) (lf 7674584209669826576410) (lf 3424633) (lf 3424633)))) (node (node (node (lf 756688309476966532) (lf 774704907143184412) (lf 11811651632) (lf 756688309476966532)) (node (lf 1062946280693858444) (lf 15436677222) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 129754385711116) (lf 1761367) (lf 1761367)) (node (lf 1153060609204256988) (lf 90169349013516) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 7822230220957683957892) (lf 954870335063883822) (lf 1153035862406725702) (lf 7822230220957683957892)) (node (lf 1098979476296319124) (lf 131951865102364) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 140202699579551) (lf 1071946879254511652) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195149) (lf 693632412638461966) (lf 3195149) (lf 3195149))) (node (node (lf 10537361557) (lf 1135023663659057236) (lf 10537361557) (lf 10537361557)) (node (lf 68723570860061) (lf 1026930677746794540) (lf 68723570860061) (lf 68723570860061)) (node (lf 139104396091565) (lf 999913472794427443) (lf 139104396091565) (lf 139104396091565)) (node (lf 3227975) (lf 90169885884436) (lf 3227975) (lf 3227975))) (node (node (lf 125905692598437) (lf 102265185058846) (lf 125905692598437) (lf 125905692598437)) (node (lf 745551) (lf 1135032463845720164) (lf 745551) (lf 745551)) (node (lf 8121131061) (lf 96766150443016) (lf 8121131061) (lf 8121131061)) (node (lf 3211649) (lf 7674638252865355120666) (lf 3211649) (lf 3211649)))))) (node (node (node (node (node (lf 155655) (lf 13087506460) (lf 990876586591354906) (lf 155655)) (node (lf 125906229436549) (lf 138549069316126) (lf 125906229436549) (lf 125906229436549)) (node (lf 1794253) (lf 138554572865660) (lf 1794253) (lf 1794253)) (node (lf 7852564533) (lf 122054918258696) (lf 7852564533) (lf 7852564533))) (node (node (lf 900812294652502148) (lf 878304192388087836) (lf 15839133744) (lf 900812294652502148)) (node (lf 61026184060943) (lf 14227865684) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976631447) (lf 806225706689396750) (lf 122609976631447) (lf 122609976631447)) (node (lf 115457138711704186634747966) (lf 8117306059743079727116) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 5838659591) (lf 837768496066019380) (lf 129757271015494) (lf 5838659591)) (node (lf 974905) (lf 900812295054360606) (lf 974905) (lf 974905)) (node (lf 1144036915530088606) (lf 16577331248) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3162383) (lf 9445426598155821203470) (lf 3162383) (lf 3162383))) (node (node (lf 121506572230797) (lf 1026938372113596502) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311917) (lf 963864884700430380) (lf 68723839311917) (lf 68723839311917)) (node (lf 139104127393965) (lf 1153035862406725683) (lf 139104127393965) (lf 139104127393965)) (node (lf 3195211) (lf 8117306064141126238228) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 1638595) (lf 8781641055673546145818) (lf 1597587)) (node (lf 15503515811) (lf 98967589650476) (lf 15503515811) (lf 15503515811)) (node (lf 5436465223) (lf 1144050660901109880) (lf 5436465223) (lf 5436465223)) (node (lf 2089207) (lf 1152996279988043784) (lf 2089207) (lf 2089207))) (node (node (lf 918828892453707914) (lf 109961767116830) (lf 120960238452816) (lf 918828892453707914)) (node (lf 35737416622125) (lf 16108011622) (lf 35737416622125) (lf 35737416622125)) (node (lf 136353670561944) (lf 12013699092) (lf 136353670561944) (lf 136353670561944)) (node (lf 70927023841377) (lf 7674638245168773726220) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10330428896601853558792) (lf 109963646165050) (lf 8781650099156684619868) (lf 10330428896601853558792)) (node (lf 2023615) (lf 1080962877890134056) (lf 2023615) (lf 2023615)) (node (lf 827429) (lf 2023660) (lf 827429) (lf 827429)) (node (lf 3195163) (lf 122055320911886) (lf 3195163) (lf 3195163))) (node (node (lf 12819095707) (lf 16107724896) (lf 12819095707) (lf 12819095707)) (node (lf 8523341883) (lf 1080990366083891246) (lf 8523341883) (lf 8523341883)) (node (lf 140203773452463) (lf 5682227753418909384712) (lf 140203773452463) (lf 140203773452463)) (node (lf 3195229) (lf 7674638249566820237332) (lf 3195229) (lf 3195229)))) (node (node (node (lf 11074084997) (lf 17046790270) (lf 8117360116132747804708) (lf 11074084997)) (node (lf 92919941079177) (lf 139649654702126) (lf 92919941079177) (lf 92919941079177)) (node (lf 132505178579145) (lf 12013600776) (lf 132505178579145) (lf 132505178579145)) (node (lf 16980599003) (lf 6493893502061884063756) (lf 16980599003) (lf 16980599003))) (node (node (lf 10403094675) (lf 954855489308098600) (lf 999895880608219184) (lf 10403094675)) (node (lf 132504104607917) (lf 7895918118056491204636) (lf 132504104607917) (lf 132504104607917)) (node (lf 1810525) (lf 10335182874) (lf 1810525) (lf 1810525)) (node (lf 141304358969537) (lf 8781587004781436207116) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1515673) (lf 105562445185088) (lf 1515673) (lf 1515673)) (node (lf 12416622761) (lf 1116985074618466344) (lf 12416622761) (lf 12416622761)) (node (lf 1108016365720846502) (lf 1112511165563125808) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375413) (lf 999877188910628878) (lf 3375413) (lf 3375413))) (node (node (lf 12953297049) (lf 138554572365948) (lf 12953297049) (lf 12953297049)) (node (lf 70922862567473) (lf 864793389479493690) (lf 70922862567473) (lf 70922862567473)) (node (lf 1153054011731837104) (lf 1062927586511929352) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 3309935) (lf 8191345242015231868948) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11208351879) (lf 1026927927625547800) (lf 9445669804630327558180) (lf 11208351879)) (node (lf 33538124849165) (lf 138550948364346) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704933397) (lf 806241099718197260) (lf 5704933397) (lf 5704933397)) (node (lf 141304224768221) (lf 1062930885315297292) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 99516339626131) (lf 107213927219244) (lf 1071986465498316848) (lf 99516339626131)) (node (lf 1466515) (lf 900822190524940316) (lf 1466515) (lf 1466515)) (node (lf 9298154428528259072156) (lf 1153057304628690970) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3318163) (lf 666610814874189838) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 16107765955) (lf 1286173) (lf 1286173)) (node (lf 137451504287898) (lf 810742497369554988) (lf 137451504287898) (lf 137451504287898)) (node (lf 16846282987) (lf 120952453644339) (lf 16846282987) (lf 16846282987)) (node (lf 3440961) (lf 1071986463216615438) (lf 3440961) (lf 3440961))) (node (node (lf 55528894341157) (lf 102265050841116) (lf 55528894341157) (lf 55528894341157)) (node (lf 21744091220) (lf 9371981922920320254016) (lf 21744091220) (lf 21744091220)) (node (lf 2023603) (lf 8117261021547782684680) (lf 2023603) (lf 2023603)) (node (lf 3219847) (lf 96767358402586) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 13087604776) (lf 936833390257684506) (lf 1138821)) (node (lf 8412526037914533249156) (lf 98967321215016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925315) (lf 1144040757645852768) (lf 1925315) (lf 1925315)) (node (lf 16712114389) (lf 792708305905909768) (lf 16712114389) (lf 16712114389))) (node (node (lf 1155211) (lf 109964250284060) (lf 13959299132) (lf 1155211)) (node (lf 131404458762415) (lf 139652339056726) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150809) (lf 806241099852414990) (lf 14430150809) (lf 14430150809)) (node (lf 141304358887647) (lf 9445471633052583362572) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14429659287) (lf 963877534721294388) (lf 140753327095878) (lf 14429659287)) (node (lf 974871) (lf 774706003769131038) (lf 974871) (lf 974871)) (node (lf 70925010313297) (lf 573491) (lf 70925010313297) (lf 70925010313297)) (node (lf 3326223) (lf 738668408912248846) (lf 3326223) (lf 3326223))) (node (node (lf 121506572181645) (lf 131955757768790) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570810909) (lf 1144008871808598060) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298240007368015970476) (lf 129757137494108) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3211601) (lf 9445471637450629873684) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 1138784) (lf 9445804907121590779930) (lf 872488965)) (node (lf 8486285992611741450374) (lf 11543511084) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989319) (lf 2023475) (lf 6375989319) (lf 6375989319)) (node (lf 13872528070710259515448) (lf 8191345235418162102280) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9961593097067773902854) (lf 1116979578335592478) (lf 140751448047696) (lf 9961593097067773902854)) (node (lf 1369121227842879528) (lf 16644964472) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8255168603) (lf 81368558493716) (lf 8255168603) (lf 8255168603)) (node (lf 70927023611969) (lf 990868890009960460) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 84122774184073) (lf 963877535123947578) (lf 9445804943405474496604) (lf 84122774184073)) (node (lf 1515577) (lf 1080966176425066536) (lf 1515577) (lf 1515577)) (node (lf 129757741858980) (lf 17180917811) (lf 129757741858980) (lf 129757741858980)) (node (lf 3408159) (lf 792711603769704462) (lf 3408159) (lf 3408159))) (node (node (lf 12819095695) (lf 138551552344160) (lf 12819095695) (lf 12819095695)) (node (lf 12953575611) (lf 1080966177230372916) (lf 12953575611) (lf 12953575611)) (node (lf 1144046262788341934) (lf 630578718649188360) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3162463) (lf 81368558567444) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1105927) (lf 774702708119928856) (lf 999889283538452516) (lf 1105927)) (node (lf 101716168319113) (lf 116560312827956) (lf 101716168319113) (lf 101716168319113)) (node (lf 16107839692) (lf 135798813409288) (lf 16107839692) (lf 16107839692)) (node (lf 17114816699) (lf 8190993956846249820172) (lf 17114816699) (lf 17114816699))) (node (node (lf 14161240211) (lf 1026913083346157608) (lf 999895880608301104) (lf 14161240211)) (node (lf 1080961229026328744) (lf 7084306414808068325404) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 68725987057693) (lf 806241100657721370) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224686273) (lf 8781641047976964751372) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 85231410240267290920763402) (lf 131954281373760) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526425) (lf 9371972902526925963304) (lf 12953526425) (lf 12953526425)) (node (lf 8120999977) (lf 12013060156) (lf 8120999977) (lf 8120999977)) (node (lf 3359031) (lf 8117504219226196017166) (lf 3359031) (lf 3359031))) (node (node (lf 12886196380) (lf 1144050654123114616) (lf 12886196380) (lf 12886196380)) (node (lf 11806492703664705601584) (lf 9371810782835944980538) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 958515) (lf 6493920521460625080328) (lf 958515) (lf 958515)) (node (lf 3424627) (lf 1071986463619268628) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1188972292462395396) (lf 1116999920173121560) (lf 9445723847825856102436) (lf 1188972292462395396)) (node (lf 130304007577741) (lf 126456722931776) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832804051) (lf 76973800472588) (lf 14832804051) (lf 14832804051)) (node (lf 141304224653533) (lf 6493947545257412608012) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99516071190661) (lf 131952939196460) (lf 1071977664975962172) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 1080969474154692636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332690001951) (lf 90163980427300) (lf 53332690001951) (lf 53332690001951)) (node (lf 3383707) (lf 1062930885449515022) (lf 3383707) (lf 3383707))) (node (node (lf 33537051025421) (lf 963886877818667092) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026781) (lf 900825490133614636) (lf 35738222026781) (lf 35738222026781)) (node (lf 132507057873069) (lf 135804584968262) (lf 132507057873069) (lf 132507057873069)) (node (lf 3195205) (lf 6493947549655459119124) (lf 3195205) (lf 3195205))) (node (node (lf 95119098552483) (lf 117658213859356) (lf 95119098552483) (lf 95119098552483)) (node (lf 1468229559387799623) (lf 125357748158560) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1859795) (lf 90169080578056) (lf 1859795) (lf 1859795)) (node (lf 3441021) (lf 120956614574106) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138823) (lf 13087653934) (lf 1071941381092065306) (lf 1138823)) (node (lf 6912548903) (lf 117659019165736) (lf 6912548903) (lf 6912548903)) (node (lf 1053962173263921290) (lf 1080990369707769956) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 16980549813) (lf 8781442887394336833544) (lf 16980549813) (lf 16980549813))) (node (node (lf 24740957888517) (lf 131951865454620) (lf 15972810812) (lf 24740957888517)) (node (lf 855780697969049742) (lf 16643981408) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16711852233) (lf 135799216062478) (lf 16711852233) (lf 16711852233)) (node (lf 140203773386943) (lf 114358605185036) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14429708439) (lf 1035926879670681652) (lf 8781641085360360095824) (lf 14429708439)) (node (lf 1515687) (lf 7084324435803647606824) (lf 1515687) (lf 1515687)) (node (lf 7181492323) (lf 13960110160) (lf 7181492323) (lf 7181492323)) (node (lf 3227925) (lf 1062939681542668302) (lf 3227925) (lf 3227925))) (node (node (lf 52228882915343) (lf 1144031962425442390) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714830349899919687708) (lf 1144046258291195948) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 61030076833839) (lf 1153057309192093790) (lf 61030076833839) (lf 61030076833839)) (node (lf 3342673) (lf 114359142055956) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409392645) (lf 15436636262) (lf 114360215797796) (lf 1409392645)) (node (lf 26940786647049) (lf 136350985551916) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989263) (lf 630578722608611336) (lf 6375989263) (lf 6375989263)) (node (lf 1153058410315284664) (lf 1062971566977695752) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86871016292486) (lf 1144021518340046878) (lf 140752253354076) (lf 86871016292486)) (node (lf 97318524526761) (lf 139654620758136) (lf 97318524526761) (lf 97318524526761)) (node (lf 16846135515) (lf 1112503467102568468) (lf 16846135515) (lf 16846135515)) (node (lf 70926620958785) (lf 990868890010042380) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10268876937) (lf 1135009370007896122) (lf 10268876937) (lf 10268876937)) (node (lf 8120639541) (lf 954873083440300072) (lf 8120639541) (lf 8120639541)) (node (lf 1892455) (lf 98418102419504) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 8191147080333092323342) (lf 3309861) (lf 3309861))) (node (node (lf 105014032031887) (lf 131956697292900) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325103) (lf 1080969475765305396) (lf 12819325103) (lf 12819325103)) (node (lf 132507192107185) (lf 8190984947447971807240) (lf 132507192107185) (lf 132507192107185)) (node (lf 3440993) (lf 129752304762900) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2617368583) (lf 864774700667502616) (lf 990882084149575716) (lf 2617368583)) (node (lf 792726454291169416) (lf 139650057355316) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14430150867) (lf 999897532694511624) (lf 14430150867) (lf 14430150867)) (node (lf 2072701) (lf 5682263784414951669772) (lf 2072701) (lf 2072701))) (node (node (lf 46731190509587) (lf 1135014319756378152) (lf 8191291214212866113584) (lf 46731190509587)) (node (lf 1466419) (lf 774704904257503260) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441861148) (lf 1112503467505221658) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1157564759124410560) (lf 9445732841830971326476) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 102815008792731) (lf 1144019867797536832) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622809) (lf 1135039058768003112) (lf 16711622809) (lf 16711622809)) (node (lf 1925227) (lf 120952453562419) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 9445669792535699652622) (lf 3359035) (lf 3359035))) (node (node (lf 11208532131) (lf 10201333784) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744817) (lf 8486457139288823463994) (lf 141300197744817) (lf 141300197744817)) (node (lf 2023669) (lf 8117233999950018412552) (lf 2023669) (lf 2023669)) (node (lf 3252619) (lf 6493992588950267789338) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110512261111943) (lf 1144021517937393688) (lf 1071986464693010468) (lf 110512261111943)) (node (lf 1062946280693858444) (lf 139650862661696) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832803989) (lf 1112510063635562508) (lf 14832803989) (lf 14832803989)) (node (lf 1153060609606975708) (lf 8117261023746805940236) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 7822122132367603810436) (lf 1144008872681259052) (lf 999913472794427462) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 963856088607408156) (lf 134702322458773) (lf 134702322458773)) (node (lf 105785658228184424664121374) (lf 999897534573559844) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293449) (lf 84671925010446) (lf 3293449) (lf 3293449))) (node (node (lf 51129237020685) (lf 1035944471856726100) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860085) (lf 9150449846254446313516) (lf 68723570860085) (lf 68723570860085)) (node (lf 132507057823949) (lf 140754065293382) (lf 132507057823949) (lf 132507057823949)) (node (lf 3342661) (lf 8117261028144852451348) (lf 3342661) (lf 3342661))) (node (node (lf 125906229436579) (lf 136349911810076) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027736550504854511622) (lf 1035953272043389028) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 2007157) (lf 8191093033839028895752) (lf 2007157) (lf 2007157)) (node (lf 3441023) (lf 140747824168986) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204363) (lf 13087752250) (lf 1062963871604146202) (lf 1204363)) (node (lf 11745435815) (lf 16107503656) (lf 11745435815) (lf 11745435815)) (node (lf 15906611405) (lf 1117024664419237990) (lf 15906611405) (lf 15906611405)) (node (lf 1040503) (lf 1071931485487333384) (lf 1040503) (lf 1040503))) (node (node (lf 9887652997285959254020) (lf 878297595452440606) (lf 14898937926) (lf 9887652997285959254020)) (node (lf 8781505959783715618958) (lf 16107995236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136353804878024) (lf 129754385727502) (lf 136353804878024) (lf 136353804878024)) (node (lf 9445881518900173848766) (lf 130851279847436) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 13745439023113) (lf 1135014320561684532) (lf 1071986467645800528) (lf 13745439023113)) (node (lf 1466535) (lf 9297933724652820332584) (lf 1466535) (lf 1466535)) (node (lf 8634112179769926238370) (lf 14765416540) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424537) (lf 9529950222) (lf 3424537) (lf 3424537))) (node (node (lf 10551960982613777399830) (lf 126453166162016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 7084387489496965791790) (lf 4362592303) (lf 4362592303)) (node (lf 140203907735787) (lf 1153052358504087662) (lf 140203907735787) (lf 140203907735787)) (node (lf 3408215) (lf 130851816718356) (lf 3408215) (lf 3408215)))) (node (node (node (lf 172037) (lf 16644137080) (lf 130852890460196) (lf 172037)) (node (lf 3825606697) (lf 11677728814) (lf 3825606697) (lf 3825606697)) (node (lf 184724396580942) (lf 806225706286743560) (lf 184724396580942) (lf 184724396580942)) (node (lf 8523833403) (lf 9445804897225986129928) (lf 8523833403) (lf 8523833403))) (node (node (lf 1204243) (lf 878300894658461736) (lf 15973843054) (lf 1204243)) (node (lf 132503030849705) (lf 1035911484024815640) (lf 132503030849705) (lf 132503030849705)) (node (lf 14967070875) (lf 1071938083161489428) (lf 14967070875) (lf 14967070875)) (node (lf 141304359002361) (lf 1152998479011299340) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10268876937) (lf 954868683447631936) (lf 10268876937) (lf 10268876937)) (node (lf 3825541145) (lf 131954818482216) (lf 3825541145) (lf 3825541145)) (node (lf 135255904018658) (lf 990888681219186736) (lf 135255904018658) (lf 135255904018658)) (node (lf 3178801) (lf 990869989521588238) (lf 3178801) (lf 3178801))) (node (node (lf 8191210140077751713934) (lf 1144039659006836836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 1135006070466150452) (lf 17114325167) (lf 17114325167)) (node (lf 141303419347153) (lf 78074452492296) (lf 141303419347153) (lf 141303419347153)) (node (lf 3309929) (lf 8191291198819703324692) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9597689991) (lf 963877532842246168) (lf 8117504231320823922724) (lf 9597689991)) (node (lf 1417261) (lf 125356808634426) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 1112470481216372748) (lf 14698569875) (lf 14698569875)) (node (lf 14020102025499227619420) (lf 666609715362562060) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 83417800140907063963435012) (lf 878304193461829676) (lf 1062970470150406192) (lf 83417800140907063963435012)) (node (lf 417811) (lf 6862999529118679597084) (lf 417811) (lf 417811)) (node (lf 1135028616763703500) (lf 135805524983834) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3162371) (lf 6051198666989325418510) (lf 3162371) (lf 3162371))) (node (node (lf 8043492070650799079562) (lf 13423370336) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 94905178124558541550665754) (lf 9372080988917983051816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040960235) (lf 114354578571315) (lf 16040960235) (lf 16040960235)) (node (lf 3309885) (lf 9445723835731228196878) (lf 3309885) (lf 3309885))) (node (node (lf 55528088969251) (lf 86871887822876) (lf 55528088969251) (lf 55528088969251)) (node (lf 17248559281) (lf 1117002671636545600) (lf 17248559281) (lf 17248559281)) (node (lf 2007219) (lf 6051225685288554807304) (lf 2007219) (lf 2007219)) (node (lf 3449251) (lf 8117306067439661121562) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900803497552822404) (lf 878296495806578716) (lf 11811733552) (lf 900803497552822404)) (node (lf 1433647) (lf 1966280) (lf 1433647) (lf 1433647)) (node (lf 52232641470535) (lf 135805524869132) (lf 52232641470535) (lf 52232641470535)) (node (lf 2089087) (lf 6493992581253686394892) (lf 2089087) (lf 2089087))) (node (node (lf 7822230220957885309060) (lf 963865987097739310) (lf 999920069864292422) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 1144000075715575836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139652943790294) (lf 1153019921904435236) (lf 139652943790294) (lf 139652943790294)) (node (lf 3244301) (lf 7674539167076483022862) (lf 3244301) (lf 3244301))) (node (node (lf 10537361549) (lf 1135023667417153620) (lf 10537361549) (lf 10537361549)) (node (lf 35738221977645) (lf 1035937877001551916) (lf 35738221977645) (lf 35738221977645)) (node (lf 132507057627309) (lf 1112511167710609488) (lf 132507057627309) (lf 132507057627309)) (node (lf 3260743) (lf 6493992585651732906004) (lf 3260743) (lf 3260743))) (node (node (lf 99517145063557) (lf 117658348077086) (lf 99517145063557) (lf 99517145063557)) (node (lf 876623) (lf 1144039663100477540) (lf 876623) (lf 876623)) (node (lf 8389566565) (lf 9127297032) (lf 8389566565) (lf 8389566565)) (node (lf 3309953) (lf 8191147086930162090010) (lf 3309953) (lf 3309953)))))))
set_option maxRecDepth 524288 in
private def p31331 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37410b91a1124d1d3e4ac86431301085e35a833305b2182406e81250e961c6c32186ef138624dc3a7821712592436011801f0826118420a809300420da42fa851f0d6a01a4486893712b20e7430480dd0dd5243620586750aea22ce22783fa90b7008c00f841308c21054010919b10c246e442d4799865e11f4011801f0826209424b846106ae18cc1a88313101a0ccc3128415004222cc48687992336218442dc6af10da21d432185f50a3e15d433a4799862a0c4c19982d90c46024c081879912e2216c4ac86af0252260438d86430dde0da43a78929125b0e74188479982060b64311809308a6182406e81270e361c7437786e90f3a1d243cc914305de11b41b5850b232224c2486c623127e251c42b84530c12037408181270e361c7437786e90f3a1e648a1850b08d922ce412849706ae0d4418c8317062a0c4c406833305d20b6419786250126008400788fb041e150c2f48369116624fc42b894b0c12037408181e5024e0bc4480c8a70e3922ce00f800f05d203ec199847d0826024c04891b90206240445984ff037e243435789810c1203743a5490d882611f427f8971133626c445580dd03ca13cc7c4490186660b640948979136e1c7430480dd03ca1ba43a482f091ff0c5c18a869b0bd2150247dc5190a8522ce2d08544914f1fb43a4485d8c9e1a7242dc217042a25dc47d91b712f11bae19982d9047a08d48ac82f08a6b1bbc3a78310865f189437586370a6a0c34185834b06ae0d441978315101a216c24b849112de24344a1885d1306182406e892d0d6a1abc1b58993131e265c17786430e921a6c37485a50eca23fa42dc6250dd618dc29a890112ba189431b835709420d4418c83151166189431b8351127a189431b83150d5e229c1ab885a914f04044b686430d3a13f445348b3812602448cd810112c2255445986af037e13f44e949618d6a24f24acc97d0d6a24fa482c91d0d6a2422375c6110dd60084308800f0c1a083c307860b101a104c205801f120a124424a84df01f625744ac898703ca25824c3c85b01ba3e1c265896890e321d4353887092b7008400b869b0d3a16942d08485234d2416306860b0bb2189440689871326260c35a86a71286263c4cb83b50a961a6c2d0898a8a6b14d424b8901891a256a47fc90511fd14d6480853512de12444ac490585520f22480c34b0dd72434248890a8a6b0d4430485350c4246ec06e86eb09222092375c2d9065e250c375892c8b471d24374871d024914d61a88317062a203404889051202250c4968535042a23fc15085a3131d24061a88491120224f28dec5310a5a15e41044901901a241418b8625120225962f48542924f1ad4357874b0c92274a482c92712c9240618a831301260da4406892723760374304832f062e0244482874b126214d44d282151202168c150474b85b21abc49c86eb824a0dac39082ef0dd61d2a482c3150626024c1b48625101a1a6c2d085a71266241410a8534a3770d5c1a883150c4a215c43491b990c2466c357886d10ea190c2d0869a924f085c8dc8535124e24b618a8313012624b41b4864f0c92265c354899292cb262c2488964924f0c5418980930922257449386af06d2193c4b651b986a2250c248893c8a6b182416c83570c660d44197839d06d60c443a786ef0e8e0bbc17680dd03ba07840f2884f10ca466c2c18534a2af049418891570e3546de11585a30a8946d63058636a3670ed432191b1a3521a7245ac093113622d447b8939235f05341bc8fe8a35b17b419651ab803e005c24281ad023546a620981c50a01469e117832ca34b1bac39051a389fa06fa8d0c2e30c4e193c2fa48e991d2078c0f0891491d323a40f288daa33f252c0f188e0a33b0b8417d42ff85c20bfa8cdc86110e21ad442b51998c7a0d7616d835ca32f1fd43ce429d8c861a6a14dc29b06460a728cac13b0316074a595c1d7045d1c663e28718964b12e40af42f985c20be233ec67d0bb219e2567cacf164a0dd4595519385c619241b3519185c60d823b1c6150cf50f461cf83d10622455c3b14c278c52089c28d85408a5f14bc2ed853496672cd459886ab1665309618a832304b12fa65f48c250d52309a8c7c35304b546360259146a3170624047804901451efe3ba85530dcf1b9c3df5189811e09c4211804b01491dc63eb8770a30f0d3412d918586460f820c7c4210092063c0514951939e26a43578950a3070d341a981d0a30309ac052425d8446151212bc257062e09728bfc091017123b6476854d117145f601c826322f7026c15791798dfa1f9c3a05147811e451a8bbc09b0dcb1bfc372877107d545d638091738f8a1eaa8b8c033047a01ba8b7c55f082d45b609b80f4a2d7170c22751698eea1cde3d98736a2cf12ec2fa51658b6a157c2c65163850e02c28b0c4bf082d026e044809aa2bf010411b915d80a601ba058c08b0161456e24085d50f3e1fb43e647798fca1de28acc3110e8e455e3fa874ea2ab0934040515380b202c28a8c41b0b6a11328a7c7e50e0d4536099832ca2971f9439251498e4e1f9c3845147883a02928a2c40908951ee63dd87b8a287114c24051418c52088c196513f8c9e0d9289ec3a107a1151e1158546983f307c2a58b54a277088c2a051398912043c253513786620b640f3837f05d90f2e198836b079544d60f781fb0055) (ReplayFast.packedGroup 6 0x1ac435589d290c3024416088609137008400b85a10b4a08ba43dc9a50d62271a43ac8950d56226a432c25f0126023c010800f0b4620bc35886ab10ca21d446a88c111b219f4321886d0aea19dc0c8820d119e185c43d88bd06f2079c463487584be20bc35886ab10ca168c43a893712720ed446e487584be20bc35886ab10ca21d446d83b511ba210a463c093011e231a46ec6270cfa190c2ba869b0b4215342a789b491b7097c049808f0042003c44d89d306f219f42ba820d137e078c463d04d1fb205c47404875908e023c0498191108621b600f800f0c8619dc30a861701f5219620a840b1396271c33e86430b1a215e3098676909f0f841d988ab029a3fa2197c4130816213c270818b065d213641786ab108d1ba635589cb058e23da197c2170c5a213c251840b0826137c374832f1022023c46d82790ce2242c48b432f910621344d8832f03a121360478021001e1adc3e588e10c2e184c338820f04f51ba610b884f0dd21aac41746e98816104c26f86e9105d20a68d287e08dd3024c8c9825f0042003c35b884d0bb2190c46c887512ae24e448582090dd224841b98828909b024c8c9825f0042003c4748671109a253c2ba820d10ae0c061708300909b024c8c9825f0042003c4858209109a219446088bd11a6231c1b9857501ba237446748659216024c8c986e9105220641b9881c90533e0441480dd10312136426886d0aea2192474c093232619d430b861311d22134432c54f10c923a612f8021001e082441988c1117a231c467837301ba23760f38f809067153c419485784be00840078209127e231442b89251212467c06e83731f01213e10b847708ea213a441c6ab0d5a251a430c5a50535213e010800f109e097c46e890b0412168c43086b10d5623a446a88bd11a6236426e88830c8621ec33a88f50aea079c46748e984be008400782090e921ba444190328b47024c17185a29107024c26e9193110a220c1bc89068dd3097c0f086e911d123d6049808f1f023f640b48e8090c3097c010800f0412232c4308931122207841b98f810e92036426e889491bb024c43484dd2326073447a894711ba1ab44d289b10c4e190c1e086750b6e1a6a47ac6ab0d6e255c462894f0c8619d42ba854f12952376049808f1196251c44a893105560db47d18ff902d23a8a427c82f0826102c35886ab0f96242c47a816709ca213c40888db858e20ea427c09323260084007890d0c8619d448b88b9109e237447788db041203641ba857511d23e0248bc08f0042003c1398583041d243604789cb122a23da47ac90d11e9242e170834505f91f2e48587ca91eb023c47a84dd112e21f448ac57d04f123d60478021001e23d44e3827304f215e4107490d921a137447a82c7138d243644b82c710f9242e35586b712ae23844a786430afa19d2442c38b06e62212482c8cb0d622352438c8a70fb521a63e589ad0d66251a3e5c6b10d6e25523a4c54d0a9e1f2c358899b134a1d244cf47cb938e26f43a489c28f33007c007847701f91d2628c87488e9f189c8d947498042003c8de432f87820cba3a3cf7102e23ec238fc6170ced1bbe37687688dd71f7c38f45a3875e0d82197c0930122045c8d14217907e085c174832f092e242a197c2e9042e0cbc312880d1222168c306863706a2242448286af0dd3246449085750c8619d22d1c2e9122211f4011801f082611843128415004224542d1863706260c541a88909120a1abc48c89210c8617d434d85a10a3d168e31285d90c16241448e86a7123224841da869b0b42152c48b43698c4a183447d83170c6d0ba63128611069618da10bc02105d2003c31282170c6e1834107860f0c1617dc2ec880d065e0da42d186e912fa25d4353897913020ed434d85a10a9625da374c80d065e189410b86370bee1834305860f00420ba4007820f0b460da42ef85d908fa005c37489bd0d4e26dc4df83b50d361a742d085a5235208bc8d5832c8dd3102c20984df08fa1894374849d12d21a9c4b683b523611ba60f2833305d2007c00780fb0dd221c41da869b10da152c2d088688dd30b64311810301ba0bc47c387470a161bbc3a745a38816104c26f800f06660ba416c8623003e25c44cd89ad08a607944ae849d01f6218406e82f11f0e1d1c32c85230e950da619982d906d2168c4b8899b135a07941c182ed0e921ba438e895d093a466c081863381ba04922d1c36906661ad44ac89bd03ca168c8cd849d12d1168e16c810301ba168c17843698816104c26f800f05d2007c49f8947129625540f284cb127a127407d919b01ba3e1a10bc80d06660ba419786230c4a007c0078313062a0d443198357104a125c07d8799042e24fc4a388570c1203740818369124a1bac4ab87cb0c861a74275914311ff1e74377885b8e3604923e5c93f128e104c20584df12aa132c7cc46eb8c460e9c375436981260da4324864f12aa1a9c4ab421788fa008c00f841308c20c54189862310b6040c10b89710c12037447f85e90f9624c432491a1135a1aa44d847cb8c12188c3e548ff81260da449887cb873a1baa3a5c6ef0f96175210bc103062e0c5418983330c4611f404986af042e25941b4874b12f226042d088fe8e97040c311860901ba04943a5871b0d3a1bbc275874f8f3a450a10bc6af0046007c2098461066624342f4874f0c12)) (q (ReplayFast.packedGroup 6 0x248617382e5005524761208a14923700bc120917a923318c42fa47458f661d1248bc1b10a01231601d88c49223007c0088423015124360d581af0659242620885008b3f167c20b485d8c4e0eec42e469d8c4e1a72483c35504b5241617080eb06920bf21b0c2e306c123ee2dc844e91ef01b4383c7070fca1bc247ac13b03a523c618c8315037d23be434883e8f171e2c20148478ede1e3a419c03b103b026c40cc43f10131c143b0879686c30ee41b045a39086168c845882f0e421a9c1a8884710030ed41f047f38dfe01bc3eec7d70de91c8641f86b1105d168e2d184150816023c421881d0fba070c404880106ee0dec40c881104e609e410285890da220fc39087f290032024209809301223fe47978721032e20fc86386c70a051f7641788430826102c2728805099e0df486247218bf2187441785a3103a1a8c049808f0122053440281c7100204041a1862f0fba1f843ef87bb0f6e1c8409280d30322131c28881971e391fce4218093011e3fe41bb837b1032204413981f9040a20cc40646e98dd21fca07ec6a301f923b625284a10d8a2396307887a86bf0b6c0a6835e91b70b6c1af48d98fea1fca46ac4b1032e0542469c0c102a1233e45a809a8edf1f9c3b748cb82a2231e8a586fa918b22f404c48c188ee138245ec3e9116b1c143b08776915f1df43eb870a91571ebc3f2878c8ed31da43b587f0913704fc03f42ef81ba0bba3abc7f50ead1d961de82968447088c2a143c98eca0f2244cc01f001e04ec07b48958762087c15e82969113051403f48858c4a46d2441c40b10c30fe4225484d828a07323a7c3f904b518de23785f485f70efc2d2821f054103f607e82e910c2079431b886101fa079417083470c2e0bec0fc82fd0126464c209874f05920f8409d8325064e0ecc281884d01e6062c44188758bd619da426c4130a06024c45a8885109a21d435588e5235e22aa442c9350d5624c2426c09311e226a4457889906f22132441c489094521860f280fd05c20d1c30b82fb040207e417e84150826102c2c6867d08ee20860c584e081fb079407e87cb8c4a0d548da41e7877e16aa07ec1e501fa20841a68021001e271444183b507c20b0c0f387cb042120864d289c50d6e253a0f3c0fd0126464c0f387cb83ca10544d289c50d6e220c4a786270c860d341da869b07c20af43e585aa83cf246449989b711de079c1b990328f3b0c8c18a825a8f33023c48a40fd81fa079431bc375107e20bc35b882086eb0d341da82c907c103f631b81e50042003c3a7834d05920f8419180fd038e129c8c3825507f217342ba857d042103f63a780932326104c205801f001e138407e83750f3a19f23a7c74f12a118de0f28021001e18543cc84dd0cee19f42f086430c6e21843a7834d110615d42be82c904220f8419182549107269435589ca8c6f18dc0f248618126464c2098021001e26a449a891b139e25440e189c5115e140c2ba857d09e226e4478821103ce0dcc82747998c2a024c8c981e50f32218441f86270c6d21860f2886112a221ee312863786aa18da430c1e5069a0dd4427c6250c6d0dd61a68413012626a449a891b1132273c1ba89c505920f841d988af0a062136278814d20111e6600f800f0f3204ec07a47998c2a1e640f2884d0cee19f4321879c909b079430a8799069a024c8c988610c8619a443a884d10f624c41ba89a50592213a43dc34d011e1aac4e582c907c209e41d988b490c318543cc81e50cea21843cec8750f3a213648886ab12411e7604991930042003c42686ab139624e416485750afa0dd448682110f3a26fa426c09323260084007893106ea2132430c1e5069a10542058627076a1a6c1f082bd0b6e0b0c2d5858d0f97088c47d47998e9e190c33b87990f96244435b89088f971d3c32186750126464c010800f0f9624c444a894706d621364d285750afa08444cd879d11c91f2e04991930042003c35b87cb129e222412f88850aea252c108879d83ce23d23a4c0f109c1085e374879c83cb1d2410b81e50e9e190c42688cb134a189c2a6854f133e23644cd484d842e1adc0f287490e9e253c32188c48e9f220c46d41e583ca1d2410b874f092620923a7c74f10991d360bc8e768e93079410b8869120a21ec460834f0c4e0ed409a81c50e9a218419682e10e91218610b887b118221a41da88610c4e008400b822f11361a6c2f4853e8e9b189c20985d90bbe1a744ad85008cf30eec33c46ed8dda1d32177c2d905dd20a631386430d31049e414812691730b841a2861705f9219631488fa8dd31fd43ec467981260b8c89f432f868a0f820f2c82f10ca0cbc10b86b10d5619e445c81e50dd2243445e48b991aa22e4469886d8afa19f20f2c2170d62210c33c8865065e024c0478021001e190c46788ef0b4619f44368677032224cc2c18617112e083c4db891906ea079446348cf8cf20ed431386430d361684432832f119e085a474c6150ced233e33e857d11d919e610b86b70d562194197886911c2253c4ab857d0c8619e2432c21710ca220c46788db92ae1adc4d848cf842e219446d88cb119e26923b3c76711bb1f7c3ee48db842e21a432186b7129e231646286270a9a153c4a6894b11b3168428c854106461a6a432c32f10ca085a467c6270a9a153c4cf899b0b42146429f48c1917a26c435289ac917b) (ReplayFast.packedGroup 6 0xcb4903c111022a00aa902d14f015d480e0608150a403069c8ffc7eb02c547f600c807e9267104449951fba3a60faa8fcc145010947de13f80bca3eb470403e51f387be073a8f8c05122c547be1ef81c8a3db0f7c0e851eb82fa46da1fbc53708fa0fda8f4c28d06c5479e0bb8037013d47960be898aa3c712fc49951e188d60fb28eac04d23a9477e25691dd818205528edc53b07e547663e38780a397011c126807c86bb1d6c1ae51b7818e057a8c0c3d52395450e0178098a2730a448bf50fb89621f52863c051015d3cbe8e5807c825b04b409c832c935b0a444da49a980a202c24c5c0c701ed258604d80010161235628188cb8c9e0eec1b148c5850e454a3ffc1970fa2001c05747f58492094419647ed87b63cba3f5c2e321f51f9e2f090c68fcb022446247df807645da3ebc62b22711f5601b88ca8fa7109c22047d1811a23523e7c08f2301120631184808f9b188c8a1462f8c3a18ba344c61f0d111a1630f86848d0f187c343414f811a053a0aac08d02a9054e04681528f9315246024151811a0542059c08b01650bb616c82ec85e30b6417840ad811602b205ac08b016902be04580ae87970e741e540998112026204ec0890139027e044809e8f8705f44b047bb85c6262a3c2c9ad0ed7109c4d4475b8ed61d6a391c76b0e451d863ef87848e571d84395470f8ec21c3a39ac7e70e69002e3f3800a8f471eec3d1479b8f761e6a0eac7c903a91cf63e4873c8f831fb43e640c38fda030a3d9c7ed0fd51b863fa86e08e5b1fd439647af8f661ffa3afc7b30ebd1b8e3eb86e28efb1f5c3be47338fca1cca36fc7e50dbd1e263f287ae8bab1f542ea47878fa617523c2c7cf0ba91d4e3e885d48abb1f0c2ae47518f821572201c78908051cd63c384028e671e1420143118ea60c42388c7510621075639a81d48dc31ccc0ea40c38e22030a005c6e100151b8e371800a8dbf1b7c00551ab82fe028c203815ea2a710cc0459152844718a4111429d8c4e0a7289dc629236d44de09a91aa86eb1b241ba4b2581262c9212ec62904b90586049816082bb024c0ae41638126058a0b2c09302c902f604880bc8d33189c34c436785c60d9a350c6270d411a6e313869a82bf024c0af446187c61182053c08f014d02a604780a88143023c050469f8c4e1a7a068c2e701a10bf617082fc8a8718a42a145478c52151a29fc6290a7d181e3039136927b18a489d45418c5215022a2c6290a89147e1f2851e83b70b940ed40b7812202da052c08f0149028e04780a2891318ac24445e78bce24f28ebc6cb0f95079635181e4831f023c0c747c588c613823d8c7c50f61232e04481690182232c04f51d5865a04e417980f4a3a71dbc37951b5896e46d24b0c09112c14746144832c8f8f1ecc3e351cf8966245a8e6c2910b5546f609b91bca3970f6c8e051c9809a08328e3c08b0de61c2403680af023a47160c981caa38301848e051c387aa0a3c16951c180c60cb28ded1bd01ed255e047842112ad46fe2598500a37b006403e51bb811e10840c680430145021e01d80868df31d8437c408788821e3c37e8098810b02140068086a3731064227421380a624d2105c2130026082a05cc09100ce0a4c05c51b5896a17d24d6c9ad085e10c488d475586221dac3aa498f8db2263c36d47278fce1c9a8d9c02501f546c61208070a35f1bcc37ec7e70df946a61f18416a34f00bc73b51a3a34605cc0bc8edca3473bac0b58f008f571eac3e28772a33f12cc270519b869a074a4b0c1a512c145f6326869ca2f300bc120809b22f20ad249cc02f12712d6e5ad8b490d562d7a7d8c3bf053126fe4db840711f5252e07d8190817702440d880bb083212cc4df844f0a06252c82783bf1f6145ee02f804500f944fe34882950b5943ee4c584e486cb0b8c1dc8364a18f17a42b385430b61431620e844ea0ef29dc53686ab14e5413e05d85a50a0541361718364a013099474e4ff9848200d48ae4fb18d820a727d1c24105593e1e0a281d09ee304ec0e54f2f828e0742751d0a1084e42aa73bc24122b91f363e685d493a7006c10649cf803608224e5c01d082d271e26a87158f4e1e3a039c7e70e2901c6039800100e11d0e13f891a8deb0ad437a87d70e8525d60288974938b038c38bc7d70e2d1c9639287e50ed91e863ef87a09387087c14c49bf883212cc26f84b30362140424589a486c70b8c1b149bd896613924dcc5670aca17d24dbc1b1126526d604880ba9363083c179832c935b26a487d843521ed26a621584292211269620c844a933f047407b499b8d2e140a4cbc41910c1264e34785ac931f182c33d498b8c920d8a4c3c3e50be9260e28584d693030d341f048d385e603ea200c92703a10ff620083fd11a51d763e2875c92fb099475d47058ec21c124bcc03507d125de02f917e8f4f1f9c3d34975848201ba4b8c09112b2003405b496f8966140a4b6c6150ce9256e047895a92d3090415a4965812625860638b2492bb02444adc05f016d2566210809112af06340514955805e026a4a8c445056a25363a28794929718ac3138506928f101c4a1c62b0c4e13fa49fc52720ed24f618f85f10a811efe3df83ea9273026437d86fd0fca1f9c39286f302a2001c0374937881602da49ac02f00dd24ce347850292630a5c2d8492d847245f2493c3d907ba0cb2492c4050816))) (q (q (ReplayFast.packedGroup 6 0x30129d1c011001a046a7b0c42f1ec14e8637d809aa73f0144902d2050df54e760c98500a7371bf49b15399832607429cbc04300fd4e560bb936722ea13529c9c78f27231dbc91c538f895610a439a538d87be05140e9538b8dfe1dc41f4938988c6138a274c05907e5138e271840709d14e1e1de8298a70b1074051410b822a042c03f538380fe020410f914ca703010c969537f8d0213da9bec01101454dee0c08b24a6f301641f85377897e06a42805375a3be038c1bb84d8a41b12b490653738f5613629b8c72b0f594dbe0d981d0827304e41ed81d2a6db0fa4967c7ab09a948fe09b804507aa0f6c93e91c1018a48fa0dac1b5259d4dae0d280b6a6d306944ae5201a402057a9b3c03702ee02629b2c84707d14d8e0b8936180760262969c42325a5164e17482088b17162c2048592a6bf087c12a47bd8e461ef29aec4bf02c108960158921044a0cb29adc101025119163228647082d1a1e1d58686a6b3003400d8210a6af0a549aac1af13694d4e210818d09c1300e1d7904c85df180419d838305dd2fee30b890497ef055c1b24b3d97ee2d0459e854916752fde5fd854f0a9a2fda5fdcc030a962fea9a8c429087a22ac27a534f87421d9e359833d0c5e1d9c1e6534d885a110498d80b0a697157c2c753498c861a724c1c4ab13051e2e045819709621e2c05753478966105a9a2c5b70b554d0e2158440a6834c6c8a945538a76154a99fc053267b4cf48ed45538aa61b9c3c0533da6161f4a99dc3c10d414ce6287843c88c3118493f532982fe4ca23e7c04b0f9d242648484ff07821a6a96ad2d5236d4cde0d881d0a66b10442c65333830212e4270533188221382997c46f08ea4a02996d315087d4cae0c6929e826b051c09a832ca65306a40e55327a40a1bc2992c17d035246da93fc5930b1a191493f5279897e49e2991c6e30dfd4c860d880b6a63f06a40e7531d87be0b5298bc42d262e10fa98dc70f0f2d4c66399878ca62f1e348a790c6a62b1be43cb40c381861c42989c68f0a094be697c83f2a6230f7c0e9530f8cde137a986c43d26171df43c853098abe16dc14880b924ca1632983c80901314bf689c806725f94c163e993039012026a980c4ad0e6926b60d889aca5ff06c428152fd935a0a4448683db04960b2a97dc03701354be62a5915c8e7f453c39f52f78ede0fa297ac55f0b591e2e387878aa5cb186497241e987d61dd43bb87370df207a4004806ea5e7195c2c852f18c9241328bdc13f22f54bbe8b481e8a5db08c416752eb8df201ba0ddc1bb016d4ba628c85f4a5cf016421980ae933f00d41f4806d08c6267a972c205233902ce14380b2a557058c955815ea2c710e48b152e38842061c05152e1850e4b7e8a992dd8e161df48ed52db86520a6296cc7890f49193e23183e88777193c1dd869aa5af474c91c52d58772058a91cc03f24714b4e13780a4a5a31bc43bc91da8e531df439452cf80be47443fa813d22f54b3621a8732a3a302dc8e8917ea5970d2417e52c98dca027a963c13f258b017c8e551d1877a47428aac04700be4552961c185018e058a960c41702c619441b152bf8966137a95ec6f30dfa450a95dc1f700554ae6258815091a70504469479b80ca019c19647878f361e1a95bc01b041d4ad60c980ae931704fc4c552b3830a262a1fec3fd015d4ac6063804508ee04fc07b52af89061182956c55f22c3024c8b052ab87721eea954c23d22b94a9e028806ca54b1b9404c52a38086028a950c42304e2012c054529f884609bc053529d916a478294dc0990e321c0238bc7170e514a66131809aa52f065c3ea5283a506454a94ac01b24e94a4e21b819701654a4607a861b01ed4a3e0d8895ca51b02e4945c90d12b94a26218853b07dd4a1e0a291caa50b00ec13191778a4e45da941c7090dfa026a940c56324ff15842fa5269883e49a293ec0f501ee186c8ce527b8c320c0293cc1a902bd49de06081690fa149d6104820d0a560bf2939c3f324e309fc29b85aaa4df006c03e526da36a17d42b18416a4d714841f552698b1a164433785caa4cf10c490a526590ca16aa931c43713514986118806ea4bf152c1f95241886e490292ec2571429496e012820ca393472417e40ff87e622bc8a940f981fe004407c525992aa46bc49a5257828e074a92ac25f0135494e017823d242e474c49a5249883e14ac2949248a4a319a42fa524f898217d28d4c6710cd246d48d485f4a49b06948f5524b809a083401280f6a49346d427284e10cd218da923c3b70f75491692291a6a40705a490152278abe09b4913515f84c6457c922d1af12a9490e0bb846b0fc949060cb80ae8ea31d843a851f7832647da91fc7f500f948f620f923b8cde162291cc46b07d13cbe1368f2ea46f1bf404e523589b612cc25b86a10db148ce1e281d0a4631b7436d86430d4148be1dd864f0d411c763e0871ca45b1afc33b51db8862476a915c0b700ca0cb2914c55f244f16dc2c651f1887247c2912c5210b19488e120806f23a60fa2910c04700be093490fc14500f9470e25681549e5f011c2db824d059e470c16a828b1e5e45360a1914ca43b1c1404c521b87e248641f452158a4e485290cc7790ed9485e29383eaa42b0fac29d876d0ef20fca909c77b0dfa0262908c04b04d60282907c68f09fd4836060816d02a1482e3298364a413) (ReplayFast.packedGroup 6 0x155c2d585b10b6a16e433f86b91b3931060bd8d4c933f05c49b188c72385262e620899f02f605c40bb81670076022c16f82dd1a2a312ca1c8463099a4ffc3c7800b00b232bc66980451315312e04582df05ba1db436f80591a99267e0bd817102ee059c01d808b05be0b7462586df0df61bc43b6878d013650e41f584cd27fe32c466a8c51018e267c037804d03c633d2625c0511895310604594c326464d84a5f80510df61bf46288c3d22961e3ca2091c318aa4c9462054c3a9861f949b094bf08c61bec8a591c319a632bca62c045026e47928e1c2df05b6470aa61c08b00b24c8e16f82dd00764c8c9b041e783ce16a2a48c047292153060d383d5039d52fe01d82df05b24d9c23594bea53b00ec94e9366a97f05dc4e2c9c50dfd1f16a1c87c526c14a6e16f82d9006e4a6a9f3c05327cd52f621592172977211c21e444d8836170c2265387826e472a970c05925c1479e4ae938712ed22d645a91e69113017c44447bf8a761efaa5cc045237952de29d8aa6a2d7106c8b554b580a2471aa59c41f09c152c6072802aa95f118c9dc54ad882e261e1f18986a957152ca1852f389ae155c97954a984e21642a53d2730de14bb613f92eca3d3130c4da91e9293d4c9625f93248f27135421491730f25482e11e803328b1056e0ad920a80e3036403852efa5de0faaa52d2390249528e21b80aea5d74bac3bb52cd89564b32a50c05f22714e0e02f895d270625da054c4230151527e063815ca93b1214280549b8c7a198aa4cc4ef025503c630d80f12595525e1a193f28ed3237431743cd867a17e41b8863d079a1da43305495868a524e30b919ca84f17f4a135491849a0832a47c3bf0d3d523631d8688a9170edc2d6539fa73e450a3b3c5f90ecd51262569449118e0272a44c4e70a42118c1f654878c7e1a2295ec02f00a24af403753eb8b6e4faa17fc3470c32080417f54858a424a92a41c34b05f952061a58611233949ce21992728ebb027c1cc875d0e0151fe2de91b8a8fb104c20584e0a5374a6c06f547b906220bc015480186a21b1c40051ab834a05fc8d580a3003224da9c1c3bd2705226e022889aa8f31a4c0d98502a8ef183443d54758fa64de43c65473878e197435d5341a6821f4aa38c2af06720ac294cc03925315156216805104825152a37d1f1050e1cfa9fdc43727f51cfe39f82aea8db17d44dc83e5268d51ae20e918aa8d3019c14c545780a6515c3e954678d9e074aa32c1b112e1518e1a482f8a8c301648ed47158e2a135aa0dc9a9042a0144057802f00da04041d4941aa6334c6421e545f8d022a125efc6af17bd274e00689d2a55300cc954545d8a3214faa2dc11d03a1516621680510882515e98a806ea8ab110498a8934a8a7010c8a352d180a64b448ae54518842061c951544f87261ad41cc544d8196068c0af544b848e075c104544982e20542a23c24d05a9511629585290be9154631682e90aaa154411885210415510e40c9366a88314242148442a66b101c99a5339885648e44239338a87f0b6c1d28754a5f300d43c7878d0f221dbc3bc87dd25f20faa9bcc43326f150f62af841f268e45f420b527380b2453c3bc9273016150ee20e87cea87300ec1f453798ef2453c02c9379015e4e7623e939c889310642245437851a0a2409a890d03a150d60289252a867107c208856d09cd50c602983f28f8b059c3e2542f87d21eac269542d816e07440328067124d50ae09a81d0a43b456417747ad89ae48743d6542989664c3e20f930e8c670cd4319412b820a1f32091c12b060a048aa13c3370c5d509620e92a2a65b00bc9964809806e026440487d2a8470ca412d54218ffe1beaa0fc051085a1bec37f914f0fba507605880af00de4f9c08083a9042a506e19f9156a83305bc9b0541782de1ffa996c051085a4cb40365415a636110aa09c527254946ce02691b3042111b6229846c8f271e4c21f52558dfa4952a08c81901313d862198f60a81f27dc4f9854f13c1503600692b690e321c4178540b8dfe1dc4a04c041242d501e02680fb280b0094107540386da292aa00c43326f14ffe216843ea7fb03043e853fb832e431a9fcc17501314fde133809ea7eb152453e40a78842063405353f38bf618ba9f8c3c10d3d4fbe2938f16a7db294c538836b14c54fae136934aa64f0144993806ea19309948434eb1a10e432475853e99c3a05bc6f44b6d96c63a745b5c26720792d8e5b18b7916d20dac5b64b6396c62dac1bb8b6496c70dc41c18b62821b47ec9f34109821a042401553e7806a01b29f2c03b01354f8e21680b0a7c310b447bc05111ee02c23ffd14b229e10dc3ff53df8dfa4f763c7844083db08e417581eca7b716cc9a54c0397ee300c0e853d9a2d207b29ebc05100b236c2952c03b25494f56089802aa7a7104431486270b6143269e890c904ce41229e8c26504c64142758ceb104c23a2a056c05101591bb637685d4a79f13b43e653cd91b21ed21e8c2a9042a0f429e5c059086602d29e4c26527714f1e2168440a78b00fc1f453c3888200fc9b253c1848208e46fc53bf8822101c2d98588a77b1bb43f853bb8eae1fa29dcc03b119e0fa29dbc411276b18a431385a8a76701640288e0ea763014403753af809a03d2911c03524454eb60ba87e4a75705ac84753a9a2921f429d3d1c101054e9659f8bf90a9e)) (q (ReplayFast.packedGroup 6 0x1c0c3af814f0c9e107c16d82d90e8646e405b857d0b7e4ee423184e309be059c254815b02aa2974668944f19c5053e463811504be00ec04d87030ebe193c0a78d090cde195c16d82d90eba0e641ca8175078e1f0c660414f822a097c01d809b05be1bec8a587030ebe193c20f84c7072e0c2c2e983090b9e0b6c16c8c8b1a120e641c983c70cbe1fa43968c51198e05540a784b10341322e01d811504be026c3278c5382ce4e2a622c50d087d231e08a8d010076022416e82df04be026c37d86df009e44e468a811504be00ec04d86fd0f1e4d0c694464f822a097c16f82dd0076022404d86fb0dbe013c3274115872e045464547438302069459284f7803202da0dac24f00f904560da8743237216d42df81151a020b7c16d803b09ee4c8405b8193034a06bc34f8c53188a09940b788c70135311608a8d59188a356c9a7909898a733446718ce119b609949a7474389ee193e05b81a50c9d13de16f82dd0076022402786e30dfe1d0a0dac4f7036930f630c813b2595267e261924e8c9f331c4cf8d1c89ef148408a803b07d61ddc38284f6836b04540da8d01083e0b6c01d864f1a12099404d87030ebe1d742c8856306ce28a23aec26505b60b6432b866f07320e540b783c719c5193e0da84b90302107c01d87430dfe1dc432784e08e87045401d84f7988a026a0dac115036a34ec8478d790eba267ca5f865719aa32c4697924c836b06d408a803b19521d0c4cf8c3d19a209943ae809b0cba1bf4671878f0b6613dc6704c3da97e02240d28c53195a09940bd9323009e02f44ae827f123630f2629c03b249a05f499280c7080e10442c886570eba356428494410f1e531c37e846302764a6407b804d19dd1d0e1cb830b05be174c18485cf05b60b6401d8d5704ca026c38186fb0ebe452c3a18cd902de053c0aa8399072612c41e381a10cbe1ecc39747438076022416e82df1aae099404d86fb0dbe013c0d2895d017a1d0c6294ca9807634cc69f8ccd195205ec9928d0f0131531e1f48d45908e1112654cca9297e34fa666cccd133e34fa697c40708221642687c6fd1a8a31363c79440836b045499a858b0cae31340da899f297e343c3ae8cad249a33423aec2db05b200ec3ae4d0f999a4934654475d84ca05ec3ae4c4d8b16195c08a82db05b200ec3378c4501361c0c3af8d011a1231346974c459a02099468441b585b60b6401d8d571a7e099404d87030ebe0e640ba816f1972493466c4115872e322c08a85c3036a16dc6948d1505be0b7401d808926861e3c0058c4500a6343aa43c1b1136909660638164822b096416782d1069a0452617c3af0f75045616b89b522fe0ecc08a8067185e0cb212cc2d705120a3412c82d507b6521c3dd94c6a99318648ce548785b6298a12cc1b5290e0a341448258a98f531c1b1425985b209641008a5284b30b6c16c825929860d1c1b18a48a90f521c2c554c78bc21944486832d0b1e019449b54c38bb217a4298522b921a48aaa43c2db051a1eec5314d9d8522157c6ce91390b5a0b3c16889b5022a0f041a69140a8971e44a2054498c56045c19653f98a4e22aa977c50d297932963098530836b48cc93381b500764bbc68a93430f1e1bf404c8d09238605bc65287c3198d4d3e3408a3aa5df528469452b18d022aca957c03b12ca1f4a94dc3eb252f211ca20526787f211320dacd1d036a48ce1cb8c8a836b52fc4cf81b489ef4d0c66a41b580be02dc8bf83bd05ae331c61781b519490ffe1ff84f687a3010497741ed807a07b219cc33907a11e2e21b878aa42b010490a504f8122413a4b0c42d12c1478e0b89448879b1acc1e651e189624a5a8efc5f9269d47260209266a38700fc9fc4d9d85224d120eac2dd03a91b8616e86e09acf00fc8f04d5f808e512a274c43309d10e9e1d394869aab12ec9574d4d8352478a67ac16d23bd2ae655b8a770d662ae2669c965088131568e4820a989b0f1c1ca49c5a302074a1cbcc55072e343a4b2c84707d50e5e68483970076022c16f82dd00b210cc37193230e16059c0ba80af194a064c4b28cc68ff706149584397872e05bc684439785be0b6c9b086fb22960554254814f03261c0c3af808b2646014402c87fb05b235346b38c4d083e271465281370316073427283c50cae0e5a4e2c2df05b64d8437d914b02aa12a40a781930e061d7c16c89c52536118c08e84df0cae48cc1cb48c7918e053a657c25f0a42164262ac7fb1a39314625c818109c9271601d82df05b227149b04c4187620a7a455c3eb108e4d0a3fdc7fb0076022c16f82dd0eda315436f47fb98a2310409f88ab07f2011403f87fb1a5210e401d808b05be0b7402786e326461c2c0b380af03263dc262ac0591a1d3146a5f808b195e0164991817b195922ae62894bf194913de25585090b32510445584f698a331440458d5f00b24c8c0bd8d5498a3310409f899f1882011401d83e9278e118c3c786fd26c2059c0bd80f7018e3342620c7fb1a5210e401d808b05be0b7462280510dc652fc991870b02ce05ec05781931ee232b24c5c17123851fee04587fb264601640288c4d13160fe46204c4b82fa069ca4f83af039931063fd808b2646016402794bf113632ba3fdcc41131600ec04582df05ba016421986df0dc6002c3b687fb0e161dec1f483eb22a60fcc26684d1099209fc29b85490806) (q (ReplayFast.packedGroup 6 0x4cd423049c5826e01144e2807c9a8b35141f55509a54e10b4057811d2a114bb697689a8a6ff10e4258819726fd55361da85acaa970fac1f4852108c6492a147c28b051d53be17394eeaa930b841728208aa8f064c973428f851e0cb2aa2d05f24863e12aa1c2c122fd26c602692bb003601944d84d9785c2365aaa0c52113a549ae3b7926aaa7f19fc83b86ad0d5e2a5a36ac5d70bc2189c36a553d82f605bc80d553b898a105a8eac17d23a94cdea43828d0362363c9908067026a48ac1ed9336aa7310a42e943c9914e0f22a9bc2e9041d54d600d801300fd54ce12689d3250d54c623181670fc954be13f93caaa5b09344e99386aa5746048e549cf809a04dc12689cf239554a620c84e4815b01449538935023a08c40e480ad0595549e31385aeaa4b12ac26955238b7a113aa90ceff02d23ba2a8fc18b24954bde23192f7238d3f2e0ba817b1f95532e09d818b08ee532a8eac0c723a9053e008814eaa3b12cc9bc51bd831646f2a8dc6250c4e1b6aa8cc42d0b9d545e2e28450aa2b0e0c5135513809a4792a88c4632a1f4d94220550d91961b62a85c171257902b60c9827f015954260c981ccaa0f1bf43b787c4aa0b1014227463788ea18daa81c03b09be139423181671179540620c92bea51b017c0a1928c9ab306046ac54ff88ee138aa7ec18b09c553ee09d818b09c60734a4a80f8a9f3418487d8fdc99a3060425c8cd0a9ef031424454db827611dca6d54f5a03643ec88940d581aa01b2469c04d11a50e4e2178392a9e7090496854f180be25740d59357028a011c03e8d171a362c82a77c2e101f512be2ad84af0e654f461158544a74712149d149c1938242aa92dc689279a14424e0c9c129de385498190d0a467013ca6f4d97868a0cb21e8c52707a1270684393d11382365c92d8145007611043c786fd0ede4a6404c943907d641642e489db2466036c5538f8b04ba45ea9e8c9c11b2e496c0a2805f0076011c0a1807d0b92091c12e883d08822a9c699878f0dfa1dbc04c83eb02ce152455781cb0c4a24326cbc05f00764d5c05c895d035653c49e8809b0dfa1e3c3e98d96a9e3017c0a18d251a4e4a3292ac03b255e1f4c290878f24aa0832a77d0a1138253b621394eb807611043c786fd0136538e13290949b2f35d46b8928520b2011c6cb4889808e22228d5d4e3235553a6259899aa9c3062407a49c1938242aaa6fc1b101791d5608f8754a6e353849b8920c9383537c4e054e78a121eae91c87ab29c1539613a80a6a9c700349b554e1895a11ac0b684d4a9bf4c0c85049c19d3a27048504d8f8c56189c2824cdd81724d5c1708345245532ee0fc80f89383537c7048cbb0b92017c0a2804300fa32ec12e91bb1382366c6c8853b0a12302a4e0c09100be010c12e8cdd1242366429d89c099bb46ec02f90b328821e3c3b79409207a050c9454cbb80be010c8dd91ab12b6064c65d94e51a4e538265dccdd1b1e2494392918b197553864ad81ab03264d5c02f8145008601f48d591bb251a2c841a68fe129c2538aa72d4090ee2512c85954e3a0d61c947c554e18312074aa6fce09251e42e2a6ec50f0889536e0c580f6a9b31b0c14e54d7834a4deaa6ac76f07cd52eea5d9238836b03c417e861709c5050e023814303694a2e123928aa9a70ec41f054d1a892533e31284a4a99b142421494bb2811532e271949301f1531e486928d017a0744a5fc3b10531456e234846522b552ae1da869ea71711c49c5546d8cce19b4a36544f890617d2a19c65106cd4ebe26f848d0da54e2e0648d54a5f34be4379534f83b2147a981c427259d1e1e241920e88db114c3c3846ca5f31dbca0440d581aa1b7a96dc2f3280d4b3e02992f90fa54b2e14c89768dab19ec36a500da29a01f26cbcb21201904f609e8d96a5870c9496d40cb819600aa95dc2e105ca083a936c49909bd49862138429219d496e21584272219493e34786daa46714ec49f51d18a9e2aba8bacaaf21df153455350279b3a40f2806c07d229a0b8417285df0be214b41074dc9808a04bc06280f69b3b1f4c423c84728112c86127824706590aae15582a71641365e17993ae9af313f436b4d5b808e093c6ad44f7804a082214ac1b909ee05920dec295037a02f26adc2f30411356625c8160872702341c94259897e09626abc4e509c611d48da4d3f89724b0a69dd409206d34ce048805f008e248268ec28d136a0ecc1684207840e4aea687c01124b53426027926113a534062938f8499df099c81b4ce3a2ea027a0ddc06503753386313862b0362141a66dc3fb104d336620384110b1d335603391d099a306940b04ccd999a05bc0bd9026999b40340b890ee998f107c2c594330b21330623592cf247132b681d850d20812c960b781751b911fae0d284b903022c940b0801919521faa45ec8bd013d1d763ae903e99530a340d780bc8e4b48e4392920c991710ac2149126918f14242878e38916b14242878d968ebf1434858475d84ce425a32fc291290e4d5c2af85b70b5a367416885ed07be1a72327c8b52471174e01d85cfa60611021ccc41f24d90e5e20f85890822137a1cac42b08790e4e258873286171bfc3ee86fb0ef210bca5582128613014c8ed42db895a12ac80e415b85ce0b8c0b14115822a48ca0a7c7bb02c5045601d808905ba0b7c08a825f01361bec36f804f2296) (ReplayFast.packedGroup 6 0x2e4602395488f7f4b1473e4797a4ce4e040048e9727020024a508e9f0e0b01049fc43118a4e1efa121c42b08523b52004c97712ba0a340d58797001245ec6928d270fe90026004825f0f2e4da44ae819312ee0a241888243049a1c1465e8d910e4a337a121c0090f2e4142004c00900be090c1fc889a84871e5c1888242963b2e4458e854d17252daea04852727b1273e0b490068f2f499c0044311932e002602f80090f2e4e1c828803b251e002402f8797270e45ec12894cb16d6027c09b89cf199a0c425b5c6fd28161e3c8319071288241aa4e7ccad0f2f00240a292c520a22daa395c50929791c1602f8ca9258a011caa4914c87a336646cd832c80131c14395917b04625284947878500be4e1c09b8797215a40dc1e88009242a426a382c72b139e45ec124825129424a3c3c2805f270e04dc65494cb195a35cc66687050eba3404a048ce919d648aa666c1a502fa0722382c05f270e4a3c01d94a10e0a333404f86ff0dfa1dc43c783eb0a4e41ec62290728e0b45ec118805f270e4a3c3829033208240ec67190388e0b00ec1e8940900121ddc90a8fb30e0a49fc8464d73a2f609241288137008a017c654928f294217047b8951b2462243424b94ee995b45ec02f82bd22fd1cae0a28b6b0e561e5e9628cee8e572dac0a292c52942559c3ae936916d6097c0a292c529424a3c3c289cf00be32a401d80951bc634041f583e90a42118ca048fb3195a40ec258843d0f2e1cac6b992032732107c71d933512ba070c2704d018ee21e441ca8cad04ce424c622956a96d73ddc0a292c50076017ca50908f16d63e146808fb51f8647241f580090eee0f443828231013e487c0bd816f002237425b5c145258a00ec847817516d53ece7f88fd525de3fda6f1c5c107be378a7bbd4a1251e1e142e94f71828a47b271dc05f2a8521d62ee88749c3b18ac2514de383a648c40c89235092e4c3a6e8cfbd29ae3dd23a3c74702de05ec7bb4cf38d022a6a663c03b0dfa1dbc04c83eb07d2059c6634c05883e467a4e7d4a122aa47e4118825d12ee0afc4e78d2b180a300429d8cf2939f017c65491f904a209244bb8145139d35ce8208f7d206e40fc99c9038980b00ec29387bf1a212dae04f86ff0ee234ea592c5e12359273e15e81d129a250da4e2c165032111ce23980c901ed1f166028c010a9a2cfa370cb251bc605a46e843fda29e1e342204235984e3152005c00b07fa55b40058f2907fa00ec04d86ff0ee20fac29086fb229e051411a8047049a472c95d85511b0643e48c0939925cd154601d951887fb3ca40058e090076026c37f877107d61f7437d87792762152c27490a086230c440b7817b20490c46805817121d9090e7ce864f216508d601d809b0dfe1dc4a04951920c5086602c91c883ab1064a8e86fb0eda1f12005c00b04be07549528521028a55bc2938b6a83ab27147ce8175212901c602c92de80172714038800b1e5102b62a884a6801700ec00580990df61de405695632a1238aca3f8e3b023f518471240ad8076002c04c86fb0ef24a94291852103ba097c95e8231048608d42a5820b09d23e7492191010076026437f87dd254e047c04487e500a21bec06a93232296453c231825f015a06040ea90151ae60c440ca83fc815b02b445c84e28017002c6ec81751c39002e0058fb300a2059c01d8f9d02ea05a4847900b28fe106425c90f309c210e497b400b83ba3e7401d8089054605d400580d78ee21e449e3400b87d60fa4291805101ae036c9f092a70de6002c10c82690dc21ce239bc1971f9907ae1258245065901c64e2957100763bbc6e38f1727de08f4a049253254a1dd43bb80090e6e1be403881ea938b4144026825f1ee20934a9689cf2a92148417b92a50a5a059c2f189c49ee33ca48288f7121e2382401d80990dfe1f7437d8779229e034c0448051254e4c8c8ab90a0a1e343c4718817b1c3943c60b3804d007601448e290ed02e204ec80591e5264a118c87883e9086e1dbc8e351c582f642ca7b8cf2920a24714026818b2156106409d84771ee223d4a6d91e510420f5406281bea38b013401d950902ce4714859817102f6402c09d80c7264a03dc878846326ca5102a84c42d27d300ec9ef8098a38b097c026803b027611dc95993e908ee062c09d80f929fe185c21691c52a3e552c29695090bd20f7c33a51c5846247149935051a0a22daaab9c41909722302828c26721292dae5b59050aae33824a1a903ca8b748e43b9871908d61c94060819328b60382ab7c24d13a6472a663c52108c6331aab6c1452abe0fe404282c5145933be677908eaad742641339040aad3109c21f4225844a08a419655679f26099c7be5565859a0cfe18b833eaaa7107c2c58cd92aa613927d9cfb3248605d48764fb39f6605ec7e455639bb2490c718550980a21db43bb914f0df25422ab0c0db07d154be0c9952e88930fe4224555f87f21142aaec1710ffd556e43d84a6a4ff05bc04f515780764ec421994010c4602ba19fc315054102be19f8051135202bc10a91569c5f031c0be8162918f231c717850d1c69118693f80c908c1556619582a0904312cc4104ce3807605ec67195578cba260a64bcc93192e17d2a95c42b1ec548fe09b952b247d46f602291bcaaab255401d941ea2af04041d49156aaa7059ca425551818e553e0be80f488c3))))) (q (q (q (ReplayFast.packedGroup 6 0x342e1fc8145010a114415f821f1a160a5a67fc5271d1522260a283f9010a114415f821f1a1633fc44482969a170ec41de8f868e7f1cfc0584cff857e4d7a67dc423246933de25c818509c133c633784e499db46540c58809292a53fa06ac03101a9333ea618588999312cc907868f090651b49d741b98372140a662c4bb097a104434785b327b616342d4866b25d132ae2da844e994f00bc04f4ca580be02f228dc2270a36150a651c6d1109d0bc619a80dd05e132460b781751db9323e133907c99133abc72e816d1ce1321e3528a74990354fc54d4c6d8ac2147a634d17f077a02da633c047256e020a630c41f0cde4f6a62dc189254531260b880988227117408980d0829f061c25c842112ae1394a60814e98870144a514c3f880e113a61ac0392a3120260c5813b101130b639381509857011417082e7026e553a5ddc31f0626096c6524a4f808a45b2404c47701f10b9669282d71012293c01d8bbb186a490c6248c5b01364ee437f84630ee250241728c89185a328caaa8de318850b9616b82e505c22e441368211009a30fc615941f190d316e17282e104be316c7bb4c499a4a20245dd8a4f186a490c17282e1189209b462dc211009a329a624c8091a4a293c61a803b1eee026c62486ff0dfa1dc43c79441281233ec4d68cf6989300ec7d94c359a1634944048bbb149e00ec6248f71186a02646748d1f0dfa107c3c79227268634aa624cd1f149e107c01d809b0dfa1e3c37f877128124d0c67492271a552eee69288090be2177c5dd826d0a612eee69288090a42293c01d83eb254a1dc43c88bbb186b05bc0bd8cc91b22347a5ddd3431aba4f1c32f8c90949f2eec63185df0be64a7c0c4932b08f633a41708d0b194e347c23582eb149d2eee5c89189186a2eec6368c80977746241708b91186a00d4136865f18b610b4a2c844104621e3c935820a96770b84173804929c120266338d2510120c7c189825b16762eec6248c69142630d4630920b18b531a601d91c52a32323c9428c8898930b94170804d041d2eee59d831f0626096c2f885df05ca0b8c1708531009a3294104825f0af2160c5298a6315620ddc634855119212cee18f831304b610ec17282e305c2284c59d804d0412083c2bc858307f62eec5e88c0706ee31a492a8d4e967717c42ef8531167633b46308c43238a090448d953924b209fc9198cf696770c7c189825b0876149c62483fb1675312611e91ec9427108c8c5480998ce34942f885df063e0c4c12d8809194a14c45098ced18923236293823d1435284e4048a131919329617282e1009609c41044a13863e0c4c12d85f10bbe0c748c48531188e090450f8a1b0b66149c67f83e119e20f1c5094c8d863e0c7414c8c8d290e34443b592cf188d31b699f8c6c9013348c6528cab1012323ca8c8cc51a6932ae62382411a46311ca2b8d1090130b8c65592431a8233446678169101234da646cc471a564d0c3c6914f191a47c4681500ba6864c6c8f84d23806a00fc61f4cc584ca340a633cd252016348c006802d008a011c66290f125be319a6c8c1811b2143ee2af841f268d319e8058c67258a3182662d36b201617c42ef8531198a33b46338cab199e149c0b492a4998b0c7c1898255198a31842938239143533169b5928f238a25748e381931946331487d8cf6a38f471c8bf4d239a4a4b1c69150f19912323c9428c5a9a47402c6818ca521e200ec2e78429191a4a3c69152c79a4a402c17082e7258e04dc07a94ef02ce118c3f28ca4a5bf4714a8c52c79a4a402c6528ca7007e4b1c0ba8d0aa58f026437e878f278d4b166ce928518d9402e8dd84232316344468f842727ba1dbc805527f80122702528ca5d14a20ddc54c523582fe4a8a910ca5b149a0dac53552158472310a8f6c23918913f5618f831305ca3f528e3c27f12594716681826319d146b63c7878d0dfa453c4b051579a560a1c64651558a8616c2879c76f2789314e01d92a518a6026a878cca521db0994685500ba472329a7fbc2611a153f56170825b04113f36018824128ad292e5258a5906ee29d27d9c42b0b9d2e46136824d17213dde6748f7184ce342a652c31f063a0c4c1908ca49c771a3c36c4af18522157c9a24295897e0a52572caf106ee2b926f1c045027e53ba6e8ca5d14a20dac5364d918972056a6b9c25d28ba309c1064c4da71e313254eca9d247106d61a481b49213120c4844d01890611ea675c02f00da46bc97d4ccd8b8232f2398c8dd0e6132f6337841f195b0e5c9978588953b4864184493780a64722492c617060122d637385548f2f00e49fb46d587f24e0a004c6d5258e1b54004804522f606244bb82b701410026a5080091d3e52844bb82890a8a1e5c29780091d162a7475d472b80821caa36ac05f124a1b5490887cf258a070449b46d58f2e1b549478925237646ac45a90631f1641c47f094e720d5249691086d50f2e002474547bf8a5a082a36ac79729421efc94791bb235622d436a911f1f9e44ac89894e7205522d6021805f28a650944bb895d056e070403e46d58f2e42ac3df89770512010c8dd805f19524a3c0208797243e094415f82bd056e0294492922b0c4a364436a88b529792a7629d852715391efe3cb80091d391e5e9c08797001205143df45e38bc614c2652cc6518c60cb25c9c3e5080a103c2c78ca50b19) (ReplayFast.packedGroup 6 0x2a2e2828ac715b2132c60c4a5f82ce06d43a349cf83ae0832482c13b0e8f395c482874702ee273a482ce5719111d3636882e88c7f18fc5338379147118fe1c8837d145104ae279812a821b2a6c54584f3140103be31286270da5005e00b83df05d1005e61e801681d708b42a140978aea14b200bcacb167e043448282c7012e307c00b80f10e9a03bc075820d03ae2cac5528a9114be1aac31f8b4d15a22b7457a83410a9a17ec3178b010fb2309c46c85950d0d2d3616383df21320de45184b2b8c4e0ed46cb474d920a0b1c59f8c1f1a1e2b2c04b801706920bf445c85d9038a2cac59e83d5038e0f7c908815d036a27cc5f7874d169a168434d474da1324f2c3a68e6a969b1aac3588c1c96570d2417e85db0bae24141638b3f183e274c08682e1169a0f5409a91b716552d361a482fd0bae24141638b3f2922075c5a64c198d6244a2482c10d167e307c1678017040a2a7a086c097183e0b0408690ef143d04361d886290456365a04bcacb14ca306451b8349002e2a8430c82fd027e24144fb8349167e005c4828aa10c320bf40729211023a0de47498dff012e20fc42094a3009e043260cc017167e08141638c18920b005c48286191541307e59f820105922a7c00bcb3f0692005c12283d5170e2fe62eb844782760bf2147c0090015005e00b852115960f540e281c717f210142038161088e0a3c60f4e57a7961d3472b81731cc51d360b5874ca79705d43a34447967e0d240fa8203058e2bfc3148d97045a0884600802a851f2cfc0e283d50a420d2417089d3016e111c57f82cf0c5208ac14782a0888f2fe4223814507f52fe659f83d50a420d245fc82c70582274c09d82fd0bae176c6cb81d71656524460f91b787f616f429f4ae98d4a2d2a56cc505158e2b64574837b2125307e540854f1429300617e85dd01a12fe659f852115fe0f543148d9704560b3c101822d17f1005e2908b3f002e003c010840b041a0b1c5fcd3a5089e487c1fd4b4d87aa365a3e4cbf90f9229f259fc13b28c50886113822095ff2d3460f8c18844308b41104afb89a2133c5434af797f22cfc2a58c00959707140e394bd075e2b2c8db9190959710349e54ac9875e0d8a563cac715922bdc2798afe959313c42778afa958f2b2456384ed1595530603380b68513019c14480bca97b0d241d782fd0bb20d8aa58d4ad13e2132c4f654ad93f22a242668a989a9f3b3473381791a9d528e10394c8844303bca58421d84420872a0dc035086e4af4921941b013152860259384a8371bfc3ee86fb229e506aa4ac8ed09fd4b0e9618400a52f4a5c91c54938b4a0a62a36c567082d516e25f9378a797101c9e554578d02426293bc05924ee476aa24c5bf212950de2199401259e11f4208920e83ab12cc0ea46e5806a1b944aa40ff80b210cc07f542180860292a05c42d0eda1dc48a787790f224b9ca0084ef087d4fe60fc8b88a7ef01ec1a982bf04b5087610e802a8c97192c34c53a3883e12cc33794292a6213929cac46b272947e601d817b259145be10f829e8feb02448b742498cde138a0d6c14523f2094412493a3036606b4a2494cf0fe94e8e8fc81451b1e07448c083d500fe4e8c3fa53e18d260ef4281533188124cc29eec5c5089d30962f785e9098914762e290c483b700a40ed85ef0bd21474a9d4c17984a0b4a4e5c9cb22fd2d3660b8b4d0a922d4260bc54f0a9a305a9ecc51904454f2e8c88363018e130c960425386460c5412953c5a5ce4c6cab453bb8cd215b433894ac904311dc41048d5897e235412c53af835a06cc5905213805e484c274539d8b5a16a41158542a733062c09d8809232a072c1a2938f87660f8293bd30b278d452693b914927f54be62089272a57f1dbca5a4797a8161e5a8ccc41d089534ae20d8caa9a4711d495f4d1f810a0204031914c96d331240b8942096cb4be49d8438f8a02141425e8d5c87172da41c7839107162ee21c7cb6916f20e3c5b24b69870a0e241c08b6897574eec46d4b89868e524a398c21f1a3d067e082819f0e6218ba5c3c2e1068e0cb2588c3a523310f4e0fc9480879f0f4c18183ce961f0e341bd8baa961b2c345c38b0f09e62e3a586cb89161a13b45884b8989de13c45c44bb186da0e1c1bf8bb097d334ac5f48d2317d91e0645a8780a707090411c8df0a193432484a4d2b8cfe34aa9b2c6ad190d4b5620f8cf0991f098c64743cd88ee53ea1cec39d0799328e1a88ca28c13031c96a42f18c120bc29afc1b329d14d160c594fe9b030b946c052c181264b0249cc08d12714cbe4448976a60b192c20b52fb82fe4e1297bc46325df014491152e989664d4a96fc4ef21254b3e02c868f01ff16b42d4827f0a6e03fa963c43701161cca962c0b926ae48aa92bc3dd24ad4ade0c981970a06424a953c03b260949ae8c4927ea46710b4423c847088147f62938d44a3db19bc66c8cf0a38f110498a92a6a38b0624908516d84e21632878c1e7052d3dde1fc91509ee30a1c49640b3887202ca757c03f28b539c600891fc9cbb05ec3cb4de3835206426c8c40727964e74a004d5d8b4a0efc34d4d4f88d627b26a0cc69053134de1d883bd03a134ae5f48d231a5534d61de829e9a471ab46914d2b8d4a2faa691c6b31851347e1de94489a170af41a694d2911305141fc808511120c641aa84a7094a115c685928f0911)) (q (ReplayFast.packedGroup 6 0x1449d8870722c529962d989928bf745fc03282cf1a3a07aa10bc3bf0c864d2414e867721f619d2095c5fb0256085c3174a5f86a2213a52ec3b522f924061de920885db180c1c182ec8f470d2c3088c55290118ce17889010c6504a60818128875b13cc1d6812b291a1e8c3fc4a4f8c22520a523c15706c1046608c93d48213042400b4a458c9620a42c74a41a6160fba502c42d0856394a3f7c5210fdd27d64f78d0322d634924c7c9ef0f7f0f44aaf46018d1e263a1e8c3d10f7e43b430047bf93ea28143df46018c02340a3dfc60107a2097c18f83131b0233e463e87bf28a6096a502c9f513de0f4412f860119d2318ca298bba93eb18041e88ff71a05180630089ee8f7f17c42ef82e10f7d24a60d8896e87a327bc1e886018b8634922b4cd81287633e21e8c31d13ea0f4418f8a41063a27d41e8831f25960c4c4f785690b7e177c42789f50bce340c18f825b140a24a4300892a9483003414c917e8c030c4c18f89ef0ad2096c2ef85bf109e0c742f689f50d3615e42ba8b1b163e18046984a05940a4aea51fcb3316b61aa435986b5182928760c881ca8ad315a463e89f51b32340c1e885f1063e15046b8853b139631644bb883704fe34cc4968cf8939700bca79456993de0f4404889f50be217b418f831d083a0a642b4917f139600344ac83d113de0c744fa831f053226d48bf800d270a05642f685f3036213124fec02f13fa026a1e8c3d11a0528162bc954887a30c7c18e89f5053e27bc2f685df06260c848ab8a0507a216fc34d884f143a367a502c9f5140a455c18f831d053e344429d8a40943b28fc52286ab148d28164fa85e693fb46bc10949f785c20b9c52749f59a4a16d44f7c2e51a2d278641b88350a9221024e7c241188d24ae5108a1d0a92286a494c2412429236e52a836b14cd233e27e83c1022e1a742f5848887530ea40808534911f13e48be47f1952e2a643528a9a8fdf00ec46783ec8fd319544c347698d4a28923adce992106098c81c4757876a1a723a6c64d22cd0d0602383408c7f010c050463d885a471a300c6b10d4e2e6a209c413081a00aa223c62916790d0612389ce85ff065c9b84221808e274c04041ff883621820dac32b19a905866d6823d1cfd053657a94b08297422c71c911d1dae51547b240f1881610542c840e5880a103c2c84079a0ea41cc8348f892672418203aca8127ea29ea00bc0f11596005c0e281c700f227bc09d946305fe07e40ff80a1029652c4565801700ea07140e3807913de04ec17f946303f207fc050814b01e2138c0a680e5036a08841a0859102c10d0620584050439088620a840f043906d643e887f043905868648d4f212905365658017069201d419181c5038e01e44f7813b05fe518c12381f903fe02840a582fd0c22177407884e307c205849ae8489093e0fec61f86c9036a42c20a5c0f109c6297c57a81611a5e18fa03cc9ef0692052c5658221029a299c5658a6500f22b2c1a08a1086bf18ec27883ad24b50d065658a5d1596005c1a4807506460f840e284d113fa1a8c4f087e10f7214442788349002e01d419183e1159629a43648a62829b08841a4801700ea0c8c03c83e10d4607141a084d10c020df431e874d0fde1fa446e875706be05340e28a0486bf0e941af414d93c24fcc18188db029a27ea1a0ca2302760d2417e86191546153c55a422181e22a240e380f109c62a1c03c8349002e01d419183e10d46071c0e28acb01e2133c1108b1317b20e940a6837d0c7a236c803875b293e1fc417e85f70e99088603c84cf0692005c03a832307c21a8c0e28acb01e217e422383410a9e1534110874d0ed21fba110c0f1069224ac4948bd517ae186411082fc911b13c41d6948c8e9b0df4a4d444796122cb41d2814d06fa18f45d5949a836b2b1c2758349091204ec5484079869201e40a5c611088d01e661e81c7281d01d60da81c700ea1d344fa4075836a052c07281c7002e27dc1a48255231e01e403a807b03e22234447802a93ef071c0da8c3d281d27be09d88b893db23641d349e186824fca4efc6b10d4e2c12374c04b0145052e56883b31596052c20886e882972b441d98acb0296101c374c1c702c1052e0e3814a833f2a8c55a854f144505762a18b3c8297052c5658ad107660574a4f80cf26ba12240cf439b8dd20e9a0cfc34905fa1844078849e82972b2c56883b30692527c17e86190c2217dca3188b9029606d4595849313da16440fc83b307362b1c4fb89f113de277c4fc89e10d620d040cf49ed95962b441d9815d092605841a4949f05fa184425c8011117206d4595801701e20ecc1ec80a313da27c44fc8279151528062118588836b059c56883b315b22cac56580f107b204ec45c81b515ea28040ae816126ba004420380a315f6112c249810d21263b2c0ba8fc695f73e6457d817521212bee7658ed11d820434286849314f118fe13c863f212128060b381b528c61d1ca50804b014626d45004af582ce2beca564a019f322bd450091a31e7d2bd69d5901a94033fbc4ff840702d6426484992b70a1a2802547d08f02f205cc7ba4a099bce36d40b78e1a93ff101c281410d821a2a3c50484ed13fd2b7684c90930a1a423a547c4ef09e22a3a568c34915a12b661a483b115a32fe46cb4aa5816e0a5a114c3b10452365a072c34901ca3002548c5dd05f9) (q (ReplayFast.packedGroup 6 0x36f4a798eda917f2f4c151804b080a00541f1946b270a4bec4ab91470896113c23d886d213212642e385d90c364624601825717de090445f88d706ee230a5f7cddd1bda2b1471a4be1806a00fc6de946b1bb92f4e84c815b080a32ac5e98ed917bb51ac7e84bd382b6118c02580151db24bec4ab8bd3158a40b25e9d1051c6a014c9114ac582d62b120add53102b642625e8d099158b00fc5624bcfa21614ec899415b900e1034013817502de05ec5e88bcf17a6057c0c9815b220a01642198bdd211645ac8964bdd80760994902809a82b7009c206817502de05ec5e9816302b6101400a95290c92138430a898729b6330a5e9c015004e40a4a6d8f7a97a305ec0b7840d080a008c00e936b19ce40a4672952923724eec8164bcf881a10140138f5f1de63c1c30491fe9793024425e946c96cb08f45b2420383ea080c015412782060d0c093862e95cb2b94575c36b07062baa3dec7bd02452f1e0d4935c978b106c2df844e969b04ec23b818b16990b9e01a929a819f0b9c067944497670c5c17e8d5e975b11ac97748b38aea22cc5b64b9f8a12424a5cdc24125792d862558b60972b12ac285942e971710a46224b7990ca1f125bac27710ca16a25b6c57514fd28c63148a3096872d642768b4296c3142c3d64adb89765112569c4bd28892af6a228a478c6e3552518c6250f8927b684c8265211522ce2c08047116523b65ca8b970d562e2a460c3c716e9226e8be88898646150c0f348838afa1b2c33e430d89da23648cb948d061a4f3a3cdc4dd11d11d8e324867a8d9b183429640cb8126018406541b9897e06e229ac3b3076226d21d0c101074214d234dc5f90d6218ba339c3af07c1147e3668a5e86670ccca1f44fd89ba1d8a23cc15707724bc222bc34d05860f82200c60d19450eae9ef809c8753183c52f43658f3602f213ec62104f90d8634d85d914bd09f610d83a884ef16a411585ac843b2f74603837117a107fe28d854307ca00aa0c2c1852ae506b620c88c0821719bc20f85c104da33342c78cd90a564a04237930e810b27b43da407f92ee087c8f3404b828a0fe45fc80850096460c22883d10802470403f8047272e074416481ff1d6205141fc80850096460c22881d105922fe41e88401238201fc02393970a5e09dc51885272079012e1fc8145010a012c5cc8451094a2394a8b810b0b7209742df86d10d96128430783d1228a54d45fc9095043a06b428f8c010a5e07f41008b6321922d82085c32917de042a10ec3f908a20514042804b11ca16e412e95170b7e129436886cb0942183c4768b9907a245145ec8bf9111242540d68c01036619542fa847105fa087452a8be106d62f4a10ec21d175a0dc45d9421d86ee0e0c5e78bc717922e7c5e2859b09da44c20d6c1d3010a2c848e0919d272e09f45238b6c8097064c1fc845107a245140a2808517f2222408b804b0bba176c4d2844b03fe107410e81ad04ee122411181a909fa16c42e38631094e186c30a84790dae070c75890950e8e0d8456d837715a506b61fc845107a206b4244421d822e2c840d9848880970fe4228932f06ca16fca8b821d0d961b441d5804b0076425404a814503a6059c08b847d091217ac5fb827921922d8c04f8a4f0df6226c3bc804f0ce64282025c3f908a20d942df9517043a123436586d117b2220c0a281d302ce02147388abd04ea07e413c804b01f605fc22b4b6184be2af6a298e9c9107106426f46739ec20fc222bd0b31fe63abc7ce43ab828a0d941fc8451043a1b440e9863507a22f645fc9199134a06a4a3c91c11136064210ec3f906ca545c22885bf0d46045c1e88bd9028a02147388bf91112220c21d8069094e115c4d2844b08f6101420e848901a6011427581a928f213f410e8b21124e1b5c978827d0ec618e4758867314761a241d383ab16c119ce3fb87f90dd61ee4091851315790d9608b83f908a20f440a280851ce22fe4444888310f6129c22b81ff134a112c467848908f6101420e81ad035206cc022889b164208748e085c7170e0d343f3867306ca09f45b68eb121322de45cd440197b20c8c18e8327064a074420083b511ca30542ee84572ab53056281848891cb128447284a498030ebc1dc8f8697f318aca674bef808e09525ecc40708952f5e2af841f276a261c8da87f489cf12dc32284e6903b10b440e4bd5885a543a40cc81925312eee0ba81691fd11fbe23187ee975708e41884b9d8a8a44ec116917e97330d4c1aa84a496f32e645bc86a516ed2e6635686a917312e6e5ce8b7b0d662e6a5a6d4ef236a107c239925109cd2cfe1a2834d041d1996332866b130d07a601a81e895ab185c17e4ac5818212b423592390eda1dcc8a5871922e64dd24b6c64512d90d86562836115a9043e08784888ecf0e7c3b347a9878e098415847a5885a52d226ac46b09aa1e943d487330ee2155c9128d66966712ac9634b2d92ae46e4053800d057645fa3c9c50909561e4a58fc4b9018e4aaa58dc23728dd2c4e92681a502fa47a2584d2e726361f4a34dc6c70d352c16120945896034fec0cb84b1018230b43844afba6f21db256cc4bb082d28361208a0c95a311f49444acb998e1e3a54dd39308812a1e01d8a86952f0904a374a91886e0a1c340859c9517106c8b249c7806a47ec9d8443d938e10f2543d2732741299e290923c8e0f) (ReplayFast.packedGroup 6 0x9342978835001633fa43fc84501ba21fc420888719b61714a824887802a00740f1487f908a037441e88738c5a0f942dd853f17b9078e4e2808083c307740f081e31036532441a47e991460ddc45042c1896a0b023d1c9f7247d021e04480868e9b0efca4946ed87022baa186c6a7061901fe004807e8c230f8c56c460d8c4e1d322f5c4232951147e1c38b0e895f00ec1f543a98d4e22321c8c21f27ed0da620c919e86c3182c28f4325876a536206ec65701b90b2601a941e858f10cc96742c3880e3312160c5eb12110ae60208b6a84fb019c4d84087884e021a117c41f23d9086e21a84ae83db09840f640e597223cba06ec1010c1a037420683e301ca0c9418e83b507660ebc10d89b3127622dc28186110912248c4cc837725bd0396072860d06a20f82072c015003a039411788c311e60b0c0e3950500fa0fec4b3422f81ba03944e683d50c1a0d84072860d081e101411782b90b560da42c4860d01ca103c11782b90b560da401482c3002a54dc13d422f845e18341748962845f103c20280e50b1e183406e840d004e52043f488cb045e071c0e18165075210342028015004e21ca117c0dd081e1014072858f0c1a52043f488cb06f9039615189f507aa18341a8862501ba10342028029002a0074013827d058e0b0416480e511861e8c376839103861fa45e888cb045e0594196811b091a21ce07d84df03211fa647c8923071a42521c8c37d119623e444e839121291bb6306827d058e03941ea81c5038e1034013815f23220df684a86ed10fe0df446f46ed87220dec44341018202208a306c15b10821ac40148015003a009ca3d42f183fa14ba177c3af065d037606e884515f6056a10dc40f081a0c9c1d787e881bb056c06e89c90d4e269a06ec21b05de127424b8873092226bc174897f132a247c276810301ba0cd447f87cc85df25ac10dc27d02b61a9c4ce863b02b61a9c30f85ff05de127424b886309220ba44b989850436244a177c15b0d4e257a10dc45305b2149c29186ed05e10406422815b0d6a300408089d517f235742ec887b05dd0406600810102b61ad41f289d51206233c1cf89850c461834174887b0446244c30789a105b20cc44b9821b12be12744318103243918360ad8bf905de2752080cc0102b61ad44ea8bf9120622b408082ef85de267413ec27d0c190bbe4668bd10a962682080c39f02b61ad41f282e910f6088c489860f13420b6419889730c42086c4af849d10c60bbc08091588c1b51dc306427d8af21b3210ac33b07ca0e8413e8215106e088c4074c0182b61acc4204bf993921ad44d349878c4e190c1e889868d9b0f943664963805200544b1821097ef103c5f7c3b12a9923ce2028015014523ae1d882968c67040431948bb91e622ec2a788ea97a30f945e84bdd8a9a20da5e9d21f19b527565e989d50d5e26ba5e9c6b50d5226ca14ec3c105392f462d0853e979f0c5c8c24b938c4e190c4c342ed86620bb257dc6a5108115362a6880e8c1b0f9401480150b26183429849c5893a01f24b1d477041124c68a691ca91ef103401381c11389235e09d80fa91a31134005454d8a9a2102464c02f11ed230e202801501490c0630d8300917f0fec3e447cf8c520c9c19586271261171e95e92130a964a92188c4330076543a15bc43327d1056e2e3908b02b6103c20283e5002a0074188809512ae462c05280a30f9e4b4c0bf909911860fec034921f001222fc11182b7058a30042d5805920f247245e98fd2918714bc4b1852720f10c460ad8cdb0622171c8458015003a487c1268e8f11a25022188c8c30b8e422c0ad8015003a00ec4648cdb243e0024118824d062210b401d93c719a61e34293877920ba518483d43119ed23d341888f1a9193171c4fa908b02b6007489c800b19b6103c2db93b507ca005400e921f1e5e088c46448d19d7e171c845801d0eda1de44688e55001244e46de83091db523464618ebf081a502c57d8ed6919316ac15b8b929187056c85748bf880a3afc71391bb246a316c88290191f762b1484c45c782b6171c66d815b080a22fc76491bb246a4a8c62d91192046059c5e88fc4917f056c151883d0b9a230c45f91891d41230e6ce90a4917f101474791bb246a4a8c62d906f1fca059c5e88f8e8b8f056c66d883d02b60f442e390af00760a8c94288bf1aee41749468f4d13da546245fc9ed254d171e15185cb1079056e1f2804b02b6389c2e3853f117e38fa2e3c405195638f20adc8c32116171c202815b0052005400e8027105651ec4648cab17ba1bcc8d3910e9193171c461908b007623245fb908b1396430a464c3e50a7e20dc00a8027003a00a4a3d83e322fe02dc99081ab291e2f3c244884909da20b2461d16b2181171e025801517f2171c845916b1185171e5fc8ea1080a113c15185c707ca14fc0ad804b002a51ac97d8957228e46242be909904ae2fbc12088c9119a234446b84cb220a14ec8974bf9880a113c0ad801519563b644ab914710da2fe2600cef31ebe2b147834bf98052005400e8027105651ec42284cb22592fde7a6911117c309043834bdd881a101437e950726c2133489648bf8a7620da0adc15b0096101400a88bf211645aca9188c39db251ac97d8957287642645ee8bef17a6230c8874bd3a05e2b1489748c3926e41e245fc04b02b62f845e988bf1d7e)))) (q (q (ReplayFast.packedGroup 6 0xd6441641018052005400e802728f62104424881f0202206c1cd9426820703745c4820113c1025e1c8830d01ba0f9401480150206185c0948097041904a606e861702b61b2c1e8919d03c20c6c332812882070c341c88029002a08240ad80dd0d96040c309866b02510d6619e812a82533ac445d410382c60c341c88103025200540ad80dd0d821b2c00e81910ba20d643b185bf17a50d660b18191081a009c47b8165099e128a094c015004e235a081c15b01ba1b2c0118615025203b40698359020507861f285750a65040e42088131036203c0f081028723245406e40f381e604a21bec3a30fb223640808688861b008c1be8823061a20c21bec0dd0c160dee19b883082c7008c0b181d28687008c41143378046208c06e86af107a261c424430d8d6e21020b1c0dd081a009c955816285f700a40138015003a51ec06e840d07ca0f8c5c985f51092250c080909282c7241440340ed81da1854094c3e309ba11ea011c02301ba04a4192816310790b16305884082c70374321862704620f941f183d10b4217d441b860b0a9904a642481291062056c06e86ab06c22102094c0dd0d9e20f2080c2c502c5008e4078023107a037419288490d9e475c0ad81011081008e40780dd00461b3c8eb815b10820dd442481018d5620c2011c80f00462fdc06e840f07ca007436193492642225409440dd8202005400e921f01b90bc6865853b21b5037641e83e5108a037466d85bf0b7214fc41b8101101e152c2a686cd10690b1627584ed099e20b20e2c03b2591040e2fe810282c713c44054023881e0054011801d004e09dc0ff85a882af42041438f228253088c2d54101907a040442241258632508a081c33710e2509a080c4050252112c06e85b90b7e10ec162840d02020d4c24e839100f60c343ce825703ba49b424984990276040c36b840d080a005401381250382028c0ab888b0e8e058c9bb922e82af210406e86a3067a18bc3f087b902ae1d9c1c4880682af0374351890311fa22042688514824b1034280922f0d42176417e81c5024a25144c88157121d0716452889f11621fa43b3412581ba1a8c08281c509de144c09287b712f6250446e833d0c5d07164a489ab1226055e1c191de824b037435187cd0f3e1e8445387b70a262524176891282070374351840d004e1b240e281c70d0a057c3a3889d112221e41d6889282031014094844b01ba16e42df843b07ca088c162840d003a04041a686d10d920f64186837d016e140c8b784810206424c17d8999130a13c44544103858a04a4202844b02020d3420680dd0d920df428184810b720f6400e80b722de04942df86d1061a10ec1f2822307a2055c081834305e2238a081c30d01ba0d3421d86a305f6040a0abc405002a097c864837b014a3a6c42a8157125d12061f1848086fb0b1408080dd024a101409485bf002a070c05181c304f20df2267c3e3022e1222092c0dd02020f641b182c502520374080834d024a1b243688405089616fc1f2822307c6176429684cf0ba212041a145d1881a06a428144cf81ba04041ec919089031224194874e868726344c885491311049606e81290b7e0404368830d07b216e416289c302490c361f285f70bf217fc29689ba824b037409481010d920f94111843b0da2049417dc15710ee13b4431415785f6037435181570fb21f8446c87b9061a26844d989030c761a1a186c0dd0d4613b42778515116e133c0e1889c85f7274427689aa824b00748bf80dd02021b24368834d025210ec35183e504460f4416281039082040c43588770c32218a081c103024a055e1a1862e824b1f643f088d9232e1ee424085130ba226844d986871205040606e81290b7210ec1f283d1058a0f8c00e81d102ae1b5c31383c1020213ac990868d035245bc2fa85f7209a0374351830d0caa210431787e10f72144c4184101858a04a421d80dd0b72055c36b81d1020220b42df83e5245e4cec2ec86390a5a0bec1868655024a17e42ff89ba8cab0d0c19d8952824b0c3406e86a3024a18bc42041258206074408080dd0d460b1400a83e30fb61f843d991a50f72049406984a308f6131c4ab85150cc609e44a4838711cd0c3642c886f10aa21441b8876685f7087c3a64157825203741e882c5081e10341f283e30c4a1b140ab86551231055e0e881d30772055c8268355080a112c20683f90922096c27f8329109504a606e86a30052005400e802705f619fc09488270dae125c248947b105620b4276830c909700745928731837e1a6e10f917e861b132c18687b50a2104a609488268d0b101400a81c7014504a606e86d1069a0bec31d86a307ca088c1e88029002a007401383fb111a01a441b884128f6200c1a1869b0fb21f8446c91a507521a1c40588170e6204a4416461981ba1a8c1f286850fee2374a13854910a6219c10086190a611a1631d80dd0d460ea4425868710a221fc398859510be13b434246878b361a1a17dc0dd110e0bea446c07b07f50bee446884901ba1b1417d882707f601ec0348029002a00740138841104651ec40b8803067a1d9c34d838707061f84409881b234a07e41a382f901a6048a446c2c5003a45fc10f874d1091221e364884890ff087c69a410182020f8c08b8d7909110b1643f884501ba20f415fc405002a00742e085c5057e0b1466d917f014a) (ReplayFast.packedGroup 6 0x109c54d80030c7e109c28b9381081d000e31f842700060fcc1ae8a9b1edd0fce6ce904686bb054431f8f9082a32b1483e400380060d74947815086bb18fc213835d07e62a6c3b343f3908e3daa1aec4270fa20d743d58ac5173d0d766ce8f7c82a3381431f8427108e1f6a001c42700060d743108151108e3bd20a8c42702a22b144238f0c82a318fc213815086bb109c1ae83f30ecf211c7ef43f38c7e109c54d8f6c86bb0d741f987668fa3211c81c43f3884e2a6c1f9464188d6543a1f9c63f084e0fcc207c8471f150fce1f9863f084e108c9518167081e211c7c0440f895a103c7cf840d1f410d76213835d108e37d21aec3f3084e145c562835d0881145e31f8dcc800718fc00185171eb23bb47818ac52125145e31f85171e024a5c76e45178c7e109c28b8621908e3c4a28bc5090f5605464238ede8007000c7f8800302a1054e562909482a318fc849842702a2211c7c44151958a42c2001c151080a000c211879282a3502c31f8fef24723db2001d40b00b218fc202819724821e2c25887090e161c9c3be84e92802188428b81512546059c3e8815300060b7c060864107d20fac302846c82a3375c060815102d6386a239c47329ed1d3e151843b0e9e378402c87d30f1a453c3bc92e7248250040c98e0708fa46fa3f1cd9d1bdd1f8641083cd879a23c4a6547db9b96377c5628df08fb305fc93c47d78eda48e23e6cdc725523c5a3d9c26121291e869e08a148f3f1e8c0e947939b3a41aa3b3cd9d207118fe3b387930f3e18fc8e287b28c7f1e7c3b38793087649fc0c481370c7e097c3d987a108c6074c1e28f1d084e11043c787950f1a543c3b787450ef200041f3925f05691ece213843b108e1a323cfc767031204dc3cf47a1826e32eca5c479f884e072c0c983fd25cd1e4e3b3842318b51d9e50993031c111d8ea2691d48e9f27046df474d897a105a3a4c2a51741096673c8ed3097e141c46582588e2b006c030822904111bbe25e8567082d1b7e0048e328daf157c91d46d18cde03bc65e43998ac20e62366c6a915651b2e3388d228d830d1417c46af852e16ba346d27f1e2d0fbe310862307dd181e06386090c0d1a269db89428d0f108c13793088d0b4ed433dd167082d023604693008cdb059c07b420393f224944f24015802a080a065c0150195199e00a8bc889cf00542734665802a25b2331c015240d198600a8900821300540844119802a046210bc015042d195600a87f48c8b00549564639802a43ea103c015040d18be00a8d32873300541cc4629802a50f230ec0151241186e00a86448c3300549a34607802a4b02301c01522c1167e00a859e882f005420b45ff802a44d2015c015005517f627d81628bf317e412f92a68bf3331c3c787d28bef49fc00545d1a4e6143c3c695688abb099c0e2454d8a4e334a299c55f07361f4a28ad37307cd13f628d85b089bb2c848fa44cfa75249021f9c42d07e51206143934c874b14343d4894d08850d76256808d0f1e1e3439387350ef233d490684e9074a190428b835d0ab911e63ff878c881b157c206440f8cba143c38a93fe881b16cc1634405832e040a1f9c3fd11890f960bc879287c7194c1b343cf80822eaa1e5c6292a4d0356019878f0f1a1e443b787dd07d60fa403781df01a90f260b58b00874749cc3b643a180662d921cdd2730f190e461da86c326910e063b887910fa50df620a840919910dee11e81e886b3086c2364343878e0ad219dd315288104be0978016866f05f4a4f42dd85ba0b7c36f430d8cde107caa9825f2a06314c17dc41114cd0bb630d890a85c71aa43568ab485c3099481942c5a93e47ac2618ac8857f12e4a59422d802a0eec87d885c844f0d1c10094c8844b2f3c6204215802a089c116802a83c300541df822482c700548be93050d39056e19d83a110b5040621381010fa504ae8e88a9e82532de49d240278706009a087c02f0fe6329a081c5092789040698583f281db00d431e40dd843e16aa04bc31b064e0f82014d5451d09009e30182ed277a1982011c28700764a0a00ec2a70792181a00ac023104600a400a801d004e51ec04b80dd066e1adc1624097812e037408184dd10560f941f1815b0cda199c076881b066204041b5881f05c611e48d085f5101621243158625105a04ac420410181ba025c333866d0201040e04b80dd081a101440384e10c2a0dec0ad866701da206c1c0810185f60f4441e40ed81ba025c333866d07ca0f8c17085f506362b54076847701e7189470e40ed881a10145fd87488147190c305922c812f037400a8405012e02940518023081a00a41f1801d004e208ca3d883d0afa220c43688410d461b0430e80ed1036040416c94270c9211e492387d909fa202c2818817232e20aca4c8215105a200c24987d681db025c41e80dd080a005405180a510da1b0442480231046220c42086a30afa00a4013801d28f6185c5fd80f30cf6200c415863906fa525a04bc0dd012e03b4305837b02b61b2c41e40ed8052009c00a801d28f6008c41182a301ba210435b815b01da206c170861717261b6c15f887281db008c4118841067a1adc06e94270fc61bbc89e83cb1016207c23c880707020f3a04bc83d061a056c0b180dd07ca1b2c3608343012e088c081802301ba10341f1810108f2074428180ed021e2104424880b1056)) (q (ReplayFast.packedGroup 6 0x1594002410386be000ca058103080a48e40c98e791cce05f4162884c87370d7c2298005057e000c2af85b70d8a36d41cd840d1b6d1b162db855f276a03921cdc35f000a114c2db855f000636d41cd94408acb16ec2b244d7896651d2229c0031d3a4c0c3f187d30f1a114c20f835f00b2000c8a784d725ce49040c98e6d097206046ac84e5185e2132341cb2103c919fe20f85b30dad0d6e233816b23ba0d6c3a8453fa68a202423b866f0ce20bcc42784a28a0f1bc473b44d78006453c3bc92e72802064c23e91bf1d3503fe34a80fe893f059c26b865d212911b6284952488a71c8c001835f1d32000c74e842708821e343bc84e90a6e500423e914f25ce064c8a9827f0f2a1ebc00280031d26114c750850f28e619fc27985071d35114e2af85b324e50d7e17293030fc6000c72282bf000a000c632928c800b000c0028e9e86670134a6d4005800a0d7c2298003057e4cf499f833288a70024001933f1b710d7e93b843b1382000c7224005800a1d4a199c04f00b24a1c6d14005800a4cfc1af84530666000c9708e4488a7051415f91cb009e4cf21afc00324ee368a199c00324ee391a17ec011280905569c8877a81bf158c3a640078ac24d3a002d30305ca0afc001843b0a7e131c00280df251e002417e8ed518f652dc29d85cb0d4619bc5498aab000e2ab402f8143008e05141af807d1406091c48640df8006109c6dd8db70a76473c9a1847d1481001629f82bf000a002417e80df0a760afc0018c8300be050c02382e5022f0514945807c81bf13ac20f84c708762a9c53e85cb0d4619bc5498aab000e2ab4276835f151a280c08b848b091212d426f4007a45e1b243628a6114de0e745544005883e131c001843b186e30cc6dd853b07f64d0c99e878f0f2a1e340008005000e017402d80730e4e1dbc3738779043622ac1f492890c0a148c231845308fa175423684a1093e4ccc08e862d1b5e369c2aa84b102d64ae40aa833301bd14fe001853f0fc64a3c74d453f85ca0afc00187e3008e017c0a182fd0a7e3b3c63b853b028a01f45498247268624343c68a030ef213bc944453f8a120afc17e82e5057e017c0a18009008e000c0a2807d1526091c29d8c83121a329469b829885fb017c0a1804728ba14fc613825d0bb6083c8bd82fc83ff08540ff42bf9b3a0afc0018e7c850b0a14341859c8fc7000c6d5475380063a7a283c507082216c2391c0031d2117de70f80091e810b8620f847719ee1f8215fd3030e460afc17092a70bee16dc29987528f271484257475384be197c78446598cb2196c3a845f7887617dc6fc42e18e4640c4953872305c10afe39182bf1bf61c8c15f84270076414c043950f02ea05bc2318f8d298a3f8a36fc6df1eb9153601c854c8e4700e4213854c8d1b00e48bb42bfa6861e3c37e933d000202643c687792512109c2e7933f24ee1c1415f87230fea05ec15186230ede49dc044842708760fa41f5868d08a611a426684c90a46045498c855b04d21cf639e87528e474cfc3f1843b084e49dc99f933d0002173c3828793022a4d0c3c7876f07d6148c292878d0ef24a241f4845300060afc31186fd013202240a2875b2486133426493190ab61754391812313ad0afe9a1878f0dfa02642e7876f0f1a165421d881f098e188c0b3808907d20fac23185250a461a3408a8c05057e203c5dd83588d1b1a346fc481f8132059c12f843b07d20fac3c984630a424cc4934456587be1a3c16386db0822159c2b28631289e483a40dc0c102d6038a2e8c6b7176d103620685d11b79205e15189f5266d204e00892aa901f3c540048df68feb3c4c0048df48fb7453c05747a1870629321f9c0c107e51e4e4e08f168ecf340425343f780b2453c3bc80b125ce09fc0c985ab07ee46fa39bc17b2aad1b062af8a648c7f098c01c850f10390e06499899280070e04001814f0e6d138636081d287031cdc8d580030e6e061c3c992a109c21d9c1c087da89c31d9c1c080030e6e061c25c84210c7e109c3c986450caa3cdc7718cf12116143421f84e10fea1e3a3c9c43b07021e843b3c0030e6e51440018737030e108437487370ece000c25c8421011e105c0c384b9084213942b9891125551d9e21d87668703000c39b818709722c240c9815f82be0044971435d88465082001c381000633ec1ae438180061e4c407838086bb0d74859480f82fe48421c0c38106bb000c1ae8cfb0c7e1f4c3c7876f101748e47ce435d8f2618fc001817f25420d749818dd8900f002479248038a4e29ea3c9d303204e1cdc67d87e287cb11ac1f247378e6e1e4c001932b1fe51cde39b87931fcd1fd623190f28fe7159431b47e98cca26f23edcf0b0e0a3cea3c9c003031a46ec21d83fb0f261fcc3f487da8fe71cdc83e87930876000c8dd83fb031a1fa60b589ea8f271cdc001863f0f251f6e99590948f43270479c47939f224cac7ce476785460fec12b87a08e9f46244e04737800646ec39b93030e9d1cde21d800323760fec0c682a32542095c48e8003031a4a848dd87e28c031bbc30043818702420c7e68e048c4302e49ab8517826a50b223cc4792881133e39b8f78881f274c90f4003881e42cc8c48002881f000c31f84272312103c54d8f78881f054c31f8f9c870318fc7cc435d870248e2001d30300060d7470293810f250fce02c84ce86bb) (q (ReplayFast.packedGroup 6 0x4c419681e1042a16aa1f7c25f0c0a270436483ef0092451a1f7c3ef13811b2630289c104be463474e460584be18142118049014908f6120823d20891af6120816087ff014c21383ff02c1181669585fb80063a5a299c6550cce2b6a15bc25f056e14cc00185fb0c0a4fbc7288f531dde3d6ca298d6723a61f32302c25f1c8a4e0421192290a4245ac28ac0031b8a3c4402985148bf7000c004865f0a5e17dc89c800d228e17e61fd880320c517de7458db9047a014c67f84268a67000c29985f71ca250ec7a945f7a312000c2b4d16b1c9514ce0ee80030cbe0d64a1d85691b064bf21acc2911d8a31f463f85bd0bf50cf60019036856f0adc00183590679145611e842688c3014c213c03525d60faa1acc06904ae014c12f84271a5614bc230841d014a00b41ac8c8d20910d661208f9d06b242ca230ce8b1d56149c1ff442780d2014c00183fb084e01a412b9045047a2852213c241214e3e5c0188359a5ae01ba19ec3591e46097c19e435984be0d641f794531a5638221f7cd2b1d610d6674b835924fe38aa1acc25f0846508470142b7856e014c12f800307de109c8c68e411c8e0d6472644279e9e3ba41ac8f3287df014c12f83ef231a109c7668eab06b2399a213c25f012216d420d8a8b269614ac30d8bc50ced1016235851483cf0c8c43281e687df014c001874f07dd0ffe01a91fb1ced0fbe7538e611d820d662359222856f000c15b433d9c8a514c6df42b784be0adc8c68d2b1d390afe20d844e856f097c70190ab06ba3a5a159c3f90daa454463f428f9bc205c45044087856637f2001d3030005016e9da85fa8007000c04380ab051e002c02d84051c290a3e0018087056e059c147805b0bf20afc93b833d1c3e05d40b78ddb163e378219ec5b70a65021e147800300b6021c6ff817502de37846df87c31b990afe02d8dfd0006016c21385d3056709946ff428fa6060acc1478003056e05ec02d8dfe851f4c0c159930300061af40bd82bf051e425215fc00302f6016c6e0428f8006109c15f86bd051e097c02d81711bc210ec0d2865f07f60a242a28a7d0a76000c0bd85f6862305ec84942bfa6061af4001805b057e384c70d8265254d0afe0bd8dfe8567016c702428fa7721334419405b8006016c14781018876016c08085950b920afc0238003084e4cf400085cf04be0cf20cec24d0c3d016e15f805b00ba040499e804f270d016e02d907d00ba000c213803b0d7a05bca88849e80b7040402e805b05ca000c9a1878d0ef2109c20f8595087600ec2fc92a72a1e4abc337867104be099423185210b963434568846080b71b5c0ce810100b6420a0cec1010006109c01d85cf00b60c4202ec10100ba067415982bf049a107c02380030d92059c5dd84b9243e006490042b38202067400492771dc1067602e86d70566067219ecd73296d0ace0018bbb0972107c2138285888208fea83878e833b3e44001803b084e173c1328f9280bb1b5c080805d057e011c2ca8003006e109c2e7825f1ae64cf4027853b2786036c53e921f00f6276202ec6d70202000c0448427267a4d0c93b804f00021e3c3c6876f0ef24a241f7805b1dd632e4990950f095e3f1c302852306b1016e001817b02e2109c9a1878d0ef20fbc94487950dce1f1c3a2878f0ede4cf400085cf00b6017493b853b01120afc0ee81152a1e12bc00284c908ca148c39a855b22b61f043a5872f0e7209a4142819d0e220ffc11f82b3067a155236bc1010d93000c99e934300024c1a080c101057e0934023921f00360afc126804724aa000a35ec0870005187e23b91bc8acb09b4126804701ca487c18d929489af35048bf43e7a51a17841f344d18b22097c1d543e7a51a195494785e526d21312188c2652121040618883e70202000c15b8405212a05d40b790010ff63eaa080c2e500060adc01d84270202134483e4101800617e4338841f00b20afc21387d30ba64abc080878f04ca148429b80071a1a46d4a8343e785ca000c01d842707ce41f404384d1aa1e05d40b784631f22127ea628fe687cf000c15f84270ba6099484b8f1f1a1a4a32188c3e70622101400182b708a7103486f4405a9da000a188c003056e0c44202840d21c10c46188908300060adc206c17b20f90c4600182b700b2109c18887d30ba64d0495781010f2a099415385490f5e14cc2d99091099a134435e89ec87cf0f9c84484058006109c2e983f384ca425a1f3c2e507ce000c01d84270fa6543c3c784630dfa3c949b192431dc2531477b43e780060afc94693690fa61e3c37e8ccb26c634821cdc55f083e0d7e04984b9082d0b162af85b724e5096634a87e68207187c3119350800b149423483e680074c0c1af80030206001412c84d71da5096615f8453000600146dc824d008e31fc081835f054627d40a2921f00324604a6d81d31cce059c0c083f31cf100160818453000a0afc0018259083e4fac1368c610b6e0b14072868918f50b166de8db701fa18e212cc005057e114c081841f244e14841af800328160f9c1f58463007e107c9f59227116614a4295825901ca0514079425998722d346d2410386be114c15189f5057e000c1cd8c7f1b723b340818ed3058a3b6428793c52ad2064c3c7878d0f4e1dbc3bc92392802399c23e9387026e09648c081c9095a127a162c00318fe0d7c22982a313ea) (ReplayFast.packedGroup 6 0x56604d839b0136000c84783931cea3f7413380ad0b6e157c0ac89ad1dfe0d6c37d93e48727026c00181591d2e157c20f8619012202b42db8003211e05bc67793e50df649cc274435b88660fda0acc0ad02b2107c3f080031e46000c74b800319de15a20acc5b701220a4457880b926ae4bd4432867f0c5102b60ac91890159084e0b98e74815b02b42fd41598136056405691bb0bf507b68b481ec833f059c0c68db31cea2c047304105977605bc7ba40ad815a041402383f5033e0e8c04d841f000616540a284730bee3d442fc8003193a32647748eff2a42084c25893610fca149429186fb22960e4c1ad908e8bef02b404d83f5020a011c0a284730746107c00185f70bf34ccc23193c9211d11ce0c594db08e614fa2fbc3f50746000c28c8569a1523fb48f08f96820b04141d144fb883e16243f784de87eb067c1d180ad01360254001908f04ca0fd41398003211e09942af841f26be186489b88210966250c2af841f0c06186400193e50df64de410984fb0a4219fa27dcc9b0d063d5a1fac55f083e204430c419f874602b404d928f12ba064c3a1800329e2000c676826300064f9437f8771281253e40cf42138006548495240ad800613ec708805324a641141fd809b094e3e9c1fa825f18c202b48e1908e815b1c0c37f86e70fba1dc410993e7287212bc08e84630a9602b21fac05327ca27f49dc8ceb0df6118c08e80db0ef21284952847d0a960fd2298ccb7196617d2253c477268a202409d866f05d20fec253437b834a0cda140c0c702fa49f20d9c1b3133503463778684814b142c76440a38846034432a409b8a62026c05280a30b6e157c001908f02f615a204dc09b142617ea04dc09b06f6028c001908f02f6000c92185c71ba9026e1bd80a500061b1401d8cef0502026a2b4d36124e61bea1bdc0a5014617dc2db855f00060dec2db855f000646242b4437b86f63e141d08dd48bef16dc2af8003270215a61bd8e608747000c84040a38146000c847817b014a0e8c677809d0dfe1dc40018d3a89d3000ca098f108747000c1accf2304da197a052c003014a4202140c6ff0ee2490c0cfd4091f09056e9218fa6814b000c05290a682b3000c0ac410580060d62052c19f014a17ec001908f04ca05ec922809d0e061bec3a2914f0ef2454c97382811c06346468a924323f250042748f970a96041409f8343056a42bc0ad85b313b502960529189033e157c0019037067b0e8ca0440a5a312067c0528003067a0e8470145318006429a1aecfed158a3e5a052c19f054602920cfc00301460d640018f230146067c001835d0abe4ed4317928c8a330994847426384c640da0cfc19f014613ee001835da11e09949228e02833f028c001835d033e017c8bf827f125a40da1aec3d11e46346c9464359a50a40da0cfd2851e21029605285b30846157c001819f04fe16c429b84e90ef6429c3b7923918b63e5a0cfc003211e016421991530e1a1d141ae825f04e20ac427d873e814b16cc0218423011e000c2cf864d2312067c42e869d0eae0c8c18a8255014a423c436835918b60be21acca4b06b213ee1e3823920cd067e28c808f0846167c2d980430d2e13ec052886d033e20047c3419f8006423c0a281d108ae067c853865d215d146621180430af202921ffc6bd047236a21bdd2730fad04c687885aa8147028c0988f2883b7079c8be413183b6108c2af808f01460dec098841686f7000c79142b38a4e0dea0edce450147028c0ed8519056614c4a3583fe8a6300240018c7d1d8a31fc2fb829122fe26d405c85bd0a621024227453180ca0a448e685ad10ca0f040f5827c85670ffca358eab07fe0acc6dc824100a631fc63e85f7006a0134911915d08c61bcc37b87270e8a42541a18ed912d20f1409d89bf0c4223d405c91e51da6064c48681671cf24ae405f88d2856731f402282b28a33076c28c83ff0b7a431414889b51cce3b340c98725034a39e228cc1db01460ffc74e932f083a23ec8d590950a3238c47e490df225a00c473b8241078e1bd228ccf9d007e48e456287771bd2400437c8e7687ff000c85542158e2e48320edc1db07fe085228ad38320f908565098214842f0fec50a4215842e17ec7bb8214842f462410b42938122186c38f88e90cee176c305845f0f3a088c2d585a90526223c8c784a288bf083c28d8afe88b3093c0f9866083b7076c1ffc68722d617ea0edc2171a56076a1acc35914450fbe1c48b2886b3283c1bb8a1083b7108c32a8003231203440acc3fb047a4972068c09100be25dc4ad804325460a4c0ac928f0356076c015845f01a10ade5c1854916fd08f611e8e02842f07842fd4215842a09cc54542158a420ffc6d541e188361954098c5b5187d028e00182b7014604c40f08e5128d63d4a0f0c00303c20854a3593811e22149c28a42158006392c72194090eee1be495492671b4507868e285688263097c00180090cbe04c429785f728d617e2098c00304be04c41ac41838a4e109a098d18d215502a6130903681470adc1f78f29056e0fbc12f80030abe3c8c2da841b15164ed45ba934b0c26028c29885f10a3216ac098808f009202a420b821703060b0c6124131856e0fbc72240a384be000c7918a8b083616d49a5855f16ea190c0f393b5009a39140479453082e028c7ea94450192116422d88d30946)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21741ce488d8136148417383f505c5222e5fa8bf30d4a2fc2173d0fd220a389c173910a90ff31c46b28d6910fe35ba438c3fb14fd1e8628f888087eb028c8c480a30a56297c17483fb0a42026c5418a6b0f422202094c0a30abe16dc9da80e502510a2e051826d05160fd22fdd1051d7e21fc885422b91062202094c0a304da16dc2af858b03ce14ac9f5841f0846026c1fd852110e217ec10081290f8a08ac16745fb8bf62202438ca5f10e1221e08c848891070ba452f851e9103423c75690e9212621fe01d929a900b2cfc9af83e08c672fbc40f414b949e18cc4028491021a424c528887f029520164028a4d06ee296a319ca0714aa27743198a8890ff1a9c52b837714d10e7652d8a6b15060e745404879837e07423afc75f2152142c85341338266005c6af914c90d312ec5694843869a219a390c72110851d4e0f288690ea521de83b953f19021adc55b4873950629e435a8a6a90e351dc16a486f85d221ec10546538ca628da436c5091dad21ae55086b11545219e3ce812504b6450410f85b08ebf143c3af486390c6142c28790d690c7437428690d4854b287c51a82a5148520fe54a8ab30d4e2ac240ac35d214d20467f890b1158a3e6a406c42907fa4fea2d1c8110b46203415288148ea751dc41f46cd8ea61fba27bc8cb103d0e1653886cd15610dbe00884f686db0db41b7838506f229621b7ca2906de28aa1b6c9e713c60db44f4485f8f3a0d3406e41a7834e2c823f1c7e3211d216e5159515147121665588aaf0d6629c2329ca2b0d6628e22fcc0930bf10e6e329909886ff15f42bd839b04150dae1bf836a90ab2f2c5db837717d5214e287850d1d9615447ac48519196522c8c845d1978217445de484b95ca2b7c571837115c10b8e55c82e3190e29ca424c1cb271e074a3b4ca230ed22882422cb5b15d22d1a1e0c3c102c521064f68ea0907b00ec45e483795021a94542483593f2277c4f84805900a423a1bfc37f06e6500a1bfca4906fe2962418c5890b16102c00a482d862e075c06e820e905704ac50f482786e62f2a411c0b92455207e13b82970b59203e1bf836d175d201684990991007143453c43839496236c1b8838314911feea9f8ab28feb07c40fc802b08161632109c213211d037609280dd04b50ef61e083bd0b5903768a080dc8fb71fd43ed8ed08feb05ec0b790288fdf3b2488c929d1f891f8e3f18ec102f239823f1c17b02ea3ef2109d53d04263b02052cec1014a3b0a3f0cc1318221ab45f147db82e639ea329cfcb1cd605e4768451f8ca62d8c28f8bb906e62f323a9d2a51dae3b441738dbc871b1d4c1c68bbf06fe2f921c6c38d070e2ed23a9cb67171a0e0c5b8468784da14ac100890b05a9194e1e28bb116c517ee5168a4d071a0dcc54187bb14b5028e051875283db149c0f6453f87423c8a19dc91126f5028e04d9035014610a442340a38bf6028c04786390136427a051c09b014640d2159c65306c5028e159809b01463802159c5fb01360acc19d82e50a7e00cc34387db00662c1483f47db9e6207a6293823704c207a2343cf3d160a41f229fc4230abe023c20b86ef0b6e09bc9da853e86770acc04d833a88db11b4a20433ba13a3c8419d909e8567026c0518e010bf6026c34386f505651f4e02091fc8a7f14fc3e947d78d821d9498947518ea22cc23e9c58d10ae33623e6c17919811d4e04d909a86d7289c514836b14551d465a486a916951d361e3850d12a11cfe216802f0a12490c21f932d0e731e343ed94588e5f00bca8c472782e21c5e25689388def05ec7d7433b80a20cec8b840a3813640d437b8717084646ec8c580a28e471dc4a258e9a8e2f026c37b8e9500be45fc13f892d001241fa0f6c1ed1acd1bde04d909b013640d404d92331e411bd681a908d04c241fa36bd2431f291b561328ce28d93390c7278e550d7b0104346c52712ca2e2a342c03b085a15446578cd28d0712ac9ca417782ee178a2aec52702de1572330c2650ba5197e0bd94108c6f05d43cb454d885a1532317c1790bc518a6647904304ca412a310c03b0a4e485c94292a50ee243340bb81710f223e947fd9441264a433a309ce4924663a0a2fdc09b206a026c74a85fb0d19181637f8771242d180e43285ae8bf7099c84645f983221d1c40245f7885210b47a343f5849a011c38a8930819f033c1fa45e38a1615a62558cc089bb04dc0be813c88db1e3c3d3846c827b031c09e80470396312c0d184dc8acb12ac0bc843c86b30d647f3453f8abe0b0c20b428182f605c477d42518bae178a0e4c137008a05f4aa88281068a09440e4952f05a513a68e080cd00550fde5dd8c911dc90fd620f80ad830202b215cc527038908e611c826105d60ae21d1c5870737186c38f4359958a420a162cef91e6a0544771419fa9ea3ef20acd14f016902b625c9200813702b40ac932b0135056605685b70006157c0ac826d058a067c725809105224bd404d841f18c218a40f39226833f000c0568159058a31d4136855f0136107c63093eb1d9203f430c8ec3083e489c29482a313ea4fac334863701ca129c999819f24910b161628003015a0d640ac42c5858a05621c9c6fd26c10b1605682a313ea000c04d841f244e0e4c253839b26660b14231876d28710e6e29092a502ce2eec65b9248872703940a285650c5614fa1adc46b1dd1) (ReplayFast.packedGroup 6 0x102c1738047040a091c0f78b21229a046425243b181e2052c05182e70cfe04a443380f10b660ed407885b30abe052c09482e70136097c051827104da22341d893b5008e13dc1c181f9093a20aa1d8c5b307620ed634886d88763028c13685b30abe4ed402384f7070607e468f432383221d1c425420786460ed41d88602829703c4051812905ce07f40a580470b660f641ee814501de47d2102c5b314620f741ec80a3008e470490f414b813604a412f80a304e2223410280f10b6654341c1412981e216cc051855f0b164f6c9da81e702520b9c0a5840b02ba1a2ca22852b251a0f7427491c112160324103414b814603c42d9858b27b6102c2af93b503ce0574345944505ce04a494684e902961b72274cd5f113907ce023824f03e613a4590449d893a18d48fa44799d723ad475b8e4908f239ca2c9d2a51d4912de2d18b8085cf03c416cc5b310e104a605180f10b66157c9da80e50251052e527834b01924704103412981e216cc2c593db02ba232c04d842307be0fec2908c61043a2202078c0f1014604a4138814b083e5082094c0f1083e157c05182e705b212dc2c4814b00be097c094809b104645fc63485a5251a050c31283e105c512de20f8655096e14a4295857917ad1346865850d219d0b6605182e70252026c078825f10461a945e7841f0abe18ec3298c510ce60b641e2825f083e4d142c9809d0e061d1415a84d10a5615e44328a5f22e919ce54a868505d20d443398a508d4b03c409482e7083e157c04d825f0c76194c1e38a7514da1ac43538a7314ee0ba442e83828bef051425244d18b26027426886fb21ee3d0c3ff900e89a317dc26845939d2a05bc0ba8f7288032b741e3885517d621743538bec85cf03c420f80a30136157c2c885290a560b9c078841f0abe16449a5809b0d3a164c2008721111e026c09480f10b26157c20f85910d3a4d2c20086a48d0b20bc44787f08b27157c04d80f1083e028c2c8869d0a5614a49a5814b0b260b8c31391b511de167a155cc9718e21a146b240f181464624078422b84560aac3a840f18296028c078885310cf157c94683e70afe4ed2429c0f104be026c3afc8230e92194c354865d15311aa687a84591d6d1036752840d21991a0e8658ea524c220ca329d08f1d5a11662fb85d281e3028c0a5809b01e2344c946422b971e2dc43548b8c81e308ac0a581290146026c078885d08b2162c1ba840e88b31d7c174845d0b46194a078c09b01460d04078804708b21a0c27e82e908ba1a962d186a488b3026c0518341008e1174171814508b1103e023840e8ebf147c8478ead1e7a168c2a8474990a62b7475a90f719c643d2155c2ab0e9113f62af8211112a13f2341c55f1a1e274c0ff88eb0b61168e433908c88b3026c2af80a305d221bc108860f0a3646cc2d882970ebe0edc28f8ead21d2424c3418fae845704a4051809b0abe14a4295822b04be16142bc81fd1046116432a889b16e91166290863b11020f1c5388a1f14be2f3c43291748457028c0a580470456024402f80b922fe31a405b85a30c4e453422c807c8b47052c11580a302ba0f9a115c0a3029604a44548627045629741da8017113a0a5c9a5859f06ea168a00bc04706520c5c1238d5f002e47d2115c09b01461484295885d0456157c44f869d114e194a44fc0a30a52011c44f889d048e487a454c09b0252028c29585210296157c0ae869d0b261a94453c86711011a9651b8a390d4a28ea2c9c04728ee213c0a4c593029249ba42ac3c710a92276432889c90cf219c83f489f80c603ac44ec55f0aee04c2433c2651d291a7687e8ebf0d0a3d3231dd0cb1d4a1a14798445d9d7e27b434e43f5a20a3afc94e8fba838f1174443415d8abe15dc5ba414b8252157c0ae841f0a6a0fd42c4814b0b420fec41281630f3a22720a5c09b02ba0fec29a841f0abe0fd42c8825f104620dc09480a302ba14d420f81dd0c4a0ba431d8a5f06a217642ed860f094e355c1f08ac9038e070c9ab814a8c77028c1fd863a904743f475f9539221514d68c480a287eb028c295852902ba0fec20f812903ba026c2af83f5104a111c31391b5082d111e45282e914be009a1fac52b0a52107c173c6551a2646d20aec3fb02b90b6675c850d1d69057616c83f502520b9c22383b50eae17a403a8457179e057203ac58b0b4201d2223c2e705b2028c2af83f50bd604a404d88a5113e157c223834d068a082a223c53510ce111c41148a5906e228e87e8ebf1c4e422ca2a8f4c873b0ed4313858b0b4a02f41b2834d13a50b9e16c839d05cd227e12f88370d390b9e04d812907ea0b9c16c855f113e228631d80a2913f224c540854f042d224e1a38866912344ec59e488da11e3ab4a9c90928d3b43f48828ebf2216224484c42d987f60ba4051855f07ea17ac094809b1126217434e825f10020b6405c8907281a45fc13f838311190b66526838305b2354479e908f1d5a43a4849873f1c31224e1fa81291126297c2ed9187179e150c44eca7b042e152c53e489381460ba431dc1dd004f2a0c5268a8514d618ec35480268d3b0ba4437820b0bb21e7434e489182f610a41d5488d9d5a41f448d8e1885cf2ff45ed82e70d522ffa445ca8511164d945ef43f58136148417383f507f621c42bb888d104a20dc447ca5d0b3d20de41b8a82911b0fd41fd888d073b)) (q (ReplayFast.packedGroup 6 0x14a4295807b01a22dd434a93b5288a007c523867681031344341407b8146026c015801d0b0615d4040807b0b020314290918901920334193924902ce164c2d1882311822232066c5750b0203149a481450aea22cc2c1852b08e62ecc43286ae819315d42c18521110211742d1874911821a0a062c55f0caa076c5ba4081813600ac00e85750146160ca23807b813600ac00e807587f62db2015c2e51ac10076051855f0056007403a85b30d1e2fbc5ba93bf00f626dc40f40758136028c2af80c90bd603149f58075005600742c8928f0102097c2c483c50c761a740a280cd0462093c22b8375056a21249af87f10e82059c91b80f0819b007405180c527d6157c064802b00ea026c2f5928f0d3a02045e78047243e0184a068b2b0ed21fc4435854f156a1a9c55b40cb9d5a40140b890e8819301d4015928f014603149f58075003a00ac04d855f0a6a04a434e87cf014614ac294855f03ca091c9ec889504b216c434b80cc818b01d4015928f014603142058075008e007401580cb0afe101c05189470366103c9d780c8819701ec2af8bef0b160cbc22b81d68193527459040c58816028c03a801d005605742c286270d2e1a54a2280c501924a3c27440c983e6011c0fb8345021247d2062c0a3081600ac0ae86970c4e01d434a944503e6007429585770b0a14a4023855f051616ac28d80eb03fe0824064890a80f716dc136858a80eb028c00e802b0abe01d49f5807b018a162404083fb230e2244a4340c5812218e4051809b0a42046203dc0a300ea4fac00e809b0abe01ec2f5808107f62a0c53c8a810d621a72040cbcf14be20041a885db29a6455203dc3fb019501d603a8407003a00ac05188710aee15fc0d8839d25fd01d6051801d00ea01ec2db918680f7157c42f826d057a0914932858a80eb0fec21180a3013621c42db80c50afe082c174807511490076015801d0b6638ea00ec02b037a157c0a585b70056028c3e78081003a037403d80e5a75e074206ec55f029616dc01580a301ba03942c887cf0102097c04d85eb0c761a74322801d01464ebc118809b028a23940e6848502ce2c849af899b07c60a9c13f82af0e821d1437e909d0f2a0274a6e8eb4819b03342fa40e58296028c00e80810056101c0a28947036652542428b208103020405180dd003a026c2af85eb00560394322869d03ca18e40f2841707c605140f382e303a21a5c2fe41e785d2125ca03832300ed03960a580a301ba00742bf840e8103028c00e80dd0abe17ac0a585b701021f3c04d822104be046c01581e50c72028c06e801d01ca1a5c4454081808e0ba4a068080829700ac0a581bda51e00720a5c0a301ba162c136825f0abe17ac00e809b0236052c12381310a8621642ed887a8297026c051855f01ba17ac2c4858b04be09b408d801d0816011c10281d6823743f47a685511d7d03c675a850f1d6d03960238145274e319c17982f505d21d9c2fb40dd803a00ac051809b01ba052c02f81bd0122011c2af93b516ea1a54a2281f30172403206ec09b0abe03742bb853502521d4c34e40dd803a00ac051855f276a2dd40f38695288a046c01580a30a5214ac078809b0abe03942c280dd01a10396051802b0abe4ed45ba8695288a14a429580f1003a4d2c20f80a32716157c9da85210136039427483f5040b0ba442c414b8aee344c2994129814614ac294802b0136157c20b86ef09760aac434411b83fa07cc205934a81e3157c047842301a10336127824716424ebc8e0914d090e033408d40dd83ca1a7200ec3fb01ba16dc094879d014603c4015801d029615fc0fc88a10caa06c431385a509f22e641b2414b805606c42db879d0abe34bc670814b11260d1c2d28364829734bc051935929be169497f41298056037400e80f1029615fc32280a30cce0d9c32a855f0bd6024431c809b036204a4174889129be4f4c153827d04090a9e34b83c2840b064403b874715ce2bcc1b88aec8253007401580f10252028a0a5c0a30416274c174889122fd0376051855f01e217ac015801d013616242c5840704be09b40a582310f3a07e406e81fb105a0d543e485430bd20d8c97f85a729be013c1c18e1924b23ab20a5c0a3274a0ba4094d40d264103c6051802b003a024431c809b0a4203c42bb81198a66313c6b28d691aee00d42878d4481e300742af80a30a520244015852b01a2108c2c280f1013612da078caf127b20b5200ec3fb0146026c2af80f114fe16dc06285eb14d629ec00e8a2d0afe1a7431d83c7211900760518a8314d616dc0ee855f003a0ba44498a810b4a1acc51e82a7211500765418a6b070e293401383310b4a28f41cf801c818b028c8c48577014614ac29485b70056077404d80c481e3028c04d855f019617ac53f821701d215fc439869c81d329ec10582e90a9e2a02065c0a30056077404d85290a5629fc2db857723120316223860d104a167a03bcead21d2490c7d7402b814603c409482e7029619fc433855f01e216cc0a5858907622fbc9da840b0cfe028c1738047025209c408c80e903de2c8403b807b0056198c06580c51439075ea0681d681d3157c2d9826d0b122fbc40f86c7276a102c02383dd028a47040eb81f51062071c25180e905d9075e17e820f03fe075c0984119876203c42af85b3014604a4136814b0b122fbc40f86c7276a) (ReplayFast.packedGroup 6 0x3c040855f014616cc02d80eb0b46223404e86db1196008400785b32a3601ec051824f013600ac04e86db0d2247042af805b048e011c00e914d107602fc0fc8ad50fea039c1b640bf8146003c2d9951b0042026c015807b013a1b6c3488b2100b602041238047029607bc33181d0813b028c03d8021048e011c040809b0056007400785b30abe189435f809d012244fc02f92f50b522c8428d866315490276051809b00560074007805b004201ec35f862d0c4a091c02382310abe16cc07580810cde037405f86c10fae207c2d4827f092a12349f085370a360b0c25f83d3018a03e40b38e95013a22d438140c582261d1c209804f01a102fe04d80a30056003c2d9801d0102016c010807b048e03742af80eb0d7e011c337888d018a1aa4072814b03de03a409f9551027e195c8c9810908c603ec07c801f017e071c0b3810d08f237440c991e30a12403a084c46d1d6a084c3f240e983de1894023814503a2074c2fc8663034e0642072c55f03f207c42c6840b103e22241de85ef110e2c3206ec55f01d6168a03dc07b001e16cc02d882a81a3168c84d80d10df61e3404e93c71c9103468a793e31e4101ee04d80a3001e016c015801d0042011c35f862503c65034527834b238204fc03d40c5a1ee116475c407b801e157c2d98d370b5901d60b98e7280b7028c8c4800f0b66026c015801d0102160c2d18a3480430b64007401782f61eb2007c0a32312026c015801d00f60d840518017001e024402d86390b4601d4010857d018a017c2078d0b22fd03161fd918717062df42a78b188043026c015801d001e005c048863900ea028c03d805b06c2157c0de83fb0189003e00b841f00f6028c0688639001e008406e92271009037631c801f013600ac00e86690146157c2948575276a2af2068c09b0056007400b8669083e01ec1b080a30eae034491380dd0afa168c4118a3714761aac51740dd813600ac00e801700f6107c05180d1244e19a43ab855f0c65034604d802b003a005c334807b0eae157c2ba8b74802f005c06e928f0146026c015801d002e024406e80d100f6016c1b0855f07f603142be857b06fe195433381db024a1e740f384bb03650376051809b0056007400b80dd03e606f206ec09b0056007400b8075014601ec02d809106c2157c1fd80c50af6195452e884306fd031642f93a480eb15d42c080c480b7157c2db826d0522016a00bc07b013600ac00e80a3002e0204072804701d2037412380750afa342c1ba87e70e3e13f206ec0e9008e03742be857b03ed0376023855f17de037419781290042083a074c55f0aea2dd434a885681cb026c04080170056007403d836101460fec540882501a229ec2a79187142903462af85290a5615d42c080d0802f026c015801d00f6020400b80750afa168c22e8749145d01d61a6855f17de0f8200bc0170146026c015801d00f6020403a804701ca15f44e9820b117204bc03e40e5808e0d845e78aff08be150c066c5e90e3d005e04d802b003a01ec0408575040e260404d802b003a15d403d820726920204290887f0b06028c03a80470266005c03e88650e2a16ba03ac36100560fec540807514f6153c10b834d024a1e748a093f48103028c362810880f7028c8c4808100f6026c015801d0146033420f8639244e168c04880fd0235033604080e9251e028c0748047019a020403d809b005600740ae857d0af607dc0fd80e90146026c015801d00f60204066804702ba15f42bd81f70f960394313887683f735dc072c14501c907de2af820b041a185c3e7802103b2037c33d415d81d2033404d802b003a028c2af815d048e04c411181d78bb617a433b415d8146026c015801d00f60334074804701ba097c08d81e50253157c1d181d681d30334040807b013600ac00e80a30abe0fec094809102ba29fc2be857b01be105c25d80e9024a1e740ed81e70bea4d3c29e913b170e4d648bf41e78afa176c11185a3056e2df20edc31b0656096a0d9c5f5269e14f489d8b8726b2537a0aec2e90f96182c10586770b0e199a094c3fb14d6228c438857d01d204a43e58a8082531adc53c40cd80f6028c2db826d02120934a48820b0a360ba457f408181464624051809b0056007404080cd04be15f4446825f104607e43e5887710ba4fb2066c09b00f6028c094841f244e00ac00e80810f96168c411841f0abe16340519227013600ac00e888d02ba134406683c70c4e1684470934f235104a604d802b003a020403d80a30abe04a40d9825f0afa161c0fd81db0caa4ed4946829283b7208c44687490d060f1c53841b38252026c015801d010206cc85285a303ce026c01580a303b607ce2bd83e683cf1f2c1fd879d17062dbc9a486ad1709076e04d802b014606f62af93b5251906ce094809b0b46208c446874902bb1a0c1e38a2a8297157c108851b026104a604080a3049a04261fd85b714fd02060519189010103361e38b770d562dea040c0a300f6026c015801d021215f410582e9019a03a4023820d0a36168c411888d163a04a41e3808082532dcc2a58b1681d30fec0748a1482330efc4da4109814601ec04d802b003a21c441580f1808e0ba4442940d06ae01f2075c42322d90376023855f0b1a343c4e9840b068207fc09840cd814616dc064c26d05a901ee051809b005600742af85750b02))) (q (q (ReplayFast.packedGroup 6 0x3c84782670d46107c064852718362e5c128858318520ae40b3817507123e5c3d18bec81e3034479180d101ca50d470140e784ce003c15c817519da3f0a072c6a3054627d401380d1206d037612f8a451825034600780c50d460a8c4fa802701a2424c81d8267057230d40ba8ced1dd9034601d868d0a1a00ec0688f190eba2072064c64b0d3220a466740c5819203140078ec31d8e034634080d08193031435182a313ea009c06490612226423c0bd87968193031484780c9214d03460688ab2819300ec06e40178cba005a062c6a3054627d4013800f018a03440648ed50e0a3a22064d2b11d1a533476740c5818a1a8c15189f5004e003c06880c921260394215803b2162143c32f40e5a0e615347b140c9a56201a4064906d0a9a1b7a064c00320b6032487540d18d4652ac34c8829291e176442c887b05a503261338ce2818b1a8c15189f5004e03141e280d10d46003c06487d30d4611143c787950f221bf43b787af0fba03943648e811b523a347448e87006a4ec445586810cba153c35c40e5a7ca4d84257825f0a42162c32b86bb01ca05ec834868120d90396849868120a503760bd865d16c10316351800f01ba031442c40dd801e1a8c0848385110a1f2c18b831505420b4a068ce030a7e40da064c8c70a1a143c7ac83a120d102b688b846b1f85009e8c48027019d020e00185a2804f009c04180ad01cd031641487fa815b02b43e580f0815b011c2c1947702922212041c0c901ba020c0c5880902760bcc4244083804e0374064800f053620a40418583015a422c84c80e501a24fe43ce87bb27d902b60078829018a107c3fd87cb110a0ba417e8319062a0d5c05688788107020c4208a34810719c4041886f0ff622e48c3820a8107020c06287fb0f960ba4152836b20f9044e4f289e706e6278a06ec0c9004e044c2c1800f053620a406e80e50ff6182c3e582e90cee034432493ed20f9044e064800f0536009c06e800f105203143fd87cb110a0ba4152831520fa03a63dd836a81cb0d848c3882a81bb0a6c84580e9215d0336305886e819309b4064953310e1032601388b304da003c06480e510e1032601380cd0106037484c826d0192089c1b540dd804e04bc06e40e7801e04a2072c3d5049a0394aac82ce81bb009c066841f04da003ca23811301ba16342b080e7127a22fa073c2cd0416343c19f833315a9037604185291166003c136811301ce0b3412580dc810719a48c980830f75039e007826d0a5222cc0899247067e0376338800f105223b43f08add01ba30f456a847701e62d3206ec5d1101e209a066c12504da009c06680dd2a6642bc066836107b609b4007882901ce08c46858133148620e4559842b268616643c68733216e12ac85e40e784162bfc30b823481bb09b400788b310ae178406e80e587aa0f6c07240cda13209b40079447022642bc06e933502960334118813326861e3c37e8e0d023638bc3ed80e682370e6c07340cd8416033408d414b8c92464c3dd871f0772082c8f58231073604cc9a1878f0dfa3834073d1431d41037685790990a42215c07386490c8e38bc3ed80dd1a8a00d470641339db63da471f803b28b103161b080c4824b009c092812f801e0d84094c82901890496136800f004e20a408987fa82370b342a38afe82271f2cab2888481d7445c285911a81d303a452182871e5903a66948edb22663da48978da10e7e38fa068ca1f14e20aa45214027801e009ca55883f019d009e01380cfa14a000c857402790b20344013841f001e189414d80cf195a189420f85290a5607f42b891b503ca105a067c00f0212107c2c5858f0a56033c08d40d184da511c43840cf8ac60d8ca198083864e033a013d189004e020c068800f2956031407440d186a20ba452f83e10a560ebc2c5825f01a2298c558837714a5020e0078027295609b42c5852b14be020a072c24d026647d2041c00f04da162ca2e85210106039487e94b72245039600185fa8107003c136858b28ba020c126811281070fec41b4027a312020c01380e481d3422c22e800322464b847ab40e584da097c3af800f10b203a4001908b1c5a448c4e58ec8804f09b412f82e9001e077409283bb004e03ac072402787f6009a092c38301a3423c001888c8107020c068887101d32164072d0a5020242ba068c58b288e0fec041800f28ba14843e28231044e034491787a10a3e000c84740d197d20392041c58b0a56003ca3b884f062e0c540a38125001e162c295884f062a1a7c18b947705d20dbc2908871053e011c104801b0106125c07d80d101d208ac1c6907c824b0a84166411ba8ee220c84c907d15ba08aa089d1750ed1043615991910126105a084c69f0d320c542ec884e81d72a54074c40110c5039e1cd86cc81cb162c290909907164a946de89c71ca903764638035254a22ac76d40d187ea04043f740c5952a2abc3558ab2818750cc42840bf812a0a3a051c00923cd004600881c680570c7c015409d81124c8a04dc41f0d95020633c822c800f14a4003407b883e46a203ac2df0185016e311915a80570ca40da40218cc606fa00ec0cb02f601d2007c01d001e026c01585b30146157c9da928d0041007604d800f0b6600ac00e808100b6157c361863280b7008400785b30abe016c9da80a3013600ac946405b801e16cc04e924f0136) (ReplayFast.packedGroup 6 0x423a07ad23924325182056c0ad1d4e3b1c75a92e11c9502b6056815b21a902b613280ad21ea490c7da40ada6c21bec8a7883d01ea231405640f586b63d3a05ec00f0f0a051409780f5017a435c88d8ec32226407416d908f02e200ec04490f71afa099404f86fb0ef21ccc2ac855b00b7476c944883d020e016a07acc7519ae35ec69e80f302e2118c8478265107902f6097800f01ea06d48bd805f02220f640e189c301790446022809100be18748bd814503a206bc0d59231164218d434d825481eb01140a289f70396074c92b83d9238247d407a8731124d03d602283290222372412a929101ea11c410092810fe906d61098f23036a3a9c76392e11d6906d69b086fb229e1ffc7fe900f118a4082097c17d027a18ac3138c751af6423c0bd812f1afd04f661580c702fa01140a2813d24ae49f20d9d0d900064342094c129034f42040cdc00320fd04a64e08f29215604a4704824102e700d4a2c4129814a04a485584292376057600194eb1d75052e0018ebb250a41620a4c9c10267000c790412f95fa2be42768b02825342cc0528109215504960a292570396074c1ec91c123ea17fc0888b208237000c84e41098a122a52078c179080903ae0be81ca81cf000c85040e580063e5206ec0031d29036630487628023009400840a5814a42a206ac0031d79034632586990c9a105a064c41f00764f949b0825f02ce162c66c9488818b000c752402d805a42a401680a58006427a01cc16f228500b606280a50072035415180d10d0200b4351800f030246ac3e18cd107762c0c84783c717da0bbc1d783e117860d3c0648ac301b23982064d08f02ea3e5a062c0a50072035406886810d46031484783c7001e3a5c7f68a13031a3e5c0b58b0329562bba062c0a50072035406884350d0200ec00786a3083e423c13280c901123fb4258816f013e1bec399855715661a7c91794ab10520c5442a92e50b11029606a80d1211e0f1c062803905461a0401686a3001e03748d58ec1014a12aca39865d0ffa1e9caab84d302ce1f8c231837b027603e41dd82ef17d9037634090a7211e142ca3987fd0f4e555c1098a13151d031601c80d501a200b434086a3001e426c55980c51396380a06ac0d12102034401c8681005a1a8c0078009211e0fec604922f295620a410e40d18072143401686a3001e03443258829018a035421a80350006334c2908a010b16097c4198e9481ab000c70040d1a56200e2064ca45172d031634f948f035e329201cc07900e900b601c90a9007200b406280c90d02055c351800f211e0f1c068948f044a2fb2068cba929562e8a064c02d00724202062c03900eb003c856403980723c9c062800f005a00e403a82870536290a062c02d0072421203ac003221100e601c86a305ca009c286842900f203148dd807501923c7c1e384430f2a1d147848261056a08dc6df40c9a3760634214850d050e032422187950f1a1d148a780b32526064c06883c7074a0ac46ef825f067503468dd8dfe819350548f840c580f200e435182e5004e01d406286810852143422187950f5e3c7ca398f24818b1a04214850d050e110c3ca878d0f5e453c8f89293108e108c06294731fbe48d46fa40c59be233ec7ec4075805a3c7401686a305ca009c01c8079206210a428684430f1a1e249bf80751bfa33ec7f340758852110c3c7876f0f2201040458051262e25e4669945901aa066c0cc823b0466077c3718d0508aa01d203cc00f0006428a01cc6a305ca009c01c80791c9e48cc7444079805a1a8c17280270072003c03c90851e4e10ac351828720764a6440c87030e8a1ea456e4079a0e648cc7b140398a1a10a40688039246620647224039801e00b435182e5004e031403c841f0072391c34084290a1a1a8c221878d0f124dfc7378c131052314201cc0d1001e00b435182e5004e031403c86810a1a3c7401c841f0d460322068c00f005a1a8c1728027018a01e406880dd00063a0a06ecf0908521434221878d229e1e3c37e8003050e18a44b040d180f21a04286841f0d4639fc785803b0193037440e40c58d460b94013802d001e0314064842b2076034479b8e4f1eb2143c40c40d1a10a3a6c31f90b0819343948398ed5224e18fc7b140c58d7a1a8c17280271e1200b435182e5004e0314214850d001e032414384430f1a453c05991632526000473e81930a1a0324340881d04ca1d6c0688ab3245e0cdc7ec40d1800610a428694431f0503260019042818b003c03cc6bd0006416a016c0c508464cac94f918b04de059c0bf802d2152003c03c8f23086a022c7cb90a70956142c26a4079a22e03ac7aa902105fe3f0a016c0c508461a8c007826f148a4a7c0bf918b26560a8c4fa802700f200b44089092805b4b4c016868c80f31a8c03c81670a1a03243408c12819341b42f18f8c818b1a8c15189f5004e031417080d101ca1a8c15189f5004e031420f908f1d0a39841758ec3001e3b1c34086a30192149c60d927b17850396068800f0d460a8c4fa802701ca010435186c90d7a3b5490b876d0ef2518475c40e581a2031435182a313ea009c744850d001e3a34340841f0d46032460940d181a2423c35182a313ea009c072826701e2039c7a8940905721db40ba816f229e3efc80e81c921ed039e35182a313ea009c06280d1211e039407380f10d02)) (q (ReplayFast.packedGroup 6 0xa435180e38b9a003c2e54029a156003c0a2800107a2038c02f80291d9231d47638eb5079e3a14084c0470286487c12380ee8053038c02f90ab0052011c90f82470a320422079c5d70bca11ec0794109801e00042e5805f0286003c0a2800107a24da4109883d08c603cc077c90d25863292014d0ab01c60004131800f27ca1bfc3b880ef025e0424097864f00520f3c7da4109a7ca1c0c3a286fb251e003c3c2808922f64da4118825d27720424157412fa1ea0f3c82f410985b61ccc2cb8a931466132c2be8aaa81df502483240e39d2e42ac28c8f232136003c01190ac8187030c78880e320c9030e0618f55079e3d0a061cf7101850326942906280e305ec41e40018192066c02a8001005a03248658055251e003c86d815700e23cca064c055001e000401680ef251e000c14d8a4301923c82077c055000200b403a928f1e4501d602a807525c2426a071d2e120a9030e942906480ef10b42148e4e80ab039c85540278006184a000c001025e0152000c027000246ec02a928f028a4ca403b800f0846462462d829b01c60b14056c0c3015a3d741e78f12815b02b41e78ef51dbe2b1478640ad815a3c12071c0b30006290c064c287214502b67788ac51e8101de013928f00aa00048dd80ad00ee0514994800301873bf47a28ee7158a3cf203bc027000246ec0568055028a4ca403b80b3800643347fd81511f4901de02a802700020514021928f00ee02cc14384811486013c69b916f243d02ce001910c80ef051499484eb00d21a3c2168a9513b62acc220878f0ede030c53183a70fee1fe437587b9024648e4288400180aa04bc02a8003000202cc00780271d4a434c9a193a30f1e1bf420693608003015406e8055000602cc013928f0002039403b924327463d1203bc42d0006039401f85cf278e09943c780770dfa1dbc33780c88003009c99280550166003c94780010197000c7a58efd27464d0c7a2939b0f1d000600193c70f1e1bf40718287090246b4000825f04ca02640b3822f0195038e0019017061a4d8c88140b38166066c02a40e1895a03049068cf509b203840718b11066a1d64375935a816701540138003251e3d24216815c80ab420402a80270166108c8c48c5b001e423c947829b2376010c0d7813d0a76055c5d3854504ba018c90f40b3a15e01548dd8027015a429c0a29329211e3f04562901e815b0514021808f1676462c0c4894700b70284092827480ab01548404057a3b2167202ac02700aa04249478e4b1d6a003c9708ec680ab0424013805502ce015c259908f25aa072202bc05503b6009a02ac109004e0154857908f285212cc04d846f0cde03bc13284fb1a2e4a0202ac109004e0154007928f015901568478265004e034c084800f251e06d4947811500ea015c02a883c80af43d40118f4e80ab4a3c02b803b013e1bec3bc914f0e061d1404484ad08d2119402a873280af10e42188f4280ab4a3c27585590ab6015402d8f4280ab156c2ac82870046458c0598d6300ae01540ca87c128e21c420edc213264a1f8a0e4c16f02ea408c9928fc4836b072499281b4821343640848ec5211e0994013928f223e3d4c01190f88393408480780231dfd06d67e18fb500463ba2084c027251e1a2408490af1a2e1a3c853935f06fa207a089c7871371042601390af1a9a042406984c7032204240139121251e1a3c0da84110f0e10546a680c304f2423c06984c70fc61a24212860107ba36044dc86310da62b5408941b5903e18cc1de884c82133e5c26390d9004e42bc2129325008a051427580690426423c13c81b5201204220dac689028a4a3c0da8d37052e0c7c18b821f23e906d61c0899303861054300410995ae2aec3de8512804f06d4094802708464a8c0b38c5b231233ec007810920fa46ec84181bd06b23ea43958f7e837b3eb40de90e4822f14242b241098252003c0da8027084646ec62d8109022d06fe7f487ab1f25042621191bb18b646240df9093021207220dfd1bb037e072684e83cf207106fe0728003037d071e25684ab202506fe0f69034822f045c0019102822f000c08b41bd8a1215a20dac129004e067e2118c5b19f6067c84741af9f6a43d40f69054833f46ec40a413da22e3f0c0f6906480bb10b4a95402780ba009c097c00321490176094805d004d040600190cf1f4a4334a738ffa817b1884821405d817a19bc9a2830d00ba3a5205ec0bd025e0404752412f817a41f40078785025e04048678fa5219a14242358564825f045401d8089017a0514007806901a604048678d39219a434c206850909563134560812f26d902f605e813d02023ae472f8ead07ca3ada0adce691d663b541f28ece827b003c3c2814500d2034c0808eb918e23adc75e8c6f18d61424255813d003a2b044d19319087a04be09185590ab611a4232871c817b003c3c2803b0202041c08880bd025e14243309092825f5044a2186f6822f44247dc83e521d50446083801d27d1041e33090e8817b003c3c295112989009e09480bd211636246c690fd001e448c1e79067008e009c02f8143022d02f605e9081211e3a5c20f866f18a24d1408282650cde107ca8182fb038902f60a280bd020e064484781cb032604bc08890d51ffa2b147d3412f9d8239d45628e608223423c132819f0c9e3e5a083c0bd001e4da4056c7e3015a) (q (ReplayFast.packedGroup 6 0x3c0778e5280eb01c402d8e9d083e014403b80350882543c3c68463229e4ccc74d92411cd901c602d80dd001601c420f843b001e12cca83878f26863caa038c42d0016107c259828480b710ec0018071087627d402d807501664cdc8d587850006071c073842304de284c94f8167213e000c01a850925363304290808d1ee502ce001910122064624382905680eb01d4059843b001e3ca2059c0d700ea016c081843b001e02ca081c43b001e062401a80ad07d2118c09d93110cfa053206bc075000610ec0079100815b10b401a92be80eb01d402d80ad01ae3caa046c43f011a1e3a080c17f263d02363d384ad25e6023206bc42b006a035c08091890c821c1476f4101885600d43208eee81af284c79440ad80ea016c0569189238a02ce06b880a815b02b450980d7247202ca03ac05b2166462403a8f5d0e0a3c4a03ac3a12071016e03a805b13ea037408081032486000c99b8fb9221251043c786fd26c22c4c00e410380064d0c3c786fd26c205ec8464101a16642d4001803508760fec9a18705115629fc3c890570a4217043ee826d1a12441465493210d3e517c87f405b8202040c85a8f2b1a52490c21683fd0e5e097c02d8105885a00d42208cd32a1e05cc076878f0a42118c118811d015e1bf46878cbf26c20134336405b885a0ff486381930742490c67e8f8d00b60b2409d907b26c2059c8f7410381aa0406001803508560374044800b022a4d0c38288ab0a4614942e9878f2a1e148437e876f26c204040bd846509921cd42ad82690e761bac3b08307061e3254a5280ec82033d140b384630856174c12f817301da08c408e80db2072492c7cc40ef8e0a390a072c051085600bc9a1863d0f1a04748a792b50395032e0d48d5881930cfc16540c5877a0082061d30d28c102f61b18651021902ce9058f7c815b482c81e40a1897e0a5446592fe80eb000c21d8071801e428202dc02f085a143ca6e932d28861ce2013c30926160e52002c70f2a8d00060508075000a000467d8a13210246ec947810080030014748800101c6051400280750142003c02f83d100b601c4023814300fa091c683802680e3001483e800101c60284337841f18a24d140388637206101c67bf855d1edd016e00080e3028a001402d80a1001e01d402f83d100e2011c0a1807d048e09740568d43004d02b60a2805f008e01f41238143022a00ec044907d251e01a40bd80ad037a02cc6a38026816712ac2848c4d02064db43e685590ab611a42328fa50e9614ec38d8123157d02b668381268147197486f407580ea001402d80a323760312051c0a100b60014051842319f6316c05940a380b6001403a80c48143016c001800521a101d602d800520fa00ec78e842d278e543c3c784630dfa470c04c8f9102de127a038c00500b6000c05e405b800a4202013c14501dd001602d8027000a46ec06e405b804e00148dd8e9680531c2423194d4804f009c01489c1001e017c023921f048e028a014c07100b600a401d8005237601d202ec42900b901d60018f4b0b463eca038c05b0052001400080e30b9219bc2a8825f07e62b2c9a1405b8052003c02d80031e91016e00280292376003c0978550805301d47914027800a46ec01480271382003c02d8e7d047233b472d4027804e3a5a014c005237609cc00080e300524a3c4e0800f0cde1e140658263211e107c6288ced020a540c0e285211a5d00a601d80710006168c9f28605005101c6061800f0191016e7568eb3079e3a02014c03b2a323c3a002c00500b64a3c01489c124d6003c509876b0fa246ac9478071212614240df40718ed603942358ac5022e3fc202dc02902360014014805b001e108c67d918918b6039401f846b17aa02b202dc00500b600a47518a9b00063eda02dd18b081200042e487cf00b5001600080e300e22704007928f00520014645805f07a205140508c771d6e3b3c1e781091d0d02860018106800b028400080e300e24a3c4e0800f0052090c02f8145000a04440238143243e0974123815b024a1c8c91c41258d464a3c1e88c5f1cbe3994486853b0a1212aca208ca503a2072c58a87950f1a09fc36781670f8e1de42ce8c0d087a0eb494441118222049491c87710f22510474483cf1d71049672f83cf1cb100160a2928f07a201a4069917b04620974092812718e231ec0028c82824f45ec123805f0286531a092c111024a3ae4a668e82824b00141e78e88800b1a8c28494410f1e1e543c6876f0dce1de429d9289000a2afc093855482233b54a668e8c814301c44e0800f00524a3c3b5800326d20442038c029023601c401481250142003c50280031536397a09ec50f10d9028609280a100510496014807100061b5a065c0030c52174a038c071005200040718003001e03742d1803b27ca1bf43c78125264a546406541258ed61102038c029023600a4001813d00020f440a5812509ba53146388d5308c601c209ec97d212904be8648e9c824b4254001897d00063a8c00e83ab0143000c75d4029805202840cf89c0814302840148cfb0846316c09e405b8002038c021808f07a2062402d40a1825e00042e480e300520f4409280a102fe04f6853835d211d0286021808f01424a8a092c043011e462c0c480a1881202843e78124825f00a4021908f04ea02840c49037214e07b47e040298002) (ReplayFast.packedGroup 6 0x11fc29c865884a3107422785bd086e00d4034824f04ae14bc1288241143628649d893270a4e13bc37890590ef25002128c41d089e16f484340b1886e00d402887750eda1ddc3d7914f0ef21be462180b128024ec427784f305521aea127c18d2941091e20c809318a24ccc1af861b0fe508f611e8e088487516c812423f8156002a11ec04b00a908ee2f48643273908e61c88632846b212c37683ee846750cc1f18416845f00040a4422d806a014403786f30dfa538c4aa41f1881210cc0f89271286100162dc868f000908ae2de90c4844b12bc12f8224844f170c86242258a42082a002c2c7286e10443c180050a0503fe2b380fe84470c2480a42218982130ca229334843f0a1c506421d84ca329a10bd43b1b95084e0ea8e008423420c0ea907e81c305b4070420f89d600b2015c3170055004600f8010841b45ac007420b9516003a103c1ef0ca908168a8800e840707bc32242019a56003a0ffc5b5001d03660be80d8803b131c00e41fd80b201446e941fb90521a6432684de83f314ec3c041f7a5b24dfa0f9c8af087200bc97692d083e31c243bd8d908047008c70041ef8836003a0f4c03517c1079e3f48368805300a428040038006084a054c0030151078e001823c83bf000c29841db80060bc20e4c0031861071e001911e838b000c6bd41bf8006423a0dec00318e506d60018ec6835f000c762419f800636120cdc0031b0d06560018d8a830f000c7644173800636320afc0030a2505760018e2a82b7000c87c415780063f020a8c00321b5053600191148297000c7614149800638a20a1c003196904f60018f96826f000c7e1413380063ef2093c003196104960018fa68247000c88d411b8006448a08bc0031a35044e0018fec8223000c80d410d8006380a084c0031a29041e00190a6820b000c84d410380063c8a07bc003215903ce0018d1881cf000c87b40dd80063ad206dc00321f9035e0018e2c8193000c82240c3800640da05ac0031d09020e001906480f3000c63a407780063d5202ec0031ea501160018e9680530a7427f40278b7e46e2001c02700060112013c05d0076009c0148009012a10ac04185ce8053017403c8077004e011c01480e7087600040a2824d04da01f4077804f13a61484257876d0ee21de43c891db072a3d142878f4c80f301dc013804701ce10ec0078001028a0934136807d0c3e006c93a83db01910176013843b00f20374935805c80f300a40994077800600a403b40458876036c073402981ce000c21d80db005200ec073843b004e000403c826d049a011c216921f2a82334a014c0270876000403c80e72312009c023824d04da487c077801b041200a405a82f3008a10b46388c850a1e030a022c2e5004e460402282ca816b01e40739189004e09b412680ef008e487c01484c7016a035c09e40b5885a52ec0618e5e8053039c03c91891d3201e40738027049a09b421d800f008e487c4e9852b0a42006c1048d73000e013c21682e5083e187c93a890b0d0e0c6c1658f870aea46d413f819309be00a405a40ef8b824c7203cc05d000610b4073843b001e211c82d405d8e0a0172022c02705ca011403c40ed85d6206a051d07d0146422a072c3bf13fd035e0138145131e03cc8c08f871bc6074a03cc1371a6e47d2018c24100621c1a013c0031c0200d40138b0500f102ce0c384b902bd00860c5919508ee04ec676804d113203dc0e592b3004a0ecc010407980f2009c21d82a3029101e60018e01004e02cc03c80030876003c06e80d721d610ec007818d2542000c06b81e920b5035e0c692a100060a8c01a842b2a1e118c97482490dea423481a909f214a08dc3a6407981ae01e206dc00f2145035e01380d701b6000c8058f2081b7000c21d800f142646ac06d910321d63ee4562901681b7000c01a842b2a1e42742358f9481af000c0598e9481ab087c1b240b3804e02cc03cc43b00f102ce00182a3006a3ecc04a85a2811b062c09d9466804f009c0cd405b881a506a013c05b004e4cac0734071884212e40c392e31026139202ec0032069009e02e805b13ea039c99b843b001e009c00180b307f601c48888803221101c621d800f0f0a02cc20f84410ba61e3c12f86fd198e4d8433488290fd60d9c5428a5b06f2515c84940278876003c06a843b266e0fec0468e9b1d2a01c4013408d8876003c2e0866f07be1b7436c922f01ae293c04640d7831653f424d9310815b0a349aa408d8006488475640718a1a3a8202ec05b00ba4cac794805d00b64cac038805d00b602341358421006a06348c580ad029e0fa423184e30cae035c84a80db1fc20f2483840dba12a0bac101816b1fe5035e210918b029e10b426783fd218d023602d80a700b901de3828f0e80e3016c02e932b031a4ba423189790ede01c47944075884206344de92e90c2a12cc04786191286044c3324071806a1e9202ec05b00e201d421d800b001e017420f803500ee1104a87878f08c61bf49b09333094e0fda03bc00b0876003c02e80b3083e045401a83a10e5e0ff412f808d101a01dc06b93c701da543c082878f01b60e4a06bd07b1fc62e2c25c823e81671704186408d8876002c00790bb00ef1cbc12f841f26861e3c663950709b6039203ac07100b627d403a8e4f18ba10ec728800f1ca601dc0858e550a1a009c72440778876))))) (q (q (q (ReplayFast.packedGroup 6 0x425a069c31100b600142e391088163008c7cf409381364a02018c5bf0da1008e04992430062041c20f80232666118c9d681be8047008c0188bbb0b8e0412049c03100a9011e1849106806f001485a4031812600c402380d3089a00dc05840d3847e00dc069803121bd034e11f802300a24d9c37d914f22c6421a058d2432105024e01b8005008e02ac04988d124864382049c037000a42d45d68022806f024c01b80b120fe075484240b1806e001401880b103aa42ea058c0052145024e02380ab11a100de02380ab11a200dc20c80932666118c9d6907c806f024c01880368127008c8a48005012600c47fa4093804645240238093089a3f9a049c047000a008c8a4809317764d8437d87790445024e801844d205500de2758419000a008c01b8c5103024ccc32b8463012619bc3348699016205d407c86fb229e310c0c9937b00222b1a058d09921d602c41f44093800a42fa018c0310045011e02380230156002c0498419210e09640114093a486001489580ab0016490c01890de808f008c06984392486011c1438093210650d42e180d90256427206cc26d2071024e06980230872011c143827f000a106c02880930b8630fca8386f3126a08c406c82d3092e0d8426f40938126171c83f412b83e6518207cc17504390366095945d22e9034e8b580050046034c86980930b8d034e06983f32489034e875824102ea4af2023c0371352232438486fd0ede55849b040238156008c005804722d6008a023c0470219031e0aa91da812705d483e40238046011c6fe40238126011c0118087008f03fc0238092818b2b140df4047809606fc0ba8797028a0314023801b002601f2023c04b0156002c0df81750f2e03140a28439006e034c063826d008e472ca488209009e1484295890b07d63e1c165876d032609fc0ac40c7837e05d43cb80c2818b0934061409380b6012c03ac00501ed016e0028e0a804b2f3ca5f401fa89206fa00ec13d158a044a00ac01f2001001600a81ff000a009400e85bd0096068a012c015003a01d40028093264a02ac0ff85bd004a012c0f8805b003e05c42e38e08812702ac0ff85bd004a012c2dc81f100b605a401d8e371c7a12ac28580172129016e0b48e30803f05a46f4401d802a07fc00280ab001600040e681b2802b03142af80ab002a0c7c2f889f50a860a8c098401582c207d4062855f001e4ed420d8005012a01d4055813b22d6081400a938b0406060c00e804d0b464f949dc86ff08c61dc425785210b1208ec00f866b0bea1b0434780070a7a18cc3b286db09224c4a00fc23b03ae1c7c33b939d01f6182c00f84a309f2105a00ec01d00b64a146f98fdb0482542a02dce0f286a410a00ed0cd250a415a00ac0c5001e45ac03a813b02c2001408a81f50abe4ed405581d900b6036400e80150441007604a801d02f63864977928508c6544c8254015a6c21f9495286fb08c61484aae820b173638646f28797012605f406391e51be603e4006801481b3003c20d8e2121fe43a41129435282e415c06c901084432e6c711405b812a433c69c90cd00b6383a0ecc13b0316202423b9345049222640d682e900f60b8425a84a303b201344434161818a058400241f5818a012c00741618abe090a062c0c5000a01d40b08871034607c40b48e08804b11dc0c18419004a33dc1e641f181563854a1a85c72092114c012c183004907360b4815c834738948688169848208b20b0c0c501ff012c00040c5847e0012042c08502bd00160b0825d000a07fc0d1400582d2097403a804b28d603146d5803528d6012c6d58e950836157c3448183271604ec0f880ff000a1bc49d88231039a511412089f4839b1624474871f280d0316131807504ba05a4a3580c51d7600d411e8eaa8307062c23b836882d305a40b0c26304ba012c03a946b02c207342af81ff27ae07d401a93b10de249cc0c18e8283eb36a419e8db0839b09740d1c07528d63a720b4c075009a098c12e804b28d6073474881ff0abe36ac01a81691d2903660ff855f276a01340be80c718960364aa89291017a088417992e5133e0cdc0fa8c6d0a7a068c8ea41cd809651ac09d8ed31d5636e421b803504824c9c0cb8e7925ee4792062d46b009636aa012c04d0276062c4048477083206149a294db05ee4cc4a3e84e70cea00942dc8239018a07320b0c3ff02c1098e12e807528d645ac74e40d9a76a036471788cb04ed0976007805484ab05f409d879e848f00d44ba90de844b1bec3b6822512a908f611e8e7680eb080403a4243950e49cc12f876d0f26082a11ec6f103e34be49bc4169a94e39da03acf9d048e015411e803500a202ac03a800b248607c486f824100de4af43788169048644020f8c0ab00ea002c12a81d502d22e6c8684075806a01d40f8822b006a014485992390eee1be403693b1023a4ca41208153200107c601a80751d9a11ac91c92ef0eda1dbc75587792a4616f40f88eba80eb51fc12e90c507a201d212ecebb1d560946a8e8506848f3e7402a823d0156094474e825d1b26365400590e32486090489292bd048e2eea12ed149248642cc12ac0ab0016106412a825984824bbc95e846326662eea12ac9f51a96091c8004251a17210dc20e88fb006a01442ca808b089e16f412890b308d648e43b6877905ba2ccc97790d11a92422ca009431172a) (ReplayFast.packedGroup 6 0x15202dc04100b6462403a40878582184203ac05b049e0084859406f800e3a4403792e100d90146259841d089643140c692e9137a122c24c9467005101060618041000e39f2020c041004200140288075009637d203ac02120da07a48234051800a40fc81891bb03d237ba020d16b2079008603a808701160274850805100820084a3583090f061c3c8f880c71f5650ec8e48f8a813b021c04580050152439c84b800500820084a1d893f0a5e51ac7cf8179013a05fc4f9408b810e0104010946b000a02ac8c4916b04ae0a6c04590890153010401092ef08d602ba045c051043e41fc0638f90810f0104010946b000a382c70080f51b9901d6025802080db001c74a4041800e3a740028041000e3a4402080ff00da001c0f48daa808345ac010c0230042015403a929f02fe06fc05f8087008204f423582eb0226065c10a881a810f030c8c4805480430084052407580aa069c00081bf007e02a403a8a97021900fe8c480228043021c01f81a7007e00140108113007e022c05fca1300a9022e045803f0279022e01f80c4804306a40bf8021178e00541dd89fe810f022c5d6803f000a021c045c2a301fe00fc0864087806a2f8409b81890742071c9508082807f0014025805b083a0054043803f006a022c5f080afa8d60e847e791891f19022e043841d002a2eb401fc08b08d600fc91c876d0ee6452c38c9173017e02bc6f540bfa4721db43bc80b128c23792058d2390ee645cc38c876d229600fc23580af958a0382045d46b03fa376c6e991c91b9646246ec4087a8d6021c04581fd1bb6373c6e991c9042d022e91c876d0ef2022c057916b023d02be9d980c71c1d022e20e80151c2e45ac0574087883a0054043808b015e089c84440afa12a0276562902a811751ac7d6916b1f9d021e028841d002a51ac0439189044e41f40458ac51efe47247d2408b9fae47247fd4087a8d601ac91c876d0ef2054c111406b9f563edc49b943b1f15016e035805b006a01bc5f080071d2101be002806d800e3a7a035d16b00c3001c74e405b8096001c6d54023800e0112010c3df020100560bf937d0fb1001e030800700de008400a841b00464d840b3805b097e181a02dc02300d6021c010802f002a0184003808b042200548b580208047008400a916b00b610e403586fb229e00bc02886ff0fba01b404e8087002a04540118d05015d02760108061000e01ac95e816700a224d4379876f2872118c1b4805b08721bf401793270326021c037801511aa022c04cd16b2105022e624916b1fcd01be037808780d600bc5f0805a80df0054010916b013101ae03080b100d600840308213000d01ae01d801500c2001c010805b22d64c9405f8087013e1bec3bc946100d50086030800701b20054010841f104100860838023027a0184086806f00c20084003406f805e312437d914b1316016c21c86fd01e60272010d32502250056045801500c2001c011816902ba060c6ec401580b608fc037808b23e21c2c3ee824700420184003805b047e01bc045802f23e21c2437e8c49264a0052045c23f210d01be0308e0880d7018470040639892044a02dc00500c2016c03a80ab00c6002e8b5800a80c7008c7cf806300d6018400390b500de4c947fa406f82e2171a035c061000e440c86993250482542c80b406380ea01840c1800680c3001402580f700c2012c04580c280c301ac01180ff009601bc0308063037e05ec089825502fa53142f086250c4e4e34474883502e5018e0998111038a0952030c0ff049a01bc025898f004604f408b8107027e4e1c02a81bf00360184031918104da03bc6ad832d019e4dbc06980a481170864082406f80d603fc0ce8cec80d7012c06c405982a24724064403984ca069a010c0231f39001e0038039210e08fc003c03900de4214035806f000e03ac0c28039210600e483e80eb000e05f401c806b00b2008421c8595011605ec9b0939f0df61c040c9914f259a45cc19b89a90b32555c917908b0b7e2c0a075c03901310276017805100461bcc384941c80df45ac035400780d645ac01c80071fcd00e601080eb00b1001e01c802100b201ac04e93fb0e121bf438687c70ede00bc5b4805112aa4d843c5816702de155c84a9091083641f4647825f004602ac03783d10b7e27b4548853701f216443388125000e3e4c68691b5035904961708f8081f314842ba938907d901be20d806e813b01ac02c805100724fec38486fd0ede25549b0878b04be05bc2ab90950836170c037c7930b1900e602c909302de00e437d86ff229e1de43ee8059005e0144010843900460274037806d28c235b405740398072424a075c02f17c102660118f9080d701ac08980a500b24fec38486fd283206fa035c0a500d6008c09e8181097234fc9a286090f7501ae08381bf00b205ec01780990e0245cc39b806b03360654a0d406b80460164010843902f64e7c0c9802f01321bec8a791f10e0245cc39b80eb24c60664035817d027901ae1ef802f01321bfc3ee8439273e064c028802323de047409d806b0286049c19c81570b822bba075c125027603aa06cc0230279034e39b850b03ed01660868e0100420164055800b25c2385202cc05900424b7401088c522d637f2058c0231b99008600280d3216a001405880ab0041034e02d80d3000a34a4696941b02f6)) (q (ReplayFast.packedGroup 6 0x4f340af406380c6028e4fa82a3063a035a050c0d50659018e06288170142018c351928f036213ac05181e304ae0fec5a08b0716722cdc0af87b70f6a237439693f306060c1408040a3814606c46c784952859028e0d88d8f014650b2041c0c9016a272c04140a3836214143498d8f298204d2050c1b11b1e521ca1680a127c20efc06f8504814306c46c794c10a2d018e0d88d8f0146018c05d94c10376017ca168927039e037ca3c812d01ae1474050819081bf124c5ec40d7a90e06c4a60801b05310316051848f0362363ca1640638146018c0d88d8f13de123ca164063902e1d3c40b89c128524a3c990801913de4cdc062810d00c6041a062c1b1097e06e4465816480c7069c022803500c61bfc3ee8ff90209028e40b932103621414349801b28d2521a00dc01b001e037a00dc0d7097e12a420380c52642006c0068019135a4a3c0d889bf089e112ca4382011b1e0f441c78493091609fc96281d1022a0f14a35914704be09d459f8521014603c401a83eb0eea1d147d140f19bd238c40a98dd88147028c83e908301e23e4206bc0c52642003400c81b119c2035c081904f218a028402f92c5028e04560e581d119ba252a081c20701bf26b44e040d7840e26b40d88501091627040d8904f08a103164d680910c7202ec4e040c18002035a057d0dd21fe272c76540998a1633ca047c53b181d01f603780c480ef050496d406d8076113c03b806d016501de0ff807080db53cc03a40058482014c8d389cb248a118491186f304be148423186fd26c2059c1b4806d000a490c992809880db02bc105810280bf0f4422789f50836045418f83130f7e0a8c12d85df083617c402f852d080e150c1e88aff15ee124448b405f80be0f4422781ef1a49017e4fa83d100be0afc6cc405f863e0a8c18e82990bce0c742f686a107a201b41e8805f218a25dc03b8c7918ae272c6b5407780be25dc2f9832109120c742f686a1063e0c4c151825b07a2273c5a1406d9816304c2cd8ba480bf0a8c18e831f053e017c2f686a107a20c4c025806d0bce096c1208b5916a2166c591407381f2012ca1d807d022224dc0394001824a0002024c22f024a0522020c24f29c900f6a5f81ce806f007402492d3034d00768c480c300ee007c01b801d020d00de09e801f00ee044c0b582eb00de25640c69465014e46ec995800d014a04340d38237006e033c124830104ae2b3201bc25f018205ac01e82eb005a0f1c2be938910360104389874122960ab48fb92b8804f0efc0b1401f8846023c01385d90bd2158c06f81bf2126462430d84170c9a04642c88a0104de007c0ff9099006e095c28a90970d022d3c09b8bcf14be15045ae854916a504de59a8b5f0d6a2d2a08cc0272312530a013c1bf22d604644cb811900de009c84c9189026e25648dc8971014e26940c6800d03fe095c99d857d22fe14542718025092e28fa09bd46500dd04660378423026e157c0df811922d62f1401f411980de06fc09b855f023242442af80372126462411382570a2a01bc2af8bc5218a42642b7856d0a16451c3a8800d004a45fa08cd33b02321a8209fc241125504de0df8423011e04dc308813f2122431484985dd231216fc0ff8875213200dc34c82570a2a142c4228a5f0ea104fe211808f082e170c61f4037806e01ba09bc423011e105c100916b089e16fc0378423235600fc2624133a1c2433482389371c2504c6394830880ef46ac037c06f016601bc03b81ff218901de007807680df016c8b5806f015200d412092d1013904ae0478091017d0496004805a80df01bc092807480df02a402d82710096031c03a806f0139049e025805a824b514c02d40398072011208fc0910c3100160028280822b001464f4111800a371a081c0051eb5040600281a081f300147a440f5800a3ce2076c0051ddd03ae0028ef681c3001478f40d9800a324a069c0051b85031e0028f08818b00146d140bf800a3912059c0051e5502be0028f5c80ef001403b40ab800a3cf2054c0051e3902760028f2081330014770408b800a3c9a03fc0051e9901f60028f6680f700147964075800a36fa039c0051e2d01c60028f2880db001461d405d800a017202fc0051941016e002810280a3381407f8005100e381201fc1b1089e112ca4394c1071e0a64a5f849326dd00de4ae805f284a010c0e0807f00f900ce0028f248047029c0c6935309c615f461f4021814e15e486240079aae15cc03d4005800e008401980ab007e07740028595006e4cac14d8257004637f449b907e8047087c1e78e00800b00dc0108023000e00140c78e0b212e01c47cf80511fea0f2485d4037804246ec00340218046012c01b80211c0900de010803703d200cc0118021013100ce01090b30066008c0258e0880674284019805b000a439c49b803e806700fc019807304a201b2039c03f00df00cca79406d807e08dc2198033000e001489893270326065c059902a80b7008c003841d007e0084002805b10c20144030d12b1c6224dc880405b804242cc0118007212a0014a35814f217242fc7ce90a11fe651840b5872927f9001e030805b000a001c74f802300de170c224806d007e001c49b8daa80b700840038e988047008c01f80550042041c0df800501ee4cac0d391bb04c22c6c086404180e604f4089803d01d900fe02d8041007e) (q (ReplayFast.packedGroup 6 0x18605b801480bb45fc00a405783560052025c0091d51011e0048e90807f154c184403b9fa63eec4e58e6a806f00549e8854500ce45fa017c1f9061100ae00a80670d35009e00b80150782009c4da4009806e00ec8b5802f20a2005401d916b005e097c025802b00c6001415189f50012002c85f8d2724560f6c12582cb05aa09fc2e290c1217210d434090a1061200ce29d8056805f005401d916b00960014004800b006e00bc030809f0df61de40238015006e00ec8b58009001600bc030809f0dfe1dc4025802b00c60a8c4fa803f00ba366c815922b096250e425787ed08c6064c3ea803280c3005401d802b22d6018c15189f5006e00fc0b38bbb212a05bc66f8f79027248aa02ec015006e0024005802f013e1bec3bc8309007645ac8504033802a148401d916b009600ac03182a313ea366c49f8fcf006648aa01dc03b041a015201dc0f7020a0054004800b126e015400a80c304da00143c282a313ea00240058037005e022401f80a5020a03dc0898117021203cc18484b10ef61dfc37e87a70e6a1ec42ad85590076041c0b8809f00ba033c2e080ef048a092c68e922a80bb00dc15186810a161cdc4c184f504d2196c23f873c80770054004800b01ee0414184877b0ede045c00280a5054627d401b802f083e042c1fd80cf07d21a0423181fb150900de01b803b041a012a01dc03722d600ec00290b8807700dc8b5801500d600dca1d946b0012002c15190c500ba064c037803b165a0184835406f802a00fc004800b20563f8449b901480d73a5474f803700d6106c74e406b806e4f7400a802b0a8a3a8400b853b09d600dc351868101a230842e18e9c80c702b400a404b802a0a8c4fa85bd05220f2c89c9357258a01941ed9523083a012a01bc055054600dc022403f807e017c022801500d600fc3a1800500c604f408380cf02ee0292036c1a5002901ae589801480c7005403181a5030247ca031c015007e002400580630b7617040d283df039e05f40a681c702b62a740ab4063802a017c151803f13ea06941ef81cf00c60a24a8d81d102fa04d414682d104be09b40d7814d0c9e055a031c015054627d40d283df0512018ca8d942a80c70054004828d07ae305a02fd1ab0029017600a80b7136a003415d914680b70d4c1aa84a2808f011c898403f802a017c8b5803f005606943f68d272455012e16982d103d609ea00cc019002900fe00a828d036e26d201dc72500d63f3a019c24b00ed005e048801580b6005c019804b002900ce1008070802f00cc02d801722d601c2018c08912aa1b948bc891b0df61bfc292852327720e7c141821b0fba119c8d885d502421d5200bc0710152049c00b806f017e016c20c806c802f01bc05f801704ca02aa00bc1270016036403780bf12aa1c0c3a2805b04821b94290803100fe0d0c0554015801600ec05f80b3002a031c0708e5d0df61de4031401580b601c400b85bf007e00ec05f800b011202cc07080730aae01741368015015101ce21a84ab08061df4031c309013901760bd841b290a163200bc07b007e00ec05f800b0a1612ac017801701c100fe002808a807701bc038400b9c12043403a80051c0e2f14706803f178a024420d800501a245ac6fe844f173a002c02e80510e864e64370803b1bfe099404f86fb0ef2382c7008de11b9a12c43ea928909de006a02ecdfd1c1a142c36a8e190036387a01fc20d03c237f403e841b00da034a005c00b1b55006e340808e803302f40db83b71369002e005801b003237f200dc00b006e057200cd16b1c11002e00c842100160634374400b801637ba00cc075021a10748c591ab00323812005c00b1c1100666f080b11b99002e1008e01079e382a002c019000a01bc05f800b0036017420d806d013900564e5809c8017006400580a8800b002c00c80f50032001400a80bf264a01cc01f40158036107400a4005800a006407540058032006c040946b017e018c00280f8810300fc00c815301d901ce92180ec80bb012c00d400b803645ac00c800b017e08ac039400b8032002c00d403f803600fc040801900ba02fc037851d0081017600d805d010200fc00c841927ba021407a405d8032021c02e8063010e538c00c924501f1017600c805d010f006402d8085978a00fa040c019006500fe00c8033003200fc09580bf00de10840c681e7003500fe00c803f00e1018e0258110807f006401f8201016500fe01f801901c2006c8b580a904ca020406580eb02de01ec1e384b30b2a021404388e1129e1e64a8088ef0c1e012c0314087838625bc19288010e410216a9488970afa21f201fc01b0966250c31c803e8103106404080bd077225ba031c1e501fa21ec8c388ee807f026c02f84190966105c04383988037016c00cc8170032521c031801b0362035c072803e807b00d490d4019803606c400c881729823ec4a43401980c6205c0718817251e00640f180848033205c3a7892925fe12f40d889ff014610440dc8d8f102e018c4e08869007a162438f879b0322013409d80fb00324c8201ec01b0362205ca60803d290d021649481b10a0a121497f84bd0372363c40b928f0146018c275808504a602841aa834d0ff6033a042cb0b168a2d6405a8b570e3e2c9c05d815f010a1edc59788dd25e2509c18a888516a902ee3558b550c1619da05ac6a70752) (ReplayFast.packedGroup 5 0x6a025c0a300da5034031804b03a100be1578935004709fc027805c8037001474e806b0b2a00dc5e280231d423a54017862d1d3614ec019868100362d4c5f3834d00d101ae74f820100d501a6015806880870154020d095083a017c020918b1fe642cc5628f9c80130154004825f228e010c001918d0f6640f2005c00b0895006e340853b00361adc611406b80f6002404890950066282c0348315069a0d1c074885a80cb16e40ad8065035d01a6034806a80cf01a4033400b87f2002a00bc0170015010e021800a800f107c00340318062000a01dc03b000501de09f800280a302bc0284075846a2b3a017c033005d00fe019803e80e3488c001406f9236000a00cc01901610086010803880cb491400140598002077a029d1b10005013601992d08097019411440499396000a023d1a7000500f60028048805b00b4000403980020072019c2410007000c038800500ee00cc042808900e608045e2809d000a106c013809900e900ce039802da37202cc04693448007000c0028076800701bc001809d00e62f140444003800608040444003885e014c001806304fe01d4340803323b5000e03a8003008e01b40c9807d096204c49014023a7e2523c031400798da001a001c00300d200e40168073178a462405b89a512ae0634011800d0932017401281d280730804016c085008201ca001c0050006490c025805f0072023a001c02d00be000c0458039958a0282001c02d00be01cc255846b00a610bc01e80030bc6330404e84ef178a1c9403f402da486011a001c16d00f90006082813b005a01545098005001e1e14000800b006a01640268053037e020c8f2800307f6128423e803907e21dec37e809f0089020e02a8005001e1e14000800b006a014c23183e90eda1de4a1880550002002c0079223015500b60c58055005a11dc124402d8002002c02a8035001e00040058005010e00b404e94f302350166000800b00a6016402a800f1426020c8af83cf0369016602a800f00b10026004812e802b002426b8014816f002409940838012020a01cc009007102d608f80148083002402040af801202ba02cc00900b1005e00480fe800f005c00340b380124e62012c009004902c600b8232815b002409440978012025a055c00903b502a600489ec81474dac00a40a1801241f204ec0092115026e3a18014812302e400a408f80123ffa032c0650029022e0048ffa8113002484340878012038a042c0092105020600b841680ff0024800407d80123f9a03dc00904f101de004908480eb002484440738012069a038c0091f2101be004907e80d7002412d40678012095a031c9b50029)))) (q (q (ReplayFast.packedGroup 4 0xd5443b4015805a00cc1008bc50136001485e8057007600ac5dd8015009e02a4087403f800a015c839402f8006010400d800912aa1c0c37f87450fba00cc017402385f20d2427040118046005c002803f00ce01a4036804102ce01ac3f2936108c61bfc02d87dd0022011c469910124863eda01fc023002e00cc001803f008201ac94292a526c2148437f87dd008e014c49a91011aea416408e804f0096018480a81930e2d00fe011801700c6005c0198a19004600fc880800913f900fe26680092771008e00b8005040200fc011805f02ce01b402b8051224d015e00b80331432106c0028bc5004e28941008037089e112c27684f1142e27ec248805700ee12242b5845b010101b603483532335017e0118017007e01ac9b086ff0fba011c84e4023802e000c01f806b000a008c036805f212501b600b841b089e00fc035803300da013c21380710a42118c2668af5143215f40338069068e4d62036c1710402005c0518feb00923fd202fc017000600fc035802300664a949b086ff06161f7449a804f00c2028c0c987272009008e019817b04ca043c011806e807f106c1008bc5002e000c002918b00be007c8c4806d102201ec0f685271f2a00fc7cf407b80f63dac3178fe480f72b147be406da16a427449b903880d7006c00b40638082) (ReplayFast.packedGroup 3 0x5401285210fbd0096107800f083e16241cb85630ac211bc23a8059004a17d43688172804b0b5c0e4819f0062005a00ad1b90cde0004007801d002a03040c3811b0092036a00ac20f004a005401e402580020074007866f083e06f403c814b016a12cc014848301250056107800f000a048c02480e6801b005c00891b90832000c0178bc5040200540c7818d12ae029c00f918900da00342be80190046090402e802500e900560088419000a00bc5e280270402000c00d8033250a00540338a25007e40ec3409040802b00cc20c8005178a009c8dc80150056286451286a70d56288c510857d0aea0332015c069069a)) (q (ReplayFast.packedGroup 2 0x52bc12440078006006c00b81bf002a01cc132816726c21b941858104800700e420f8019000216fc0ff818f2312007c1e8800b000600dc03382410042029c0c689570afa008c0098075012e001a00dc017006a00040ff801b036a013406e4001800246e400ac005014900068dc8001003a011403981bf04ca) (q (ReplayFast.packedGroup 1 0x1c00b8005001e02b4043800f012a00240324007802e041402480f6800700e402140018002003402a4001801a01cc001801b037e09940038001010e) (ReplayFast.packedGroup 0 0x1002200140018044800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31331 : (runProg 6 (evenMask 217) (s31331,get4 s31331 0) p31331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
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
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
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
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h52 h54 h56 h72 h80 h85 h94 h98 h99 h103 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s31331 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3974 u8 8) u72 72),(R Z7340 u54 54),(R u1 Z3 1)⟩,⟨Z924,(R (R (R Z4777 u8 8) u72 72) u112 112),Z924,Z924⟩,⟨(R u37 Z1881 37),(R (R Z5779 u36 36) u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2952 57),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z190 u72 72),Z4136,(R (R Z7570 u21 21) u85 85),(R Z190 u72 72)⟩,⟨Z1154,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1154,Z1154⟩,⟨(R Z2193 u44 44),Z6094,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3219,(R Z6948 u94 94),Z3219,Z3219⟩⟩,⟨⟨(R u27 Z518 27),(R Z4394 u112 112),(R (R Z7784 u54 54) u99 99),(R u27 Z518 27)⟩,⟨(R Z1358 u94 94),Z5178,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R (R Z2430 u103 103) u112 112),(R (R Z6401 u21 21) u85 85),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3376,Z7062,Z3376,Z3376⟩⟩,⟨⟨(R u80 Z701 80),Z4618,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1512,(R (R Z5469 u36 36) u56 56),Z1512,Z1512⟩,⟨Z2796,(R Z6618 u54 54),Z2796,Z2796⟩,⟨Z3649,(R Z7204 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4006 u8 8) u72 72),Z7375,(R u65 Z29 65)⟩,⟨(R u91 Z970 91),(R (R Z4796 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1940 101),(R Z5865 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6850 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z294 u72 72),Z4204,(R (R (R (R Z7602 u21 21) u54 54) u85 85) u99 99),(R Z294 u72 72)⟩,⟨(R Z1200 u85 85),(R (R Z4891 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6162,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3263,(R (R Z6970 u21 21) u85 85),Z3263,Z3263⟩⟩,⟨⟨Z579,Z4466,(R Z7816 u54 54),Z579⟩,⟨(R u91 Z1385 91),(R Z5333 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2541,(R (R Z6428 u21 21) u85 85),Z2541,Z2541⟩,⟨Z3437,(R (R (R Z7098 u21 21) u85 85) u99 99),Z3437,Z3437⟩⟩,⟨⟨(R Z749 u16 16),(R Z4656 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1559 27),(R Z5535 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2837,Z6711,Z2837,Z2837⟩,⟨Z3719,(R (R Z7226 u21 21) u85 85),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z4040 u8 8) u72 72),(R (R Z7500 u21 21) u85 85),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u52 Z1008 52),(R (R Z4821 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5965,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z3123 57),Z6884,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4266,(R (R (R Z7631 u21 21) u54 54) u85 85),(R u1 Z411 1)⟩,⟨Z1236,(R (R Z5038 u56 56) u112 112),Z1236,Z1236⟩,⟨(R u101 Z2320 101),Z6229,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3292,Z7010,Z3292,Z3292⟩⟩,⟨⟨(R u108 Z607 108),Z4520,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1403 27),(R Z5379 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2642 u116 116),Z6470,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3546,(R Z7126 u94 94),Z3546,Z3546⟩⟩,⟨⟨(R u80 Z804 80),(R Z4696 u56 56),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u91 Z1598 91),(R Z5647 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2900,(R Z6737 u94 94),Z2900,Z2900⟩,⟨Z3805,(R Z7269 u54 54),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4094 u112 112),Z7541,(R u65 Z116 65)⟩,⟨Z1106,(R (R Z4844 u8 8) u72 72),Z1106,Z1106⟩,⟨Z2112,Z6046,Z2112,Z2112⟩,⟨(R Z3180 u54 54),Z6909,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z481,Z4326,Z7676,Z481⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5116,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2377 u112 112),Z6285,(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3319,(R (R Z7040 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z668,(R Z4566 u36 36),Z668,Z668⟩,⟨(R (R Z1494 u85 85) u94 94),Z5419,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u101 Z2732 101),(R Z6570 u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3613,(R Z7164 u54 54),Z3613,Z3613⟩⟩,⟨⟨Z894,(R (R Z4752 u8 8) u72 72),Z894,Z894⟩,⟨(R Z1654 u94 94),(R Z5715 u36 36),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2935 121),(R (R Z6766 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3863,(R Z7317 u54 54),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3982 u8 8) u72 72),(R Z7348 u94 94),(R u1 Z10 1)⟩,⟨Z930,(R (R Z4783 u8 8) u72 72),Z930,Z930⟩,⟨(R u101 Z1892 101),(R (R Z5785 u36 36) u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2956 57),(R (R (R Z6815 u21 21) u54 54) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4146,(R (R Z7576 u21 21) u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1180,(R (R Z4874 u8 8) u72 72),Z1180,Z1180⟩,⟨(R Z2222 u99 99),Z6114,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨Z3234,Z6954,Z3234,Z3234⟩⟩,⟨⟨(R u91 Z541 91),Z4426,(R Z7789 u99 99),(R u91 Z541 91)⟩,⟨(R u27 Z1367 27),Z5199,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2437,(R (R (R Z6405 u21 21) u85 85) u94 94),Z2437,Z2437⟩,⟨Z3384,(R (R Z7082 u21 21) u85 85),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z708 80),Z4628,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1516,Z5487,Z1516,Z1516⟩,⟨Z2800,Z6626,Z2800,Z2800⟩,⟨Z3665,Z7210,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4014 u8 8) u72 72),Z7387,(R u65 Z33 65)⟩,⟨(R u91 Z979 91),(R (R Z4801 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1960 37),(R Z5871 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6858,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z298,Z4224,(R (R Z7607 u21 21) u85 85),Z298⟩,⟨Z1206,(R (R Z4895 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2276,Z6185,Z2276,Z2276⟩,⟨Z3268,Z6977,Z3268,Z3268⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4478,Z7836,(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1390 91),Z5350,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2574,(R (R Z6441 u21 21) u85 85),Z2574,Z2574⟩,⟨Z3445,(R (R (R Z7104 u21 21) u54 54) u85 85),Z3445,Z3445⟩⟩,⟨⟨(R u80 Z754 80),(R Z4662 u112 112),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u27 Z1570 27),(R Z5583 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2853 u103 103),Z6717,(R Z2853 u103 103),(R Z2853 u103 103)⟩,⟨Z3745,Z7233,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4048 u8 8) u72 72),(R Z7509 u54 54),(R u65 Z66 65)⟩,⟨Z1021,(R (R Z4826 u8 8) u72 72),Z1021,Z1021⟩,⟨(R (R Z2058 u103 103) u112 112),Z5982,(R (R Z2058 u103 103) u112 112),(R (R Z2058 u103 103) u112 112)⟩,⟨(R u121 Z3138 121),(R Z6892 u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4280,(R (R Z7640 u54 54) u94 94),(R u65 Z441 65)⟩,⟨Z1245,(R Z5066 u112 112),Z1245,Z1245⟩,⟨Z2336,(R (R Z6242 u21 21) u85 85),Z2336,Z2336⟩,⟨Z3299,Z7015,Z3299,Z3299⟩⟩,⟨⟨(R u108 Z611 108),(R Z4528 u112 112),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1423 91),(R Z5401 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u52 Z2649 52),(R Z6483 u54 54),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3564,(R (R Z7142 u54 54) u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z4716 u56 56),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R Z1627 u16 16),Z5658,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2908 u116 116),Z6748,(R Z2908 u116 116),(R Z2908 u116 116)⟩,⟨Z3830,(R Z7280 u54 54),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,Z4102,Z7552,Z141⟩,⟨(R (R Z1117 u21 21) u54 54),(R (R Z4848 u8 8) u72 72),(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u34 Z2134 34),(R Z6058 u94 94),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨Z3192,Z6915,Z3192,Z3192⟩⟩,⟨⟨Z495,Z4346,(R (R Z7699 u94 94) u99 99),Z495⟩,⟨Z1307,Z5135,Z1307,Z1307⟩,⟨(R Z2381 u112 112),(R (R Z6350 u21 21) u85 85),(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3331,Z7045,Z3331,Z3331⟩⟩,⟨⟨Z676,(R Z4582 u36 36),Z676,Z676⟩,⟨(R Z1499 u85 85),Z5441,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2748 u85 85),(R Z6580 u99 99),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3619,Z7172,Z3619,Z3619⟩⟩,⟨⟨Z906,(R (R Z4757 u8 8) u72 72),Z906,Z906⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R Z5747 u56 56),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R u121 Z2939 121),(R Z6776 u54 54),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3873,(R (R (R Z7321 u21 21) u85 85) u94 94),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3990 u8 8) u72 72),(R Z7364 u99 99),(R u65 Z21 65)⟩,⟨Z934,(R (R Z4787 u8 8) u72 72),Z934,Z934⟩,⟨(R u101 Z1901 101),(R (R Z5847 u56 56) u112 112),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2976 121),Z6821,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4156,(R (R (R Z7582 u21 21) u85 85) u94 94),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1184,(R (R (R Z4883 u8 8) u72 72) u112 112),Z1184,Z1184⟩,⟨(R u108 Z2257 108),(R Z6126 u94 94),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3246,(R (R Z6959 u21 21) u85 85),Z3246,Z3246⟩⟩,⟨⟨(R u91 Z550 91),(R Z4442 u112 112),(R Z7796 u99 99),(R u91 Z550 91)⟩,⟨(R u27 Z1377 27),Z5221,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R (R Z6414 u21 21) u85 85) u99 99),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3403,Z7087,Z3403,Z3403⟩⟩,⟨⟨(R Z722 u94 94),Z4640,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1520,Z5494,Z1520,Z1520⟩,⟨Z2804,(R Z6664 u54 54),Z2804,Z2804⟩,⟨Z3691,(R (R Z7215 u21 21) u85 85),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4024 u8 8) u72 72) u112 112),(R (R Z7489 u21 21) u85 85),(R u1 Z37 1)⟩,⟨Z989,(R (R Z4807 u8 8) u72 72),Z989,Z989⟩,⟨(R u37 Z1970 37),Z5923,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u108 Z3090 108),(R Z6871 u54 54),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z323 u8 8),Z4244,(R (R Z7618 u21 21) u85 85),(R Z323 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R (R Z4899 u8 8) u56 56) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z2291 37),Z6201,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3276,(R (R Z6989 u54 54) u94 94),Z3276,Z3276⟩⟩,⟨⟨(R u108 Z595 108),(R Z4486 u112 112),(R Z7846 u54 54),(R u108 Z595 108)⟩,⟨(R u27 Z1395 27),(R Z5366 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2591 u98 98) u116 116),(R (R Z6446 u21 21) u85 85),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3463,(R Z7109 u99 99),Z3463,Z3463⟩⟩,⟨⟨(R u80 Z759 80),(R Z4670 u112 112),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1584 91),Z5596,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2858 u103 103),(R Z6722 u99 99),(R Z2858 u103 103),(R Z2858 u103 103)⟩,⟨Z3754,(R Z7242 u94 94),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4068,(R (R Z7519 u54 54) u94 94),(R u1 Z89 1)⟩,⟨Z1032,(R (R (R Z4831 u8 8) u72 72) u112 112),Z1032,Z1032⟩,⟨(R (R (R Z2062 u72 72) u103 103) u112 112),Z5997,(R (R (R Z2062 u72 72) u103 103) u112 112),(R (R (R Z2062 u72 72) u103 103) u112 112)⟩,⟨(R u121 Z3149 121),(R Z6898 u54 54),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z455,Z4296,(R (R Z7657 u54 54) u99 99),Z455⟩,⟨(R Z1251 u72 72),Z5082,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2348,(R Z6249 u94 94),Z2348,Z2348⟩,⟨Z3308,Z7026,Z3308,Z3308⟩⟩,⟨⟨Z640,Z4542,Z640,Z640⟩,⟨(R u91 Z1427 91),(R Z5408 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R Z6499 u94 94) u99 99),(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,⟨Z3574,Z7147,Z3574,Z3574⟩⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),Z4728,(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨(R Z1631 u16 16),(R (R Z5668 u36 36) u56 56),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u57 Z2924 57),(R Z6753 u94 94),(R u57 Z2924 57),(R u57 Z2924 57)⟩,⟨Z3839,(R Z7291 u54 54),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4114,(R Z7558 u54 54),(R (R Z166 u8 8) u36 36)⟩,⟨Z1140,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1140,Z1140⟩,⟨(R u108 Z2147 108),(R Z6068 u99 99),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z3201,(R Z6921 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z501,Z4358,(R (R Z7724 u54 54) u94 94),Z501⟩,⟨Z1331,Z5146,Z1331,Z1331⟩,⟨Z2392,(R Z6358 u94 94),Z2392,Z2392⟩,⟨Z3351,Z7051,Z3351,Z3351⟩⟩,⟨⟨Z680,(R Z4594 u112 112),Z680,Z680⟩,⟨Z1504,(R Z5457 u112 112),Z1504,Z1504⟩,⟨Z2786,(R (R Z6590 u54 54) u99 99),Z2786,Z2786⟩,⟨Z3635,(R Z7177 u94 94),Z3635,Z3635⟩⟩,⟨⟨Z911,(R (R (R Z4761 u8 8) u72 72) u112 112),Z911,Z911⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z5771 u36 36) u112 112),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u121 Z2943 121),(R Z6795 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3879,(R (R Z7327 u21 21) u85 85),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3998 u8 8) u72 72),(R Z7369 u99 99),(R u65 Z25 65)⟩,⟨(R u27 Z947 27),(R (R (R Z4792 u8 8) u72 72) u112 112),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1933 101),(R Z5857 u56 56),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u121 Z2981 121),(R (R Z6830 u94 94) u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4178,(R (R (R Z7587 u21 21) u85 85) u94 94),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1196 u85 85),(R (R (R Z4887 u8 8) u72 72) u112 112),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2264 108),Z6137,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3258,(R (R Z6965 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨(R u91 Z558 91),(R Z4454 u56 56),Z7807,(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),(R Z5317 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2516 121),(R (R Z6419 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3417,Z7093,Z3417,Z3417⟩⟩,⟨⟨Z742,Z4648,Z742,Z742⟩,⟨Z1525,Z5506,Z1525,Z1525⟩,⟨Z2821,(R Z6702 u54 54),Z2821,Z2821⟩,⟨Z3708,(R (R Z7221 u21 21) u85 85),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4033 u8 8) u56 56) u72 72),(R (R Z7495 u21 21) u85 85),(R u1 Z41 1)⟩,⟨(R u52 Z1002 52),(R (R Z4811 u8 8) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1974 37),Z5956,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z3105,Z6877,Z3105,Z3105⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4254,(R (R (R Z7624 u21 21) u54 54) u85 85),(R (R Z349 u72 72) u103 103)⟩,⟨Z1229,(R (R Z4903 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u101 Z2311 101),Z6209,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3285 u56 56),(R Z7004 u99 99),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u80 Z603 80),Z4510,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u27 Z1399 27),(R (R Z5375 u36 36) u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u52 Z2597 52),(R Z6459 u99 99),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3527,(R Z7115 u54 54),Z3527,Z3527⟩⟩,⟨⟨Z765,Z4682,Z765,Z765⟩,⟨(R u91 Z1591 91),Z5606,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2893,(R Z6728 u54 54),Z2893,Z2893⟩,⟨Z3762,(R Z7263 u99 99),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4080,(R (R Z7536 u54 54) u99 99),(R u1 Z101 1)⟩,⟨(R Z1039 u116 116),(R (R Z4838 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u121 Z2096 121),(R Z6018 u54 54),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3161,Z6903,Z3161,Z3161⟩⟩,⟨⟨Z471,Z4310,(R Z7664 u54 54),Z471⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5099,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2354 u38 38),Z6269,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3314 u112 112),(R Z7035 u54 54),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨Z648,(R Z4554 u36 36),Z648,Z648⟩,⟨Z1446,(R Z5414 u56 56),Z1446,Z1446⟩,⟨(R u37 Z2712 37),(R Z6513 u94 94),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3593,Z7158,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4746 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u80 Z1642 80),Z5677,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2931 121),(R Z6761 u54 54),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3858,(R Z7309 u94 94),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z181,Z4124,(R Z7565 u54 54),Z181⟩,⟨(R (R Z1145 u85 85) u94 94),(R (R (R (R Z4861 u8 8) u36 36) u72 72) u112 112),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u108 Z2159 108),Z6082,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R Z3208 u94 94),(R Z6929 u54 54),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z508,Z4368,(R (R Z7773 u54 54) u99 99),Z508⟩,⟨(R Z1354 u94 94),(R Z5168 u56 56),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2420,(R Z6390 u54 54),Z2420,Z2420⟩,⟨Z3359,Z7056,Z3359,Z3359⟩⟩,⟨⟨Z690,(R Z4606 u56 56),Z690,Z690⟩,⟨Z1508,Z5462,Z1508,Z1508⟩,⟨Z2792,Z6605,Z2792,Z2792⟩,⟨Z3642,(R Z7185 u54 54),Z3642,Z3642⟩⟩,⟨⟨Z920,(R (R Z4766 u8 8) u72 72),Z920,Z920⟩,⟨(R u108 Z1862 108),(R (R Z5775 u36 36) u56 56),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2947 57),(R Z6803 u54 54),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3885,(R Z7332 u94 94),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3976 u8 8) u72 72),Z7341,(R u1 Z5 1)⟩,⟨Z926,(R (R Z4779 u8 8) u72 72),Z926,Z926⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z5780 u36 36),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u57 Z2953 57),(R (R Z6810 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z191,Z4138,(R (R Z7572 u21 21) u85 85),Z191⟩,⟨Z1155,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1155,Z1155⟩,⟨(R u108 Z2197 108),Z6096,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3231,(R Z6950 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u27 Z522 27),(R Z4396 u112 112),(R Z7785 u99 99),(R u27 Z522 27)⟩,⟨(R u27 Z1363 27),(R Z5189 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2432 u103 103) u112 112),(R (R Z6402 u21 21) u85 85),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3378,Z7063,Z3378,Z3378⟩⟩,⟨⟨Z702,(R Z4622 u112 112),Z702,Z702⟩,⟨Z1513,(R Z5470 u36 36),Z1513,Z1513⟩,⟨Z2797,(R Z6620 u54 54),Z2797,Z2797⟩,⟨Z3651,(R Z7206 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4008 u8 8) u72 72),Z7376,(R u65 Z30 65)⟩,⟨(R u91 Z971 91),(R (R Z4797 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1941 101),Z5867,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6851 u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z295 u72 72),Z4208,(R (R (R Z7603 u21 21) u85 85) u99 99),(R Z295 u72 72)⟩,⟨Z1201,(R (R Z4892 u8 8) u72 72),Z1201,Z1201⟩,⟨(R (R u108 Z2272 108) u112 112),Z6178,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3264,(R Z6971 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4468,Z7817,(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1387 91),(R Z5336 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u52 (R u34 Z2544 34) 52),(R (R Z6430 u21 21) u85 85),(R u52 (R u34 Z2544 34) 52),(R u52 (R u34 Z2544 34) 52)⟩,⟨Z3439,(R (R Z7099 u21 21) u85 85),Z3439,Z3439⟩⟩,⟨⟨(R u80 Z751 80),(R (R Z4657 u56 56) u112 112),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1560 27),(R Z5538 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2839,Z6713,Z2839,Z2839⟩,⟨Z3722,(R Z7227 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4042 u8 8) u72 72),(R Z7503 u99 99),(R u65 Z62 65)⟩,⟨(R u52 Z1009 52),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5974,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z3132 121),Z6887,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z429,Z4268,(R (R Z7632 u21 21) u85 85),Z429⟩,⟨Z1238,(R Z5053 u56 56),Z1238,Z1238⟩,⟨(R u101 Z2322 101),Z6232,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3294,Z7011,Z3294,Z3294⟩⟩,⟨⟨(R u80 Z608 80),Z4522,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u27 Z1404 27),(R Z5393 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2644 u99 99) u116 116),Z6472,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3547,(R Z7137 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u80 Z806 80),Z4702,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1603,(R Z5649 u56 56),Z1603,Z1603⟩,⟨Z2901,(R Z6739 u99 99),Z2901,Z2901⟩,⟨Z3809,Z7270,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4096 u112 112),(R Z7543 u54 54),(R u65 Z117 65)⟩,⟨Z1107,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1107,Z1107⟩,⟨Z2117,(R (R Z6050 u21 21) u85 85),Z2117,Z2117⟩,⟨Z3181,Z6911,Z3181,Z3181⟩⟩,⟨⟨Z484,Z4340,(R Z7679 u54 54),Z484⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5125,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2378 u112 112),Z6289,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3321,Z7041,Z3321,Z3321⟩⟩,⟨⟨Z669,(R Z4568 u36 36),Z669,Z669⟩,⟨(R (R Z1495 u85 85) u94 94),Z5431,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u101 Z2734 101),(R Z6571 u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3614,Z7165,Z3614,Z3614⟩⟩,⟨⟨Z896,(R (R Z4753 u8 8) u72 72),Z896,Z896⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5734 u56 56) u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2936 121),(R Z6768 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3864,Z7318,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z3984 u8 8) u72 72),(R (R Z7350 u54 54) u94 94),(R (R u1 Z18 1) u33 33)⟩,⟨Z931,(R (R Z4784 u8 8) u72 72),Z931,Z931⟩,⟨(R u101 Z1893 101),(R (R Z5843 u56 56) u112 112),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2973 121),(R (R Z6816 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4148,(R (R Z7577 u21 21) u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1181,(R (R (R Z4876 u8 8) u72 72) u112 112),Z1181,Z1181⟩,⟨(R u108 Z2251 108),(R (R Z6117 u21 21) u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3239,(R Z6956 u54 54),Z3239,Z3239⟩⟩,⟨⟨(R u91 Z544 91),(R Z4430 u36 36),(R Z7790 u99 99),(R u91 Z544 91)⟩,⟨(R u27 Z1369 27),(R Z5204 u56 56),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2438,(R (R (R Z6406 u21 21) u85 85) u94 94),Z2438,Z2438⟩,⟨Z3385,Z7083,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z710 80),Z4630,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1517,(R (R Z5490 u56 56) u112 112),Z1517,Z1517⟩,⟨Z2801,Z6627,Z2801,Z2801⟩,⟨Z3670,(R Z7212 u54 54),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4016 u8 8) u72 72),(R Z7395 u54 54),(R u65 Z34 65)⟩,⟨(R u91 Z980 91),(R (R Z4802 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1961 37),Z5887,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6860 u54 54),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z300,(R Z4226 u112 112),(R (R (R Z7609 u21 21) u54 54) u85 85),Z300⟩,⟨Z1212,(R (R Z4896 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u37 Z2278 37),Z6186,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3270,(R Z6979 u54 54),Z3270,Z3270⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4480,(R Z7840 u54 54),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1391 91),Z5352,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2585,(R (R Z6442 u21 21) u85 85),Z2585,Z2585⟩,⟨Z3449,(R (R Z7105 u21 21) u85 85),Z3449,Z3449⟩⟩,⟨⟨(R u80 Z755 80),(R Z4664 u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u27 Z1571 27),Z5587,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2855 u103 103),(R (R Z6718 u21 21) u85 85),(R Z2855 u103 103),(R Z2855 u103 103)⟩,⟨Z3746,(R Z7235 u54 54),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,(R (R Z7513 u94 94) u99 99),(R u65 Z67 65)⟩,⟨Z1026,(R (R Z4827 u8 8) u72 72),Z1026,Z1026⟩,⟨(R (R (R Z2059 u72 72) u103 103) u112 112),(R Z5985 u94 94),(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R (R Z2059 u72 72) u103 103) u112 112)⟩,⟨(R u121 Z3142 121),Z6893,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4286 u112 112),(R Z7652 u99 99),(R u65 Z443 65)⟩,⟨(R Z1248 u72 72),Z5072,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2341,(R (R Z6244 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3301,Z7022,Z3301,Z3301⟩⟩,⟨⟨Z618,Z4530,Z618,Z618⟩,⟨(R u91 Z1424 91),(R Z5402 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u52 Z2651 52),(R Z6484 u54 54),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3569,(R Z7143 u99 99),Z3569,Z3569⟩⟩,⟨⟨(R (R u80 (R Z825 u72 72) 80) u112 112),(R Z4718 u56 56),(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,⟨Z1628,(R Z5659 u56 56),Z1628,Z1628⟩,⟨(R Z2910 u116 116),Z6750,(R Z2910 u116 116),(R Z2910 u116 116)⟩,⟨Z3833,Z7282,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4104,(R Z7554 u54 54),(R Z162 u8 8)⟩,⟨Z1133,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1133,Z1133⟩,⟨(R u34 Z2135 34),(R Z6065 u99 99),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨Z3195,Z6916,Z3195,Z3195⟩⟩,⟨⟨Z497,Z4348,(R (R Z7703 u94 94) u99 99),Z497⟩,⟨Z1324,Z5136,Z1324,Z1324⟩,⟨Z2382,(R (R Z6352 u21 21) u85 85),Z2382,Z2382⟩,⟨Z3337,Z7047,Z3337,Z3337⟩⟩,⟨⟨Z677,(R Z4584 u36 36),Z677,Z677⟩,⟨Z1501,Z5443,Z1501,Z1501⟩,⟨Z2780,(R Z6582 u99 99),Z2780,Z2780⟩,⟨Z3620,Z7174,Z3620,Z3620⟩⟩,⟨⟨Z907,(R (R (R Z4758 u8 8) u36 36) u72 72),Z907,Z907⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R Z5748 u56 56),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u121 Z2940 121),Z6777,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3874,(R (R (R Z7323 u21 21) u85 85) u99 99),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3992 u8 8) u72 72),(R Z7365 u99 99),(R u65 Z22 65)⟩,⟨Z935,(R (R Z4788 u8 8) u72 72),Z935,Z935⟩,⟨(R u101 Z1902 101),(R (R Z5849 u56 56) u112 112),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2977 121),Z6823,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4160,(R (R (R Z7583 u21 21) u85 85) u94 94),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1193,(R (R (R Z4884 u8 8) u72 72) u112 112),Z1193,Z1193⟩,⟨(R u108 Z2258 108),(R Z6134 u99 99),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3247,(R (R (R Z6960 u21 21) u85 85) u94 94),Z3247,Z3247⟩⟩,⟨⟨(R u91 Z554 91),(R Z4444 u112 112),Z7803,(R u91 Z554 91)⟩,⟨(R u91 Z1378 91),Z5282,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R (R Z6416 u21 21) u85 85) u99 99),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3412,Z7089,Z3412,Z3412⟩⟩,⟨⟨Z724,Z4642,Z724,Z724⟩,⟨Z1521,Z5496,Z1521,Z1521⟩,⟨Z2805,(R Z6678 u54 54),Z2805,Z2805⟩,⟨Z3692,(R (R (R Z7216 u21 21) u85 85) u94 94),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4026 u8 8) u72 72),(R (R (R Z7490 u21 21) u85 85) u94 94),(R u1 Z38 1)⟩,⟨Z992,(R (R Z4808 u8 8) u72 72),Z992,Z992⟩,⟨(R u37 Z1971 37),Z5953,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u108 Z3094 108),Z6872,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z324 u8 8),Z4246,(R (R (R Z7620 u21 21) u54 54) u85 85),(R Z324 u8 8)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R (R Z4900 u8 8) u56 56) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z2304 101),Z6202,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3277,(R Z6990 u94 94),Z3277,Z3277⟩⟩,⟨⟨(R u80 Z596 80),(R Z4498 u56 56),Z7848,(R u80 Z596 80)⟩,⟨(R u27 Z1396 27),Z5370,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2592 u98 98),(R Z6449 u94 94),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3477,Z7110,Z3477,Z3477⟩⟩,⟨⟨(R u80 Z760 80),(R Z4672 u112 112),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1585 91),(R Z5598 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2887,Z6723,Z2887,Z2887⟩,⟨Z3756,(R (R Z7245 u54 54) u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4072,(R Z7520 u94 94),(R u1 Z92 1)⟩,⟨Z1036,(R (R (R Z4834 u8 8) u56 56) u72 72),Z1036,Z1036⟩,⟨(R u57 Z2067 57),Z6005,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3150 121),Z6899,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z459,(R Z4298 u56 56),(R Z7658 u99 99),Z459⟩,⟨(R Z1252 u72 72),Z5089,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2350 u38 38),(R Z6257 u99 99),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3311 u112 112),(R Z7028 u54 54),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z642,Z4544,Z642,Z642⟩,⟨(R u91 Z1428 91),Z5411,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R Z6500 u94 94) u99 99),(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨Z3577,(R Z7149 u54 54),Z3577,Z3577⟩⟩,⟨⟨(R (R u80 (R Z829 u72 72) 80) u112 112),Z4730,(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,⟨(R Z1632 u16 16),(R Z5670 u36 36),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u57 Z2925 57),(R Z6755 u99 99),(R u57 Z2925 57),(R u57 Z2925 57)⟩,⟨Z3840,Z7292,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4116,Z7559,(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1142 u85 85) u94 94),(R (R Z4856 u8 8) u72 72),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2150,Z6070,Z2150,Z2150⟩,⟨Z3205,(R Z6923 u99 99),Z3205,Z3205⟩⟩,⟨⟨Z504,Z4360,(R (R Z7730 u54 54) u94 94),Z504⟩,⟨Z1347,(R Z5155 u36 36),Z1347,Z1347⟩,⟨Z2401,(R Z6366 u99 99),Z2401,Z2401⟩,⟨Z3352,Z7052,Z3352,Z3352⟩⟩,⟨⟨Z681,(R Z4596 u112 112),Z681,Z681⟩,⟨Z1505,Z5459,Z1505,Z1505⟩,⟨Z2788,(R (R Z6591 u54 54) u99 99),Z2788,Z2788⟩,⟨Z3637,(R Z7179 u99 99),Z3637,Z3637⟩⟩,⟨⟨Z913,(R (R Z4762 u8 8) u72 72),Z913,Z913⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z5772 u36 36) u112 112),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u121 Z2944 121),(R Z6797 u99 99),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z3880,(R (R (R Z7329 u21 21) u54 54) u85 85),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4000 u8 8) u72 72),Z7371,(R u65 Z26 65)⟩,⟨(R u27 Z954 27),(R (R Z4793 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1934 101),(R Z5859 u56 56),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2982 121),(R Z6833 u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4186,(R (R (R Z7597 u21 21) u85 85) u99 99),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1197 u85 85),(R (R (R Z4888 u8 8) u72 72) u112 112),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2265 108),Z6138,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3259,(R (R Z6966 u21 21) u85 85),Z3259,Z3259⟩⟩,⟨⟨Z560,Z4458,Z7810,Z560⟩,⟨(R u91 Z1382 91),(R Z5320 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u121 Z2529 121),(R (R Z6420 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3432,Z7094,Z3432,Z3432⟩⟩,⟨⟨Z744,(R Z4650 u112 112),Z744,Z744⟩,⟨Z1553,Z5507,Z1553,Z1553⟩,⟨Z2824,(R Z6704 u54 54),Z2824,Z2824⟩,⟨Z3713,(R (R Z7222 u21 21) u85 85),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R (R Z4034 u8 8) u56 56) u72 72),(R (R Z7496 u21 21) u85 85),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1003,(R (R Z4812 u8 8) u72 72),Z1003,Z1003⟩,⟨Z2011,Z5958,Z2011,Z2011⟩,⟨(R u57 Z3106 57),(R Z6881 u54 54),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4256,(R (R Z7625 u21 21) u85 85),(R (R Z350 u72 72) u103 103)⟩,⟨Z1231,Z4906,Z1231,Z1231⟩,⟨(R u101 Z2313 101),(R Z6222 u54 54),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3288 u56 56),(R (R Z7006 u54 54) u99 99),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4512,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u27 Z1400 27),(R Z5376 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u52 Z2600 52),Z6461,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3530,Z7116,Z3530,Z3530⟩⟩,⟨⟨Z768,Z4684,Z768,Z768⟩,⟨(R u91 Z1592 91),(R (R Z5613 u36 36) u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2894,Z6729,Z2894,Z2894⟩,⟨Z3763,(R Z7264 u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4082 u36 36),(R Z7537 u99 99),(R u1 Z103 1)⟩,⟨(R Z1040 u116 116),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u121 Z2102 121),Z6030,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3170,(R (R Z6904 u21 21) u85 85),Z3170,Z3170⟩⟩,⟨⟨Z472,Z4318,Z7665,Z472⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5100,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2365,Z6273,Z2365,Z2365⟩,⟨(R Z3315 u112 112),Z7036,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨Z660,(R Z4558 u36 36),Z660,Z660⟩,⟨Z1457,Z5415,Z1457,Z1457⟩,⟨(R u37 Z2714 37),(R Z6525 u94 94),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3596,(R Z7160 u54 54),Z3596,Z3596⟩⟩,⟨⟨(R Z878 u85 85),(R (R (R Z4747 u8 8) u56 56) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u80 Z1649 80),(R Z5711 u36 36),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2932 121),Z6762,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3859,(R Z7311 u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z187,Z4126,Z7566,Z187⟩,⟨(R (R Z1146 u85 85) u94 94),(R (R (R Z4862 u8 8) u36 36) u72 72),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R Z2168 u98 98),Z6084,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R Z3209 u94 94),Z6931,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z509,Z4386,(R Z7774 u99 99),Z509⟩,⟨(R Z1355 u94 94),Z5171,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2424,Z6394,Z2424,Z2424⟩,⟨Z3372,(R Z7057 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z691,Z4612,Z691,Z691⟩,⟨Z1509,Z5463,Z1509,Z1509⟩,⟨Z2793,Z6608,Z2793,Z2793⟩,⟨Z3644,Z7187,Z3644,Z3644⟩⟩,⟨⟨Z921,(R (R Z4768 u8 8) u72 72),Z921,Z921⟩,⟨(R (R (R Z1867 u98 98) u99 99) u116 116),(R Z5776 u36 36),(R (R (R Z1867 u98 98) u99 99) u116 116),(R (R (R Z1867 u98 98) u99 99) u116 116)⟩,⟨(R u57 Z2949 57),Z6804,(R u57 Z2949 57),(R u57 Z2949 57)⟩,⟨Z3887,(R Z7334 u99 99),Z3887,Z3887⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3978 u8 8) u72 72),(R (R Z7344 u94 94) u99 99),(R u1 Z8 1)⟩,⟨Z927,(R (R Z4781 u8 8) u72 72),Z927,Z927⟩,⟨(R u101 Z1890 101),(R (R Z5783 u36 36) u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2954 57),(R (R Z6812 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z192 u72 72),Z4142,(R (R Z7573 u21 21) u85 85),(R Z192 u72 72)⟩,⟨Z1157,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1157,Z1157⟩,⟨(R u108 Z2203 108),Z6100,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3232,Z6951,Z3232,Z3232⟩⟩,⟨⟨(R u27 Z531 27),(R Z4406 u56 56),(R Z7786 u99 99),(R u27 Z531 27)⟩,⟨(R u27 Z1365 27),Z5191,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R Z6403 u21 21) u85 85),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3380,Z7066,Z3380,Z3380⟩⟩,⟨⟨Z704,(R Z4624 u112 112),Z704,Z704⟩,⟨Z1514,(R Z5472 u36 36),Z1514,Z1514⟩,⟨Z2798,Z6622,Z2798,Z2798⟩,⟨Z3661,Z7207,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4010 u8 8) u36 36) u72 72),(R Z7385 u54 54),(R u65 Z31 65)⟩,⟨(R u91 Z973 91),(R (R Z4798 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1957 u98 98),(R Z5869 u56 56),(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6853 u54 54) u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z296 u72 72),Z4212,(R (R (R Z7604 u21 21) u85 85) u99 99),(R Z296 u72 72)⟩,⟨Z1202,(R (R Z4893 u8 8) u72 72),Z1202,Z1202⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R Z6181 u21 21) u85 85),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3265,(R Z6973 u99 99),Z3265,Z3265⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4470,(R Z7834 u54 54),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1388 91),Z5341,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u52 (R u34 Z2555 34) 52),(R (R (R Z6438 u21 21) u54 54) u85 85),(R u52 (R u34 Z2555 34) 52),(R u52 (R u34 Z2555 34) 52)⟩,⟨Z3441,(R (R Z7101 u21 21) u85 85),Z3441,Z3441⟩⟩,⟨⟨(R u80 Z752 80),(R (R Z4658 u56 56) u112 112),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1565 27),(R (R Z5568 u56 56) u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2841,Z6714,Z2841,Z2841⟩,⟨Z3742,(R Z7229 u99 99),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4044 u8 8) u72 72),Z7504,(R u65 Z63 65)⟩,⟨Z1016,(R (R Z4823 u8 8) u72 72),Z1016,Z1016⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z5977 u21 21) u85 85),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z3136 121),(R (R Z6888 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4270,(R Z7637 u94 94),(R u65 Z434 65)⟩,⟨Z1240,Z5058,Z1240,Z1240⟩,⟨Z2325,Z6238,Z2325,Z2325⟩,⟨Z3295,(R Z7013 u54 54),Z3295,Z3295⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4524,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u91 Z1421 91),(R (R Z5399 u56 56) u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2645 u99 99) u116 116),Z6473,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3550,(R Z7139 u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u80 Z809 80),(R Z4710 u56 56),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1606,Z5655,Z1606,Z1606⟩,⟨Z2905,Z6740,Z2905,Z2905⟩,⟨Z3823,Z7271,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4098,Z7544,(R u65 Z125 65)⟩,⟨Z1109,(R (R Z4846 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u34 Z2122 34),(R (R Z6052 u21 21) u85 85),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨Z3186,Z6912,Z3186,Z3186⟩⟩,⟨⟨Z488,(R Z4342 u112 112),Z7680,Z488⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5127,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2379 u112 112),Z6290,(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3322,(R Z7042 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z670,(R Z4570 u36 36),Z670,Z670⟩,⟨(R Z1496 u94 94),Z5432,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u101 Z2738 101),(R Z6572 u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3615,Z7166,Z3615,Z3615⟩⟩,⟨⟨Z898,(R (R Z4755 u8 8) u72 72),Z898,Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5736 u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2937 121),(R Z6770 u99 99),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3866,Z7319,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3986 u8 8) u72 72),(R Z7351 u94 94),(R u65 Z19 65)⟩,⟨Z932,(R (R Z4785 u8 8) u72 72),Z932,Z932⟩,⟨(R u101 Z1898 101),(R Z5845 u112 112),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2974 121),(R (R Z6817 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4150 u36 36),(R (R (R (R Z7579 u21 21) u85 85) u94 94) u99 99),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1182,(R (R Z4878 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u108 Z2252 108),(R (R Z6118 u21 21) u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3240,Z6957,Z3240,Z3240⟩⟩,⟨⟨(R u91 Z546 91),Z4438,(R (R Z7794 u54 54) u99 99),(R u91 Z546 91)⟩,⟨(R u27 Z1372 27),Z5214,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2443,(R (R (R Z6408 u21 21) u85 85) u94 94),Z2443,Z2443⟩,⟨Z3388,(R Z7084 u94 94),Z3388,Z3388⟩⟩,⟨⟨(R u80 Z712 80),Z4632,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1518,(R Z5492 u112 112),Z1518,Z1518⟩,⟨Z2802,Z6628,Z2802,Z2802⟩,⟨Z3689,Z7213,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4020 u8 8) u72 72),(R Z7396 u54 54),Z35⟩,⟨(R u91 Z982 91),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1962 37),Z5899,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z3052,Z6862,Z3052,Z3052⟩⟩,⟨⟨(R Z321 u8 8),(R Z4228 u112 112),(R (R Z7610 u21 21) u85 85),(R Z321 u8 8)⟩,⟨(R Z1223 u56 56),(R (R Z4897 u8 8) u72 72),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u37 Z2285 37),(R Z6189 u94 94),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3271,(R (R Z6983 u94 94) u99 99),Z3271,Z3271⟩⟩,⟨⟨(R u80 Z592 80),Z4482,(R Z7841 u54 54),(R u80 Z592 80)⟩,⟨(R u91 Z1393 91),Z5354,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z6443 u21 21) u85 85),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3460,(R (R Z7106 u21 21) u85 85),Z3460,Z3460⟩⟩,⟨⟨(R u80 Z757 80),(R Z4666 u112 112),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u27 Z1572 27),(R Z5588 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2856 u103 103),Z6719,(R Z2856 u103 103),(R Z2856 u103 103)⟩,⟨Z3749,Z7236,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4058,(R Z7516 u94 94),(R u65 Z69 65)⟩,⟨Z1027,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1027,Z1027⟩,⟨(R (R Z2060 u72 72) u103 103),(R Z5993 u99 99),(R (R Z2060 u72 72) u103 103),(R (R Z2060 u72 72) u103 103)⟩,⟨(R u121 Z3143 121),Z6895,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4288 u112 112),(R Z7654 u99 99),(R u65 Z447 65)⟩,⟨Z1249,Z5075,Z1249,Z1249⟩,⟨Z2342,Z6245,Z2342,Z2342⟩,⟨Z3303,(R Z7024 u54 54),Z3303,Z3303⟩⟩,⟨⟨Z621,Z4534,Z621,Z621⟩,⟨(R u91 Z1425 91),(R Z5404 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u52 Z2656 52),(R (R Z6497 u94 94) u99 99),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3570,(R Z7144 u99 99),Z3570,Z3570⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R Z4720 u56 56),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R Z1629 u16 16),Z5661,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2911 u116 116),(R (R Z6751 u21 21) u85 85),(R Z2911 u116 116),(R Z2911 u116 116)⟩,⟨Z3835,(R Z7284 u54 54),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4106 u56 56),Z7555,(R (R Z163 u8 8) u36 36)⟩,⟨Z1134,(R (R (R Z4852 u8 8) u72 72) u112 112),Z1134,Z1134⟩,⟨(R Z2140 u44 44),(R Z6066 u99 99),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z3196,(R (R Z6919 u21 21) u85 85),Z3196,Z3196⟩⟩,⟨⟨Z498,Z4350,(R (R Z7720 u54 54) u94 94),Z498⟩,⟨Z1329,(R Z5138 u36 36),Z1329,Z1329⟩,⟨Z2388,Z6354,Z2388,Z2388⟩,⟨Z3339,Z7048,Z3339,Z3339⟩⟩,⟨⟨Z678,(R Z4586 u36 36),Z678,Z678⟩,⟨Z1502,Z5452,Z1502,Z1502⟩,⟨Z2781,(R Z6583 u99 99),Z2781,Z2781⟩,⟨Z3632,(R (R Z7175 u21 21) u85 85),Z3632,Z3632⟩⟩,⟨⟨Z909,(R (R Z4759 u8 8) u72 72),Z909,Z909⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z5749 u56 56),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u121 Z2941 121),Z6778,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3875,(R (R Z7324 u21 21) u85 85),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3994 u8 8) u72 72),(R (R Z7367 u54 54) u99 99),(R u65 Z23 65)⟩,⟨(R u27 Z941 27),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1903 101),(R Z5851 u112 112),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2978 121),(R Z6826 u54 54),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z247,(R Z4162 u112 112),(R (R (R (R Z7585 u21 21) u54 54) u85 85) u94 94),Z247⟩,⟨Z1194,(R (R (R (R Z4885 u8 8) u56 56) u72 72) u112 112),Z1194,Z1194⟩,⟨(R u108 Z2259 108),(R Z6135 u99 99),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3251,(R (R (R Z6962 u21 21) u85 85) u99 99),Z3251,Z3251⟩⟩,⟨⟨(R u91 Z555 91),Z4446,(R Z7805 u54 54),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),(R Z5293 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z6417 u21 21) u85 85),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3413,Z7090,Z3413,Z3413⟩⟩,⟨⟨Z738,Z4644,Z738,Z738⟩,⟨Z1522,(R Z5503 u56 56),Z1522,Z1522⟩,⟨Z2806,(R Z6680 u54 54),Z2806,Z2806⟩,⟨Z3694,(R (R (R Z7218 u21 21) u85 85) u99 99),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z4028 u8 8) u72 72),(R (R (R Z7492 u21 21) u85 85) u99 99),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u52 Z999 52),(R (R (R Z4809 u8 8) u56 56) u72 72),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1972 37),Z5954,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u108 Z3097 108),Z6873,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z326,Z4250,(R (R Z7621 u21 21) u85 85),Z326⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4901 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2307 101),Z6203,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3280,(R Z7001 u99 99),Z3280,Z3280⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4502,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u27 Z1397 27),Z5372,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6450 u94 94),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3483,Z7112,Z3483,Z3483⟩⟩,⟨⟨Z761,Z4674,Z761,Z761⟩,⟨(R u91 Z1586 91),(R Z5601 u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2888,Z6725,Z2888,Z2888⟩,⟨Z3758,(R Z7257 u99 99),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4076,(R Z7531 u99 99),(R u1 Z99 1)⟩,⟨(R Z1037 u116 116),(R (R Z4836 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u57 Z2074 57),Z6009,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z3155,Z6900,Z3155,Z3155⟩⟩,⟨⟨Z463,Z4306,Z7661,Z463⟩,⟨(R Z1253 u72 72),Z5090,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2351 u38 38),Z6261,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3312,Z7029,Z3312,Z3312⟩⟩,⟨⟨Z643,Z4546,Z643,Z643⟩,⟨(R u91 Z1429 91),(R Z5412 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),(R Z6501 u94 94),(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,⟨Z3579,Z7150,Z3579,Z3579⟩⟩,⟨⟨(R Z852 u21 21),Z4732,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u80 Z1640 80),Z5674,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2929 57),Z6756,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3841,(R (R Z7307 u21 21) u85 85),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z175,Z4118,Z7560,Z175⟩,⟨(R (R Z1143 u85 85) u94 94),(R (R Z4857 u8 8) u72 72),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u108 Z2155 108),Z6072,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z3206 u94 94),Z6924,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z506,Z4362,(R Z7770 u99 99),Z506⟩,⟨Z1348,Z5159,Z1348,Z1348⟩,⟨Z2403,Z6369,Z2403,Z2403⟩,⟨Z3353,Z7054,Z3353,Z3353⟩⟩,⟨⟨Z688,Z4598,Z688,Z688⟩,⟨Z1506,(R Z5460 u56 56),Z1506,Z1506⟩,⟨Z2790,(R (R Z6592 u54 54) u99 99),Z2790,Z2790⟩,⟨Z3639,Z7180,Z3639,Z3639⟩⟩,⟨⟨Z914,(R (R (R Z4764 u8 8) u56 56) u72 72),Z914,Z914⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z5773 u36 36) u112 112),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u121 Z2945 121),Z6800,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3881,(R (R Z7330 u21 21) u85 85),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4002 u8 8) u72 72),Z7372,(R u65 Z27 65)⟩,⟨(R u91 Z964 91),(R (R Z4794 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1935 101),Z5862,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6836 u54 54) u94 94),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4188,(R (R (R Z7599 u21 21) u85 85) u99 99),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1198 u85 85),(R (R Z4889 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2269 108),Z6139,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3260,(R (R (R Z6968 u21 21) u54 54) u85 85),Z3260,Z3260⟩⟩,⟨⟨Z565,Z4462,Z7811,Z565⟩,⟨(R u91 Z1383 91),Z5321,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u121 Z2532 121),(R (R Z6425 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3433,(R (R Z7095 u21 21) u85 85),Z3433,Z3433⟩⟩,⟨⟨(R Z745 u16 16),(R Z4652 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u27 Z1554 27),Z5508,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2831 u56 56),(R Z6705 u54 54),(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3716,(R (R (R Z7224 u21 21) u54 54) u85 85),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4036 u8 8) u56 56) u72 72),(R (R (R Z7498 u21 21) u54 54) u85 85),(R u1 Z43 1)⟩,⟨(R u52 Z1005 52),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5961,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u57 Z3112 57),(R Z6882 u54 54),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z352 u103 103),Z4262,(R (R Z7626 u21 21) u85 85),(R Z352 u103 103)⟩,⟨Z1232,(R Z4959 u112 112),Z1232,Z1232⟩,⟨(R u101 Z2316 101),(R Z6224 u54 54),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3290 u56 56),(R Z7007 u99 99),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z605,(R Z4514 u36 36),Z605,Z605⟩,⟨(R u27 Z1401 27),(R Z5377 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2633,Z6464,Z2633,Z2633⟩,⟨Z3531,(R (R Z7119 u94 94) u99 99),Z3531,Z3531⟩⟩,⟨⟨Z770,Z4686,Z770,Z770⟩,⟨(R u91 Z1596 91),(R (R Z5634 u56 56) u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2895,Z6730,Z2895,Z2895⟩,⟨Z3764,Z7266,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4090,(R Z7538 u99 99),(R u1 Z104 1)⟩,⟨(R Z1041 u116 116),(R (R (R Z4842 u8 8) u72 72) u112 112),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u121 Z2106 121),Z6032,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3174,(R Z6906 u94 94),Z3174,Z3174⟩⟩,⟨⟨Z475,Z4322,Z7673,Z475⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5109,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2374,(R Z6282 u54 54),Z2374,Z2374⟩,⟨(R Z3316 u112 112),Z7037,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z665,(R (R Z4562 u36 36) u112 112),Z665,Z665⟩,⟨(R Z1469 u21 21),Z5416,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R Z2722 u21 21) u54 54),(R Z6526 u94 94),(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩,⟨Z3602,Z7161,Z3602,Z3602⟩⟩,⟨⟨Z883,(R (R Z4749 u8 8) u72 72),Z883,Z883⟩,⟨(R u80 Z1651 80),(R (R Z5713 u36 36) u56 56),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u121 Z2933 121),Z6763,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3860,Z7312,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4130,(R (R (R Z7567 u21 21) u85 85) u94 94),(R Z188 u72 72)⟩,⟨(R Z1147 u94 94),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2170,(R Z6090 u54 54),Z2170,Z2170⟩,⟨(R Z3210 u94 94),(R (R Z6946 u21 21) u85 85),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z510,Z4388,(R Z7775 u99 99),Z510⟩,⟨(R Z1356 u94 94),(R (R Z5174 u56 56) u112 112),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2427,Z6395,Z2427,Z2427⟩,⟨Z3373,(R Z7059 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z698 80),Z4614,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1510,(R Z5467 u36 36),Z1510,Z1510⟩,⟨Z2794,Z6609,Z2794,Z2794⟩,⟨Z3645,(R (R Z7202 u21 21) u85 85),Z3645,Z3645⟩⟩,⟨⟨Z922,(R (R Z4772 u8 8) u72 72),Z922,Z922⟩,⟨(R u37 Z1879 37),(R Z5777 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2950 57),(R (R Z6806 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨Z3888,Z7335,Z3888,Z3888⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3980 u8 8) u72 72),(R Z7347 u94 94),(R u1 Z9 1)⟩,⟨Z929,(R (R Z4782 u8 8) u72 72),Z929,Z929⟩,⟨(R u101 Z1891 101),(R (R Z5784 u36 36) u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2955 57),(R (R Z6813 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z193 u72 72),Z4144,(R (R (R Z7575 u21 21) u54 54) u85 85),(R Z193 u72 72)⟩,⟨Z1158,(R (R (R Z4869 u8 8) u72 72) u112 112),Z1158,Z1158⟩,⟨Z2209,Z6102,Z2209,Z2209⟩,⟨Z3233,Z6953,Z3233,Z3233⟩⟩,⟨⟨(R u27 Z532 27),Z4422,(R (R Z7788 u54 54) u99 99),(R u27 Z532 27)⟩,⟨(R u27 Z1366 27),(R Z5198 u36 36),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R Z2434 u103 103),(R (R Z6404 u21 21) u85 85),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3382,Z7067,Z3382,Z3382⟩⟩,⟨⟨Z706,Z4626,Z706,Z706⟩,⟨Z1515,(R Z5481 u112 112),Z1515,Z1515⟩,⟨Z2799,Z6625,Z2799,Z2799⟩,⟨Z3663,Z7209,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4012 u8 8) u36 36) u72 72),Z7386,(R u65 Z32 65)⟩,⟨(R u91 Z977 91),(R (R Z4800 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1959 37),(R Z5870 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6855 u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4214 u36 36),(R (R Z7606 u21 21) u85 85),(R Z297 u72 72)⟩,⟨Z1203,(R (R (R Z4894 u8 8) u56 56) u72 72),Z1203,Z1203⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R Z6182 u21 21) u85 85),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3267,Z6974,Z3267,Z3267⟩⟩,⟨⟨(R Z589 u44 44),(R Z4474 u36 36),Z7835,(R Z589 u44 44)⟩,⟨(R u91 Z1389 91),(R Z5348 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u52 (R u34 Z2557 34) 52),(R (R (R Z6440 u21 21) u54 54) u85 85),(R u52 (R u34 Z2557 34) 52),(R u52 (R u34 Z2557 34) 52)⟩,⟨Z3443,(R (R Z7102 u21 21) u85 85),Z3443,Z3443⟩⟩,⟨⟨(R u80 Z753 80),(R (R Z4660 u56 56) u112 112),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1566 27),(R Z5577 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2850,Z6715,Z2850,Z2850⟩,⟨Z3743,Z7230,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4046 u8 8) u72 72),Z7506,(R u65 Z64 65)⟩,⟨Z1018,(R (R Z4825 u8 8) u72 72),Z1018,Z1018⟩,⟨Z2049,(R (R Z5978 u21 21) u85 85),Z2049,Z2049⟩,⟨(R u121 Z3137 121),Z6889,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4278,(R Z7638 u94 94),(R u65 Z437 65)⟩,⟨Z1242,Z5065,Z1242,Z1242⟩,⟨Z2329,(R (R Z6241 u21 21) u85 85),Z2329,Z2329⟩,⟨Z3297,Z7014,Z3297,Z3297⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4526 u112 112),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u91 Z1422 91),(R Z5400 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2646 u99 99),Z6476,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3563,(R Z7140 u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u80 Z815 80),(R Z4714 u56 56),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1621,(R Z5656 u112 112),Z1621,Z1621⟩,⟨(R Z2907 u116 116),(R Z6745 u54 54),(R Z2907 u116 116),(R Z2907 u116 116)⟩,⟨Z3824,Z7278,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,Z7545,(R u65 Z126 65)⟩,⟨Z1112,(R (R Z4847 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u34 Z2126 34),Z6054,(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨Z3187,(R Z6914 u54 54),Z3187,Z3187⟩⟩,⟨⟨Z491,(R Z4344 u112 112),(R Z7685 u54 54),Z491⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5128 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2380,Z6292,Z2380,Z2380⟩,⟨Z3326,(R Z7044 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z671,(R (R Z4576 u36 36) u56 56),Z671,Z671⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5436 u112 112),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u101 Z2740 101),(R Z6577 u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3616,(R Z7170 u54 54),Z3616,Z3616⟩⟩,⟨⟨Z901,(R (R Z4756 u8 8) u72 72),Z901,Z901⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z5746,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R u121 Z2938 121),Z6773,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3868,(R (R Z7320 u21 21) u85 85),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3988 u8 8) u72 72),(R Z7362 u99 99),(R u65 Z20 65)⟩,⟨Z933,(R (R Z4786 u8 8) u72 72),Z933,Z933⟩,⟨(R u101 Z1899 101),(R Z5846 u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2975 121),(R Z6820 u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4152 u36 36),(R (R (R Z7580 u21 21) u85 85) u94 94),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1183,(R (R Z4882 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u108 Z2253 108),Z6122,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3245,Z6958,Z3245,Z3245⟩⟩,⟨⟨(R u91 Z548 91),Z4440,(R (R Z7795 u54 54) u99 99),(R u91 Z548 91)⟩,⟨(R u27 Z1376 27),(R Z5215 u112 112),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2449,(R (R (R Z6413 u21 21) u85 85) u99 99),Z2449,Z2449⟩,⟨Z3390,(R Z7086 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z715,(R Z4634 u56 56),Z715,Z715⟩,⟨Z1519,(R Z5493 u112 112),Z1519,Z1519⟩,⟨Z2803,(R Z6662 u54 54),Z2803,Z2803⟩,⟨Z3690,Z7214,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4022 u8 8) u72 72) u112 112),Z7397,(R u1 Z36 1)⟩,⟨Z985,(R (R (R Z4806 u8 8) u72 72) u112 112),Z985,Z985⟩,⟨(R u37 Z1969 37),(R (R Z5902 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z3075 u44 44),Z6869,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z322 u8 8),Z4242,(R (R Z7611 u21 21) u85 85),(R Z322 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R (R Z4898 u8 8) u56 56) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z2290 37),(R Z6197 u99 99),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3274,(R Z6986 u94 94),Z3274,Z3274⟩⟩,⟨⟨Z593,Z4484,Z7842,Z593⟩,⟨Z1394,(R Z5359 u56 56),Z1394,Z1394⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z6445 u21 21) u85 85),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3462,(R Z7107 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u80 Z758 80),(R Z4668 u112 112),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1580 91),(R Z5594 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2857 u103 103),(R Z6720 u94 94),(R Z2857 u103 103),(R Z2857 u103 103)⟩,⟨Z3750,(R (R Z7239 u94 94) u99 99),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z88,Z4062,(R Z7517 u94 94),Z88⟩,⟨Z1029,(R (R Z4829 u8 8) u72 72),Z1029,Z1029⟩,⟨(R (R (R Z2061 u72 72) u103 103) u112 112),(R Z5996 u99 99),(R (R (R Z2061 u72 72) u103 103) u112 112),(R (R (R Z2061 u72 72) u103 103) u112 112)⟩,⟨(R u121 Z3144 121),Z6896,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4290,(R Z7655 u99 99),(R u65 Z450 65)⟩,⟨(R Z1250 u72 72),Z5077,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2345,Z6246,Z2345,Z2345⟩,⟨Z3305,Z7025,Z3305,Z3305⟩⟩,⟨⟨Z639,(R Z4538 u56 56),Z639,Z639⟩,⟨(R u91 Z1426 91),Z5407,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u52 Z2662 52),(R (R Z6498 u94 94) u99 99),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3572,Z7146,Z3572,Z3572⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z4726,(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R Z1630 u16 16),Z5662,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u57 Z2918 57),Z6752,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3837,(R Z7290 u54 54),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4112,Z7556,(R (R Z164 u8 8) u36 36)⟩,⟨Z1137,(R (R Z4854 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u108 Z2144 108),(R Z6067 u99 99),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z3198,Z6920,Z3198,Z3198⟩⟩,⟨⟨Z499,(R Z4354 u56 56),(R Z7721 u94 94),Z499⟩,⟨Z1330,(R Z5144 u56 56),Z1330,Z1330⟩,⟨Z2389,(R Z6357 u94 94),Z2389,Z2389⟩,⟨Z3341,(R Z7050 u54 54),Z3341,Z3341⟩⟩,⟨⟨Z679,Z4590,Z679,Z679⟩,⟨Z1503,(R Z5454 u36 36),Z1503,Z1503⟩,⟨Z2783,(R Z6584 u99 99),Z2783,Z2783⟩,⟨Z3633,Z7176,Z3633,Z3633⟩⟩,⟨⟨Z910,(R (R Z4760 u8 8) u72 72),Z910,Z910⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z5768 u36 36) u112 112),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u121 Z2942 121),(R (R Z6793 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3876,(R (R Z7326 u21 21) u85 85),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3996 u8 8) u72 72),(R Z7368 u99 99),(R u65 Z24 65)⟩,⟨(R u27 Z945 27),(R (R Z4791 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5853 u56 56),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u121 Z2979 121),Z6827,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z264,(R Z4174 u56 56),(R (R (R Z7586 u21 21) u85 85) u94 94),Z264⟩,⟨(R Z1195 u85 85),(R (R (R Z4886 u8 8) u72 72) u112 112),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2263 108),(R Z6136 u99 99),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3257,(R (R Z6963 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨(R u91 Z557 91),Z4450,Z7806,(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),Z5316,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u57 Z2499 57),(R (R Z6418 u21 21) u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3415,(R Z7092 u54 54),Z3415,Z3415⟩⟩,⟨⟨Z739,Z4646,Z739,Z739⟩,⟨Z1523,(R Z5505 u56 56),Z1523,Z1523⟩,⟨Z2819,Z6688,Z2819,Z2819⟩,⟨Z3696,(R (R Z7219 u21 21) u85 85),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4032 u8 8) u72 72),(R (R Z7493 u21 21) u85 85),(R u1 Z40 1)⟩,⟨Z1001,(R (R Z4810 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u37 Z1973 37),Z5955,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z3100 u116 116),(R Z6875 u54 54),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4252,(R (R Z7622 u21 21) u85 85),(R (R Z348 u72 72) u103 103)⟩,⟨Z1228,(R (R Z4902 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u101 Z2310 101),Z6204,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3283,(R Z7003 u99 99),Z3283,Z3283⟩⟩,⟨⟨(R u80 Z602 80),Z4506,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u27 Z1398 27),(R Z5373 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2594,(R Z6458 u99 99),Z2594,Z2594⟩,⟨Z3495,Z7113,Z3495,Z3495⟩⟩,⟨⟨Z764,(R Z4678 u56 56),Z764,Z764⟩,⟨(R u91 Z1590 91),(R Z5604 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2889,Z6726,Z2889,Z2889⟩,⟨Z3760,(R (R Z7262 u54 54) u99 99),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4078,(R Z7533 u99 99),(R u1 Z100 1)⟩,⟨(R Z1038 u116 116),(R (R Z4837 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u121 Z2093 121),Z6010,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3158,Z6901,Z3158,Z3158⟩⟩,⟨⟨Z466,Z4308,Z7662,Z466⟩,⟨Z1254,(R Z5095 u112 112),Z1254,Z1254⟩,⟨(R Z2353 u38 38),Z6264,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3313 u112 112),Z7030,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨Z647,Z4550,Z647,Z647⟩,⟨(R u91 Z1430 91),(R Z5413 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2700,(R Z6509 u94 94),Z2700,Z2700⟩,⟨Z3589,Z7151,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4744 u8 8) u72 72) u112 112),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1641,Z5675,Z1641,Z1641⟩,⟨(R u121 Z2930 121),Z6758,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3854,Z7308,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z177,Z4120,(R Z7564 u54 54),Z177⟩,⟨(R Z1144 u85 85),(R (R Z4858 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u108 Z2156 108),Z6080,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R Z3207 u94 94),Z6926,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z507,Z4366,(R Z7771 u99 99),Z507⟩,⟨Z1353,(R Z5165 u112 112),Z1353,Z1353⟩,⟨Z2406,Z6382,Z2406,Z2406⟩,⟨Z3357,(R (R Z7055 u21 21) u85 85),Z3357,Z3357⟩⟩,⟨⟨Z689,Z4602,Z689,Z689⟩,⟨Z1507,Z5461,Z1507,Z1507⟩,⟨Z2791,(R Z6600 u99 99),Z2791,Z2791⟩,⟨Z3641,Z7182,Z3641,Z3641⟩⟩,⟨⟨Z918,(R (R Z4765 u8 8) u72 72),Z918,Z918⟩,⟨(R Z1791 u33 33),(R Z5774 u36 36),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2946,Z6801,Z2946,Z2946⟩,⟨Z3883,(R (R Z7331 u21 21) u85 85),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4004 u8 8) u72 72),(R Z7374 u54 54),(R u65 Z28 65)⟩,⟨(R u91 Z967 91),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1939 101),(R Z5863 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6837 u94 94),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z272 u38 38),Z4200,(R (R (R Z7600 u21 21) u85 85) u99 99),(R Z272 u38 38)⟩,⟨Z1199,(R (R (R Z4890 u8 8) u56 56) u72 72),Z1199,Z1199⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z6158 u54 54),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3262,(R (R Z6969 u21 21) u85 85),Z3262,Z3262⟩⟩,⟨⟨Z567,Z4464,(R Z7815 u54 54),Z567⟩,⟨(R u91 Z1384 91),Z5325,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2537,(R (R Z6426 u21 21) u85 85),Z2537,Z2537⟩,⟨Z3434,(R (R (R Z7096 u21 21) u85 85) u94 94),Z3434,Z3434⟩⟩,⟨⟨(R Z747 u16 16),(R Z4654 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1558 27),Z5521,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2834,Z6710,Z2834,Z2834⟩,⟨Z3718,(R (R Z7225 u21 21) u85 85),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z4038 u8 8) u72 72),(R (R Z7499 u21 21) u85 85),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u52 Z1007 52),(R (R (R Z4819 u8 8) u72 72) u112 112),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5962,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z3118 57),Z6883,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z406,Z4264,(R (R (R Z7630 u21 21) u54 54) u85 85),Z406⟩,⟨Z1234,(R Z5037 u112 112),Z1234,Z1234⟩,⟨(R u101 Z2317 101),Z6227,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3291,(R Z7008 u99 99),Z3291,Z3291⟩⟩,⟨⟨(R u108 Z606 108),Z4518,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1402 27),(R (R Z5378 u36 36) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2641 u99 99) u116 116),Z6469,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3545,(R Z7122 u94 94),Z3545,Z3545⟩⟩,⟨⟨Z776,Z4690,Z776,Z776⟩,⟨(R u91 Z1597 91),(R Z5636 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2899,(R (R Z6735 u21 21) u85 85),Z2899,Z2899⟩,⟨Z3799,Z7267,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4092,Z7540,(R u65 Z115 65)⟩,⟨Z1095,(R (R Z4843 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u121 Z2109 121),Z6036,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z3179 u54 54),(R Z6908 u99 99),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z480,Z4324,(R Z7675 u54 54),Z480⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5115,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2376 u112 112),(R Z6284 u54 54),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3317,Z7039,Z3317,Z3317⟩⟩,⟨⟨Z666,(R (R Z4564 u36 36) u112 112),Z666,Z666⟩,⟨Z1470,Z5417,Z1470,Z1470⟩,⟨(R u101 Z2729 101),(R Z6569 u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3603,Z7162,Z3603,Z3603⟩⟩,⟨⟨Z887,(R (R Z4751 u8 8) u72 72),Z887,Z887⟩,⟨(R u80 Z1652 80),(R Z5714 u36 36),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 Z2934 121),Z6765,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3861,Z7314,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4132,(R (R (R Z7569 u21 21) u85 85) u99 99),(R Z189 u72 72)⟩,⟨Z1148,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),Z1148,Z1148⟩,⟨Z2181,(R Z6092 u54 54),Z2181,Z2181⟩,⟨Z3211,Z6947,Z3211,Z3211⟩⟩,⟨⟨Z511,Z4390,(R Z7782 u99 99),Z511⟩,⟨Z1357,(R Z5177 u112 112),Z1357,Z1357⟩,⟨(R (R Z2429 u103 103) u112 112),Z6398,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3375,Z7060,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z699 80),Z4616,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1511,(R Z5468 u36 36),Z1511,Z1511⟩,⟨Z2795,Z6612,Z2795,Z2795⟩,⟨Z3647,Z7203,Z3647,Z3647⟩⟩,⟨⟨Z923,(R (R Z4776 u8 8) u72 72),Z923,Z923⟩,⟨(R u37 Z1880 37),(R Z5778 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2951 57),(R (R (R Z6807 u21 21) u85 85) u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨Z3891,Z7338,Z3891,Z3891⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31331 ok31331)
