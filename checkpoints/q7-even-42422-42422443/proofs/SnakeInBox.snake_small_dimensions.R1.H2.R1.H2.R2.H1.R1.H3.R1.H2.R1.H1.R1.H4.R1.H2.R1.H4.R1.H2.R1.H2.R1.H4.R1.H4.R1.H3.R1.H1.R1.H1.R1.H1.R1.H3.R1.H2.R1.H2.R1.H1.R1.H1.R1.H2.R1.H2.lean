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
private def s36074 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 1116987274916986924) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027664488512300269574) (lf 900818893063749676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642343) (lf 130851279847436) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 147337511018500) (lf 3522871) (lf 147337511018500) (lf 147337511018500)) (node (lf 11611185293) (lf 1035953271707844708) (lf 11611185293) (lf 11611185293)) (node (lf 14698602707) (lf 1035951073020133472) (lf 14698602707) (lf 14698602707)) (node (lf 62129856929839) (lf 87971265249306) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 102815008792731) (lf 3260781) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564823) (lf 105565599039546) (lf 1564823) (lf 1564823)) (node (lf 68725987057693) (lf 806229005224329230) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443416757) (lf 108862657576996) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357582479) (lf 702645114081869848) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399599773) (lf 9150341751067296202780) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345490653) (lf 15973376110) (lf 141302345490653) (lf 141302345490653)) (node (lf 139104664395965) (lf 9445723872015111913552) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1138823) (lf 3244303) (lf 1138823) (lf 1138823)) (node (lf 3154436131) (lf 1116999922052169780) (lf 3154436131) (lf 3154436131)) (node (lf 876611) (lf 954857686519414828) (lf 876611) (lf 876611)) (node (lf 136904835899593) (lf 9445732841830971326476) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95668115988618) (lf 3227975) (lf 95668115988618) (lf 95668115988618)) (node (lf 16040452263) (lf 1144050657881211000) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631495) (lf 9150593983432754987092) (lf 122609976631495) (lf 122609976631495)) (node (lf 139654017663150) (lf 120956614574106) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 33537051025421) (lf 3252619) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622837) (lf 14227996756) (lf 16711622837) (lf 16711622837)) (node (lf 9298154428528259072156) (lf 10335182874) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 136905641238713) (lf 9445732855025110859812) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8191210140077751713934) (lf 878296495806578716) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298010295745849426076) (lf 900825489059872796) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 106993846205060452603936802) (lf 1112519964743286878) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 141304358887615))) (node (node (node (lf 1351813) (lf 3359007) (lf 1351813) (lf 1351813)) (node (lf 11342766245) (lf 1035935129564659776) (lf 11342766245) (lf 11342766245)) (node (lf 15906611405) (lf 109963243290676) (lf 15906611405) (lf 15906611405)) (node (lf 16040960235) (lf 90169483231246) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981059645553180690) (lf 3539287) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 434227) (lf 125354795368476) (lf 434227) (lf 434227)) (node (lf 8120868889) (lf 9150621013826612281444) (lf 8120868889) (lf 8120868889)) (node (lf 2023669) (lf 7674584212968361459744) (lf 2023669) (lf 2023669))) (node (node (lf 103914386186381) (lf 3441023) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126003273486450842) (lf 17046683760) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025162911) (lf 12013830180) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980598971) (lf 129755660517446) (lf 16980598971) (lf 16980598971))) (node (node (lf 123705863954585) (lf 1026927927893983260) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325103) (lf 1026906484464451612) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681061) (lf 6936669403027247153164) (lf 130307497681061) (lf 130307497681061)) (lf 70927023808609))) (node (node (node (lf 13490135175) (lf 3457321) (lf 13490135175) (lf 13490135175)) (node (lf 1342130966160048162) (lf 116561319690324) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 184724396580942) (lf 954873085050912832) (lf 184724396580942) (lf 184724396580942)) (node (lf 13429788191944845590572) (lf 130851414065166) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1253401) (lf 3277151) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 11275206696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 104576584825608357357961242) (lf 9395658764) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121131109) (lf 127554087092256) (lf 8121131109) (lf 8121131109))) (node (node (lf 34636831121435) (lf 1638539) (lf 34636831121435) (lf 34636831121435)) (node (lf 35738221912093) (lf 9150539907251877609496) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510338081) (lf 13959618640) (lf 6510338081) (lf 6510338081)) (node (lf 114852675792889672658419772) (lf 130856782774366) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15235080355) (lf 1008913530189774888) (lf 15235080355) (lf 15235080355)) (node (lf 12953559225) (lf 1035937876733116456) (lf 12953559225) (lf 12953559225)) (node (lf 131407277777123) (lf 90169349013516) (lf 131407277777123) (lf 131407277777123)) (lf 116061638510497148122693696)))) (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 99517413499013) (lf 107214061568046) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575462789314) (lf 9150422824656682041388) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 62129454227497) (lf 8560181039900245147660) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 918820095354028164) (lf 3522875) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 15906218125) (lf 1144039662764933220) (lf 15906218125) (lf 15906218125)) (node (lf 696403) (lf 125357748256868) (lf 696403) (lf 696403)) (node (lf 69826438324327) (lf 90170288537626) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 8043492070650799079562) (lf 3211631) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2023575) (lf 12885819456) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441861148) (lf 846775145766289422) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974951) (lf 127554355527716) (lf 974951) (lf 974951))) (node (node (lf 122608365609119) (lf 878307490654584856) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472885) (lf 900814493943431196) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345490593) (lf 17181892736) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872513900345000124) (lf 9445777915210640457808) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1204363) (lf 3178773) (lf 1204363) (lf 1204363)) (node (lf 15503515811) (lf 954870335869190202) (lf 15503515811) (lf 15503515811)) (node (lf 1794253) (lf 1135001672419770412) (lf 1794253) (lf 1794253)) (node (lf 1049465172316979368) (lf 8781713105571002810380) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 221203) (lf 3162443) (lf 221203) (lf 221203)) (node (lf 131403384938639) (lf 116558433779736) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951382) (lf 1135023662652325972) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926084202605) (lf 130852219371546) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 4093911069) (lf 3449251) (lf 4093911069) (lf 4093911069)) (node (lf 16711622825) (lf 125359358771296) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 891811142845382682) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410315284664) (lf 122058407919676) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 53330676293663) (lf 878304192388087836) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592303) (lf 1135017067730141212) (lf 4362592303) (lf 4362592303)) (node (lf 15772475619) (lf 5682236762817187397644) (lf 15772475619) (lf 15772475619)) (lf 140203773386943))) (node (node (node (lf 2617368583) (lf 3211553) (lf 2617368583) (lf 2617368583)) (node (lf 12416524453) (lf 1116999922857476160) (lf 12416524453) (lf 12416524453)) (node (lf 5436465223) (lf 1008905280094470196) (lf 5436465223) (lf 5436465223)) (node (lf 16846282987) (lf 8707601871202370748430) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080579607) (lf 3277145) (lf 2080579607) (lf 2080579607)) (node (lf 1482931) (lf 94568603549726) (lf 1482931) (lf 1482931)) (node (lf 12691900407449786155032) (lf 1117019159479058534) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2007219) (lf 8707601881097975398432) (lf 2007219) (lf 2007219))) (node (node (lf 121506840682637) (lf 10470121500) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026797) (lf 6862891440528599253016) (lf 35738222026797) (lf 35738222026797)) (node (lf 1144037465621479638) (lf 12616958003) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16846250171) (lf 122059750096976) (lf 16846250171) (lf 16846250171))) (node (node (lf 123708011454621) (lf 1116978478823964700) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325167) (lf 1144000075715706908) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079461) (lf 8559982881516640485388) (lf 134706081079461) (lf 134706081079461)) (lf 70927023611969))) (node (node (node (lf 13490266265) (lf 3260715) (lf 13490266265) (lf 13490266265)) (node (lf 1417261) (lf 1144030866671910996) (lf 1417261) (lf 1417261)) (node (lf 184725470445649) (lf 1008911877164236864) (lf 184725470445649) (lf 184725470445649)) (node (lf 139104127590573) (lf 8560181040999756775438) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12416458905) (lf 3539297) (lf 12416458905) (lf 12416458905)) (node (lf 466983) (lf 116559775957036) (lf 466983) (lf 466983)) (node (lf 14832853147) (lf 891811141905858572) (lf 14832853147) (lf 14832853147)) (node (lf 8389566549) (lf 8117459193125526880288) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636831121423) (lf 14362894422) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570810925) (lf 9298122867041077215256) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321745) (lf 14764925020) (lf 6510321745) (lf 6510321745)) (node (lf 141304224768189) (lf 140753058660456) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 55528357437477) (lf 1116999921246863400) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953526433) (lf 8486466136592473571368) (lf 12953526433) (lf 12953526433)) (node (lf 128108608413863) (lf 8781388846397831544844) (lf 128108608413863) (lf 128108608413863)) (lf 141304359002305)))) (node (node (node (node (lf 548883) (lf 3178765) (lf 548883) (lf 548883)) (node (lf 8412526040113757855906) (lf 837768496066019380) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035271) (lf 9150449846254446313516) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196226605860044840) (lf 8191345237617185357836) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1171471) (lf 3350935) (lf 1171471) (lf 1171471)) (node (lf 130304812884109) (lf 1144040762276560998) (lf 130304812884109) (lf 130304812884109)) (node (lf 14765695186) (lf 1117019164847833190) (lf 14765695186) (lf 14765695186)) (node (lf 110620845065368920025317422) (lf 8781388854094412939290) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1286173) (lf 3342703) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 14228717652) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 16577052686) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023655) (lf 7674737337554715590692) (lf 2023655) (lf 2023655))) (node (node (lf 122608365592731) (lf 107212585173016) (lf 122608365592731) (lf 122608365592731)) (node (lf 103915996946589) (lf 6862999529118679597084) (lf 103915996946589) (lf 103915996946589)) (node (lf 141302345375905) (lf 999913478498795600) (lf 141302345375905) (lf 141302345375905)) (node (lf 2089087) (lf 8781713149551467921500) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3293461) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 1135009370007896122) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925315) (lf 7084387492795500675124) (lf 1925315) (lf 1925315)) (node (lf 1925227) (lf 84671925010446) (lf 1925227) (lf 1925227))) (node (node (lf 14161240211) (lf 3293515) (lf 14161240211) (lf 14161240211)) (node (lf 12953444521) (lf 86871887822876) (lf 12953444521) (lf 12953444521)) (node (lf 6510272597) (lf 9371954913417183887446) (lf 6510272597) (lf 6510272597)) (node (lf 70926084202577) (lf 8707755000186771390490) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 51131384602653) (lf 3219847) (lf 51131384602653) (lf 51131384602653)) (node (lf 94905178124558541550665754) (lf 139653010145376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364418591) (lf 1071955127940530202) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523849851) (lf 140750105870396) (lf 8523849851) (lf 8523849851))) (node (node (lf 87046201075363972919820312) (lf 109964250284060) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4228341791) (lf 9150539909450900865052) (lf 4228341791) (lf 4228341791)) (node (lf 59930430972003) (lf 8117206980551277395980) (lf 59930430972003) (lf 59930430972003)) (lf 9445881518900173848766))) (node (node (node (lf 1237127) (lf 3195173) (lf 1237127) (lf 1237127)) (node (lf 128105521160357) (lf 123158724870211) (lf 128105521160357) (lf 128105521160357)) (node (lf 6375989319) (lf 1135006070466281524) (lf 6375989319) (lf 6375989319)) (node (lf 68726792478765) (lf 7305757407988951777294) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10671562903) (lf 3195229) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 125354929586206) (lf 1482805) (lf 1482805)) (node (lf 6376104027) (lf 1144052852273938544) (lf 6376104027) (lf 6376104027)) (node (lf 2056419) (lf 8117414157129253093408) (lf 2056419) (lf 2056419))) (node (node (lf 990879889489084556) (lf 13087637548) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 33539064504349) (lf 900818891721572376) (lf 33539064504349) (lf 33539064504349)) (node (lf 1144036915530088606) (lf 891816092325429308) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926889607277) (lf 140751448047696) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1008911880453079192) (lf 1144021518205829148) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738222010401) (lf 7822230222052832739358) (lf 35738222010401) (lf 35738222010401)) (node (lf 1099008066820260004) (lf 6051252709085342334988) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 70926889525345))) (node (node (node (lf 900812294652477572) (lf 3375413) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 4094009357) (lf 123154631360608) (lf 4094009357) (lf 4094009357)) (node (lf 14027423944) (lf 1008922878186094676) (lf 14027423944) (lf 14027423944)) (node (lf 1135037413930598572) (lf 8560280120191559106574) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 50031738724379) (lf 3359079) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564857) (lf 136350985551916) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 999897532962947084) (lf 14698569883) (lf 14698569883)) (node (lf 16712114405) (lf 8191345248612301635616) (lf 16712114405) (lf 16712114405))) (node (node (lf 34636696870927) (lf 15301959780) (lf 34636696870927) (lf 34636696870927)) (node (lf 95509714816837451367415836) (lf 9298275989428408090648) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332555735073) (lf 15570108467) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224719085) (lf 8117504250012521594950) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274378863047984037892) (lf 837764098019508268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 9150611973642008690728) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 8560136003903971360780) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141304224751809)))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855876) (lf 954862082686738484) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127557309112518) (lf 1117002670294368300) (lf 127557309112518) (lf 127557309112518)) (node (lf 128108608659625) (lf 9445723834631716569100) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1216014783430770703) (lf 3522881) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4228243471) (lf 139647305891952) (lf 4228243471) (lf 4228243471)) (node (lf 1761367) (lf 8265105231896812109908) (lf 1761367) (lf 1761367)) (node (lf 140203773485231) (lf 8560136011600552755226) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 51129505521691) (lf 3424627) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639529) (lf 16644636792) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344076) (lf 1153019920428040206) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8658034793) (lf 8191345250811324891172) (lf 8658034793) (lf 8658034793))) (node (node (lf 8191075032088930599054) (lf 711654512359882780) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7084401006900703232156) (lf 7896017197248293535772) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9445746397716005126304) (lf 1062970470351863900) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 115457138711704186634616894) (lf 9445795942803289505896) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 106501) (lf 3244315) (lf 106501) (lf 106501)) (node (lf 10920940896786378440740) (lf 963877535526600768) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1053962173263921290) (lf 8265006135112823734324) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 8255299691) (lf 6936696425724523053070) (lf 8255299691) (lf 8255299691))) (node (node (lf 5704687641) (lf 3244369) (lf 5704687641) (lf 5704687641)) (node (lf 11678351528) (lf 13423050780) (lf 11678351528) (lf 11678351528)) (node (lf 6510272537) (lf 1135030259722092640) (lf 6510272537) (lf 6510272537)) (node (lf 70926084153425) (lf 8781713113267584204826) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 51131384569869) (lf 3539325) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001528610971) (lf 138553766936676) (lf 138001528610971) (lf 138001528610971)) (node (lf 105785658228184424395685918) (lf 891811143248035872) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8255135803) (lf 114362497499206) (lf 8255135803) (lf 8255135803))) (node (node (lf 88521357631641) (lf 963856091493089308) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575611) (lf 1008892085954936860) (lf 12953575611) (lf 12953575611)) (node (lf 64328745918501) (lf 8781289767206029213708) (lf 64328745918501) (lf 64328745918501)) (lf 70927023841393))) (node (node (node (lf 11208351879) (lf 3326245) (lf 11208351879) (lf 11208351879)) (node (lf 1908905) (lf 1008922874092453972) (lf 1908905) (lf 1908905)) (node (lf 6375989263) (lf 1035937877941076026) (lf 6375989263) (lf 6375989263)) (node (lf 68726792429613) (lf 120955809267726) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429642899) (lf 3342685) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593337380) (lf 13423149096) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376087635) (lf 806229005090111500) (lf 6376087635) (lf 6376087635)) (node (lf 1859763) (lf 108862389141536) (lf 1859763) (lf 1859763))) (node (node (lf 990895282853224588) (lf 12483387450) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723570860061) (lf 109961364242456) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329693) (lf 13288529990) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889492541) (lf 130856648556636) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 319523) (lf 1008893187278503966) (lf 319523) (lf 319523)) (node (lf 12953575613) (lf 900818892795314216) (lf 12953575613) (lf 12953575613)) (node (lf 61029942616135) (lf 8191075021639542636556) (lf 61029942616135) (lf 61029942616135)) (lf 70926621089857))) (node (node (node (lf 1171595) (lf 3522869) (lf 1171595) (lf 1171595)) (node (lf 59927477723173) (lf 1135030260728823904) (lf 59927477723173) (lf 59927477723173)) (node (lf 6107619411) (lf 1117009269243183188) (lf 6107619411) (lf 6107619411)) (node (lf 1135037413527748780) (lf 8781713106670514438158) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10404368998033204142098) (lf 3309929) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1564851) (lf 13423247412) (lf 1564851) (lf 1564851)) (node (lf 68725718605909) (lf 1071955127001006092) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549845) (lf 9445723845626832846880) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357615255) (lf 1597552) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187741) (lf 7822176177757792567324) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838113) (lf 15839158380) (lf 8657838113) (lf 8657838113)) (node (lf 141304224653501) (lf 8707854103567829532742) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125905424130211) (lf 1008913530458210348) (lf 125905424130211) (lf 125905424130211)) (node (lf 1728707) (lf 1144006672785473576) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 120955675049996) (lf 1908841) (lf 1908841)) (lf 9482770506747171569856))))) (node (node (node (node (node (lf 155653) (lf 3195139) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 1116999921515298860) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736546106338197510) (lf 9297969755648862617644) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454243881) (lf 140746884644876) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 147337511141389) (lf 3359035) (lf 147337511141389) (lf 147337511141389)) (node (lf 15906218149) (lf 125357412712548) (lf 15906218149) (lf 15906218149)) (node (lf 14430134419) (lf 123158725001312) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574823) (lf 8117288053041151606810) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 102814874558611) (lf 3309933) (lf 102814874558611) (lf 102814874558611)) (node (lf 2023615) (lf 125356808634426) (lf 2023615) (lf 2023615)) (node (lf 68725718556701) (lf 738668407637180430) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023543) (lf 114360215797796) (lf 2023543) (lf 2023543))) (node (node (lf 122606352326807) (lf 878287699444989976) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021037) (lf 6641602571436743295004) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025212065) (lf 15972884590) (lf 123710025212065) (lf 123710025212065)) (node (lf 139104127525053) (lf 8781650092559614853200) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1204359) (lf 3260687) (lf 1204359) (lf 1204359)) (node (lf 6912598055) (lf 1135014320561684532) (lf 6912598055) (lf 6912598055)) (node (lf 876635) (lf 9150539918246993887276) (lf 876635) (lf 876635)) (node (lf 136904835899561) (lf 8707908114877520871436) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 783713206178758790) (lf 3260743) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12819226767) (lf 1144052856904466556) (lf 12819226767) (lf 12819226767)) (node (lf 118211661586583) (lf 1026937270790029396) (lf 118211661586583) (lf 118211661586583)) (node (lf 139654017630382) (lf 122056126218266) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 51129237069837) (lf 3375481) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526425) (lf 136353669906516) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976408625308) (lf 12013748250) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141303956185273) (lf 108864268189756) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1318945) (lf 810733704162213916) (lf 1318945) (lf 1318945)) (node (lf 9298023808193998979228) (lf 7822284264148849655836) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504023779) (lf 1071984266676387944) (lf 15504023779) (lf 15504023779)) (lf 141304358756543))) (node (node (node (lf 11074117765) (lf 3440927) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 105562445316160) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832738445) (lf 8265096207105371308084) (lf 14832738445) (lf 14832738445)) (node (lf 15906726115) (lf 7305649321597894688782) (lf 15906726115) (lf 15906726115))) (node (node (lf 10182981059645284696068) (lf 3178841) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 483379) (lf 10469900316) (lf 483379) (lf 483379)) (node (lf 8120967193) (lf 1117018059967430756) (lf 8120967193) (lf 8120967193)) (node (lf 2056437) (lf 8117306070738196004896) (lf 2056437) (lf 2056437))) (node (node (lf 121506572230797) (lf 3539327) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126004372998078618) (lf 138555109113976) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862815) (lf 11006828580) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816747) (lf 130855172161606) (lf 17114816747) (lf 17114816747))) (node (node (lf 123708011454623) (lf 1035935127148740636) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 1035913683719208988) (lf 12819325087) (lf 12819325087)) (node (lf 134706081112293) (lf 84671790792716) (lf 134706081112293) (lf 134706081112293)) (lf 70927023808577))) (node (node (node (lf 11342651525) (lf 3162411) (lf 11342651525) (lf 11342651525)) (node (lf 1342130966965370924) (lf 1117009268907638868) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 184725470322766) (lf 109964048597056) (lf 184725470322766) (lf 184725470322766)) (node (lf 13429788193594314358828) (lf 140747018862606) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 204823) (lf 3318163) (lf 204823) (lf 204823)) (node (lf 1098981675520925874) (lf 136350717116456) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967087323) (lf 12013633548) (lf 14967087323) (lf 14967087323)) (node (lf 8121131093) (lf 129753110380576) (lf 8121131093) (lf 8121131093))) (node (node (lf 52229017165851) (lf 1638595) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311917) (lf 9298113859841822457880) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010329681) (lf 16577593424) (lf 70925010329681) (lf 70925010329681)) (node (lf 114852675792889672658288700) (lf 140752387571806) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1017911383462019235) (lf 1026927928699289640) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953559201) (lf 109962437984296) (lf 12953559201) (lf 12953559201)) (node (lf 128108608643271) (lf 7305649320498383061004) (lf 128108608643271) (lf 128108608643271)) (lf 116061638510494949099438144)))) (node (node (node (node (lf 286727) (lf 3326211) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 1116999921649516590) (lf 125906229502117) (lf 125906229502117)) (node (lf 963880284776317062) (lf 9297996777246626889772) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500738601) (lf 9445624755439914237964) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 918828891447050372) (lf 3195197) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915460010125) (lf 126456924340326) (lf 103915460010125) (lf 103915460010125)) (node (lf 761941) (lf 1117018065336205412) (lf 761941) (lf 761941)) (node (lf 69826438324271) (lf 7305649328194964455450) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 8043618172539944263818) (lf 3244399) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653869361316282518) (lf 136352327729216) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492372788973043740) (lf 9529876494) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974935) (lf 129753378816036) (lf 974935) (lf 974935))) (node (node (lf 87421577519247) (lf 954870333587488792) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557073053) (lf 774704905331245084) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345474257) (lf 936857586157355078) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445872513899808129212) (lf 8560289170271767347292) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335435) (lf 3195157) (lf 1335435) (lf 1335435)) (node (lf 11745419399) (lf 1008913531397734458) (lf 11745419399) (lf 11745419399)) (node (lf 1925325) (lf 1144008871808729132) (lf 1925325) (lf 1925325)) (node (lf 9150634525732254580904) (lf 9445795892225754628108) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 679955) (lf 3195211) (lf 679955) (lf 679955)) (node (lf 1071961176664227982) (lf 123155503644696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108003719927611542) (lf 1144030862041284692) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 62129856946257) (lf 140747824168986) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6241394717) (lf 3473785) (lf 6241394717) (lf 6241394717)) (node (lf 16711622809) (lf 15033303136) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 990890334647713818) (lf 53332690001951) (lf 53332690001951)) (node (lf 1121531563521933496) (lf 127555966140476) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 53330676293657) (lf 864776899690758172) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592287) (lf 8265096193911231774748) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 78074720927756) (lf 15504007331) (lf 15504007331)) (lf 9445881521099734106334))) (node (node (node (lf 4764852231) (lf 3277089) (lf 4764852231) (lf 4764852231)) (node (lf 1384613) (lf 1135014321366990912) (lf 1384613) (lf 1384613)) (node (lf 6376005711) (lf 9298167918430513791028) (lf 6376005711) (lf 6376005711)) (node (lf 1126030764565946594) (lf 8781388847497343172622) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 2080563219) (lf 3473755) (lf 2080563219) (lf 2080563219)) (node (lf 1532083) (lf 102265185058846) (lf 1532083) (lf 1532083)) (node (lf 1549304248956272664) (lf 1144040757645934694) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2056439) (lf 8781388857392947822624) (lf 2056439) (lf 2056439))) (node (node (lf 121508719763613) (lf 13087506460) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026781) (lf 900805697581842456) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008928926708973726) (lf 12617932860) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 16846119099) (lf 127557308317776) (lf 16846119099) (lf 16846119099))) (node (node (lf 123708011454617) (lf 1116999920441557020) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325151) (lf 9298275991627431346204) (lf 17114325151) (lf 17114325151)) (node (lf 1099008067021611234) (lf 8707556834106585333772) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 70926889590897))) (node (node (node (lf 92369178378372) (lf 3309867) (lf 92369178378372) (lf 92369178378372)) (node (lf 4094009381) (lf 1035945575126450262) (lf 4094009381) (lf 4094009381)) (node (lf 123709085556937) (lf 9298167925027583557696) (lf 123709085556937) (lf 123709085556937)) (node (lf 130307497500845) (lf 8707754993589701623822) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 101165808427158) (lf 3228003) (lf 101165808427158) (lf 101165808427158)) (node (lf 516135) (lf 123156845821996) (lf 516135) (lf 516135)) (node (lf 14967070931) (lf 990890333708189708) (lf 14967070931) (lf 14967070931)) (node (lf 8389566517) (lf 8117504229121800667168) (lf 8389566517) (lf 8389566517))) (node (node (lf 52229017165839) (lf 15033524320) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570810909) (lf 9150593950447406153752) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838173) (lf 16577691740) (lf 8657838173) (lf 8657838173)) (node (lf 139105067180253) (lf 130857722298476) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 55528894308389) (lf 1135014319756378152) (lf 55528894308389) (lf 55528894308389)) (node (lf 17248559289) (lf 963862686750916648) (lf 17248559289) (lf 17248559289)) (node (lf 131407143526599) (lf 103363488743436) (lf 131407143526599) (lf 131407143526599)) (lf 141304358969569)))) (node (node (node (node (lf 548899) (lf 3195149) (lf 548899) (lf 548899)) (node (lf 8412490009117514285188) (lf 878304193998700596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399367) (lf 9298023798844391161900) (lf 14027399367) (lf 14027399367)) (node (lf 13282196226605860028456) (lf 8560280119092047478796) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1215997190170861574) (lf 3375425) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1062952877763625100) (lf 136348770959472) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16376307922) (lf 136352864600176) (lf 16376307922) (lf 16376307922)) (node (lf 110621361578709332567638062) (lf 9445471640749164757018) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 2214830107) (lf 3482023) (lf 2214830107) (lf 2214830107)) (node (lf 4362543145) (lf 15034024032) (lf 4362543145) (lf 4362543145)) (node (lf 123709890928797) (lf 990890333842407438) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023639) (lf 8117459195324550135844) (lf 2023639) (lf 2023639))) (node (node (lf 122606218043535) (lf 1116999920173121560) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905971885) (lf 7084360458003596869660) (lf 139100905971885) (lf 139100905971885)) (node (lf 1153045214564942032) (lf 1062963873282097232) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023726687) (lf 9445804943405474496604) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597603) (lf 3326229) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 1144021520219095098) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 8264979113515059462196) (lf 1925339) (lf 1925339)) (node (lf 7449976939) (lf 7305604285601620901902) (lf 7449976939) (lf 7449976939))) (node (node (lf 945853788618670227) (lf 3342667) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12953428137) (lf 94568469331996) (lf 12953428137) (lf 12953428137)) (node (lf 8120885333) (lf 1035945569556414550) (lf 8120885333) (lf 8120885333)) (node (lf 70926084186217) (lf 8117504225823265783834) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 4093878285) (lf 3375485) (lf 4093878285) (lf 4093878285)) (node (lf 105016045559963) (lf 126459138850916) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424664186958) (lf 10737836064) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8389615707) (lf 8117459208518689669180) (lf 8389615707) (lf 8389615707))) (node (node (lf 10625756967207516225564) (lf 954848892238331932) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341883) (lf 9298113862040845713436) (lf 8523341883) (lf 8523341883)) (node (lf 59930162520101) (lf 8190993956846249820172) (lf 59930162520101) (lf 59930162520101)) (lf 9408965512754617893054))) (node (node (node (lf 1368199) (lf 3227941) (lf 1368199) (lf 1368199)) (node (lf 15637749925) (lf 13422911600) (lf 15637749925) (lf 15637749925)) (node (lf 7449731143) (lf 1144013269855240244) (lf 7449731143) (lf 7449731143)) (node (lf 68727060930661) (lf 8117414147233648443406) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10268893319) (lf 3244381) (lf 10268893319) (lf 10268893319)) (node (lf 4094107701) (lf 10604118046) (lf 4094107701) (lf 4094107701)) (node (lf 6241869907) (lf 9372081032898448162936) (lf 6241869907) (lf 6241869907)) (node (lf 2056403) (lf 8191201133424225517600) (lf 2056403) (lf 2056403))) (node (node (lf 990895282853224602) (lf 13087653934) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570860085) (lf 7896017195049270280216) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 1044938479656304700) (lf 1843297) (lf 1843297)) (node (lf 68727732019293) (lf 122060555403356) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1008911880453062808) (lf 878300893987373086) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 70922862567457) (lf 1035937876062027806) (lf 70922862567457) (lf 70922862567457)) (node (lf 1099008067021611172) (lf 6936696424625011425292) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 70926889525313))) (node (node (node (lf 109962438312070) (lf 3391797) (lf 109962438312070) (lf 109962438312070)) (node (lf 7315365933) (lf 123158389456992) (lf 7315365933) (lf 7315365933)) (node (lf 15034097868) (lf 1026937276695609428) (lf 15034097868) (lf 15034097868)) (node (lf 1067481769849749676) (lf 8707854072781503954958) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 50031738740763) (lf 3408231) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515687) (lf 138550008840236) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 1112511163147206668) (lf 16846119067) (lf 16846119067)) (node (lf 16712114389) (lf 8560280130087163756576) (lf 16712114389) (lf 16712114389))) (node (node (lf 52228882915343) (lf 15302418532) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714830349899516968988) (lf 7895918118056491204636) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010313249) (lf 15570722920) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224719069) (lf 8191291226307494019142) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88255274414894044026257412) (lf 878304193461829676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 1035920280788975656) (lf 581699) (lf 581699)) (node (lf 9076843046387410583718) (lf 8781496932788888633356) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 141304224555201)))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1008913530995081268) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 1144024268058640428) (lf 745551) (lf 745551)) (node (lf 136904835915977) (lf 8560289126291302236172) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961593105864873598982) (lf 3547567) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 7449468943) (lf 139651063988336) (lf 7449468943) (lf 7449468943)) (node (lf 5839151175) (lf 9150548947436481200212) (lf 5839151175) (lf 5839151175)) (node (lf 140203773452463) (lf 8707709964190497603610) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1946378253) (lf 3473779) (lf 1946378253) (lf 1946378253)) (node (lf 12953526453) (lf 123159530176596) (lf 12953526453) (lf 12953526453)) (node (lf 8265136760400524181660) (lf 806232304564568090) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8121032761) (lf 8781641061171104284708) (lf 8121032761) (lf 8121032761))) (node (node (lf 8191210140627843104918) (lf 756690508633669660) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808194401697964) (lf 810733702350274588) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1153045214564843680) (lf 1044957171353976926) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304358985967) (lf 9445804952201567518828) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2483134469) (lf 3277083) (lf 2483134469) (lf 2483134469)) (node (lf 1333122667058085924) (lf 1008911878976176192) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 14832771277) (lf 9298023803242437673012) (lf 14832771277) (lf 14832771277)) (node (lf 909419) (lf 87970459942926) (lf 909419) (lf 909419))) (node (node (lf 5704687645) (lf 3260753) (lf 5704687645) (lf 5704687645)) (node (lf 12886327468) (lf 116558702215196) (lf 12886327468) (lf 12886327468)) (node (lf 8120885273) (lf 1144037459111051360) (lf 8120885273) (lf 8120885273)) (node (lf 1007733) (lf 6936714450018637217824) (lf 1007733) (lf 1007733))) (node (node (lf 88521223397517) (lf 3359103) (lf 88521223397517) (lf 88521223397517)) (node (lf 855787295844221082) (lf 15435956326) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025195735) (lf 936847139521822752) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114833147) (lf 120959567364166) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677910173) (lf 963877533110681628) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575599) (lf 9150593952646429409308) (lf 12953575599) (lf 12953575599)) (node (lf 107598678076773038304280612) (lf 9445372553860781031436) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70927023841377))) (node (node (node (lf 13355835527) (lf 3375401) (lf 13355835527) (lf 13355835527)) (node (lf 3959808045) (lf 1008922877850550356) (lf 3959808045) (lf 3959808045)) (node (lf 7449731087) (lf 9150593969139103825978) (lf 7449731087) (lf 7449731087)) (node (lf 13429788193594314408036) (lf 122055320911886) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10671546503) (lf 3162463) (lf 10671546503) (lf 10671546503)) (node (lf 103916265447589) (lf 116559507521576) (lf 103916265447589) (lf 103916265447589)) (node (lf 8255168603) (lf 1112473779751305228) (lf 8255168603) (lf 8255168603)) (node (lf 1728691) (lf 114359947362336) (lf 1728691) (lf 1728691))) (node (node (lf 1302559) (lf 13087752250) (lf 1302559) (lf 1302559)) (node (lf 35738221977645) (lf 7896161310237346398232) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690051105) (lf 16577511494) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889361469) (lf 140752253354076) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 811043) (lf 107212987826206) (lf 811043) (lf 811043)) (node (lf 106115691421857) (lf 900825489865179176) (lf 106115691421857) (lf 106115691421857)) (node (lf 57731273252903) (lf 8560009903114404757516) (lf 57731273252903) (lf 57731273252903)) (lf 70926620958785))) (node (node (node (lf 1269899) (lf 3359031) (lf 1269899) (lf 1269899)) (node (lf 59926403915789) (lf 1135030264486920288) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 1135023667752697940) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 9445795893325266255886) (lf 1957999) (lf 1957999))) (node (node (lf 10404369013426501156891) (lf 3178861) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1466535) (lf 125356405981236) (lf 1466535) (lf 1466535)) (node (lf 68725718605853) (lf 1071933685114978316) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549813) (lf 9445732852826087604256) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521357615247) (lf 16644595832) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472891) (lf 8264898035527627112476) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010214945) (lf 15838666860) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224522429) (lf 9445723866517553774662) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 99517413499043) (lf 1026927928967725100) (lf 99517413499043) (lf 99517413499043)) (node (lf 1859779) (lf 9372062974519473537064) (lf 1859779) (lf 1859779)) (node (lf 62129454243941) (lf 122055186694156) (lf 62129454243941) (lf 62129454243941)) (lf 1157564759124213952))))) (node (node (node (node (node (lf 286725) (lf 3227907) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 1135014320024813612) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768159698950) (lf 7084387488397454164012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500754985) (lf 8117459182130410602508) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1206988891270258692) (lf 3440955) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 12684992653) (lf 1117018065000661092) (lf 12684992653) (lf 12684992653)) (node (lf 8043744303020015894674) (lf 1135030264822464608) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856897071) (lf 8560009910810986151962) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 102815008776339) (lf 3342701) (lf 102815008776339) (lf 102815008776339)) (node (lf 1368215) (lf 138550948364346) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441861204) (lf 806234502782550030) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 991351) (lf 120957285662756) (lf 991351) (lf 991351))) (node (node (lf 105014166282383) (lf 711652313336627224) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557138605) (lf 6862963500321660567580) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345490641) (lf 16577839214) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445872513900345131228) (lf 9445732879214366670928) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335431) (lf 3293455) (lf 1335431) (lf 1335431)) (node (lf 15503532199) (lf 1144021519816441908) (lf 15503532199) (lf 15503532199)) (node (lf 1486246157188972610) (lf 9298113870836938735660) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 136904835670185) (lf 8781695091172493295628) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1204243) (lf 3293511) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 85772107743256) (lf 16040583343) (lf 16040583343)) (node (lf 122609976533143) (lf 9298185950421209350228) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144045712696983726) (lf 127553684439066) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 51131384569883) (lf 3408249) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711688377) (lf 138552693194836) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 10335739930) (lf 1826911) (lf 1826911)) (node (lf 1153058410315284712) (lf 114361826410556) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 35736342749209) (lf 878300893853155356) (lf 35736342749209) (lf 35736342749209)) (node (lf 1564735) (lf 954873082634993692) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 1112519965414375528) (lf 15772459235) (lf 15772459235)) (lf 140204578824415))) (node (node (node (lf 1105927) (lf 3490079) (lf 1105927) (lf 1105927)) (node (lf 1384615) (lf 107215269527616) (lf 1384615) (lf 1384615)) (node (lf 15906480269) (lf 954862084565925940) (lf 15906480269) (lf 15906480269)) (node (lf 16846266603) (lf 8117306060842591354894) (lf 16846266603) (lf 16846266603))) (node (node (lf 10182981059645553131524) (lf 3211609) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 417827) (lf 136349911810076) (lf 417827) (lf 417827)) (node (lf 1549304248956272724) (lf 1135032458745348196) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2007267) (lf 8191093047033168429088) (lf 2007267) (lf 2007267))) (node (node (lf 121508719730843) (lf 3309953) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548349) (lf 139654620758136) (lf 1548349) (lf 1548349)) (node (lf 122610245099679) (lf 16577232932) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114816731) (lf 140750776959046) (lf 17114816731) (lf 17114816731))) (node (node (lf 106113677893785) (lf 85771236016156) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325179) (lf 9150620974244193681436) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132901) (lf 8117261023746805940236) (lf 130307766132901) (lf 130307766132901)) (lf 70927023743073))) (node (node (node (lf 13490135173) (lf 3195179) (lf 13490135173) (lf 13490135173)) (node (lf 1342130966965354530) (lf 1135023663659057236) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1513271053890756686) (lf 1117002671636545600) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 130307900350637) (lf 8117459183229922230286) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 270361) (lf 3342687) (lf 270361) (lf 270361)) (node (lf 1098979476296319140) (lf 138549740404776) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853203) (lf 9396215820) (lf 14832853203) (lf 14832853203)) (node (lf 8121131061) (lf 130852622024736) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022421519) (lf 14227767363) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311901) (lf 8265105198911463276568) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332689952801) (lf 14764703795) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224768237) (lf 129757942218856) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1351717) (lf 1035935127954047016) (lf 1351717) (lf 1351717)) (node (lf 17248559293) (lf 1117002670025932840) (lf 17248559293) (lf 17248559293)) (node (lf 131407277777095) (lf 7674584201973245181964) (lf 131407277777095) (lf 131407277777095)) (lf 141304359002361)))) (node (node (node (node (lf 548871) (lf 3547567) (lf 548871) (lf 548871)) (node (lf 125906229436549) (lf 1135014320159031342) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035937878814244998) (lf 900825490133614636) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642281) (lf 8117504218126684389388) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 918828892453707914) (lf 3277117) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130304812884133) (lf 1117019164512288870) (lf 130304812884133) (lf 130304812884133)) (node (lf 958549) (lf 1144039663100477540) (lf 958549) (lf 958549)) (node (lf 69826438291503) (lf 8191093043734633545754) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8043618171440365453450) (lf 3285391) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543157) (lf 138551351017536) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441811996) (lf 12013649934) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2040055) (lf 130852890460196) (lf 2040055) (lf 2040055))) (node (node (lf 122606218076311) (lf 1008889888743620632) (lf 122606218076311) (lf 122606218076311)) (node (lf 139101174472877) (lf 6641611578635998052380) (lf 139101174472877) (lf 139101174472877)) (node (lf 123709890896033) (lf 999907980940656710) (lf 123709890896033) (lf 123709890896033)) (node (lf 9335178535360133824700) (lf 9445732885811436437596) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597579) (lf 3227925) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 107214866874426) (lf 15503581351) (lf 15503581351)) (node (lf 1679499) (lf 8412526041208705155118) (lf 1679499) (lf 1679499)) (node (lf 1117020816129196200) (lf 6051225688587089690638) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10403111059) (lf 3244363) (lf 10403111059) (lf 10403111059)) (node (lf 11745468585) (lf 125354526933016) (lf 11745468585) (lf 11745468585)) (node (lf 1108007568553853078) (lf 1008923971792142422) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926084202601) (lf 7674737332057157451802) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 33537319477261) (lf 3539321) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 136354475212896) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 1044933530176258074) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410315186360) (lf 129754989428796) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10625612834976808796184) (lf 864776894858919964) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523358271) (lf 8412670146501176623132) (lf 8523358271) (lf 8523358271)) (node (lf 8634112179769926238370) (lf 7305550241306580729868) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9445881521099734106302))) (node (node (node (lf 4765048839) (lf 3326241) (lf 4765048839) (lf 4765048839)) (node (lf 15637749925) (lf 1144019867797536832) (lf 15637749925) (lf 15637749925)) (node (lf 7449747535) (lf 9371954894725486215220) (lf 7449747535) (lf 7449747535)) (node (lf 1941613) (lf 9445471634152094990350) (lf 1941613) (lf 1941613))) (node (node (lf 5838725143) (lf 3490139) (lf 5838725143) (lf 5838725143)) (node (lf 1466531) (lf 13423067166) (lf 1466531) (lf 1466531)) (node (lf 1549304248956256280) (lf 1135043453861691504) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2023651) (lf 9445471644047699640352) (lf 2023651) (lf 2023651))) (node (node (lf 121508719730829) (lf 13087522846) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311931) (lf 8264843990133075312664) (lf 68723839311931) (lf 68723839311931)) (node (lf 1144037465621479582) (lf 12617441340) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9372081034554964132026) (lf 129756331606096) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 864779649745649816) (lf 1134992877333479452) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9371810785588751483038) (lf 900814494077648926) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1062977070778040484) (lf 8781343810401557757964) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 70926889590881))) (node (node (node (lf 109961364422788) (lf 3326251) (lf 109961364422788) (lf 109961364422788)) (node (lf 3020201997) (lf 117660831318102) (lf 3020201997) (lf 3020201997)) (node (lf 123159329734856) (lf 1116998268758130752) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127393965) (lf 8117504219226196017166) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1269787) (lf 3309923) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123072213014) (lf 125355869110316) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 1112510063635562508) (lf 16846151899) (lf 16846151899)) (node (lf 7852564533) (lf 8191291205416773091360) (lf 7852564533) (lf 7852564533))) (node (node (lf 17044242358287) (lf 15033172035) (lf 17044242358287) (lf 17044242358287)) (node (lf 95507501207548606221221916) (lf 9371954879332323426328) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6510321697) (lf 14899634270) (lf 6510321697) (lf 6510321697)) (node (lf 139105067180221) (lf 140753327095916) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 55528894341157) (lf 878297596391964716) (lf 55528894341157) (lf 55528894341157)) (node (lf 17248559265) (lf 8486529186987256873000) (lf 17248559265) (lf 17248559265)) (node (lf 131407143297191) (lf 7305757406889440149516) (lf 131407143297191) (lf 131407143297191)) (lf 141304358772929)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526037914533249156) (lf 878307492533633076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 954873083708735532) (lf 15638012103) (lf 15638012103)) (node (lf 136904835916005) (lf 8707854071681992327180) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1216014782356905990) (lf 3408193) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1433647) (lf 136352529055856) (lf 1433647) (lf 1433647)) (node (lf 134155184283858) (lf 139651399532656) (lf 134155184283858) (lf 134155184283858)) (node (lf 110621361578709332299202606) (lf 103364428267546) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 18143888236557) (lf 3359091) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705081) (lf 15436677222) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218653) (lf 999897533097164814) (lf 139103322218653) (lf 139103322218653)) (node (lf 2039929) (lf 8707755005684329529380) (lf 2039929) (lf 2039929))) (node (node (lf 122608365592719) (lf 1135014318682636312) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971869) (lf 900818891990007836) (lf 139100905971869) (lf 139100905971869)) (node (lf 1013431976714698912) (lf 999920075568562268) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 69827243663455) (lf 8781713150650979549278) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 7158066364012550996100) (lf 3162395) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 109964250579008) (lf 57727112241189) (lf 57727112241189)) (node (lf 1794187) (lf 837768494254080052) (lf 1794187) (lf 1794187)) (node (lf 8255283307) (lf 8559982882616152113166) (lf 8255283307) (lf 8255283307))) (node (node (lf 3557007385) (lf 3178833) (lf 3557007385) (lf 3557007385)) (node (lf 105564794618024) (lf 98966515908636) (lf 105564794618024) (lf 105564794618024)) (node (lf 5839167513) (lf 9150621006130030886998) (lf 5839167513) (lf 5839167513)) (node (lf 62129722695761) (lf 9445723842328297963546) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6241361933) (lf 3391869) (lf 6241361933) (lf 6241361933)) (node (lf 138001528627387) (lf 15301738596) (lf 138001528627387) (lf 138001528627387)) (node (lf 105784551419033653416149022) (lf 12013797408) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389615675) (lf 8560181066288524214332) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625756967207516225560) (lf 954848888547205148) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228243487) (lf 8265105201110486532124) (lf 4228243487) (lf 4228243487)) (node (lf 64328745951333) (lf 8559928838321111941132) (lf 64328745951333) (lf 64328745951333)) (lf 2105473))) (node (node (node (lf 1630343) (lf 3260709) (lf 1630343) (lf 1630343)) (node (lf 1515689) (lf 13423370352) (lf 1515689) (lf 1515689)) (node (lf 5302181903) (lf 8265006138411358617658) (lf 5302181903) (lf 5302181903)) (node (lf 62129722662957) (lf 108861181181966) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14429659287) (lf 3277149) (lf 14429659287) (lf 14429659287)) (node (lf 4094074917) (lf 136350046027806) (lf 4094074917) (lf 4094074917)) (node (lf 8255152219) (lf 2023475) (lf 8255152219) (lf 8255152219)) (node (lf 2056371) (lf 8560136014899087638560) (lf 2056371) (lf 2056371))) (node (node (lf 8117414157133615939724) (lf 12080734260) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33539064438813) (lf 954873082366558232) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338141) (lf 13288128563) (lf 6510338141) (lf 6510338141)) (node (lf 68727732019261) (lf 127558113624156) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1335331) (lf 864777999202385950) (lf 1335331) (lf 1335331)) (node (lf 11806492703664705601592) (lf 900814494748737576) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 87970325725196) (lf 1892455) (lf 1892455)) (lf 70926889394241))) (node (node (node (lf 109962438312068) (lf 3424565) (lf 109962438312068) (lf 109962438312068)) (node (lf 7315234829) (lf 1117015862219309152) (lf 7315234829) (lf 7315234829)) (node (lf 15034097864) (lf 1035944475950366804) (lf 15034097864) (lf 15034097864)) (node (lf 1135037413930401964) (lf 8707863079980758712334) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 50031738707987) (lf 3457383) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515671) (lf 102266661453876) (lf 1515671) (lf 1515671)) (node (lf 9224371956933029675162) (lf 1112516660705427468) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114357) (lf 8707854082677108604960) (lf 16712114357) (lf 16712114357))) (node (node (lf 86441664369572614550798358) (lf 15436636262) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557187765) (lf 8264852999531353325596) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657838161) (lf 15570231400) (lf 8657838161) (lf 8657838161)) (node (lf 141304224719037) (lf 8781587036667273412678) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 95119098552483) (lf 878307491996762156) (lf 95119098552483) (lf 95119098552483)) (node (lf 811075) (lf 9150620980841263448104) (lf 811075) (lf 811075)) (node (lf 9076870068535266164902) (lf 108861046964236) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 141303956119745)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 3154452519) (lf 1026927929504596020) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 8265096202707324796972) (lf 876623) (lf 876623)) (node (lf 136904835915945) (lf 8707863078881247084556) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 86871016292486) (lf 3162439) (lf 86871016292486) (lf 86871016292486)) (node (lf 11142328850567594819598) (lf 1135043458626453624) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6376054855) (lf 8412724220483030745172) (lf 6376054855) (lf 6376054855)) (node (lf 139654017663206) (lf 108861986488346) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 4093878299) (lf 3506547) (lf 4093878299) (lf 4093878299)) (node (lf 12416622761) (lf 125358553464916) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811344028) (lf 806234503587856410) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 113643749955258445950943288) (lf 9445723847825856102436) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8191210140627843104910) (lf 756690503801831452) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401697948) (lf 9371756723147742019612) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1153045214430625952) (lf 1062971569863491678) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304358985951))) (node (node (node (lf 303109) (lf 3293467) (lf 303109) (lf 303109)) (node (lf 1333122668064743462) (lf 1008913531800387648) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 15906513101) (lf 954873084245606452) (lf 15906513101) (lf 15906513101)) (node (lf 876643) (lf 8117288046444081840142) (lf 876643) (lf 876643))) (node (node (lf 10182836931263069306884) (lf 3293521) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 12886327464) (lf 117658213859356) (lf 12886327464) (lf 12886327464)) (node (lf 8120967253) (lf 9372063005305799114848) (lf 8120967253) (lf 8120967253)) (node (lf 1007715) (lf 90170691190816) (lf 1007715) (lf 1007715))) (node (node (lf 103914654638235) (lf 3383707) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126004373065261234) (lf 16643981424) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862875) (lf 990890335050367008) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980599019) (lf 122059079008326) (lf 16980599019) (lf 16980599019))) (node (node (lf 123705863954589) (lf 1008892087766876188) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575583) (lf 9298167905236374257692) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132963) (lf 5903651734897633214476) (lf 130307766132963) (lf 130307766132963)) (lf 70927023841345))) (node (node (node (lf 13355901063) (lf 3408169) (lf 13355901063) (lf 13355901063)) (node (lf 7181131821) (lf 116557561593940) (lf 7181131821) (lf 7181131821)) (node (lf 1712209) (lf 9298167921729048674362) (lf 1712209) (lf 1712209)) (node (lf 13429734148749317144620) (lf 127552879132686) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14429708439) (lf 3211615) (lf 14429708439) (lf 14429708439)) (node (lf 134702859460773) (lf 125355600674856) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376087579) (lf 846775145632071692) (lf 6376087579) (lf 6376087579)) (node (lf 9224480056518695862450) (lf 120957017227296) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18144022454295) (lf 12886040640) (lf 18144022454295) (lf 18144022454295)) (node (lf 35738221977629) (lf 8265096191712208519192) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510338129) (lf 13959299123) (lf 6510338129) (lf 6510338129)) (node (lf 68727329366109) (lf 127558247841886) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11208532131) (lf 878296496611885096) (lf 11208532131) (lf 11208532131)) (node (lf 12953575585) (lf 1008916278968844328) (lf 12953575585) (lf 12953575585)) (node (lf 61029808365639) (lf 8707583855704349605900) (lf 61029808365639) (lf 61029808365639)) (lf 70926084087873))) (node (node (node (lf 1155085) (lf 3408183) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 1144037459983581280) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698586323) (lf 1144030867007455316) (lf 14698586323) (lf 14698586323)) (node (lf 62129856929895) (lf 6051252716781923729434) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10404369013426366930962) (lf 3195245) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1466519) (lf 12080513076) (lf 1466519) (lf 1466519)) (node (lf 68725987057749) (lf 1153019920293822476) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547861) (lf 103365099356196) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282395) (lf 16913031292) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665325) (lf 8486258964412544385052) (lf 103916399665325) (lf 103916399665325)) (node (lf 106390194929471084095471648) (lf 16577822828) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139104664527069) (lf 8781650087062056714310) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125906229436579) (lf 1035935128222482476) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 6862999537914772619308) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 127552744914956) (lf 66527500755045) (lf 66527500755045)) (lf 1157564758855778496))))) (node (node (node (node (node (lf 548869) (lf 3293443) (lf 548869) (lf 548869)) (node (lf 125905424130181) (lf 1144021519279570988) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023060679) (lf 900822191598682156) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 8191246158425383026700) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 774704907278172292) (lf 3506491) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15906349229) (lf 1135032463510175844) (lf 15906349229) (lf 15906349229)) (node (lf 1744981) (lf 1035953272043389028) (lf 1744981) (lf 1744981)) (node (lf 69826572574767) (lf 8707583863400931000346) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6862900449933387776138) (lf 3162479) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2023591) (lf 123158187999296) (lf 2023591) (lf 2023591)) (node (lf 12839366271999406669852) (lf 738668412200583182) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1040503) (lf 122056797306916) (lf 1040503) (lf 1040503))) (node (node (lf 122606352326799) (lf 864774700667502616) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557138589) (lf 7084324429206577840156) (lf 106115557138589) (lf 106115557138589)) (node (lf 123710025113761) (lf 17181335680) (lf 123710025113761) (lf 123710025113761)) (node (lf 9445872513900345131196) (lf 8781695128555888640080) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597575) (lf 3326223) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 864793392365174842) (lf 11745419427) (lf 11745419427)) (node (lf 1679555) (lf 9150593961442522431532) (lf 1679555) (lf 1679555)) (node (lf 1117020816129425576) (lf 9445777877827245113356) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 188435) (lf 3342663) (lf 188435) (lf 188435)) (node (lf 16040452239) (lf 13423018008) (lf 16040452239) (lf 16040452239)) (node (lf 1108007568553951430) (lf 1117009263874408532) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 62129856946281) (lf 129752707727386) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2214830093) (lf 3424633) (lf 2214830093) (lf 2214830093)) (node (lf 12416524441) (lf 123159664394326) (lf 12416524441) (lf 12416524441)) (node (lf 53332690034775) (lf 16577151002) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445854497302812360888) (lf 120958896275516) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 53328528793625) (lf 837755301926486044) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592315) (lf 1008916278163537948) (lf 4362592315) (lf 4362592315)) (node (lf 15369789603) (lf 1153049059969204328) (lf 15369789603) (lf 15369789603)) (lf 140204578824383))) (node (node (node (lf 1543626759) (lf 3178785) (lf 1543626759) (lf 1543626759)) (node (lf 15637749927) (lf 1116998270033264704) (lf 15637749927) (lf 15637749927)) (node (lf 1062970472298815628) (lf 9298113875234985246772) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16040943843) (lf 8191093037137563779086) (lf 16040943843) (lf 16040943843))) (node (node (lf 10182981059645553180676) (lf 3227993) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 417811) (lf 138548935098396) (lf 417811) (lf 417811)) (node (lf 1549291054145634328) (lf 1144039658134306916) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2007251) (lf 8560027928508030550048) (lf 2007251) (lf 2007251))) (node (node (lf 103914654638221) (lf 13087473688) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026805) (lf 139654889193596) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699579551) (lf 1062947929356861476) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816699) (lf 120960238452816) (lf 17114816699) (lf 17114816699))) (node (node (lf 123705863938201) (lf 107212853608476) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819226783) (lf 1116978477548830748) (lf 12819226783) (lf 12819226783)) (node (lf 134705812644005) (lf 8191048000041778364428) (lf 134705812644005) (lf 134705812644005)) (lf 70927023743041))) (node (node (node (lf 13490266245) (lf 3244331) (lf 13490266245) (lf 13490266245)) (node (lf 1342130966965370914) (lf 1135023667417153620) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1513271053890756686) (lf 1144024269400817728) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139104127590605) (lf 8191246159524894654478) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10805780631) (lf 3514795) (lf 10805780631) (lf 10805780631)) (node (lf 1098981675319574692) (lf 102266124582956) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16846135515) (lf 16577036300) (lf 16846135515) (lf 16846135515)) (node (lf 8389566565) (lf 140748226822176) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165847) (lf 14228676692) (lf 52229017165847) (lf 52229017165847)) (node (lf 33538661785629) (lf 9150548914451132366872) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010329633) (lf 14765416540) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224768221) (lf 130857453863016) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 29140078370853) (lf 107213658914856) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197728417) (lf 9298113868637915480104) (lf 141300197728417) (lf 141300197728417)) (node (lf 131407277777063) (lf 8191093036038052151308) (lf 131407277777063) (lf 131407277777063)) (lf 141304359002337)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 1144021519413788718) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575395639430) (lf 864785693971841068) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196226605860044900) (lf 8191291194421656813580) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 7527046286980775231620) (lf 3309885) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 1135033563021803622) (lf 130303739076749) (lf 130303739076749)) (node (lf 134155184283858) (lf 126457259884646) (lf 134155184283858) (lf 134155184283858)) (node (lf 110621361578709332567834702) (lf 8707601877799440515098) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 8043618172539877081226) (lf 3309935) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825639465) (lf 139650862661696) (lf 3825639465) (lf 3825639465)) (node (lf 123709890977949) (lf 9530433550) (lf 123709890977949) (lf 123709890977949)) (node (lf 2089207) (lf 140748495257636) (lf 2089207) (lf 2089207))) (node (node (lf 122606218076303) (lf 1008913529116033048) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472861) (lf 7822203199355556839452) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345474209) (lf 1062958375723958342) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445872510601273245884) (lf 8781695135152958406748) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (node (lf 15503515783) (lf 1116999922454822970) (lf 15503515783) (lf 15503515783)) (node (lf 1794243) (lf 8265096203806836424750) (lf 1794243) (lf 1794243)) (node (lf 1117020815994978472) (lf 6936669404126758780942) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 14161207443) (lf 3260747) (lf 14161207443) (lf 14161207443)) (node (lf 12953444525) (lf 10201464856) (lf 12953444525) (lf 12953444525)) (node (lf 9076798001593970114710) (lf 9150593984532266614870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129856913489) (lf 8560181047596826542106) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 51129505521677) (lf 3187075) (lf 51129505521677) (lf 51129505521677)) (node (lf 4094124059) (lf 138553498501216) (lf 4094124059) (lf 4094124059)) (node (lf 69825364451359) (lf 1062947928685772826) (lf 69825364451359) (lf 69825364451359)) (node (lf 2056315) (lf 130854501072956) (lf 2056315) (lf 2056315))) (node (node (lf 10625756950164884652056) (lf 878307490923020316) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228341807) (lf 954848890426392604) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 7674485122781442850828) (lf 1876069) (lf 1876069)) (lf 9445881521099733975230))) (node (node (node (lf 1171591) (lf 3178789) (lf 1171591) (lf 1171591)) (node (lf 12416524453) (lf 1144021520621748288) (lf 12416524453) (lf 12416524453)) (node (lf 5436465167) (lf 1026919678603984948) (lf 5436465167) (lf 5436465167)) (node (lf 68727060930667) (lf 103363622961166) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10268893331) (lf 3178845) (lf 10268893331) (lf 10268893331)) (node (lf 1466515) (lf 123155906297886) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 1144050653250650224) (lf 1794139) (lf 1794139)) (node (lf 2023603) (lf 103364830920736) (lf 2023603) (lf 2023603))) (node (node (lf 846764701413228684) (lf 13087604776) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 33539064504365) (lf 900814493674995736) (lf 33539064504365) (lf 33539064504365)) (node (lf 1144037465621446814) (lf 16577429564) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 2072701) (lf 130855843250256) (lf 2072701) (lf 2072701))) (node (node (lf 1008911880453079196) (lf 1135014318951071772) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1581121) (lf 8486276979910565527582) (lf 1581121) (lf 1581121)) (node (lf 1099005867797004452) (lf 9445426597056309575692) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 70926889590849))) (node (node (node (lf 109962438164612) (lf 3440943) (lf 109962438164612) (lf 109962438164612)) (node (lf 7315234853) (lf 1026943873429831776) (lf 7315234853) (lf 7315234853)) (node (lf 123159329734856) (lf 9298276011418640646208) (lf 123159329734856) (lf 123159329734856)) (node (lf 1135037413930598604) (lf 8191291195521168441358) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 32437673631771) (lf 3391845) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515699) (lf 11543642156) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 999876089398845452) (lf 14967070875) (lf 14967070875)) (node (lf 16980582645) (lf 8707800039481580060704) (lf 16980582645) (lf 16980582645))) (node (node (lf 52228882915351) (lf 15033983072) (lf 52228882915351) (lf 52228882915351)) (node (lf 95509714830349899919622172) (lf 1026904285441196056) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010313297) (lf 16577708126) (lf 70925010313297) (lf 70925010313297)) (node (lf 139105067049149) (lf 140753461313646) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88253503491431971867082756) (lf 878300894926897196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9445602264933595545760) (lf 1026913081534218280) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870068535266394310) (lf 8117414146134136815628) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141304224751841)))) (node (node (node (node (lf 1106053) (lf 3260685) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 109964250480692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638077641) (lf 1035937877001551916) (lf 15638077641) (lf 15638077641)) (node (lf 128108608659657) (lf 8781641047976964751372) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1216014783430647814) (lf 3440961) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3154436111) (lf 138551552344176) (lf 3154436111) (lf 3154436111)) (node (lf 16376365269) (lf 1144050658216755320) (lf 16376365269) (lf 16376365269)) (node (lf 110621361574202983892762670) (lf 8117414153830718210074) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 33537319477275) (lf 3391859) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825541145) (lf 1638512) (lf 3825541145) (lf 3825541145)) (node (lf 139103053717661) (lf 1071955127135223822) (lf 139103053717661) (lf 139103053717661)) (node (lf 8121131113) (lf 8191291207615796346916) (lf 8121131113) (lf 8121131113))) (node (node (lf 7010483411371519295630) (lf 1144021517937393688) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100905906333) (lf 7822230220953321111580) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564941984) (lf 1044956071842349148) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138711704186634747966) (lf 9445795937305731367006) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1089541) (lf 3195163) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 954870336271843392) (lf 57728185999397) (lf 57728185999397)) (node (lf 1925259) (lf 9297996781644673400884) (lf 1925259) (lf 1925259)) (node (lf 893035) (lf 8707556835206096961550) (lf 893035) (lf 893035))) (node (node (lf 5704491033) (lf 3211601) (lf 5704491033) (lf 5704491033)) (node (lf 105564794618024) (lf 102265050841116) (lf 105564794618024) (lf 105564794618024)) (node (lf 8120967255) (lf 1117015860944175200) (lf 8120967255) (lf 8120967255)) (node (lf 70926084186193) (lf 8781650062872800903194) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 6241624093) (lf 3416479) (lf 6241624093) (lf 6241624093)) (node (lf 138001394393243) (lf 136354743648356) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664121374) (lf 16577200160) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523833403) (lf 8560280145480326545468) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756967207516209176) (lf 954870333855924252) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341871) (lf 9371909845535072895004) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971941) (lf 8707502790911056789516) (lf 59930430971941) (lf 59930430971941)) (lf 70927023841401))) (node (node (node (lf 10134610055) (lf 3309861) (lf 10134610055) (lf 10134610055)) (node (lf 15637881001) (lf 138551888470140) (lf 15637881001) (lf 15637881001)) (node (lf 7449862223) (lf 9298023806540972556346) (lf 7449862223) (lf 7449862223)) (node (lf 68727060930605) (lf 114358739402766) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671546515) (lf 3293533) (lf 10671546515) (lf 10671546515)) (node (lf 7852171301) (lf 138549069316126) (lf 7852171301) (lf 7852171301)) (node (lf 6241869851) (lf 806222408020246540) (lf 6241869851) (lf 6241869851)) (node (lf 1859795) (lf 8707709967489032486944) (lf 1859795) (lf 1859795))) (node (node (lf 990895282651873420) (lf 13087703092) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570860077) (lf 1026930676404617240) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690051153) (lf 13289021510) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889492573) (lf 129757136912476) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 303139) (lf 954870333990141982) (lf 303139) (lf 303139)) (node (lf 11806492703664705568800) (lf 7822194198753371848744) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 57731273482311) (lf 8117288045344570212364) (lf 57731273482311) (lf 57731273482311)) (lf 70926621089889))) (node (node (node (lf 1155211) (lf 3473717) (lf 1155211) (lf 1155211)) (node (lf 33538124849165) (lf 1117015865977405536) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839167571) (lf 116561655234644) (lf 5839167571) (lf 5839167571)) (node (lf 9298226494919463764140) (lf 8707908115977032499214) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10404224882845128286226) (lf 3228009) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2023609) (lf 105565196386356) (lf 2023609) (lf 2023609)) (node (lf 1810525) (lf 1071933684510515212) (lf 1810525) (lf 1810525)) (node (lf 16980549861) (lf 8781641058972081029152) (lf 16980549861) (lf 16980549861))) (node (node (lf 86441664369572064459407374) (lf 917571) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115557187757) (lf 9371657643955939688476) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510223393) (lf 16577790056) (lf 6510223393) (lf 6510223393)) (node (lf 141304224653533) (lf 8560280150977884684358) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99517145063587) (lf 109964250415148) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630403) (lf 1116985074618597416) (lf 1630403) (lf 1630403)) (node (lf 9076870067985174806694) (lf 114358605185036) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1157564759124410560)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 6912548903) (lf 107214464221236) (lf 6912548903) (lf 6912548903)) (node (lf 745539) (lf 8412670155297269645356) (lf 745539) (lf 745539)) (node (lf 128108608430249) (lf 8781650055176219508748) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 95667109314694) (lf 3211591) (lf 95667109314694) (lf 95667109314694)) (node (lf 11745419407) (lf 1144050654123114616) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038389123694614) (lf 1008922872280514644) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 131407344877742) (lf 114359544709146) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 6241361947) (lf 3539315) (lf 6241361947) (lf 6241361947)) (node (lf 12416622745) (lf 126458065109076) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811278492) (lf 846775146571595802) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141303956283625) (lf 8781650068370359042084) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8191210140627843072142) (lf 878294296783290396) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808194401632412) (lf 7084387479601361141788) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6913040483) (lf 1112518865231642718) (lf 6913040483) (lf 6913040483)) (lf 141304358887647))) (node (node (node (lf 1155205) (lf 3326235) (lf 1155205) (lf 1155205)) (node (lf 1333122668064743460) (lf 1026927930309902400) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 14027432077) (lf 1035937877538422836) (lf 14027432077) (lf 14027432077)) (node (lf 1007723) (lf 6936714440123032567822) (lf 1007723) (lf 1007723))) (node (node (lf 10182981046451145162756) (lf 3342673) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12886311080) (lf 123155772080156) (lf 12886311080) (lf 12886311080)) (node (lf 6510256153) (lf 1035953266137808996) (lf 6510256153) (lf 6510256153)) (node (lf 111830139851395718072385586) (lf 7305649331493499338784) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121506840682651) (lf 3408255) (lf 121506840682651) (lf 121506840682651)) (node (lf 9224227824150620029082) (lf 16912449648) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862871) (lf 846775147242684452) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980599003) (lf 127556637229126) (lf 16980599003) (lf 16980599003))) (node (node (lf 106113677910169) (lf 1008913529384468508) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114341567) (lf 9371954881531346681884) (lf 17114341567) (lf 17114341567)) (node (lf 128108474425509) (lf 6051225687487578062860) (lf 128108474425509) (lf 128108474425509)) (lf 70927023808625))) (node (node (node (lf 13356032135) (lf 3424553) (lf 13356032135) (lf 13356032135)) (node (lf 1342104577880981538) (lf 116555749425219) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1513271053890756686) (lf 9298185936127558189114) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13429788193594314407980) (lf 129751902421006) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7895918115861830975622) (lf 3244383) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 846777897163571364) (lf 126455112319016) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6107586587) (lf 1112492471449255948) (lf 6107586587) (lf 6107586587)) (node (lf 8389599349) (lf 122056528871456) (lf 8389599349) (lf 8389599349))) (node (node (lf 18144022454287) (lf 13087801408) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311925) (lf 954846691403137048) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838175) (lf 13960110160) (lf 8657838175) (lf 8657838175)) (node (lf 68726792364093) (lf 129757271130206) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15235063971) (lf 878307491728326696) (lf 15235063971) (lf 15235063971)) (node (lf 17248559295) (lf 1026930677478359080) (lf 17248559295) (lf 17248559295)) (node (lf 108203214782563847118798886) (lf 9445453618654073847820) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 116061638510497148659695712))) (node (node (node (lf 147336437276676) (lf 3424567) (lf 147336437276676) (lf 147336437276676)) (node (lf 12684992677) (lf 1144037463741677664) (lf 12684992677) (lf 12684992677)) (node (lf 14295916691) (lf 1026943873765376096) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574827) (lf 6936696432321592819738) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10404369013426501148690) (lf 3244397) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1564839) (lf 138550545711156) (lf 1564839) (lf 1564839)) (node (lf 53332555767837) (lf 1153057303689166860) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443547829) (lf 7305757420083579682852) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606352326811) (lf 17047249022) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100906021045) (lf 756690506821730332) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025212113) (lf 15972810803) (lf 123710025212113) (lf 123710025212113)) (node (lf 139104664527037) (lf 8191345275000580702288) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99517413531813) (lf 107213927350316) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504854511682) (lf 7084360466799689891884) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 57731273498665) (lf 129751768203276) (lf 57731273498665) (lf 57731273498665)) (lf 1157563659344150720))))))
set_option maxRecDepth 524288 in
private def p36074 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3df2875c0a9017943a621d858d08dd439e21f90e58b0e11ca871c0310871423e2c4908ea1c31ea42a650df808203a41278074a1bb1e7c35050db8dde1e3286cc7410679435e1fd86dca1ab00fc044488b9262222a869c5590a11434643188faa19f164423950cd8876163423950cb887611ca864c43f218f1614239488d921a2232862c8911035430e0908082a183013c7f9484b921a212a468c93111a112ae38984aaa17f0cbc58250a391fa24c48514901920242f646a8508a177138c2a650b789c61e7c85b50b989c642de2c0854ca16b15bc23450b38af611a2858c6f90f0d42ae03b90aaa15f01e485550ad8aea11a2855c04f013942a60968082a14f206c44888bf08d142960a48088a14722dc23450a18e261c3c2a8509f88522f3e389870f0a912f365e68407179d427617d86d90be1426e2f2869ea133052c0e9509785a2085241ac115106a41da41dc90d107542562bb8dd4a12715a4848c5771db9423e3cf854c8ed31da43ba86dca11b4204040508b84fe0ad2844c65f1f7a020a843c65f20de235a842c427085a420e16782cd006942067de865ea0ff15a42bb8ef0a0fb15a472c507b830e152a7c2c8bf11b2118420d85069f0341ec7c0855d0ad23e327c0d07b1f0215547c2507b8abe15d42b58f7ea0f33ec420650778072049c03f432780de01b419380eaa0eb06040c2830aa0e7087c1005071807202147de865ca0df238c481506d81b212a2813c70f078a409a3d7c70f0f5d41ae164831f05c50cee165833aa0d3075c7dc506785ea0bc40d050658b06147a459c8b30849418e040906188c23ff640d8891117d0cee1e1833a8e531c343944fdd8e1a3ff2396c70d0e5928ee40f89d9926223f24eac70d1fb926361958fdc930f10b42394985930a28ec4ec898c930b27544c2898693ab06ac4ea505f81a203aa82ec30101d50cc61618330a0b70bd41788196a0b303440cb82f101d524ee49e893a912b22541ea50578e1a0ca4393505589ba05cc07c4835902224bc41a9053815203e2828c89d11f5413e07c904d9f8620427fec6251ff9412e06e847b0955412645089211041411e46d892f1169226644c889b127121d64948874910724f44414985835226124ecc1a50356276281ec2250be5408e2de86dc96d71c341949022953f1c34311872695271c348114a7595262a7c3e28a7494e31b4c3c44a4787921a7a521ca4714e22a4c3ed8a42948f291c5b587d714752dae3ec87db14e129365268b6a953340f43eb87c1153140ee37d82e4949b40ec5264879826e3712406c80d10f14116387873b0f55410e4d587d9138929f608f8e8092270b241c4831b0df60b8a430c91310c1293652687db14f9410644b89279252249a81fc6f70f1140f653887bf14f927560d389d485cf0b24173503b8f821f0c51d50398e761e1a81bc861122624aa439c2c906360b8a0cec873124906660cc8301033940d608f8dbca06706bc4098931109140c63688784a05f1bec3c4502d901a226247ac91311e940ae38686f120520bcc39349158e1a1bd41908726901f203c48a86bea053168c2f94895912a21ce49b8872a04f1d1c3d7487b901e21ec1765025912e217e494885e91e324f447850238dde1c9a810c6d50615407e37f82e4a03b1c3c1e487af0f621b54150830aa0371cec3c282870f11291e52387dd14e94066165870f0e8e1b72170c2c905c10b9616482e4a02f23c449e885aa02b09d4809c6370cbd404639d87aca01f0774118482f921a20ba806c47b09251e3e274810885bf0b2416f478b8f1e1b0c3c5500b85961d041a050098e1a1bc45b0500785960cea5b2c70d16c9174e38882290b5617c22e6c5cd0d8a174a802c7770ffe146419486f30e5531b66368ccd0f7a333a801c6fd0b9540063f683bf0f5d23e61f583df0615202640488f8851f01dc14784450086022a437c3250e590a7614e82ed10de24a443f440d87ee10327ffc70d1ffb0ca43964b6b953e29d43e48a46892f2dac18087b08923124436384969ff71b0c369848e9ff30a040454ff78f3e161435084330a912dae38784a90da61eaa5b3c2250be92d86194872a96bb2d745b08b6709622daa7fac32b0e592d96195872a96bb2d6c5b284b316b92d6e25b84bd16b53fce03c809e9fe31bc43924fef80f2027404f806f00da03741e383271f613eee03b8fba90c724bc4314fed86360fba7f5c81711ab243446a486b901221aa7f4c43d006600ac7f3c6410871215e47188569fcb13ac36e4fe38c8219ca432c93110c93efe7df88649fc313bc21c4fdf84663ee601d8fb901013f7637787289fb7009400e8fd984b201ba7ebc937122d2276497889c9fab0bb4438893d10f53f4e1dd82aa9fa3092c0374fcf90c624bc4084fcd8096025a7e5c25300dd3f2621e84709f670f2c39d8fb29f8f204440ec92f10393f16073830a9f8724bc41a4fc1906e3efe498881e9f7b240c47188189f7710fc0454fb983e23ede40a88539242214a7dac5b70cb93ece38785430fce1eba7d8c711044a0c2a7d7c3c50e8e0cfa103c1f9040e00d27d6c323038a03aa7d5c3ab03520f5a7d4c70f0d363e9e11685f697eb2fdc664860917e92fde2fd85ff17ed3e962fd8c929f4708942f845bb8bf6167c2dd4fa181aa12a27cfc257048e0c2a7cec30d068e0f52100c59f0bbd07d60fa82010069) (ReplayFast.packedGroup 6 0x129406f519989a246628dbc5c50ce546d629a91b391c2228a8d8c61103d2183a8d7c487017d46b60218281010d46ae02a806ca317423c3cf918aa3531e7c2a451a78152047c07c40db81ae036c01a51a59076208c04a51a3903e02528d0c17d021a0cf446586d30d86467e2498520a33b026c7df8260a337075c13044098bca10228ccc5550a0d465e7e0809aa32b015401a5193816600d2405c63703ae202c4595191918e234a8c6d18d04c1463e89b806aa31b21b4459518b88661a728c4c293057d461e3d987f68b7f077c2df518587da07428c1c6d30955460612c82bca2ff0a6c13044058baa1264202517d83ba00d28bdc3ed057945e632f9177884614228bac5ed201d45ce277908ea2e31e848b7c0e7127945b62ea8404a2d7243c34851659f86135c8b280f8a2d304d404142ed85da25028b3c135226945960088802a2c7122c28651618bb2100a8afc4030d22457648788a4a2b70104125806aa2b30cb4132513d87ba44f28abc2a71fe5455624e8936a2a7137449050d9a27a01aa2dfc5bf0bc216b2839c2a70141413e2f38230a00b44847fcc03901013fbe0408001012d3e963a383c506793e760b990551efb002404a4f758b0642ea5fbc269057d2d6e2f2840c928b002c04d493d848a095418549378096100249ac05b013924c604b800b04c124be22090049253013c7f749218072413a48fc44908c52476384907292371c0424944978e1e125a48cc0771ff11e662618b5a84031c2410045df8e12177a24fc70b093d1c76382871c8e0f1c1c3cc47978e0e1e5a202c3f308090ffe1f983fe88070fcc20149178bfa2fda486c5fd1f490b6616082d888030fcc20048e7874e3e72465c2cb21b1226e7ba84491ef9222644d8888912324a446542ed92520bb2405c891101521b6448886c90b3224442c483f912220fa419c8911065209e4488826915324c4454401592620052428c93110a122b647388ac920f24dc48b48ef926e24d2471c93711dd210649e88408b43238c2d048f791c62512447c8e3111d232648688c8915f2484457480592422012476c92111ed231e49088c6914324844504803925e200a400c92f100123ae497890691b724bc46d46bf923e1afa466c91d0d7d232e48c86be9163246c35f45a191da1682457c8eb0b41138646584e0915b23342704425915e1092455c8ad084922a6455842490ff22c4212480391521092176c87f05d9005640180149017202c00a4807900e0052402c805002920064008014a2a301ec03c8198a29f04ec044842902113f3622a8fcc931b1c344c6503d8e2240f2836c48320d940463879010953f0ca454f502b8c2a40aa814c7112051400638790008f1f01ec3c74ff58e1a3fd27f8c70d1fe121be386886e96c31c345b04b678e222d9a085c07b0215041e03d8106821b01ec086410f80f6043a207c3f7081d10261fb8408814701e405147ab8e1e1eaa1a1c2cb06850d0616583408f671c3c3d947ad8e1e1eb2084c07b021112161fc8484811b01dc046408f80ee023a043c077010d1cae386872a8e4f1c3439347258e1a1c923d8c70f0f6102ce16780b285c70b2417145f38e2217ca7d3c7111f4d17de38885f68bdf1c442f74fa38e223e8a2f8c7110be117d638885f488170fdc20545ad87f616b20f1c2cd03c5027603c809c811701dc045408980ee02227d0c7131f41129e38984a6895f1c4c25744a98e2612a2256c71309594276367909ca013188c80448e1921a2382827c11b0152413c042514d8bc61b72896c793199d139e273912ca2971c6459e514981d209540355147893a109420088ab1262227a8a2c29f0615243e471890ea28718dc13a9070a2831e4c349507b89c6160c83d513f8b6e198a409c931102544f61f491369027204c89d513780a244da89dc275010144e61ee82a5057944de029830aa14b01dc22190a4a26b09d404151338c661a4a898c275010944be27185830a95405e80b8238a1ab01dc221814921a9206e40d8891117e118a7ebc8b7224201fa03ac25900e701cc00b807490fb10ec2c5847285531d7c284421985da1afc7eb887c84230944185409f84320074108405980f20164154809ea25b139436e512b801e03f27bacf7508a2114c7c1512990d620f2474c8e911030bb444d8880a1b71fec86d87fc906f24c441b51278c5e18b42d185f6a24b1c7c3ff5123a246374c6e081191bdd448e8918115025e3a5a891ced1024639fa890c9311025447e1fc8438a23b3c9c3ab8f309f5f0b2c7d7511b89c6146a88cc7450f5d445e3af865ea22b122c05f51138b5e0852865c587219536f66de812d022e04c46e24dbda22604e40928dbca227375c0908e829203107420d875f120144465878b070f822c2a19fc2cb067d443e09981371c1944362c4910b8f3e1fea884c32300d52406480865e922f245c35f5107852a17543515103a20603f2882c025042521164738844a207003c13249038eb2197c48188e3103243e2590c491164144062458506a1ff034419350fd8a0e43ee46888b691fb23f449888b6a14f429c04050f98266020a415c9311055412e389904aa1ef039405f482d924220b287ac0391be943ce05480fca1e315fc865433d85960cf2832c4e320c943be45f884d91222132876c6490c8e1b72050c07901413dd67be8f7508ae3dca7bec44d0896)) (q (ReplayFast.packedGroup 6 0x148a9b2c43f01114d8e2b48460a67f448440e933f00fd4d8621f8470a17b42f4212535f807e4a229aec8cf0a114d6e3c98536a6b305349abc28501194d5631d86a904ea1a4c0429353a18a2442840d08101094d461f182baa69f04fc3c7534d89de05fc2a551a789ae469a8ccc48b23314d2e209846ea69305ec04e534782f642ba9a2c0a3053e3f129a1cffd08c946868d08108a68322d4230482590322094040933f8002025299ec63704c94cee23088b72673448499bc039026a01fa39fc3130e7d4a2622292888cf31ec43d582f10d861ca2338c671085619e299ac22d0be14cce277810aa04b00d4841822706151cfe11e902507ad1cf639e873f08714cc61db879696b7105402a8b5aa65f110c0a4851aa65b1ff43fd86ef16c13ef601d85b71f794cae39b8330a65307241c383eea64f016c7f953258e621e5a991cedd0eae3b8a990c39520d54c7e37d906aa63b113c23192e3012d4c6e3208674a6331cec3d75317887a11b2869c4d121a54c562718438a62700ec13d8080a623000403f530f889a1abc23152d987e64b62986c79f0d454c2e8b086af2596247a984c12f1fae4b6a983c56f0d62117a982c143011924660218918a6070764111826091c710cc339485d827e13a428d45bb8b76238c42e53018e3a41041ea52ff8b0246a2913d227116d4bf68628f84a5f704bc03f52f990ca448431b827511520204267800522b20432078c865224218dc13a88a901060204078800504c94bde21288d50a094bd63868626a41b19e4339873d24194bce1268283057d475613681d723a94bc601c811b015201fc4088815113a20b49775097827e425a977c40124fa12e405f52ed830e0272975c7770b1e147c974c4330cdd425e0bf81ce8187425c06152e783ae0052972c3ed057d4b8e41388bea5c3200c45a52df8152135c40552cd84de4b328d1c0a923454b760af8094a5b715c423052cd8d6a18dc2db865d259a216642c8904a5b3458431988aaa5af22d422f52d589c61522834c26d20d14b4e3bb8518a5a3232c08752cf9032204442b889d0806180c2fd81f0a59b075c0f852cb914222e2964d0fb0a193ef632e8fbd01014b1e48f92c59ffa0202961c4d7115141ce0c39072a00b118c80288b6a583160428f52bf863e03aa95ec81d25554aee277819ea573190435052b792121a4295ac827116545ae8b5887ea56747cc29a529d8c6e22cc41f886d25394ac61d7829ca55f45140c9c19301394a7694e80f8a55b18dc40152ab8096115404a48ab914222aa954c56102d61164025849d0a6a2394953c82724694a9631b88a8a54742ac1e390c0832b065485552a18a6a1264205529f8c6e0982915c10d24560422494c05512514a3e01f928ea53b003c130529b88864a3a94cc7570ae6143294bc81d25254a56188871ca5270a6c7e652918a3e146c37c873d0db91d1e054925a878b1d1c1e287aca51f050c044528d831e42aa945c8ef0ec14a26144808aa50f0a6c8ce524182d6156c92052858f3e1542941d1b9246a4a0641388d8a4ff45fc7df8fcca3bf20dc8ef50ffa1fe01b293ec4b1080148f691e8098a4f7228441c51a387e6012c0af8015234524a62058929081949e68628084a4ef137493ac457100549ce08a84dd02c614d446e88df106e228407c80090801451604e91451fe549c641988d8a4df00bc052821505a202f2936c04f22b549ae25a81aea4d3064c0ca830aa28b0f1c8a252678082013c7e85265890612aa8dcc55b2371498e14a8ff2a4c310e408687490679497e2718518a4bb128424241fd83fa00d292dc16324b3137407c52578c7609828b0c45322c1405e10f9017123949567d2810ea4a73e942a8525189ae057c41a51a589ae057c8d280f8a49f009410a524d90f6216c11e524b8f3e167287bc48b21ed49267df8098a48f0fdc7f3524582d606ba921c16b0ac2490691a923f835e48f64258822a4770104036523980be0c2a91ac459246948de05480bea46b05ac04a523387860cf2918c04b08aa057c08a922f812a3f1c03f522d814a043a7f0c64100f63f82915c3c3119548a640f9227a24241da912c03f0111488e2228289011948864178816a3e31bd48f8521f82e6248290ec49d2421486e0379219804a481290bc187215d016602c9075215d485626e91e4a427163c28f521188a617641ff520f8c8a483632186dca25b1c64896520b8dfe0b9a904c5891755481e054811b20a9481610782130b920b8a901c7770ce9480620182950baa1a7a8ffc86522fd47f645088d2a3f7127420051f990ca47de136917f8c76075c8bf51f589ce1b743228438a3e722a446e509b8c82426a8f0c45923c147c61908728a3df00bc10951ed86420b8a8f5c40320923f32278c4f10db947a6220866f223f1df43b584e7223e1b728f3c3c11195479608d9052a3c719041418672a3c305cc04a483190d620c28efc8dd0a6947763b886dca3b711048ecc7770cdd24c640c881110d6207449850d9850643628ebc81f2242020a8eac801239d474e01d91c783ae471a8e8c863239f204404251cd878a1d1c3d950238b86408a8e5c5a30be147263f28788a38f02148e2cfcf04c1470e04e80570615470601f808aa37f20ec21251bd8e0241aa8ddd165119d4366020824b057244e415f82a11f8a43628dcc4d10a0d3f160748fc481bf) (q (ReplayFast.packedGroup 6 0x11448fd54b58b96110424a54b381aa03aa769c7b1204e0efc1cf4e7f9cfe05cc76954b18dce1cd43298760a24701ec03b8dbd9b7a448aa57c0dd034152b640c8080a6030c4c30686e50fb24c02a55c6df0c1a1c72a54c6e505b1529e18d94a58df60b82a51c7f1064a2752a50d01b0d39527e28a859ca93b09bc6ee549b8496084aa4cc6ef0e49525e0e582bea92b0f243d8549387820d0aa48c3c10d414b7e015801923e23ffc10a512b8dde406a508c74f06a62842518c93b0f2d289e01e92de9423289c508835f1461097e4318fc304c6097c211912aa493116c924917ea91f243c45e84649f6f3edc0f9548d933618344e4548b8ef6147a54cc305055529d654c8a74a9130c7437f820505c9521e37a948694f329e407c5151877a0fba4c2c1a322a22612a43c3210e55521619086f505c1480622a9200a9070a0c33a5043a086272253cc41b0129299614a82bc94b3299453c850314b110de21b842d29031de433a547f84da418a98fc07b00ee053c0e3931f02ad51f63c18674a8f7071c28c547987c61e0c605531f886a10b418f814b05c64c7c380851894cb51e427f850114c951e64d984fd139951de1fb83f9276951d64b7896b006951ce011809ca8e3049c041546f8e322cb2a36c6f316c951ae3d181890a992c6658c94699fea3ffc039541ba83614d2a33c82711c951967ee8ff500d5518e49b88b4a8c31594a22545f80820b6c127820ea8bb04e4041545b8ad21192a2cc7810db9514e2719452a8af13ac2a4545596ca074aa29c57f0a9951460998084a897010ca2550ed8dba43b41fd9314a89f15c4232544d82f60274011914ea8970a2c0475449863e0b7aa23c577286151169138464a88703940d754418c76075c136869112220982a1fc05500dd50f615390c0a8773d7c9468ea6a873012c8b0488b815220ac41b888b017a03dc0d2836ca86f02a407ec4d701f943ee87d8508a86b1b4c3618492a8670a847e25431a44e11a2a17c0e701d24512a16c8c7117150ae0238165012950a66ff82711e59441600b9104a84f00942e9840ca84b1a44488c86d1221508e209942180aa1032a0fc5a30bdd507665081c71761506e47288270129506613691f71f9e45a2a0bc7191631505645b9121281d504e45b8464a82300eca07c26d01013eee01f8fbaa673135c4905099a672207a210c3e32131107e20f8011084203f4197940d907a502e4358264a813051c142808681fb0cbc09280fca80f110c947409382be06cc4248847106e207404c80930836002407c5405815a05e40845403863a0b7aa00c147010d4ffe12081dd041d4ff67f58082a7f7092c15f53f98b92170436e53f7a6864cda9fac55727014fce226844b1ec1238e21488e2a7e31d7c319908091030b0c1d88880a7df0e343c553ed889a1aac23250e380f613cc19b90e2926f115449b53eb92821c1a900c04b103a22749008096a7d3084c04f81df05ba1b729f3c63704e60cbc212887f107621ac07e800f26794f96222829101194f8e87f90aea54f455402592a7114d4f8621f8918a7bf135c08c80f8a7bb04c42ad93db89a20aa29ecc46511fa19729ebc57508c14a8626888db103a156c91a816b008a4a8249bc89d103a012c49b8095260712649b64201a60608029eac57f08dd4f4e2e28670a69710fc9a553d180da102c06a8326a79f13bc25080b1090911b621e858508d9061e0c38934a79b413403f53cb8ef219c29e4c3e1278f092415f52d389c6160496952b1a56209929e2c43f244948e602e9238a78700e403f8ffd123d4f06068854a88cf15d423353bf82423e729ded06100fd4eee1fb8438a773016c20553b786460fba9dac0d50955438e871810c957b2b1455d84b315794ece45c8460a763005c9274af985aa2be29d7c4032596118a919c10d246604229d6c449275715dc23053a98aca11829d3d24f00d54e960728aa8a747115449b53a1889e11829cfc13326f709dc0424bff8f061e042e54b878a860f2c3d84b839c82397c2db8e5c86cf110c0a6808e86c30d841b3835518610d761ae835117060d1c5c3435186ba0d2c1a88bfe97cb4dec5f2860117c14e5e141931aa71b112c602c55d08c12ff60548039271a03f21aecb8517fa0d74602512585960b249cb4c138ee64492605c14b073d300e9cf8c1318060d1c605539fa73e30141a98bfea73f0d341af8bfc81a703440d040cf81a6033c01a539d889e025a9cdcadd0c1a2cd29ccc14b0ef614729cbc14b07ce1dec1ce5395916a118a9c9c5b71bf93e767e1881d08b23e729c8c83b11754e3e2de84e6a71b20ec40b8084927f1c0417240d781ae00d2477c7730dfa1472398c731264a1d8c477893ea717203435f5389889e02629c3c04b08aa026a9c2cf4902e6395a9c1c55d2703112c233537f889e118a94ac6e5252924e64068938978718145e1537d910624ca9bdc60d0c0632429bccea51cba37f490f8f5ca6ef1c44387869c995f01742064c9b8b6e350264cc81d1f992d767e090548f332d743cc8c99097212d46504c99993612fc657479989821e6425d8c98a6eb4dd49bb8c890c16324a9bbc6090c1a322a9bacbe317ca181c5ef537389164daa9b8c633089a200a970d2e108c94dbe0c790aea6db056c2a5536b826a4cdc7f58506a6d30154205536789a2112c45445238096100a28ec51d0852) (ReplayFast.packedGroup 6 0x11a2960c4e32581573e435919aab9b18cc32f5179826245e248ec7a50e99241e34d840e91e7241c479891cab971e343fb55ad90d62274ad68260a3e713748f99596ab930e4410a55c781d601aaae2c4d127cd4f6e26893daab871e7c2c087fcab83075494f55bfa06e1c72adec2c9059a0852addc5a508710c7600193de83ff07fc18e839105bd56e641680bcab6f0b2416686c90db2172c10a55b5860a0bcc07550ff883243faad9c24f04820c2aad8c2952b5156be24e9596ab5b002c8fd55ab81a20c2aad4c63704de466aad3c4d7024a4f9aad2c7590cbd414e0899052ab43135cad0485990b21982ad1c00f0189568608c8506ab3f135ca279371116908461218210ab3b02b4087559b825206daaccc5e7201d565e0b184dd0a69565626e91bf0e8d421e9ee875f210d564e08b93e6ab23050cac7c4e902154ace268855b256556360a2851cab1704b40d9558987a606ca741c079009e010484140a1854602841de82ba841b046c09381351d0507f610681fcab0f027c48982bea3df006c8f7558585920b3410b5583821e0b3c058920e96672ccc59a8601166d064e02b8192ab03135c0918508aaff0f8c1d1557d885210cc33a405b8e221c4c02d840eaaf705ec085556f8506171412692f5013e0b24ab75579826a04cc7684467889a1ac4233557785460614051557581ae01ca0c3d32705460a7c0c3805b01ae1054206840b00e61c44ab9cfa10db63f12ab7d56f053e0a8c8e1957187d2095c15f556f9fe6028415c8057030a3e7aab6c2870f0619c2ab5d2c508c53bee2ab856f1df53ec609a8ef292531c4420740d7a64e0a8c49a943d009e096412a80d700ce1034205909d01ba3ec206bc25504b24c9c151829f126a0fdca1e804f00f2420c4949539081e1c442e980d6aad310640375567850e51f292bc1d724ad47d622091f4aacb04bc8dc5563889a1abc22f5561854e557e32090dcaabb112c26e8802a4eb134431d9274aab7002405e555984925502957c04f255d555e26e816301f5555616482cb07413b0e16782cb021939f676181231cf9554e2b2857b1f19062e04e818b2289063e0c7809ca8e704fc0bd94730f1d13ce127806a89e313cc27853818aca4e02aa8c4290cef10cc33b554f916e4fd2aa6c7190999552e37d82e2aa9321b445f5547a68601faaa2c081089a206aaa1c01f0066083aaa0c2db013d54fe1cd813d068554f636186d10b9d470e83a91c2aa77166c28f55398e2603741855537873604041d152f58e224bd2a9ac31b22a12e365ce8b9b0d0e2e32a99c4410f06052c832514188ae4502665c5d90d5a1e4c66540d7809e01e449e806701ad54c637b85ceaa5f0f8415f552d90a607caa95c4171f9154a63c98b40aa4f092c15c54ab8832499a9f8d4c311691a2e20e868aa5b3114c96c52a784fa4fc28eac03b23a9468e22a91a2a34b04648d2527388a249ca769d0451da53fbe2278feea4930a6c924436188aa4a9a1a8c36106a14c1e22492daa43f137490f4bfd82362ff2975c44125d53ef613d8fbc9fb31134983498d85062632188c4171fb10676188819ca8d710fc8674a1185a2284252cc11114b14b7e7f892dea6531624a3551b78f9652aa20fc013083d455622a9154a18709f486140df86364ca202ec05d01bd168614191b687eb0fd42d048af87ea22baa92c4171fb553b622294eca3cf0ef48f354a9862252a29ffc04127fd148e22a8522886f0a1c21b53998b1e4e629acc44326b14cae21f808c87670ecc995517382fe45ca48ec5ff1239529e1c494a6927f0c7c49f53218df64c822dfc6470b7d41b6389906c953f1bc454f55238c7609925a3cb45161e1f3c5a3547d888251f2a90c3e3057d547e171809e93e309c44f8551d80aa104c7e8551b88223f224c6c44104b201042e2809f23c6084c0ee81df0ce21ddca8d80251319546e20a85f723e2189a4c6c98d00e154662c394d0aa2f104c238551589d204fc28f551383824d3a4c6c98d0c5d544645b950f8aee4e82a86c78329e5542e1298072aa13134429a550788263f22a82c15b021d540e34385368d1713442ab86810d164fd48238536aa030a6c1334a47948e1a72a4dc0412935525e20b807504b2525c23a54ff82fa0f740e750e9882643a2a7ec4e30b06146aa7dc86b267953e635a8462a9ef00fc04354f58ae2141aa56c86b295953ce27481450a4145bea79806d22de01baa79c05300a253c67e2893d00e553be0bf84ef027a0422a76c291011553ae0048849105602faa74c561093a114429a4fd180823f42a73c32b0e51539645b94e3889e4d8aa70c5d91675537e2ec8cbea9bb15dca2154dba99a4e469c88746a7a300fc02a841327a153662cc8b12a9af214c43354d5a54a22daa69c45722d5534621e8472a99f112c2ab8460a99b112c9d454cb8932132a499c4d10a111d8e40789330ec5435e1fc90d68e8f044c3a34b5181762d4291bc113246d12ee55584bb164d53263798724a98f23444ec850708461972a62c44d0d56118a409c813116d530e1f984d108a2200aa60c811113a47ea97ec569266e04d424592fca83705ac22c855b09a2506aa5fc44f25b54b6602592d8a97b11ec25354bb89a249d2a5cc6330d4e1972a5bc6b5123d479e0df93b687070e0c8f3419da952067494a53db8aae4dc446793daa2fb0fdc02f917ca3f7)))) (q (q (ReplayFast.packedGroup 6 0x1c04a9c83e107355cc61439558acf70a1cb3d572f824e5cb635793c2ae57013c05181bf05695ca60878109027a0cf2b37c3c3068558463c196108a8b0964b50804f00de007c039943d00f20274068854501d64ee4b3757278c765822b92d0c1053e3f248579267287a0964039862b08ea0344b5991270b464ee436397238a8212a2b90c27b0c661a9c838571f84da5c5ab8ed71720ed5c6e0939719810a5c5e7e79256a8b31dbca2c5715821e04241bc8381057d18ae38687110d821b3431555538ae2554a810c5731efd1b2e3659020ae274d0c040466585260ad22a2c0d101d60c8c19582bf0c5e19943358439090215142545711809e028c15e80d12e1f0c8c075570d821e055ab85c58529a12f965f28c93191e18145f140fb81ee03ec00797098846099276bc5fb0a453a6e1e9857903653a1e76b8e9b025a3a1ab83d5b323dd400e80186d709255c1695d810cae0715d4aa657018ad65532b7fc17f2dfb161c0e7565d8496441404f915b05a25972b7dc0a529dd5be6b31820eac9b027c8f7964cadef05f4199958e9efb057c7be93deadeb0de408756f39f9e45fab78c8a110cd5bbe02a841308155bb60a583e3050e1e0c1d1956d2912548275dc2711d755bae14196e2add3112423056e7801247eab72d02504560c2ab5dc2712d755b8e12685c52b0e4f4ab70c2b72dbb0bccb6e56df84e23c92b22c57f2c895b7617882aaadb7106c20e9102860f0c1c15556d984b20a1ca9056d78eb6434ab6ad56d067a232c322866eada715fca684cb1893a157c3c98cb0ada30a54b0a56cf850e4f2ab66c3b905795b2e21d8470ad930a548cd56c7916e4eaab62c75b0a195ab69bb96aca23715fc88d56c38b9e3f8ab60c1152d4e01fab5fc41508155af61368ec89d7709b475d56bb84da38fab5cc29505715ade45a93d6a6b7116c26e817326b522b624d88acad6b05ac95556b3865603aab58d69d05720afc1dd88f9276d5736ae688fd08cd5abe8f887290de20852b56c30b2d320af4b55c3bf0d415aa63b387faad330a84b4c56a7a2425442b52c58508e95a8e1ec9136ad431c44386862caab30f9415f545fa4da24d499380d1054603aca2f82db07c255642d385cb0d861bdca9b969f86860e6ab4ec2c9059a083ab4dc3e51f1150fe209943ead330a9418555bb87f656eab4bcfcd0d0a148ab4ac12701093e7e7cf82b8ad270fec2d48438ad23275439486f30a415a3e47c82bcad1b104423855f3859257cab45c27f028a47bc3c7568983ae4cf2b43c5af2cd95a1644e8810ad0709d4b055681865e4cf400780f6acff0f9415b567da44e5312b3dc3e5057559e63ac83d306e544463c891110f861f24596567784960104ab4567587da4602b1cd6392301572e36086cb0e1e572ab39c13d039959c693a8139239d59be19591269f13093415f4f878f6a3e243598f86ab9b1d64ae6566d84fe5562b35c3e3211559a620b90af00ea070423a4caf8bca1024657869d148e12a436987aea0770e7c81d8398accf1d5cae656658a7e1a727c4c6a70d523e22315c5d10c55598e37f906aa37f13748df9206acc30934020961eacbf48e4252840eacbb0384063565b8d6a4dfab2cc6330d52196ab2bc58d0876147a79bc1331e6d59563598b34aca70154035565189a21412b27c65d083a117ab26c37f0219592e2148470ac930e741495647865a302ab22c4e3126d423635486332119590e35b9634ac63161cb1856418b0e11d2846c759211958fe4328260ac7b15d435b845eac774d0c04255cd8d525732b1cc2b907c60a4ab0dc3e32c353ff67fe8084ac6f1c3438787fcac6b113cab55633ac66074a8bac2a122e958ce06881ceac63060c23981d1085203542a5562f8b1e1082b16d4051f3d58ae31986ab0cbd58a631986ab0cb9589e14d893192620202b12c4f1021d588e2c88474ac43105c23a561f882a50fab0ecfc5231d586e13f82bea54f04e495356198b461bdc31756178b8e1bec04f45a38c5e18b42d185d0ac2b0cbc090825f239d584e2138472ac2313a40a2851eac1f0f3c0db43f583b60fd292fc43b0afe497ab06c11b00fd582e3559544ac13046c93b91ce830b013c2798041242e0fdc02d8e83030949ae2b095ae896312c493540c3801e07540615607822a06ba499c55b126556363bd958cac0b0cbc12f4059809e13cc02c4ed78242045476b56038f221fe2ac7c13f2b1d55ee09f84e92af54f3609a875721013ab60ad817b1d5a454c7b9525b822a4f3492d46398c72136c401525b822a496ab00c6f70ba157de22695f6815702ac05488acabff052c28e55f386360c2a9aac79326a93f2e0208fcaa9a71374a69428b80860a2aa26d5f3289957f6005929eabf7160c27190e0abf31a6c31355f78c661a42afac8b527e957ce00b9348abe30cbc55b52d78d56113496b55efa70657b696591faabd723f422f54019f8a3e7c035428b85165002af4c75f024a1422af3c17b269d579645c9382abc71bfc1715075a37a0b8c37d851c830b01e41fb9327126a061483a9025045a41b420744f3808203a4279466391fa198aaf0c4d727cd577e41b925aabbb18cc22988a8ab370394acd55db877e1ec2466c4d7254922b645688ccabb309ccad250ed8ece1dcc87647498e920d02aebc5ed081d555e08b832f2aad575692e86dcaba7077c2d655d18ad2) (ReplayFast.packedGroup 6 0xb540c5804f031e42aca068e9f02b621a4054832f107603da0c5cedb1e921584aca8e9f280e16542488f470916310a0c3c04f031618cc0d892172cd2061c0dd8de11bee37ec6fa86ab07e64e0c45b88b510ca49dc6e1817b0ec6028c6f582792dc506ee0c58275031606c4b349217030e18ccbb381bb0ec62e34355943d2cd2485c0c3889b009e47448238f631d4615d408d963aa08f414c14a80a302b6454c74e8eab0aba12742338793208e14e28e8c187242e59d414a90531e0e43ae751925702364742829d0531ffa3a22829c11b2c1202141f9881910d65db27fed2572a924e0a5c6cf491e7247cc74f476387c6013cabb817b268a59ca0ddc1b1009e55dc0c5864d2ece09640dd87631f8a0a7c149972a8ec7013cb348763030e485c12c806b00361aac3198b8d211a4f347948f231e4e0fccaf396091d292e367988f6302663ff49c147639e4a42347a841bb84b20fb48c441b1831643ac6f0826f031643ac6f09767036206ea376d6c9264d06c61a2804f2e4a37dc6ea857701ca1aac2268ce519c22e340c792af218202746e183e1052a056c08980a924c6219c434886310ca20b441d884b11f6242405e80bf234e414c0d896292c5644cc37684890e6616cc3de8762971b0964b9e97251bee37542bb86ab287a37ecaad926307ca2e34701555b8d5621ac45e938083775c946fb86ab089a19340278dd51bd604a40dd8de11bd60b546ea81292e4a37dc2bb80e52ece37ecb41841508be37d445b88b5093a20ac44e955b08015a0e6f08deb05aa09640399449188143aeb92818b2ece43acb418f02aa47075ca915683ae4a18cc13d8edb024e021440c886b281b5b24860526384b25b8c15e50ebaece5a0c0c54b8d8f261ec45c5c59b197506ee0c7814f05262e2a0c5c04f2ece0964a1e818b242e59a40c3889b03763d347858dff1ebe3d045a483f300d6006c5c68f2d07c659cca908ea704d25c9a5c6c3f3093a09dc09980851022205c890889d11aa22dc1ff919927063d5c33e95e72aba3a9a0ddd2172db24d1c0dd8dc31bc237ec6f584dd023a0cbc0eb863b04d62e320ddd3472db259a490b8b5303763c0c7a48f251d3e075c31d813309ba0cbc5c6d40d21e52d2602795771f8a0a7cb9a41bbadb2485c0c3976703760a549a38b53169204cc042881910d6585492b8e888377096415e83e903752d4e138826d1df92d267948e951e4618ec8f941bbadb20b7c0279577242e0964a1e80a305720af4b3a815b02f609a40dd87b1169204cc0428b8d22420b5445b84671e1d2d2679491531d29062eb92818b1e9a3b8cbb58dfe8a8b0b540f9418b809e5d9c12c85452c3e01ac0709711052a0a7c5a48de11baa18ec0c582f52ed237ac09482d504d6466c5a98867031e20b48758dc283175c945a48df72ece062a5a4c259009e15140359711052a5d9c9318b492ed25dac75e8ecf1d7618ec09991c696935d9c93182590a8a587cbb14545ad1e18ecb928df71baa3784bb382592eca0bd417997691bd604a416a826b0a8a5d245a94545809e375412c97691bd604a417980e52e7a063c2a2814f200e370c032832f16912d4e6fa8dd501ca09646fd84ad093a2d4c14a919b10ce20b445096e701792d4eb9e9711057a57cc5a9568faece5a3c931576da4ae3c02931c04f2e4a3b6c781826d024e021440c886b24c6495ab47d76704b25d9417a82f32ed25dac75e8ecf1d7604cc0428819224221ac45b925708ce0a54b478ee6aed711349d556c7a2425b1abb4c2872a5d5d9e01c803d1bc15d9601b818aa3e70fccb04418b831624d420a905f2ae9062e957844d009e5d8c6fd8dd51bea159424e863b07e647cc0c58dc2aec71134bb193aba44e4eaabb1c63b255e013c76f8ebd1db209b41f9960903163a027dbc13305aa3edc04248df91fa58a207cc49d02c6565c26e811711ba237c41b88a12dce03e2ae2c11f2b89470e1228255009e55dc17e830923855d8689480f6aebf096401f804f00d646b485580d11f5a5d7614082beaeb703447d682beaeb300fc0278fbb278a430485782ad037201aababc28505715d5646a9198a1ff054c2bf819a99b7013c99390ff014532d666d8cd9061532ce26b86ad22d52fa65f48cb30c1a32d2a98c3fb084e10c433a95310ce55d36020969c9bdb09ac6f6569f8af6117a66fc1e504d24d7cba982b12d3e337cba6893caea709a4b9882bf19be5d3447c54f38f0655b4a7986fd2e755d463569140ad3f5b3c3bc94892a7a5a7aba7c83711ba14daba6c26b19b9337e1358cdeae971104b988777029e4b02ba4c4150a895d1e31d9745893a4acaba1d71502b20422417c82f10a95ce6b9c90aeadc70a5492b56b1add60a0c9338419264e0a7c15196e32d615d06a248072ae7f37c408b8ddaae7b013c15180a3077a0af2b9dc6750ce2190c2e74e9782363a5a73ec12f1cf954de1d1953702a1461e2cb83e52e625b3c3bc90092a7a461a765cebf1d8a48747655725882e5c92b9cd26d04960a0cb9bc0d12e1e0afab39c17b2ce529c63638a70ae6b013c05181bf05795cce1f6858f03a5444e0ea91129a8f09b46a356e3adc6092c020969d24da5ccc20c56b184965b8c020926d053e106402d893501a25ac2b99c05b126a03449e4830a8e031e0c271844108320fdc21c86430c8a17c41a1840f0a82128428c84930d92)) (q (ReplayFast.packedGroup 6 0x7c486082950336021c38088e516da3f24209863b04da495c4358865103224248b48f3b10fa5b4c7a297511e792db647290c105460a7c85785cd1e82035c20993b92aea4dd4195953891cb3cfca838f648e03114c0f890c1052a021c3808ee10bb209b48f986ad04aa3b9c8b4887d1db91c068609767052a1c02442d0f11eae09548b447b19ebe495cb78921c8e0309b4b8d41f196de37845b7888503e215069938df483e32dbc6ea82a3053e0a540438b6f110a37f46fb86af089a07c4134819b009e50f403c87b10326063c957809d127a37d46ff8cdf1b8618ec135857701ca380c0898deb0e322db42ea840d081e2394380854100d612446fc832b091632825b6c691236223b448548e5881a103c38080650a8205445a647b185462dbc6fb80871bfa07c40cd943d11ca035c6ff8dfb04d615dc0728deb2e62380c2cd87b10e321e4c65e8ff516d923965b78df5110b4304043819b03e22dbc151829f052a37dc6fe86af0bb2114c4428ddd0c761a4448588a111da48748d88dd90e32064c6ef893d2ea5221614a8df71bfa1abc2ec84530c7615dca4786908f2b565c244c83f11c90ece072863b0bb2114c2b0921d093a227c45288a3106e219448788c90e8e099c34886970996131c1d986070f2a1c5c244888507ea22425b7c1f10336021c99c8b6f1e06113478486af1d7a3c2c780907701ae44845a99731116e5a7c7874b6fa67207c40cd804f268a3fcc22983fd010e50f414a82a31d8e1764357972f1d923aec31d8b6f0d22064c487893d117a5cc42338ecca68b3c0c99cc26d03e13b1e9d58ec6a0c341dc2b29060a38f248408d842326891bb635786ed24393b2eb63808090a7021412ac63b10322044435889d04a9149e31d94ad233507c6043976703e23c246f093391e0507c6bb38087009e3b2c2268527264e471c6fe8dd52dc61abc0eb8867256e214c46385d5081e12642bb80e5099617f430281f0a38f4c9c14a9767238e4ce635795448a4f3b2c22680870a4e37f46fa86af0bb2430495bc2952dc6219431d92b68a4f3b2c043804f1fe60a548e385271db25db47e790768a4f1abc29351f38c76509492b4ecbaece37dc76d81271d964c9c14a97189d97021c0cd8f4d1d9643028c9c60903dd3b2e7a58f390bb2114c6fb804f052a0a8c31d925710ce21ac43288a1103224248b486911e8e1ab47a89211093a3d240c9818f127a5d2a12ac25504c12dbe7628ecb0ddb2284af24527889a55ac000891f2596458212ac00b22c1066e0cd81bb84de09d46f0419baece193404385cd009e066c12a80d7255e149c0dd90c1215e0a548a2935301a22dba0cdd767010e066c0dd844d0d56464c9938295238e47cc31985b72c5223ec43186eca38f37f4784971d1dc1464e0cd91932181149e355844d2ece471c29396290b6e47ceab58de08a4f1aac22688fb120a41bc44e90c5117a47cc9c08ed907e64dc4ab185d90a4e0ffa8f9cdfb20ee3b7a8e3cdfd1dc251847ae5193810e06ecbb3864d0b9a50f414a829f26a617d420c86ab23e6471c0938ee10b6e32220cdc087287a4304857829f0336104ca1193b92aea17c406a86d70952150423a419b810e430414a93532ece19342e6819b16dd2e6e6fe8f3f1dc23da47ae8453024e4d525b7d43d21820a7c2fa90af02b60a545b78b9b26de43c48c44b6f8b6e1a9c65f8b6f0bb2039476c4b9b9bfa3b848c9812710fa2f048e3419ba15e417c19580d1010e430414a9353287a0a7c2fa815b054619342e68b9b2672066a9a9d7670c663c246f08ebd1e021a9c09384530bb24d1604293530d214ce68789263231337f47aa93391d492e6e0439189215e50f4860829f0bea5d9c9b78b9b1e12378475e8f071e02049c93bc49d010a5a149084b9ba0be0cac18f815b0c9a17345cd919324c716dc3538bef197e181466151938c66464a8e3c633238e47ca8e8d5cf10312e6e43e814517822e6c8f981271dc2474476c51f39bfa37d49c994dea3a316dca6f4bc18d4e1aa47b44b9b97822dfc0f58b9aa3273cfc7708f5d1eaa0fcc2299744a31342bc82f83230c9a46224fdc9ef03d627ea88ac6d30f0d411e2db972083773d2c6fb8edb1e06061e2db81272e41021e0278259030e00fc035942f010d062e7e2829f2181021e12c8187009e00fc035808704d25cdc855408784b2013c0c3803f00d60384b0f935f03163c2c7a08ee3007a5c4431d81d7052a0984433882d114206ec44d8f2d050a4d640438f570222445244dc03d0252226a0ddc009015247eca1d418b84b2061c027803f00d6062c14290ab2a5e417a0c5c259009e061c01f806b2c3e0c44a1e80792892062c0dd8193031e4abc86082f306460cac14a8259007e587c8238153244a109c65689d92c5216bc31385f70dae16ac8c95047852a110c2718cad13b258a42d786272d2617da656c6ab089a22dc484845f08ce44cc2a985770f221ff47734b8daa92117a0ddc04f007e0c4412c961f00d651240c580e1036206ec355844d0c6609647838edf0aee117c45b88652d925c420ddc6ab0c66096401f961f0376501c221808902222e3476c8e9d27224e0a5c6c3f3270622dc45a882b113a49dc8fd8e891d2a0004004889b85aa02f20ddc59503763b6479190871e7506ee2ae849d195906c606a84ac831718cc76d8f031e723c941f984530252) (q (ReplayFast.packedGroup 6 0x16c6ad90c101ae05eeb34972481af0a546a2870d0d9a1b043888d770b9e035c673935f1f7635f4156926281af1764229826d2882495c35386ad10ce35f46c488a12e1648746b74087a87a021c6c08087032605ec293804f287a3c347a18e01264e035c9af803f25460a5414f806b1ed6587c1378fc52b523d9c772886b10c61ad42db8577117a23ecb274527a87a3d0c7a78e0101ae00fca1f417b8326021c3b19217287a3c347a18f61126a056c0bd826d0a4d1d8e3b18193010e013ca1e8f0d1e863b9449a932702b60a5483b826d10322044890886b1f8622dc8cd842323ca3aa40c794cd1ec11d8e0c98087287a3c347a18f4f00764c9c2098295053e3f24aba826d1ed656a443182a31f8a2044b4a8ee4832b09bc0ca47018f2a1d1a33ec4dd23be47922a0d077224222dc9d641958c6e16dc35a93d8832750f40438f0d07e61504700935f007e3dac0ca8f4f0892064c772921721aa5024a268f611eb23cbcae28ea8832b50f40eb935f1ed609bc01f803d009e43047dd8311052a0a147b395a91e5e16dc43382d52a59064ea1e81d726be3dac137803f07e6013c224867d1ec2064c0c781952182027449e8ea9052a056c03580a902264a74ad480e109ae219c7ac882d26b2226c797467d889218dc1f995951d52501c7ac84d1231a0a548604541a87a021c78690af02b609b42a08ee5242e4d1c2938f608a83049ca1e90c104da42bc0ad8295007a021440c881110d6236c8cd842312423aa49b794e91ec1149e8a98ea884ab04d48b481f1aeaa205a043c04f00f2021c6a081f11aae0fdc9939083052a00dc01f8ce304da149a0f8c2c9009e01e46a081f11abe0954671935f007e35e484190850d56022c1428d4b05aa287a12acd5f009e09546b692ed1a6a430483b82952e3d09561f9804f0a82348c12a8d670cfa4d2469a467d87e641dc93a881084ab0b2c12a957b1a69150601e863b04da582212ac45320c107c66a082fb0db250f41fe85f70d920bf402790c103e2338c9af803f2eb23eec6bc85d106220ab46b9806b2d66498a0f8d0c1215e056c14a83fd0daa0be436d82fd287a09b492b886910d6238440c91691ace21f46c387ad095607c46b6857f25a907c622987930abe127429c419b824206020c5c4dd02c6045422b925b00fe0044408912111b6557445b85370cfe4e020c0c03b26f503fe229956a810f013c0cd9577010e00fc07f818b00d503fe0279577238624f2043c04f033655dc90b80ff218242bc9a38295053e056c0c08fc5127a01cc20980871e7a3c046fa8e9d03ae09b426e91e50c7644a4130408788a60fcc0cd9347242e021c0f88dfd1bf623946e141f188a60fcc0cd80ff21820a54bb39347242e07c431d82551e0e214c744425584da09540429169219a046c75041f183365d9c043867d1e1103fe38081f1033603fc78186af1bc23c0c90b8f011e0e24d49c1815b02f622dc7448837242903fe0f8819b0e021d8c48b8541009e55dc14a829f1f8a1abc90b8dfb1bea18ec49a938302b605ec45b88bd1b8620dc48780a909ba03fc8d39141065e37e4701962f1bd5245e027819b242e245c99380a302b605ec79e8e9d04da454a48bc6af052a00f40cd9217122e24d479e863b04da4d1c8294917852a485c0bd826d007a3ff48754763807a013c90b8df70c76075c1368763010a20644358261052a4c9c75680a28ec704cc08d8f250ec63a7a380c9170e0207c40cd92170dda3c1a48bc7011e05239631d885389ba22ac90e47b18c6616dc32e88fb11fe41bc44e88ed117a484430784b708bd1c06043819b07fa10640f89217009e1c0442987b10145214e2ec83fd009e55dca1e829f1f8a17d403982ad04da305a3d8c04f033655dc0c0893d169201ca380cdfb0dda37da33ed2171eba18ec13696091d4a1d8ca398f2b2ce23d520f8c08703e237f40438f090336485c9a38f5d1e7e3a9449a826d02b6454a0f8c08703e23c221d9c3ff0cfa4e0a0f8c3f3009e066c90b80872ece37f47ae863b04da58249a48ea48337021c027943d03364d7c01f83b303e243048578fbb27a20a7c1568f011e16173478485f500d617643538bf320be0cac65f860b199107c61d9819b26be3c2c3d886a70766066c01f8087009e3c0c0f88cdb1d7a113414a857701ca117c45e88b9121e231cafb85d5081e126426585fd0e011ec61d980871e110ece0cd803f26be021c027943d076643048578fbb278a4f4421f8295053e0a8c156815b04d20a1423985cd0bea01ac82f80d1065643fc946940710a6498c3d88f4090a73cfc7708f5d1eaa0fcc22997468767214c043819b076600fc9af804f0b9a07c466d8f4d126a035c14a844d0d5e01ac82f831f06460cac15f8269050a47cc796891705aa313a429c08703360ecc2db86a70e034d7c2e68b3487674d7c7b28f4b089a18cc355803f1dc2336c0eb826f052a15dc5c6826083e300fc027841927c5066e043819b03e2430414a82a30e0233846728de11bfa37546ff81d71f92104c6fa885304d637ac1d98b6d1bf5214e7e484131bea176422990c12dc64adc43386ad1142380c90e970b1bf51c060f8976721820a8c14a819b010e50f43808f091d7a3c2c21e94d11f92104c780885304d22d4c4728b6d83264abc49e976891cb154c75e8f07230e1274a7992731d11214e09388528e03) (ReplayFast.packedGroup 6 0x380c3c98dfa8b4b02a4197880510ce548a293c26b0a4d14e61e782be8a4f0cbca914309acce3d8a151d27912090a7e18c8238830b04dc0bdc75f0a1903fe2d2864a8147122c554405b8df60b9a026d43d009a361402d80fe810f1ad4a23405b82f6016c051804d010e499c125926d287a3d0c7728935082a417c7b383230d6a15dca18975d1c0105ee02d804d010e50f47a1951d1e9d016e051805b01ff028c0268087287a5ce47b540a3809a50f46c0829e80b7016c224845d07fa01340439267287a3b949d586391c01016e026808724da0384a1e8ee51e9e43049f082951c0200e413a812728e22064408881510d62274416929f0016003c8fd80bf1ec2122c8788f58809b028c02d8d5b009a03fc22e81850146016c043824b0082013cab4956f1af903fe0518d631afa18ec07f404d82f61aac22e845307e6021c9368185009e485c051805b0e06092c02081e519aa35bcab4855d270622dc45a88b9254a231c026417b8c660fcc0c29217014635bc6b190c102f64d1c14a8d771a4e176435394d2830b028c17b8309010e03ac93640ff8146016c6ad845307e61c343888713010e092c860817b052a35dc2ec8be9093a35bc9b7970b2da6349c6c48cb31ad5028e043824b008249b405180e7030a0a7cb4e82831aae35e4043926d0146485c073818503620a7c7418d6d01fe12743558a6c853f021c93680e7009e13cc8a240ff810e092c0208d5f02f61d8a051c0ff08ba028c043926704960104936804f0a720a8c6ea828f235a24641408ee30222110c35590c1013a4a8c76e829f01a25d7c1858ee108320c7c849848b28be027cab18ecf0b5e22dc13994c6854703fc22e80a3010e092c93682a30bba149c14791ad05023d04bad89348a4f149c04345dd87fa021c07f845d24ce177431cd75f083117761518087014603fc22e8527ad6237fa151c0870082092c0518539054603fc936804f0a4e46b4140975b0139149e326808724ce092c020926d1bea24d4993841520be0a546fe831f0aee558c45b852704d209cca2f8dea8a735a741408ce28547028c15183f301fe1aac22680a3010e092c020926d03ca5d7c6728ce10aee117c45b88b511725774463804d1bf64abc8608323063e0a545fb8526809b22742fc83f307fa0384292849d0c7213648fd81b107fe131c02685dd091a22c4430823b17d503fe051808701fe3b6c9f08dd481ff028c07f80870a725ac47a64539810e4f84b9c8dfe81ff18cc32680a3010e013c07f85390d1a1a9c4298df71e7246b448c82810886517c0a9818f0f2a3d22429d51d27c237d23cac08701fe19346fb8f3912320a04221945f1e8e3c9413990868d1b021c79f951d1e9514e605180ff0547114c1f983fd0c66021c933824b008249b420c90c1215e4f8414a905f1bfa0c8c18f85d90d4e1a448b5890912162194450921d22c237ec005936f253e099c6e1826904e60cb426b820f013e37ac1cd8df903be2ffa07fc0870082013c188975f1bed028e07f80a308ba021c125804124da0a8c76c8935264e417c14a96b106460c7c1958ee304ea32b4293c9d910ca58a4889929e85475dac05140ff8146021c125804101fe5a7474182831af21aac4bc40ff8146117404380ff2ed65ac477140ff8146021c02786ab01fe0a8c76f818f255e09d48608e81052a046c01c961522865a1c76742a3acfa028a07fc0a30d5609d49c188b5113a47ec00080fe8147028c03e8087049601049368539218242bca8e817b052a0a7c15180d11aae3b6479f830b2e720c7c87a81270a4e3d0229cc0870496010493692671e723b6c49a9327082a417c14a96b11e960c7c01c81271e9a149e89886a704ea450c40c85af10d6570410a43d1902a20b4b2e42ed87a20bb2051c0a308a60ff4043824b0082149c2fc85d90a724304857829502b61d8c34697391dbe3b8c01c936f04ea1a9c8e38e808ec75a7414195b68d1b021c93690af01a2430414a804f04964514b9c83230d1a3d7c5fb88848d1b176422986330d4e1a44484912104ea51c229cd4ab010d149e03e80870a4e4304857817b052a0a7c0ad8d731eba3b84934936f0c765ce47528039024e3d9413a91892c2a21f47958bc12cda16bc8384527810e013c6af8f4b1e92063c95790c11d3e5bac14a80391e9a09d4b0a8f2501af09fc9e440a38a4a0ff4043926d0362028c1fe943d0bf2430414f85f5010e49b485780d10bb2092c020804f00f212745359083228a0cac5f440a38a4a114c1f983fd00fa021c933849d0146106477090c1215e18ec14a815b25665ce47aa80391eca21f45cd40a3810e010402783111db6028c13a96eb1e99028e2b0863b009e035c051815b28e218ec24e845310322044435889d11b647ec1ff853900161a3413040d7852a00e40938085103256b44084087a87a021c06b8d8483275b1ca0840d7810e016c6ad83f301ae358c0c992171ade149c673935f007e4354a04944d1afa35ac6a78d27023e4f6a293c0870326351401d92171ade016c6ad83f30c7609b4b0482551a4e51cc6b54193810e035c6b1805b1ab6114c6a282f7009e34dc0c98ce726be00fc6be86ab04de430404e829523e617646bb825920be01aa0c9c0871a8a013c01d81931ade063c8608d27052a045413697188327021c06b8d6300b6356c2298d45007650549d440d7810e))))) (q (q (q (ReplayFast.packedGroup 6 0x42221ccc04f0c9a03f436a86c905960b241f1839904fe052c3c2839a997b343407e8d2d1b3222dc6918cbd1a26359ca678d6c9b33013c1678d8f1a4534b602780fd1a5a113c078881f116e4e842a98d990132366e14a96749b331b6c17e815b02e635b43cf918b0a9e17942554d2d9a5a365e45b9121009e365613a8ff89b1f448422782752276020c003811125f103c6890913b000e03c2696c04f2cb635ca694c04f01fa09ec01d8d8f1b2a1adc3558d0d089e020440c8811224221ac45b8d991b4e368c31b81d72b52099414a8d9b1b2e32f48928d291a59366e07e94cf1b36344c3cf8d2d0d42048c8b2843302b6423a25fc0c5097e02f26ccc04f04f600ec040881910d6079403e864d01fa56a414a82592c71365601d804f04f658d46864d8f809e337e35a803b04f63ef420e956a809f35e407e804f19c6363c16592230512051c09d8ae719be352a6c7d223051e051c6a0826b1a95013e6bc804f04da420c6a0404f9af200e40278d0d2c6a3fe48418d41103221ac40886d90d9247dc6c086412402355c5ad8d730b9e1ae46c78d8723b6359a027c0fd009e485c9a48d6d1a46454c0ad90ae9b1f03f401d8081224222dca678d6d1a26348c40c886b23ee4e846c0856f0c82361cb67879f1a965b443504d1389de0b2c1678d129aa70a0c12685c5013d35463c195fe9a8f4b8c9494d2f828e4f9265ec13f197934ae3208441262934a61978d5287330b2c16483e304fe0e6268bc2cb05920a1468b495d827648924acd2cf258d25564ac8955068e257256fc6010c1a2b7a68fc2ab0569345e1f183989a2b0a1c9a84d1382fe043a680c8b7116a448440e8fee99fb4c74000963499d300fca764cdf865e348a580cfbf2b512bde57b8b0106a62c32212c353267903f60268d3501fa1092565c07719d11096686844f084a2b2c0af81152a1e32d645b933f11692b2e65a84252d4e2b2c0418111210d32d6212826904ea34f46a34acb9a5e4c4c68e8d3d04fe09a48548d1e884b10946718077159600fc7418cb50096355a65ac077007e3a0c40e844f05960b3c04a923502b632d46948cdf1b1932d6227881d012a056c91a83f3196a348a67cc2811a7932d616582cf021e133c27788030c6e3672565c8b51596338c03b84250daa1b2401f8e83196a421c08881410f1a359c67c93071b1d33e62b888cf108e0b248298d4b035e1d7c0bd80b915fd33660eb8545807a151265ad4bf1a552b2e67184251bb2348a212c44f15961094675864f99b222d4a5f442582be113c65a81130152359c2b884d7234a4f7c006883b1f8622ec21288cf0c9e513a674c03f1d053376468844f0ae2046426b944f1152193e327850899af22d4a874cb59b3201dc22780a9234a012c01f8e831b1d2b2e17c82fd01da065c6719359088601dc0af82cb007e2b2c48c8e83065e34fc6a881d7126700f48d143a18226537207ecd35009a0be417e82cb05924d7c49980ed032e03f466b844f02be32d42208cdd050e1e0c1d0839b02220f3c1f28cfd0af606cc423881d19d1337666e832f19f132d60af80ed19d604640a88ab081fb03f465a81152106341401d826d00fe206440b9121116e21ac41d857708c21134b6d8d17065e1904ab38d0899f30b2c5654cb5822a0be417e80ed032e32d41348cf1ad4e020a65ac15f089e045483b8811103a3f0c04c8095001203dc12d8ac881fb03f42278cb52d81336640e8fc31ef932d60008003234a359a07ecd130ae2344c07680a920ee054440888171f86235407e95811a121d3c143955492674d7c69a804d196a424c66c9077224222dc4998d2b297e3402499d077102e2354093815b05960b3c843810f02b213bc1438cf11a26345467c893299e3133c093816b1b2a15c467c850899b3056c16582cf19ae33640b5810f09de33c2849d09319c533e63a7957c99d31b64364809925560a6c6748cf91a7a2d6cb615093824e4302843c2f905fa0b2c167810725763b0a65ac04d1a6a4d7c65a8cbd028a421c84950c1a0ee205c42594dca12734346718d811a96113c01c829b0c7609c44985087859e0b2c274810f02b601ec7fe8d0d19c6355c8309076996b0bec17c82ef05fa32d483a8d00a1070a0c69e5075ad4e41da830d2bd1021414e16582cf02b6057c0b58d2319be35b269ec24b2e99346e0888135023634f465e8d1a9ffb11049234ecd8ebe2cba764d2a5113d3b1e1538ebb8c821a7a756c03927793a0e16682cf07ee46526ecc1431979353e24593a499bf13bc08748838e6a224c441833101da054266dc9d92029335605491a4997b13a47614cb39f8603f2656c2712ce13286220920d0efa19c2627c5c323e91e663958798982f00349b84bff822a3a525fbc4a50942178c2f48bf682f704c40bd4bf791f2160460986dd0f3a5aa25f5c5d50c0a532c20745a98b5217c25f4c12b1bf12f068f78108973741bc45e945a8f631abc2ec845304f61ec25c6cfeb0a192dbe3ad83d30fc12db601d930896cf170c9c74b4996ce507c2e98212955309ecb054a6b822a3a8249ad3672a9d16960eb85a492430c7c83a491792260ada485c57127ed23f613f969a91cb1104b0848b19fb223f4b3348858eee19c2429c0a923a91e560b1874709ba5d3a0c5c56503151d8e2b4934322d11c0e196810e8d1b0cb40ad922c8c7315ec35884688bbb) (ReplayFast.packedGroup 6 0x1c6468c8c78981f3d7c7ae86b31ec523ae2c89469092231dc607848b1eaa1c6464941f58cfa161c2a9843d087610fc0fa8dff1eae44447af41f5887619f42c381f51ea610fc6fc846b085201d40268259292e071c0e08e59168e09a4282c109243e3a820fac72d0cfa161c2c8855303ea10fc215848b0a0a04d42ee8f630eae143446c90c511d645a22eec27504a914167018dfb0eae1344228849d0a0a233c44e88db2a1214cc0ad87910bba42bc700916b22da1a72396c67d08d6161c2c881f5087a10ec21f8df51e763d0479e872d04aa23ae13494968e5b3d14a348f3f0e321acc649467d83ea23ac21d843d08ea105c396867d1aae356c79d8f3f085212442458c6d1e460f8c6378c9f0aaa15ac79e8f452c624ca449e961b0b9a3c042db8ca298df0f8c01c81351aae356c35986a71e8a3d0c15082a51f8a44c48c281d31022056c09e8fc3234e3a72636c135091609f43af825522d23cf440c881720de2354286850b0ad6108c26b8f450cbe3a7435391731e8523ae026867d0e5a10ec6368e5911d620448b4826904f609f47208c6f1c9d325609c818091d710ec6368475082e19f421f88ea982b1c6465348eb852a39744758c151cc2218c72c8d111a1a0a841528fc50c6e56a4a618e411cb6456c125913d2c36074c0e8817f02ad31b614a8c990cfa1cb421d881118da00e464a8f2704fa514264acff904d209ec7828c6f87c64fea636c8110cfa459c3964c67a0924e8a33ec43b087a3d5c0fa8f410e5a319c72f9217268e42bc7af8ea702b61554228849d0cf9319e7ab829521323f32396c43b087e1cb46fc4c6589561b5c2f9472d88ea105c0fa843d087610fc6fa804d1bfa37fc6d5872d052a30a4700804119c6339c125961b1bd61d7c15082a51f8a01ac31b8273227a07440ad9387103e20844ec88a10cc23b5c32f4c29a872457460a472d99c637f46738dff052a17346f085b718524e1c0ad872d01ce03a424883512d32328c3538e0098530a54580472d9bfa07448c283e91c061cb460dc7190ad61acc65b4c1988524e1c98193a2982b1a9c2ec863308a61a42608c1731721303e2458f5a979b57241094b599bc24e4c6394b57a72637825a7c6f7206217425a3c01b004601ba479c3c701a50076012801d00dd125e09a904686a3122c6fc41f5882611d40fa9423045a1c442098055081610f421d85910b0e0d4424b81c91851125ea11841300aa102c2c88587092e10fc21d843d0e2208b40fa835100da010403982590b9a51a45a78b4716b22d5c24888f296af12443038c7309822d5a5acc4911926322c63c86551a312d3e5a78c9719261f1c6324b4f969e1f0c3ec8c94969f319c3df8c62968f3c24713827b1f3123ce63b84c116b10d4613480e9038e23ccab98fa107920f0436386d30e521e141cf82e306a23cc40fbc1f7168d0f6e5e68c1483ef07dc6368bcd1b3907de3df87c70f7231ba0fac41300aa102c21e843b084e10b41ed8fcb0082437c036806f210a039c83c83bb07920f0423a8591038e161ca34906d1f4207d401a86c70da607dc3c283a306a2306c7988c11181d0f6e1ed8413169e3062614c1c3185130661568072982b1f4c6694bcd8fb21f0c3e78cd0969f0f6ca11822d0e22104c02a840b087a10ec21f80e9179a11d42c8858711e655cc7d083c10d8e1b4c17287852c910f6e1ed843b0922104c81d807308ea164412c9469169d125e34d8496969f306460a84c1169d45de17e86db095140ee2098bcd838e11d21edd423045a1c442098055081640ec5e6815b07b630a4b209572985301cc15881cc87b710ec21e82f107760f241e083db05be073c0e683510b22161c7d08f310f161b1c3948c0f183630463df87c71821303e6078c290f7a30aa81dc42920760f1c1e0810aa07710a47619405284608b4388841329e10f6e17883db078240ea5e6c04d2846175420980550816525c8bb82a508ea161ca578bcca2ef08b415585f106020eec1e386d72dfa12a28b5cdf5009636aa8a2c44512b944962b09442a22704ac9204fc182e6469c7e092aa83e34cdc09a81f0a22313449b95103aaca04bc94188d90002431497d50ff82363ab287ad5ed08c1413601c91e5209a5832875d1fb236653a2860c8a1276542a62ae846121274b2c8aa508f8eee484a659ccb3119d4226000812b001243da843c4ef00f64eea829d53d0cdd3df641b881d1ef93fbe40f889f116e3fba825c35303393fbeb4b937e9f6320fc4594dd982fe4d3a6e0c779263516ae22092d2845308a42d585f29793057c9554b9f8106206440b906f11aa2e4e8bb86609723116424e91b5274523ce0e583232965167e384859f11e50d765e48bc70f822ee21a8c35d06a22e7c5c8834917252e7e1ad834f173d369e6f7811f1b81368e7c08b27165a12cc58d4d9d8f6e2c326ccd111166116b632185ac9b2f1adc7984d8f89c646a482590b69a6334c47d88dda9a6304ac0938e129a5b010492780708a7b14f421c4d2988821ddc98d4d1989163d5a684c48301b202ca436c6f30e5120fe41f886d2205341607e8d5e99fb00ecb1a4cbd877e0ee43a643999a1a0e6465e804f0d56360265ec04f04ea113c167937f19fa22dc14d8d8f01e234c21cccd29197a0e64682804f0d6e361a682cd9726fd0e6602786371a32341435b83991a121d64099804f04ea)) (q (ReplayFast.packedGroup 6 0x1bd452c8bc70c5a3eb48d6820903962f2a104d06b0d821bd4164862d178e29645f683dd2b662d1c16491bd24ea296483586c10df61bd45e3862d17da06fc1ee95f32b663eb48d6810717de08241578b7f170908260ee82b9041200d47aa89b1176e295a5f7d06b0d821bd452c8bc70c5a2fb41ee80532be52fb67d691ad179734c455c4bc794b249d43168fad124246b40e5804d04962d1c5f6878f177a2ae2316c24d0c5e18b41058bc599220ae25e1cf2d1b2e3c925decbbd2e7e37225decbbd1d3204b47424bbd8242045476a4ba7974e44747964ba78eb61d647ab435d86ba2e9c3e887b9177d2e9e5e587d7177913f65d28ba909fa2e9a5c0ce851bb63b541978b80970b3cac6fe91f5170309c45c24b7f9d4a3d540928f2a94b317e4a438a5896fb2e045e18b7d0c022dfa5e1c60d17852e065c08bc70c062f125f6c3bd17dd2cee38783bf2be52b7e18f82e30d820b248f388f903ba49ba52ccadf28922fb415c8a5904164e6c6474adf991e2fb46488adf0c1a181459d4adf95be2b82648c3bb0e2208b4af94bef97de065a647ca5920d61bfc59b4a5994b22fb61259448921b24346488607191d2f8e2d78bed17c5296652c92be990f372c08b8ddc94eb09cc6f54a5994b216bc93a83dd037e071453a84270852042c6438cc090f304cc08e8878990f512418f81fb04122f7c38895f3045e321c01a4cc18b5e3304a244f83863e0b2417186c119163f12660c3dd063e0b8c36095f319170774a4d4c8785c61b1c0594a75a89216bc5ef83dd0e2257cc11682b90506082411781bf03ba4dd40e291ad07da072c52c85f9063e11cc93982e31226248436386c30d8a1eb42f7917d080e02cc9a68c8714ea2dcc7b1835d0d5a1ae47c14c878bf23cc47968f251e523e1c2b1911d197129d609981371bf129662d79449237a0c7c0108019005601dc2168435263e321c10982af17be1c4417189130d86148489181cb07ba0fb42398a592be649cc3d68a751e6204cc70c4c879392182c4cd4bf59916321c3008c8897df5c140834bed8c16181c4f34be393d22a543048a8497bf2fb45fa8cc317de33025dbc5030a02296a5bbcbe30bfe323a5bacb7516ee180c6434b7797be2dd62fd860917c126ee4dd89b70966272a5b9cb7316ea2ed42988bbe96eb14b42958bb696e72dd45b9852916ed49d618f83b905c61b0c19e52738462413c2f695688957101c255526f863e0b8c37f949aa09b13748264b9182d6156c2688b90a4db00ec831526982d613442278571103e22dc46e80992a06513a46fc8df2989499e0b5924329d64492348c90f05361a4287fd2f121fd499640e8803012a133c9b651b58096458435791b49f8f3f1c91a5263886646a268cc04b08aa3462930c7251fe21bbc3374cdd889e057c8d280950022207c40e88b519b9496e2248d9d24023cc445a86b9123d494e7928f2b0d6a37ac0268e4f26fe493e45b8d95a24236523a1c7430f553f9e03c8fe6a43b15c496492daa42b0c94b4852138a2a0e3c3c54925a5162492908c5b71ea9483641b88652d0144a6197955703ae44a499e51fd8c764a1a07cc45101f147ee14d8c28a1d7158426e816308a256bc87588dd0012577a8fac32f1d4947ae77e832f1d1139fe73f8ee098d718248ed45a789ae46320f1c5a703c5312e625834718d5317e36b86d109e92e4e46889d917252fce1978e8096e30cbc62f4b6996e22d8c2598b6897e34cb415e4bef8c062fc25f6cbed23d62fbc2fe8bf2a3d7182c3028cbe97db1834300860717d939fe8f28ee29c7339fc71c51e58b6e3af28efc67b1f4d0f0680383c12d99476e0f58f08920b20fc482464f889e193a8e3c183031256ca8e1c6a10d3a08b42f94ff988b204bc7fc51b7a6e24b5a8dad2cb26fd46ce8fe9198a36323ec431917ea34f1abca1c92cb08d1465649b843324012e560b5912496a31be48064b4b969602dc5a84b4b969602e45ca518b81ca48da8c4c04b144d30c623f847d021922663e9834d07aa2264a5847358e6a1d849be833086af0da41ab8c30a0830f548209294986f0d241b1835b186d461e025916da99a4b8c91a5167a46a4b8c9c0508f8882423a8aec0392c193e1e35b8f868487090cacc4efb8ae23bea7ccc5831f3102862e080a09a2f051c68b4d1b88764f5231ec12d1a350fd631e83f4a2230624afd510185064f4a87ac319236d036606c92649a7703f469d4d93809e364a857c07b24c124beb1b892e911704a444550a9ab7a4fa284cc01b24dd41e62199290a0db1d0c21c5049887e31ba81dc0e5099940c62b491009ff34a84a0d88112621301622588b518093f2e0b984dd0aba2e427cfcfa50a9d3e66271932e9efb05fc09d84ef24a64cca76bc55d1e513676025879f1a331a8434e82950baa47aa669c44f215133462ae90f49933116440e8803001a48d264bc6ab2bed324e2c28f2898f3048c22d815f22ca204497d800100064692627d12129c916f645b8f7d116916b62de8c4e8143077c2f585ac80af455c02b82a701423e7a637c41708e131b634e8a472231303e03f88eb903221ac8fb472d84ea589a33ed439114e209c949446b882e588a0fac67d08d616440fa94690e5a161c21e843b087e01344758c0f18de12446364c6f9eaa37f42ee8f6498db127422883f318da398c7b68f5b274613447644c6d8d66) (q (ReplayFast.packedGroup 6 0x326e1dc87f306f60fba628c7e5263106fe0df905e8e4f0c9439347f5864a1fd44364c2d87de45441dc810a973f0f1cad54b338dd60d7c16c4acd8de6539a37ac3872a690cee37a91ec8203040419d49178dea0c841724867819e01823f6c743208a19d23c6c91722011b6e13595228db300fc344c2592c3d0ece24e8423083a15741d988e10a6619fc344938325960ffa1d9c49d083a228c45d83b28d9f0fb488646c98cde0a0c2e7463d8a22123a2d1c63b08a622ca1ccc29b05f300ec1368930859b0b3433d804d05f60be436783990b4654741258d39082e449c15586d88b4718f46718399009a3434166867b05f60be43678d410b4635e421e82ab0d92105c12c968d224e1b6623a82bd0fea37ca364d1f710ce228433d8d73213a508c73e45a387320b3433d86d90d9219342e885a3193635cc84e86a7284632fc2ec8d568b471b2417782fd082e09642d1847500e637cc2c880ea8c7b0e640268d0d059a19ec36c86c905f60be41648cf926be2b2c7dd85d11a8235e42fb82850556352c16a829b185a326c20b82590c510e6616686d50d920b246828d5f009e1aac326839919c633e401f90a51b2e345c6a08d670ebe1e3416a8c50859b0b346c687ed059a34146898d231abe01346868cf9007e2b2c8528d971a2e355c5668d66859b34d432687ed0db21b5436486db21e2359c24782cd19c633e486490490ba21e146c38c9b09161d5c65242cd9a6a1fb432686d90d920bbc13a82cd0ba235045998d1d03ae104c64d8d730e563f7c9ba42cd9a6a09d43f690f11ace0b341648d3d0496010469c821504fe105c74385af1a9611d431e875f0aa62e7a599c7ed1a6a193436c86c905f60bbc2e88d1d193635cc39585f3166534d63f68d81009a34340278d791abe4d7c84195190c8243c47e48ce31a8234d46b3841300764bec6ab8d6da402204268ec6c905de105c12c84750c5e16143944acd8096049468e47ed959a1fb46b68d8d99c60e6602683989adb01349af803f1596345c8528d931abe34346b68d571ace352c22783f30aae134409b875f0c6e42f23f6c7ed1ada2b348bb96ef219a01346718d0d1aae359c21f895d1f82348a3f6cacd22ee5bbc36c86c905f61fb420b85f31a72173c6c086c9219a3634a688641087a19bc3398591294136366b68d671a8235e469dc26f04a91fb65668d8108e207d43f64acd81fa3b545668d911f063632566cacd1a0934e6841824b1ba12b3669c8ed505fa013417c819f1a1a355c0b5841315991fb6238842b08ea1b6436a82f90d3e1a843d787ed057a45dc12c9369207934e676a8d3b1a723e0e02a841322ee102a76acd351ada0d840268d0c9d3317648f9480ba99e1344a6a40f5815209bc0eb880b01ea201440f8867012a03cc99e4d3f909e07ba68ecd1d08920fcc513804e9a3b11241f9804f1a7e578468e4e978c0225e2743c4172c813a162ea91f29cfb50e46ab4e0d8ab6542264dcc9b1ae537ce36482ef0e51074e1cb81d29bbb1d7c85f4ddb9f7e4e721ccc3991abd374602095b69b4f013c6af4d979a0a345c6a54d3187e611548c44aff95fe0d1c582487b876a032443d40f590ca075c952801501ea4cf2660c56f0ae63b6a648c69f0f59323e28e86ff09260fe4272847f0a3e10b40fe4bb597562ed42598bba990f37fc0938ee2990b105c2e74c7bae761732638c4170b992fd65fa8bbd023236fc1378dca97eb09b473e4a6b94d637e25f6c3bf0f5d2fa65e38be91ba908361068bed1b8a044c6eb4bef8e8a3f9253ecdc3023e37e227ec12b14f90d761ae84fc80c30c7c03080ea97db04ac81a406187c601825e3c135024e3b724dec03913792f1613a96bc96e7092c5b94bbda93a37425c2c1271dc12dfe22c91be96e70104882806e94d729ac76e4adf823e046c70c4677841219dc2a649bd826a4cdc91080c6937712f44bd4971938225c401a49b997561b8c5dd490d8d0e4cc2280c90d17e913fe5e38f2c8957157483f435d86ba13fc2818c8486bb31c42808c7a85c70d741718edd022e3a821aecf271d2a046476742e382620494740422b826e3c92104c4290a9907ee1389614820f0eec11595f2816702cc4e4405f80be575a059c9b3097a26f2030c35d063e0b8c36380b30dfe1bd4360820915be512408391bd059201a4032806101d60f747c18fc5055e07ec80784ab137600d44d989c9096626e256fc35d038a054c0a7944914b3110c48c435d863e0d74075492191623b847a58f5d230e3cfa458c04d1cb90d7618f82e30dea1b0c3638913020e49d40e583dd037e07141f693330f5e3e845b9835d1ec5041e52c9275063e0b2408888b1170a24845bf944905c62b7c5e28d310d821bfc1ee95b3020d2dfe0888b7e924304445bf8b8514b22ef40e58111124221e25e5c12d02423a025e2c31f1242072c0754107820e47bca244b85978a0c7caf18b84978f3a1c6434bc5849a51225c2c8b1063e2e1431386f52a3e52125c2cbc51163044495f81cb16fe248493a82af257e072c1ee81bf07da22c443cc879170a2ede09a8e96970b21e46d348b184d20444ac7810b266610a42199119289211cc5bf86a105062e145db81371e4a3cc479688b11be52ede7068e171c22386470a86b72a512e16099862c96ff46b4a24420992c208224d8c45b0c661cb2316cf27026a37aa104d44920d6) (ReplayFast.packedGroup 6 0x51240ff806a8193122c4c5409d803e4a242138919013a034c213801f011602241428f31019204040a1895b12be1bd48a8895725360d4c3c5897c8193034c975809d084e007c04582851e6246fc4a980890066009c018894d0352256c1e0895f056625e44a7821d0192255c1a9897d242651d40d38947276e0c8c82e40c9a90a5124a53897b128e25f4382831921ea032449643c1834a0d1c34341a9929a034c975809d084e007c04582851e6246fc044845d0782257c0d281a90d0f251ca2489568783109c00f808b050a3e944bf89531e6210c415983b912f21a841e088cb0d0e4a6c4be8f930ebe3e6a0d4c94d0066007c013803103520d7ca3a949f12f946fe213801f01160a14157895f028625340d289472892255c1a3835f12b60e0c4be4143884e007c044810112b60d341a3897d12ae1e2ca52814320b50276213801f004e02747f9808b0112246415791bf050a257c4ad8f31069a0d1c4be805b12ad4bae0698ee6a5af109c00f8088a5ab109c00f808b0716022285fc571217d4b4e4ab834712b54afe90088b4a14b480466b4a2792be25f41af895690f7087443d885b0471034e21380d31c0624645138f0e81a7007c01390a51ed2096403592bf01a63d42852c3f71e8a0134731804b257e3d44166801f004e17e4ab4824b1e1e289c701930b19be3dbc9698f6c944f0fdc7a2804d1cc6012c95f8f510892109c1f8801f214a4a244ae8f5b1eda289c75552d388624ddc1fd801f004e0fdcab490d9207a4b4a443c431084e0a1c44348c186322302969c69f055a54c28cfc42f0d86467a069c3f71e8a10bc1fc8031276a25a497e849d1eb63d8c6ec85830a96034c0dc894aa593051c9b252c7803e009ca3252bfa19a3d6c24590cd0922259a4ddc9bb28e949ee903927b22a929e6007800b1f86207453c52bd80aa5afa95dd3ed116a207495bc29b27114ace1b08e04a127424c9c152af80f613a47fe51158d8e445208fc4d7023e40c2242c49109094a8e09e92a182fe4cca94ec56f2d89467e22086d30ed6467a919c2cf24654a46425959aa51b10f4a41528b887a433a3d3c7a7257129e60af8a78859f0b3c05893f8a50f05e4ace52838b8a37f2910cf6303e23d6a6e9d2210252374a93fd17720521a7293cc4ed27f12d2e34c8b4b174949d617f85f3148d49be2e782830b952dde5bb8c88845f015411785f29f8f3f1c83b515f8892131ca168460a2a3416c8a8445388a6457a936c73b0dde1f943c3526982663752910d5791ba604dc6eb50038dfa400a8f6c24f008201cc00e831f041d374e6e98127025637ba6e9d5791ba52306adf823e901b203446051e781ba5c8a8dfc381020146f630381ed03394626271851e9037206c0415187a472103a4e0c0ef0761267e4cf89a503d62702440c6991baa044c6e140c981922202116c711045a0c2a8bbc69d045a1a825eecc8317ba180c6405123850a3eea886c03b273d1a0611485f307f600d233fc4d1089e15c493493670d0219fc87ec09928ce14da85fc44f0b7a11921d4c3a9043a0c4c92650a78c821a727efc6b908c93f567ab92111e09336e03d810f021210e47d283812a61323e320844126ee435c2738fe6886b10d47f34c0b889e5c4a5b3c55d24d9246e0ad81cc91e7163ca45482599b622da409cb67211d1fe637994548d333f7c7ea80d3824e046c740804d0b5a00e409990bf01a61a647538e311d561adc22785751026119234cc77b1d29034e08881330236049c74085ad059a42fc02690a70d32163cb9981cf01d2056c7538e951a4e38c4227891b0852034c99491371f8a1fe4abf839d04d209fc19688251d1221acb4447f98a3a24fc13f8c8f1915034e0e7804d11e6034cb3a83c307960e74a4387f892371474832851f01a613941e1891b07391a6608d8eab0266046c0938e810b5a42fc853803918161a62853c3e31d29302e08881330236049c74085ad217e00e42ba8c0b214e1adc7534c0ba3e209a4abf82751e591a660fb86990aea2c1c2c19495230243f459e87191d491a660268575160e160c605825916b60af415f869904d202047188d6d1d392c1e5978b2d0f9e2c1a605c575204e43f423488b7224202041348c0b22763cb287ec6b91d4942feb768e94a17b580c34750b187ce44325b3cb6725d5427613692c6a0ff10ec2c6841708dd40d620b9316a01f1c642af84ca9fbf16b4093811b219a3a027eac11b1d3d3efe36986c30e96467a7d6c5eb2ba516b608d81351d41067e17a82f1033d10d627284350b593e862b495629f0f138c2c08d8f0a3133261fe85d9283e3322443c8870ce93e0e31b826f0cb93b56213801f011539f637c848e9be71d943b890d6910f1db43bf90d6908b1cf485844df89be43ca14fc21d053d0ec61d8833102ea211444343bd877a067a6e8c4d108ae4bda1a1c3430739365e320843d24c10256227809525c652fa6c9c4ef021103d601e80f49b230a6c137927e96e7092c5b9801d2df201ca6c6c633089e09d414d8931000a00046ed929e9a2f18cc68b407180aa10540384d87a5564b8ca5b4bc587160fba5decbc5177935e6250840e9acf10f47f14d57a1fa117a69ec56920c5033e06780ea9a7318dc13991169a6b0f943fb4d1d8c82559a68bc6a71f79344e301891e9a1b02b4b834cf98c82165486e859c997f0b041d58fd51665)))) (q (q (ReplayFast.packedGroup 6 0x27bc54141ff92c60c0c06582cd08624ddc04e842707f60fdc0ff903d0be62f8c17982ff22ee278c54289ef910e4a3482e953d17da43941f741ff88624ddc213869d03fe4c6c4438fe293c702743e5860d13c6221c4f54963819602744b186b913de27ce0268e5693df0fdc04e80cb06060b344b186b91e7210c49bb8455009627bc4f9888724fd27ce21382cd07f610c49bb802d223e0fdc79c8f250ce6478c13482891e0637dc0eb803b09864b3c0c049ef813a032c4f2896387ee106452a48878862109c1fd802d223e1cec81f43038196027421883031aee221c9bb8d84910f0fdc6ad87110f9b17643568a8a81a7034c78645a184da302a069c26d19f9032e04e8431084e168406580d306070b3444340d38862109c14386750e1a1c3c6a292c701a646fc54d8a950f862912069c287084e007c1c7808f04da339a065c09d086210bc37a80cb05ee0c0c386870f1ac64ddc6c286b115362a543c987c10f8635bc5398a452142070c1f740cb8dea0b3421884270b42027406580d31e063c946fb82890ce61f3433a40d3819610c4213809d01a60a244f7866f12f227cc82e862112c527ce3588e0108620abc34f861513c927be06583f7013a034c1448df5089237ac21884270b42378416683fb005a447c3348df90ade0dbc3588e0113de0abc895869f1b561754860852293df37ac6f089ef13170b544c549ef813a40bca42899f8e7646fa4c5c09d25e228521b7c269013a2a0c1b78a4513162a543e18a9b0e763e9481789f3143d262ea4286ef143e435c3a089f286df0acca5389e703d6287a069c2cd0862109c2d083f90ce619d4811874101a60dbc4ff8a2d06920d3c52294a7143d0dbe21884270cea0fe433990230e76168400f86b11316429c30a836f011609ac6f0498b8862109c33a86730b423c343e6c26b06de18844fb40d3803e4a246f540cb8dea0b3421884270b4202741fc80d31e4a032c339867520462d4c39d89ff06de1ac430a869d1e5d032e79283f71e46112421884270b423bf401d82cd085e0fec0168027006209a40eb80cb0e9e447c2618f27010a15bc40c881710d6235486985092b023ca42118e9504ca063c1968e4f021e012c168c15b245d032e1348431084e168477e85f90cde16bc0eb803b07ee3c8c6a68d4907e20134727804b01023ee440c881110ae207440081f31f9a4aac065830f052e0a6492640d38dea0b3421884270b4202740698f0305a219d4337897d1e060fdc7808269013a1f347208449007258d43e890628f9b44ac82e94850c42285c52b835f14690b4621884270b420fec016874f223e3c1409c8b5305a20db60268e4085a315bc21884270b420fdc780842f0062020c40888172242207446a88b71f9a4aacac08fd9052a056c7448f0d24aa1a82069c09d0dea0db421382cd07f610c401687cd223e32f413b803b0b420fdc069836f05a20f4c513436f8862109c1fc8673258e1cec81142d18102205c4258819111e1d3c03e866909860dcc1b78a9d05a20cb40ad899e81a7027437a836d084e0b341fd8431005a1f3488f8cbd04ee00ec03e85a1290a1bbc86b87411316021440c8817111e212c4f789f301a619a44cf815b153932f66608f470af63b7254ec3f72b16289e76c8a9d1db51f361b682cd0862109c2d0809d07f219bc2e1902305ce1f345138431085e0c9465e83eea0bb417454b8a950f9e2912895c027055e3fca3e6c9e512f10dc63e68a7714f61f2c539436d80fa0b342188427013a10bc00f83f9004e00c41b8866f0b86408c1b6914904b201ac39484932256467c08685ad1397273c4e387cb1395467e217803103725c32895c42f084e51ec8cf4a9d8892418a3e6c7cd152e1f5c54e47cd8fa21f3454a436d82660db4447881903010db604e8fa523d60cb413b82d506d926a616a89ee86e309dc01d86f5084e0b341fd8431005a447c26180851032223c3a785a113520cb416a8370935309dc01d84c3010a448445b8819111e01f404e802725d6055c4e389a9065e3a7c75086b11d52455ca718e3093e702741a389f3145a1f1c3ec8a33225628ba4f7c74f013a27bc1b98a1f25e31f1c3ec8a2522562882976c73b237e2a6c3e18a94a5d7130c3a78277013a10bc018922b021e06f40be817f26320b541b9805b1437286c3e48a24a58f281c4ff87bf140546fe8df87c70fb22a828f5d1eb0f8e1f4c55151eb95361ef454b49af8c4229524cfc42f0062043c0ac89a9135e47ac159899ea37f293c3df8a48a0bb3e6c52587cb14913e6e3ec87d315393e4e3ec8a76976f02744f2c97b0f9625f24c5c42f006204440868bca8c3f4c6489c861f148d130e21780310222130c9158bb6898710bc0188111027204849158ea081a705644d0409d87ee3d14261809d01a63b9c2a08f5089870fec00f802707ee0c447b48963258e25e44bd860d0c02253c81e8974896f0fe41fb897b098612dc4a393b512d124b6019801f004e00c42ce94748d0f207444e9696835317e41fd868713ca18243068a8103522a32382c42708e11bd600f802706211a1e1fd86010c0617ec4f481a913c50f06300860313d107fe218869f151a0ab430689e483531bc493741a7844a17da0a1c9750d0625fa080c6fb04290276701809d003e009c7a893c51f764f84944828506223c3c2e68f6d1e623da416a85b7143a) (ReplayFast.packedGroup 6 0x95c03547b993f21f5c50147059102268237ac3891fd9024e04991f1176d1876213801f04d2022c4f444f98376262a1bbc24d2a85097621880c987765aaa049c09d13ca0ddc08883cf0196027419280c904ba0fc437a84f91e9a3b8c2bd861d052a0a9415383ef1cbe05140498ea68c3b0c9417d80cb0862007c1fb869f0d42187481583bf13c60d9c1f744f9813a1adc27c46f588622f1415796aa89f3109c00f808b1bee09d44a8438b8716278a12ec6f505f503e61fb8f431dca3d8479780f91d5103261bb82fb09f203241928431085e00c439486c30e0a189430d869d148e2fb41f792d52c2605442a197148193097419280cb013a21b43dc8ee31eae039406447b98d523d64772875701ca265227cc09d197a24b21f8c3f10d6e1aa47a743f19e9a1ac47b5425d864a0ddc08882fb013a260c37a8cbd0b3a29ec3dc8a7f077e4edc5e28379159a03841e780cb013a0fc41fb8cbd0b3a29ec52d8a2b13f24c8c32b8f411e9a3d5c224825d09f222ca4c1c32506ee0bec065809d0066007c01394e72d661bc4180831104b24edc5e2820f029a278c35b81bb1e06079c4ee497183da3c2a459c1b7109a22ca1bbc97106ee2eda4b8c97125ae0bec04e842f084e007c0138bb711022b344e785210fa226fc188859c92e34b5c04e8bb706ee22044e789a513061f444df87f5017226da1bbc3250e1a4b5c0658431085e109c019801f004e00c4761810d185a438c1bb90d70de248545f489cf134227b44b84991932202d450f438b8376254217dc97900620bec4e8838f085e0dec086838b25aa032c04e83e313521acc6ff8ee31d4e04544a549a993523d924e8c86f013a2794218838b05f627ec1c3886f25aa032c04e83fb07ee2a5c54a89f70f6e172c4e88a9b0d8640f415883bf192127ee04e886f06e210bc01889fb021a04244fe8a97152a1edc54d8543204d27f64378bb693f7027443789cb05f6032c4fd49f793ee27fa1c5c86f05f6032c04e842f00620e2c1bb838d021a272c4fdd2d5085e270c440965713de25e24fbca97150627b6019801f042e19644c5cdff04da3c2a1e0c9e912a10bee065809d0862109c1fd801f004e0fdc4bc89ef08e20bec81e82b105663f747f9869f011627a44f68a0313fa180426142fb813a032c4bc89ef2c26007c01383c11eca1aa47b382fb13ee4edc03543c1813a032c4bc89ef2c260fec1fb86b30d5a3dac17d89f713160fbc15083250be60f044ba49f7803e009c0e5806a931710c41fd83f705f61a7c4c583ee93df27bc35986b71e9527be7b286b91e9927a6a14827514e9278eaa18dff1e16079c13689dc93a30fec019801f0b9a172c16e820e938716b453e49af8df2124a4d4cdfd170a09d44d0498b85e617ca4b1ca1f132202e453042e99e4a0cbc74f423f81de3a5211dc23f05d208ea0f3c9fb03ce07a450e4887946a188482e47cd8c42295a364c9af20b918f653086f90c7919ce1e5901086530ca44ea4605813a25e44bd87bf12fd0dbe1fd83f7148240f44ef43558a7e129a181ca8d0c0e2a0217dc43107f60fdc93a41ff8782181454a41a98e1e1cec86b418f861a2cca06fc6f10b9d032e065830303fe0b341fb83fb0bde02742188427005a0d5406f867323d219bc1418289031e0bec0d48a830bfa17fc54a8b6b13cd06a62fd81a90c022dac54242fb84d202741aa82cd1e563d9c7848f551bfa0dbc09c86852e2e06020c7c431084e032c18181ff059a037c3398289050609a4337809d06aa00b41fd91e907ee17bc1f8802715162a0417d8f2b1ece3c247aa8dfd0d6200ec09c8f4b195a06044e18f5d10325464435815522fe063c72e42fb8352181c5b58a8c81bf10c4213809d019607fc17d86752a620d5418183f927f2221c06f435587ee0fec2f78d5b1aee1f346c240df819602740ff82fb2a62037c12dc033003e245454f820e81bf10c4213809d019607fc17d86750e820fdc1fd85ef060610bc01892c70d9246fc4c5825b154228cc3eb860114fe3cac7b38355069e47d434289d1144a043c50783c701bd096e3df8963145e0ac412d8a0a93172a343df8a9092c71efc34189e90c063d9a364c09d019607fc17d92c70862109c33a87412a622a5454d8a2d0f86291412d8a090562244caa142fb87ee0fec2f7926f0cd21bc482e8963056644ac17d84c303522a5454586058c0a279a261cf670536397217dca0914161f2c50641ff8606032c04e8431085e109c01883f726ee0bec0ff8d731316130c93f88870d9219d49cb837120ba1b0c37f86fd05122fb41df83ef1bfa150ca8c81c90396336c20c8b4a8987262c06582fb03fe35cc1818f2b08624ddc21383fb005a19cc8f491e30cde09a414494a51e1237f426181811032223c4d4498b81960bec0ff8d7306063cac2189377013a109c1fd802d07ee0bcc2f9869f0d3a1b244b18887223e1bec33991e3055e3c244c5836e92c710c42138675055e4172364c431084e0fec86b873b0d9219d217dc431084e49820ffc43126ee0c0c21381ff0baa1a7c34e8fa512c6180c30085fb150a27a451782ad05624c6c50182fb1491258e0ff85d5060610c434e8fa50d3e4ddc2138a95145a17f43028a8313ce0ab4158931b13fe291417dc8870692352a0ffc43126ee0c0c065809d084e0fec1fb896303fe2a2c81e85f317c60bec17982ff22ee)) (q (ReplayFast.packedGroup 6 0xfec1fc831f20d60b94a2c944b1a4e046c67342b38df61d041bf878684b70fe473e80cb0f1602e40888431084e007c15990e304b60e4c04789c28567298c06580b90f0a1bec0f3425b94c6079e05d8a208173079c12b80b91296024c04e825b20ba1f643ed851514e5096e0f382570172252c04e825b0a2a097618b8a7684b7079c049905d0139079e12d82570172252c065809d03ce145493682c10fba1f1c53f41e784ba079c12b8093019602741fd8033003e47c410a82fb0de21f4c19f425d813a095c119825d0565096e1948257013a252c12d81e705f61f4c04980cb07f600cc00f8bcd0de20cfe36485ca8653095c04e825b0567079c17d87d30565079e0f3891703ce095c05c894b019602744bd87cf12fa027428a83950df640e412341e7812602740f3905d03ce095c05c894b013a145418b8f9314e50c5e3ee87db1529091e1238a7f0f8629da123c7db0f922a820f3c24703ce09764a580b90a2a095c04e832904b90b0654d87c914e509764f387dd13c1096e38680b907f60fe4a2c82ef13a9079e12386ef129602e428a825b0b5e095c065809d04ba1b546a08787072e079a12ec6ef0e1a0fec1fc945921ae49b43a08a1b03d63bf41a38a2b0f9228ca123c25b048e288c52b825d1fba27aa12ec257061a032c04e81eb1e160974784861b152e2a3c354901684bb02743598a96848f096c12b80b91296032c04e825d0dce1f543e991eb143e29cc12382c103d6144c5368f0b1a86063c53084770ea221c443b880f10c216c411d425d84ae02743e9833e84b7095c05c894b0196027412d83fb0a2a0974b008a6f0fb62a1212ec25d14de1f74541425b84ae027412d8a870fa62a0a12dc09d01961734049825704ba3e6c36442578126257a05cc94b0126032c04e8033003e02e412d8a4b0f160e541cb8257041e085c37b8a9f0f0a267c52242578126096c52580cb0f160e5c12b89f484b7024c065809d04b60c5c2e68a3f1faa1d5c7b28a450bf618241b74317813a032c12d8317174e024c1b8825d147e0ddc4ef81eb03d20d521bbc62514690dc604e874f06d7024c82e435593ea0e4450a425b813a1d3c049905d013a032c5d3874f23e2024c019801f06aa09fc12d821686ab0274019801f110e28d431282148173027405c87d312f10cfe15989e6862f3c2c3ab8f0485673f7452a424787f20fdc1aa40b99296024c065809d0066007c05c897d0f160e541cb8247042e1bdc9768784848f032c3c58397048e13e44a8424781961e2c1cb8ed482031bfc2e840b99296040412382fb01720e44a4240b985f60acc51180cb04ba2a1c4f581eb1e0a02e4566848b14cd02e61fc80b90de6123a05cc9950172299a12ec3fb04b90bee06583fb05f61bc43e685ca85f700cc00f91f1042a0ace7ee8a56848f00cc00f82470566085c109824d12290ace019801f153e47c4107425d8de21742123c101140a032c12b41019296032c04e878b02021f1c1ca83970066007c3778247042e27fc12bc427003e022c27c41019296032c3c58395072e00cc00f86ef048e085c3c2873b140e28940808a890caa25c2123c3fb0b961744311954282031bbc06587850e762a6a07cc6f30925024e04e842f084e024c08081c9048e0efc12b80f90b06485498c89ca81f3095c0498101039203e4065809d0f162e9c4e74257812604040e48031085e070c08480f9048e3ebc213801f0112072c17d85f90196095c4f4895112b6254c4a6894705660a4c16180ef129e0794692831710f5095e0498101039203e4213801f0112032c15783c0848f024c08081c9084e03e4065842f048e1e2c90a8604848f024c08081c9006210bc0e18109084e007c04480f9019602741238ba710f2273a123c1c9084e10bc29087f513ca2a5454d87b7152d040604e810104ba095c1b58247067e29cc54d85170f762a5a1b5c25d04ae03e4065809d0f162e9c54b8a7b0f8a2a8a19fc093020209740e280f90676258c123c0f904ba024c080833b0292095c21384730196027412383f084bb024c08081c501f2032c04e83710f16145c12e833f14ee263c2608a5a867f1f5c4bd425d94e62a5425e8a6084af03e4065926d064a109c04e842f10da14645d3897c820303e4065842f084e0fe4080878b135e146a123c4310d420ac434e80cb013a00cc00f83f72056085415784f913f21f14503410181f2024c17d80cb013a10bc2138033003e009c1b8851f0e1a0c9419d808908e6095c08083f11d86501412e830b048e0a848274257938e2a5c50f836b0c59040621784270a3e270c4e787d1137d03e61f1809392f2032c21780310126095c1c583770f160dec15982af2256584c878855324260cfc08692d701960274218829302021e1c39d86a101f21aa427f894a820300cc00f86f702010cfe217803107721d0419f8c9b033e04221bdc0cb0f16187404e92c70f720efc2bf931886ef024c17d80cb085e00c496a838d06f60e3c1c48377021a13e4382438ba946024a12bc09305f6032c04e843107f60fe468283f126ee097437a8257064a1bbc1f790d7071a0e3ca2c873b06ee4b5c3508b4f05620e2a12bc093013a032c1f8825d0dea10c49bb8d0505f610bc1fd83f90062095c1c6837b071e51641bb92d7021a32f42ce87b9137e2fd45354257813a032c1f8825d05f6007c01383ef276e) (q (ReplayFast.packedGroup 6 0x1bdc2e781e5295100ce00f80df0fde25ea016c01f01be1fbc4bd8979006600b44ba8711013a04041de801f01be1f9c3da83fb07f225fc4ab894f075a4a54980892b06b64b4c430895105961d041c186dd12a61bdc181829e820302741de801f01be1f9c3da8431034e186435082ad12ae25cc4a8835b2379027600f80df0fce0ef438886fb07f60fe416486dd0e820e9c39787b507ee0274491893b12fe24343cb91df12a5027606f87110df60fec1fc82c90dba1d9c1de83150f6a1c743718ffb12cd00b600f80df0fce00b2019c01f01be1f9c2fc802d805a25d2018c73b0dde472200fc2eb01be0fec1fc895f03d21c34377837d013a1f94b09897912fe0b341d686dd1be61da4397874112b60f044ab832105c2092c15f801f004f04044b9401f87f2037c0f486ef06fa027438683fb2c260b343b48df30fca25fc175895f12f21b7439783ad0e82256c1e0895706420b840f280330062007c0139475042a1c1c4a1902d1282217c4a782bd062618247d583d7047225340d5821b173d0f061a388e71e4a3cb444986ab14610e9e1d683a714650df61be896e877b0bac4af43858dc217f438e437d85d6257c3ee897885d7109c00f838501120df406f8431085e0fec01983f9004e00c404787e90fe60fb41f282cd12ce51d44bf894b12f21be410a83bd0dba1c449bb8bcf05d50ef621780310e821d9c0868dbc87730fe431e438581be0df41fc89670df2145c24a402d87f60fdc01685ee86fb023c06f8033003e009c01887f30fe226ea175c1431b41085617585250a5208544b4410184160402181c94f12ae07ac4b942eb8a5a2532016c431003e00b4013803107ee45dc340869c82030fec080423d874e1cd210fc21f152a087c54585fd1505087e18185fb0c022a120d3c3fb07ee069a10ac3f907ee037425741ab8066007c0138031035507a6019801f004e00c40f441ab92be51d40d5894683d312dca3a40df83d209641fb83fb03d240f44ba89790496085430085fb12f6037c4b9421583d20fdc1fd903d12fa25e42188427042a0ab44a886750cae3d9210ac97512f210c44a9869f0d0a3d9a0f4c94f12fa07a44bd897921ea1834491893b047a023c3da83fb07ee0bac10e821f0772254c4ba897f1f4e19ec99241e9842a25e42fc894f003e009c03786210c3625cc4ba86e70ca60ef40f481eb12a2255c1be81e529090df61c2837d12be256c18983a711310ef62dd823a842b521c4ab894f0066007c013897900d62d943788973042a31aa1dcc3fb07ee087410f89531f5225d218cc0d1077908f618c823d206e43d21cecfa50fed0e4e6f5875f1bf1037e1fd80de862f00f418b42fd84fa240a172c2fd05c90e4608a8a78871b052c479429f8c1a0a7a1c5c28729010dfe1f985a286f71c3c5f7435786c60d5a1bbc7c707b50c8e228926a84bb1ed412e42238072088a0dfc323037d0dc621d911a86df1fcc909436b86a6220a1b2c4551b390d5613585a4869700e4b0440ab858e02aa19fc6ab2b3d0ca6272953a862f09dc7db42fb80724f32172c2f52cbd0b06215907885675a84893425d88ba3e0212dc12b21ed095e2c08d8e848f00ec554423f88825b52111c27d2119079e38695ca81f30fccaee40ef8866560a065c6fd296902ee84190d8817305cc74040b587c63e92049c22312a5023e05c8111011e024c07780cb01f202d4248825a816b02740658257017203bc3de8a23017602d44ca40bb811e032c0778a2301722b3405d40cb8196023c377870d01720444217842707f6007c1fc80312d22022417790d728b21d0408681a98d3237ac08e8dc28197023c37780b90222032c2188427003e1e2c3c290e3047d024e07780930352079c50a8a4b011e02e408880cb013a0fec1fc80f9174e0e7480c86f305c906a604780b90222032c21784270dde1cec0d4878505de5a420f3c08f01720444065809d085e109c0f38acd0a4209743e982471eae140c530425d817203bc04781e7159a288c05dc0bb14cd079e07780b903ce02e4077809d0fa6264207cc42f084e0fe407c8520848f02e41b280ef0222024c88e825d07460a145f441e7932a02d451140efa3e2023e04e836b01720444065809d085e00c40f380ef05921bec159810d0352023c3e1824705f6270c1608511132e130453442fb82224b5a047c2c90df606a405c81110126032c04e8427003e293c3e08a3d05f6023c1c9878b20d614444c484c1146d0bee049809d05921bec0d48a4f0f8228f401880b9022210bc06582b3021a0fe41fb89c311020b042888583131228dc25384b5147103be04980ef142a0bec2488a37098212cc4c4947714710bee04e809301720b3417d8a4f0f8228f428882e485f71cec38790d70df20b9605d8a3681df02741fc87c30fb226bc05c81110196109c00f80ef0f16096c12e808917d1097605c8111085e00c412e810d29de409a12ec111084e007c11fc089138503be05c8111085e109c28d80ef022210bc018825b1f6604247d7825d047e284c05d8a28847f0d2c11f425d93a602ec4eb40ef885e109c088851b07f60fe4018878104b61c3c7d9901928b2042469189db01de28b212dca69017628920f3c0b901260274524825d04b6144453181e7013a02e40498a4904ba14445318111019610bc01882b3021a0b0405b899285831bec1648111084e) (ReplayFast.packedGroup 6 0x11241f984d1256a5ad23edc2c71e591f5e2b8848b01ca3e1441980c08de722d437985a28c97192c21c47d58ebe1092382c7090e160ffa31fc0e5155d027631f88a880670274026935f1b5600cc3208704806701349af8dab006638023e8c4491a8e4b6a04ec0f926be01346d8804b013a385c3e6cd4727590276320809d1b6248048b688b51c225ba424a857b1c31027676385d5013a15ec2b28e192ac238423e4cf5d0dbe3a923e0c8b508d11eee16a848b0f751ef616a80c08f77039406047b9807a462a3ced3771fca10e23cbc56928fd03e607c8ed88f0f58f43ac88248f0b09ec2dd476981c25c0a3b0c27f2ab1114e02584528e971ad413a90048e830a1c3b6931a8e7b112469e472f91aa4a7238ec03b0892075c136895901011c462ae90628e1b112404090631022154c8ca470788561c1695f94e28de71e7c2ce89368dcf493cb2d46c98d9213d200fc01f1089036e00f80da8dc7007c43340cf803e033a370c01f1fcd1b7e00f8fe08a7b007c29e46d5803e34aa0fec01f03f91b2600f873c8d7b007c98a46bb803e4092340c01f215d081e00f82068873007c21c4035803e00d233fc6372b5243442dd45df8f3e165207cc5df01f2013471d867f1dca365445b891f0d021adc7734685a26e413a340c04b0892207c44f88b725563f34201840108c214ac14a85d5261a3b7a33fc04d1b1a38ea31ed20d103d1806155830500c24ffa2efcee301f218040268e3b0c7a3b9432095670bbd195627796f51b25177e76e844926763b7422e8cbd0aae177a31ec04d1c7646d4770863d103e4a4a31ec04d1c7644848fc8ebd131a4cdc76e462d9df63be2312c26d2335188e14693d281f303e46ea461d815e4fe2300c44901f203f43008dd51a6e3b8c767804d050638ec30e8ee504e2188c220898d1a52478c9cb8ee11dce17242e0876b0d72139c40d811124662f2a311cecf04e2190476e81391ada020a30ec04d1c7646d4770898d1dba04e413891d72525186614a81fa88a70a6c31d84528c17238c91546058496013414185c525e60ae46458fd28c0303e46ea8ebd1dc63b3c934804d030238ec4089121103a22747e682951fde148c77285d51d7517ee135917e8bdf500cba045e18c8248022efcedf092a3b9a2ddc6b51f6916968c98cd88b47218c44e919b220e148a212c63704d610922cfc29b1d3103e607c804d1db2110c48c83f30892501c9af8e811dc638ec02580f51d7914b65ae91e08a531ad423b43ad875a22da07cced9007e4a2425980f9050a53dc0a08e811dba135c771804b07e6113c95280f5103e3af47e6824b2d7103e607c84b31dba3b3c01f92891dc609cc3af8d330cf6113c23b86b50d6e3b8477382590a520a0475e851b29c514a60458af3057e10ac3f48d1881f312cc76c803f2512012c294852d050a53dc0a08e8109ae3b9407c930b103e22dc7708fcd1fb2096414a967f1dcd14b601f92890a523b3c77185171dc914a677b85131de9146e16a803d03ae09cc1f988b7116a214495283ad113a07bc26a84d30b72167c29145178d564a4c51d8d388a274a4c97194c48a07137460843b18c6e11241f98461116e22d443292a526ce207444e826509aa4aac9d180cd076113fe025844f08c64c7445a8295103a2274955852302b61754084810b0d4602c480c40f99dc603e477244bd916e234408f44b7916e276469c44b3809a38ea257c81d116a538a24ac64106c9123ebb0933c88ef2e6c69c44358e960d02218c4d10aae1422217c8d5023d109e20f95a6884b216466c43fb91a60dfe41680c080af18ec26b832f107e0dfa00bd157002e015c045842b26ed0d9e1428366877b190476393770bc20ef2163c26b058d0fe61358cd887ef498c1b243db89c64bfa1ebc1d704de18dc95895a8855304e415443c18d6e42d21dec01f0c8201e4220843523d10ee63af865f120257aa1d6c63703ae276442888650cc210940f942c78536376c8bf42c5858a0b1c4004225844a186481443a7905a568a1c2c6b921650e0e0258cdc86fb135c41a432185aa310a18ac48b02f50c4e9fb841b26d5031e7b885551ee50306063800301810c0e0258455234a000c91842eb89325bba170cfd70c710b2e00f83c92dc90b2600f911920da1eba156c449275d0a7e59a860b167908e69ba902917c9087e01c86990109086e1f984d1228d085608a81ffa3ae2f220f4cd130a4500b61af802c83571abc7b241a787ce1ffa0a1c3611e0d040622489372729037e0b5867e813b1124b7492cb0805024e30688c0811f1e7481140339a8e538a016c6eb031e24e43b040278dbe0c54492871c803f023c00f82eb01be10c41fd83f90f6a1fbc3f383bd005a175434e8033062a024c16486fb020225e44bf8143075a02741ea8345034e37cc36e872f0e821e5c4ad89410692249c4a88385004d069e17b8da5294a09347c4820b0c4d04062ea83fb0bf207fc10f82050b9d0276449893b112e249c1de83ad00660c5401680df003e1ed438e86bb0dc61e5c34183b88127007c06f87e712fe00cc01687b5013a255c0498941124e3a5c94a4093877a0eb40198315005a175400f80df0fce1ed44bc814312b618043cb929520821af4491835b11e225442ef8383012502761de83ad006600b42ea801f01be1fbc3da8957062a0fec1a388e72082225c2fc821f10ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fd6a76815301111fbe0268e708faf4414ab447d1823a02a40eb832f100a20e4879452d809614b23a8c44919a11ce60af832f022e03ea324c4490a5116f62948e4e899b4fc4a67449b9e5e569c754419d974e3d6a02bc12500ad005e07c849b0066067400b8dfd0fe2538c3f888b5103a4aac0ad8fcd052a1124b5a889d0b7a094c29185d50d462114266827f057113367d28159266637ea24dc033033a37e400bc44901f2010c00b8571099a0a048d6849b0222246421592db0a2f092c45a88bf103a21347e68295056a0f3c0db80e122b600940288053220a083c8148b3b0d49133600b844901f2013472e849b923210ac8d6811104960a042b8804309360afc9bb83cf020e456c0708517036d041e0128051020e083a00bc0f9002e246421590a4802f3d5407e80171cb1126e129828105710c5627686490871005e1408016833b00cc07c804d093606746d584cd1c0215c418a44cd8a26385a18acd4727d9067607c819d062a0cfe2898f58862b11241f98e590ae2398419f93ed116e23447188801062a393a24dc033009a126c07c84cd1b561f4470044cd81f2385c3e68db08937126c266935f1ec9133607c857108920a3c1298e5f00960a0415c82bf19aa0a541e78ea71f9a200441192911e59126e07c828f1f221f347394355851a4f2a0cec1e509160672191c28f1ead030e00280c2833b15dc2248461116e23440bd88b9118e04ac07292990fae067426640ab888a3d5a019c0f9006608041918355009a02ac27043bd8aee126c6d940ab81f215dc2248461116a22dc271881d08920fcc6f0916b1b562f2449b8dc30b0201ec70197670d6e02ac21592008157339429289d909ee1af4318826f1152197432f81d70b6616e43a880ab00290d561aa8e2308820ef46da83611c361b7c2578dc8877b110403c86e10daa13a470d94db1b910d5607e8355077a13866fd83611b550ef66ff8dab0882190424a86df2402380c6e1884702be559c6f581171d350d561de8dfe864708041918e01009a144c6d54323840200cc07c83231bfe38046f0804b06c237ec6a386391c0616040eb82c71bd62394bb391a31b850c8e3f88201806603e41aa82010646110c1b0950f116a20745e4928f1d450c8e10080f9088611242bb8461116a22fc46d884d09c20c8c026928f1c61138672d940721563a8c0ad83a089371274072915e840303e43fa87ef10a2110c03b86bd0c62138c292867b09ee11241f9950f116e22d44ec88651152207444e893717924aac9d185230b02056c24d81d704de4cf419687392b22138475588f50d6e080432e48518886543c45a881d17924a3c74447ef8fea01dc36a80f90fde20fe0eb940712663a9a3fac0f90fea0db4224857708c222dc432804d26b2075c137933d1c9e0cbca038e308feb01dc36a85a28fdf01dc36a8f0a8fcb20dc43280fa8fbb0c8c71b46f38c8247621aac03306aa1bcc28986f306da03e42bb93ed116e20ac07287dd009a02a49ac889b1c9d12be257950e8de703e47868443089215dca03922508c23aa40a688b701ca02a43798f2e8fbb00fc026929b1c610d56019835500964d7c7b58f0b26b21f6a379c82b113512be9718bc886ab168c144844323810b8e01e8354806703e401982e30fea1bcc3f287dd095e0d846fd44af8096337442284ef107e12bc14a88510f3e4374318826f0fdd214622e859d28c6538a257c4af1f99211622e836129c6371c45a881d113a48047e6852308660a542ea893724961a8a41fc04b19ba11746df836129c6379c45a883589de20ce40e889d126e3f34291859d052a175498647dd8fea03e437987e500660b8c3ee8834901f09e43af813117251f760258cdd10661f7427794e303ae09bc31b8095116e056c415886504ca0cb440748358a2637a23eecd910c6e1f7470f48339b223732412cb011f99203e41a810e8feb00cc17187f1809a36aa3f2c03305c637e2379c03305c637fa31ec0d9021d145e425883287075acc15942e38fea0b8c22480f90a2e3c241c18ea5009a39744008f2b04f21f943f88f5d0d6e1aac7b48f670f3e18dc3f74383809a0e0c72e45178fea03e417188250a2e203c40086f30c791fc63af8571289e22dc46889d922f118f6412845d1b2209bc31b8f2f0fba3ca4277863d0fe22f0a31ec6370fba3ca46c88f2f04de18f2407c0f9104a012c66e8449101e3a5413c8d910c6e20fc75486b71d561fc43ee8ea286df0dbc15f480f84b203e40258cdd050a09bc57782bf0d6e0f9475545178096337474488011dfa145c3f28f068a2f012c66e8e8910023bf42b8844909de145c786883f0d6e3c3c3cf880f0aa21264072848b22bd203e025880e907f12dca274835814a00f412d483391764b6a412c36d104a013440086f31c9d2096026844907e638c412c84d703ae09bc31b9593231a393c14a97568de704ac379480f82b602523fac0f905c6168c785804b0892335475387f510030a140a094f68feb04ac79686f385aa1f5a2d1c04d1cbd0b8e07c87f31eae3c1417186b70d5609bc31b8f590b460d847a945a39eb61e7c2d18cd685c7012c8b38f531b2209bc31b8f5915de0a1417184ef0c7b112422e86f308c50b8e7938ea105c62f240af863c8a8b003c2a247f3809a39623f8c79f0fdf538c2d188b48fcb5ad494093dc8a37112428d93a08fbb) (ReplayFast.packedGroup 6 0x3802445c3fd0e0e00cc41280431b5637fc8b5888b2db2160c6f582c71c02190436a836512d615d4701488b808636ac6698dfa910f1ac45954825809a1c1c0218dfd0c9a0ff43838033008636ac4128df929c622dc45a89d9103a3f3414a96751c061adc3ab84f9202520960218cd31bf6160c2718825052a59d4080c10111071adc70147078a821c1a43bc04d1c8d1f760268e448e0f1c1c3ee87f3a5fa3c123eec70706da0ff407c87f310ee3c2c44187dd1e0d220e3838cd306d921de3f9804303751fce3838f0900721f6a383c7070fe621da43dc1d70c6e475441f826490ef09b401d88770e7a020489084af1fde3e2c3868f8e90ef1cf43f7483f865a48b2409d6a725f51fce3f9803b04da1f6e1fe851b0fb603e2407c63103ae4754052810f09f245623f9c70700761fcc136851a8fe70ff407c87f30892013401d8e590ad25b6483182771c9d1fce01d84490b4609ec026907d20c51c1e38383c187fa0f02383c707007609b422480812ad6204440e889d11621fcc3438f66900f45ec8b891848fe7112483192ab0e1a4e8c2958f5c8e0f1c1c01d826d0fb7112404090632ad62044343881d113a3f3495593a3052a14acb3a85751ede1c347b147078e0e01343ed47ddaa662d4a3edcd11059a00ec22496d91c9e09dc83185751cc6204cb3a813f052a07ec7184707809a09643cb82cd0076168c383827b0d6e44e42578e631cb60fb4b3a83db2b8642dc15087232a711e5e01d909c8e0f39841238e5e8c9302a429645bda97657d228dc4491d95145e3b287f6894f163c3bb8b27297a129c2728518899b00ec3cb44bd8eee3e1a257c4490e2110169d580f88783150407c43b18096207444e809725560a540ad869f080a44ba1d6c1392dad0c8ea2e8efc858b1e0c98d415d89d24682021c043280e05720b0c1291e5903d66ec858302fe4ccc06c8f9e8087010c162832302c1010e16287f300fa0ff40b080f5067e005ca5b88b5113a50e440e80f92d6a17e414082c5008646b408889191ea63d64214842b126e154c28b433f827646b2162c16108920ff414091ad26be092c25e82c5027603e496d88b5103a168c02596b9012d0b160b091ad00fa0ff425e8801027603e400b8449009a16f422492db116a22742fc857100860a04045842b235a04441fe94390a2e14a4797429d89a2155c87d93f484433e94085416182ba058414e8221058a4d7c02688011ce6394ca5b85b7007a09e41d642c582ba01f41fe8017289a0a740b08e58853b05840ae844907fa088419f85f9053a03e42b892db116e01349af88011706397c4078e4e853b0cfc2fc816102ba513409d9223100217345c1829d058a2b0219fc16102ba01f41fe8017289a04ec4008e4f026e0b4e248848b157508860b0836c84030134724416180fa0ff40b080f9002e0804324804b261608849af8f6a8443112496d88b5113a148c2ea881d1f9a0a5445e88f7009645b40ae935f0ae23d7c35188010f221e7c7968f6d0d722dba100c07d07fa058400b94b70d6a22dc4ec820104423c12162c1371e590a76a5b88b713b21ad40ae813b244617e41008f051faa3e0a100c15d296e22dc4ec86b50442112440085291df905860b0820102ba04ec911804b1e163dac40087da840305840ae813b24463d5c169815c82c308040b0833e84030584100851302ba35fc4008f2f0ad2146a0b0c29d02c2057409d895d100210ac6698d191ea63e9495041618cf6068c025815d01da0fcc01e863704de209414a84cd076222d4162856902c10ec60ae813b059a11241e084610aa653fc4ae8801085210ac68c9377280a3e9449e810b22f605fc7b142d38e0e257214ecf050403057409d880109223bf42458137157505860eb851b076105760ae8a5901e905760b0815d01ea01f41fe90d5040252dc45b89d90d6a3a24110c5b71f0505860ae816126be013471b416181ea110c48c935f02ba03d474790d507fa20fc07c415d81ea4d6425788070fba03d422189190346110c03e83fd040252dc45b89d910ca00fc026808b04d218dc2dd8efd1a06341c197815d04ca002c985415d865e09cc31b8113116e22d4432920d04be09940b0815d0442001414e82d3111521c687783a090db18dc13785ba895f12bc40347dd81ea110c403886d26be00fc02683671232022c796826910e23924197803d05aa222c42488b711ba0e1473d87dd0aee0e8473a846902b642dc3578e7890e32f2440f883710ca1ce2436c0f5100e110c0d183fd00fa2464019480787fa03e486a80f488a71764229480580961f443fac8070846502a07ac4bd00fa0ff475080f501f2005c3fa94b7116a20745e487f28feb12f407a803f1eae02ac3fa40f5897a3a84054844907e600fc324864d009a502472c8f27009604742968f5301ea144c19782731e0a3d641408ae720162bcc367819c8c934d7c7ab44bda6be01f41fe84bd01f2005c27e886d1d4e11240268e3125b622d444e94391d5200fc2fc857107fa19240ca8e951d1209fc402891890db193c26b844925b622dc1f992a50b4512f69af84bd1d4e112401f804d281238c474a84770a521adc7528eab04b259d49728295050220947444867807a1f42430c0af2b65217e35a94b70b6e216645b89d91f0521462b880f8897b112425e9362908b00f49734823897a118a402c42b0a2d)) (q (ReplayFast.packedGroup 6 0x193c02181e908ba0fcc98688330b3a13bc93286371b9507a624a817587fa00cc0d18017008611240268db125b622dc4158175094e36e20bac043009a36c40ba8db70066112496d88bf109a22e446388b711a215dc021812b01ca122ca6e90312532131c1de815b099e36ec24c928482eb00cc1fe81a3002e010c0268db1005b193422492db117e213445c88c7116e20ac2b8800503ca0fcc04e80e5091604acb8181b7018200b490e4101a616385a066c6b50d7238aa02cd11107da58dc1ed90b72b86060c39196992a72179c98640338f2e0b34002803307fa03e4021844900b20334020824b0fe2012c0ba81e909c6160c08041e99c4218dcb1e86b7116e4c744ec82952cd657647944175809a0b142c7917b19e644e41508fc5231e5ccc8c2813f20cd033666980330ea201148ab840280b31f5c3cb800507fa03e4021844900b2012c12583f7019a386431b963d0d6e22dc98e89d9052a59acaec8dee819b1124021800507fa03e4019879700b2012c12587d707ee1b8432694e30ad222f445a88f7103a22747e692ab2746148c14a815b076a033424c870b0baa59ac0f4878b0f223e940ba86b70eae2b9458287df0fc20b0c38c83a882eb1e5c00281e508920fcc798875f0a52569c572823b02ea210442d46e19c22388435b931d08ee0a54b358f2887ef00cc1fe80f9089245ec14a8fcd1042207445088b52746118424c855307ee010ca718e1080b31f5c3cb82cd000a00cc1fe80f9008611241f986e1009a092c02c86370ad2118445b88d113b24a9496184cf1b5205fc8b9871b09161adc3ab850d0cb6197c08885af04d22f023ebc797000a00cc1fe80f9008611241f98cd310161b823e0c64126ee02ea3cbc043000a0ff407c80330f2e37fa24ac043089219046fc87c1092a15bc90093408f83190495f94ce8f2f339c05d4733991e36aa379c4410de501666d98cf300b11c6e6dd8cff00b11c5e2ab96508dc333b467580591b61144e26b95e88067010c7008033009a03c42898402866f04f419b810a806700cc07a44bd800a11741fe8041049655a489e93fa806700cc302800480670014021845d07fa00cc94180410506092c3eb4033800a11741fe85d9050610640208b4916290016002804300663782100c6b9215903d60218e008067112407a82010ad2118445a80330c82480425e403380660804224856908c222d444e8005008612f4a1c8e0089c3122c81d42198e361c5c10c409d89aa0272253d089261512566fd84951c05080607a84bd094e001401980430402385c27086b91c3212546698e1089c319040258005008657bc70884951c3248042ba87c0894f1b8401987330d721104048800500860ff4701849509c237ec25380f88e671b841fe80330bf2012c002804308ba57bc20c8dfb14a61b52370c0050066010c37086af1c011c262ba946e8dc30014019804308a6380225ec04d000a100e0218daa83d3154421986a481eb07a407a42c5a16e0f6c0ad849918ce4aaa100c04b261600ca0f4c85f006503d600280f1808637fa002d2fd03d211240788201000a03d432082c51e32125490096b71e390b1600280f50c8203c40f4803308921104ab382c5092a1b7c92d920104e2204445a808327ae048474942c5800a03d432080f10402012c0f4803308920ff487f8e8d080a13a422085f9027e423c79092610d72452a07ac0f10402001401991b5009607a42248f1b21fe00cc8da81e91e3e11241fe8e91080a54cc09f80f4800b080401981e9000a3c2a100ccd301e307a4019844907fa1f74162887709c600141008441100e1e5c37086410dbe559c7168e3f04e2048440d86b9097a3932002c44907e61ad4a5b82750c6e22dc45a956b1152276443280f1113a001400090150cba4cf420184010e6616d42d882c30e1222b2162c1e9006611249c68751093a1bb445b88b500021e5c890889d095e44ec1ff826904e217541008441058a3b1c71f480783d200cc22483fd0bb24c3c98588b7116a0004890889d00fe0ffc24c84052a6641ec0998e3e8f2f0134725470d8d6a40120f4d2fd03d1129e2ae849d094d1c1e09380f88a57013c224808120c61c344088553103a22747e692ab0a464e8c14a815b0a5617547cb8d9f100e1a8a2f0d32d25c907a601983fd0bc21e5c35786b903d204440938699026603e43838f591eb601348b98e5919a63d4a383c4e9211e5bb479841e980661e5c35c86af0bc2112401d83fd00fe3ab44089121113a22dc0f48405007601fc408889d08923ab42fc845d07fa10643838491009a2c4493e804b1cb11c1e320803b00fe448445b85f908ba0ff420c84492ace1c1c41280a9111643fc026804b1c9d222e01d807f102a20b42248ead05aa12fa412c03b1d2a4e3402682771d461c347184707827e2ae20f4c5530bf211741fe84191eb23dbc2bb938d009a03e47b08e6107da138c0f4892f15b1178601987070bc11c763208d292ace3cc2383c04b0e3917860198cdf0b450d96054811d01890b1e0528dd88067010c01987071bc100ce02688250e0e010c4458e231b6a00cc70994e3116a207494985e11c4900ce021870700960ff401988930b0654cc6f882c71c4a19041b286d51c4e15d44b548938086334c70d488b8e0e0ff401988251116010c1fe8dab1bfe45ac6fc96d929c637ac45a82c70bc2) (q (ReplayFast.packedGroup 6 0x64015914900d6039c7e29699209d0a9e12c8fdb00ea44e4b5080e701d23f14b4c868480074d7c0028df70c820a9c00182cd000a0ed4163844123c64e5c2e085c90ed6323c72b43b5800a3c9400182830c820ed416384410d7a4e5c36f900b05d227c21dac00500061f042028eda87630ef408740038c82000c153d567058d000e00182c6844313bc11092b88087159cac44003800613a403d8641088210e2001c495000a3c94001804d0761000e02188790006130c0ab80051e4a5b7c0418811103a3f0c1da84bd054e4ae47d795f0876b00141f9804b17920ed476044c3800a3c94320907307625b7c04188111f86480425ed4371cd912be7e280748007010c43c815700060a9c95c8faf000a57c47924403810a00ec78140438c82110420186bd00f2001479283b10242010c25743b187e637946d7803d01520cbc0eb826b1009010e35e8079000a3c9409096df0072021440883b1008512be0a78948876311541d84403809a000e0028f250806001479283f3009612bc02580051e4a0fcc09096df0006214c78b40038a5a3e7400191ce880736bcb6f8daf1cde137420144af9bca383c26e8866894f212c8924495800a3a7a05cc16b0171118e7a4938522a5101600283611e91100e1978bfc87fb062487043f7862a1e721e0c03b24610b1e16380051e8d0ed64298e808443056411042f7a3664552163c2f7076a0b1a1decfa525710ed63208d6d266d0bde002935f1bed0b1e00289f2858b1c6457842c3aa7a317c27a86c70b9d0ab66e0920484771e943cd859684331cec3f3878883ff1f9c98c41e98f2234620efcb7516ed05d63928719184d040693f953d00661eba066cae115ba181c5714043800a395a019c2ff2052291a00bc37b0a9d00160218005002e00cc01c82750fb5010e0218005059a005c019804d07fa393c01c827d0266040407c80cd0d6e1aac39e84af1cc6398472c8e5b0b1e0162080c51b002d0276125966a8087077c0f44005802e00cc021845d000a02740ef813324a5027604e800582020b3400b8033000a092c020804308ba0ff40ba80f92ad2077c929827d01062044890881d116e3f34a5b82951aee44f415e41df800a092cb0d41758202005c019827519e1040600b803308921d2c45840f5989e01fa04ec01707fa1c1a019c017013a001401980430b4603d401c807f252e204204ec03303be0ff4002867b0202092c2208041002e117404e8111024e1a6407c84e92ad2008c3c7817d2dda1a0204ec67b013a05d20f4c3c1002d077e1fe8005006619ec080824b03be010400b845d026a55a4022930b1ea9077e019867b002e00141fe809d020200e49e1807f10221a1c97e87ee82eb0ff40028101009a005c458803900fe204440e84c31f990406141804d049601042e28d532202084c64596171226077c15b85f70556189c178833b2d9e1ca204ed72d002d00ce04e8017009e00cc002804301eb092c64381332c363cb204ec04d009e00cc04e8e790096005c22483fd007201fc40888152242227441688b701ea3e44669950f21fe3ab49778f9501f20b1c75c40f5809e00cc02694e31cf10276002804f00660134125801708920ff404e80f901ea0404796803900fe448445b93d704e214aa080d61b000903d60028017089200e4756855d0aea39d473d961b22f645cc796829503f638da019c0050202263401980f50506005c1fe8d85097a1c1a0b2c87327f5040601980f5002e04d47ac40f587fa001400b87c10e0d00ce0028283002e11241fe803301ea26346c284bd080903d601980050506013412580171cc23d6499b88112242207445b8fcd052a03d43c68d5281eb36141fe84bd297e03e2019c017000a03d44c682831a521904a3e84410066012c22e83fd02ca03e40808f2b04e23f1c0ff87c882cb0a0c1258041017655a417b92188203012c00b916d08924f0c75690770d72154c40891951ec500ce0268017089222c47318e4f0d7200ca07ac0f5000a1f0400b83fd01f219046b6907681eb0ff400287c101f2013472c8017089215c475640f1826a3cda066d3c3002d02762a08016812b00e4984403384e2206a00bc017012a1f340194017802e03d2016c4412a19005e00b80330086025402580cc802f00b404a8017058a03c40218883005a025400b82c501e2138c04e80330086112423188b7116a276440e8bc9020248043188e031b8605944f495a51bd50596002824d0b7e112423188b5103a4aac0ad968b028a171c27f4101808637f204ec095009600cc021809d019b45b46fd409d88ba010c01685f9012a005c16280cd07fa106458b4095809a100a016c02d0c824294019402d802e110401981a301fa001402191e3272e17242e0876b0e65005e1fe80330346005c0ba804b008600b40f4930b1c521ad415685db0bae112470b92db1172231c04a816902ca22dc2b88cf719f60fcc04e402d83d205d402583fd0066068c00b804302020ff401981a3005a005a0f4c17500960ff401981a3002e010c22e81e922da086470a8e11296e361c45a815f106a371210cc3fd0066068c00b817508924b6c45a889d0a46176c2eb87051172231c45b804b012a05a40b28571008607a48b683f304763874677809d813a4a94269821909c108ee01981a302ea112496d88b5113a148c2ea93a3093220747e682950096) (ReplayFast.packedGroup 6 0x37846e182011a3a37aa100c15f022e09ac19787e5103e21249c48e9b052a557c701419382f202540c181931a3a02520c9d2af1b8637ec17a8dea830705e45ad8021070a3b840108ebd032605e404a92af004200ec68e869900fe060c89088b70401060e9578e811dce3b3c0c181fa870b00840bc8095255e064c1c28e811d8a02e48264385832605e404a92af00423a0434c803b00fe20447ce8ede832700846ea4095812a396404a817916b6397425a84c303260254720803b25f64c2440c9121083a21ac45b83851cc6557c14a8624898702546d544b5812a008471d4193812a00846d58e3b1c82396472d803b08964c2204ac4b5089e02546fc81931e09025625a84c3089e0252261c4b50ae2008426684c329c6193c45c88bf1b86231c426852b02b62fa4a6e452b89de152c24c8351098f039426344cd899a3d4c2b28df91e0a146e01d844f28fd1336266812f089e538c9848cb5007605ac78344cd9bf6538c8b688b700020024415825a898712d4a7188b5103a22dc415802119f20a54844939c897b5cc480487f6896b008475e8edd00423754231c44f09990ef613b906282f305e423141e3825244920bcd35f00063c0400180210c8205e4ab38e55077a03e479d8df50076113c2b8906282f3000c01081791caa000c0f180f90bf23c8c25a84bd025215dc6fa8f45007601fc1e99291102d12f622086f30eee16bc7c384bd025a37d225ec44f1bea35646aa8f3d03ae15dc01d807f02d63ee44088817245e2074425804727120ea4ac544b581f2000c2278f3b16da37d2231c0031e7110be40c881110d63f0c39c43b5adb6418a17ac1171f3a30120bcc17926be008400182f51e724d7c00183b5077b09b46fa43b59a3a4d7c0018df500761a020f1c1e31bc609c477f4323896238320bcc00326be008417a81e302f10bd67218de31e2241d475f41e384da37b20bcd35f0042000c0bc8e431bc63c4475f81d1889e00e47654179800610642f78af91e4500869af802081e33c1477e851b1d1101767918f3b0a363a72010c1791a3a03c40108179255e0b3402e8df71d3e2d4c231417982f203c40108f031bee07445ad8f4b1ea21c647a3856b1abe358c1438d152a42176c1508fff127a3f1413681e30b26309a0e8c0f11bee3d1c0bc84c303a105e60788e5701e205e46fb8f251e063d1c7a881390ad61d6c0c0881711aa458a0bcc0f102f107460f88f4882f337dc7928f031e8e00ec09c81811022205c46a81791d3e3e740fd8f4903070a54aaf4179a2e646647a440f181e234740c18179004203c495783b4830736ac0bcc0f11a3a0084326804f01e201749578b5b03a25d9c0d4817916a601fc89088b703063a949bc84dd1eb9060e9c682011ec505e60bc8dfa80bb015432086d5222200a400c802b05ea039c0c1805c85eb45249bb893d2d5a5a6493941d18de6163c3bb83ed03a21ffc17a86f10e550746379858f0eee0fb42f387ff03421bc45b2918482f3370c227855d02e6370c26e8deb1bc25d9c0d482d50152496441c8837105a237406280bd096a14d207ac4c1163503c6078864d009e00845ad8641050e3454a9093770bb60a847e2893d03c60a1ca9083e30a563ffc2c981d1092203746d140f1804212f407880f51c82393c7188e59033610bc40b40f596b619040bc8f051e4e3a847aa803b221a04844088f9d1ea603d430c90dc82f3113c5a985692742418c45b803b22420c8a078c4bd00422d6c0bc80f11cb239047278e6302720ef488640f1807203c407a87f281e33d540788f2b1ed201fc1dec48b0e5e205a07ac44f01ea3c9c7ad82770c0d03d609a80f482f31934027917302f209a41de8e5904aa396a1dec0390102448445b83bc89ff07c478343bda9c64e347a941e38c824ddc1728183094a17ac34d805d0aa200a4214957d0efe0fda0bcc07b0bb619049bb8b5b00aa4b94122893d02f202b41de953d03c60cf4b9480352afa019c3b894210bd6589225ec0211b56113c27f864126ee0a1ca90864d009e176c49e82331bf22d6c6fe85690a56380c7ff87190d7212f465b88bd0b26202417285d50c2114ae14385db2a424f2ca44856e89ff378427f826b1bd513fe6fc856916b637f46f5844f0c8214ac6fd866d1b86135c09284ff1c06437436782950e9e58149ae466d9bf2190484391731c0612441a8875b0d7230843368ca88a5737ac227852b1bc1008600182cd0d0a1a1c79c864108820084ab385f71bea3c045a98b671e791a1e0018f390d0a000c6fa8f0104da00ec0409121116e000c20c8961271a1b5479e468580063ce46fa8f01007609b4340c081224222dc72a94e31e75181e35c956a874f00ec09c848b074d146e054851a8bef112c2278e66820f092c02081072ced179e15287a107be2fc22edc2a507ba0aea2ebc8b711a21c5a2dfc4d1026e355a2d2c2d5187915be1f182872d9e1de4a9e953f2afd150689b80af006914ae2ae813709a2122c8cc8d5711ae215c294c1d704d60b5401e85a48a3732cc08f43a785aa443418b83a710290ed601c869906da09b40428e311c9e20640eb886b0769057609f815c8a0f0f9c2c944ff8eb643ec25e44c38ef242c225ec56f1fbd12569778506880b0a34aa043bd8ce2238c96843b5865e5c245fe42c7807a075c197826b0fa202a43fa402184b244e435e93770042)))) (q (q (ReplayFast.packedGroup 6 0x1bc064852b038601b403581c9040e56cc3d2861c80df01541a6804100de0814103839b0746071c0de806d0392085c430901880df01541a6804100de01ac10b81c11f8a072429f805e83e7040c01087c103e610a41258318815f1294057848486330154020806b01d60b6e25293c083e7008405881030f82010402a8667088a172414680a1049e0b6c88483a307361244a9b815104124f3c80c41038162040c0f985070b2907ce01080b10a2e040c1f28f81009a13342e4872b008201548428445085210b41a680a1092207cc18c80cf01d600bc06a8379021208345da41f383e60082295c0e700c24ffc7e2451782060f840584103804202c402a8667088a10b414684cd09e20814103839b0746040c0a844f1804202c414682be899b1f0401041f19eaa07c47ae415582aa1ea42a8436986d213343e987d91685133658587cb1619130e2759278898324547ff809e896b083455f442f8ace1564775441d8af63bec2b18ef088072b7c34c8dce87ef521c3fb43c7967a2d043db8b3e86f305441bc96248163008414780b0864b0c946314347981a30041a38c0686470c8c7a843bf892202ca1daced71e490e163ff85df0fed025602a834d00f63a0c03d8094853f0a7c1c287d90f8e2d121d8d10f1e490e1659e87c316810da659f8b3d0f9e2c221b1cd0900690d6e7d29491200d0d5e276891c869b1c4c49443498a2e47743fb433d867a312c62e433d867a0d7c1a98c54867b30cc1a68c38853f2c2458587bf161d0336066829f0c1a182459b432586b60d2461a42bb95ee2bfc1a6835f15e908863ff879b23b9085e0aa87a9039105561e583c70d4102c601087c102b202c4010828302aa0efc33841fd89e204220f9c24b070902c66e980b106d23c920d2d48d13890646015820e82ab1bec43993c72a9504163cf85890ff902c601087c1016201341668021050602843208dbd02aa032c80381050b9206440208055049612440d29205041e416c19d966310e648ec15b819307ee07f42148d09120e07220d2c64126ee00bc01583f70852199c48e95d483230414058804d0321064e4c089c9138a26644cd89ab0c1a06945c04191833205546de8021077e0642082c04d019602c43209377059a008414188e3020a064c0f982492b66129417285510d361e7c1f782ba83e7008414195870ce1072634e84070aa1064e01082830ce2416caa5824b013d041601082830ce205546de8199020a0924aa5819195620da47948e390172058c717410582aa36f404f833b0df641ac25581928197008414183b4816319049bb82cd00420a0c05080cb0dbe13bc082917302fe06442e48667039202c4167833b10e61e940fb869d0e9a15447988103080e0d8c09981371c3107260bf84ef00f64ddc08496251f4a07cc10483390392107415f41918c824ddc1d8833d042d041606584ef0dbe19049bb82cd0042056411085c90cce48cc3d2874d032202c4082833b10e608243fb859c83230084166815904420efc01080cb032219049bb815909de0b3411092330f4a45dc084818d061601ec20e86df0cce374c14182bf11f20c941ab43858082594a1abc36915862b1c56287cb1e6108861418385080602c20cfc19f18060d5c61d834f18ad0646152819104410d8e5d48b8906c62e8219ec28305e20cf4aa582050ce1085e141867111c6244c10b82be883b092491c8206819700843e080ca876302c43209377050619c4471809f042e0a940be83b0842f56cc4659286816319049bb8283003600bc05680b1041e085c9fc82492b665a643d340cb8042056406583bf08070a0c33883852a9609248f743bf850617241028873057d0e163058670819705646e980cb06d300841418ab3076a2ad41b4834f158e232c55b433d854a0efa0cfc3cf186e300a065c07b009a00841418f29070a0154125815901960cec0cf9663063e47bc19e419f82b2374c0c9c4910b2a2eac5dd84c11699032e0108041049601ec3209377059a0a0c05093ff013e083c2e4802f09e24eec08681092466067c1e186d30d9654e406580d103250efe95c83bf056d0ed615292b9077e0aea1c2c5650aae3b4219ec1fd2a9619c2191d5530c590bd65ea8bdb06b62f6216bc5d7299d08f62ca84ab162507ce7d294910679064e2ca879882f30c14254805e82eb0cb4951409589e2491a021c16b025a010a010c04d26be05d40c9817900424abc04a8e9f022a37da0bac175012a395a0bac0211a3a05e40108193255e02547928e9f1bee2d4c217840280434d7c04a817916b63d2c0c98095004237dc72b8e9f24a23d1a010c0951e0602540bc8f47032637dc010856d16b60bd4143826d03e616bcb6786711ea216743bf817483e7025413681d7068a064c7a3803b25f6206442b80ed0c9a07cc13681d71e8e15b401d92fb102e2354425881910d604bc24893730916039416b84230a1a30840db82650fa608f217ac0951e8e064c6fb8f2505aa122c07289bc8403205c46a884b1022236c097816b08b20c8cab24193812a008476d4095a6be02520c1c537052a1e4495c4095812a34740bc80950326060c95780211c7639047188e4f04022d4c01d8115103220442bb832f10d63f0c1da41939b56060e0bc8095255e060c0c98d1d16a65a9c1008083025a3bf2100c03b221a2ffc03f419382f202540c98183255e) (ReplayFast.packedGroup 6 0x7e479241c9804207240fe4205abb652548c041fd83fe37ec1028e0083930b340378021033e07fc0fe8f610d62113412e8f531e0e04d40e441fd83fa0816358952883ff1ed4aed87ab208a52548c086c306d2415c15e41fd9eb23c3479781f9a21a3fac1d6419f859a1ed4b6c819e83e7116c0eb863b053609ac8c641c98076551a0cfc1f303920f8c0109045033d07261f1828703e600840e441f380de008414383e30ce254f43d58ff103ed064e09e810a80df0104141802100de0f741258193060e0ae20c9c3dd07d2064a0e4cb6b2dc22a4a0e1cf4b0d5a3d3a0cfcf810b2636620c9c24b02a906460028f2282c72c241af8afc82ab14ac8c741078e920d6a07ac56d09c1009e3e7802681a33fc426040cb8882480a064c26f0cfd000e6cb8002818f11242fb40ab888602aa05dc67b199102c60208b72815f0c3465f409f88b647f2049c26f225100860498021000644044898d52812b071c0394093804201be14193fa805347c44ea8251013d005e90e80f880070084141864d0006005c0378029015e1dc43bc80950fd20fac04992b90562547a049c0950006005c6ad80af0c9a000c00b806f00521fa405d8667004201041f5828301261a8c11482ac812b02bc0108283012a1934001801700de00a43bc87770496526c11490a7006202c204ac0210c9a000c00b806f00520a0c057877904960adc15282a111963c8c79f8419205208e419d8094815f02bc3268003002e01bc01480210c820a0c06493770082092c3e080930dea1a7c114820e8177089415886a281671b143688788815f02bc001801700420a0c125949b013e08a448a80b197be3cfa057c64d0006005c0378029004219a412582b70542106412580b0812b0d1c17a83250c0631641a78c3e80df013c6c5402980424e5c01080b3004210b4014801700de1ea438787a527f20254057866b0b82010432080930d3e08a4117820f0dc6106491d40af8052005c0108641015e1e7c3fb927f22ee1a74a4385f30d8a10645b28b611a5902be01080af01670a0c33840af802e10640108029002e19049bb927f00661e949fc80af04060254216931a81633fc411c8f3e815f00841418ff1002e000c79f82b7054208e2050c33b057500a6010828300510256020824f03f21504ad94029804200a43209377002e0104125809501420fac049869f04524812050c021002e00a4338931b00de02547d2864126ee02ec12584451a52000c15b869b1e46067c19d8dd302b22df479f4095804200a432093770176092c338801700de34a4001967f0d36070c3f5892108322f7425580c680c3010418282f304824ffc030918e80df190493f4029802e0084001864105064e5c338844126ee17042e4927f204e010412580bb0b32040c014806f01261a7c11485f3045e083c182841900c248ea049c0210506005c083406f960e3d12014c9150e4e00a41cd8f2280532454393819e802f008432680170052369c2f290a70e76190452393770b8a028403782e50f3e084431391f10dde4ec46bc86dc80df19042f28a47214e4ddc2e2909b01424c640ff8c510fd257e411082510422128c8c34029802e440401040178c9a369c00b806f0daa008404a877725be1e0c957900b0ed61df4014807909c601541a680a10dba128492e85110a9602bc82d9151012502be320806f00aa0d3400b80950ed61df401080a10dba128427186d50052497428881550a96017c0208fc5238e01aa04ac01708824e5c01040939486552c4aa8f3080df01541a680210082005c957844101421904141935f1a3a0134125908301764e5c03780cb06b634a40cc911f2632166c930802b149a1c7490280410056083c18f814f130a064c74081211bbd01be2208641050634748f19377019234a42e483ef04920284177831b09ce3ff400c8190802f0084058804100aa0d3403784cd0126005c125828d0c82027c8f7891306ea1244aa8835724ba42a200bc02106aa1674020828d2b0a01541a680a1002e1ea404a80af0dba1284a2b40af851a0b743bf839b078619da00bc02106aa167400b824f00820a34ac28c8b00aa0d34050830b0ce21dfc3b686dd09d602ba00bc02100820a34ac280550142101404f82dd00d603ac82f84a5002e0b6a049c021016201bc1aa84cd0206166405980d1060203d4596816300d212ec254847b0125058e01080b100de0d54266810329b103d606882f10602133402a80210082571a068c02104960084058806f06aa1334081859900820a34ac28c8b00aa0d340508405013e47bc18582dd19d201ac0688671072a07f425a40b3804202c4146806f06aa130204ac6410eda0cd41ab4093965a03d4555406f80aa0d34010804101620a3405085c900de370404a84cd01263fc42ce824b051a1904b4e84c3277600ac03b820f041a02cc1c383be81270084125809282070c8c20e842f20423bb205cc0b91cb63b7c0af8ea2817302e471d81631c61024e01080b1051a01bc6e080411f0217240818727099a1664050809503ca4d7c3a0939717da0e3c248820d16f62ee44dc8bbf17761efc049410389e2092c01040b3851a3704320969d09864eec015820f092219d45218395080602ca037c0210b92015402080b1085a10a43339085020607cc037859d0a2e1cac0e1c3e5070901be2e48055069a010414680a10c82)) (q (ReplayFast.packedGroup 6 0x474b02826311f621a443294b92c5620ec48485b10b6a1d5426f80f70d2622440b893ea81e70a6c3558633089e531498e88b7116a002c432881d182e099c0798098896b001472a44a984f216ea251c6b508d10cf63bb833c891353f48328b5126990ade141877707da22143ff892f056e1724b6e872a83571aac0d544859f9e149a241cb530c76589a08dc11b1c6111ee84a846888af05fcac7442f8e2a1aac31996290cbe17f43a790bc87370a1c1f2967b085e524c1cd44458d5e3c2219ec3ed0b1e1fec3ff91cd290a0cf2217d4892dc2407a213d1cd1da61de41cf441fa5ea4534314441d8a420d34273440589165c0a1fdc12309ae0fea00bc75f0916005a1e6c131079a0122044c81d01110ffe14d9140863b448441b831d25f50cee19d88d687f718ec138832f083e3ec21fbc279227d0f9e0048096811305ac1f38088854700ec13d82a30f090fbe01d85a0873318ec1cc43a3850e1de41fb83a287d718cc14d826f03ae4634006919c87cf1a2c9c443cd8eae1adc14e43cb875a3cd21e1c3f3058d0ece2ab94cf14a20eca1dfc27f09de05f468694ee834f09f40d343b9ab420ede938923682f704ac1fd817a86e7135c31d852704d621ac20f887e853334e477e421d8ebe09bc0eb803d05aa04dc21888d720de215c435888f1a7207bcad483730d6e087414c873e8113134464c401b827605fc27790a11b264ccc1db801b1f4a02242a8842b0d3a179406c43b782760f8c142808d057e176c214962c87674d9c45b43ad84e6109a1cac03b11d6503a1c7cf011a2e3cfa1c3ccdf1dc10e1635a832486f31aac95343759cba23f473142518aba09421b4c17301524d6c244925886c70084700435b85aa04cc05e43578aba3d821aac073168e544a1a7c0051e750d1e19683cc867741bc69c43358eda19d2199c6b322950ca67fa91f11ffe3fc49d343258772240421190fb08bd0c8e38c85b719850c6e2278476863300147a04313832a3c12183ce5d19be390217ac0051e7e337c78042ef800a3d0a176c48b0ad20c4a173c40b284e0d8a103c455040d03f63af83f309ae4b0c401889f119e03f2170c17f027a073a16ec58905b7138c0bf8dd901b2152a127c569049d0aee002805c8563157424e83b307e6134449a9367113e23741ff86830a650ab609a81331e4d0aa68308082809311642ad84d127ba01244678633193101260b584d127ba04c446788d9103a236c64c884d246a50ac04c85370c6a06cc0249331076e0bb2144c6b51905097635a82518072302a127c48b0b7d092635392a683d707ac45b41a18296163c3bd83e7039e58cc3fd83cb0341090607c8f23022e3a7211cc19901722b4a117d3bf1022430a038c25300e108960cc8ac8844300146fa42178902120c086420787e6569a102c2951a0107fe2c78b2a8327163c0a583e703261fe49cc41a782724ff415441938b1e1dec0d3417d82fa0ccc0c941f9896e57420e1c1c31eb907ae005963e838716dc783419f800a3cf2081c545113503f6289927d0a1501e606292710a15010e9af80431e92010c03c802101fa070c3da819f03fe3ca46fd8f61025a040a0e1c0210086067c76f8dfb1ec23a8c08a810380720b8207ec0431e920084021819f1ec21ac43da859902062caa03cc19f1dbe010e102844103f2159c07e80211e9e1e4c22b804305121e549828e9e80871ed40cf859b01fa07e43da819f0ace08140108f4f0f26081c79283d3088207ac0e1804300f207dc59840439bee04b472b8043109244844c681811e05081e0108f4f08ae1e540ff8e9e840b07e407e80211e8e13447a787930ace013422b8e5702d60a6c87e41f981fa067c76d41f78e861eac3a2843881fb067c07e87b50b36158c59540fd81fa0084358935f1c0103f6026819f03f203f410287930882112c2b1819f0f6a081ca22844b00423b3c23288b72242443475e828304e207da103c7930882158c0cf87b500420a1c3f68b8a840b158c010844b1dca3984232816b024e32d20ffc59b11c903f635886b903f2067c07e87b500423b947308f6703fe3cbc021812d109244840c0898d1e1907fe0108d8508821e0c31195672ada3c34322902304da0ca490f81451d5107e60cf87b50b3207e42b1888683f301340cf802103f2112c7728e611eb24fd40b5812f196907e60cf86b900423b947308f591ece00140978f4304b2204c00080372482038403841f78fda30aa0cfc04d033d07ae65d95db18d1072631d85bc833f4d7c0fc8df703f200840cf82cd00de07fc0e487b51bf63804358879303d608146f582d518a60b9c16f94850efa0c6c0fb41eb9bf638043c984410f6a37f41038719199e52147ff8ff118a62fe40f58cc683ff07e4166806f1bc107e6010819f039207e479287b5059a01bc7818f491cae3d3c13b879303fe157c1028217082a3ce48aa91ff113d085e12c8f031e4a01d4a2482d50266313404a8b9c83ff3d240108f4f0f26116c78181c303f907e6010819f03920b34037821700424fcc0cf81c9059a01bc2b181ff03f200ec1de8f2e842f396c7948f611e0e084613b96f32219081e3a187ab208a414a0ffcf0d03f31ac43c981f883931ed43c1956702960a1c1f1957f0e8647c40fb419f839237dc0e4819f1e9107f631d829b23ee244434941f983fe2d020cfc1c9059a01bc7a38f03033e) (q (ReplayFast.packedGroup 6 0x131c0608d57295211e4406849e85cb0e4c4f4865e85c337f4079c1951bc1030e002805b1bf237d406180f316b612446fe81d30916380c3ab8719164a5264591417184e60c9207fc6c10d9a174497a40f380b6030c0268dab089e37e470086ab01e60a6c07f8dfd2cc210546f081bb1d0a508207fce010d56339c0268dab089e016c6fc845d088e0b3441185271b8637840bf84ef210e0efc19b80fe81e737d41f9804d22d61aac1f18dab089e339c166856928b646dc45b84d713b2370c17094ef0b12029470188450eae59646f085af077d030e6fc8deb018638040268dab089e11dc1d686b71b8645cc70140c39bf21aac6f5804d063636aa02dc0c300b605c407941eb800a12ea0b8c03f0886022c13480770d7a18c4a038367062a0d049128111123201340f5828916b6110c48c9407007e0d9c02685cd02e2393c7188b83065e2c0a0b8c03f0886022c134922502222464a038367089e0b9474a81711e550b9622782e523ea139c75242e5aa22276441b886510da1ce47444289800a3c8c72a854f1d3907ae76780f917e62d6c2e68e7f160503ce07980c3009a016c2718dd5044236ac02a8b5b089e18dc84a8dfd29f21ad445b88bd1172276440488c703d6380c38c828905ca197c3ac8deb04fe034457842e58b5e37f47018719009a36ac22794f9117e213445c88c7212a3754125826913d21964068966d01ca0e8426597031b86126424381452d16593482f8b68851337f4309860f01ca2faa0f5c44f29f222d440e90b70b02056c1448099052a101a079c0c300b601346f082211b562d6c2279095032a37f2061c0f326b2380407981eb01860882160c24b008201ac16080ea84270c0418282e50ba6472c10942c184fe092c02682f305e20f8468f40c380b60b0402d804d212a4fb445f884d1172231c45a881d117a202445b8865105627646d58dd500aa1aac125804101ca0e846e180c30b5e1394b4540c39bfa18cc32d874f0186380c38c861305df2fac30740c3828a09fc1f285812b1a0e7c2439003065a030ca8041eb9c02016c0f5822105831054a1085d5009a42546d593ed117a243c14d8c9683d701346f08dab0a4e37f2079c04d00b6138c07982c100ee00fca0384430d12022c9128919087209a4088863103d63aa47728e610a9e3cba0f5c04d11be07ac5c142c19c02016c02690951b564fb445a89e9053608c640e88632bfa4e720f5c29b0d5618cca6281eb263903ce0268221280e0bbc0028e5501e63a72116cf43009639820f0ce4105aa393a02dc583059a08b402a834d00b644442b3855907c610840a580e701d23f140e7893d2d3217b402f82310942151c0f082c10d49159e02a82cd0082092c27991752c39156602d822d16b6435490b855f0ab237846d58b571bd6380c13c844f0eb2159a02dc22d00aa0d34166858321aa016c20a82592cc250842f484af07ba06240e790bb02960f24332405b80b6092cb0d90d50b3637ac7008e0313d257322cdd0d5242e14941f685b10b3507760ee949b2cc64ffa2cdcce519c236ac7008deb1bfa03dc6e1405ba1aa37f411682cd0d6a016a121c1550496010416683e9227a0abc121961c82ab092c02082cd27f655c40aa44a986022a62116d0d50441016e02a834d0b0617e42e6805b07c610840a582e101ce03a40e78189127a0d0c7fa82bd045a2f7a1a1c14b27321deca1a893f0685016e2c1859b21aa016c86a83ed0b623804bb38deb1b8618cc16a84a911fe41bc41688bd097e558a2d8c583212d041612c913907da59d42c49637020a0a84391961c8b4358f4798405b9bd6380c16a87590aea312402d8cb88b3743546f044d382560394245903101ea0304269938b29510ede24580e5076e047a1f3c3e704b5157e149855e852f0a5c04b41d387c61b3c08281d30eea2d922ccc57707dd15ee0af96068ae3113c386456fa0ea03e22b3c6632c79074e2af83e30d9e16240e944c78916131a1c2c273070914a6294882f0f75158e784817b89160b54072817a8abf0fb43cf85890bc1156635a86b71c4d12ee25d855f0ab21ad479a8e691d5e113c31b84ea8abf3cb47588e6b0ab70e840af832f0fca21222acc5770ab239447348e33032a18dc436832f083624122acc577089e119445b88bf13b221341d0886d1d5d12ee7848e431e2a12ec7454557889e06522a8d0a30cb914663bb858f0a31153e22784ea8a8b0b746ec817f08ae0f1406c854e897f02a408e84be8a831a6482340bf817e03848c245378bf6535c1fc450b807609ec28580848a570b5426b803d0152122c03c45278536032228bc3e12d45144e91393ec8a230eb475243cb9eee0f2c757450b89f658aa283c4ef0871101e3cf90dd0d4610cc20391a889e3052c14387832afe108449f8d50897b0a1c2138779097a5b3a275c32f09cf057c3f2881f25ba002c004976104c913960ad92b689bf251494f4257888210e427284930d8a1bf48f44149865e09ccb6d401f888605248328f990b06138c03b8bcf003e137c12b44e18e1e0b2a26fc44300ee1af432381491f32160c83282c1003e12841ed44cd829653f2261d1670002302a260c44d07311226806840a890b04fc2c18488833712140cd44bb889e05c60af81708743057c1d044b784fa43e21ffc63b07fd05c643894f881ef02a414d86ab0c66113c139832f2b9a) (ReplayFast.packedGroup 6 0x15940268dab044205ac5ad92bb1c0106560268dab032a424c0da96611be906560ca8df909a201346d5844b0d5638045ad8df507e63b248aa41b59bc206546fc84d1009a36ac22590931bea2d6c7008351092218cc0dd81d70536297c8c6419584b206d46fa9661032906d60268dab19c6339c8498fcb0d561adc6e18e011c0604fc8bd913928665cca0cacde1009a36ac2258ce319ce2d6c70081711b8613740b983ea82e3105412c813f06aa5084a7f85e9095d05968b78567083103ce49e82bc81e3001402680f91caa35546ac8f3b03b60f344008f2281870514a6d8dc28093005c06180f101e6015422e804d02e20594255859512da01248d6828122b6044457580e108c222dc45f88d1109a06540da81e30cae10c20f1c9350ca20a720dac04d1dbe396c3278ea310020bc479441959cb23d4c9228edc809311742ca84ab009a05c42e68b291faa39fc5c181c302d62b3c0cc819510021ad435b8d711aea0124795419588ca22dc45a882b103a422491a416581e601540b28191a35a0a048ad81c527f5059601f9409034601340b28f5d1cba3c24795821d1ea9059602681710d6a05920b8c44b089e396a0b2c11f007e502422f88b706260a640ca8efc823f15a42ae8f5281e7110c86a804d244a2464a0385cd033202e45688e7f0aee2b3c28a8ad70ca608e2078c0171bfa37ec35a80f11bf203cc08f827f09220d4457482d712ca194449a411f9bf20e4c1a882d681e3005c6fd8dfd0d6a4e0c45f884d116a20740268dab0aba030c079824b01e237540b59389052a047c13f80e5036a0f3c15a411f809a36ac35a80171bf637540b59383117e21340f18dea81e3092c6fe961b01e103ce00b8dfb1bfa157422580f281e301548ad80e10496005c6fd86b5270622dc4ec804d1b56339c6f589e90c6e197c3ac8e0307da163c0788e0101ef44e42b340f18d6a4e0c45c88c7116a207445e890f116e21944ec855d089610bc14d84cb22664a7c29889448187005c06180f108ba106411e804d018e03c401f9409000a3cf479f8f3b1e461ad412740b1850202c2078d0d501f2110c01f845d0832013400e8367244a501c045811104d207aa061cdfd1bea37ec02686b5212636aa012c919050246b4125803f00ee502419f802522b6016c0e3909e804b092c0129105041e171c0b2401d8502092c01f807723da01cc00e80ce80d70394081405d807e05fc0fc80d9229d016e2149149059a01ac07381c7038a06e415a82090a96342416540178186016c078804d023e598417085f901ee017407c80170322200447e817106ea38c435b882282e3076c00286b71e89005e08f966101ee017402682e1235a044400b405d809a598417091ad02220a04125803f28120cfc972805d07e615a4118845f02e20c12118c6ab0d6e4fec24d8d8907ba090a0b8c75f02e1076e85f80051d39047e07b91ad02220a0412581e5009a08c42b482f3023e20042488ecf1e56393c6a68d492a1e0644072844f091622dc45e88b900aa2ba456d921d11a220ac4638beb0ea61d7432c83f509a5047e2b491ad02220a0412581e5009a0c04248831503b638ec72e8e3101ca122c08f88d3118e1d84b818e62862b092c35a86b70ec23da20edc44f08ca22dc45c88d11056231c002848b023e40c45748adb0a1a3a947408e9d1a42349421184d50eba1964072805509a62fac0ed88ae86033b3c727864f1d290bce07b8569235a044402682f10ebe0e1472e42f1a74222dc46881848463246414091ad049600fc166845d281202c420c8055069a456c8a481c7038a06e40ee961d056a0f2410440f781ee59841a740f7809a39648d681110502092c07b8edd2122543c00288b5117e3cec426805522b603840db81af079e057c15a8ea1052a20047938273046103de7aa8d691aca013472c8d6b123210a414091ad007e0b34292845d28120cfc79380b11d42106402a915b03ba071c07b8fc507fa3d62078c0c300b60bcc180803f0d12001478080f101f221440bd8f2310020bc474e40f1809a00fc34482e1059a50240788569060a11a42d086ab020a3cba182c03f28121a2479183f3009a393c17088b7116a22749d1849903f2233474a41f9807e50247be40f183f21adc3558569059a04dc24581850922234c41680f1003604ec9048f6e81e300fca0482cd01e20b5401e80c501523aa40828eaa8603030c01f82f30d12016c1a742f38186016c2e682f306020c1418a8f2b1dc23c2440082f11d490c562b48315050a200424884fd094622dc468848b15d2143432c8b1c862b15a40268e4f0aae3bf2182c569060a158c7704305853222dc25142998d6a1d7c1a289d907ee0a62180c03f28120bcc2e683011e563bf42b485b7165216243c58f310eae2ce2180c04d060a3974227856906021aac35b8f671ed245cc28843018602504a182c6b503f10c064688569030b122c0c242f3809a39647ea8f551e0a113c35a885929f10bc601e83b685cb04dc7848ea5007a0b5426b80a900f10b86224844f1ca9030e002804d00b637e46d58df5089e15a40618b5b082a3804a1086330d564fb42ea86911179030e0028df50186016c6fc8569009a36ac2278dd508ba111c2928dfd0d6a538c85f88b7116a22e46e189d9105620744639087285618c417081e505ca0d146fc85691baa0d445f480e501ea))))) (q (q (q (ReplayFast.packedGroup 6 0x113c1de40e3802e01646ff858301c60f8c0a584210b62073c34c8189157e15d41a18f6c81c7005c02c8dff1e1600ec2d1844f1e5a09dc88682d5102a20b483180170aea12fc7b68ea707da16c2055c01700b237fc2d180ab1ebe15741f740ab802e01646ff803b0b062cac2ba8f6d07da16c4753869922ba2b0c40a814b105a3cb416a84be80b3005c2d1844f00b23b8c0028f4100aa15dc05580e325b646b4140824b22b622fc08882bf01c22134b0740e3802e3c2c2d180591dc6113c05592db0c9e22dc753882b10023cb409887ba8157005c2d180591dc600fc0558f57244a022c1b39407022209a4796855b1d4d016600b803f00b21a2418c405980b201540c8801721aa3d5c02c8569007e01548a48f6528123cb42d18f0b0922122c16f80c7026e0b5435c8b9718863db409d81bd0b123a9c5e881731ebd031e7858f2d1eae124424582df010f0b546224059802e00fca048f2d21aa3d5c22e841901623c2c2f784910916169200bc04d018e03c400b80591c7615dc0438e5d16b6144c730405980b203c41258d11018e015416680172cc213cc8ad8e5d01ce1ad431b80e31cc25a64b35917b1c9e0bf473140e3802e03c4063805900aa456cb3082751cba1ad407384f304963444020844d0ec639640718e5b270622dc89089d9096e087ca5c8e4f00f65bdc2d7827f013a47bc35d40e381e2005c063805904960b34b0d827500aa598472e86b5089a1d8c72c84e30c6e00e48ad80e109e6092c68880411c9e088c25b81331cc62054890914321020fb4994882d116e16bc2d8961d2132117c718900722fa284425f40c781e2031a02cc0f106da005c02c80052626448445b80c9009a0c1c2bb8b5b27da3982064c04d1ca9016600b80f106da09ec01d82cd00b212cc064804d0bf209645ad8d0f1a163444730844d0c661aac07183e301ee396c12a8e59029605c47188699043e0d2c8a98819135a26740b7886b0752495a07bc3e304b210545a3805529de103410f85d50bd22064a2084af121e21ac14a81890d1e548c3c8834681c701345ad8e610d56344420a8e4f0bde07841bc8223096e396473188150b1e05c44168e31097e3122064c01701e20db401d804d1706397407b804d1cba1ad46858d0f00aa0324966886d052a08cc11b823511f623fc8bd8863118e23b473183d70e3215d407182ee81ef1ad4026827b089a18cca5c82a320de22f4b1e8fa12706398c72c8e5b07da16c408d4059802e03c41b6827b059a01f407c804d05c2343c6858d111caa0fcc0b18e6102aa096489c863703ae016472d80f70d6e398c8bd92e5052a0a84149918d1f8a1344b178e5881ef15740eb863707e609ec01d84690aa24b8445b85b90b66137426d84d92242276443286bf010a197c8cd81952679016602682e11caa075c31b825907e609ec08280f70d6e398c2c4917b22e6016414a8e310b4e396207bc04d1caa0fcc170827b007611a497088b722422764042865f09f603da0b1c04d1caa0fcc6858d0f06da09ec01d86330d561ec472e81631cb615749c18551236e22dc2dc85b309ba136c26c912113b2219435f80852c56548c92b819591120ebc1ac833082c71aac319804d1caa0fcc13d810508d246dc45b912113b2142c07bc0f71cb1041602685690aea396473182dd2cea0a548e8821e81ef160c16d821e81e303c4082966101ee41d400b40f781e2041400b8163032a067c02a834d049603da0cfc6e71dc10656227874b1ecd058e6c6801681e304141668017037606540e88259082a18ac0b1819f000a3c1c07885650d56130a0b1c1eb2626448445b881920de00ec5ad844f0122590c0b181f927da078c77241f98aba047c7b18edf02e206820b1d643089e418c20a8b5b08ba154c2ae811f076a0d5c7b18edf0d5658ac1f68c1300ea41ac0b141eb800a3c1c07886ab04a1074600b81bb032a113c0e8803b2626448445b94f90e223d720edc7a1127907467838f090aba09720ddc017032a07440ca8105002e113c0dd8b5b03b600e40409121116e58f4002844f1b1a03c40f1cf6f0c6e366c17c41db9b1a3b920ddc01703b606ec01c8081224222dc227964329f23da40e98d8d1ecd076e1c38ebc8377005c227807d0072590c0409121116e53e47848f690abe091c7b34195802e01f427c4105832a041400b80051e7a06ec2b781db000a356c125844f0aba36347a1913904861184102918083b700142b88f3e837709d400b4105832a0b3400b81bb0ade00146c68f430496010422781052c363d1479186b70f0d06ee00b80050dce3cfa0cac155002e00140ca80f91e02067eb539312832b0014780803b04f64c4cb2188191e8a21acad8967482ab0bd400b40f19e022d6c786404982d64ada00bc017032a012401f8689018f013425a4017832a012400b81bb235a0444140804d007e1a240638259033e03c435b82b9057e0a541e7815501f215940b5923d0365055612c82b9057e0eec9728d8902a903c60cf8919088600fc34480f11232110c01f868928120cfc15d41bb832a012400b804d007e1a240cf81bb034605ac0028f011aaa356431b826f03b63cec1e68f23050a200411241db800a068c026803f06ce501c12082888377001401f868901f2502486a85f91e023cec10e8f22833f00fc344819e836b145c15f41958092005c6fd81951baa) (ReplayFast.packedGroup 6 0xbc0ae8dc303520da201bc0170882001c141824b00aa13cc14796611bfa0104048845d004254cc2c184e31bd6481415b8485005603447018dc3087215d438c832f0e92316a013ce031bea15d48d3400788ba005c0108007006e3c3401385770a35009e00b935f000e11741b14007800e113c1cc80270142001a013c0070982001c00b80270d621abc002844f0c9a013c7848f011e1e351420a8055257a103425284a10bc617a447c80870f460d2430a80392d9e120a003c01726be00dc02480270d62113c6fc8de11c0603dc110808f1bf6037c0448007002220a412d408f80aa105412c801726be339c326804f257a103425284a10bc617a447c80870f460d2430a871f2d9e107c9078deb0eca13b43a683730672370a024c049089e0e64024808f014300dc783816b24524ada047c049004e1ac4357844f011e0e6402a834d002e19340278f0901e23c3a047c049000a113c1cc8f00809301249af80168093012401386b10d5e00dc6fe808f1c05012600b935f1bc1009e00b803708ba00840138f0d08ba005c010935f0b323802013c02720ea00da013c017006e4d7c6f080490442105402a8ce7089e1934027845d004e023c7018043257a103425085d50536046c134826b194237ac2e1920f2acd009e01b81a3212a17e46f08221089e005c3268df908ca22dc45c88bf11a220ac463884d257a0d445f484990a1a1eeca7a80e509aa06dc01384c8811f005c9af8221082a0154673864d009e11043bb80e31bf605ac924826904d6032c4428deb0c86170c95e80c3201a1072024c01726be068c6fe808f1c0611ec0248719117237e446380f48093005c9af81a308f622d440e80a1009237ea050c8b5103a22dc432863b0536075c2fd92b704ce37ac0ad815f065a370c0a29332811f005c9af808f06a22c82047c01726be068c23d801726be0a6c31d844f117a22d4487881d0d264adc3c8815b02d642e46fd408784b2105402a80170c9a013c95e840d094a12842f188f906161c8c317808f069100de01b8087089e117400b80211dca0e6475e403788ba021c05580a1002e5b640028021006e034c2608f431eb23cbc20a910d027201d440a80e109160b541bf40d38076117400b96d9000a01f4326804f004213047a18d851e5e05c420a910d03523aa403a88150152038416a95b8806f11740508037002d028606980a108ba005c010810508c63d62082c4c101a5028600b845d0042034c2608f670d723dbc1f687770b1e1ffc0c987fb1e5e3e9405040d388ba005c01084451e1902ae04380ab002e5b64069803b000a58d458b8277082a3c8a069c01708ba00deb6c8005089e00847868f010d1200dc24140ab810e02ac22e80170042034a055c0870156041422e844f023e05542c9839908ba005c0108f071e123c3c3c987090cf22cc20aac11f02de00ec0aa416f88ba0fb400b844f0042551c08884bd055905564bb8f0503923c1a082c4c1002e110422e80211e0e3c242ae9383117a22d445c88f711b6231c0ff8f0f0f261c649ad87df0fc63a243a783cf09d204fca8a8521090e5324b818b4501c22e1c0e640ab810e02ac22783991e0a4fdc2b48f048157021c00b95330072113c2414087810e041400b845d26be0084055817502de380400b96d926be37846fc8dfb02aa37ac268841506a207cc2f7849105aa28620bac017015605bcb6c81748323005c220845d00420fb4b3a858f0eee304c3fd83c90f661b4c3a284930a3105d622e801700864d7c0108dfb1c0637ac2ae833c82df005c9af80f788ba005c0108e010d5e37f2055c45d002e4d7c0558091004237846fc8e010ad21abc3588dfd1c065b642c496751bd65b74248835105be0c82055c0172a66110422e935f004237847008deb0d625d9c70182d50b5612142438dc30bf620c41b24087815604140b780f7002e4d7c6f08175082a5b6403a8deb09220d44a24808682eb005c22e935f1bf60084700816f1bf237840488dfd1f4222dc45e8865121e18ec14d85fb228237ac70183e3097a5b3c3bc813d2a7a0e6a0b7c01708ba4d7c0108e01002e4d7c6fd8de12706005c9af88b710ca18ec14d81d70bf645fc1338deb04d2058e196947882ab113c6fa8df9056237ea07bc45d002e00849af8de11bea38046fd80f72db237ac8aa96f10bf503de00b845d26be008470084531bf902ae22780ab01ee041402a8415081a17a42ea834d002e1934027935f04b212bc1ee82bd057e0a54134811b88ba005c0108de123e6380207bc0f7020b005c9af8dd481ef03dc00b845d26be113c0108e011bc237e4a2d88b710ca04146f588230c760a6c0eb8dc302ea099a082c01708ba4d7c2278df928b622dc43280210bf6380207bc01726be1104a998485089e117400b80211c0237846fe8deb2ece370c0d4826b053647cc0eb82d50a6e58142ff8d3e8157005c9af822080b300fca044017802e02ac77185a32a1e005c0558ee300b2489c6ff40f1882a038e2068bf7081502ae00b80591bfe168c0028f41089e35f4055824b2cc2586c4f480392ad6418c07b81ab0aa63db47b585e70acd02ae00b80591bfe168c2278f0b007602ac7ab856909f2418a055c0171e16168c0028f41012235f402780ab01c63d7c0788f2d01ee3db40d08171032503de22e89ef16b60fc2078c55d002e01646ff803b0b46)) (q (ReplayFast.packedGroup 6 0x21e0438dfc822f045c2754155878a18f204fcdab0056027c0a6c4172d95027e015843b0cf605340aa96d32a2e382404f87832ada559c43e8ff10e86382c35683c6829b002c015814d013d057622d86a704de167a0aac45b1bea37846fe84f91bfe508c14d86a71d09053622d814d2da655b4ab394d10c86154c7e48c850dfa00b46fd849d02a905360408dfc813f00ac005814d009637840ae96d31bd637ec13581d702d6027a0aecdeb1bfe4e4c29b41559bf61c046e1414d8876545c6fa411f8f0611041f292c1084e0e8a005c0611dba002c030811f008a4f1420b8259012a11d208fcdf900c3002c0308dd5023e01bc2089360804f0dc48c486f9201a009a08dc11b1db1047e6ea806f0cf6042e20b803f04b2042c188411b8c923b7a085c073020b014c0288382804f009c2a54005800a0ec207cc00505d103de002822a81eb00149c240f1800a3c92077c0050af9038e0028eee81bf00147bf40d3800a3572065c0051ac103260028f4c818b00147a440c3800a3d42055c0051cad02860028d62812f00147a7408f800a3a7a044c0051d6501c60028f0280c3002c83f8060801701c4044800b1bae38f4779867d27a23ba2005c0891eaa01c40478089278a051c33d804927c24d7c0058e651e663c4c01b8f78811f37e4044c071011237549e2814d27c24d7c021ce7f008502268668070810f37d4040d1fb1bfd01c6022806100df001476d4061a1aa00aa027c6ad2259012621f8077007e0154209895d05cd011e21f9516808b00147a340439c763af429b8ece806f16dc29b402f800a3d2a015c0051bed00a6a99824b0506456c0e281b903ba3f1415a83c91ee9009e3398548802f0184155400ba78a051c21f895d07e64f8472c8ea11e4e3c1402582e2800f3ce4002c029009a002c003802708ba00ac29280170086398c0178e590c7600dc0028e55082a16541d94037800e002c22e801700425b64b3a86051c9e2d4c14a8e410272474a017c00b002e263422e802b0a4a010c01380071cc6390431d803b03ae09b40178e3b031602047188819102e215c435884b2336548c1968127000e13a42b28e411a16343c00585f901ca53740db815b02ce042c1d4814503c207ba017c191001500ae013844d000e396c0158e3b000a39540178e59006e398c358890a806f002c00b841500aa10342f485e30816128425280071a22009c226864d009e021c47c87a306921c7c30a920f0dba5b3c3b284ed1c9e1d341fd83391c6100be0058007004e001472a841500aa344400b864d009e038c4c6836d1cc600ec13692c50c7100ae0038e5b004e002c22e801700425b6430296bb1c9e0db401d802f03363964718813502fe13bc04281e110322054245886b105a031441f86da804f0134013400b801600a6003845d002e00840268e60804f001c00b935f1b55002e00b935f009a002c2268007275636aa005c04d089a001c00b8e5d1c761abc0058055005239647d088b9118e009c125828322b64b9407084051cc5009e02680071cb2005c9af80271b5500a60058055009a001c72e80170d5e113422e80210052390412582830056456c9728e5b01c23fd4731855d27061c643c988bd1172243c47b88c70fc60f3c15a8295292a1a545f58bfa8053005c02680071cba1abc9af8dab04da00a400b935f009a001c6d5802f1cb64e0c45b912110ca4434a9181631c9d00be0038017088254cc2428e4f033638c2014c01708824d7c02680071b5609a41438e4f21f2066c8908e31116e04fc24284e908ce4e0c8478f62801701340038e5d002e4d7c6d586af089a117420c80c90dda396c0058e591f4222d444e9161008a3f44013c36d04da1d8a005c017009a54cc005804104960a0c86f921a8017001c2f781e11881001e0059075000d002e22e80170042002c0178ee4800f001c00b828f08ba005c0108e010017002c83a80268017005c003935f004e068c02082210016354c038831f29664af2005c01726be03dc0138221000e0a6c0d1844f08f622dc45a882b10ca207404b809900160004004815b02be05ac6e18dfb0052096c6fc402989de005c9af8ce70506092c22090870c62099c19680ef021e17248f74027805e03e401380070082113c00b824b050600dc4c685c52202354c20a80711dba47bc31788e3264200a4b678ecf24560fec7404037805e009c77086af261e00dc1768edc806f22d440e88bd121e22dc01780371dbe011c1ff8ee6808f005c22080070506113c3bb86750c620a6c95b80970d26003429788a8806f22d440e88bd121e22dc4329121004e113c292863b05364adc68080970d2609c40058001008e099c03f8737138100be22e8007002e0244326804f00dd00ae02a915b069a039c0154027802e117401080070c0a0a0c125828f005e13dc6ea8dfd25ca0d447d080271c0622e402a88c70ed2456a017c089002e001c141845d00421814068802f00aa456c9af8dd51bfa37e470184f3006e1c242ba87191bf6071c0e580490f26109c5a24089805e0154044402f802e001c141935f0496001422e80f91c0a4b944c680d11c163cfc20c94168057456c00b828304960104326804f09e654cc90281dd005e00ac7e283dd03120ad41658f748113001c8ad80170506092c048845d00420ae415f83df0c01012600b8441000e0a0c1258041240a) (q (ReplayFast.packedGroup 6 0x21ac40e882d2cce4a7c9c380c3001e056c2c480be805319ec04f82530cf60114b3085830a8a023c01c829b03f6586c0784015812a021c00a80292a3a092c27b84910b0e122c09a90e52c360a6c0fa80d902ae2e3a014c4f7008200bc1258491091604d4014805522b602f4064828325ca0ca4061856b0e32507205ec135007209243538174805300bc33d8419000e55a42ec80530bea31d200ac087012a0b3400a951d005254648788f56805343c47aa91fb1e750056020802f01420114125801500aa0a6c05a80bd01920a0c01492e5088254cc19480c320ca03c407c8719201609c460440bd8c761a9c05e40b588ae05fc2d880b51ee902f613a8039011e1a6410f81fb21022044078874f04be09fc1f19646802b011401c85830496028406580d3005e0104292845b0cf6106400395690a8a45bc03983f300961764a1c8053011e1a641d2818901c2227c45285f5015220ac00a890f19022f845e9829b0c76114c05e81d90d2e1f14077830f02da23a206cc42902fe4d3406c8208810f021c01584132c81021e04a867b010e027c015408780565464043417581e209fc8a191310b5e0f42030c633007201820aac6330d4e09f488b40e982fe13bc0aa4095805a02541ca8ebc812b00b46ea407588262c42016c175005a0b340748195033606aca958417292e11ac12c8075168e00e423a964b04d202540e081090b5a021440c906f04aa0c247af41ab833606547a98f050356546c79d849d2a363c1420b96d904b201d415685ef08ea3c9c04a81b105aa2e620d5cf5704f606a620b825900ea2d1c23a964b012a0704282419b9d0e06560cd8195283213fa0d0c757064616dca4c8cc4832b06849458f0508b63d547a98f5b0d5a06520d0cf051eae345c7aa419b892254642c381a90356066c0dc856b03423d9424586ad193d068635481a0837306e47b6419b9e1e3c2c245819a8373125c7b441ab8b0e0fb4b1b963121ca10a499480f383ea03ca0d4d51903523d6c7828f570d5218cc908827b20e2044434c82ad07c65bfa0d4d51907da3c147aa8f57208e0444b7f8698834318cc13d82fa833f04d417b418b903e227c60c40e982ea03a421e9519005a005c1a88491031654ac6fe418b8cf637ec0c58e030d5a1e4c52e81f71955062e2aa8591163503a60168175031603a20cdc6a90ad6327a06cc0d924a905569a681550a9903a61a884911bfa105c23582591d0e11d4b258075168e02540e581c101ce03a48c08109203a31dc5d28c6118fa1f1c201418b9bc20d442488dff0bf217342db81818d4e328a0b7c45b07e622aca1c4005891603c40028811102a205c44e882d11aa05bc0708075082a001c06493a3097206120bac02d005601c4a0c8044800b00140c080f082df00143de80f080c3116c396402d805a13dc1ca806082cf032406294c1096d00b6016814d00e1048601d835a805b059c090816f02ea11043c1802d050e55b437e8c7a82eb13dc030818b1cfe3b8427b806102ea3b8a0c5c14509d219ec1f194050b62062c017858d087643a4b2b838d1e7e12b48228f6919623d720c5c14509d201ec33d818b0b1a10ecb2b885d0ede1e0424986d70c95062e0c580c882eb09ec0ba41958f2607f20c5c27b0b6e05d68d894b882df04840b384f700c205bc0ba8ee1088201bcb6995171d9e09dc099803b1dbe49dc76c417582ea08440784175827e1104274858d2cae2174a7f877d02e905be27b806103163b84767816f1dc5062e33d8191031600ba0c8c13f09d2163421d965710ba1be4249847f186244546ec91cd07da5ccca3687fc831703c4064816f8266411a090c16709ee0184090816f03163a0422086990322545c037419180de5b4c08d418b850e1e0c22083e3029655fc1cf8fbf2cde0734074901f2ad905be27b8061031605bc0178f651d4a10ec13d819082df05bc8748541019105be34c904701923d0475390f124f63d7a090c16709ee01840b78e8100de10ec0c596d32a2e3b3c090811a83173b8444090471dc505be0b7858d21d2534421d818b1eca3cac13c8ea50323487c8728f5c83171a648238ea71e8243c4054852d1ebd05be047819b01e1059e27b80611e123af40b7816700e2163487484f11e1605c68fd8f0082df3c240b880710b1a10ec874842101c200e47448f0101521a64a1c889f02de20ac8d784cc82cf13a4784813f00e2163421d90e92cae2174a7f81670df23c2c0bac4930dae30c42e7823e82e33c2403890e902ce3c2ca8c816f9d123c0493d8f0682cf3bf478084b72d0a50e20b1c43d004100de0058037002d045e08b808e806f00dc824803726be1b6406480711b22001a01bca5926be00dc01f8367170617340f0816328922bea0b1c0e5155900de221803f011609a494d836702c6011c14d80371e123cfc6c88f64806f116c31d80371e5a045c753403798523c0401b8f2282c703c405dc02f00e200dc064409f849a0104a8e9525082e0c44a85847500a6161415996af0e42539a00bc0171bf1026e9598e10802f002c0158017013d013e2bc954c802f010433d824b2a3a05340b182832da60afc15c8b4910fa21bcaed8295002e013c6d68db3199636ea00bc28304960ae415f83bb059a33d400b404f97be026c703804f1c15026e22d804b2872229c413809b02d6388435687190175058e6d5814d2a3a) (ReplayFast.packedGroup 6 0x1b400c9507012b005c030806300e101b6036867d1e010206143833480c700ec031406d872a005a031c127181d006600b85f900c2002c2e68081012a015420996ef0032035419380eb00c60cac9ba40198bf219ec00b80610122020404a841328465bbc02a807d001601cc03682451f4600642d486d70d8a124c05180bb1a9e3d5a05dc6a70c7d028e21d8d1b08de4eec8f384e90a1e220405c8ab0812b028c030801701ca02042fc85cd001619ec04a8aa72b6a17d423a81df0a0216147ff40a380c2028c058cf4106c23d7a051c5f9002e018468b8143071d025600b8061010217e42e6800b0cf60254ada80690bea028c066946d10fa02c47ab8f410916176458f40b18bf21a9ca70838e814717e42e68ff50199025604080e50bf21734556809510fa12440518fd4812b2abc35386ad1ed90206064818700e101e609c875f171a44c2030c061002e01f404880950506002c33d82cd0082092c15c82bf2dba12a41dd8d3701d6463a030c01700fa024404a800b0cf601e403080431dc101e600b807d01220254005806f1dc61a9ca8e84531db1018600580e300b7018400b40578b0a380a008c3bb2dba0042021d51d0496010402b403799263cc200ec11902be46ecad04017806e005c00e800b0cf60104125951d0086015e20b8311020a542a021c00b27c213dc6ea80e52a3a37d41a88dfd00b6020200ec037002e13dc005845b049600ac248806f0502246400e935f235a15b406486330086105400383f31722031414d805301e2200447e808f0b3a4b0c0c5405389161d7c1398c2506de3072021d35f0192002c037856d0916007414080a109ee12441258041012219ec01784190d4e015414d804301e20b0410984a90b2a30ba021c33b0309005e048801727c229640224037806e015c00580910cf6014c9af804722464f140888079008602c42b680bb1e8205ec79140bb81763cb47b2852908a502ee2b6817b02ba3caa058cf0b02e23c2203cc0470215014e27b8091012a0d4407280532a0e54ac02dcdf51bfa50e45c888a31bf62324b8597011c05014e048809501ca15b46f084f706a21244005867b1bfe05ec0298deb1c060f9402d841704b201cc02ec2bd2dba12a4075405b9bfe37842e68dfd2726060202bc0370016116c015806f00e24d7c245812b0ada0324319817b01e22004047815f0f7245944144053825618cc35487572532235c469906f105a599c32d81ed018100de0058091002e00dc022867b26be011c79d8f051eae05740858f5480933c047e08e88802b3cf47948f0707863a8a005c00b0122005400581a301224d7c04a402d80a60aaa00ac67b0506092c9fd961b05720fa41ee801184960a0c020805b240900360a382852655002e008800d209200b40068011087e257404881a300fa002c00a867b009200f67af8ea71f823d02016c011001a412404881a3001a01f40058011007e4b2421f895d21aa005433d80490c663eec13493c50222116c01684d10aaa03f43af850911ae233c83794c30cbe1a9c1e5402d9e7a3a8c02b8f28801b00f40d18091005a004400a867b2a3a01740068f5f1e823d94268863b02dd0176125951d008211ac20b805c801b004401e80790c66068c048802d2a3a13dc00a845b0176027414a8491091604d407a800d233202c4467813d136a52ea07acf3d18523d7205dc011007a01e40d18091005a547400a80bb09a203d407ecf2325b23caa07ac27d04a902ee7948f3d1eba50e4828815480f318cc0d18091005a547400a8dfb1bea45ac014405d8622549486f80532d5e0aca01ec0910346002c0168011002a19eca8e824b007a3d7c7ab8f41029a586c0c8927b1d4d00f60d18091005a0044a8e800b08b619ec319803d00ba027413f8295292e003405880bb09d201e205dc07b04fe525c04e81f502fa0aac64593ff0dfe56ec2e540b19d3a30a4752405d8122068c008802d2a3a01747938f23029a3cac07a92d880bb004401e80910346002c016951d04fa02ec058801103460244005803d045e017207ac011007a068c048802d2a3a137402e80b1853602c205dc14d035102c6008867b032201e679d8c291ea901760d18091005a54747508e9d029a47ec752403d83460244016951d002a3d4c79e814d23f63d72008c0910346017403e800b002a116c06280c90c66004403891ad067e0444047919901ea46ea008c05901e202440d1807d00161d7c3198015018a1554268848b026e00f416a8dd1002201e202ec0c900560054062805d0bba011202ec1a3012200b4125802b002a0314b0d805c801b05cc5bf9207001a465a02ec0c901e209f422d921f044612dc04780c31032204409f83ed0b1e21ac40e81cf02b60a6c26f405b844e0aaa00ac0910346005402e93e1004b0a2c01f807712320cfc0588025050246b4125841900aa0d3402d405d80ba068c04890e70029017604881a3002a01f4005803f08b650249af80f1019218cc05d868900ba001c047804b024a03f205dc1a30122005401f940901e24d7c05d417580820ca20b6c43318d9058e0b1939681df058c98d40d982c6478a069cd670041032e0b186de817f534401040bd9fd2008204fcfc90041021e2d78bde8053114410d4015810e025400a80290cf6027c33d8605019259840038039091604d414d827522622064408881520de)))) (q (q (ReplayFast.packedGroup 6 0x14948648507005a1e2c32380e509162d8c65295b500d251247fa85f317ce311c04391da80af37842e6805680b71e7c2c290c7041211d4214842b22ee46a4209869d01ba319202bcdfd0076380a021c56d17d212441a8804300ae37ec17b8df52a3a104c2e68b5880af0d442488be900ae092c02d85850ec205645d5405b9bfa380c0ba86b31829015e6fe85cd16ae328c64e86b300ad010e072835109222fa40058e01082e09645ad8b552c9611d45d28c77168e37d40ac815117225d0c6fd818d20be06fc2a196a52d66035c6308e032c320dda01dc6b3034100deb809191253100b63af8757006d005e0bd8f28802300440218017005a43c4058402d8876545a00bc0110086005c01682cd00c63d5c03283031e8100b600b815f022a03b4021807d0122016a00bc0110086005c16680631af63d5c75380651e820d847af84ef005a012c22a83f3025e01f4785803b25f648bc40c881102b621ac407920080cb3d946be951d08265bbca8b85cd08ea12642158ff91ebe129429f85850d4251a4152893d0199018e0058f6a806b09b40eb886b105a01ac132868d04b5005e008804300163dac6bd8f571d4e04bc00b802d83ca017200bcb5b1e82012c22a841704b22d1cb25807d1e1600ec16897428023010c00b801102be0454048802d087621f48788c6f08e6545c0cc82391562145456b8657042a3cfc3598f44805b00d4125951d00c600b479d406382be04542b6830309ae0c740d388491e4606cc13f8538806b057c01a837d1e0a0f0479d4035882611d42a980e502be045401a806b04f63c1202dc41704b201cc0a890591561004602180170122004421d887d21e231bc75582390d663a92008c07d00223a840a882d2805b09d410a4017808600b402d8063087621f463790f102ea005c7b183331eb9018e03e8bc70496547401c9077002e3cec4088815102e3d4c13a863708aa012c154889d105a212c277893102b60a54ba182b9057a029413f83cf25de566c793405b8086016c21d887d18de43c42e680171ec6070cb2a8f5c80b7010c0368039005a03b403e800b178e1244782807f01ca005c13d8819102220547a9885710d6207441684ef00b617347aa8fd515822cd458e810315da2ab40ac86b3091a0e041cb8f5b00c62c0c59c879f2b5201941d787311919016e20b8b5b04b22d1c0398f3b08aa02ea016c03925f6205c4258815105a13dc248812f0ada01f4072805b26e6122c13d84cf157600b4574406d8086002c0939077002e204440b8f6111aa01b47ac8d1b082659147a1406d89ee15b4245929909222c6c2c28f6e80d740cc04140638b9a3c147aa8fd526262cd483488110466180c44e943f0a463cea021c0430191018620088a31192132a02ec127007203942b6848b266e4dcc4de8811102a205c20d881d105a212c46a942b04b606bc0db850d00120a5c0574043859a010c0f2824b01ca049c83b805b1032204440b804504ea18dc4358fc310960174047815f01f60e440d680f904c20f3c14a908a80bb049c83b881710962e540628811103a0394125800b012e017400392ab1f9a056c14a90b7018615e40db83cf07a6422c078405d80f641dc40b884b103241bc31b8275024e039412580a116b601740ad81af035a154c2bc83cf01860f6c3cf84a10ff61d3c3b390ed0ee6198436e842b0b5e3eb202ec637216e030c4f7914305fa16bcb4580f080b704bc2b680e520ee122c4de8817109623540db81af030a4a64286830d031e05a444a40438016025c03880e5024e41dc40a8817105a212c5ca80c50086023c0af80a90af60df40d681210aa615e402283cf01e2030c3bd910a8087049c83b881710962e540628815105a2064435885700e209ec01c84ef0086011402d85cd005e16dc03580f1028a2b0202dc27b0016025c5ad800707e6012c154815b10f5010e0939077102e212c5ca80c509de235440a882d103221ac13d80e500fa13dc2b6848b02f6096c0db81af2532143406080a5001e0c340ad816907aa04241b5933c806b057c18e88490af500b612d80a509ee15b40ac81af0702541200cc48b02560394889800101ca499a00bc12720ee05ac2538816802301f40978a6a8017006400580910cf6005ca8e805b002200d40218f648023092c14182b9057e004425483d9005a0b0201ac67d1e81005e01a801700c2116c14d8039266e204440a881d105a0f9a01ac045006a263402d80c8806b00bc022867d000e024400b805b0192018422d867b053600d4078805d01861c6409380c30af20a0c06880e500c6023c0a28ac480c7057c91e857a80bb1e0c02a8283059a092c02084372d9e59fc08f85c90b825b742549335028a1cac2078d351a12138201ac63b002e016c064829b0cfa001c02a828300c2116c0968271022e00d406882c5018500d603d80a108820a0c0208777110a19d432282cf007200d404281d52389006600c80a3012a005c030800b012219ec036812f0ada018c12c841700e6038406a803b25f6205c42581b7079e017206ac06d00c60354a958f0a81ab105c12c807301c22d1cb25801700c2002c3198c7901a901b67828f5500da54ac7ab40d58ada04bc03e803925f6205c42581af02b65d0c74440bb80fa3a84ba1815b037e299404c40a3812a053400c8063802e01840318f0880db005c01d89b08033) (q (ReplayFast.packedGroup 6 0x3ef200ac0a1059a01040b2824b2271000600580011dca00649af8014803300040138edd002a00649f08491091600dc7718ebd04de17e48f285cd183e0a143ea8ece802b005400c80270002010c02886412a0e375475e8ed904da01847678d6d19290186a958ee129a2541c21e864101060e2c14380031dce034c38c927f140214f2028c0011dc600540008bbd0086006402884172c422d6c12c848b0aa601cc6ea8ebd2ece3b6403c916904aa34c476788191dbe3a04435806b14ca56a2028c019002a010c00085cd1d7a018402d8edf0c6e375473f8bbd00a23b64025802880c33b8401d8ee680a33b842098c890d663b9c02d82551dbd010e01380011db9005600c802700020054021952b1dc5010e1668ee304965474020864129a2058c14180d924fe1bdc15f85c1047640041bd8219071202f410740158496006402081e500020b340138edd008617e420b8c6f2a4a0c44a8596a1085a12442458051019e5acc00a970f063e05646e98ba3172e2ebc5bc8bb10dca1f6446040438002009c00c951d1dba3b640258ee10086193476786370ebe00a476f805b02ea1e2c77387190d663332021cee1049609fc3b081750922122c02182751ba9010e6108bd70c1a308a01ac6b305f5009e01a8026806f01bc8248ee0804f009c00c93c50222501c0008e8127a2046a013c00b0002009c7724035800243c40374027804e006421d80011d0243c4a8b88810235009e00c814d09d2006403d843b08721904000887d2a2e11cc8788553004e3b8c7708ee71db23b7c01c82750e3211540259155093a018444f88a32242232404280b70989009e0008dd48033000403740118c82021c080828d01dd000601b80110002009c0a8814f0f0600640488043006a497c031800b002e00e475492311e85018e2bf90352dde508c02a84130912129423686c30d8a17c417f87ad032e514a01ac0190022009c02181112a0e01d2013c019004e4f14021402780220064000804300c6009c248820d001601a2013c43d09c600d40134063800200640488199001601940318ab0806b10f43bb858b0a3e00d497440198022008400c800100fa022c0a982911f75022e0088021278a006203ec01100321904010843d00ee10e49e2850f017d006600880930022000403e808b000600641068151004210f432080bf0132252421c4099892214ec55e408bae16008203ec0190022022c03e40958d9210e2049d52b0041022e00880212a5602440008199003208340a88011004210f4320809301161d94010864118be13d424096ef23861f9c05f409381261ed4048800103320064248820d02a200443208021087a19bc326928d24160b0c0838439134e27344d9899913461ba40af816906a61cd2049c011004210f4320838a811710e405c8998810f49fc019931880bb10446574047804210f4320928d020219ba01ac51f0a3a23bc23e849280330044010864100020244a9595072ace21f416696d3029e000c0cc801901ca19049bb8129154a25240d88257157900667948f2b1e6205ac38c8ad4800300449af80110002011c021843d00f6002c00c84ef0a0e18c47ac8e011b062fa42b693370072039402e8819006a205200cc00b1eb200647b04075801602440728f61045a490a023c0110002010cb69800b1ec2002ca8383611e8500060008037a6be0042000c01101961904010843d00f610e42678087006e15b49b980111bf604c4023816b0ada440c100807525f6211c00084b12835011e010843d2a2e011a01bc01101961904010843d00f610e426784e9006d01d622c881d11b6060c04c40379ea612440088021006e049c1a88075013500de072845902d615845ca8037108e236c29a82eb1e75021e0088641004210f403d843909d2032c00880212a0e020c79483611e45020e010843d0c820e2c03ec597017d01b620991aa80d706fcb8780ad0ca901a655d848b1eb1009e2bf802680cb057c0b58eb680c7049c0898dcc80a710ec214879f0b0a46a410490db01ba460a023cb911be9007620885e52d1a102400e84748087002c04b40178016380200ac27f0369004600b80110886005401f8a59244a501c9ac808b022209a40648071011e03e40eb815f0152123a00ac0170022110c9f0935910fa43c423985532092011ca03804301ca0052021ce9d1e463cf478080931e81005622a804b002a4aa424e84dd00c23a9438c8eaa8023005c008802b0122053421d8dfd10fa43c423995171c0637ec2a9916b1bea039438c8459093a018200ec42b2cc9005e0088017008a002c6fc93e12246011c9e28fbb1e0a3c9c79d811104d23d5c7ac82d5209248441fc884f10aa218c44e888d2b5245549d19679052a3d4c24c8ff71eb5005e0088017019237fc9f091230916124479681611e16412416a80e51eca14a40638b5f063e311200bc011002e010c2b68491003a00bc031824b050246b402980f1005a1d840614063805e122c2b680710b9a05ec2db80f1050a09bc60f401d8916002c04b856d04b22d6c00384550c6e0074047880101e205ec038828100a646b2021c011002e00aa01bd23f255500b6245812b01ca00da00bc56d0016010c9f09123002e3c340bd8f2e802f011c89193e10ada4d84016801717223c8c0bd8f00802f15b400b8f06805b31c421f8473209212449e2815300ee) (ReplayFast.packedGroup 6 0x5e00080aa8027000471d401180023962005c0011ced001e0a093c4800b05241d640038c6e09d401a40018022001400380032a0e4d7c00b800700020014a8c8003001604d47a182f71ec10046001800b00323d62003c0030016001c7b580030016000404b843f21aa00fc011895d1eb24b247a18ea9040e3cba003c00b000600647ac8011026a001c7a18455012208b400082f71ec2025c2c38f431b02361400940078032002c0018001000e025a00cc0410009001e2099641000d004e87281f500323aa426b803700250066872842902fe03a48c283ed2652039c07940118006005a003d51d1c023d647b58f611a763c32002c00b012e000e00280010006001c0108d2f219a51ac8738077087a190453891450129001e010843d0c8201dc21c90e728d605b404f828f0cde185c01181008007001401080012a3200140498005004210f4320800709ee00740018019002219bc00d931905fe034c52385f30d8a406a00dc005000e00740018019004210f432084f7002219bc06991c3050e02ca008c021087a1904080801124fe00cc04381e5059203bc10582030051006600295070041001e00f801d000e0014010843d0c82000423880190cde187c00e80050042190400f805d087a001c00c866f01a60a1c238801b25720abc0154019800a0084a688553087a11c4320805d0c2e1884853869f148e0b2498c87af00f603bc040815710f200641579042803f001400e801f000e0084a838641008e0404069828700490076000801d000900ae68c829f1ef5006e018801a805301ec0ab810710f227344e289a71392268c0d287cb2095009605991c324ea4c6200fc0050f82000200ed28b0041006e30d90a6800f000400290cd0041001600d80050002439c00e801b000a001c21f80010046257401e401d8036000400390cd1ead006e00380c880333e3475a85031ef5001e00380052092001c0028001004610fc4ae90cf0036007427b801f0b9a1e2c03b801921ca122c01280290eae00ec1728f2a80533aac6ee8f30804b0124783401f800a007c0034023807e4f1403681c7269500760008005000e006c00f90cd00ee10fc00e8019219e4d8487284730aa6008c2088ea11ea6140c79d40238f163c9c2e68f5b0eb23f545b88ea0803f10fc000814726ad00760038005087e00aa00dc00527c2001a00cc749086a10e2003c001000a001c00e805901e20b3400f8019003601143af80f700e214ac0474019808a03c43af8071005e0064212401d804a000200cc5b700e1001e00e80190002001402c80f100460014000805901e2037c00380888047031404784590759007600c8005000200ac214801d0276096402c803f067e03fc07880230b263e043c58ecd0089008e12c9139280a3b0c1f6967505425a64a00872300460434915839c803b0004002813b003200ac21494051d8610ac014841900b200fc19f85cd092200742c98f810f1631fc1ae8fd4803b0fb40f3916f054a0072015c95d000100a60008005003204ec4ae8acb007e0154214842b069a4524a029699003a164ca7f830b0bda017c0bc86a5204e085a00ed17b03b61a8200cc00521aa000200ac13509162e348b44013824600e424591690152204440a8817113a20b446a8494800f0cbc26e827308b202a408e905527ce20f400994fa800b000400280070b0e00ac866847521ca104c21581f5003a175400a8f571e82148c44f9121008500560028001000e161c23a84131d0e4394215801d0baa07d4866801900560054291889f114a44844048029008745a401bc2692a4e13e2014cf551eb61acc38c86110c1e08cc7ea82bd2c360ae40ba93ef033a333200acf3f1e763d142b58036800f00040028015059a001a00ac015000a000486680431ebe3d5c7a0845909a2155424e804b080200a4451863111c207a42994043802a00ac0028001219a010c02880531e7e067c7ae40538922015c0298f6280af124402b80538e321acc0294057833e3d12028c2cd0b22433cb1183ed0bce07d4b1b80f322f6039c033805080870004866804280a30b342c890cf07da46142f38987085607d4079869f0452036a021cf3b1ea6455444f8865224211541f98d6b00020b3493d84b71d423c9c1f1813d254a133ca02817d127a586c15e95b11e09005601580050002010c00a805080a71d5c2458ca92932329a028c41303e211d4000859116321c649104043800a01068668000806f1d5c38c8b2f29322cb2015cdff000200148668df919c602440038dfd005637d48b580371bf6161c00c8e0300ae05d460d40378c6e00a2015cdff08265474b118056804f0fb4029401da1ca07d434f401988d6016a00ac411003a5a34b11842b195d001e20b82a6800b00ac00a8001005e2d6c064800708aa012c00c807104f60fcc31b8027008a04d412a8d31000a475406296fb011d009e00081d716b6001c025845507e6028401380f1058e059c05a808e804f096489c82cd07c6052c8c08295054246747e2891a80332d6c00383f30142096489c82cd2c36090c07889e9230218dc25b813302ce0a541508819102258147e2886b255a023c8ad8263099e05fc0118702802b00042fc801500e203242db827b0bf2000431b81d7062e03c400c804504aa00d406281d30185006600080c90b6e075c18b80f10c6e17e40c980c313de))) (q (ReplayFast.packedGroup 4 0x600f801700821774014843f0002044409b808d050a0092000c01f00821774014803b092200f48cc88d7119e21ac7e18001002e10fc32690cf00461d5c00380250f162ecc09d8005005d001e0068016800300ec01e80170026039409591b9119e234c46c8fc3105a43143a380c1005e44d4014800727c20002020c01f0aaa134401d803d00624d7c9b58028807700ec00b90cd002500ee00b803b029a006a01fd049002d00ee01f80290076007c0d18017280e4f149e8802f022243ac00e403f8076007c0728039024e01fc40a88c7002e10ec43e80232a2e403c24e801c807743c400b40198ada006201ac01f004f004c001c03f21ca0b3401f95190b0e010490b8429213e00c4001875f0eae009401183e3265258c40794003a42e010401f9519008610fc0148031008a006c0fa84f7092200e401a809d004a000c1248023004e008201ac48b026a00ec2e6803504f632941d38c1f175a0e5c012404589ee547420985cd006a12442458c7280873a1c01f4041a42e0044865803fa42e005a01ec48b0021000600081e0807700041b640378002168a01ac001170500ce00081768063000472f402f800238c2015c0011c6900a60008daa804b000472740238002398a010c0011cc1007e0008e5a803b000472a401b8002397200cc48b0771) (q (ReplayFast.packedGroup 3 0xc43538020801b005c0008471087a11d42c2800d0061002e00380170002003c014935f00164324006400f800e039400280010a4a00e400c802b09de00e40728019005615b42459337137a4dcc40c8815102e108c435882d1096235412d81b7035e1434052800f014e0eac186815b06be1bac0878033065a210c43a826504da0b62006c0070002149401a8023005a006a002c017022204bc0024007800e00dca958016800f000400b8417000e005cb528022800f001c01f80290072005c20b8001000600ec2b9875704b2592c0398b4701ca006400a802f04d25d0c0df82be800f009c000c03b00020042002d3c50051) (ReplayFast.packedGroup 2 0x26800100760042000c0010006004c00b800d0826000401d849100160014003803d001e03942b68023003a013c01688c5118600c489088d1105622749af850d00521d3c01c916904b609a400480ef22c20082007c56d002e016c2c2970b193e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36074 : (runProg 6 (evenMask 217) (s36074,get4 s36074 0) p36074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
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
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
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
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36074 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,Z4358,Z921,Z921⟩,⟨(R Z1787 u36 36),(R Z5433 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2652,(R (R Z6999 u34 34) u98 98),Z2652,Z2652⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3579,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u88 Z1133 88),Z4676,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u121 Z2102 121),(R Z5769 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2810,(R (R Z7297 u34 34) u98 98),Z2810,Z2810⟩⟩,⟨⟨Z647,Z3814,Z647,Z647⟩,⟨(R u91 Z1388 91),(R (R Z4838 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2345,Z6106,Z2345,Z2345⟩,⟨(R u121 Z2982 121),(R (R Z7522 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z755,Z4050,Z755,Z755⟩,⟨Z1534,Z5085,Z1534,Z1534⟩,⟨Z2464,(R (R Z6562 u34 34) u98 98),Z2464,Z2464⟩,⟨Z3203,Z7807,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3385,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z947 27),Z4460,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 Z1883 37),(R Z5477 u120 120),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2687,Z7030,Z2687,Z2687⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3645,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u88 Z1181 88),Z4728,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2207,Z5799,Z2207,Z2207⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7356 u34 34) u98 98),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z679,Z3854,Z679,Z679⟩,⟨(R u91 Z1424 91),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2380,(R (R Z6253 u34 34) u98 98),Z2380,Z2380⟩,⟨Z3093,Z7560,Z3093,Z3093⟩⟩,⟨⟨Z776,Z4132,Z776,Z776⟩,⟨Z1551,(R Z5138 u36 36),Z1551,Z1551⟩,⟨Z2511,Z6684,Z2511,Z2511⟩,Z3246⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3460,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1018 68),Z4536,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1939 101),(R (R Z5613 u36 36) u120 120),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2729 101),(R (R Z7085 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u10 Z482 10),Z3724,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4762 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2239 44),Z5854,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2930 121),Z7403,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z705,Z3883,Z705,Z705⟩,⟨(R Z1498 u85 85),(R (R (R Z4900 u8 8) u72 72) u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2415,(R (R Z6362 u34 34) u98 98),Z2415,Z2415⟩,⟨(R u121 Z3138 121),(R (R Z7738 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z810,Z4168,Z810,Z810⟩,⟨(R u91 Z1590 91),(R Z5179 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2574,Z6921,Z2574,Z2574⟩,Z3270⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3512,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4608 u120 120),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5708 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2778 u38 38),(R (R Z7135 u34 34) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z565,Z3754,Z565,Z565⟩,⟨Z1355,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1355,Z1355⟩,⟨Z2299,(R (R Z6061 u34 34) u98 98),Z2299,Z2299⟩,⟨(R u57 Z2948 57),(R (R Z7449 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z727,(R (R (R Z4010 u8 8) u36 36) u72 72),Z727,Z727⟩,⟨Z1514,Z5026,Z1514,Z1514⟩,⟨(R u44 Z2442 44),(R (R Z6539 u34 34) u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3180,(R (R Z7761 u34 34) u98 98),Z3180,Z3180⟩⟩,⟨⟨(R u65 Z872 65),Z4288,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u88 Z1643 88),(R Z5377 u36 36),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2621,(R (R Z6949 u34 34) u98 98),Z2621,Z2621⟩,Z3288⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3326,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,(R Z4408 u120 120),Z926,Z926⟩,⟨(R Z1812 u103 103),Z5451,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2660,Z7005,Z2660,Z2660⟩⟩,⟨⟨(R Z295 u72 72),Z3596,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u88 Z1137 88),Z4692,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u44 (R u10 Z2121 10) 44),(R (R Z5775 u36 36) u120 120),(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨Z2817,(R (R Z7310 u34 34) u98 98),Z2817,Z2817⟩⟩,⟨⟨Z666,Z3820,Z666,Z666⟩,⟨(R u91 Z1392 91),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2353 u38 38),Z6126,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7527 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z760,Z4080,Z760,Z760⟩,⟨Z1539,(R Z5092 u36 36),Z1539,Z1539⟩,⟨Z2471,(R (R Z6568 u34 34) u98 98),Z2471,Z2471⟩,⟨Z3207,Z7814,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3412,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z977 91),Z4480,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1891 101),(R Z5504 u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2696 u120 120),Z7034,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3661,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1193,(R (R Z4742 u8 8) u72 72),Z1193,Z1193⟩,⟨(R Z2219 u108 108),(R Z5812 u120 120),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2861,(R (R Z7360 u34 34) u98 98),Z2861,Z2861⟩⟩,⟨⟨(R u10 Z683 10),Z3861,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1429 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,Z6258,Z2388,Z2388⟩,⟨(R Z3101 u108 108),(R (R Z7692 u34 34) u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z787,Z4144,Z787,Z787⟩,⟨(R u27 Z1558 27),(R Z5155 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2525 121),Z6885,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3257⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3470,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1026 88),Z4544,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u37 Z1959 37),(R Z5634 u120 120),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2740 101),Z7092,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3729,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4769 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2246 44),(R Z5863 u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2934 121),Z7408,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z712,(R (R Z3978 u8 8) u72 72),Z712,Z712⟩,⟨Z1502,Z4909,Z1502,Z1502⟩,⟨(R Z2429 u103 103),(R (R Z6493 u34 34) u98 98),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z3149 121),(R (R Z7743 u34 34) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z819,Z4178,Z819,Z819⟩,⟨(R u91 Z1597 91),(R Z5189 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2585,Z6928,Z2585,Z2585⟩,Z3274⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3522,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1095,Z4620,Z1095,Z1095⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z5734 u120 120),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2797,Z7141,Z2797,Z2797⟩⟩,⟨⟨(R u68 Z608 68),Z3764,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u27 Z1364 27),(R (R Z4804 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2311 101),Z6066,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2952 57),Z7455,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z732,(R (R Z4020 u8 8) u72 72),Z732,Z732⟩,⟨Z1518,Z5034,Z1518,Z1518⟩,⟨(R u44 Z2446 44),(R (R Z6547 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3188,(R (R Z7765 u34 34) u98 98),Z3188,Z3188⟩⟩,⟨⟨Z896,Z4304,Z896,Z896⟩,⟨(R u88 Z1649 88),Z5392,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2630,Z6957,Z2630,Z2630⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z931,Z4422,Z931,Z931⟩,⟨Z1850,Z5461,Z1850,Z1850⟩,⟨(R Z2672 u36 36),Z7022,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z300,Z3613,Z300,Z300⟩,⟨Z1141,Z4708,Z1141,Z1141⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z5780 u36 36),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2829,Z7318,Z2829,Z2829⟩⟩,⟨⟨Z671,Z3825,Z671,Z671⟩,⟨(R u27 Z1398 27),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,(R (R Z6132 u34 34) u98 98),Z2367,Z2367⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7531,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z766,(R Z4108 u120 120),Z766,Z766⟩,⟨Z1543,Z5115,Z1543,Z1543⟩,⟨Z2481,Z6610,Z2481,Z2481⟩,⟨Z3211,Z7840,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3418,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,Z4506,Z985,Z985⟩,⟨(R u101 Z1899 101),Z5587,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2700,(R (R Z7058 u34 34) u98 98),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z450 65),Z3668,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u88 Z1232 88),(R (R Z4751 u8 8) u72 72),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u44 Z2224 44),Z5822,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2867,Z7367,Z2867,Z2867⟩⟩,⟨⟨Z687,Z3868,Z687,Z687⟩,⟨Z1470,(R (R Z4888 u8 8) u72 72),Z1470,Z1470⟩,⟨Z2401,Z6286,Z2401,Z2401⟩,⟨(R u57 Z3106 57),(R (R Z7696 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z800,(R Z4152 u36 36),Z800,Z800⟩,⟨(R u27 Z1565 27),Z5162,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2542,Z6895,Z2542,Z2542⟩,Z3262⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3489,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1030,(R Z4563 u36 36),Z1030,Z1030⟩,⟨(R u37 Z1969 37),(R Z5648 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2762,Z7119,Z2762,Z2762⟩⟩,⟨⟨(R u91 Z544 91),Z3743,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1307,(R (R Z4778 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u37 Z2278 37),(R Z5871 u120 120),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2939 121),Z7438,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z3992 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1506,(R Z4981 u36 36),Z1506,Z1506⟩,⟨(R Z2434 u103 103),Z6498,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3160,(R (R Z7747 u34 34) u98 98),Z3160,Z3160⟩⟩,⟨⟨(R Z828 u72 72),Z4188,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1618,Z5238,Z1618,Z1618⟩,⟨(R Z2592 u98 98),Z6932,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3278⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3563,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨(R u21 Z1103 21),(R Z4658 u120 120),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),(R Z5754 u36 36),(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨(R Z2801 u120 120),Z7159,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z628,Z3784,Z628,Z628⟩,⟨(R u91 Z1379 91),(R (R Z4810 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),Z6082,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2974 121),Z7474,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z738,(R (R Z4026 u8 8) u72 72),Z738,Z738⟩,⟨Z1525,Z5054,Z1525,Z1525⟩,⟨Z2450,(R (R Z6553 u34 34) u98 98),Z2450,Z2450⟩,⟨Z3195,Z7770,Z3195,Z3195⟩⟩,⟨⟨Z906,Z4322,Z906,Z906⟩,⟨Z1659,Z5405,Z1659,Z1659⟩,⟨Z2642,Z6988,Z2642,Z2642⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,Z4435,Z935,Z935⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5470 u36 36),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2677,Z7026,Z2677,Z2677⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3619,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1162 21),(R Z4718 u120 120),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2170,Z5789,Z2170,Z2170⟩,⟨Z2847,Z7349,Z2847,Z2847⟩⟩,⟨⟨Z675,Z3837,Z675,Z675⟩,⟨(R u27 Z1403 27),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2376,Z6166,Z2376,Z2376⟩,⟨(R u44 Z3069 44),Z7552,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z772,Z4122,Z772,Z772⟩,⟨Z1547,Z5119,Z1547,Z1547⟩,⟨Z2485,Z6662,Z2485,Z2485⟩,⟨Z3234,Z7850,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3445,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1011 u24 24),Z4524,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R u101 Z1904 101) u103 103),Z5601,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u37 Z2714 37),Z7071,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u10 Z475 10),Z3691,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R (R Z4758 u8 8) u36 36) u72 72),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨(R u44 Z2230 44),(R Z5848 u120 120),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2876,Z7395,Z2876,Z2876⟩⟩,⟨⟨Z691,Z3879,Z691,Z691⟩,⟨Z1489,(R (R Z4892 u8 8) u72 72),Z1489,Z1489⟩,⟨Z2407,Z6314,Z2407,Z2407⟩,⟨(R u57 Z3124 57),(R (R Z7733 u34 34) u98 98),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z804,Z4158,Z804,Z804⟩,⟨(R u91 Z1580 91),(R Z5174 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2559,Z6899,Z2559,Z2559⟩,Z3266⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u68 Z1034 68) 88),Z4594,(R u88 (R u68 Z1034 68) 88),(R u88 (R u68 Z1034 68) 88)⟩,⟨(R u37 Z1973 37),(R Z5667 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2771,(R (R Z7131 u34 34) u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u91 Z554 91),Z3749,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1329,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1329,Z1329⟩,⟨(R u37 Z2287 37),Z6038,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2943 121),(R (R Z7444 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4002 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1510,(R (R Z5017 u36 36) u120 120),Z1510,Z1510⟩,⟨Z2438,(R (R Z6535 u34 34) u98 98),Z2438,Z2438⟩,⟨Z3173,(R (R Z7757 u34 34) u98 98),Z3173,Z3173⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4226,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u88 Z1634 88),(R Z5342 u36 36),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2600,Z6941,Z2600,Z2600⟩,Z3282⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3570,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1113,Z4666,Z1113,Z1113⟩,⟨(R u57 Z2076 57),(R Z5758 u36 36),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2805 u120 120),Z7170,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z640 u5 5),Z3799,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1383 91),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2335,Z6094,Z2335,Z2335⟩,⟨(R u121 Z2978 121),Z7478,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z751,(R (R (R Z4036 u8 8) u72 72) u120 120),Z751,Z751⟩,⟨Z1529,Z5079,Z1529,Z1529⟩,⟨(R u44 Z2454 44),(R (R Z6558 u34 34) u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3199,Z7784,Z3199,Z3199⟩⟩,⟨⟨Z913,Z4344,Z913,Z913⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5414 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2647,(R (R Z6995 u34 34) u98 98),Z2647,Z2647⟩,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,Z4360,Z922,Z922⟩,⟨(R Z1788 u36 36),Z5441,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2654,(R (R Z7000 u34 34) u98 98),Z2654,Z2654⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3589,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u88 Z1134 88),(R Z4680 u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u121 Z2106 121),(R (R Z5770 u36 36) u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2811,Z7301,Z2811,Z2811⟩⟩,⟨⟨Z650,Z3816,Z650,Z650⟩,⟨(R u91 Z1389 91),(R (R Z4843 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2348,Z6113,Z2348,Z2348⟩,⟨Z2999,(R (R Z7523 u34 34) u98 98),Z2999,Z2999⟩⟩,⟨⟨Z757,Z4052,Z757,Z757⟩,⟨Z1535,Z5089,Z1535,Z1535⟩,⟨Z2465,(R (R Z6563 u34 34) u98 98),Z2465,Z2465⟩,⟨Z3204,Z7810,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3386,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z954 27),Z4464,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1885 37),Z5478,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2688,Z7031,Z2688,Z2688⟩⟩,⟨⟨(R Z352 u103 103),Z3647,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u88 Z1182 88),Z4732,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2211,(R Z5803 u120 120),Z2211,Z2211⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7357 u34 34) u98 98),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z680,Z3858,Z680,Z680⟩,⟨(R u91 Z1426 91),(R (R Z4873 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2381,(R (R Z6254 u34 34) u98 98),Z2381,Z2381⟩,⟨Z3096,(R (R Z7688 u34 34) u98 98),Z3096,Z3096⟩⟩,⟨⟨Z777,Z4138,Z777,Z777⟩,⟨Z1552,Z5139,Z1552,Z1552⟩,⟨(R u121 Z2516 121),Z6694,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3247⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,(R Z4538 u120 120),Z1019,Z1019⟩,⟨(R u101 Z1940 101),Z5618,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 Z2732 101),Z7086,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u10 Z483 10),Z3725,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2242 44),(R Z5857 u120 120),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2931 121),Z7405,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z706,Z3886,Z706,Z706⟩,⟨(R Z1499 u85 85),(R (R Z4901 u8 8) u72 72),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2418,(R (R Z6363 u34 34) u98 98),Z2418,Z2418⟩,⟨(R u121 Z3142 121),(R (R Z7739 u34 34) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z813,Z4172,Z813,Z813⟩,⟨(R u91 Z1591 91),(R Z5183 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2578,(R (R Z6922 u34 34) u98 98),Z2578,Z2578⟩,Z3271⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3517,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4612,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z5713 u36 36) u120 120),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R Z2779 u38 38),(R (R Z7136 u34 34) u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z3756,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R Z1356 u74 74),(R (R Z4796 u8 8) u72 72),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2304 101),(R (R Z6062 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2949 57),(R (R Z7450 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z728,(R (R (R Z4012 u8 8) u36 36) u72 72),Z728,Z728⟩,⟨Z1515,Z5027,Z1515,Z1515⟩,⟨Z2443,(R (R Z6540 u34 34) u98 98),Z2443,Z2443⟩,⟨Z3181,(R (R Z7762 u34 34) u98 98),Z3181,Z3181⟩⟩,⟨⟨(R Z878 u85 85),Z4292,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u88 Z1646 88),(R (R Z5378 u36 36) u120 120),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2623,Z6950,Z2623,Z2623⟩,Z3289⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3327,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z927,Z4412,Z927,Z927⟩,⟨(R Z1813 u103 103),Z5452,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2662,Z7008,Z2662,Z2662⟩⟩,⟨⟨(R Z296 u72 72),Z3599,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1138,(R Z4696 u120 120),Z1138,Z1138⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z5776 u36 36),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2821,Z7311,Z2821,Z2821⟩⟩,⟨⟨Z668,Z3821,Z668,Z668⟩,⟨(R u91 Z1393 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2354 u38 38),(R (R Z6129 u34 34) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7528 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z761,Z4088,Z761,Z761⟩,⟨Z1540,(R Z5098 u120 120),Z1540,Z1540⟩,⟨Z2475,Z6570,Z2475,Z2475⟩,⟨Z3208,Z7833,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z979 91),Z4488,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1892 101),(R Z5505 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2697,Z7035,Z2697,Z2697⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3663,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1200 u85 85),(R (R Z4744 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2220 u108 108),(R Z5813 u120 120),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2862,(R (R Z7361 u34 34) u98 98),Z2862,Z2862⟩⟩,⟨⟨(R u10 Z684 10),Z3862,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1430 91),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,Z6270,Z2389,Z2389⟩,⟨(R Z3102 u108 108),(R (R Z7693 u34 34) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z796,Z4146,Z796,Z796⟩,⟨(R u27 Z1559 27),Z5158,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2529 121),(R (R Z6891 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3472,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R u68 Z1027 68) 88),Z4548,(R u88 (R u68 Z1027 68) 88),(R u88 (R u68 Z1027 68) 88)⟩,⟨(R u37 Z1960 37),Z5636,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2748 u85 85),Z7093,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u27 Z524 27),Z3738,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4772 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z5865 u120 120),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2935 121),Z7409,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z713,(R (R Z3980 u8 8) u72 72),Z713,Z713⟩,⟨Z1503,(R Z4911 u36 36),Z1503,Z1503⟩,⟨(R Z2430 u103 103),(R (R Z6494 u34 34) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3150 121),(R (R Z7744 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z822,Z4180,Z822,Z822⟩,⟨(R u91 Z1598 91),Z5190,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2588 u98 98),Z6929,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3275⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3524,(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨(R u21 Z1100 21),Z4632,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2048,Z5736,Z2048,Z2048⟩,⟨Z2798,Z7142,Z2798,Z2798⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3769,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1371 27),(R (R Z4806 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2313 101),Z6078,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2953 57),Z7462,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z733,(R (R Z4022 u8 8) u72 72),Z733,Z733⟩,⟨Z1519,Z5039,Z1519,Z1519⟩,⟨(R u44 Z2447 44),(R (R Z6548 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3192,(R (R Z7766 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨Z898,Z4308,Z898,Z898⟩,⟨(R u88 Z1650 88),(R Z5393 u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2632,(R (R Z6982 u34 34) u98 98),Z2632,Z2632⟩,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3373,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z932,Z4424,Z932,Z932⟩,⟨(R u68 Z1851 68),Z5462,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2673 u36 36),Z7023,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3614,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1146 u85 85),(R Z4710 u120 120),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z5783 u36 36) u120 120),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z2830,Z7319,Z2830,Z2830⟩⟩,⟨⟨(R u10 Z672 10),Z3830,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1399 27),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2368,Z6146,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7533,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z768,Z4112,Z768,Z768⟩,⟨Z1544,Z5116,Z1544,Z1544⟩,⟨(R Z2482 u108 108),Z6618,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3219,Z7842,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3420,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,Z4512,Z989,Z989⟩,⟨(R u101 Z1901 101),Z5591,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2703 37),Z7059,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z455 u74 74),Z3670,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u88 Z1238 88),(R (R Z4753 u8 8) u72 72),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u44 Z2226 44),(R Z5828 u120 120),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2870,Z7371,Z2870,Z2870⟩⟩,⟨⟨(R u10 Z688 10),Z3873,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1476,(R (R Z4889 u8 8) u72 72),Z1476,Z1476⟩,⟨Z2403,(R (R Z6309 u34 34) u98 98),Z2403,Z2403⟩,⟨(R u57 Z3111 57),Z7699,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4154,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1566 27),Z5163,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2548,Z6896,Z2548,Z2548⟩,Z3263⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3491,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1031 68),(R (R Z4574 u36 36) u120 120),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u37 Z1970 37),(R Z5649 u120 120),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2764,Z7122,Z2764,Z2764⟩⟩,⟨⟨(R u91 Z546 91),Z3745,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u10 Z1319 10),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u37 Z2281 37),Z5872,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2940 121),Z7439,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z3996 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1507,Z4983,Z1507,Z1507⟩,⟨Z2435,Z6518,Z2435,Z2435⟩,⟨Z3166,(R (R Z7754 u34 34) u98 98),Z3166,Z3166⟩⟩,⟨⟨(R Z829 u72 72),Z4204,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1622,(R Z5272 u36 36),Z1622,Z1622⟩,⟨(R Z2593 u98 98),Z6935,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3279⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3564,(R (R u68 Z192 68) u72 72),(R (R u68 Z192 68) u72 72)⟩,⟨(R u21 Z1104 21),(R Z4660 u120 120),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),(R Z5755 u36 36),(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,⟨(R Z2802 u120 120),Z7160,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z634,Z3786,Z634,Z634⟩,⟨(R u91 Z1380 91),(R (R Z4811 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),Z6084,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2975 121),Z7475,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z739,(R (R Z4028 u8 8) u72 72),Z739,Z739⟩,⟨Z1526,Z5065,Z1526,Z1526⟩,⟨Z2451,(R (R Z6554 u34 34) u98 98),Z2451,Z2451⟩,⟨Z3196,Z7771,Z3196,Z3196⟩⟩,⟨⟨Z908,Z4324,Z908,Z908⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5408 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2644,Z6990,Z2644,Z2644⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z4444,Z936,Z936⟩,⟨(R u37 Z1879 37),(R Z5472 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2681,Z7027,Z2681,Z2681⟩⟩,⟨⟨(R Z326 u5 5),Z3620,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1164 21),(R Z4720 u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2172 44),Z5793,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2850,Z7350,Z2850,Z2850⟩⟩,⟨⟨(R u10 Z676 10),Z3839,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1421 91),(R (R Z4869 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2377,Z6234,Z2377,Z2377⟩,⟨(R u44 Z3072 44),Z7555,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z773,Z4126,Z773,Z773⟩,⟨Z1548,(R Z5123 u120 120),Z1548,Z1548⟩,⟨(R Z2486 u108 108),Z6674,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3239,Z7852,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3446,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1012 u4 4) u24 24),Z4526,(R (R Z1012 u4 4) u24 24),(R (R Z1012 u4 4) u24 24)⟩,⟨(R u101 Z1933 101),Z5606,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7072 u34 34) u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u10 Z478 10),Z3692,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R Z4759 u8 8) u72 72),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨(R u44 Z2233 44),(R Z5849 u120 120),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2915 57),Z7400,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z699,Z3880,Z699,Z699⟩,⟨(R Z1494 u85 85),(R (R (R Z4894 u8 8) u72 72) u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2409,Z6318,Z2409,Z2409⟩,⟨(R u121 Z3132 121),(R (R Z7735 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z806,Z4160,Z806,Z806⟩,⟨(R u91 Z1584 91),Z5175,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2563,Z6900,Z2563,Z2563⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3508,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1044 21),Z4596,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1974 37),Z5690,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2774 u38 38),(R (R Z7132 u34 34) u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u91 Z555 91),Z3750,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1344,(R (R Z4790 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u37 Z2290 37),Z6040,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2944 121),(R (R Z7445 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z724,(R (R Z4004 u8 8) u72 72),Z724,Z724⟩,⟨Z1511,Z5021,Z1511,Z1511⟩,⟨Z2439,(R (R Z6536 u34 34) u98 98),Z2439,Z2439⟩,⟨Z3174,(R (R Z7758 u34 34) u98 98),Z3174,Z3174⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4240 u120 120),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1635,(R Z5363 u36 36),Z1635,Z1635⟩,⟨Z2604,Z6942,Z2604,Z2604⟩,Z3283⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3572,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1114,Z4668,Z1114,Z1114⟩,⟨(R u121 Z2093 121),(R Z5759 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2806,Z7171,Z2806,Z2806⟩⟩,⟨⟨(R Z642 u5 5),Z3810,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1384 91),(R (R Z4832 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2339,Z6095,Z2339,Z2339⟩,⟨(R u121 Z2979 121),Z7482,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z752,(R (R Z4040 u8 8) u72 72),Z752,Z752⟩,⟨Z1530,Z5081,Z1530,Z1530⟩,⟨Z2455,(R (R Z6559 u34 34) u98 98),Z2455,Z2455⟩,⟨Z3200,Z7786,Z3200,Z3200⟩⟩,⟨⟨Z914,Z4348,Z914,Z914⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5416,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2648,(R (R Z6996 u34 34) u98 98),Z2648,Z2648⟩,(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,Z4364,Z924,Z924⟩,⟨Z1791,Z5443,Z1791,Z1791⟩,⟨Z2656,Z7003,Z2656,Z2656⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3593,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u88 Z1135 88),Z4684,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2112,(R Z5772 u36 36),Z2112,Z2112⟩,⟨Z2813,Z7303,Z2813,Z2813⟩⟩,⟨⟨Z656,Z3817,Z656,Z656⟩,⟨(R u91 Z1390 91),(R (R Z4847 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2350 u38 38),Z6114,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7525 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z758,Z4054,Z758,Z758⟩,⟨Z1537,Z5090,Z1537,Z1537⟩,⟨Z2469,(R (R Z6564 u34 34) u98 98),Z2469,Z2469⟩,⟨Z3205,Z7811,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3388,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),Z4468,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5479,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2693,Z7032,Z2693,Z2693⟩⟩,⟨⟨Z406,Z3649,Z406,Z406⟩,⟨(R u88 Z1183 88),(R (R Z4733 u8 8) u72 72),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2214,Z5805,Z2214,Z2214⟩,⟨(R Z2858 u103 103),(R (R Z7358 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z681,Z3859,Z681,Z681⟩,⟨(R u91 Z1427 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2382,(R (R Z6255 u34 34) u98 98),Z2382,Z2382⟩,⟨(R Z3099 u108 108),(R (R Z7689 u34 34) u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z783,Z4140,Z783,Z783⟩,⟨Z1553,(R Z5148 u36 36),Z1553,Z1553⟩,⟨(R u121 Z2519 121),Z6696,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3251⟩⟩,⟨⟨⟨Z88,Z3465,Z88,Z88⟩,⟨(R u88 (R u68 Z1021 68) 88),(R Z4540 u120 120),(R u88 (R u68 Z1021 68) 88),(R u88 (R u68 Z1021 68) 88)⟩,⟨(R u101 Z1941 101),(R Z5621 u120 120),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 Z2734 101),Z7089,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u10 Z484 10),Z3726,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4765 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z5858 u120 120),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2932 121),Z7406,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z707,Z3891,Z707,Z707⟩,⟨Z1500,(R (R Z4902 u8 8) u72 72),Z1500,Z1500⟩,⟨Z2421,(R (R Z6364 u34 34) u98 98),Z2421,Z2421⟩,⟨(R u121 Z3143 121),(R (R Z7740 u34 34) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z815,(R Z4174 u120 120),Z815,Z815⟩,⟨(R u91 Z1592 91),Z5184,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2580,Z6926,Z2580,Z2580⟩,Z3272⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3519,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4614,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5714 u36 36),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2786,Z7139,Z2786,Z2786⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z3757,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R Z1357 u74 74),(R (R Z4797 u8 8) u72 72),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2307 101),(R (R Z6063 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2950 57),(R (R Z7451 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z729,(R (R Z4015 u8 8) u72 72),Z729,Z729⟩,⟨Z1516,Z5029,Z1516,Z1516⟩,⟨Z2444,(R (R Z6545 u34 34) u98 98),Z2444,Z2444⟩,⟨Z3186,(R (R Z7763 u34 34) u98 98),Z3186,Z3186⟩⟩,⟨⟨Z883,Z4296,Z883,Z883⟩,⟨(R u88 Z1647 88),(R Z5379 u36 36),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2626,Z6951,Z2626,Z2626⟩,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3339,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z929,Z4416,Z929,Z929⟩,⟨(R Z1814 u103 103),(R Z5454 u36 36),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2665,Z7010,Z2665,Z2665⟩⟩,⟨⟨(R Z297 u72 72),Z3602,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1139,Z4700,Z1139,Z1139⟩,⟨(R u44 (R u10 Z2133 10) 44),(R Z5778 u36 36),(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨Z2824,Z7315,Z2824,Z2824⟩⟩,⟨⟨Z669,Z3823,Z669,Z669⟩,⟨(R u27 Z1395 27),(R (R Z4857 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2355 u38 38),(R (R Z6130 u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7529 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z763,Z4094,Z763,Z763⟩,⟨Z1541,Z5102,Z1541,Z1541⟩,⟨Z2476,Z6582,Z2476,Z2476⟩,⟨Z3209,Z7836,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3415,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z980 91),(R Z4500 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1893 101),Z5515,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2698 u120 120),Z7054,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3665,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u88 Z1228 88),(R (R Z4745 u8 8) u72 72),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2221 u108 108),(R Z5819 u120 120),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2864,Z7362,Z2864,Z2864⟩⟩,⟨⟨Z685,Z3864,Z685,Z685⟩,⟨Z1447,(R (R Z4886 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2392,Z6278,Z2392,Z2392⟩,⟨(R Z3103 u108 108),(R (R Z7694 u34 34) u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z798 u8 8),Z4147,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1560 27),Z5159,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2537,Z6892,Z2537,Z2537⟩,Z3259⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3475,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1028 88),Z4550,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u37 Z1961 37),Z5637,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2753,Z7094,Z2753,Z2753⟩⟩,⟨⟨(R u27 Z531 27),Z3739,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z5869 u120 120),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2936 121),Z7410,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z717,(R (R Z3984 u8 8) u72 72),Z717,Z717⟩,⟨Z1504,Z4914,Z1504,Z1504⟩,⟨(R Z2432 u103 103),(R (R Z6495 u34 34) u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3155,(R (R Z7745 u34 34) u98 98),Z3155,Z3155⟩⟩,⟨⟨(R Z824 u72 72),Z4182,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1603,(R Z5212 u36 36),Z1603,Z1603⟩,⟨(R Z2590 u98 98),Z6930,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3276⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3525,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨(R u21 Z1101 21),(R Z4636 u120 120),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2058 u103 103) u120 120),(R Z5747 u120 120),(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨Z2799,Z7146,Z2799,Z2799⟩⟩,⟨⟨Z618,Z3773,Z618,Z618⟩,⟨(R u27 Z1377 27),(R (R Z4807 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),Z6080,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2955 57),Z7463,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z735,(R (R Z4023 u8 8) u72 72),Z735,Z735⟩,⟨Z1521,Z5041,Z1521,Z1521⟩,⟨(R u44 Z2448 44),(R (R Z6550 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3193,(R (R Z7767 u34 34) u98 98),Z3193,Z3193⟩⟩,⟨⟨Z901,Z4316,Z901,Z901⟩,⟨(R u88 Z1652 88),Z5403,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2639,Z6983,Z2639,Z2639⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3375,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z933,Z4428,Z933,Z933⟩,⟨(R u68 Z1854 68),(R Z5464 u36 36),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2675,Z7024,Z2675,Z2675⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3615,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1148,(R Z4712 u120 120),Z1148,Z1148⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z5785 u36 36) u120 120),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨Z2831,(R (R Z7343 u34 34) u98 98),Z2831,Z2831⟩⟩,⟨⟨Z673,Z3833,Z673,Z673⟩,⟨(R u27 Z1401 27),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2371,Z6150,Z2371,Z2371⟩,⟨Z3052,Z7536,Z3052,Z3052⟩⟩,⟨⟨Z770,Z4116,Z770,Z770⟩,⟨Z1545,(R Z5117 u36 36),Z1545,Z1545⟩,⟨(R Z2483 u108 108),Z6654,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3225,Z7846,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3441,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z993,(R Z4516 u36 36),Z993,Z993⟩,⟨(R u101 Z1902 101),(R Z5594 u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 Z2708 37),Z7064,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u10 Z471 10),Z3689,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z4755 u8 8) u72 72),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u44 Z2227 44),Z5829,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2871,Z7387,Z2871,Z2871⟩⟩,⟨⟨(R u10 Z689 10),Z3874,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1477,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1477,Z1477⟩,⟨Z2404,(R (R Z6310 u34 34) u98 98),Z2404,Z2404⟩,⟨(R u57 Z3112 57),Z7701,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4155,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1570 27),Z5165,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2552,Z6897,Z2552,Z2552⟩,Z3264⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3493,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u88 (R u68 Z1032 68) 88),(R (R Z4576 u36 36) u120 120),(R u88 (R u68 Z1032 68) 88),(R u88 (R u68 Z1032 68) 88)⟩,⟨(R u37 Z1971 37),Z5656,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2766,(R (R Z7128 u34 34) u98 98),Z2766,Z2766⟩⟩,⟨⟨(R u91 Z548 91),Z3746,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u10 Z1324 10),(R (R Z4781 u8 8) u72 72),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u37 Z2284 37),(R (R Z5914 u34 34) u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2941 121),Z7440,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z721,(R (R Z3998 u8 8) u72 72),Z721,Z721⟩,⟨Z1508,(R Z5012 u36 36),Z1508,Z1508⟩,⟨(R u44 Z2436 44),(R (R Z6533 u34 34) u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3167,(R (R Z7755 u34 34) u98 98),Z3167,Z3167⟩⟩,⟨⟨Z830,Z4210,Z830,Z830⟩,⟨(R Z1628 u24 24),(R Z5317 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,(R (R Z6936 u34 34) u98 98),Z2594,Z2594⟩,Z3280⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3566,(R (R u68 Z193 68) u72 72),(R (R u68 Z193 68) u72 72)⟩,⟨(R u21 Z1105 21),Z4662,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),(R Z5756 u36 36),(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R Z2803 u120 120),Z7164,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z637,Z3789,Z637,Z637⟩,⟨(R u91 Z1381 91),(R (R Z4826 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2325,Z6088,Z2325,Z2325⟩,⟨(R u121 Z2976 121),Z7476,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z747,(R (R Z4032 u8 8) u72 72),Z747,Z747⟩,⟨Z1527,Z5066,Z1527,Z1527⟩,⟨(R u44 Z2452 44),(R (R Z6555 u34 34) u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3197,Z7774,Z3197,Z3197⟩⟩,⟨⟨Z910,Z4328,Z910,Z910⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5409,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2645,(R (R Z6992 u34 34) u98 98),Z2645,Z2645⟩,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z941 27),Z4448,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),Z5474,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2682,Z7028,Z2682,Z2682⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3642,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1173 u24 24),Z4724,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 Z2175 44),Z5796,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7353 u34 34) u98 98),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u10 Z677 10),Z3840,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1422 91),(R (R Z4870 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2378,Z6238,Z2378,Z2378⟩,⟨Z3074,Z7556,Z3074,Z3074⟩⟩,⟨⟨Z774,Z4127,Z774,Z774⟩,⟨Z1549,Z5126,Z1549,Z1549⟩,⟨(R Z2487 u108 108),Z6678,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3240⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3447,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R (R Z1014 u4 4) u24 24),Z4528,(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,⟨(R u101 Z1934 101),(R Z5608 u36 36),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7076,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u10 Z480 10),Z3694,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R Z4760 u8 8) u72 72),(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨(R u44 Z2235 44),Z5851,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2923 57),(R (R Z7401 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z700,Z3881,Z700,Z700⟩,⟨(R Z1495 u85 85),(R (R (R Z4898 u8 8) u72 72) u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2411,Z6326,Z2411,Z2411⟩,⟨(R u121 Z3136 121),(R (R Z7736 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z807,Z4162,Z807,Z807⟩,⟨(R u91 Z1585 91),Z5176,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2568,Z6917,Z2568,Z2568⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3509,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1051 21),(R Z4606 u120 120),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2011,Z5691,Z2011,Z2011⟩,⟨(R Z2776 u38 38),(R (R Z7133 u34 34) u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u91 Z557 91),Z3752,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1351,(R (R Z4793 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u37 Z2291 37),Z6058,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2945 121),(R (R Z7447 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z725,(R (R Z4006 u8 8) u72 72),Z725,Z725⟩,⟨Z1512,Z5022,Z1512,Z1512⟩,⟨(R u44 Z2440 44),(R (R Z6537 u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3175,(R (R Z7759 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z859 65),Z4256,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u88 Z1640 88),(R Z5375 u36 36),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2606,Z6943,Z2606,Z2606⟩,Z3284⟩⟩,⟨⟨⟨Z247,Z3574,Z247,Z247⟩,⟨Z1115,Z4670,Z1115,Z1115⟩,⟨(R u121 Z2096 121),(R Z5760 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2807,Z7293,Z2807,Z2807⟩⟩,⟨⟨(R Z643 u5 5),Z3811,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1385 91),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2341,Z6098,Z2341,Z2341⟩,⟨(R u121 Z2980 121),(R (R Z7512 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z753,(R (R Z4044 u8 8) u72 72),Z753,Z753⟩,⟨Z1531,Z5083,Z1531,Z1531⟩,⟨Z2459,(R (R Z6560 u34 34) u98 98),Z2459,Z2459⟩,⟨Z3201,Z7789,Z3201,Z3201⟩⟩,⟨⟨Z918,Z4352,Z918,Z918⟩,⟨Z1765,Z5431,Z1765,Z1765⟩,⟨Z2649,(R (R Z6997 u34 34) u98 98),Z2649,Z2649⟩,(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3325,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z925,Z4368,Z925,Z925⟩,⟨Z1799,(R Z5444 u36 36),Z1799,Z1799⟩,⟨Z2658,Z7004,Z2658,Z2658⟩⟩,⟨⟨(R Z294 u72 72),Z3595,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u88 Z1136 88),Z4688,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2117,(R Z5774 u36 36),Z2117,Z2117⟩,⟨Z2815,Z7304,Z2815,Z2815⟩⟩,⟨⟨Z665,Z3818,Z665,Z665⟩,⟨(R u91 Z1391 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2351 u38 38),Z6115,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7526 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z759,Z4078,Z759,Z759⟩,⟨Z1538,Z5091,Z1538,Z1538⟩,⟨Z2470,(R (R Z6566 u34 34) u98 98),Z2470,Z2470⟩,⟨Z3206,Z7813,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3390,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z973 91),Z4470,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1890 101),Z5491,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2695 u120 120),Z7033,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3651,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u88 Z1184 88),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2217 u108 108),(R Z5811 u120 120),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2860,(R (R Z7359 u34 34) u98 98),Z2860,Z2860⟩⟩,⟨⟨(R u10 Z682 10),Z3860,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1428 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2383,(R (R Z6256 u34 34) u98 98),Z2383,Z2383⟩,⟨Z3100,(R (R Z7691 u34 34) u98 98),Z3100,Z3100⟩⟩,⟨⟨Z784,Z4142,Z784,Z784⟩,⟨(R u27 Z1554 27),(R Z5150 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2523 121),Z6698,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3469,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1022 88),Z4542,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1957 u98 98),Z5623,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R u101 Z2738 101),Z7090,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u10 Z485 10),Z3727,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4766 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z5859 u120 120),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2933 121),Z7407,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z711,(R (R Z3976 u8 8) u72 72),Z711,Z711⟩,⟨Z1501,(R (R Z4903 u8 8) u72 72),Z1501,Z1501⟩,⟨Z2427,Z6390,Z2427,Z2427⟩,⟨(R u121 Z3144 121),(R (R Z7742 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z816,(R Z4176 u120 120),Z816,Z816⟩,⟨(R u91 Z1596 91),(R Z5187 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2582,Z6927,Z2582,Z2582⟩,Z3273⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3521,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4616,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z2036 u8 8) u36 36),(R Z5716 u36 36),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2796,Z7140,Z2796,Z2796⟩⟩,⟨⟨(R u68 Z596 68),Z3763,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R Z1358 u74 74),(R (R Z4801 u8 8) u72 72),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2310 101),(R (R Z6064 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2951 57),(R (R Z7452 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z731,(R (R Z4016 u8 8) u72 72),Z731,Z731⟩,⟨Z1517,Z5033,Z1517,Z1517⟩,⟨Z2445,(R (R Z6546 u34 34) u98 98),Z2445,Z2445⟩,⟨Z3187,(R (R Z7764 u34 34) u98 98),Z3187,Z3187⟩⟩,⟨⟨Z894,(R Z4300 u120 120),Z894,Z894⟩,⟨Z1648,Z5388,Z1648,Z1648⟩,⟨Z2627,Z6954,Z2627,Z2627⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3341,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z930,Z4420,Z930,Z930⟩,⟨(R Z1817 u103 103),(R Z5460 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2668 u36 36),Z7011,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z298,Z3603,Z298,Z298⟩,⟨Z1140,Z4704,Z1140,Z1140⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z5779 u36 36) u120 120),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2827,Z7317,Z2827,Z2827⟩⟩,⟨⟨Z670,Z3824,Z670,Z670⟩,⟨(R u27 Z1396 27),(R (R Z4858 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2359,(R (R Z6131 u34 34) u98 98),Z2359,Z2359⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7530 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z765,Z4096,Z765,Z765⟩,⟨Z1542,Z5106,Z1542,Z1542⟩,⟨Z2477,Z6590,Z2477,Z2477⟩,⟨Z3210,Z7838,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z982 91),Z4504,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),Z5552,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2699 u120 120),Z7057,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3666,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 Z1229 88),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2222,Z5820,Z2222,Z2222⟩,⟨Z2865,Z7366,Z2865,Z2865⟩⟩,⟨⟨Z686,Z3866,Z686,Z686⟩,⟨(R u21 Z1455 21),(R (R Z4887 u8 8) u72 72),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2398,Z6282,Z2398,Z2398⟩,⟨Z3105,(R (R Z7695 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨(R Z799 u8 8),Z4148,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1564 27),(R Z5161 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2541,Z6893,Z2541,Z2541⟩,Z3260⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3488,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1029 68),Z4552,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1962 37),(R Z5639 u120 120),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2755,(R (R Z7118 u34 34) u98 98),Z2755,Z2755⟩⟩,⟨⟨(R u91 Z541 91),Z3742,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4777 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2276,(R Z5870 u120 120),Z2276,Z2276⟩,⟨(R u121 Z2938 121),(R (R Z7434 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z3988 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1505,(R Z4956 u36 36),Z1505,Z1505⟩,⟨(R Z2433 u103 103),(R (R Z6496 u34 34) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3158,(R (R Z7746 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R Z827 u72 72),Z4184,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1606,Z5217,Z1606,Z1606⟩,⟨(R Z2591 u98 98),Z6931,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3277⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3539,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R u21 Z1102 21),Z4652,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z2059 u72 72) u103 103),Z5750,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R Z2800 u120 120),Z7147,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z621,Z3776,Z621,Z621⟩,⟨(R u91 Z1378 91),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),Z6081,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2973 121),Z7465,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z737,(R (R Z4024 u8 8) u72 72),Z737,Z737⟩,⟨Z1524,(R Z5043 u120 120),Z1524,Z1524⟩,⟨Z2449,(R (R Z6552 u34 34) u98 98),Z2449,Z2449⟩,⟨Z3194,(R (R Z7768 u34 34) u98 98),Z3194,Z3194⟩⟩,⟨⟨Z904,Z4320,Z904,Z904⟩,⟨Z1655,(R Z5404 u120 120),Z1655,Z1655⟩,⟨Z2641,Z6986,Z2641,Z2641⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3376,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R Z4432 u36 36),Z934,Z934⟩,⟨(R u68 Z1863 68),(R Z5468 u36 36),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2676,Z7025,Z2676,Z2676⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3616,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1160 21),(R Z4716 u120 120),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z5787 u36 36),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z2832,Z7347,Z2832,Z2832⟩⟩,⟨⟨Z674,Z3835,Z674,Z674⟩,⟨(R u27 Z1402 27),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2374,Z6162,Z2374,Z2374⟩,⟨(R u44 Z3066 44),Z7541,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z771,Z4120,Z771,Z771⟩,⟨Z1546,Z5118,Z1546,Z1546⟩,⟨(R Z2484 u108 108),Z6658,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3233,Z7847,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z35,Z3443,Z35,Z35⟩,⟨Z1004,Z4520,Z1004,Z1004⟩,⟨(R u101 Z1903 101),Z5596,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7065,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u10 Z472 10),Z3690,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R (R u88 Z1249 88) u120 120),(R (R Z4756 u8 8) u72 72),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u44 Z2229 44),(R Z5847 u120 120),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2873,Z7390,Z2873,Z2873⟩⟩,⟨⟨(R u10 Z690 10),Z3875,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1483,(R (R Z4891 u8 8) u72 72),Z1483,Z1483⟩,⟨Z2406,(R (R Z6312 u34 34) u98 98),Z2406,Z2406⟩,⟨(R u57 Z3118 57),Z7719,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4156,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1571 27),Z5171,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2554,Z6898,Z2554,Z2554⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1033 88),(R Z4584 u36 36),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u37 Z1972 37),Z5661,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2768,(R (R Z7129 u34 34) u98 98),Z2768,Z2768⟩⟩,⟨⟨(R u91 Z550 91),Z3747,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u10 Z1327 10),(R (R Z4782 u8 8) u72 72),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u37 Z2285 37),Z6030,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2942 121),Z7441,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4000 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1509,(R Z5015 u36 36),Z1509,Z1509⟩,⟨Z2437,(R (R Z6534 u34 34) u98 98),Z2437,Z2437⟩,⟨Z3172,(R (R Z7756 u34 34) u98 98),Z3172,Z3172⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4220,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1631 u24 24),Z5318,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2597,Z6940,Z2597,Z2597⟩,Z3281⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3568,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1112,Z4664,Z1112,Z1112⟩,⟨(R u57 Z2067 57),(R (R Z5757 u36 36) u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2804,Z7167,Z2804,Z2804⟩⟩,⟨⟨(R Z639 u5 5),Z3795,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1382 91),(R (R Z4827 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2329,Z6093,Z2329,Z2329⟩,⟨(R u121 Z2977 121),Z7477,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z750,(R (R (R Z4035 u8 8) u72 72) u120 120),Z750,Z750⟩,⟨Z1528,Z5072,Z1528,Z1528⟩,⟨(R u44 Z2453 44),(R (R Z6556 u34 34) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3198,Z7783,Z3198,Z3198⟩⟩,⟨⟨Z911,(R Z4332 u36 36),Z911,Z911⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5412 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2646,(R (R Z6993 u34 34) u98 98),Z2646,Z2646⟩,(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z945 27),(R Z4456 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1882 37),Z5475,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2683,Z7029,Z2683,Z2683⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3644,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u88 Z1180 88),Z4726,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2196,(R Z5798 u120 120),Z2196,Z2196⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7354 u34 34) u98 98),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u10 Z678 10),Z3841,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1423 91),(R (R Z4871 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2379,Z6250,Z2379,Z2379⟩,⟨Z3089,Z7559,Z3089,Z3089⟩⟩,⟨⟨Z775,Z4128,Z775,Z775⟩,⟨Z1550,Z5127,Z1550,Z1550⟩,⟨(R u57 Z2490 57),Z6680,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3245⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3449,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1015 u4 4) u24 24),Z4532,(R (R Z1015 u4 4) u24 24),(R (R Z1015 u4 4) u24 24)⟩,⟨(R u101 Z1935 101),(R Z5612 u36 36),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7084,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u10 Z481 10),Z3696,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R Z4761 u8 8) u72 72),(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨(R u44 Z2236 44),(R Z5853 u120 120),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2929 57),Z7402,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z701,Z3882,Z701,Z701⟩,⟨Z1496,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1496,Z1496⟩,⟨Z2414,Z6358,Z2414,Z2414⟩,⟨(R u121 Z3137 121),(R (R Z7737 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z809,Z4164,Z809,Z809⟩,⟨(R u91 Z1586 91),Z5177,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2571,Z6918,Z2571,Z2571⟩,Z3269⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3510,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4607 u120 120),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z2032 u36 36) u38 38),Z5696,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R Z2777 u38 38),(R (R Z7134 u34 34) u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z560,Z3753,Z560,Z560⟩,⟨(R Z1354 u74 74),(R (R Z4794 u8 8) u72 72),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2294 37),Z6060,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2947 57),(R (R Z7448 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z726,(R (R Z4008 u8 8) u72 72),Z726,Z726⟩,⟨Z1513,(R Z5025 u120 120),Z1513,Z1513⟩,⟨(R u44 Z2441 44),(R (R Z6538 u34 34) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3178,(R (R Z7760 u34 34) u98 98),Z3178,Z3178⟩⟩,⟨⟨(R u65 Z866 65),Z4272,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u88 Z1641 88),(R Z5376 u36 36),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2616,Z6945,Z2616,Z2616⟩,Z3285⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3575,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u88 Z1132 88),Z4672,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u121 Z2100 121),(R Z5768 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2808,Z7296,Z2808,Z2808⟩⟩,⟨⟨(R Z644 u5 5),Z3813,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1387 91),(R (R Z4836 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2342,Z6100,Z2342,Z2342⟩,⟨(R u121 Z2981 121),Z7513,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z754,(R (R Z4048 u8 8) u72 72),Z754,Z754⟩,⟨Z1533,(R Z5084 u120 120),Z1533,Z1533⟩,⟨Z2463,(R (R Z6561 u34 34) u98 98),Z2463,Z2463⟩,⟨Z3202,Z7803,Z3202,Z3202⟩⟩,⟨⟨Z920,(R Z4356 u120 120),Z920,Z920⟩,⟨(R Z1786 u36 36),Z5432,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2651,(R (R Z6998 u34 34) u98 98),Z2651,Z2651⟩,(R Z3316 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36074 ok36074)
