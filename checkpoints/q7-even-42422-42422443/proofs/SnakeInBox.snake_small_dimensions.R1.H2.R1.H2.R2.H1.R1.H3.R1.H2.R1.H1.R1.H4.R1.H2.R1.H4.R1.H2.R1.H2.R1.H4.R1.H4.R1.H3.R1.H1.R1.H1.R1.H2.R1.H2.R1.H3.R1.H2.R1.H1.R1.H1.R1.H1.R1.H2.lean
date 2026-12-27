import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s16749 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 135799216062478) (lf 155655) (lf 155655)) (node (lf 417827) (lf 129753378816036) (lf 417827) (lf 417827)) (lf 16712081637) (lf 3539315)) (node (node (lf 918828891447050372) (lf 12617932860) (lf 918828891447050372) (lf 918828891447050372)) (lf 35738222026805) (lf 8389566565) (lf 1144021519011135528)) (node (node (lf 18143888236565) (lf 81373255860236) (lf 18143888236565) (lf 18143888236565)) (lf 1459221260487139394) (lf 3195139) (lf 1117019164512288870)) (node (node (lf 31339370061833) (lf 7231916391796985692180) (lf 31339370061833) (lf 31339370061833)) (lf 1531287650685304852) (lf 3522871) (lf 864790096044884020))) (node (node (node (lf 1335443) (lf 98416626024474) (lf 1335443) (lf 1335443)) (node (lf 9002857885867424759972) (lf 12617039932) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8255283307) (lf 13087522846)) (node (node (lf 1812127763) (lf 2023494) (lf 1812127763) (lf 1812127763)) (lf 139101174472891) (lf 2040055) (lf 900827139937992756)) (node (node (lf 34636831121423) (lf 7231970430594467725324) (lf 34636831121423) (lf 34636831121423)) (lf 1477224663142154248) (lf 3195149) (lf 102265185058846)) (node (node (lf 1342130966965370914) (lf 10335027226) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 16711868569) (lf 3342661) (lf 9372026958916594040896))) (node (node (node (lf 4764803079) (lf 129754385448992) (lf 4764803079) (lf 4764803079)) (node (lf 1466519) (lf 1048646) (lf 1466519) (lf 1466519)) (lf 139104127590573) (lf 107212584484888)) (node (node (lf 7822230218758660702340) (lf 76974940848136) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953575599) (lf 16846250171) (lf 963877535526600768)) (node (node (lf 303139) (lf 666610818766503950) (lf 303139) (lf 303139)) (lf 1794255) (lf 3277083) (lf 109962840309806)) (node (node (lf 4228259887) (lf 11006148640) (lf 4228259887) (lf 4228259887)) (lf 16846119067) (lf 3391829) (lf 882803942382665736))) (node (node (node (lf 756688309476966532) (lf 846773490995847216) (lf 756688309476966532) (lf 756688309476966532)) (lf 12416622761) (lf 679987) (lf 878300893987373086)) (node (node (lf 10268893321) (lf 103363220307976) (lf 10268893321) (lf 10268893321)) (lf 869299194305118384) (lf 2089087) (lf 1026937276360065108)) (node (node (lf 8412490009117514285188) (lf 882783600880680974) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5436465167) (lf 3244331) (lf 9298023787849274884120)) (node (node (lf 1369155862660497448) (lf 655392) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 13134604257418382426148) (lf 3408231) (lf 98415686500364)))) (node (node (node (node (lf 1161964990027153414) (lf 846775146168942612) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 1466531) (lf 8707746005082144538672) (lf 1466531) (lf 1466531)) (lf 16711983273) (lf 3449251)) (node (node (lf 1216014782356905990) (lf 107764152778820) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 68723570860085) (lf 16980582645) (lf 136352529481848)) (node (node (lf 33537051025429) (lf 84671790792716) (lf 33537051025429) (lf 33537051025429)) (lf 8412670170696942895236) (lf 3326211) (lf 1135039060579942512)) (node (node (lf 10920724719606218145800) (lf 846758098504220692) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 2007253) (lf 3506491) (lf 963880282963492936))) (node (node (node (lf 9463472261) (lf 12013748250) (lf 9463472261) (lf 9463472261)) (node (lf 466995) (lf 12617515068) (lf 466995) (lf 466995)) (lf 15906726115) (lf 13087703092)) (node (node (lf 46730922074131) (lf 655411) (lf 46730922074131) (lf 46730922074131)) (lf 139101174472877) (lf 2039929) (lf 1116999922052169780)) (node (node (lf 87421577519247) (lf 107761535320076) (lf 87421577519247) (lf 87421577519247)) (lf 1646729) (lf 3326221) (lf 102265856147496)) (node (node (lf 103915728511117) (lf 107762474844186) (lf 103915728511117) (lf 103915728511117)) (lf 16711852185) (lf 3375433) (lf 9298276037806919712880))) (node (node (node (lf 4764917767) (lf 2023456) (lf 4764917767) (lf 4764917767)) (node (lf 9076653869361316282518) (lf 15838576720) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 9298240007368015970476) (lf 954870333587488792)) (node (node (lf 5838675991) (lf 81372987424776) (lf 5838675991) (lf 5838675991)) (lf 17114325179) (lf 70926889607277) (lf 1116999922857476160)) (node (node (lf 15235063971) (lf 792711602964267022) (lf 15235063971) (lf 15235063971)) (lf 1925339) (lf 3277089) (lf 105565599039546)) (node (node (lf 4228243471) (lf 1062946276330831904) (lf 4228243471) (lf 4228243471)) (lf 12913148743045081579550) (lf 3424599) (lf 135798813491208))) (node (node (node (lf 900812294652502150) (lf 135801497763888) (lf 900812294652502150) (lf 900812294652502150)) (lf 12953526425) (lf 2007219) (lf 1116999920575774750)) (node (node (lf 1269787) (lf 74773099495432) (lf 1269787) (lf 1269787)) (lf 106115624272048) (lf 17114775742) (lf 1135023667417153620)) (node (node (lf 3154452519) (lf 9530032142) (lf 3154452519) (lf 3154452519)) (lf 1513271052884099144) (lf 3178801) (lf 864790088797028380)) (node (node (lf 106114751783081) (lf 1048608) (lf 106114751783081) (lf 106114751783081)) (lf 15906676901) (lf 3178861) (lf 9395658764)))) (node (node (node (node (lf 1335429) (lf 1062947928283119636) (lf 1335429) (lf 1335429)) (node (lf 33538661720085) (lf 11811930160) (lf 33538661720085) (lf 33538661720085)) (lf 16711753897) (lf 3219847)) (node (node (lf 113811198828687) (lf 16577495108) (lf 113811198828687) (lf 113811198828687)) (lf 68723570810909) (lf 16980549845) (lf 900827139535339566)) (node (node (lf 33537319477261) (lf 76970511826956) (lf 33537319477261) (lf 33537319477261)) (lf 98531217821735768226848834) (lf 3383707) (lf 1144052856904466556)) (node (node (lf 11879653541) (lf 81370169262100) (lf 11879653541) (lf 11879653541)) (lf 16443416725) (lf 3350935) (lf 9298023803242437673012))) (node (node (node (lf 10000375941) (lf 96760446189600) (lf 10000375941) (lf 10000375941)) (node (lf 93696104730989123072213014) (lf 129755526299716) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1639371844329750628) (lf 14228676692)) (node (node (lf 46732801155093) (lf 129754385449054) (lf 46732801155093) (lf 46732801155093)) (lf 1135011022429913260) (lf 8523849851) (lf 900827140340645946)) (node (node (lf 104464276177038) (lf 9395896332) (lf 104464276177038) (lf 104464276177038)) (lf 876635) (lf 3293455) (lf 12081004596)) (node (node (lf 130304812884133) (lf 84668704227354) (lf 130304812884133) (lf 130304812884133)) (lf 16711753881) (lf 3293515) (lf 129754385539180))) (node (node (node (lf 1122313) (lf 846766893926080548) (lf 1122313) (lf 1122313)) (node (lf 4362543145) (lf 15838740588) (lf 4362543145) (lf 4362543145)) (lf 70926084186193) (lf 1135014318682636312)) (node (node (lf 10671562903) (lf 9127067656) (lf 10671562903) (lf 10671562903)) (lf 1581121) (lf 16980599021) (lf 963880284506996808)) (node (node (lf 1315079681179164706) (lf 9529720846) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 15906480325) (lf 3309861) (lf 109964048269376)) (node (node (lf 855780697969049742) (lf 13153894432) (lf 855780697969049742) (lf 855780697969049742)) (lf 15504007331) (lf 3539291) (lf 12013600776))) (node (node (node (lf 1269899) (lf 16577331248) (lf 1269899) (lf 1269899)) (lf 94905178124558541550665754) (lf 2056371) (lf 878297596123529256)) (node (node (lf 10404368998033204142098) (lf 9127460872) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 581699) (lf 70927023808625) (lf 1117010368419266646)) (node (node (lf 15503515811) (lf 9530507278) (lf 15503515811) (lf 15503515811)) (lf 184725470322760) (lf 3375413) (lf 1026926274868150300)) (node (node (lf 864788446912544936) (lf 107763145932836) (lf 864788446912544936) (lf 864788446912544936)) (lf 1892455) (lf 3309933) (lf 78068748386318)))) (node (node (node (node (lf 1597575) (lf 806234503587856410) (lf 1597575) (lf 1597575)) (node (lf 103915996881045) (lf 107764756545596) (lf 103915996881045) (lf 103915996881045)) (lf 1117019166727536808) (lf 3441023)) (node (node (lf 927837191354310794) (lf 129754385449030) (lf 927837191354310794) (lf 927837191354310794)) (lf 11658900734477227950108) (lf 991351) (lf 1135014320159031342)) (node (node (lf 1302559) (lf 76974404141068) (lf 1302559) (lf 1302559)) (lf 44535120453701) (lf 3227913) (lf 10603446300)) (node (node (lf 6789194545579406164104) (lf 9932767252) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 135254360342678) (lf 3195205) (lf 9150485886046581620800))) (node (node (node (lf 13221666949) (lf 135802839924768) (lf 13221666949) (lf 13221666949)) (node (lf 1515671) (lf 129749620604998) (lf 1515671) (lf 1515671)) (lf 139104396091627) (lf 16107724912)) (node (node (lf 117110136316053) (lf 630578716770140168) (lf 117110136316053) (lf 117110136316053)) (lf 4228341807) (lf 17114833147) (lf 1135014320964337722)) (node (node (lf 1297054836638056472) (lf 6493920524759159963662) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1794253) (lf 3277077) (lf 16912842876)) (node (node (lf 1062946280693858444) (lf 129752707727386) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12765696389844703002650) (lf 3260753) (lf 806229004821676040))) (node (node (node (lf 1188989885655097350) (lf 135800692457508) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 8120639529) (lf 16175177905) (lf 117660831105052)) (node (node (lf 18143619751945) (lf 792708305905909768) (lf 18143619751945) (lf 18143619751945)) (lf 70922862567457) (lf 139104664527037) (lf 1117002671837872200)) (node (node (lf 99517413531813) (lf 846754799969337358) (lf 99517413531813) (lf 99517413531813)) (lf 15906480269) (lf 3457321) (lf 125357748158536)) (node (node (lf 1450033) (lf 129749620408352) (lf 1450033) (lf 1450033)) (lf 64328745918533) (lf 3375461) (lf 1112479277309526028))) (node (node (node (lf 17985404941) (lf 103366106071100) (lf 17985404941) (lf 17985404941)) (lf 9224227824150620029082) (lf 8389599349) (lf 1026927928699289640)) (node (node (lf 981871590588432522) (lf 78074720927756) (lf 981871590588432522) (lf 981871590588432522)) (lf 1613893) (lf 70926889590849) (lf 1117018065000661092)) (node (node (lf 22542605918217) (lf 882786895388737556) (lf 22542605918217) (lf 22542605918217)) (lf 5839151123) (lf 3359031) (lf 1144019866924613660)) (node (node (lf 1080969475564863656) (lf 11006427172) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 16711999717) (lf 3359091) (lf 846754799298174990))))) (node (node (node (node (node (lf 286727) (lf 1062947927880466446) (lf 286727) (lf 286727)) (node (lf 417811) (lf 11006902308) (lf 417811) (lf 417811)) (lf 16175112393) (lf 3252619)) (node (node (lf 112161729912970) (lf 107764152582212) (lf 112161729912970) (lf 112161729912970)) (lf 35738222026781) (lf 8389566517) (lf 107215270019136)) (node (node (lf 18143888236557) (lf 7231817308207136849932) (lf 18143888236557) (lf 18143888236557)) (lf 8412670172896167502018) (lf 3227907) (lf 1135033563021803622)) (node (node (lf 10920724719606218145828) (lf 792714903646765076) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1745107) (lf 3227961) (lf 900825490133680192))) (node (node (node (lf 1597587) (lf 84667764465690) (lf 1597587) (lf 1597587)) (node (lf 9002857885867424759956) (lf 12617121852) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 893035) (lf 13087604776)) (node (node (lf 5570256915) (lf 12013535302) (lf 5570256915) (lf 5570256915)) (lf 139100906021045) (lf 2089207) (lf 954870335466537012)) (node (node (lf 52229017165839) (lf 846753700457709580) (lf 52229017165839) (lf 52229017165839)) (lf 1646789) (lf 3244301) (lf 11544100904)) (node (node (lf 103915728511141) (lf 738675006653104154) (lf 103915728511141) (lf 103915728511141)) (lf 1745097) (lf 3162439) (lf 9298276011418640646208))) (node (node (node (lf 1543626759) (lf 417824) (lf 1543626759) (lf 1543626759)) (node (lf 1564839) (lf 129749620605008) (lf 1564839) (lf 1564839)) (lf 9298240007368016167116) (lf 878297595049787416)) (node (node (lf 954862087049461892) (lf 639585916024897544) (lf 954862087049461892) (lf 954862087049461892)) (lf 12953575583) (lf 16846119099) (lf 1026927930309902400)) (node (node (lf 319523) (lf 693632413309550606) (lf 319523) (lf 319523)) (lf 1925327) (lf 3490077) (lf 102266661453876)) (node (node (lf 3288719375) (lf 90168543707168) (lf 3288719375) (lf 3288719375)) (lf 2072789) (lf 3490133) (lf 98415418064904))) (node (node (node (lf 900803497552822404) (lf 882803945067020336) (lf 900803497552822404) (lf 900803497552822404)) (lf 12416622745) (lf 111830139851395718072385586) (lf 878307491057238046)) (node (node (lf 10268876937) (lf 8707745983091911983112) (lf 10268876937) (lf 10268876937)) (lf 869299194305118384) (lf 14093889002893577470014) (lf 1035944475614822484)) (node (node (lf 8412526037914533249156) (lf 78070694854670) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 6375989319) (lf 3309867) (lf 98967589650460)) (node (node (lf 1369155863667154990) (lf 8590589984) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 15906676963) (lf 3457383) (lf 135799081844748)))) (node (node (node (node (lf 1106053) (lf 882803943187972116) (lf 1106053) (lf 1106053)) (node (lf 1466515) (lf 107763951239216) (lf 1466515) (lf 1466515)) (lf 16712081609) (lf 3473785)) (node (node (lf 1216014783430647814) (lf 1062957276212330564) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 68723570860061) (lf 16712114405) (lf 139651064365182)) (node (node (lf 33537051025421) (lf 738667307118886924) (lf 33537051025421) (lf 33537051025421)) (lf 8412670172895966150788) (lf 3514795) (lf 1144046259834699888)) (node (node (lf 92919941079177) (lf 107762072190996) (lf 92919941079177) (lf 92919941079177)) (lf 1745045) (lf 3195197) (lf 7084387489496965791790))) (node (node (node (lf 10000343173) (lf 16577151002) (lf 10000343173) (lf 10000343173)) (node (lf 516147) (lf 13153910852) (lf 516147) (lf 516147)) (lf 16846266603) (lf 13087752250)) (node (node (lf 46732801122323) (lf 1466448) (lf 46732801122323) (lf 46732801122323)) (lf 139100905971885) (lf 13872528070710259515448) (lf 1135014320561684532)) (node (node (lf 105014032031887) (lf 76972122750988) (lf 105014032031887) (lf 105014032031887)) (lf 745551) (lf 3162383) (lf 105564391079976)) (node (node (lf 130304812916909) (lf 84667764621338) (lf 130304812916909) (lf 130304812916909)) (lf 2040009) (lf 3162443) (lf 9372063014101892137072))) (node (node (node (lf 4765048839) (lf 12013535264) (lf 4765048839) (lf 4765048839)) (node (lf 3825639465) (lf 129750962896976) (lf 3825639465) (lf 3825639465)) (lf 9298226494919463764140) (lf 1026927927625547800)) (node (node (lf 2080563219) (lf 693629114774667272) (lf 2080563219) (lf 2080563219)) (lf 12819226783) (lf 68727732019261) (lf 1135014321366990912)) (node (node (lf 1351717) (lf 846754799298019342) (lf 1351717) (lf 1351717)) (lf 1925259) (lf 3326241) (lf 131953878499386)) (node (node (lf 11142112670088899641358) (lf 11811553312) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 12913288357382577569822) (lf 3473751) (lf 98415418261512))) (node (node (node (lf 900812294652502148) (lf 96762392371248) (lf 900812294652502148) (lf 900812294652502148)) (lf 16711688377) (lf 2056439) (lf 1135014319085289502)) (node (node (lf 32437673631771) (lf 1062924286098456584) (lf 32437673631771) (lf 32437673631771)) (lf 106115490054320) (lf 70927023841401) (lf 1144030866671910996)) (node (node (lf 6912548903) (lf 78071634460686) (lf 6912548903) (lf 6912548903)) (lf 184723389923400) (lf 3211569) (lf 900818886352863260)) (node (node (lf 132504104607919) (lf 96768029491236) (lf 132504104607919) (lf 132504104607919)) (lf 15369543845) (lf 3195245) (lf 12013633548)))) (node (node (node (node (lf 1597573) (lf 9932529684) (lf 1597573) (lf 1597573)) (node (lf 93091568025198314593337380) (lf 129754184122416) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1117024664420122824) (lf 3391869)) (node (node (lf 783713206178758790) (lf 12013142086) (lf 783713206178758790) (lf 783713206178758790)) (lf 11658630518499585720348) (lf 16980549813) (lf 1035935128356700206)) (node (node (lf 33537050976269) (lf 76971182915596) (lf 33537050976269) (lf 33537050976269)) (lf 98530627489893313900199942) (lf 3424519) (lf 86871619387416)) (node (node (lf 11342749833) (lf 1062930883168223252) (lf 11342749833) (lf 11342749833)) (lf 1761367) (lf 3375425) (lf 9371810779537410097204))) (node (node (node (lf 11074117765) (lf 96765009592352) (lf 11074117765) (lf 11074117765)) (node (lf 1515699) (lf 13154385988) (lf 1515699) (lf 1515699)) (lf 1639378441600868458) (lf 14362894422)) (node (node (lf 46732801187861) (lf 15838576691) (lf 46732801187861) (lf 46732801187861)) (lf 4362592315) (lf 8389615707) (lf 954870335869190202)) (node (node (lf 18144022470681) (lf 9396011020) (lf 18144022470681) (lf 18144022470681)) (lf 1486246157188972610) (lf 3326223) (lf 12886310976)) (node (node (lf 130303739076749) (lf 1062934181703188506) (lf 130303739076749) (lf 130303739076749)) (lf 1117010369560772760) (lf 3178833) (lf 806221308240166920))) (node (node (node (lf 22541666164743) (lf 846775147242684452) (lf 22541666164743) (lf 22541666164743)) (lf 4362543129) (lf 70926084186161) (lf 1144021517937393688)) (node (node (lf 1253401) (lf 74775380885512) (lf 1253401) (lf 1253401)) (lf 35738222010401) (lf 139105067180221) (lf 1026930679290298440)) (node (node (lf 1315106069458231330) (lf 90169483231246) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 13758931085) (lf 3326245) (lf 125357211287616)) (node (node (lf 104465417232550) (lf 107760730013728) (lf 104465417232550) (lf 104465417232550)) (lf 1876069) (lf 3162463) (lf 9127780360))) (node (node (node (lf 1155085) (lf 882808885621522483) (lf 1155085) (lf 1155085)) (lf 138001394393243) (lf 1859763) (lf 878307491728326696)) (node (node (lf 10404369013426501156891) (lf 129751499767816) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1614019) (lf 70927023808577) (lf 1135024766928781398)) (node (node (lf 15503581351) (lf 7231817312605183361044) (lf 15503581351) (lf 15503581351)) (lf 5839167571) (lf 3391797) (lf 1080969471201902620)) (node (node (lf 8855301943827497320616) (lf 90165322760228) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1612353544697692198) (lf 3342701) (lf 98415820406798)))) (node (node (node (node (lf 1204363) (lf 846775146571595802) (lf 1204363) (lf 1204363)) (node (lf 134702859460773) (lf 103359462293564) (lf 134702859460773) (lf 134702859460773)) (lf 1117024664419893416) (lf 13087473688)) (node (node (lf 7600842271574514024582) (lf 135805524607046) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11658900736126696718364) (lf 1040503) (lf 1144021519413788718)) (node (node (lf 18144022454287) (lf 738667309400621068) (lf 18144022454287) (lf 18144022454287)) (lf 40136939708425) (lf 3260681) (lf 1409052)) (node (node (lf 163831125229602) (lf 129752305074196) (lf 163831125229602) (lf 163831125229602)) (lf 1761481) (lf 3227973) (lf 8855401031261475225664))) (node (node (node (lf 13221798021) (lf 12013060128) (lf 13221798021) (lf 13221798021)) (node (lf 2023609) (lf 770118) (lf 2023609) (lf 2023609)) (lf 139104127639725) (lf 16644595832)) (node (node (lf 810731505810817156) (lf 7231754255613330292744) (lf 810731505810817156) (lf 810731505810817156)) (lf 4228341791) (lf 16980598971) (lf 1144021520219095098)) (node (node (lf 1297071879269629980) (lf 7231790287708884205582) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 1925325) (lf 3375385) (lf 98967723868206)) (node (node (lf 1062952877965025420) (lf 882795691481792544) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 1794259) (lf 3293521) (lf 98415417753608))) (node (node (node (lf 1188989886728839174) (lf 90165322604580) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 8120639513) (lf 16175169712) (lf 131954482479132)) (node (node (lf 31338296188949) (lf 96766150443016) (lf 31338296188949) (lf 31338296188949)) (lf 70922862469153) (lf 16980549821) (lf 1135017070347386952)) (node (node (lf 125906229469349) (lf 103363622961166) (lf 125906229469349) (lf 125906229469349)) (lf 1695823) (lf 3522857) (lf 810742501127651352)) (node (node (lf 35737416622121) (lf 573472) (lf 35737416622121) (lf 35737416622121)) (lf 59930162274341) (lf 3391845) (lf 846775145632071692))) (node (node (node (lf 17985404941) (lf 103360401735731) (lf 17985404941) (lf 17985404941)) (lf 1126003273486450842) (lf 8121131109) (lf 1080971124227833896)) (node (node (lf 981886983952621706) (lf 7231790286609372577804) (lf 981886983952621706) (lf 981886983952621706)) (lf 55531042054213) (lf 70926889525313) (lf 1135032463510175844)) (node (node (lf 26940786663433) (lf 81369229426708) (lf 26940786663433) (lf 26940786663433)) (lf 8043744303020015894674) (lf 3408183) (lf 1135017065582231580)) (node (node (lf 1466419) (lf 1062939679261327396) (lf 1466419) (lf 1466419)) (lf 16712081639) (lf 3391859) (lf 846775145766289422))))) (node (node (node (node (node (lf 286739) (lf 9529876494) (lf 286739) (lf 286739)) (node (lf 1482931) (lf 7231970450385677025328) (lf 1482931) (lf 1482931)) (lf 16175112361) (lf 3375481)) (node (node (lf 918828891447050372) (lf 135802839941188) (lf 918828891447050372) (lf 918828891447050372)) (lf 68723839311931) (lf 7852564565) (lf 109964250415176)) (node (node (lf 33537319477275) (lf 693631313126834188) (lf 33537319477275) (lf 33537319477275)) (lf 7822338331541218279556) (lf 3252619) (lf 1144040762276560998)) (node (node (lf 10920688686960707141640) (lf 96766955749396) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14295916693) (lf 3359035) (lf 954868685662224448))) (node (node (node (lf 1597603) (lf 1062947928685772826) (lf 1597603) (lf 1597603)) (node (lf 9002839869819446395028) (lf 12617236540) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 876643) (lf 1597612)) (node (node (lf 10403094675) (lf 16576938054) (lf 10403094675) (lf 10403094675)) (lf 139100906021037) (lf 2023655) (lf 1026927929504596020)) (node (node (lf 52228882915343) (lf 103363488743436) (lf 52228882915343) (lf 52228882915343)) (lf 13490495625) (lf 3260685) (lf 95668786282536)) (node (node (lf 97318390243469) (lf 96767358402586) (lf 97318390243469) (lf 97318390243469)) (lf 2040021) (lf 3211591) (lf 9372062987713613070400))) (node (node (node (lf 2617368583) (lf 1466400) (lf 2617368583) (lf 2617368583)) (node (lf 1564823) (lf 770128) (lf 1564823) (lf 1564823)) (lf 9298240007368016167084) (lf 878300893584719896)) (node (node (lf 954862087250813060) (lf 78074452492296) (lf 954862087250813060) (lf 954862087250813060)) (lf 17114341567) (lf 9372081034554964132026) (lf 1035935129564659776)) (node (node (lf 811043) (lf 84671925010446) (lf 811043) (lf 811043)) (lf 1794243) (lf 3178785) (lf 105565196386356)) (node (node (lf 34637904994319) (lf 882802288551657504) (lf 34637904994319) (lf 34637904994319)) (lf 138553096569036) (lf 3359063) (lf 135798813409288))) (node (node (node (lf 900812293645844612) (lf 1112496871911751728) (lf 900812293645844612) (lf 900812293645844612)) (lf 16711622837) (lf 2023669) (lf 954870333990141982)) (node (node (lf 12416393353) (lf 107761266884616) (lf 12416393353) (lf 12416393353)) (lf 106115624304824) (lf 17114808566) (lf 1080980471888609364)) (node (node (lf 8412526040113556504708) (lf 78071634378766) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5302181903) (lf 3408175) (lf 105564659515420)) (node (node (lf 1369155863667154984) (lf 15838576672) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 16443613413) (lf 3506535) (lf 98415686582284)))) (node (node (node (node (lf 1138821) (lf 1112496870032703508) (lf 1138821) (lf 1138821)) (node (lf 1482805) (lf 11811733552) (lf 1482805) (lf 1482805)) (lf 16712081577) (lf 3539321)) (node (node (lf 1216014783430770703) (lf 13153894451) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 35738221977629) (lf 16712114357) (lf 878300895061114926)) (node (node (lf 18143888187405) (lf 792710503452639244) (lf 18143888187405) (lf 18143888187405)) (lf 43435608825863) (lf 3547567) (lf 1135043458626453624)) (node (node (lf 11342766217) (lf 882786899415564308) (lf 11342766217) (lf 11342766217)) (lf 14295802005) (lf 3277117) (lf 7379562419573154644020))) (node (node (node (lf 11074084997) (lf 90163376324640) (lf 11074084997) (lf 11074084997)) (node (lf 417831) (lf 13153992772) (lf 417831) (lf 417831)) (lf 1941613) (lf 13087801408)) (node (node (lf 29139004497941) (lf 974928) (lf 29139004497941) (lf 29139004497941)) (lf 864795044787683500) (lf 1693419988264583224) (lf 1144021519816441908)) (node (node (lf 855771350710796430) (lf 1062926485121712140) (lf 855771350710796430) (lf 855771350710796430)) (lf 876623) (lf 3211535) (lf 109962437656616)) (node (node (lf 130304007577741) (lf 84668704145434) (lf 130304007577741) (lf 130304007577741)) (lf 1646745) (lf 3195211) (lf 9372081028500401651824))) (node (node (node (lf 79187223900077411688054791) (lf 16576938016) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 3825639449) (lf 1048656) (lf 3825639449) (lf 3825639449)) (lf 9298240007367613317292) (lf 1080971123154092056)) (node (node (lf 5838659603) (lf 74772159660040) (lf 5838659603) (lf 5838659603)) (lf 17114325167) (lf 70926889492541) (lf 1144021520621748288)) (node (node (lf 29139809902627) (lf 78070023454734) (lf 29139809902627) (lf 29139809902627)) (lf 8634058124478226382986) (lf 3195173) (lf 136351925076026)) (node (node (lf 97318524477583) (lf 882808885621522464) (lf 97318524477583) (lf 97318524477583)) (lf 6913040483) (lf 3490135) (lf 1062947927477813256))) (node (node (node (lf 1155211) (lf 11811577904) (lf 1155211) (lf 1155211)) (lf 1531963) (lf 2023651) (lf 1144021518340046878)) (node (node (lf 50031738724379) (lf 9127378952) (lf 50031738724379) (lf 50031738724379)) (lf 1597507) (lf 70927023841393) (lf 1026938375871692886)) (node (node (lf 6912598055) (lf 9530114062) (lf 6912598055) (lf 6912598055)) (lf 1513271052884099144) (lf 3244337) (lf 900825483422728220)) (node (node (lf 132504104607917) (lf 7231970443788607258660) (lf 132504104607917) (lf 132504104607917)) (lf 130307497435301) (lf 3244397) (lf 9396215820)))) (node (node (node (node (lf 1204359) (lf 12013699092) (lf 1204359) (lf 1204359)) (node (lf 93091568025198314593337364) (lf 11812208688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1117024664420122792) (lf 3416479)) (node (node (lf 927828394254614662) (lf 16576544838) (lf 927828394254614662) (lf 927828394254614662)) (lf 11658900736126696767540) (lf 16443547861) (lf 1080971124630487086)) (node (node (lf 10478020867438799962132) (lf 1062926485121400844) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 98531217785703672605851654) (lf 3178761) (lf 92369177608216)) (node (node (lf 101716705222793) (lf 9932685332) (lf 101716705222793) (lf 101716705222793)) (lf 12618104422856248672278) (lf 3547567) (lf 7822320312737077985344))) (node (node (node (lf 13221601413) (lf 103366105989152) (lf 13221601413) (lf 13221601413)) (node (lf 1564857) (lf 129749620490310) (lf 1564857) (lf 1564857)) (lf 1639378441399517284) (lf 15302418532)) (node (node (lf 10182836931263069331474) (lf 129754385612908) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 4362592303) (lf 8389615675) (lf 1080971125435793466)) (node (node (lf 35736342749209) (lf 129751768203276) (lf 35736342749209) (lf 35736342749209)) (lf 1695949) (lf 3178773) (lf 15302230116)) (node (node (lf 130304812884109) (lf 10335420442) (lf 130304812884109) (lf 130304812884109)) (lf 1794139) (lf 3211601) (lf 806222407751811080))) (node (node (node (lf 40134926082057) (lf 882803944261713956) (lf 40134926082057) (lf 40134926082057)) (lf 8120705081) (lf 62129722499121) (lf 107214061027356)) (node (node (lf 18143619768341) (lf 738665110377365512) (lf 18143619768341) (lf 18143619768341)) (lf 35738221944865) (lf 16980598973) (lf 1035937878545055816)) (node (node (lf 1315106070263537698) (lf 96766553096206) (lf 1315106070263537698) (lf 1315106070263537698)) (lf 1941709) (lf 3375401) (lf 131954281152576)) (node (node (lf 96768768655502) (lf 5369282592) (lf 96768768655502) (lf 96768768655502)) (lf 59930162520133) (lf 3318163) (lf 16577003528))) (node (node (node (lf 17985404941) (lf 882808893070671932) (lf 17985404941) (lf 17985404941)) (lf 855787295844221082) (lf 1728691) (lf 900827139132686376)) (node (node (lf 10404369013426366930962) (lf 9127854088) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1728707) (lf 70927023743041) (lf 1035953271707844708)) (node (node (lf 8486285992611741450374) (lf 693635711844433940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6107603027) (lf 3506485) (lf 1116998268757737500)) (node (node (lf 1080961229026328744) (lf 90166262284324) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 135255434215590) (lf 3285391) (lf 738668407637180430)))) (node (node (node (node (lf 1335435) (lf 882803943590625306) (lf 1335435) (lf 1335435)) (node (lf 134702859460757) (lf 103360401817660) (lf 134702859460757) (lf 134702859460757)) (lf 1117024664285675688) (lf 1138716)) (node (node (lf 1204243) (lf 573491) (lf 1204243) (lf 1204243)) (lf 106115557187765) (lf 974951) (lf 878304193998700596)) (node (node (lf 52229017165851) (lf 90169349013516) (lf 52229017165851) (lf 52229017165851)) (lf 44535120453641) (lf 3326217) (lf 12885426204)) (node (node (lf 163834346455074) (lf 1062930884510711828) (lf 163834346455074) (lf 163834346455074)) (lf 2040023) (lf 3260741) (lf 9150666030031676768320))) (node (node (node (lf 1105927) (lf 5369126944) (lf 1105927) (lf 1105927)) (node (lf 1564851) (lf 15838576710) (lf 1564851) (lf 1564851)) (lf 139104396091621) (lf 16913031292)) (node (node (lf 954846693886673028) (lf 630578719320277000) (lf 954846693886673028) (lf 954846693886673028)) (lf 4228243487) (lf 17114816747) (lf 900827140743299136)) (node (node (lf 1297071879269613592) (lf 666610815545278478) (lf 1297071879269613592) (lf 1297071879269613592)) (lf 1679499) (lf 3162395) (lf 102266258800686)) (node (node (lf 1062952877763625100) (lf 90165322481696) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 2056411) (lf 3342673) (lf 806234502379896840))) (node (node (node (lf 1188989886728962057) (lf 1062947929356861476) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 94300641436780481642561560) (lf 958515) (lf 136352529055772)) (node (node (lf 31338296188937) (lf 7231970428395444469768) (lf 31338296188937) (lf 31338296188937)) (lf 96716463925156082222497824) (lf 16980484285) (lf 1144024269602144328)) (node (node (lf 6641602578041397330052) (lf 8707745986390446866446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5436465223) (lf 3162411) (lf 864785696656195608)) (node (node (lf 62125695688745) (lf 8590508064) (lf 62125695688745) (lf 62125695688745)) (lf 64328208785445) (lf 3506533) (lf 882803942651101196))) (node (node (node (lf 94567463469188) (lf 1062952878165819452) (lf 94567463469188) (lf 94567463469188)) (lf 1126004372998078618) (lf 8121131093) (lf 1116999921246863400)) (node (node (lf 981886983751221386) (lf 666609715362562060) (lf 981886983751221386) (lf 981886983751221386)) (lf 1459212463588810818) (lf 70926621089857) (lf 1144039662764933220)) (node (node (lf 31339370061861) (lf 1062930883167911956) (lf 31339370061861) (lf 31339370061861)) (lf 1744981) (lf 3424567) (lf 783720903766032414)) (node (node (lf 434227) (lf 11006509092) (lf 434227) (lf 434227)) (lf 16175128745) (lf 3424627) (lf 882803942785318926))))) (node (node (node (node (node (lf 548883) (lf 12013649934) (lf 548883) (lf 548883)) (node (lf 1532083) (lf 103365904662576) (lf 1532083) (lf 1532083)) (lf 16711983305) (lf 3408249)) (node (node (lf 1171471) (lf 107764152664132) (lf 1171471) (lf 1171471)) (lf 33539064504349) (lf 7852564533) (lf 131954482970736)) (node (node (lf 15944730714125) (lf 693631313797922828) (lf 15944730714125) (lf 15944730714125)) (lf 8412634141899923931268) (lf 3318163) (lf 1117024662070427760)) (node (node (lf 10920724715757726105608) (lf 7231970434992514236436) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1745093) (lf 3440955) (lf 1144019870012129344))) (node (node (node (lf 7158066364012550996100) (lf 10335182874) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9002857884217955877012) (lf 129754989428796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1007723) (lf 13087653934)) (node (node (lf 1220629) (lf 129754385449040) (lf 1220629) (lf 1220629)) (lf 139101174472885) (lf 2023639) (lf 1080971125033140276)) (node (node (lf 52228882882575) (lf 882782498147827724) (lf 52228882882575) (lf 52228882882575)) (lf 13490495625) (lf 3293453) (lf 98967321215016)) (node (node (lf 130304007577765) (lf 7231970438291049119770) (lf 130304007577765) (lf 130304007577765)) (lf 1745049) (lf 3227975) (lf 9372081002112122585152))) (node (node (node (lf 4764852231) (lf 974880) (lf 4764852231) (lf 4764852231)) (node (lf 2023615) (lf 8590704720) (lf 2023615) (lf 2023615)) (lf 8855504637150434525356) (lf 878307490654584856)) (node (node (lf 2080579607) (lf 666607516339306504) (lf 2080579607) (lf 2080579607)) (lf 12819325087) (lf 2072701) (lf 1080971125838446656)) (node (node (lf 11208532131) (lf 738668406630514702) (lf 11208532131) (lf 11208532131)) (lf 1925315) (lf 3211553) (lf 109963242962996)) (node (node (lf 3154436111) (lf 96762392346656) (lf 3154436111) (lf 3154436111)) (lf 52232909938719) (lf 3408215) (lf 98415418146824))) (node (node (node (lf 7379454317793297612932) (lf 96761721282608) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12953526441) (lf 2056437) (lf 1080971123556745246)) (node (node (lf 828746454143238280) (lf 882780302345797640) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115624304816) (lf 140204511772862) (lf 1117009268907638868)) (node (node (lf 8412526040113757855876) (lf 1062927584633339918) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6375989263) (lf 3440943) (lf 109962706092060)) (node (node (lf 132503030849709) (lf 129750962896928) (lf 132503030849709) (lf 132503030849709)) (lf 15906676933) (lf 3539303) (lf 135799081926668)))) (node (node (node (node (lf 1204357) (lf 98416223567892) (lf 1204357) (lf 1204357)) (node (lf 33538930286613) (lf 11811815472) (lf 33538930286613) (lf 33538930286613)) (lf 16174882985) (lf 3187075)) (node (node (lf 9961593105864873598982) (lf 13154803780) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 68723839311925) (lf 16980549861) (lf 878307492130979886)) (node (node (lf 33537319477269) (lf 882782497342226444) (lf 33537319477269) (lf 33537319477269)) (lf 56630687899719) (lf 3358983) (lf 1144050657881211000)) (node (node (lf 97318121808009) (lf 81369229738004) (lf 97318121808009) (lf 97318121808009)) (lf 14295802005) (lf 3309885) (lf 9150449850652492824628))) (node (node (node (lf 13221568645) (lf 98417296834592) (lf 13221568645) (lf 13221568645)) (node (lf 417815) (lf 13154107460) (lf 417815) (lf 417815)) (lf 68727060930661) (lf 13423370312)) (node (node (lf 46731190542357) (lf 2023504) (lf 46731190542357) (lf 46731190542357)) (lf 1135012671898730676) (lf 2039993) (lf 878307492936286266)) (node (node (lf 104464276209814) (lf 9395814412) (lf 104464276209814) (lf 104464276209814)) (lf 876611) (lf 3244303) (lf 11678351406)) (node (node (lf 103915460010125) (lf 1062934181703106586) (lf 103915460010125) (lf 103915460010125)) (lf 2039961) (lf 3244363) (lf 9372081032898448162936))) (node (node (node (lf 9597689991) (lf 792723697793630244) (lf 9597689991) (lf 9597689991)) (node (lf 8120639541) (lf 15838576734) (lf 8120639541) (lf 8120639541)) (lf 1974385) (lf 1116999920173121560)) (node (node (lf 5838725143) (lf 1062924286098145288) (lf 5838725143) (lf 5838725143)) (lf 17114325151) (lf 14020102025499227619436) (lf 954873085252239432)) (node (node (lf 55528894308389) (lf 78070694543374) (lf 55528894308389) (lf 55528894308389)) (lf 1679557) (lf 3227941) (lf 138550948364346)) (node (node (lf 105015240155279) (lf 12616957984) (lf 105015240155279) (lf 105015240155279)) (lf 15504023779) (lf 3539287) (lf 9127223304))) (node (node (node (lf 1171595) (lf 12013928496) (lf 1171595) (lf 1171595)) (lf 4094124059) (lf 2056419) (lf 107213927809064)) (node (node (lf 10404224882845128286226) (lf 74775381196808) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 565315) (lf 70927023841345) (lf 1080981571400237142)) (node (node (lf 11745435815) (lf 129751902421006) (lf 11745435815) (lf 11745435815)) (lf 184725470322766) (lf 3309873) (lf 954868679756480540)) (node (node (lf 132504104607913) (lf 103365099356196) (lf 132504104607913) (lf 132504104607913)) (lf 9003074083391570215076) (lf 3260781) (lf 98415686975500)))) (node (node (node (node (lf 1335431) (lf 738675004706947098) (lf 1335431) (lf 1335431)) (node (lf 101716973625493) (lf 882808885755805756) (lf 101716973625493) (lf 101716973625493)) (lf 1080990369708572840) (lf 3383707)) (node (node (lf 927837190347636870) (lf 12013256774) (lf 927837190347636870) (lf 927837190347636870)) (lf 11658900736126696767516) (lf 16443416757) (lf 1116999921649516590)) (node (node (lf 10478020867438799962124) (lf 9395503116) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 1646665) (lf 3211529) (lf 102264782405656)) (node (node (lf 11879653513) (lf 1062930883168305172) (lf 11879653513) (lf 11879653513)) (lf 12618104419007622332438) (lf 3178821) (lf 8855337980866691924032))) (node (node (node (lf 11074183301) (lf 107764152565792) (lf 11074183301) (lf 11074183301)) (node (lf 1515687) (lf 655430) (lf 1515687) (lf 1515687)) (lf 1639378441600868452) (lf 15436636262)) (node (node (lf 10182981059645553180693) (lf 1466496) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 4362592287) (lf 8255266875) (lf 1116999922454822970)) (node (node (lf 10625612834976808796184) (lf 9396289548) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1679555) (lf 3227925) (lf 16107536496)) (node (node (lf 846773498580074636) (lf 84670985928730) (lf 846773498580074636) (lf 846773498580074636)) (lf 6376087579) (lf 3244369) (lf 806225706286743560))) (node (node (node (lf 1188972293469052934) (lf 98417297113124) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 3825541145) (lf 70926083956785) (lf 107215269134364)) (node (node (lf 18143619768329) (lf 90169080578056) (lf 18143619768329) (lf 18143619768329)) (lf 70922862567473) (lf 16980549869) (lf 1080973874818842696)) (node (node (lf 99517413499043) (lf 7231970431693979353102) (lf 99517413499043) (lf 99517413499043)) (lf 1679501) (lf 3408169) (lf 138551351017536)) (node (node (lf 104465417232526) (lf 6308806688) (lf 104465417232526) (lf 104465417232526)) (lf 55531981545509) (lf 3514795) (lf 806234502648332300))) (node (node (node (lf 2195469) (lf 882808889044140092) (lf 2195469) (lf 2195469)) (lf 1126004373065261234) (lf 9224480056518695862450) (lf 954870334661230632)) (node (node (lf 837756402512576650) (lf 639588115048153100) (lf 837756402512576650) (lf 837756402512576650)) (lf 1859779) (lf 70926889590897) (lf 1080989267981631588)) (node (node (lf 1384489) (lf 693635715065659412) (lf 1384489) (lf 1384489)) (lf 5704933395) (lf 3522869) (lf 1135012667535654940)) (node (node (lf 1080969475564880040) (lf 1062939679261245476) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 16175128805) (lf 3482023) (lf 806234502782550030)))) (node (node (node (node (lf 1597579) (lf 1112496870435356698) (lf 1597579) (lf 1597579)) (node (lf 6936804533563976614036) (lf 1062952873400778812) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1925227) (lf 1597468)) (node (node (lf 1812111379) (lf 1466438) (lf 1812111379) (lf 1812111379)) (lf 106115557187757) (lf 974935) (lf 878307492533633076)) (node (node (lf 18144022421519) (lf 96766418878476) (lf 18144022421519) (lf 18144022421519)) (lf 44535120437257) (lf 3178765) (lf 95668115193886)) (node (node (lf 163834346553378) (lf 84667764310042) (lf 163834346553378) (lf 163834346553378)) (lf 1761433) (lf 3293509) (lf 9298239982621621616704))) (node (node (node (lf 1006706695) (lf 6308651040) (lf 1006706695) (lf 1006706695)) (node (lf 1466535) (lf 129750962896966) (lf 1466535) (lf 1466535)) (lf 139104396091565) (lf 17047249022)) (node (node (lf 954862087250813074) (lf 630578719991365640) (lf 954862087250813074) (lf 954862087250813074)) (lf 12953575611) (lf 17114816699) (lf 954870336271843392)) (node (node (lf 1335331) (lf 81373390077966) (lf 1335331) (lf 1335331)) (lf 1695939) (lf 3195163) (lf 105564793733166)) (node (node (lf 1433647) (lf 1062939679260966944) (lf 1433647) (lf 1433647)) (lf 1794203) (lf 3375445) (lf 846775145363636232))) (node (node (node (lf 110512261111943) (lf 11006271524) (lf 110512261111943) (lf 110512261111943)) (lf 12953526453) (lf 1007667) (lf 138551552344092)) (node (node (lf 10330428896601853558792) (lf 846751501434454024) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115691421873) (lf 1139548161054703804) (lf 963886881576763476)) (node (node (lf 8412526040113757855906) (lf 107761669537806) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 6376005711) (lf 3195179) (lf 8855301930079440338968)) (node (node (lf 62126769446959) (lf 129749620490272) (lf 62126769446959) (lf 62126769446959)) (lf 13134604257418382426180) (lf 3359079) (lf 1112496869495832588))) (node (node (node (lf 112159649513604) (lf 12616958003) (lf 112159649513604) (lf 112159649513604)) (lf 1548349) (lf 8121131061) (lf 1135014319756378152)) (node (node (lf 8043618172539877081226) (lf 666609716033650700) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1459221259681833026) (lf 3162371) (lf 1080990367493259366)) (node (node (lf 26940786647049) (lf 738671708118220820) (lf 26940786647049) (lf 26940786647049)) (lf 46734814781461) (lf 3506487) (lf 7379562412976084877352)) (node (node (lf 483379) (lf 11006623780) (lf 483379) (lf 483379)) (lf 16711999657) (lf 3506547) (lf 98415820718094))))))
set_option maxRecDepth 524288 in
private def p16749 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x21404c8a1a91fb027c05a48bd80460d322fac0d3017917c625d82768bdf0bdc23b40998bde02642f882d501320cb40f1856b0c2217ac219896706ce2bd22f8c1c312d117be04c894d15e217ac308856b14be16360e181e28b1718442c5453d950e17a214bc32b158d02660428a1b0be201bc042809913aa0b54087832d146a2b7c4c78433006202941df85ef01fa17d4136858d052a08345534099810a17c445e809902320b54037832d146a10cc2f7853d0bea26ac2c6829704da0d5c1df80fd001e01fa04cc8bd05aa0214037835b065a026451a48bd83b20b9c4ee82d70e3917c62f88a1f15ce248a2f8c06f065a17c448282d515f20444087892d11fa10cc05283bf0bd617bc07e86110bea09b42b5858d052a07941068aa7005600dc45e817f123524164ec8ae7122117c619689d705aa26bc08c892b0be210cc49680790a4218442a3813a8be30b541ad85eb0c22151c2b5813703c607940df812b01a60b542f785f10bea17542c68527053601e41068905117a05fc06c891b11fa00dc05280ba935f01bc1ad832d15de18442b581e303ca06fc04d800b002e013c4d7817703b217bc2f885f50baa16342938079117a05fc57d891a9257275c1968a1d125a24ac21949af886626ba495c5f10baa149c03c892b023a14f256fc9d5020a26aa04cc43301322bfc2f54a5f85ae277250ec085065a01e429385d50be210cc51a49f78bde0a5c4fac5f50b19275e5788a5f122114a62c88528810b02141b0835f12c902161af8085143926b6014899186ae01fa042c35f06b6275c57a82d50bd618442b581e3037e0214474812b809e025a042c35f13ae2bd42f785f505aa17ac308856b03ca16342a38897147201bc4fb811903b20d6c573817f125627d41ab8033160204140878085135a264409580a5077e03f413b846709822b7c1a682e70d952c0609b829b01a603641068991071603122a4c5f50a912bfe30881bf0ad6078a57cc111020a241229ec32b0a7a17a24fbca4106c227dc4b44af380da2be24fbcaf300da0d6c4fb4afd80e202941754af395e62b9c4974af386c20d6c4b38a1f00de0b5c4d789f7812a002c57949af80de287c0ec835b125a2bbc308856b03c607940df8177013600540058017009e23ac0bf807713ee149c2ea858f15f6042c17589ae95f70a6c10681bb02b92be6027809495ef044403c4af5865a10cc51c4af386ae01bc03f4af1865a10cc4ec4aef8a4217ac196843300ee24b2573c32d15cd2b060818ae3013e2b022a0c5f50a8114f6307853d04de03ca576c02f00cd2b9e573807695d70e3405e4a5f94be01e219ec337067a2ba61058209004d2b9e52f84328adf17542b7401b8036003c1ac808495cb00e41a7838f06092b8e086807494a705ac5294ae180f6297c21844bf8baa17c2164c4a3059212fa56fc2a50976137a56ec02f064a0c22295c52b0c1e145256dc5990b692b6603b836b15af14a42c885bc95ab09ac16282e28a33180c28c4ad38c2217aa568c19302b909c60ff80eb04e12b3e0ff8270959b08e411a812c95970edc09280f0959309141744ac7813e03c2562cabd00ed166630885989587147c03a4ac181e22afe531851e957b14a42c885a0957702c410a45858c2e161255ac49915692ae612280e6956f25e447d810312e52abe1f18476819f033c1b9839689cf128c273824507312aa622b8453149111fe0fe847f15512aae1c18476955312641278aa894e7123c55545c5955e17122bbc183046229cc2aa450d8a1a15da10ac1fd04292ad61b984ad0702181c2e0c6150b812ace10282a704be124c1114ab18972139625184e4952b12e42518a94955f185c30245f784b2126455745598bee1562113c205044d2abe0c484ad155b15642fb860a955710f426f4aa9895a084c2b98606954f0e2c061450b86e6142c2e18380954b148430885468bf30b1417445e38b9617dc2f145118a2217e4231453b8f5614ea2b9c6150ae512fe25f84e68af314442bc82308bbf185c2ef459388e20922274c4a309d10b762c982dc95470c643e14aa189460b34274427d840e09f254fc38706092a7610384a3097e11da54dc49d14a508861028220844b08141124a9981c6019a13ec4bf04f922fe2ef86170aa922ee21184328f57185c2e241d7917e22ec18c88bc83ab075412181d68a7317d429c42eb877e03e210fc205043d09ee10384bb04f509d6103827485cf0bac11a82e68f531e743d484ef0f552a5e01a807e952b0b142734a9380da06cc1ac803301012a462f6859b8c06166a547c24305c52a361ab803100fd15f60e582310ace18242be4a8b80da00d41a9808095130694040409780de025a0f0c07703c21484308856a950f183c2ae450580ee148c282859b05fd158e17783db05fd141e2838562950b0bbc17f81551507167c2a8c5d50aa1157e308855e94c329842af4a5d94ba01da540c17f14ff0c6c53ec04100b529ee00b801114f3065c0324a778c2a17ea2d1c60f0b4529d6211843094e7185c2bc4a71831e0192537c0d9027129b62ae860f0a3d29ae023808a94d30b3c52bc4b914ad299e28f8a658c1e14aa531c60f0a792986308852c94bf17c42ea852694bb054c52dc5230a9f180c2a74a5986e60e5252bc4a309cd09f6164827c84f30b2425f827882e705cc1fa4a55879a0f82529c3cd07e5) (q (ReplayFast.packedGroup 6 0x5b40ce4145828205140a185568b4b010428b85a500b2016c18a8257165d2d9e30985d696cb0dcc1c085bf0bbe175a2abc1830aae0f825b1c5b506d52d861a4844696bf2b1417e45578b5e155a5aecb5906d52d6e1df80fc95132a2428a4a59894210521c7c3eb071d0c2e2818522807700ec1f5830a8a6714cc2de45f3813e29622a9c1530aa617ca5acc51d0b792d5e0208b0a82a705040a94b558b4e16da5a9c5bb06d92d4656b80768ad329942b44b4f86ce048c0464b4d80062cfa2aec55d0ac5005600a80669697050417f855d03392d26001805a9227038c4894a839506054a2bec2b90af92d1e018835306092d161ed83009687011c1b2808895e70ca40344307864e0c1a182c32306092a361918a8c85972bcc165812a9683070c0cd4b3f88460672590c0fd164203e20afc19302c5035606a815e967b05040044b3b813e2cc259cc1ad01010a5e01f8b1d0a2e145429f8a65052d296617880470236002452c4b3781ca03841244afb812a2bec04b4b3584c6088a1c2c38516252bee1658afa94e300b40278a709667029407e4ac1823a0edc5604b31823a0edc078414d829a13fa585c10d16162c722e1c5c30b552cbe0b58b2d917e175a595c373072a0e042e085c6895f12342578220860b0e3418245558af215540c44a6d8846067c5368078953300ac54c4b2986ce2ca214bc11b052e0222594c12301112c9e052802b0716038c05e4b25808e0d9408d8103160602221c8c35509ae0e441e24b23878a03f4590c2c70b292c7e01f8058957b2af403a4b1d81b2016258dc02900fd2c661ac8393835a020a1a8c39306fa0eca183c351060d2b2e0168aca962f0b041714b1580ee2af655e82fe962710ac21484769623046417545fb8bf601da583c3bd08ee10ac1a64aeb80722baa1f6c35107d914ae295805692cf00840b043ed87da259a062c17f160e29f205fc0c5001e02fa587c35508862c3626b8a1d89a20ef450e84769617297c03a4b0995022c1e52f80768bf717ec28f4af980762be2183c3e7060d2c1658185f0958713fc5614a5387ce294a581ca6700f52abe1f28aae96030cd41a1844695f30d441f68af895ff11641f4844695cb00cc0d2807c9597064c0304a8994ca022252cc52d0111023e0478a610339294e01a835715f124160a0819c8c2f0cd403f461586360bf229ec14107b6067429e84308c2717442f04611832e07da093c1270b01183e05280f8871f0d3c01c838f0615182601f80888c0729942ff4601814a02f22ffc1c3011904960928acb0bfb000404445fb94ca17c60e18a6a8bb7070c045406b86ba01aa282c2ef0a09033e24f80ce8baf127452945d580da2a221f9c49d07e50bf617782fc86030bbc18042ff85de0bfa1cac49f0729174e24f8a588957126425544ad893212b21cbc49f072d138e24d84e286230bc4188431585e20c52109c1fd04250c4e17883128b2b081c2f84591920a02661ae80988ab716542ad45838c12160a280c6090a0114262c885088aa716442a945338b2214ca2bfc6110afd002630880088a9b18442a645cd8bae17322e1c5d70b85150e2eb85428ba318542fd45b18c2a184a2d7c6150bb5013630b804c8b1f17542c7425d8c060972281c6030a05169e30185a68a1f183c28744ff8c1e13fa2d6c60f0ba5118e30084628b5717fc23145838bfa118a1dcc5d107710cce2d783328aff16b419945138b620cca287c5ab066509762c1825c846315fc118404d8a1e0132280c5130099002628080088a13142400445038a06002227fc4ff001129ae1b28a6a860f00bc1834add85e62b72175c07105d503ee03880fa81ef01c407b40fd80e203f207fc07101fd024e0378092813701bc04d40f980e203e21bdc2f506f5020e036808280fb01b403e430585e60c12111c205044505ce252817287eb12941fa430385e60c0a185c2f306150c261798308860f0bcc183409580de0252040c06d010101fe036807e8733129c1cc4a8d85e62b924cfc06d15190ef61de899e95f707341244af985e60e1c185414d829a02d257ac42315c1148630885208a0b0f6c28245218a4201da578caf10179264603689908aef095c2bb4af1802a018245fc8bf03052bbe5488430935b01b44d64a7794ee0db228ec5910a392a5e1a7806d152d29de2da857b943e01d2035c31d06d901a6034800b00d5059e179834f070e00ec182415f8462118c53b857a8023059c008815e933f0eec23b4905920a0d8c52249138652018a483c9130222241a489c9130216267a573c21113f9160611885950b0114fe308853e879f107420d83cf07e92b7e016819302cd2b1e0428aa9158e0d745264a9f85e60d3c193802f153d2b1e51e8455146d297e28b8a1f8c22148250ec2f50699259e179803b060d09e610382788abb259c2ae4a1b846e074a4d7c2d503c50216042835d135e288a2fdc5fb08c5278e07a8005033d276601880a50185275e00b816093ab0b5c4f14907820a241a4d7c08503b20b9c4d782d503b2116c3aa49af86ba27824d5c105021e25d22f5c5eb0c2216d24c7c37d078902165108a3d010a133452045378c0614da4b3c60f0b2d172630485c8925b05bc0e94277840e09da495c04f00520192491c13d0b7a152e2c8854a92370b5409d491185e600bc19283068ecb0b9c3b24905946e02661af8a3a810b) (ReplayFast.packedGroup 6 0x1f4230822f040608b422e81ff04020bbc19781a100ee147c2918a6309fe166c18082ff063e0c64026874d0b7e0e0408380f506620d4a3a6c3e9102d06861e984dd06aa06845eb474b97b60fa4416450387a60cbc1f4884e861b1d2c281844f003a0c344358a230e9a20f2186c01d061a1fc403b8527143e163c2da8bdb16c620fa3f8c87b16a22d8a186c8611062044403a8a1f0b6a0bbc1858867174a0c345b7474b86aa13743a5844a8e9f0ce41a4844a8a0707fc10083550a06111a3a6cbdb13ea01da3a5c41f06a70d4c446474388b22b6a306cb7900e912be19a8343089512ae1c183c48453129452c401d803a080c10082ef00ee147c27f889d00821f3a0d0c37d03132b14180401d88b201f400e87f500fa00740d087f917be04443f8401d88b206841aa805103b208a411681ff03fa22cc0cb8be103ea07e421581cf04ee1ca43a1874b031212bc00e855b0e9a1d3c30684aa8343116426e8355089211141a483d3131e2b0c01e81a110091fd645987f4834313741aa8449083e0d0c0ff82010342025a5f0c44903fe07f40cb8aff03ea07e40e7801d0b2a1d0a5efc0750a4e163c0ff81fd065e0a641e984c708892f7610c80108be70d942f948b3834e22ca255c4f709552f5623d84ac95ff069c57f4b7f86b22f525bbc36516fd0c1601c830495df2bbc17f42a786ae2ee200ec2a7003902e613180b8900b01f44024b418686112256dc4dd0889263e2b0859b131d2b0e1778203040213fc2cb898f931e0c02545c1ab0ad1244e488836c8ad30d542b4491195b60bfa459c19708b200b41f48161028e052419483f5082d22360ff8201033d078e16d81e290bf13745eb46118a0e2dd2197c0770a4e154419745098056244a185c20304022b0a03ec07d0fd20c2c44e4503883e0d4c0cf432f840207f40aa41a586c20bbc1018201007e0c7c1b685090b7901f645481a5065e00fc03e432f834a0cbc03ec7cf005201f2197c361034a080c1008a8b111a0bbc27f85b317290a56018807c834b080c0ff8201168221b40d287cf007e0a543f481ad11662dd42b0850305e2227214ac20303fe080403b85270a3e141c27f832f033d06965a0886d03fe08040d287e9052a217c0d38bde852b2d0443681a50fd22ddc5a0886d122222cc1aa8be110fe07fc10081fd0aa2141c2c78155033e066c1e9841f037e07fc0fe84590886131c14a82d10c21244610081fd17ba149c2a8815507a60f6c446834f12212f765a0886d034a2f725f0cb4110da06943f481ff040206ac5efc8b316ea0d4e2838b76834b07fc10081fd089a0694459885f16ea0d4c2b0854f02a90d4e1e983db111a0d4c488430b808e0bc4101820106152f6e0ff81fd02222f6a5eec0770fd12d060e18b410a0e14c4535889c97b70b541494b4183fe08045a04b9180822e425ecc35d063a2eb25ebc3bf07892f560da808097a72cdc0334bd196a20dba5c4c02f064e29e230bcb51171105be027802900fe185c19a816e979f0c642b14bcd86be0daa5e5c03f16512c8e1a685ef85ea17ba307c357014b02941df8b230c1d2cee0808b3a979305fc5da4bc782fe1c8a1f3c3e706052f162cb85a10b36299428e85b70116016c0ee836c95072a0c17f4bc3806202025e0c487042916160b68a9a84470e2c11143a9875202ea2b8c5850ae112ae23c84aa977f120c10a401d84be124c110400d803a00340c7816094b7296c0aa430b861601da5dec26504452eee15583c493eb27d429245eb8bd610ca2b4c4dd08910236046856903c5176e5a8806a89b7136c23b45b98bb629942dc492381b2248a5dcc033035e02025dac041063a2ed40354bb784c6087a5c5c1a91715010e021811f01112a26071806893af2a2402c400b8016275a5dacb5900b50986130821e96c70d7c1b74b6186ba2d8a45ec33916c10c260178308878307fc15d858084e701c41e0827311792ece2b1859f0a0e12fc1ed814108462a145ba8435041a09b426382b081070d640da808297630b540f2432388aa108c1b785eb08610b2e18f82fc82df0b2c0b7430386460e1c1814421879a10843098a9a8287050c54d4baf86aa0d2421c83c4975b010418a4bab8a3a01725d4c37d16bd2e9e1f48444834306fc0d0457d8afa067a5d2c07515ae2e125d1c60d09592e865ae8058973f010418d8058973b06440084b9b86e60e025ccc2c3172d1dc622b83708edf1db43b782fb0ee12e5e13482e48b5f12b42d78606917b22f407e4b95863e0daa55cc26915720b922c6c2d50b19008601b80c10042058a5bdc36516f52e4e1b0836a86070d3c1814b8b86ae020a167c2cf09d102e605c8b8a97230c7c02c4b8f8fee00fc3de45b98b660db2092ca6314ca0d9c09245418a8216e25c6c5410a4a01ea5c5c49704492e261b0836c970f2b6c1b64b3996720db25c2c35d06d92e0e01f805a96a71154597408583c602142b78b52970311541b74b7f808e0c5214bc101052d2df6081807882df018c032816f166d1136014844c96f7011c1894b7995ae0dba5bbc52700ed2dd6211819e96e701041894b3995b60bf230bc0290c2e04aa226c35916711116222833b08992dc602a85f696df0c641b54b6d859a295a5b5c32d0b6e0db25b4c45500d52cbe1b0836d0a66022a2d2c523143e166c2b185a505fd17565aa806a833b00cc2ea41438286))) (q (q (ReplayFast.packedGroup 6 0xe2c3f88453136a0b5408e83b7020a04dc06980bd013a03c453185451235114e51189b1020a108c1378453148d151e4788a490bc21d7c51182d50f2e25fc06c810f0a8e146c2a4813c8a8f25fc58e804113e504de08e8059026e00042a3853f16611e5e01989908ebf178415389fc8beb04dc04e85f4800b001405a40498092151c29f83308c27027458845e18ac60f6c0bf85a1150614745a445df80ba24c2265c05900b6034c0bb802088270e2c2094375837e2cfa02ec00302de0dd402e84cb0ba30d7450644cb80ba132c2e885e10bbd183e5c385628bc316d42cc856313d5174602e89cb00ba17442efcbcd1421174602e88db0296174450645d98b6e2e522e8c5b50b320bfc2db85190b66168c0208bad1722016c2c3c5d702d6037445f44cb80ba284a219c05b07ba2d92210c105066309bc079405d8662161c02e83c713810cc6198805d0b0e1154210836d054e2b1a210c2a7158e16d42cc82ff07aa0f6416585b30b462b4c22a88471086276c4e78421176a2dcc5d6843306e6175c26586128b0f01744f2457f88ae279a1dac5d30bc6175a02ec05d08aa0dc42c3805d066216d456984551176131c211859905960df41e3835705de0f141da857f06be27fa02ec58700ba0cc22e1cb4902a101762e185b50b320b2c1be85b70a321534500817f0282054402e820d01a6036405f899a8b8f11545d845878b0e115415385c7158e0db22e3c58706620a9c22a85b515a622ec26384230b320b2c1be835705de2b1c2bf83b50789108602084208b0f161c2e1cbcd149d161e2c385bf88ae29422c3c3310b6a166417f82cb090a0df42de854b054e161c2df82db08b60b9c3cb83ab07360eb43ce879b0ebe096c55a45bf854e293c4ce860f144e01244dc4587854e036422d82e714a20b6c3af83ad0f2d160e0bb81628aa705ec2a9445385ae114a259c3730b862e6a198c8f308aa12cc198836c89670cc42da859909660df417e44b3884616d4177857f076a115421185b515a610cc2638357078902a605484fe86eb0dd448f442186ba16d42d985b70b32168c28c82cb05fe2eb45b9805b090a05ac1b98420878f11543e24375926a05bc25984550fda1fa421183c706ea24ba259c00311810dd61ea83d908aa0bbc5b4835d176a16d42d98ad30b3215fc2d1843305960dd42598b6717591576242855394aa2a6c2ef85d8800726b40014509809e1422288c55d0f8d000e49889ad00050f1e2118aee872b0f6c54143818652064c4954311865224aa0f1c45703c5000e49a891f02de24bc001835d08aa03d42da85990aa506ee0b08163043206ea001c003122d07762e685d2810b0b5404241c182c60f4c53a400388aa24bc1ae80f50b6a2b4c53a83d507b20f4c211843305de15fc2de854b0b66168c2cc855f0a7e064c0b7832903820fc418887ed0fd224cc1e3800305f9070622d841682870ca45e94049823a0772001c4b306ea17442c185110bc2171c2c385bf02860e0418a83110006012459f8b75072a070459d8acf021e246a3e3c42312091f162b183db0b362dac57745538ac624721b4c35f06d1104e10c80be83bb041448d416f82de077420987c906362252209c31f06321f120eec16f094211b423284a5062e0be40ee87e71256064c1f7845b0825077618b83190fc6226c434892b08aa05dc0c9885907b6154c53a41d787b612fc2118a750a0e15440a981dd120905be0b781d70fca205c3e3831b1125205e0278029100b0cf458d41d7862e0c7c18c87d108e611a417c806f009e1f8444c802912562ba40c9885707de0f6c31a416f83ae05bc3fc445388a613344fb84328c1f27641ab83bf052a2eec30747f9946e0c6c47847f187160a9c30743238716183a0b7c31702de0c8a29ec4230a791e2e16d813a864724c40ebc319063e0be43c581d711d6236419888e908aa2d8c2da83230fe22352191c3db06451fd61ab8bd68fe32b4c22a842308660a9c46f84cd11dd1e2e3a6831702dd1d3618c892e8e97043c09e43c9823a0edc1e445b185aa09bc3c540fb877e03ea2b3c2c305c1159616d81e48a1f044409d4503877e2cca280c2d90275133e088811312f51186037804f005a2ba222fc011156607e222ec00f12cd0ce619c834908910d4e1aa8445175e112a198c35d06be23a2197c1ab15b50c365a8836c86030d5458342b1866a2d0214cc911179908be1af822d876e143a115c459174d03ce1db811d01e5080e027802b14f1080610282070561072e105820701f904a604a812915f506861d7806881eb0c641b6401d803a03d403b85270b1e21fc5ed884283370c645c240f580ee287c2da82ef0402080c28f84ff0a4e163c283801d00fa08bc116822b03fe10b40cf819b065a072c2b385650b6203d422f845d03fe07f441e8a2302220a6414982d9099d03d61b58b950632140200ec20303fe01dc28f8a6306a60cb4198841f003a03d41808826803b07fc00e80770a4e141c100835509ba066c0d08353083e0cb450f85b50aa206c40fe8301061a0dbc22781dd088605443a6810310590c3641e810310450c0603b8a1f0b6a148c2cd84dd06aa2f5c1be830107a6110c227836f1151068600e81ab10d9013603d89f505250076186804d07a60074281832f034201dc293858f0e9506861f48850809b0c341e9804d065e0fa442d404d87a6) (ReplayFast.packedGroup 6 0x166c2118141168a144c0cf815501da02cc4ba416f82de26ca00bc07b0a4e147c5bc84bf14c6005c45d89b3132e2cec5214017802e2bd44ef415d841e0c5c027819700d2080c538807301ca038411581cd039e06f40fc81eb05a602541ad833506820574235859285a708ac18b819700d2073c07280e1009e01940078091009e04bc1df80fd039609dc2358afa84570c5c0cb8069041e29c4039804f0456024a0aec44f05a62f440ae42d380f6149c25f844f062e0e9c1e284c714e61dbc5bc8a2305a6277c16c8a4a85a7113c4fe83db086d07e65cb81f884572e640de81f0841f116418b819700d2013c0a8c1510343065c22c841b00d206160e683af079d05460498b9903ed051617f82fd07a60df41a94059834e08aa029c35d16dd00ae015820f0a36065c22c832903421072015c05911e2014c02c80770a46166c17f8b5f005603c417781d9028a266202cc45300a7231419c8331041e06141078b5f00ee148c28c833106720cac0d385370a4e154428f82ef12b6254c0a0821100b205440008053016906161aa80770a46166c17f83d316be0df422c8185117a111c4ad834702260b4a19cc02b127d0cc603b85230b360bfc1e9820f03561d0a0a2c48500ee148c28c81450a3d08ae22c819107d2117c115432b821a044c4a5414586ea00fc5c18257028a0162077c26f065500ae01580ee86170a3c3b540ef8616083c28d833108b201cc1da84531446241c03b85270a3e141c5328a630672232c466826f02360cac2fe80ee867300fc4f08b2914890cc61aa84590356137419c8ba907890c2e015830a86570cac19689e280572d7c1be81970056038c578430b841e116403b851f0a46287c531859b0b6a0bfc1e9832f06160d8c0888365076a2d844b5833112850ed61aa850315fa0b1c15c436592c62f344b24363929e230c4a6835d17290c2e5118b6112b10b4e1aa83c50e36187421d834c85730cbc13b85950856110a12ec7ff100211da10ac3490789083e10780f108a62922107c0f112dd075e26e83550895061622c8b008243048c5a140f183ae1f243af81d70f92065c078821505720574511807b0a46166c17f83d307b20bf428f85a314ca052c02882ef03b225b44f08329146e0d940238b7716f62d0c535804316520c2c1f8849d02da2cac2e981210832172c2e784a90ab216040c2820f05a6036c12e42b983ae065c03b8b150a3e287c1e985a30b6a17d43978617089e0ca420b83f116ee290210ac1d7032e07ce1948a8882bb133c51140f183ae05743af82b903e609fc1b182ff0b4214a403d810d02060854078897e874303f41528bd686c70f6c4fe82b983ae065c2828077162a287c1e985b50bea280c0d18363085e2904227813683e7075c0ae875f0f3905763e481a303ae063c0ae81f3162a0f4c1b183a1057226621d0c1d7031e068c58a83d300ee287c2da851f14ca0f645af8bcd0c2e0d8422780430572002c5958329159610741d0878883e71f240eb81a3042a057403b8a1f0b6a07cc15cc10d06521d9a0f9c93d0bea25020aec7c912a2146c0eb802d031e068c0b0813f00ee149c2838b3f037e27840eb818f034600b40b081470016057430b83b5089e21340f982df0285085639c87c881e30bfc2cf85070aa21444211814102a603c45428b750906092c10a84b5057215c4567441b894a128420d47c98a0a27f403b8a1f0b6a14142fa8a028ebf0ca4538415d840a08240ae473983221d7a217c3d30e6e117c21787388f8b0324595479d8a0a2702229c077143e16d45c941d788a623c4229807703b229140eb8a3688a7114c03b8a1f0b6a17d447a479b88a2234a3afc51b06c5114e03b8a1f0b6a17d40ec84528e5f01dc50f85b512e217d622883708bcb293418f88f488a7114c52045e187b603c22efc829105609222eec3ef0831169601f89d6899707742f242ad840a081c15643b588a2185a1bac07714be2c7a1b1c1a317b9085e03b85270a3e141c5328b4d0115075e1b185a483770e245554157820604743c5401793be0f6c4de4003876a283c00185df03ae0ed400b87f90a0a27f2054c1190125005e1da8a3700060ed40eb85df11e201cc03b85230a32149c283831b008229fc58a8b5f02ee0f4c1be80a9006e06ec265813f002e055c10c821706ea024c39781db0ace1cca054c31b00822784585899880b302a402c43e1879a12141f0850b0bb917460818b8d0ba1075e1da89e100060ed42ef80770a4a075c07180d30a9226640868a4d05b604f20a4c2f70292009a0ebc003009e0ed456580770a4e075c4fe45df876a29221dec3bd01fd17460818b30876b17441da8319141917462e885bf88aa16fa209c0e30825174600183b500ee287c2da831916c628ea1dac3b51426027400183b50ba20c322a3c35f15b1114e1ae85a4876b000c22983b48a370f4c58a445388aa01dc50f85b506e10ed651e80030b7e04da0b7c103020e25f209bcb51170902762288a1480bb010402d8b73062a2e4406483b4800705bc001805d013a177a002c0d90422043c0028a84820b041406c821111f9027604e8a0e81e30bfc5488434813b02744f04049820a012204ec8f1149202742f089fc813b151c52482a7013a145c28d85490b320bf41be853f14460b5401887f108a626d408e81050bea2cc204ec8f11492151c1538a230062)) (q (ReplayFast.packedGroup 6 0x7c622a81c3165d06fe0038a97007a06fc0ec823d04660b8411f819903e220d4429817f0e5607d616d8a2883e3001c54b803d037e08cc11f81d90332081c10281f105aa20bc0bf872705021ca20f8c007152e00f40df81d9047a08cc170823f0332081c3a4872b04de05fc0c28818837f076411e823305c208fc0cc847308d208143dd87bd0f7e0b5439980e9037a1d4c22083ee810b001c0ec803d152e000c44588550f8211540bf8bb5110500f600381d9047a08cc15382e1152e081c01e883710ea0b543a4818504de207201eca93000e076411f823d000607440368033010a2ba400381d91526000c01e823d04660a9c17081bf063e1eec3df87b505aa07320dfc00703b2000c11e823305c206fc10382050e761cf439f828110fa2d4c3fd41bf83b208f411982e108e211a40e187f30ff60b5426f81bc810b001c0ec823d04660a9c1708a97047e0cfc00c813b03e206cc04281d1040e081431586290c5a189c14081db03be1efc5da8878810b001c0ec8003012e20dc4458875037e115404241f180660cf404041cf94c21f1a089c31d022507360e1873e837b081c10287450e920a243ab41318f8605fc42b40ef83861c92074c72b029e1d12003c86f000e211440380ef0262040c08d823d048203a40968718826303bc09881bd039a0c7422941cd81ee1ee20dec131008e03bc1b080770a3e299404480ef0262068454f80a283430c64015413181ee208203dc14100f503be077823d048203a409687eb17160d5c08d8207133e1c840ce826f10a621e440481410be503de11e8241040e082c09880f681df061441440a382462222050c31f0055001e422886f000e028407780a303420c7444b40a3814600e601c820504160e3406140a3913e028c3f58b57101d028e02c87b30f6e1f0c08680a281df0284003886f00b203bc0de889701c21faa0dec13b0f821f744058b57110504ee09d87c1063a220a09dc31f154503ce26e820081df028443782070a0603bc3ee881d020601d450f85b5110601643e0835d063a0daa077c2070a061fac02c813b01e606f418f80e11042040c03a8abd0a4e147c50f83d30a0e298c2da8b9506e2113c19780ef10f106f602c80e10f8504ee0a18aa301e103ce44c88250632040c051c57b16c102864378185047e08f411982410bbe267c0d080590466090410380e7102a036438b826f17162202003c86f047a09040c2812f000e267c050811d105102860d0805904660904073871301b22052003c82903421fac1db811d06be174408180070146028403a851f0a4a287c53185ad045a15242da80f307920f2c25b813b179a2d8c15984f509c60c7430c85c9072d068602c87d0833f0c7c56c4195809e00ba0c2c3bf039505be26e81b5040105461f2830082870c7c078412b8b020ee2094c31901e1044e020806b16b22c72072c3eb0605038618c80a98a422d82048c31b16ad00162b1859d0a720f6c00240699626075a02cc059000222440278b8880b30004027806f00b200bc4474059809e2e240008069131601644cf892880b300045178a2d00b2151a034c00100d226b44944069800228b400089d1000204345718525143e15242da8a2f009e2d8c5e6844f062e065c0b7806901a62cdc09c81cd015100be179802f15d101ee1088154802f044c1088a5b00f500063af80170002024448e4017802e02460cb8310802f000449880910002005c49a85630b3616dc0008017126a24cc1b480b588a224da00bc509002d016618b8202802f005c02c812b062e068202cc017062e0d0c0d0804f00b2024a048c74d1261016618b819708b201a40fb8a8b1731005e02c8017089a000402780910fb21f5c05a8129032a039457940b58686013c0cb845906522a2c0a880688123024409581cf039a06fc2268001032e1164194806908362cdc23980e1030a0f4c05a4091802e0d0c22c8a8b032e05bc1aa844d0002013c0cf81cd016a0f4c11482b90122003c1058142833f0d0c22c8a8b032e05bc0fb8329172e01a20c2ca8b065e107c1e98b4a802f013c0cb845902de0ca40d08069002e024a0b7c04f039e024c16181f6816b0504542890104222492048c341012203fa00bc0d1025d0006194819700d229c400b80f105f200040e681cf016a116420d8b3708e6146c070c173082d02d603480e1166e0814234847310ba0fbc3ac872d029e1d1a000c19700d2013c049800108b207d40fb81ab1731000600b80f1009e025c1ad820300022b644cb400185f229c40cb80e1002e03c4027809706b601a40698a7b13ca043403d8a1f0b6a05bc05a800116de27ea05ac04f012e043403d8a1f0b6a02d41ad8093166e0b0c0fb844f061a292205ac8b1179a229a000c10d00f6148c2cd82ff0a6e147c2d1817507e20c5400080b5029e1cb20b7ca35179a28e20aec4d509b5005e18b819700d2057400b81ab08b2106c0c281f4802f0c5c0cb806902ba29c417c8017039a073c0708b3708d211cc0b983ef082e079c0f582ac81c31284252846508da177200bc317032e01a4070815d009e0194007809701260cd41a0801705be04bc1d38bd7054203f200bc31702ba013c04b8341066a0d6c0cb806900ca003c1018a7103e2005c0fb40ed829e11fa00bc44f074e0f1426382a501fa005c5e882ef02de27f41ed84370bd217b425f8a870a9e) (ReplayFast.packedGroup 6 0x2ac4224418987a60622120c14107b6108c2b185e1150a167c144861081eb03a407a87a6847f10fc27586ca846b001c455422d8c7e08ae279863a845304344c54223898a17ba10bc45907dd07de0fb8568841f18141074215858207ac174420f84b212b20a3c02d028d024e16182c10125062e18d80f0828f062c0a3420b866e0d1c2254209857609c2049c04f0125081e556818784b205a40c342039446237418e8a16840315640c341fb87a20fd20a3c14702c107e625084a5083107de19d821483e3241c51141dd94ce2ca20e8c4bd09c907362b5856d0a9a14642e141cb861e23b20ccc243046a06620dfca1f037d07065a1853300a506fe2da8052837b134421c84d71645049608181250a3e2df2096c041025906ce1ac81b5178506be1328222810303a43d480810f41069e5e68533165106560bf8a7c81d31384074403586b200d20c2caa500e9059609185fe82bf0c64229415181a62b2a09dc17f00b504c61f18150825b0d7418e8ba081ef0c6417e40f581021ea4077c08101dd03a607a87a9010203a207ac4f109ea13b43d140ef89f61eba040c4fd09e60202074c4f109d61e7a040c4f90f5900d60d68035010103360e182168147046c5a1408f818e0f045d1408d800e221a037c5d517b100e6162802f857e1312000c001005500460d3819107d20042013c0590005001e017808f011a001c0ec8003111601bc3e68841004e226418e8b5700722042047c00703b200bc04680030412081422a808f014601bc42a802d019a149c25f81930381033604680a3011e001c0ec802f000601bc42a8461068a20dc0138b7d03962072051c02716a2001c22a8371062e001c0478455014603340b38856819b023c0038b6902ce1ef2047c00708aa009c03b8a1f0b6a023c0668b6916c61f2a066c007011e052c01380770a4e15bc22a883b0262079416d88a28147001c0ec802f011a000c09d8b851105023e003802700ee287c2da845503b200bc046800300de2d8c444406f80de0652046c007019a0232017c02f000e076411e8233040e081417482af09ba00ba046c007011a149c2b7884503c622da046c077004f009c3f5402f800e076411e823305c2009c04681b7005e023c05140cd8386201a051c007108a0b5401387e1022201e450f85b5019a028c0748bcd112d03360ec823f047a07440e687fe811f001c422802f05aa009c0ec808d036e08f411982e104120814066802d011e06f2066c007108a00bc16a802703b202340db814b047a08cc1708207040a06f43a28749088210fc3a98755090e03a4143800708ae009c3f780790a3e148c2d18519019903a618b83ed02750336003842d0fa229f42a98bd88147001c42282d50412081c102802d08c21a7c35782890d96023e220815e805f009c00388450fb6028c43c80cd00de013c01788750632023c09b40cd8ff62c1408180f71035028e3df8879004e1f6c0038077143e16d4035808f88ae28a2046c881000e21140ec823d04660b8416a8732807b06c41f48ade80630c641e3402780622a5c0038027102e00f4417883710761fcc1ae85f114ca02342d9884108aa03d201ec03d02de00f41ac800703b208fc11e8031004e205c0e8823305c2023c0e187f70366039a047c08d019a214a046c029041208140d983e902c900f600381d9152e00c40138817005208f4119808f007a0b84077835d01d2222c43a87fd08aa0b540e180a3011903be0ec823f047a074410387ff10f2070c2d88185104103a6104820506ba03a440187fb08aa03d42da85bb15a615bc53a85c707a6160a074c35d0be229942d980f508ae115445a408f90aa215c42e87f700bf0c6402381f0807b00a41048205035e2b42013c03100522a5c036800703b208f41198207040a00f40478027009e2ba45bf862b0c520b84316828110f20c64194862e804f001c54b8031007a023c013883b0fe60d742f88a650b6603d422b884a804f001c0ec823f047a074454b8031007a023c119816f05c2009c0e1873f05aa21e418c83290e81009e00381d9047a08cc01e8a970062023c0b782e106b200a4036847308e211a41048475040a082c12e87fb06320b54073862d037a1d44013844100be03a43a940e780520202047c1d9047e08f41208837011e1ff40e881c30146039c07b81b5025a1df2073c83703b208f411982e110ea033616a873e811f20dc014806d03b208f4119804f15d22dfc1708875010b0b54316403d806200a454b8007007a20dc445888308460d7404287fd009e2012042c1410386028c023808e807b001c0a081d903f60bbc001803d0f6222644018047063217c40e1852d0a5e29942af85990012169c2d9890505fa0bfc1bb8b7b179a109c21284850b5603340ee403d88aa0f1c29e831903861ffa018ca97000e076401e81bf010a06d401887bd0f821f3400184550f6a070c29e4031800e2a5c01e81bf010a06d40ec803110aa217418f800303ed00c654b803d000e06fc04281b5046608fc0ec8199048205fc07788370062267c0734031840a082c38a80d9101600c405d40ef828205fc0ec823f047a0c7c001839503a203bc4014085837e08cc11f800703b200f40cc8a9708e611a410280850f7a1c8c398814f0e6a05bc1f74085837e08cc11f800703b200f40cc8a97178e215418f816f010a21740fbc7f7171e)))) (q (q (q (ReplayFast.packedGroup 6 0x269a0acc08506820fe4362830f073a1b0204ac0950682101c36b409588061004065401f85e600e4505801f010a025431e84ef0c7d025604d81db00720b3c00c833f012a0754313401f80720214179801f02b20a8443182db106d056643282db1071007e01c808505e606941b48039010a0d1c19b82f705e6007c19f82d70721026e01c80850302077c04d84a105e6056450c82f303c1069643182d710e90566179836a8137060404d8b6d034a077c0c0809b02b210b40428345066e0bdc00f833f038a080c11a817304b619f4380840f0db206f417984a7110a0c3c378425b84aa13cc37e870508f60f342d783de84070d1c19b844704061c1a0d2c1df03020564042843d034a0cd20efc15903be1a0a11fc25b17a9077e0ac867303020214179843f0d8e06940e2841107fe1af4362839d14560c3c36041a583022db404d418181360564042818106ea0e540d28aa1047d0696042815903020e540d2837503be080c166c70f09de1c320efc03901360b340c0c09b02b202143398aa10691026e0ac8039010a0bcc00c833f013619cc338818106920b3c1b14181810a00e40ac809b0ce60604250867105e61224176867b09ea077c340886306610bb604d835a830319c433982f300320cfc0c0867d09e61a045348362847f1b240e286cd047e1b1a101c4f909e61c4421f870a81370564042820301361a3c1b8839505d90dc604283710d36128c150823d14ad0dc627a84f30d2a103434b409b8406026c17983708137056401c808505e6006419f83950656026c1d083b10e1a13cc16787108763021427c84ef059e1c3a1d0c0850d961b2427582cf0d99080e0ac8039010a0bcc101839505da025c1954395868e0cdc20684090885080e0ac8039010a0d1c19b82f705e6007c19f8203072a18b2101c2f3140a18b404282f304050e5616b886307232194586438583c20da6502820385b627320f0c2d705b227120ccc4f90c75056601c8085068e0d1419b82f305ea188c133836906ea07841718247047a0b1415f84c5155e110c207840d060206640c98159040618f431582890c51066619b81b7163606620f0c03905e6282c1bb862306d20dd414f81b504ce00e41a38345066e0bcc17a8019067e0ba40f4823d058a0b0c262809b155e110c227892903c2257a1bbc2f311210dd61a383370892101410543698c46099c01c82f306d20b8c1b8c23511220a821b5c08d05410da601c82f300320cfc16082c301360d96195862686c7026c195435b887e19ba04bc019067e025a166c2cd12590d4e11b8a8e869319fc2778680867b128c198c4b90bdd0c0636c86db09d61b72176c3010d1d06060c0867e80c30ec40304127824e1c0a0c0c67309f219f2093c70109f21b12065c6bd0db213e436d4039868e116454582f311220bcc0468459068e0cdc17b801f067e00e40658927035a0602065c039010a032c0d682f31251032e179808d068e0cdc22c8449088e0bcc4948a2b089a2394093831d080e1a1201cc03905e60d1c19b808d05ee007c19f8b0d05e6288c50b835d068e0cdc57f89ed08b2110c1e980cb04062b62065c14105e6285c43b887303b20bb4028805912ae011c03b8a5d0a4e147c2a88a6509fe05545358b430196092c0e381c90aa900e6179833f066e023417b8347003e2c3401c4127868e0cdc17a8447066212e4557403985e6023422c8347066e2bfc04282f508860f945578349044e0cf401c81268693021419e801300460e2c172c3af017900e61a3834504d600e41724341834a1c2438384f90d8d0cf607b86388673197c32d84f70cb90cd60e2870b09e61c1a198c68b0d0e13c434441c5838a13d427e870e83cf079c27a84fb0e21079e38584ef0e11071636684f10d9106960d286cb09ee1b220d2c4fd09f61c3207bc63b09ee18f2042c625067624dc0428345066e008c0d280f706fa0e820d2c1a514820cd407089b681ef0cd452080770a46166c07b8a4c834b27a4081861e83430d1419840f188aa29da042ca41149a03c40d28085142a0cd419d81a1126d069619d8919034a114c4a840f193d2293419c8a2902220714179805903ce28cc03c85230b36179417f80f10679079e00c833f03ce025a19ec3d3000e03841a382f7003e0cfc4528b0f147d021651481d901090a3e56581b68303111c0c0844884f70d140118657052209ec3654281892e089a0e2c0851429069617989dd0632274a042c2e7010906061f28a1c824f18b431e828f0c5101760bd818105020bf417f804706c211545b481a500de2cbc2d985b7093a175c0e28a650b46146402e85e7024e182219dc01313210ce60098991126d0cd61798a328517195c357828b0d9508e611c8ac88663008c07c432b9416070c4af41dd83ba2b8a188c26703de17e2180c69909f21a5a15bc0c7056e15e20f4c2c103d20ba2170c50b0ae909860ac826085bf09345df41178b12150c08ac11705760452080cab70576243c080890284e32b342b341f789ba07da034c1b100d107de2b4827103ed0b4e1b08bd08577043408389a0857301dc56b8b8083130df40c441e183860782156c4dd03ed09ee590827a854b0eac35e42a189a613642f740c5863a0312140c03f06c20c7c5e2427186920e441c24265864e059a12ec03300fd090e2468bbc81bf03241b980b1072e14ec06f41d183a2) (ReplayFast.packedGroup 6 0x1b34011869f09060d0412782c90d5e0a2405c80cb003e198c1d386bf05f61b0c1fb8127061e033c2e284ac8183021404680390d9a008c34f84830d92093c16486af051202e4065801f0c8e0d4435f869f0716195c15780ad13120c6451140b987361b041d683a30c8e1afc05882e11575008e04680bb03020bd417b8039011a1b3405c8a9d0cae0d1419b8119004604cc32383a7078902e61a283370171008e011834501fe023433186af096a195c14580c0807300e431e808509d618ea060c20901d6045a05ec347068a091c15f82228073138404280c901820e9407e80bd00721aac00f839d07560ebc37986db0ca20bec12686fb08120fe433f81090e0502f61d28205017900e604284ed01820e9407e801f0d4e0e741d583af0dde1b5c3268039049a10241fc867b0dfe042602a830f01bd03f637484ed0dc90306205840101821bec00f86db05f6042a060c2350192138407e83a5017a0ebc20086a507561b4c1d286e100260064011864b018202c41fd840d0dea019c33c8055038a231a07ec40b01fa0424085c235019213841d280bd075e0e94351810b029e04d2085c3a5073a1b7c200810b026b103433b410b8c920094009801902ee01540b1806711aa0c3c1fd86e282130e9436740fd846a032413584e1003e0df417d83fb081a1b5433a80bd0d4203f41ce86d081fb053c125816b003e0bec24084b106e603f4286855b0426060c083c27f03b20b9a05ec4a1068e0d140098023075e12342f784c5053a02f412140fd879a126c2f384630b0a07f40ff86910d421ac40f5829d162d0326046801f010a1b2c27683a50d8e1afc04ac40107561b0c17d86bc811b007c042808d09c213bc08381e707560e9420086db0dd20bec37d408d8c7a03f4046801f074a02541d58aa10201025604284fb05a20bdc17a840909160fe41d7840103ce1b9433d864d0dfe0e7454e8251093a05ac37786b506e603240ff82b3046217341cb830f012903f60468085003e03f41d282cf03ce0eac20081018dba1bf417d86ea81fb03f4046808509f60bdc17a81e70d2a199c1d2839d056a1b94377849f02021bdc204848b0cf60ebc54e825102d2076c32686b5026a07fc14282b705b9040604284fb003e0bec1d586d681fb0234061c3ab0c5e0e9400f863105f6100431a408d8332021201cc6f705f61b9200fc039017600e425082f705e60bd404680390912030c30f801f068a0cdc17980130046137c25d80fd00fe040415d89210212240a080c98712e6042c47d40c3820200e40098023018504060808039091a081425082f700260bd4011815d048606bc17240c38752030a08ac48903c1040601c80bb868a0cdc05d409b89260cf201cc039010a040404d86c90d9613ac36681bd04fa187c01c809b010a040436586c909d61b340de801f05e628c426484cd022a06061d08662822b1abc1a2833701d608242c483c50a86045409983a70c8d026e19b801300fe026a05cc4970789026e0428101020e06f413e809b020200e415781808137187c0428101020e06f41128203030208641678107044a080c04d80b9066e0d141e2409b83be026a0c0c61f010a040408381bd059e0bcc10e84f90d6e0604334421d85e61ae40c0866a84070bdc17a8279043a2a720dec34500460b2407e4107859a13e427987108203187c00f834505e6008c08381bd044203f4101833b0201089617981008407007c110861f00720214316820509260cf4011834501fa0cdc179801309e61aec1e18283017a098c101820509260cf4155868a837b004c0118aa70379078625184b9046a17ba0dec03903c21a7c01c861f05e60f0c35f80b3037a261c143827b0d5d078604284f30786187c04282f3044a07844c382d912f107861a282f30046078453480f904f208cc0c0869d01661aca0c0c283030108ce33080b30cc9089617b82f5037a0784251823502b9078637580b30d5906f617b82f305ea20340de41078c3e00e417b82f300260bd401186c907861b9c08386a901860a34059880d10160892083c0850c3e00e436483c30dce007c1a282f705e60bd40118205044203f435b828303c2041c32780af101a08960ae8986820f124c102833705ee0bcc17a8263166a08940ae8bb9103e203408387de83c3004c01181e10179088624984bb0546137a0f0c26309260d1419b82f3004603f435b828303c2080e11089a7070a27340ce8103124107861558688811b02340ae41df89f218f20e2c30f073a1bb20dec80b02b900e60de80390c7106f600f808505e606965188451145902ee1d283c48137008c1a280fd0cba1adc334864f012f03ac09989a08073007c22d802f83da189200fc01f0072026a00fc02f003e00e404b82c11436085204dc2f303aa0d92017c2f3011a0d1c19b809b08860f9405d801f0942112401c85ef034a09ac1a3834515aa00bc17141a584d60d1c0d240bb868e0cdc04d844307ca007c01c82f5017607140de8377155d06f60de82e6838b007c01c823d05d106f61a383370892069614f83450bf2131205dc347066e112400f8039010a0bcc009833f004608ec119826904be17bc17381b504e602ec08083388137189400f809b02ee00e417b844105520d4c0d283f50756105a0d2c039003e0aa41a9809b02ee110417b83f5082905ce17b8172803f007c316418181d6)) (q (ReplayFast.packedGroup 6 0x27c40138952814b257402c8a0881370d7418c860e811b204c0464097863201040968bd900b6161c17f4015801e0052049c04106320d742da85b30b6e16642d1851905960bfc5b98b91163a0f743e2408f85aa07d2045cb590ee1018e22b8a3280730c1c448802906b20ca402785091256039c5bf8063131606341308a19166e0b5410880930e89004616a810f04222ec44d7891b052604f414d817d02d20af425a80d48003276c0008a9f000200e400880770a4e12fc045842306060f4c3cd843081170f9c4674013802604c2035c013069900e6008803911722a7c000405d88aa0c32000c9d100d6000402e4089832607ca042c8bd1641017618c8137010a272a000c31900020172035c039122d019618c800080bb00444684039802226b44684011802200e202ac451099a17ac035401180ba004402a89db063a019454b89d080cb09044e781a91765017601c89e516320152008c01101ca2702008c0110073276c1ae831d15b2245a008c35700aa0674008805513b626fc4dd803903b20d7418e806b00de244c5da85b702d614645cf8257165900e622889c28023015402e844f13820a9c01981ad052a064400883e902c2090c01c405d86b2015421681d913b601740ce89ba80bb0d7418e89131672066c0378bb5079a12142db816b0a32155c12b8b9e80ab276c1ae831d012e01544e4805d011e243202ec05513b60174044806480bb025c02a89db00ba019654b89c480bb01944e4405580aa115404b857e80ab276c5e489db0bb6025c02a805d01ca242a02ec9db012e2a5c02ac05d00aa022a02ec31d026e24544878003176a017447b408b86ae2ed412e808a812f272c04b89db02fe02145da40979396276c04b809b014a115c57c89c2814b0c7409b8af91215026e216808506ba0c740378bb502f604dc04a890e812f276c5298085063a0d740378bb502f610b44e880959226157459c408f813a0c32046c141084615f43e3405586ba0c745ae805480cb000c4a4809d106620c418e806500d5022e18e89bb137e000c02e894681130d744e58a810a321762042c45713d100e601c841480cb00fc1b085b30b6e299428c808b01122e0c58f81c9038e031c2bb406186aa217c0524055863a0652011cb030145007e1ae805316aa0c52009c0130186007c31882350046124419e8061045a021200fc37d003e023403283af00aa0252032c08d00ca0e74047805506fa018400f80850c6a040417d84f30db1023e01182f50972139a02ac061010a08ac011848f00a90196046837d002601941d9408d80c20eac1cd83ad011a094c12a864e811b008c046808f091e18d2047c0610026021404784f308061be2047c013046a008c19e84030df90236046808f016602c4320408f811a023c32780af0cb9023e030808509e6023c11a80230c8a026c329408f815e187a046c2350046023431d8097011e0cf204bc08500c213cc31f408d8c76121403084ad0c0e15cc2e08bc1051a023432c4013810a004c011862d0c72025c27e81150c75025e04280130c5a18e427a863e811f124c3144061802618b202ac1e10c7d004e00986310786008a009c023152a007c042806102ee0df431f808f0c7213c431d83af00260eac1ce861b012a18bc319805507f2072c31b408f804618940f682a905cd0196060801e80c30df40118623152a18fc0308639010a007c278863b082202e2030c405003e103c04a401980062552009c01300320184032408d88fa2e6a012c4f5004900e60b881fa805f0eec2554025889e03ba011c63d004a0eb401c8119011a008c01782e7011e0a7c0d0861b0c56025c30f408f804602340178025011a100c105845a8073023c0de8025011a02ec01180390e1e19b406582c305ce0ba413f826704be1a04356840308fe053c37e408f811a008c01c808f0cda0b0c0658239025d023e1678620811b023c0468084811f02ec04280f70e0d009601280bb0c7500960428025011b13dc31c40258176008c01c801f046a009413381ef06220ff40f482e90e1e1c1434d82c3057e02f424c847902da19b435d84050202125c356824f011e03aa012c0bb0046032406f86230c5e0fdc16284a3046a007c012801901da09a41cf82150bf205d40ec824901a218ec23c83a7011a033c3d5820e819f17dc18d86330c42033c31840ed87ee18ec23c825901da05a407e85f905ce097c30d84ad0c0e15cc13f862905be02b430f40fd83b22dc430d40ed88f203b40ec81eb0c861a4c0b58b7081db096423c85f905ce097c13f80ed0d1a190c25686070ae60b7c056865481db17e411b82c503a5037e01c863e819707b434540c9846a02ec0118039003e0214064870f02021bf4180868108f2032c10a869b02d2037c3568497074e02f432982e903b22dc206fc14f01be03ae1d3865281bf08fc02a820681971bf4387868104d2097c32986ad047e01540a7860b083215640b981870d350326065802301760b9c13f80c904be18ec311863501da18a2065c02f0045032601785f8818310041d580948173102404ac6350c5e0bec318408d82d205ac349402381720234011869f054a023404a839d0d820e9435f801f05f61b0c20481590ce60ebc125864700aa037a04ac3a50d7e025400f40b9811a00e436682f501721b041cc824509d102e604683a10182023436480850072) (ReplayFast.packedGroup 6 0xfac0058aed01a62e74106802d02c204fc006845d02920c2424b837d03f2014c11a801900120d745368079004609b428f8523143e299429b85b5168602dc0528119077a25da025c03d00120064094835d0095014e008803d034601640c7801900120d74029832707d60c240058b9d06fa2bb410680d300f2148c50f85370b6a02dc052894080a700f400480190252016449d8ae3143e16d40048019007a04a402c835d014a258201ec011011200f2023c1110206038c0238413164e269a023c325071a2bac0238add02b6005201ec03d04ca004201ec009007a016c02a80531301015602a8019012e002202dc05502be002202ac03d00aa0024114800080ab00f400c842d00120d7418c800300ba24e4029c10d000100f600c835d001200f418c804b80f2287c2da80a5146500f600c800906ba03c404e8ba4803300f4025800903b2014454f8018807b2a7c01e4047871a038c05f403d807228c401c800714160044004835d007a28640008a330222115c30640398632007e0548009802203940048929003e00244948039000200440a5805a8073002401c8935003f02d4000801f0632011a01cc039009722cc00840398632002448f8053126a012c01c88c080a7002448f805f003d012e0008007002200f4031401f80aa026c004801f125210b400080110296002418c8003126600c40298bcc803f00244948009000224d4008814b003e024c018401f8012000449a8011029602e44608001000e00441f48319029600b40c98329009e019c01e808b05ce01bc1d783a708321e643ca83f104b211f4256801f0c16012c100403d86520fa40c981f909ba06c401e8065028e1d3c22e821b085610a403481bb07ea0dec1ce8418811f0d5442f40638116018a029c5b50b6616dc2cc85a30a32014a032c1b103ad01560728010807310b4004803900aa24da018c8c100b223e200cc8f3142601945184011802201dc0df80770a3e29940008031003204841f38a2e803300c41f3801906ba02bc0478ad8815f0f9c02c895e806300c41ae8ad9153e0c7403b8a1f0b6a0d7447980a511e900c60188a33034a0b4a018c01906ba2b6403b8a1f0b6a07641ae831d00620294473805912c1006600c80108137002447c401981c20062031c3290175006603180190012247a00cc06301362a7c46d831d008200644c28b0b0001026e50580638136018c0088077143e16d41ae836e8137004404d80c5153e02bc1f388f2815f0d7415c409b93e2004404d83e71401026e04d8a9f11ad0296228836e814713ec09e409b86ba0c7402e409786ba0332004c797001102564cf898480df022c173877e80ab115c0378bb502fe0152049c0b90071023e18e88e4811b06c45ee407b82a204f2023c047034e0d74597836d1672244c0e385b307aa29942d1801f07e6010c2658b7a80b724a405c88c080a7014c0014055863a0d745da816b0129014e0ec809680230024000801100a624a41a78a9f060a230448080b50225014e48e80b50135004602a801100120004029891c8023004402ac009126a002401cc3e71251004600488f9001224d4004891d002200e402c891e8073002401c800080230c640008009123a00e40278933179a0a642da85bb0b7a0f741eb853f0b1616642b7854b05fa004402a890080230df43f687e906aa2cec1bf8909126e115c008885f124901561948a99126e05dc22b85648073031c4604031814a238a004c00900020d5c0188a9716362392018c99f006203640964031952e262a00cca8d14150026004800100320c6402381a706ba0bc403e809307b62f3c2cf85970b3615442838a650b46050421180b302a6028c0218b7716f613fc0aa8b750bc20ccc0e481c7093a0de412584b502550066216803907b600c45e7809b0b3e11442a88019133e015447a8059127e2e2c03d895a80ab2f3c2d0851d0b2e168c2cf850700620c640208bd9163a2e4402d849d01ba035c0bc808c80730be42168953015e000c46b8b8b13de108c02a8a028013002404780390002014c50040bb85ce1d42004c039001202ec0008a9711ca11340648a97010e0cac53585310ade078c51940bb800202ec029c319008e069c0e08053003e047c2da85b30b3229942d182fd05fe29ac5bd83d702da174c2f183f281772a5c4f880938632011c0d389fe801300e4023835d05e2000418e80bb012603040d6829514a6262c14b8b1d01b205044d485170b4a184c00440c1863a011c04380c9027614545328a6b14a60caa049c31d008e069c049805281772a5c05d4039807200040478a01018e25bc01388f2811f2a5c518408b811e285416c8a068073030458c80010116032c00380c301922a5c01c88e481970c64000808b00a616d42cc80bd05ce0c6406780cb11ea28a419482d50ea1033e4d688da8197115c16d831900a616d42cc82ff07ae0f7417e85bd0a9616ec2b7858b133e033c1bf80cb0fa623843e78010819f2324065c3290ea1022e18e8041018e03240458a97146503265298a0a8117022c09d40c780820c741ae812d003e014c06c85b50b6616dc04985990b46146414c82cb08662dca061c8c5153e257a060c001152e02ec4d688d6817b13740da8144817727c405cc041063a0d74029801f025a16d42d980d90b32168c16582ff07c20c4a059c1cf14d502c612f821e815f))) (q (q (ReplayFast.packedGroup 6 0x3640058bca80cf0114015ca970079008e015802300d9017622c805c8047019c011806e8087020c031402380d62c640a5808300c6010c4cf808900ca017c16a82110045010e58c808300c6010c0174067802601bc5498045805601b2021c08703aa019416a81c3010900ae049806b003200ac02f8b25164e00ba015c02b0bf60062015c06b012a00f4571851f14ca00e45a7808700ca025c29281c903ba01140918b4306ce010c2a4810d00e201f401580670b5202642bc409b874e023a04cc0db0271025e04a806b007a02460488018812b2a7c049c03100ee147c532806b179600e2045c10d08462bd40518434806b05041ed82ef0a9a166459e815501562d1200dc035003502261ab82270926125c5eb408584fe046c38f82710e7d002e0bf852a800300040054081800226aa03cc00103e101c600088ac80df0004524406d800224c2035c00113c101a600088ae80cf0004190405f80022662024c00111fd011e0008982807b0004516403980022912018c00111e100be00089b4805300044d14025800226da00cc001146d004e00089fc801325b4000c001006200240398a410132115c00c4001802600240008059141900060048969005e00e4000844f000e0092000c2d300020d8401e804706de16ec2d9856f14ca0594009803900522dfc2c68a24808f00041b0893302462d8c30185b2807b00f400083610072004c508891f024600a45bf836f140e16f42a58a150a02043c04a403d85a6004c01c844d00d100e60048a3d0092004c01380390062002403b8361143e16d40528a40806300c4009402f953e004e0248047002600bc01e803f06c20c7c2df85b8807b00bc00981d9000600e2009c013008d008e173802280270c7c01780090002017c00981b3054e02f44ca89f90b4203640bf8baa8027017c017800100120c7c5108a93133e27e4009817f039a2ec4004803c80bf01a40178077143e16d418f80090ee2290201ec4571481006e1ab819d077e06b400d80f916422d6c1638277007a119c23784af042e0ac2017c009141a00bc1ab8393009200bc4cf8b8b063e0004004805f144e28fc51c8993021e0b644918bcc80bf0d5c0ce805e805f0124017800905f211640038a40805f0124017814300d1017e0048a3b13f20f6c02f404980922a5c037404980de01a41f3800100120c0c54683d3147a2654520810d08a22b84196860c808f0024476403d84ee130401e4039801225a2018c9ad00d100be0048a3c805b2934012c009148100665e8892e802727e45108211132900461f38007800e29140388007800e006402380110026288c173808b004a0efc549899f003e27f40168998804b288c50780491369004e26e816f0026128401240118062011c00c80070021009611d824709460ba40124011941e22ac457893105b6012c4da8067005e01dc00885251446152408880390a1e04f44b6811901a62bf44cc80d911e2013c147402f86aa074401782e70f0d019e507804b136a0b6c45788ab00ee149c292858f0a92004451182e7022200e4287813d12da04640698afd13320364478804f0ee613b45658ae7053500be1aa84dd011e15a4222802f092a2c4a025c157154a2df2023c35507260064003804714460b644988111007225b402c88f100ea14942a4850f027a046408e80d9136a2bf44cc404797162a2c214842b035608d4457893100ba26640dd808f158226d2018c007145900664f080078032012c00482db008e115c0ec80071142004c018404b808e006422b81d9000e212400982e7139e0b5c3aa40478032115c5b185b5143e002403b892e80630b9c3aa401980f202140188066802701b41aa801909ba06d41a1802f00261112018c3550002012c1c9808706be00c418f8b9500be02042de83d3124a152c16c804712120ed448080d90e95012e000800700d211340d6800900d623b4177835506be2e5402f85b307a629942238bcb083e08bc00d804b128901ae0d6844d00320cbc215842907a60ab402f806a810b0d544948393141501e603c806f00ce0d7c02c8009033e23b2040c00900b20cbc1e9805f11d901e60038079010225544e58125134a021401c8a06810b21c4008c08f07120e0c5898010810301e40158319000202044b4803906322882040c02b062e0d5400384dd03562a2c19782b1069602040cb841b005e004a040c02b063202844764079800e27444af8a0b00f2286401cc0390222061203cc89106aa1374545832f085600bc5574071801228ea037c009145501ae3ea81ba80d30024497406780122832032ca0d0012283a031ca230012288201ec03d04ea01c4035405f863e0a6202ec0f303ed016e24f84b280ab1de43bb84eb0ee9014e3bd830b0ed9009607480f50102009427b87a4809702142224047979a1504210403d898609da01cc12302221402016c2110047043c3b4401f86aa089c24b84d7078900660da856880230d5426e808f0312110a006cabf0841002e511808b13aa271a004c01101ca002418e801e8013002401c88e480130044005838f0002002c0048019007a04a400880470095002e0088265000200240058ae306ba006450f85b5014a00f40948a328017002c0048019007a04a41ae898715ee287c2da80a51319002e00882650002002400c803d025208a40008011007a063c02583270346) (ReplayFast.packedGroup 5 0x83416a8591053601345b98bad096a0f3402d400380120014001400f800a0192006c00508b5002e0dc800580d6001401c800b001a018a005c00f0016017c0d5806900b9002e004811d0016040c02c80311676298c2a28a6e801b002c0068af6801f002c00780170079003e1a7830500120164018800b00320104178810300ea148c29b85190a3e017c00a8b57013e015c18b814d02ce004a005c00b002201b40098b8b00c6003c037401195ca01b2007c009000a01ac02c8031028209bc5ba85610a6e04144cf805e800b0014017400b800201b2002c06b0016113c22c806f0032001401e8a97151a0c0c036805f07a6043457a400b805a01ac008806f0032001401e8a97151a0c0c036801500be0f4c0058ae2800b002402c8031001e0c6c0368ae517160c8c0098063000a017a00ac00900b200c400a806a802f01bc00c800f801201640c580308017149c29284bf0a92022a000c99f152601ac00f80430002003c03281ad0036005c040805f0016009416c875c803f010c000800f00ca06b400d827f01022edc02f800b0052009410882d90f01002e009809f0016041429a8a63166200e200dc0430016014413f8ab9008609fc058801700be010c00982110eb5005e005801581b2017a007c04305aa000408380810e390006021827f0036010c13f83bf00022c8400789908003010c13f899f15260efc00f89ad14a600f43fa83a704fe0e8c1d2800105ce005416482cf01f5005600a80170f1a1e443c9878f09d6179200bc2910ec202b402f401580a601542f24007806226b40188009004e01b401d8031002e0df40058063007e00f401a807716be149c29283170ade1524593809b00be00b4086800705b61e2c22781e5023205dc00a82ea807f2a7c018403b80da00c400b838b00be00e4560802e8017002c0184023870e00ea005c0230026002c0368013001200d416a811100ea14942a4804f00f500d6004805900c9009e00b8027070e00f2011c0230716005c0184033951a00f2011c031135a008c088810f0091008e004827f029601640db800900b209fc0a5801705021d8c108804705aa1d9200bc00900b20194011800900d601dc2928549005a0b6c00b804f0066018c088807a802f01ac011801700672a7c004803d007200b4013804b011e00ba00bc023135a2a7c004805900c6000417381b70f0a00f401380770a3e298c01c8421002600bc0a0806100be0ca400b82fb0f05008e4d6806c80170e04004c009007201144cf800b135a0112005c00b0062017c033804506ae008c01f806b179614b40ce80350025002e022835700fe00c4022803300be00fc032806b0026)) (q (ReplayFast.packedGroup 2 0xe001802a801f2aa4007400580be001400c4009800600f2002c009168e0012004c03d00060004002c06d00d600140078033000e2c24009400580ee003c546803d000600740358007063600dc03980a70a4e147c291858f0b4614642cd8a7f173e185417f817701a60df41e98485011a1804010806300f2) (ReplayFast.packedGroup 1 0x834f00050006000800880070004016800d001e000c011800b0e6d0006003806b000201b41f3803d01220012003c00700d5)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16749 : (runProg 6 (evenMask 217) (s16749,get4 s16749 0) p16749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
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
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h21 h22 h38 h46 h52 h55 h72 h78 h85 h99 h108 h110 h112 h116 h119 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u110 (R u108 Z2462 108) 110) 112)
  have u104 := (R u112 (R u110 (R u108 Z2472 108) 110) 112)
  have u80 := (R u112 (R u110 (R u108 Z2474 108) 110) 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s16749 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6136 u99 99),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7564 u55 55) u119 119),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u116 Z2684 116),Z3841⟩,⟨⟨(R Z296 u72 72),(R (R Z6526 u55 55) u119 119),(R Z296 u72 72),(R Z296 u72 72)⟩,Z1501,(R u57 Z2951 57),Z4312⟩,⟨⟨Z672,(R (R Z6915 u55 55) u119 119),Z672,Z672⟩,(R (R Z1737 u2 2) u38 38),Z3319,Z4700⟩,⟨⟨Z1006,Z7228,Z1006,Z1006⟩,(R (R Z2140 u44 44) u46 46),Z3579,(R Z5432 u22 22)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6258 u99 99),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1355,(R (R (R Z7703 u55 55) u99 99) u119 119),Z1355,Z1355⟩,(R u37 Z2708 37),(R (R Z3984 u8 8) u72 72)⟩,⟨⟨(R u1 Z417 1),(R (R (R Z6596 u55 55) u99 99) u119 119),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1530,(R u121 (R u91 Z3029 91) 121),Z4432⟩,⟨⟨Z732,Z6982,Z732,Z732⟩,(R (R Z1843 u44 44) u52 52),Z3373,(R (R Z4772 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R (R (R Z7305 u55 55) u80 80) u119 119),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u108 Z2259 108),Z3641,Z5749⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6338 u80 80),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1385 91),(R (R (R (R Z7796 u55 55) u99 99) u119 119) u128 128),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2797,(R Z4052 u78 78)⟩,⟨⟨Z509,(R (R Z6729 u55 55) u119 119),Z509,Z509⟩,(R u91 Z1584 91),(R u121 Z3149 121),Z4524⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z7052 u128 128),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 Z1895 101),Z3446,(R (R Z4816 u8 8) u72 72)⟩,⟨⟨(R u21 Z1150 21),(R (R (R Z7409 u55 55) u80 80) u119 119),(R u21 Z1150 21),(R u21 Z1150 21)⟩,(R u101 Z2322 101),Z3708,Z5990⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6449,(R Z188 u72 72),(R Z188 u72 72)⟩,(R u91 Z1422 91),(R u57 Z2928 57),Z4204⟩,⟨⟨(R u108 Z600 108),(R (R Z6837 u55 55) u119 119),(R u108 Z600 108),(R u108 Z600 108)⟩,(R Z1653 u80 80),Z3211,Z4600⟩,⟨⟨Z932,(R Z7136 u128 128),Z932,Z932⟩,(R u37 Z1962 37),Z3521,Z5010⟩,⟨⟨(R (R Z1224 u8 8) u22 22),(R (R (R (R Z7466 u55 55) u80 80) u104 104) u119 119),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,(R Z2563 u52 52),Z3786,(R Z6066 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z6190,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7649,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u116 Z2688 116),Z3861⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z6550 u111 111),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,Z1507,(R u121 Z2973 121),(R Z4360 u22 22)⟩,⟨⟨Z677,(R (R Z6930 u55 55) u119 119),Z677,Z677⟩,Z1762,Z3327,Z4716⟩,⟨⟨(R Z1014 u52 52),(R Z7239 u99 99),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u110 (R u108 Z2155 108) 110),Z3595,(R Z5465 u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6286 u55 55) u119 119),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z1362 27),(R (R (R Z7732 u55 55) u119 119) u128 128),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u101 Z2732 101),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z463,(R (R (R Z6621 u55 55) u104 104) u119 119),Z463,Z463⟩,Z1541,Z3052,Z4460⟩,⟨⟨Z761,(R (R Z6999 u55 55) u119 119),Z761,Z761⟩,(R u116 (R u108 Z1864 108) 116),Z3380,(R (R Z4787 u8 8) u72 72)⟩,⟨⟨Z1135,(R (R Z7360 u55 55) u119 119),Z1135,Z1135⟩,(R u108 Z2265 108),Z3652,Z5869⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z6344 u55 55) u80 80) u119 119),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z1393 91),(R (R (R Z7815 u55 55) u104 104) u119 119),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2803,Z4088⟩,⟨⟨(R u27 Z522 27),(R (R Z6762 u55 55) u119 119),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u91 Z1592 91),Z3160,Z4544⟩,⟨⟨(R u65 Z866 65),(R Z7070 u80 80),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z1901 101),Z3472,(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u21 Z1162 21),(R Z7431 u80 80),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R Z2404 u48 48),Z3719,(R Z6000 u104 104)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z6460 u99 99),(R Z192 u72 72),(R Z192 u72 72)⟩,(R u91 Z1426 91),(R u121 Z2934 121),Z4244⟩,⟨⟨Z618,(R (R Z6851 u99 99) u111 111),Z618,Z618⟩,(R (R Z1657 u80 80) u128 128),(R (R (R Z3262 u111 111) u119 119) u128 128),Z4616⟩,⟨⟨(R u27 Z941 27),(R (R (R Z7143 u55 55) u99 99) u119 119),(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R Z2032 u38 38) u48 48),Z3545,(R Z5116 u78 78)⟩,⟨⟨Z1232,(R (R (R (R Z7488 u55 55) u80 80) u119 119) u128 128),Z1232,Z1232⟩,(R u116 Z2580 116),Z3810,(R (R Z6093 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6222,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1324,(R (R (R Z7680 u55 55) u111 111) u119 119),Z1324,Z1324⟩,(R u116 Z2693 116),Z3868⟩,⟨⟨Z346,(R (R Z6564 u55 55) u119 119),Z346,Z346⟩,Z1519,(R u121 Z2978 121),Z4384⟩,⟨⟨Z685,(R (R Z6937 u80 80) u99 99),Z685,Z685⟩,Z1786,Z3341,Z4732⟩,⟨⟨(R u116 Z1028 116),(R (R Z7260 u99 99) u111 111),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u110 Z2162 110),Z3613,Z5606⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6301 u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z1377 27),(R (R Z7766 u55 55) u119 119),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R (R Z2776 u22 22) u38 38),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z475,(R Z6678 u111 111),Z475,Z475⟩,(R Z1551 u78 78),(R u57 Z3106 57),Z4476⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R (R Z7014 u55 55) u104 104) u119 119),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R u37 Z1885 37),Z3388,(R (R (R Z4800 u8 8) u22 22) u72 72)⟩,⟨⟨Z1139,(R (R Z7372 u104 104) u111 111),Z1139,Z1139⟩,(R u108 Z2269 108),Z3668,Z5943⟩⟩,⟨⟨⟨Z141,Z6357,Z141,Z141⟩,⟨(R u27 Z1399 27),(R (R (R Z7852 u55 55) u119 119) u128 128),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2873,Z4116⟩,⟨⟨(R u91 Z544 91),(R (R (R Z6791 u55 55) u80 80) u119 119),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1606,(R u110 Z3192 110),Z4560⟩,⟨⟨(R (R Z904 u2 2) u22 22),(R (R (R Z7080 u55 55) u80 80) u119 119),(R (R Z904 u2 2) u22 22),(R (R Z904 u2 2) u22 22)⟩,(R u101 Z1937 101),Z3495,(R (R Z4849 u8 8) u72 72)⟩,⟨⟨(R Z1195 u85 85),(R (R (R Z7451 u55 55) u80 80) u119 119),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u121 Z2529 121),Z3741,(R (R Z6022 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z6488 u55 55) u119 119),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,Z1470,(R u121 Z2941 121),Z4260⟩,⟨⟨(R Z640 u5 5),(R (R (R Z6861 u55 55) u104 104) u119 119),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u37 (R u1 Z1672 1) 37),Z3269,Z4640⟩,⟨⟨(R u91 Z977 91),(R (R (R Z7172 u55 55) u119 119) u128 128),(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R (R Z2037 u8 8) u38 38) u48 48),Z3563,(R Z5142 u78 78)⟩,⟨⟨(R Z1248 u72 72),(R (R Z7529 u55 55) u119 119),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2594,Z3816,(R Z6109 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6238,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1350,(R (R Z7695 u55 55) u119 119),Z1350,Z1350⟩,(R u116 Z2697 116),Z3883⟩,⟨⟨(R Z350 u72 72),(R Z6590 u99 99),(R Z350 u72 72),(R Z350 u72 72)⟩,(R Z1525 u22 22),(R u57 (R u27 Z3003 27) 57),Z4416⟩,⟨⟨Z724,(R (R Z6945 u80 80) u128 128),Z724,Z724⟩,Z1819,Z3353,(R (R (R Z4751 u8 8) u72 72) u78 78)⟩,⟨⟨Z1036,(R (R (R Z7270 u55 55) u104 104) u119 119),Z1036,Z1036⟩,(R (R Z2222 u99 99) u111 111),Z3633,Z5714⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6312 u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1381 91),(R (R Z7788 u99 99) u111 111),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2781,(R (R Z4036 u8 8) u72 72)⟩,⟨⟨Z501,(R Z6716 u80 80),Z501,Z501⟩,(R u27 Z1564 27),(R u121 Z3132 121),Z4508⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z7041,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,(R u101 Z1891 101),Z3417,(R (R (R Z4811 u8 8) u22 22) u72 72)⟩,⟨⟨(R Z1144 u85 85),(R (R Z7395 u55 55) u119 119),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R Z2299 u46 46),Z3692,Z5966⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),(R Z6368 u99 99),(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,(R u27 Z1403 27),(R u116 Z2898 116),(R Z4160 u78 78)⟩,⟨⟨Z576,(R Z6820 u99 99),Z576,Z576⟩,Z1622,Z3202,Z4580⟩,⟨⟨Z920,(R Z7119 u99 99),Z920,Z920⟩,(R u101 Z1941 101),Z3512,(R (R Z4862 u8 8) u72 72)⟩,⟨⟨Z1201,(R (R Z7458 u80 80) u99 99),Z1201,Z1201⟩,Z2558,Z3775,Z6048⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z6498 u99 99),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,Z1496,(R u57 Z2947 57),Z4292⟩,⟨⟨(R Z666 u78 78),(R (R Z6899 u55 55) u119 119),(R Z666 u78 78),(R Z666 u78 78)⟩,Z1712,Z3277,Z4684⟩,⟨⟨Z992,(R Z7192 u80 80),Z992,Z992⟩,(R u57 Z2080 57),Z3572,(R Z5147 u78 78)⟩,⟨⟨(R Z1253 u72 72),(R (R (R Z7537 u55 55) u99 99) u119 119),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u116 Z2675 116),Z3833,Z6125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z6158,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z7566 u55 55) u119 119) u128 128),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u116 Z2685 116),Z3854⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z6534 u99 99),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,Z1503,(R u57 Z2953 57),(R Z4328 u22 22)⟩,⟨⟨Z673,Z6922,Z673,Z673⟩,Z1759,Z3321,Z4704⟩,⟨⟨(R Z1011 u52 52),(R Z7230 u104 104),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u110 (R u108 Z2144 108) 110),Z3583,(R Z5454 u22 22)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6261 u104 104),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1356,(R (R (R Z7710 u55 55) u104 104) u119 119),Z1356,Z1356⟩,(R u37 (R u21 Z2710 21) 37),(R (R Z3988 u8 8) u72 72)⟩,⟨⟨(R u1 Z424 1),(R (R Z6598 u99 99) u128 128),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1533,(R u121 (R u91 Z3038 91) 121),Z4436⟩,⟨⟨Z733,(R Z6983 u99 99),Z733,Z733⟩,(R u116 (R u108 Z1858 108) 116),Z3375,(R (R (R Z4784 u8 8) u22 22) u72 72)⟩,⟨⟨Z1132,(R Z7312 u104 104),Z1132,Z1132⟩,(R u112 (R u108 Z2260 108) 112),Z3642,Z5750⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z6341 u55 55) u80 80) u119 119),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1387 91),(R (R Z7809 u104 104) u111 111),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2800,Z4068⟩,⟨⟨(R Z510 u78 78),(R Z6733 u80 80),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u91 Z1585 91),(R u121 Z3150 121),Z4532⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z7060 u104 104),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u101 Z1896 101),Z3456,(R (R Z4826 u8 8) u72 72)⟩,⟨⟨(R u21 Z1151 21),(R (R Z7410 u80 80) u128 128),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u112 (R u110 Z2367 110) 112),Z3713,(R Z5994 u99 99)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6454,(R Z189 u72 72),(R Z189 u72 72)⟩,(R u91 Z1423 91),(R u57 Z2929 57),Z4212⟩,⟨⟨(R u108 Z606 108),Z6845,(R u108 Z606 108),(R u108 Z606 108)⟩,(R Z1654 u128 128),(R Z3233 u55 55),Z4604⟩,⟨⟨Z933,(R (R Z7137 u99 99) u104 104),Z933,Z933⟩,(R u37 Z1969 37),Z3524,(R (R Z5089 u22 22) u78 78)⟩,⟨⟨(R (R Z1225 u8 8) u22 22),(R (R (R Z7467 u80 80) u104 104) u128 128),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,(R u116 Z2568 116),Z3789,(R Z6068 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6194,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7650 u55 55) u119 119),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u116 Z2690 116),Z3862⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z6558,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,Z1510,(R u121 Z2974 121),(R Z4368 u22 22)⟩,⟨⟨Z679,(R Z6932 u80 80),Z679,Z679⟩,Z1763,Z3337,Z4720⟩,⟨⟨Z1018,(R (R Z7255 u55 55) u119 119),Z1018,Z1018⟩,(R u110 (R u108 Z2156 108) 110),Z3599,Z5521⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6288 u55 55) u119 119),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z1367 27),(R (R (R Z7739 u55 55) u99 99) u119 119),(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R u101 Z2734 101),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z469,(R (R (R Z6622 u55 55) u104 104) u119 119),Z469,Z469⟩,Z1544,(R Z3074 u52 52),Z4464⟩,⟨⟨Z764,(R (R Z7004 u99 99) u111 111),Z764,Z764⟩,(R u37 Z1879 37),Z3382,(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z1136,(R (R Z7362 u99 99) u104 104),Z1136,Z1136⟩,(R u112 (R u108 Z2266 108) 112),Z3661,Z5870⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6346 u80 80) u128 128),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u27 Z1396 27),(R (R Z7816 u104 104) u128 128),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2804,Z4100⟩,⟨⟨(R u27 Z524 27),(R Z6771 u104 104),(R u27 Z524 27),(R u27 Z524 27)⟩,(R u91 Z1596 91),Z3167,Z4548⟩,⟨⟨Z883,(R Z7071 u80 80),Z883,Z883⟩,(R u101 Z1903 101),Z3475,(R (R Z4845 u8 8) u72 72)⟩,⟨⟨(R Z1173 u55 55),(R (R (R Z7432 u55 55) u80 80) u119 119),(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R Z2406 u48 48),Z3721,(R Z6010 u111 111)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z6461 u104 104),(R Z193 u72 72),(R Z193 u72 72)⟩,(R u91 Z1427 91),(R u121 Z2935 121),Z4248⟩,⟨⟨Z621,(R Z6853 u99 99),Z621,Z621⟩,(R (R Z1658 u80 80) u128 128),Z3265,Z4620⟩,⟨⟨(R u27 Z945 27),(R (R Z7147 u104 104) u111 111),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R (R Z2033 u8 8) u38 38) u48 48),Z3546,(R Z5117 u78 78)⟩,⟨⟨Z1236,(R (R Z7510 u55 55) u119 119),Z1236,Z1236⟩,(R u116 Z2583 116),Z3811,(R (R Z6094 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6225 u55 55) u119 119),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1329,(R (R Z7685 u55 55) u119 119),Z1329,Z1329⟩,(R u116 Z2694 116),Z3874⟩,⟨⟨(R Z347 u72 72),(R (R Z6570 u99 99) u104 104),(R Z347 u72 72),(R Z347 u72 72)⟩,(R Z1521 u22 22),(R u121 Z2979 121),Z4404⟩,⟨⟨Z688,(R (R Z6938 u80 80) u104 104),Z688,Z688⟩,Z1787,Z3343,(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R u116 Z1031 116),(R Z7262 u99 99),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2170,Z3614,Z5607⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6303 u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1378 91),(R (R (R Z7768 u55 55) u119 119) u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2777 u22 22) u38 38),(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z478,(R (R Z6701 u55 55) u119 119),Z478,Z478⟩,(R u27 Z1554 27),(R u57 Z3111 57),Z4480⟩,⟨⟨Z778,(R (R (R Z7029 u55 55) u111 111) u119 119),Z778,Z778⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3390,(R (R (R Z4802 u8 8) u22 22) u72 72)⟩,⟨⟨Z1140,(R Z7374 u104 104),Z1140,Z1140⟩,(R u108 Z2273 108),Z3689,Z5954⟩⟩,⟨⟨⟨Z149,Z6358,Z149,Z149⟩,(R u27 Z1400 27),Z2874,Z4120⟩,⟨⟨Z565,(R (R Z6792 u80 80) u128 128),Z565,Z565⟩,Z1618,Z3193,Z4568⟩,⟨⟨(R (R Z906 u2 2) u22 22),(R (R Z7093 u55 55) u119 119),(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,(R u101 Z1938 101),Z3496,(R (R Z4853 u8 8) u72 72)⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R (R Z7452 u80 80) u128 128),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,Z2541,Z3750,(R (R Z6023 u55 55) u119 119)⟩⟩,⟨⟨⟨Z247,Z6493,Z247,Z247⟩,Z1483,(R u121 Z2943 121),Z4272⟩,⟨⟨(R Z642 u5 5),(R (R Z6881 u55 55) u119 119),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u101 (R u65 Z1692 65) 101),Z3271,Z4644⟩,⟨⟨(R u91 Z980 91),Z7178,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u57 Z2067 57),Z3564,(R Z5144 u78 78)⟩,⟨⟨Z1249,(R (R Z7531 u99 99) u104 104),Z1249,Z1249⟩,(R (R Z2616 u52 52) u55 55),Z3817,(R Z6110 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6250,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1351,(R (R Z7697 u99 99) u104 104),Z1351,Z1351⟩,(R u116 Z2698 116),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z352,(R Z6592 u99 99),Z352,Z352⟩,(R Z1526 u22 22),(R u57 (R u27 Z3012 27) 57),Z4420⟩,⟨⟨Z726,(R Z6950 u99 99),Z726,Z726⟩,Z1822,Z3355,(R (R (R (R Z4753 u8 8) u22 22) u72 72) u78 78)⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z7290 u55 55) u119 119),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,(R u112 (R u108 Z2254 108) 112),Z3635,Z5728⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6314 u80 80) u99 99),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1382 91),(R (R (R (R Z7789 u55 55) u99 99) u111 111) u119 119),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2788,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R Z506 u78 78),Z6721,(R Z506 u78 78),(R Z506 u78 78)⟩,(R u27 Z1565 27),(R u121 Z3138 121),Z4512⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z7043,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,(R u101 Z1892 101),Z3432,(R (R Z4813 u8 8) u72 72)⟩,⟨⟨(R Z1145 u85 85),(R Z7401 u80 80),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u110 (R u101 Z2307 101) 110),Z3694,(R Z5970 u80 80)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R Z6369 u104 104),(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,(R u27 Z1404 27),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4176 u78 78)⟩,⟨⟨Z577,(R (R Z6827 u55 55) u119 119),Z577,Z577⟩,Z1626,(R u110 Z3203 110),Z4584⟩,⟨⟨Z924,(R (R Z7126 u55 55) u119 119),Z924,Z924⟩,Z1958,Z3515,(R Z4953 u22 22)⟩,⟨⟨Z1206,(R (R (R (R Z7459 u55 55) u80 80) u99 99) u119 119),Z1206,Z1206⟩,Z2560,Z3776,Z6058⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R Z6513 u111 111),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,(R Z1498 u85 85),(R u57 Z2948 57),Z4300⟩,⟨⟨(R Z668 u78 78),Z6907,(R Z668 u78 78),(R Z668 u78 78)⟩,Z1726,Z3279,Z4688⟩,⟨⟨Z995,(R (R Z7194 u80 80) u104 104),Z995,Z995⟩,Z2112,Z3574,(R Z5155 u78 78)⟩,⟨⟨Z1254,(R Z7543 u104 104),Z1254,Z1254⟩,(R u116 Z2678 116),Z3835,Z6126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6161 u55 55) u119 119),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7633,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u116 Z2686 116),Z3858⟩,⟨⟨(R Z298 u78 78),(R Z6536 u99 99),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1504,(R u57 Z2954 57),(R Z4332 u22 22)⟩,⟨⟨Z674,(R Z6923 u99 99),Z674,Z674⟩,Z1760,Z3322,Z4708⟩,⟨⟨(R Z1012 u52 52),(R (R Z7236 u55 55) u119 119),(R Z1012 u52 52),(R Z1012 u52 52)⟩,(R u110 Z2150 110),Z3589,(R Z5455 u22 22)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6282,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1357,(R (R (R Z7725 u55 55) u111 111) u119 119),Z1357,Z1357⟩,(R u37 (R u21 Z2719 21) 37),(R (R (R Z3992 u8 8) u22 22) u72 72)⟩,⟨⟨(R u65 Z437 65),(R (R Z6600 u99 99) u128 128),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1535,(R u121 (R u91 Z3040 91) 121),Z4448⟩,⟨⟨Z739,(R (R Z6990 u55 55) u119 119),Z739,Z739⟩,(R u108 Z1859 108),Z3376,(R (R Z4785 u8 8) u72 72)⟩,⟨⟨Z1133,(R (R Z7341 u55 55) u119 119),Z1133,Z1133⟩,(R u112 (R u108 Z2261 108) 112),Z3644,Z5751⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z6342 u55 55) u80 80) u119 119),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1388 91),(R (R (R (R Z7810 u55 55) u104 104) u111 111) u119 119),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2801,Z4072⟩,⟨⟨(R Z511 u78 78),(R (R Z6746 u55 55) u119 119),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u91 Z1586 91),Z3155,Z4536⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z7066 u55 55) u119 119),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u101 Z1898 101),Z3469,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z1156,(R Z7424 u80 80),Z1156,Z1156⟩,(R u110 (R Z2380 u78 78) 110),Z3716,(R Z5996 u99 99)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6456,(R Z190 u72 72),(R Z190 u72 72)⟩,(R u91 Z1424 91),(R u121 Z2930 121),Z4220⟩,⟨⟨(R u108 Z611 108),(R (R Z6846 u55 55) u119 119),(R u108 Z611 108),(R u108 Z611 108)⟩,(R (R Z1655 u80 80) u128 128),(R (R (R Z3258 u111 111) u119 119) u128 128),Z4608⟩,⟨⟨Z934,(R (R Z7140 u99 99) u111 111),Z934,Z934⟩,(R u37 Z1971 37),Z3538,(R (R Z5091 u22 22) u78 78)⟩,⟨⟨(R (R Z1227 u8 8) u22 22),(R (R (R Z7486 u55 55) u80 80) u119 119),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,(R u116 Z2578 116),Z3791,(R Z6070 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6196,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1307,(R (R (R Z7658 u55 55) u99 99) u119 119),Z1307,Z1307⟩,(R u116 Z2691 116),Z3864⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z6561 u55 55) u119 119),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,Z1512,(R u121 Z2976 121),Z4372⟩,⟨⟨Z682,(R Z6934 u80 80),Z682,Z682⟩,Z1772,Z3339,Z4724⟩,⟨⟨(R u116 Z1025 116),(R Z7256 u128 128),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u108 Z2158 108),Z3602,Z5598⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6293 u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z1368 27),(R (R (R Z7746 u55 55) u104 104) u119 119),(R u27 Z1368 27),(R u27 Z1368 27)⟩,Z2753,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z471,(R (R (R Z6623 u55 55) u104 104) u119 119),Z471,Z471⟩,(R Z1547 u78 78),(R (R Z3076 u44 44) u52 52),Z4468⟩,⟨⟨(R Z771 u80 80),(R Z7006 u99 99),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u37 Z1880 37),Z3384,(R (R Z4789 u8 8) u72 72)⟩,⟨⟨Z1137,(R (R Z7365 u99 99) u111 111),Z1137,Z1137⟩,(R u112 (R u108 Z2267 108) 112),Z3663,Z5871⟩⟩,⟨⟨⟨Z113,(R (R Z6348 u80 80) u128 128),Z113,Z113⟩,⟨(R u27 Z1397 27),(R (R (R (R Z7817 u55 55) u104 104) u119 119) u128 128),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2805,Z4108⟩,⟨⟨(R u27 Z528 27),(R (R Z6785 u80 80) u104 104),(R u27 Z528 27),(R u27 Z528 27)⟩,(R u91 Z1597 91),Z3173,Z4552⟩,⟨⟨Z885,(R (R Z7073 u80 80) u99 99),Z885,Z885⟩,(R u101 Z1904 101),Z3489,(R (R Z4846 u8 8) u72 72)⟩,⟨⟨Z1180,(R Z7434 u80 80),Z1180,Z1180⟩,(R u57 Z2490 57),Z3722,Z6018⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z6485 u55 55) u119 119),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,Z1447,(R u121 Z2936 121),Z4252⟩,⟨⟨Z628,(R (R (R Z6854 u55 55) u99 99) u119 119),Z628,Z628⟩,Z1659,Z3266,Z4628⟩,⟨⟨(R u27 Z954 27),(R (R (R Z7150 u55 55) u104 104) u119 119),(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R Z2034 u8 8) u38 38),Z3547,(R Z5138 u78 78)⟩,⟨⟨Z1242,Z7512,Z1242,Z1242⟩,Z2586,Z3813,(R (R Z6095 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6226 u55 55) u119 119),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1330,(R (R (R Z7687 u55 55) u119 119) u128 128),Z1330,Z1330⟩,(R u116 Z2695 116),Z3875⟩,⟨⟨(R Z348 u72 72),(R (R Z6572 u99 99) u104 104),(R Z348 u72 72),(R Z348 u72 72)⟩,(R Z1522 u22 22),(R u121 Z2980 121),Z4408⟩,⟨⟨(R Z694 u46 46),(R Z6943 u80 80),(R Z694 u46 46),(R Z694 u46 46)⟩,Z1788,Z3351,(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z1032,(R (R (R Z7263 u55 55) u99 99) u119 119),Z1032,Z1032⟩,(R Z2193 u44 44),Z3620,Z5708⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6306 u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1379 91),(R (R Z7773 u99 99) u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2778 u22 22) u38 38),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R Z480 u2 2),(R Z6706 u128 128),(R Z480 u2 2),(R Z480 u2 2)⟩,(R u27 Z1558 27),(R u57 Z3112 57),Z4500⟩,⟨⟨Z783,(R (R Z7034 u55 55) u119 119),Z783,Z783⟩,(R u101 Z1889 101),Z3412,(R (R (R Z4807 u8 8) u22 22) u72 72)⟩,⟨⟨Z1141,(R (R (R Z7375 u55 55) u104 104) u119 119),Z1141,Z1141⟩,Z2276,Z3690,Z5958⟩⟩,⟨⟨⟨Z161,Z6362,Z161,Z161⟩,(R u27 Z1401 27),Z2875,(R Z4136 u78 78)⟩,⟨⟨Z566,(R Z6797 u99 99),Z566,Z566⟩,Z1620,(R u110 Z3194 110),Z4572⟩,⟨⟨(R (R Z908 u2 2) u22 22),(R (R Z7116 u55 55) u119 119),(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,(R u110 (R u101 Z1939 101) 110),Z3508,(R (R Z4855 u8 8) u72 72)⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R (R (R Z7453 u80 80) u99 99) u104 104),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,Z2547,Z3756,(R (R Z6024 u55 55) u119 119)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z6494,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,(R Z1494 u85 85),(R u121 Z2944 121),Z4276⟩,⟨⟨(R Z643 u5 5),(R (R (R Z6883 u55 55) u119 119) u128 128),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u101 (R u65 Z1703 65) 101),Z3273,Z4676⟩,⟨⟨Z985,(R Z7180 u104 104),Z985,Z985⟩,(R u57 Z2070 57),Z3569,(R Z5145 u78 78)⟩,⟨⟨(R Z1250 u72 72),(R (R Z7534 u99 99) u111 111),(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R (R Z2646 u99 99) u119 119),Z3823,Z6113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6254,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1352,(R (R Z7700 u99 99) u111 111),Z1352,Z1352⟩,(R u116 Z2699 116),(R (R (R Z3978 u8 8) u72 72) u78 78)⟩,⟨⟨Z406,(R (R (R Z6593 u55 55) u99 99) u119 119),Z406,Z406⟩,Z1527,(R u57 (R u27 Z3014 27) 57),Z4424⟩,⟨⟨Z728,(R (R Z6957 u55 55) u119 119),Z728,Z728⟩,Z1825,Z3359,(R (R (R Z4757 u8 8) u72 72) u78 78)⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z7291 u128 128),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,(R u112 (R u108 Z2255 108) 112),Z3637,Z5747⟩⟩,⟨⟨⟨Z88,(R (R Z6317 u80 80) u104 104),Z88,Z88⟩,⟨(R u91 Z1383 91),(R (R (R Z7794 u55 55) u99 99) u119 119),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2790,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R Z507 u78 78),(R Z6722 u99 99),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u27 Z1570 27),(R u121 Z3142 121),Z4516⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R Z7045 u104 104),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,(R u101 Z1893 101),Z3441,(R (R Z4814 u8 8) u72 72)⟩,⟨⟨(R Z1146 u85 85),(R (R Z7403 u80 80) u104 104),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u110 (R u101 Z2310 101) 110),Z3696,Z5974⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z6390,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,Z1420,(R u57 Z2918 57),(R Z4180 u78 78)⟩,⟨⟨Z582,Z6829,Z582,Z582⟩,Z1627,(R u110 Z3204 110),Z4588⟩,⟨⟨Z930,Z7134,Z930,Z930⟩,(R u37 Z1959 37),Z3517,(R Z4955 u22 22)⟩,⟨⟨Z1208,(R (R (R Z7460 u80 80) u99 99) u128 128),Z1208,Z1208⟩,Z2561,Z3782,Z6062⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),Z6522,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R Z1499 u85 85),(R u57 Z2949 57),Z4304⟩,⟨⟨(R Z669 u78 78),(R Z6908 u99 99),(R Z669 u78 78),(R Z669 u78 78)⟩,(R (R Z1734 u2 2) u38 38),Z3282,Z4692⟩,⟨⟨Z1000,(R Z7199 u80 80),Z1000,Z1000⟩,Z2117,Z3575,(R Z5208 u22 22)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z7544 u55 55) u104 104) u119 119),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u116 Z2680 116),Z3837,Z6130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6162 u55 55) u119 119),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7641 u55 55) u119 119),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u116 Z2687 116),Z3859⟩,⟨⟨Z300,(R Z6538 u104 104),Z300,Z300⟩,Z1506,(R u57 Z2955 57),(R Z4356 u22 22)⟩,⟨⟨Z676,(R Z6924 u104 104),Z676,Z676⟩,Z1761,Z3326,Z4712⟩,⟨⟨(R Z1013 u52 52),Z7238,(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u110 (R u108 Z2154 108) 110),Z3593,(R Z5463 u22 22)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6285 u55 55) u119 119),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1358,(R (R Z7730 u55 55) u119 119),Z1358,Z1358⟩,(R u37 (R u21 Z2720 21) 37),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z459,(R Z6618 u104 104),Z459,Z459⟩,Z1539,(R u121 (R u91 Z3041 91) 121),Z4456⟩,⟨⟨Z742,(R Z6993 u104 104),Z742,Z742⟩,(R u116 Z1860 116),Z3378,(R (R Z4786 u8 8) u72 72)⟩,⟨⟨Z1134,Z7343,Z1134,Z1134⟩,(R u112 (R u108 Z2262 108) 112),Z3645,Z5752⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z6343 u55 55) u80 80) u119 119),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1389 91),(R (R (R Z7811 u104 104) u111 111) u128 128),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2802,Z4080⟩,⟨⟨(R u27 Z518 27),(R Z6755 u99 99),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1591 91),Z3158,Z4540⟩,⟨⟨(R u65 Z859 65),(R Z7068 u80 80),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z1899 101),Z3470,(R (R Z4828 u8 8) u72 72)⟩,⟨⟨(R u21 Z1160 21),(R (R Z7426 u80 80) u104 104),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2395,Z3718,(R Z5998 u104 104)⟩⟩,⟨⟨⟨Z191,(R Z6457 u99 99),Z191,Z191⟩,(R u91 Z1425 91),(R u121 Z2931 121),Z4240⟩,⟨⟨(R Z612 u80 80),(R Z6847 u128 128),(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R Z1656 u80 80) u128 128),(R (R Z3260 u111 111) u128 128),Z4612⟩,⟨⟨Z935,(R Z7142 u99 99),Z935,Z935⟩,(R u37 Z1973 37),Z3539,(R (R Z5092 u22 22) u78 78)⟩,⟨⟨Z1231,(R (R Z7487 u80 80) u128 128),Z1231,Z1231⟩,(R u116 Z2579 116),Z3792,(R Z6072 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6214 u111 111),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1319,(R (R (R Z7665 u55 55) u104 104) u119 119),Z1319,Z1319⟩,(R u116 Z2692 116),Z3866⟩,⟨⟨(R Z326 u5 5),(R (R Z6562 u55 55) u119 119),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1513,(R u121 Z2977 121),Z4380⟩,⟨⟨Z683,(R Z6936 u80 80),Z683,Z683⟩,Z1773,Z3340,Z4728⟩,⟨⟨Z1027,(R (R Z7257 u99 99) u104 104),Z1027,Z1027⟩,(R u110 Z2161 110),Z3603,Z5605⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6294 u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z1369 27),(R (R (R Z7761 u55 55) u111 111) u119 119),(R u27 Z1369 27),(R u27 Z1369 27)⟩,Z2764,(R (R Z4012 u8 8) u72 72)⟩,⟨⟨Z472,(R (R (R Z6624 u55 55) u104 104) u119 119),Z472,Z472⟩,(R Z1549 u78 78),(R u116 (R u108 Z3098 108) 116),Z4472⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (R Z7007 u55 55) u99 99) u119 119),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R u37 Z1883 37),Z3385,(R (R (R Z4799 u8 8) u22 22) u72 72)⟩,⟨⟨Z1138,(R Z7367 u99 99),Z1138,Z1138⟩,(R u112 (R u108 Z2268 108) 112),Z3665,Z5872⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6353,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z1398 27),(R (R (R Z7846 u55 55) u111 111) u119 119),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2859,Z4112⟩,⟨⟨(R u27 Z531 27),(R Z6790 u80 80),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1598 91),(R Z3179 u46 46),Z4556⟩,⟨⟨Z898,(R (R Z7074 u80 80) u104 104),Z898,Z898⟩,(R u110 (R u101 Z1936 101) 110),Z3491,(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z1182,(R (R (R Z7442 u55 55) u80 80) u119 119),Z1182,Z1182⟩,(R u121 Z2516 121),Z3724,(R (R Z6021 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z6486 u55 55) u119 119),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u21 Z1455 21),(R u121 Z2939 121),(R Z4256 u22 22)⟩,⟨⟨(R Z639 u5 5),(R (R Z6855 u99 99) u128 128),(R Z639 u5 5),(R Z639 u5 5)⟩,(R u37 (R u1 Z1666 1) 37),Z3268,Z4636⟩,⟨⟨(R u91 Z967 91),(R (R Z7170 u55 55) u119 119),(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R (R Z2035 u8 8) u38 38) u48 48),Z3550,(R Z5139 u78 78)⟩,⟨⟨Z1245,(R (R Z7520 u55 55) u119 119),Z1245,Z1245⟩,Z2592,Z3814,(R Z6098 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6237,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1347,(R Z7688 u99 99),Z1347,Z1347⟩,(R u116 Z2696 116),Z3881⟩,⟨⟨(R Z349 u72 72),(R (R Z6582 u99 99) u111 111),(R Z349 u72 72),(R Z349 u72 72)⟩,(R Z1524 u22 22),(R u121 Z2982 121),Z4412⟩,⟨⟨(R Z695 u46 46),(R (R (R Z6944 u55 55) u80 80) u119 119),(R Z695 u46 46),(R Z695 u46 46)⟩,Z1818,Z3352,(R (R Z4739 u8 8) u72 72)⟩,⟨⟨(R u116 Z1034 116),(R Z7269 u104 104),(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R Z2194 u44 44),Z3632,Z5713⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6310 u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1380 91),(R (R (R (R Z7774 u55 55) u99 99) u104 104) u119 119),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R Z2779 u22 22) u38 38),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R Z485 u2 2),(R (R (R Z6710 u55 55) u119 119) u128 128),(R Z485 u2 2),(R Z485 u2 2)⟩,(R u27 Z1559 27),(R u57 Z3123 57),Z4504⟩,⟨⟨(R Z798 u8 8),(R (R (R Z7036 u55 55) u119 119) u128 128),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u101 Z1890 101),Z3415,(R (R (R Z4809 u8 8) u22 22) u72 72)⟩,⟨⟨(R Z1142 u85 85),(R (R Z7376 u104 104) u128 128),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u37 Z2291 37),Z3691,Z5962⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),(R Z6366 u99 99),(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,(R u27 Z1402 27),Z2879,(R Z4148 u78 78)⟩,⟨⟨Z570,(R (R Z6804 u55 55) u119 119),Z570,Z570⟩,Z1621,(R u110 Z3201 110),Z4576⟩,⟨⟨Z914,Z7118,Z914,Z914⟩,(R u110 (R u101 Z1940 101) 110),Z3509,(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R (R (R Z7456 u80 80) u99 99) u111 111),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,Z2551,Z3763,Z6046⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),Z6495,(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,(R Z1495 u85 85),(R u121 Z2945 121),Z4280⟩,⟨⟨(R Z665 u78 78),(R Z6886 u80 80),(R Z665 u78 78),(R Z665 u78 78)⟩,(R u101 (R u65 Z1704 65) 101),Z3275,Z4680⟩,⟨⟨Z989,(R Z7187 u128 128),Z989,Z989⟩,(R u57 Z2074 57),Z3570,(R Z5146 u78 78)⟩,⟨⟨(R Z1252 u72 72),(R Z7536 u99 99),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u116 Z2674 116),Z3830,Z6114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6256,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1354,(R Z7702 u99 99),Z1354,Z1354⟩,Z2700,(R (R (R Z3980 u8 8) u72 72) u78 78)⟩,⟨⟨(R u1 Z411 1),(R (R (R Z6594 u55 55) u99 99) u119 119),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1528,(R u57 (R u27 Z3015 27) 57),Z4428⟩,⟨⟨Z729,(R (R Z6980 u55 55) u119 119),Z729,Z729⟩,Z1831,Z3372,(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z7299 u80 80) u104 104),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,(R u112 (R u108 Z2256 108) 112),Z3639,Z5748⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6329 u80 80) u111 111),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1384 91),(R (R Z7795 u99 99) u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2794,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R Z508 u78 78),(R Z6723 u104 104),(R Z508 u78 78),(R Z508 u78 78)⟩,(R u91 Z1580 91),(R u121 Z3144 121),Z4520⟩,⟨⟨Z830,(R (R Z7051 u55 55) u119 119),Z830,Z830⟩,(R u101 Z1894 101),Z3443,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z1148,(R Z7408 u80 80),Z1148,Z1148⟩,(R u110 (R u101 Z2311 101) 110),Z3707,Z5986⟩⟩,⟨⟨⟨Z177,(R (R Z6393 u55 55) u119 119),Z177,Z177⟩,(R u91 Z1421 91),(R u57 Z2925 57),(R Z4184 u78 78)⟩,⟨⟨(R Z589 u44 44),(R Z6830 u99 99),(R Z589 u44 44),(R Z589 u44 44)⟩,Z1634,(R Z3206 u128 128),Z4592⟩,⟨⟨Z931,(R (R Z7135 u55 55) u119 119),Z931,Z931⟩,(R u37 Z1960 37),Z3519,Z5008⟩,⟨⟨Z1210,(R (R Z7465 u80 80) u104 104),Z1210,Z1210⟩,(R Z2562 u52 52),Z3784,Z6064⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z6525 u55 55) u119 119),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,Z1500,(R u57 Z2950 57),Z4308⟩,⟨⟨Z670,(R Z6909 u104 104),Z670,Z670⟩,(R (R Z1735 u2 2) u38 38),Z3317,Z4696⟩,⟨⟨Z1001,(R Z7207 u104 104),Z1001,Z1001⟩,Z2126,Z3578,Z5363⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z7559 u55 55) u111 111) u119 119),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u116 Z2682 116),Z3840,(R Z6134 u99 99)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16749 ok16749)
