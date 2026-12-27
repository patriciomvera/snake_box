import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s33296 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1597552) (lf 155655) (lf 155655)) (node (lf 26941055082509) (lf 109964048924736) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1044912087350706188) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 7674584203072756809742) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 24191134965770) (lf 107215269527616) (lf 24191134965770) (lf 24191134965770)) (node (lf 105564995944616) (lf 9297996768450533867548) (lf 105564995944616) (lf 105564995944616)) (node (lf 558499136593936412) (lf 1153057309192093790) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 136905641238713) (lf 8117360110635189665818) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6241361947) (lf 123155772080156) (lf 6241361947) (lf 6241361947)) (node (lf 1126004372998078618) (lf 7084387488397454164012) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345474257) (lf 7305703361494888349704) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358756543) (lf 9445732855025110859812) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 95119098552483) (lf 15302459492) (lf 95119098552483) (lf 95119098552483)) (node (lf 1581121) (lf 123158725001312) (lf 1581121) (lf 1581121)) (node (lf 128108608659625) (lf 108861046964236) (lf 128108608659625) (lf 128108608659625)) (node (lf 3408193) (lf 8560289146082511536176) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 878294296783290396) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 126458065518694) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 1112519960179884058) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 7305703364793423233038) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 783713206178758790) (lf 138552693776508) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1098979476296319140) (lf 1116978477548830748) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1135030266232471708) (lf 8559919828922833928200) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17114816699) (lf 8191291202118238208026) (lf 17114816699) (lf 17114816699))) (node (node (lf 103914386186381) (lf 105564391079976) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311917) (lf 1135001672419770412) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315726437) (lf 8191291192222633558024) (lf 7315726437) (lf 7315726437)) (node (lf 70927023743073) (lf 122058407919676) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 8412526037914533249156) (lf 138553498501216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231151792) (lf 1117018066141511780) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906726115) (lf 7305757406889440149516) (lf 15906726115) (lf 15906726115)) (node (lf 3539313) (lf 9445669823322025230406) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13355786375) (lf 1116979578335592478) (lf 13355786375) (lf 13355786375)) (node (lf 131404458762415) (lf 136349643374704) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609976631447) (lf 14899634270) (lf 122609976631447) (lf 122609976631447)) (node (lf 9224480056518695862450) (lf 9445624756539425865742) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429659287) (lf 138551552344176) (lf 14429659287) (lf 14429659287)) (node (lf 1368215) (lf 810740299420041256) (lf 1368215) (lf 1368215)) (node (lf 140202699612375) (lf 6051225685288554807304) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792886373586534460) (lf 96768029491236) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 87421577519247) (lf 126455380754476) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138589) (lf 9371810779537410097204) (lf 106115557138589) (lf 106115557138589)) (node (lf 1099008067021611172) (lf 6936615359831718608908) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304358969569) (lf 130855843250256) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1384489) (lf 116558702772252) (lf 1384489) (lf 1384489)) (node (lf 1035945575395639430) (lf 9150621013826612281444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307900350637) (lf 9445669791436188024844) (lf 130307900350637) (lf 130307900350637)) (node (lf 3383707) (lf 8560280156475442823248) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261243017) (lf 107213927350316) (lf 110512261243017) (lf 110512261243017)) (node (lf 62126769446959) (lf 6862963500321660567580) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241869851) (lf 1112511167039520838) (lf 6241869851) (lf 6241869851)) (node (lf 16443547829) (lf 90170288537626) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421711769747) (lf 14362542166) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526425) (lf 1026937274548125736) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329681) (lf 7674584199774221926408) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872513900345131196) (lf 8707709969688055742500) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6442696732) (lf 13423296570) (lf 6442696732) (lf 6442696732)) (node (lf 4362592303) (lf 1026937276158738496) (lf 4362592303) (lf 4362592303)) (node (lf 9076870068535266164902) (lf 8191048000041778364428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457321) (lf 8707709976285125509168) (lf 3457321) (lf 3457321))) (node (node (lf 97318121808009) (lf 1144008873553674284) (lf 97318121808009) (lf 97318121808009)) (node (lf 1794243) (lf 12013633548) (lf 1794243) (lf 1794243)) (node (lf 140203773485231) (lf 6051225688587089690638) (lf 140203773485231) (lf 140203773485231)) (node (lf 12080734260) (lf 8781695135152958406748) (lf 12080734260) (lf 12080734260))))) (node (node (node (node (lf 1138821) (lf 16913031292) (lf 1138821) (lf 1138821)) (node (lf 59926672416781) (lf 105563317731392) (lf 59926672416781) (lf 59926672416781)) (node (lf 7516856398) (lf 1071955127001006092) (lf 7516856398) (lf 7516856398)) (node (lf 70926084186193) (lf 8707601871202370748430) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 94567463469188) (lf 1135014321366990912) (lf 94567463469188) (lf 94567463469188)) (node (lf 1532083) (lf 9298023790048298139676) (lf 1532083) (lf 1532083)) (node (lf 139103322218715) (lf 1153057310131617900) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410315284664) (lf 8781442897289941483546) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237069837) (lf 94568603549726) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026781) (lf 8265006130714777223212) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564942032) (lf 8707655911099364409352) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445881521099734106334) (lf 103365904662576) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229436579) (lf 16913072252) (lf 125906229436579) (lf 125906229436579)) (node (lf 8657575997) (lf 125357748256868) (lf 8657575997) (lf 8657575997)) (node (lf 136904835899593) (lf 127552744914956) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408215) (lf 8781695110963702595632) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074084997) (lf 109961632899100) (lf 11074084997) (lf 11074084997)) (node (lf 846773498580074636) (lf 139652205052030) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 134155184283858) (lf 990890335318802468) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007251) (lf 8560081961807954444302) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 1117015862219309152) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123072213014) (lf 9371783745845017919518) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701855) (lf 5682236760618164142088) (lf 69825498701855) (lf 69825498701855)) (node (lf 2072701) (lf 9445669799132769419290) (lf 2072701) (lf 2072701))) (node (node (lf 103364630364300) (lf 125355600674856) (lf 103364630364300) (lf 103364630364300)) (node (lf 68723570810909) (lf 1008916279371497518) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598678076773038304280612) (lf 8560280116893024223240) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926889590881) (lf 140750105870396) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 6912548903) (lf 138553766936676) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 1144052858045317244) (lf 1728707) (lf 1728707)) (node (lf 1126030764565946594) (lf 7674737324360576057356) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3375481) (lf 8781641079862801956934) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13355901063) (lf 878296496611885096) (lf 13355901063) (lf 13355901063)) (node (lf 855780697969049742) (lf 1144050654995529848) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1108007568553951382) (lf 15570231400) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131061) (lf 8781587005880947834894) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429708439) (lf 1144050654123114616) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 8412580081105698816040) (lf 1515577) (lf 1515577)) (node (lf 1008928926708973726) (lf 7305604282303086018568) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 139105067180221) (lf 120957285662756) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122608365592719) (lf 139649520484396) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472861) (lf 1026919678603984948) (lf 139101174472861) (lf 139101174472861)) (node (lf 61029808136231) (lf 8190993956846249820172) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304224751809) (lf 129757136912476) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 57727112224777) (lf 783718704340123688) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 1144040757645934694) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307833233580) (lf 8781641047976964751372) (lf 130307833233580) (lf 130307833233580)) (node (lf 1245323) (lf 8560289163674697580624) (lf 1245323) (lf 1245323)))) (node (node (node (lf 7379454317793297612932) (lf 1026927929504596020) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62126769446953) (lf 9150359765465805717532) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832853203) (lf 1153057307581481030) (lf 14832853203) (lf 14832853203)) (node (lf 1040503) (lf 8191093043734633545754) (lf 1040503) (lf 1040503))) (node (node (lf 120409073885339) (lf 1245296) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622809) (lf 1008898683024703528) (lf 16711622809) (lf 16711622809)) (node (lf 8657838173) (lf 8781388844198808289288) (lf 8657838173) (lf 8657838173)) (node (lf 9445872510601273245884) (lf 9445624768634053771300) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6442975260) (lf 13423345728) (lf 6442975260) (lf 6442975260)) (node (lf 8523341871) (lf 1008911877164236864) (lf 8523341871) (lf 8523341871)) (node (lf 66527500755045) (lf 9445426597056309575692) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440943) (lf 8560181059691454447664) (lf 3440943) (lf 3440943))) (node (node (lf 128104447385737) (lf 109963243618356) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925259) (lf 1112497969007476748) (lf 1925259) (lf 1925259)) (node (lf 139654017663150) (lf 7305604285601620901902) (lf 139654017663150) (lf 139654017663150)) (node (lf 12886040640) (lf 9445804943405474496604) (lf 12886040640) (lf 12886040640))))) (node (node (node (node (lf 1138823) (lf 107214464548916) (lf 1138823) (lf 1138823)) (node (lf 59927477723149) (lf 117661167190102) (lf 59927477723149) (lf 59927477723149)) (node (lf 15034097864) (lf 891811142040076302) (lf 15034097864) (lf 15034097864)) (node (lf 70926084153393) (lf 103363622961166) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 351297264616030214) (lf 136352864755832) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 4094074917) (lf 1135017067730141212) (lf 4094074917) (lf 4094074917)) (node (lf 139103322218709) (lf 6051162634893771505672) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 8560136011600552755226) (lf 8389615675) (lf 8389615675))) (node (node (lf 761885) (lf 117658348077086) (lf 761885) (lf 761885)) (node (lf 68723570860085) (lf 1026930677746794540) (lf 68723570860085) (lf 68723570860085)) (node (lf 477437642305986594) (lf 8191201120230085984264) (lf 477437642305986594) (lf 477437642305986594)) (node (lf 9408965512754617893054) (lf 122057602613296) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229469349) (lf 15302557796) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744829) (lf 136352864600176) (lf 141300197744829) (lf 141300197744829)) (node (lf 1117020816129425608) (lf 7305703363693911605260) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391845) (lf 8560181066288524214332) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1006706695) (lf 1134992877333479452) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763625100) (lf 1117015863091724384) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134155184283858) (lf 12617932860) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023635) (lf 8117414147233648443406) (lf 2023635) (lf 2023635))) (node (node (lf 3489890322) (lf 1117018065000661092) (lf 3489890322) (lf 3489890322)) (node (lf 1515671) (lf 9372080983420424912926) (lf 1515671) (lf 1515671)) (node (lf 4649011904371877330974) (lf 6936615357632695353352) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 70926889361469) (lf 8560289133987883630618) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 990895282651873420) (lf 95669054717996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557187741) (lf 7084387492795500675124) (lf 106115557187741) (lf 106115557187741)) (node (lf 134706081112293) (lf 8707908112678497615880) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889394241) (lf 127556637229126) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 11342766215) (lf 17046683760) (lf 11342766215) (lf 11342766215)) (node (lf 47284235067398) (lf 9298185957018279116896) (lf 47284235067398) (lf 47284235067398)) (node (lf 68727060930605) (lf 8707754992490189996044) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473785) (lf 8781650087062056714310) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2684428294) (lf 1035935127954047016) (lf 2684428294) (lf 2684428294)) (node (lf 8781505959783715618958) (lf 6346436651858344083484) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120967255) (lf 1071955129416925232) (lf 8120967255) (lf 8120967255)) (node (lf 16980582645) (lf 8781641049076476379150) (lf 16980582645) (lf 16980582645))) (node (node (lf 12349284502) (lf 11275534376) (lf 12349284502) (lf 12349284502)) (node (lf 4362543145) (lf 1026930677478359080) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 8559982879317617229832) (lf 1843297) (lf 1843297)) (node (lf 141304224653533) (lf 130852890460196) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 999903581552459918) (lf 11677859886) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139100905906333) (lf 1035937877941076026) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407277777095) (lf 9445372553860781031436) (lf 131407277777095) (lf 131407277777095)) (node (lf 1157564759124410560) (lf 130856782774366) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 89464347826477860678582280) (lf 92369178198056) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127556839325832) (lf 806221308240166920) (lf 127556839325832) (lf 127556839325832)) (node (lf 1957999) (lf 8781650055176219508748) (lf 1957999) (lf 1957999)) (node (lf 10604339230) (lf 8707908152260916215888) (lf 10604339230) (lf 10604339230)))) (node (node (node (lf 122891) (lf 1144021519816441908) (lf 122891) (lf 122891)) (node (lf 97318524526761) (lf 6862999529118679597084) (lf 97318524526761) (lf 97318524526761)) (node (lf 16846151899) (lf 1044949474772582480) (lf 16846151899) (lf 16846151899)) (node (lf 2089207) (lf 103364428267546) (lf 2089207) (lf 2089207))) (node (node (lf 8043492070650799079562) (lf 86871887822876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105016045559963) (lf 9150611973642008690728) (lf 105016045559963) (lf 105016045559963)) (node (lf 8657838173) (lf 108860778528776) (lf 8657838173) (lf 8657838173)) (node (lf 70927023726655) (lf 8781587017975575740452) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 1017911383462019235) (lf 125357211287616) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575583) (lf 9150620994035402981440) (lf 12953575583) (lf 12953575583)) (node (lf 66527500754985) (lf 7674584201973245181964) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473717) (lf 8117504237917893689392) (lf 3473717) (lf 3473717))) (node (node (lf 6789194545579406164104) (lf 1035926880543096884) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449747535) (lf 990890333708189708) (lf 7449747535) (lf 7449747535)) (node (lf 70926084202605) (lf 8559982882616152113166) (lf 70926084202605) (lf 70926084202605)) (node (lf 1736899) (lf 8781713156148537688168) (lf 1736899) (lf 1736899))))) (node (node (node (node (lf 1204363) (lf 123155503997024) (lf 1204363) (lf 1204363)) (node (lf 130304007577765) (lf 138551888117884) (lf 130304007577765) (lf 130304007577765)) (node (lf 15034097864) (lf 12013748250) (lf 15034097864) (lf 15034097864)) (node (lf 111225898279995991999184944) (lf 122055320911886) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 96217938911367) (lf 123159530987616) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460773) (lf 9298167905236374257692) (lf 134702859460773) (lf 134702859460773)) (node (lf 1135030266232520916) (lf 7305541231908302716936) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980599003) (lf 8560181047596826542106) (lf 16980599003) (lf 16980599003))) (node (node (lf 4093878285) (lf 136350046027806) (lf 4093878285) (lf 4093878285)) (node (lf 35738221977645) (lf 1008900882047959084) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504007331) (lf 8707754990291166740488) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841345) (lf 140749300564016) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125906229436549) (lf 123159664394326) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197695665) (lf 123159530307680) (lf 141300197695665) (lf 141300197695665)) (node (lf 1117020815994978472) (lf 8560081960708442816524) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3375473) (lf 8191291226307494019142) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4764852231) (lf 864777999202385950) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122137102) (lf 125354527031396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6376054855) (lf 13960110160) (lf 6376054855) (lf 6376054855)) (node (lf 2056371) (lf 8191246159524894654478) (lf 2056371) (lf 2056371))) (node (node (lf 426012) (lf 1117019164512288870) (lf 426012) (lf 426012)) (node (lf 1466519) (lf 8412490009113151242280) (lf 1466519) (lf 1466519)) (node (lf 123710025195679) (lf 8190993954647226564616) (lf 123710025195679) (lf 123710025195679)) (node (lf 114852675792889672658419804) (lf 8707908122574102265882) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6375596059) (lf 13423181868) (lf 6375596059) (lf 6375596059)) (node (lf 103916399599773) (lf 8265006135112823734324) (lf 103916399599773) (lf 103916399599773)) (node (lf 9003074085041039229092) (lf 5682236762817187397644) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926084087873) (lf 120960238452816) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 11745419399) (lf 711654513232298012) (lf 11745419399) (lf 11745419399)) (node (lf 127008023044231) (lf 9298276029010826690656) (lf 127008023044231) (lf 127008023044231)) (node (lf 558507933760831532) (lf 8191291194421656813580) (lf 558507933760831532) (lf 558507933760831532)) (node (lf 3416479) (lf 8781713137456840015942) (lf 3416479) (lf 3416479)))) (node (node (node (lf 92919001325703) (lf 878300894926897196) (lf 92919001325703) (lf 92919001325703)) (node (lf 35737416622125) (lf 8412471988117571960860) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794139) (lf 936857586157355078) (lf 1794139) (lf 1794139)) (node (lf 16980549861) (lf 9445777878926756741134) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 12483493946) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 1135017068535447592) (lf 12416622761) (lf 12416622761)) (node (lf 6510338141) (lf 90169080578056) (lf 6510338141) (lf 6510338141)) (node (lf 139104664527037) (lf 8191147092427720228900) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6509813789) (lf 123157382692916) (lf 6509813789) (lf 6509813789)) (node (lf 9298023808194401632412) (lf 116561655889984) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407143297191) (lf 6936669403027247153164) (lf 131407143297191) (lf 131407143297191)) (node (lf 1157563659344150720) (lf 140753058660456) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 128104447402149) (lf 1026915283241828396) (lf 128104447402149) (lf 128104447402149)) (node (lf 876623) (lf 1112467182681440268) (lf 876623) (lf 876623)) (node (lf 4132570630350539702318) (lf 9445777877827245113356) (lf 4132570630350539702318) (lf 4132570630350539702318)) (node (lf 11543863340) (lf 9445804936808404729936) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1269899) (lf 1008911878976176192) (lf 1269899) (lf 1269899)) (node (lf 864788446912544936) (lf 9297969746852769595420) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9224371956933029675162) (lf 1112519963803762768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121131113) (lf 129752707727386) (lf 8121131113) (lf 8121131113))) (node (node (lf 1286173) (lf 102265050841116) (lf 1286173) (lf 1286173)) (node (lf 855787295844221082) (lf 6862999537914772619308) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8657838161) (lf 127552476479496) (lf 8657838161) (lf 8657838161)) (node (lf 141304358985967) (lf 8781641061171104284708) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 55528894308389) (lf 138551351017536) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 9298276011418640646208) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642281) (lf 8707601870102859120652) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522871) (lf 8191345257408394657840) (lf 3522871) (lf 3522871))) (node (node (lf 8560118009301034123400) (lf 1144013271600185396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302181903) (lf 999876091076919308) (lf 5302181903) (lf 5302181903)) (node (lf 62129856913489) (lf 90169483231246) (lf 62129856913489) (lf 62129856913489)) (lf 15301959780))))) (node (node (node (node (node (lf 286727) (lf 16644137080) (lf 286727) (lf 286727)) (node (lf 59926672416805) (lf 116561118691392) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192783) (lf 1112516660705427468) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084186217) (lf 8117306060842591354894) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 95118293049477) (lf 1116998270033264704) (lf 95118293049477) (lf 95118293049477)) (node (lf 434227) (lf 8265006121918684200988) (lf 434227) (lf 434227)) (node (lf 68175962783772) (lf 1062977067421630568) (lf 68175962783772) (lf 68175962783772)) (node (lf 141303956185273) (lf 8191147086930162090010) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946378253) (lf 125354795368476) (lf 1946378253) (lf 1946378253)) (node (lf 1548349) (lf 900822191598682156) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942032) (lf 7674638242969750470664) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 140204578824415) (lf 9445777891021384646692) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 125905424130211) (lf 15436677222) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362592305) (lf 1117015866312949856) (lf 4362592305) (lf 4362592305)) (node (lf 136904835915977) (lf 114358605185036) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440961) (lf 8707863098672456384560) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597603) (lf 878296495806578716) (lf 1597603) (lf 1597603)) (node (lf 130304812884133) (lf 14228324464) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134419) (lf 12013830180) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 7674638246268285353998) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 1026943873429831776) (lf 1204243) (lf 1204243)) (node (lf 1098981675319574692) (lf 1144000075715706908) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1826911) (lf 8707493781512778776584) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 8560226083593100328986) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230797) (lf 13423149096) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311901) (lf 1144008871808729132) (lf 68723839311901) (lf 68723839311901)) (node (lf 59930430971941) (lf 8560226073697495678984) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023743041) (lf 127555966140476) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 8412526040113556504708) (lf 139653010145376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231119024) (lf 1135032464651026532) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16846266603) (lf 8117414146134136815628) (lf 16846266603) (lf 16846266603)) (node (lf 3391859) (lf 8191345269503022563398) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10134610055) (lf 1116999920575774750) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221903) (lf 138548666663024) (lf 131403519221903) (lf 131403519221903)) (node (lf 118211661586583) (lf 16577708126) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 8117504219226196017166) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 139651063988336) (lf 10671546515) (lf 10671546515)) (node (lf 2023591) (lf 900822191330246696) (lf 2023591) (lf 2023591)) (node (lf 122610245099679) (lf 84671522357256) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224768237) (lf 103365099356196) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 105014032031887) (lf 11543642156) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472885) (lf 1035937877538422836) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892455) (lf 7305550241306580729868) (lf 1892455) (lf 1892455)) (node (lf 141304358969537) (lf 140751448047696) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 26940786663433) (lf 1008892088639291420) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035271) (lf 1117018059967430756) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639725) (lf 8191345237617185357836) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408255) (lf 8707854109065387671632) (lf 3408255) (lf 3408255)))) (node (node (node (lf 756688309476966532) (lf 1135014320024813612) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 35737416605737) (lf 7084324429206577840156) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376087579) (lf 1062958375723958342) (lf 6376087579) (lf 6376087579)) (node (lf 16443416757) (lf 6493992588950267789338) (lf 16443416757) (lf 16443416757))) (node (node (lf 102815008792731) (lf 15033630816) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 116559507750952) (lf 16711688377) (lf 16711688377)) (node (lf 6510338129) (lf 8117306057544056471560) (lf 6510338129) (lf 6510338129)) (node (lf 9445872513900345000124) (lf 8117459195324550135844) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 52780853346332) (lf 123157785346106) (lf 52780853346332) (lf 52780853346332)) (node (lf 8523358271) (lf 116561118363712) (lf 8523358271) (lf 8523358271)) (node (lf 9076870067985174806694) (lf 8559982881516640485388) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522857) (lf 7674737344151785357360) (lf 3522857) (lf 3522857))) (node (node (lf 128104984289445) (lf 864786796167823406) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925315) (lf 16577036300) (lf 1925315) (lf 1925315)) (node (lf 140203773452463) (lf 84671925010446) (lf 140203773452463) (lf 140203773452463)) (node (lf 13087703092) (lf 9445777921807710224476) (lf 13087703092) (lf 13087703092))))) (node (node (node (node (lf 1204357) (lf 17046790270) (lf 1204357) (lf 1204357)) (node (lf 33538124849165) (lf 1135012669415194688) (lf 33538124849165) (lf 33538124849165)) (node (lf 61579094270030) (lf 1153019920293822476) (lf 61579094270030) (lf 61579094270030)) (node (lf 70926084186161) (lf 8781388847497343172622) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 94568470126730) (lf 1144019867797536832) (lf 94568470126730) (lf 94568470126730)) (node (lf 1466531) (lf 9371810766343270563868) (lf 1466531) (lf 1466531)) (node (lf 123709890977949) (lf 1153057310265835630) (lf 123709890977949) (lf 123709890977949)) (node (lf 1121531563521933496) (lf 9445525683944693301274) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51131384569883) (lf 95668115193886) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311931) (lf 864785693971841068) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668560) (lf 8781442887394336833544) (lf 140752589668560) (lf 140752589668560)) (node (lf 9445881521099734106302) (lf 108863462883376) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99517413531813) (lf 17047289982) (lf 99517413531813) (lf 99517413531813)) (node (lf 8657575985) (lf 1117018065336205412) (lf 8657575985) (lf 8657575985)) (node (lf 136904835899561) (lf 129751768203276) (lf 136904835899561) (lf 136904835899561)) (node (lf 3539287) (lf 8781713125362212110384) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11074117765) (lf 116558702665756) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877965025444) (lf 117657945636950) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14765695186) (lf 1062947929356861476) (lf 14765695186) (lf 14765695186)) (node (lf 2007219) (lf 8707655914397899292686) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 1135030264486920288) (lf 14161207443) (lf 14161207443)) (node (lf 1515699) (lf 8265006123018195828766) (lf 1515699) (lf 1515699)) (node (lf 69825364451359) (lf 6051171642093026263048) (lf 69825364451359) (lf 69825364451359)) (node (lf 68727732019261) (lf 8191345245313766752282) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 120956816408716) (lf 126455112319016) (lf 120956816408716) (lf 120956816408716)) (node (lf 68723570745373) (lf 1026930677881012270) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307766132963) (lf 8707854069482969071624) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889590849) (lf 114362497499206) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 6912598055) (lf 15435956326) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 1035945569556414550) (lf 1859779) (lf 1859779)) (node (lf 1941613) (lf 8117459182130410602508) (lf 1941613) (lf 1941613)) (node (lf 3408249) (lf 9445723866517553774662) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13356032135) (lf 878300894658461736) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176731410598) (lf 1144052854018785404) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1108003719927611542) (lf 15839158380) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566565) (lf 8191345238716696985614) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429642887) (lf 1144052853146370172) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 864783494948585512) (lf 4362543157) (lf 4362543157)) (node (lf 1144037465621479582) (lf 7674539163777948139528) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 139105067049149) (lf 122056797306916) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 855771350710796430) (lf 105564793733166) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103915996946589) (lf 1135006070466281524) (lf 103915996946589) (lf 103915996946589)) (node (lf 108203214782563847118798886) (lf 8559928838321111941132) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224555201) (lf 130856648556636) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 57727649128457) (lf 116559508078632) (lf 57727649128457) (lf 57727649128457)) (node (lf 127557309112518) (lf 1135043453861691504) (lf 127557309112518) (lf 127557309112518)) (node (lf 138554371817644) (lf 9445723834631716569100) (lf 138554371817644) (lf 138554371817644)) (node (lf 1597592) (lf 8707863116264642429008) (lf 1597592) (lf 1597592)))) (node (node (node (lf 900812294652502150) (lf 1035935128759353396) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 504430099387744296) (lf 7084333436405832597532) (lf 504430099387744296) (lf 504430099387744296)) (node (lf 16846135515) (lf 990906273405468723) (lf 16846135515) (lf 16846135515)) (node (lf 974951) (lf 8707601877799440515098) (lf 974951) (lf 974951))) (node (node (lf 102815008776339) (lf 16644243576) (lf 102815008776339) (lf 102815008776339)) (node (lf 9150449853405299277976) (lf 9150593959243499175976) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 794717) (lf 9445471630853560107016) (lf 794717) (lf 794717)) (node (lf 2089087) (lf 8117504231320823922724) (lf 2089087) (lf 2089087))) (node (node (lf 11208532131) (lf 14228652096) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 9150593972437638709312) (lf 8523341855) (lf 8523341855)) (node (lf 57731273498665) (lf 90169349013516) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457327) (lf 8707755012281399296048) (lf 3457327) (lf 3457327))) (node (node (lf 128105521225897) (lf 116560313385012) (lf 128105521225897) (lf 128105521225897)) (node (lf 128657491771530) (lf 936825693676134412) (lf 128657491771530) (lf 128657491771530)) (node (lf 139654017630382) (lf 7674539167076483022862) (lf 139654017630382) (lf 139654017630382)) (node (lf 13087801408) (lf 8707908159957497610334) (lf 13087801408) (lf 13087801408))))) (node (node (node (node (lf 1204359) (lf 105563317952576) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307602444) (lf 123158725328992) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15034097864) (lf 990890333842407438) (lf 15034097864) (lf 15034097864)) (node (lf 62129454063665) (lf 108861181181966) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 351306060709052422) (lf 139651400097918) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 7852171301) (lf 1008922875233304604) (lf 7852171301) (lf 7852171301)) (node (lf 123709890928797) (lf 76974940848136) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523833403) (lf 8781496940485470027802) (lf 8523833403) (lf 8523833403))) (node (node (lf 4093878285) (lf 123155906297886) (lf 4093878285) (lf 4093878285)) (node (lf 33539064438813) (lf 1035937877001551916) (lf 33539064438813) (lf 33539064438813)) (node (lf 15504023779) (lf 8560136001704948105224) (lf 15504023779) (lf 15504023779)) (node (lf 2105473) (lf 127555160834096) (lf 2105473) (lf 2105473))) (node (node (lf 125905424130181) (lf 15436775526) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197744817) (lf 139651399532656) (lf 141300197744817) (lf 141300197744817)) (node (lf 1117020816129425576) (lf 7674638245168773726220) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3457381) (lf 8560280145480326545468) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1543577607) (lf 1135014318951071772) (lf 1543577607) (lf 1543577607)) (node (lf 8707709976289488437388) (lf 1135030261601239136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16376365269) (lf 13289021510) (lf 16376365269) (lf 16376365269)) (node (lf 2023603) (lf 8560136005003482988558) (lf 2023603) (lf 2023603))) (node (node (lf 229394) (lf 1135032463510175844) (lf 229394) (lf 229394)) (node (lf 2023609) (lf 7084324435803647606824) (lf 2023609) (lf 2023609)) (node (lf 4649011904371608895518) (lf 7305550239107557474312) (lf 4649011904371608895518) (lf 4649011904371608895518)) (node (lf 68727329366109) (lf 8707863086577828479002) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120958896808076) (lf 98967589650476) (lf 120958896808076) (lf 120958896808076)) (node (lf 139101174472891) (lf 900822192135553076) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307766132901) (lf 9445777875628221857800) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926621089889) (lf 129755660517446) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 15503532199) (lf 138555109113976) (lf 15503532199) (lf 15503532199)) (node (lf 56080328089606) (lf 1117015860944175200) (lf 56080328089606) (lf 56080328089606)) (node (lf 68726792429613) (lf 8781541968785162420236) (lf 68726792429613) (lf 68726792429613)) (node (lf 3539321) (lf 9445732873716808532038) (lf 3539321) (lf 3539321)))) (node (node (node (lf 73734) (lf 107213658914856) (lf 73734) (lf 73734)) (node (lf 1071961176664227982) (lf 6420223628153316507676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 786518) (lf 1153019922709741616) (lf 786518) (lf 786518)) (node (lf 16712114405) (lf 8560289127390813863950) (lf 16712114405) (lf 16712114405))) (node (node (lf 101165338640520) (lf 11543969836) (lf 101165338640520) (lf 101165338640520)) (node (lf 8120705081) (lf 1035937876733116456) (lf 8120705081) (lf 8120705081)) (node (lf 6510338141) (lf 8707556831907562078216) (lf 6510338141) (lf 6510338141)) (node (lf 141304224653501) (lf 6936768495413189017636) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 999903581552427150) (lf 102266661453876) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 7084401006900703232156) (lf 1135017069743407162) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407277777063) (lf 6051225687487578062860) (lf 131407277777063) (lf 131407277777063)) (node (lf 9482770506747171569856) (lf 140752387571806) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 89464347826477860678565896) (lf 810742501127651372) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1044949476249747592) (lf 12013600776) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826572574823) (lf 9445732841830971326476) (lf 69826572574823) (lf 69826572574823)) (node (lf 13087522846) (lf 9445777915210640457808) (lf 13087522846) (lf 13087522846)))) (node (node (node (lf 221195) (lf 878307492936286266) (lf 221195) (lf 221195)) (node (lf 106114751783085) (lf 7084360458003596869660) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967070875) (lf 1112516665268830288) (lf 14967070875) (lf 14967070875)) (node (lf 2023655) (lf 108861986488346) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539944263818) (lf 92369446043676) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 138001528627387) (lf 1035920280788975656) (lf 138001528627387) (lf 138001528627387)) (node (lf 8657838161) (lf 114358336749576) (lf 8657838161) (lf 8657838161)) (node (lf 115457138711704186634747966) (lf 9445669804630327558180) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1351717) (lf 126456722931776) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 1116998268758130752) (lf 17114341567) (lf 17114341567)) (node (lf 66528037642341) (lf 8117306059743079727116) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522869) (lf 8560226095687728234544) (lf 3522869) (lf 3522869))) (node (node (lf 8560118009301034123428) (lf 98966247964724) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436465167) (lf 1112510063635562508) (lf 5436465167) (lf 5436465167)) (node (lf 62129856946257) (lf 8707556835206096961550) (lf 62129856946257) (lf 62129856946257)) (node (lf 14362894422) (lf 9445795942803289505896) (lf 14362894422) (lf 14362894422))))) (node (node (node (node (lf 1335435) (lf 125357413040228) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 117661972496470) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430150867) (lf 936847139119169562) (lf 14430150867) (lf 14430150867)) (node (lf 111225898279995991730552880) (lf 127552879132686) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 86871016292486) (lf 125358554243172) (lf 86871016292486) (lf 86871016292486)) (node (lf 846777897163571364) (lf 9371954881531346681884) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1008927827197329564) (lf 7674476113383164837896) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980598971) (lf 8707755000186771390490) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241361933) (lf 139648580960286) (lf 6241361933) (lf 6241361933)) (node (lf 35738221977629) (lf 9150593961442522431532) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772442787) (lf 8781541966586139164680) (lf 15772442787) (lf 15772442787)) (node (lf 70927023808625) (lf 108864268189756) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 6641602578041397330052) (lf 139652339056726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 869299194305118384) (lf 1117015867118256224) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925227) (lf 8707655913298387664908) (lf 1925227) (lf 1925227)) (node (lf 3441009) (lf 8560226107782356140102) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9597689991) (lf 109961767116830) (lf 9597689991) (lf 9597689991)) (node (lf 97318524477583) (lf 1117018062114979940) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839052823) (lf 13959618640) (lf 5839052823) (lf 5839052823)) (node (lf 1859795) (lf 8560181040999756775438) (lf 1859795) (lf 1859795))) (node (node (lf 10268893331) (lf 1144040762276560998) (lf 10268893331) (lf 10268893331)) (node (lf 1564839) (lf 774711502401011752) (lf 1564839) (lf 1564839)) (node (lf 140202833862871) (lf 8559928836122088685576) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792889672658419772) (lf 9445777885523826507802) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4228112399) (lf 14228488236) (lf 4228112399) (lf 4228112399)) (node (lf 139100906021037) (lf 8412580087702768582708) (lf 139100906021037) (lf 139100906021037)) (node (lf 1062977070778040484) (lf 6051171644292049518604) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141304359002361) (lf 122059750096976) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15503581351) (lf 783712107270357020) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575462789314) (lf 9372063005305799114848) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 558506284292014124) (lf 8560226075896518934540) (lf 558506284292014124) (lf 558506284292014124)) (node (lf 3441021) (lf 9445795924111591833670) (lf 3441021) (lf 3441021)))) (node (node (node (lf 110511187370119) (lf 878304193461829676) (lf 110511187370119) (lf 110511187370119)) (node (lf 62125695688749) (lf 756690506821730332) (lf 62125695688749) (lf 62125695688749)) (node (lf 6376104027) (lf 1112503470458011718) (lf 6376104027) (lf 6376104027)) (node (lf 16980549845) (lf 8781713106670514438158) (lf 16980549845) (lf 16980549845))) (node (node (lf 32437673631771) (lf 12886147136) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622745) (lf 1144024267790204968) (lf 12416622745) (lf 12416622745)) (node (lf 6510338129) (lf 6493992579054663139336) (lf 6510338129) (lf 6510338129)) (node (lf 139104664395965) (lf 8707655926492527198244) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6510092319) (lf 12080513076) (lf 6510092319) (lf 6510092319)) (node (lf 9298010295745849426076) (lf 1008916280579457088) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076870068535266394310) (lf 7305604284502109274124) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3547567) (lf 130857722298476) (lf 3547567) (lf 3547567))) (node (node (lf 128104984289447) (lf 94568201453612) (lf 128104984289447) (lf 128104984289447)) (node (lf 647179) (lf 806229005090111500) (lf 647179) (lf 647179)) (node (lf 4649083970763082022958) (lf 8781713105571002810380) (lf 4649083970763082022958) (lf 4649083970763082022958)) (node (lf 13087637548) (lf 8560289170271767347292) (lf 13087637548) (lf 13087637548)))) (node (node (node (lf 1155085) (lf 1026927930309902400) (lf 1155085) (lf 1155085)) (node (lf 97318457409704) (lf 7084387479601361141788) (lf 97318457409704) (lf 97318457409704)) (node (lf 1810525) (lf 1044956071842349148) (lf 1810525) (lf 1810525)) (node (lf 8658034793) (lf 130852219371546) (lf 8658034793) (lf 8658034793))) (node (node (lf 237595) (lf 105563585773596) (lf 237595) (lf 237595)) (node (lf 1126004373065261234) (lf 7084360466799689891884) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025212113) (lf 129751499767816) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358985951) (lf 9445723847825856102436) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 55528894341157) (lf 139650862661696) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 123159531028576) (lf 12819226783) (lf 12819226783)) (node (lf 504460889471877160) (lf 9445471633052583362572) (lf 504460889471877160) (lf 504460889471877160)) (node (lf 3359035) (lf 8560280138883256778800) (lf 3359035) (lf 3359035))) (node (node (lf 8560118009301034107016) (lf 109963646271546) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7449862223) (lf 1112511163147206668) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913457) (lf 6493992582353198022670) (lf 62129856913457) (lf 62129856913457)) (lf 15302418532))))) (node (node (node (node (node (lf 286739) (lf 16644595832) (lf 286739) (lf 286739)) (node (lf 33538393350157) (lf 1008911879848591424) (lf 33538393350157) (lf 33538393350157)) (node (lf 61579094270030) (lf 1062947927746248716) (lf 61579094270030) (lf 61579094270030)) (node (lf 62129722695761) (lf 8191093037137563779086) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 774704907278172292) (lf 1116999922857476160) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 483379) (lf 864776897878818844) (lf 483379) (lf 483379)) (node (lf 68176164134940) (lf 1112519965414375528) (lf 68176164134940) (lf 68176164134940)) (node (lf 1153058410315284712) (lf 8560081968405024210970) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 4093878299) (lf 10469900316) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026805) (lf 9297996777246626889772) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709958095056) (lf 8117360100739585015816) (lf 123709958095056) (lf 123709958095056)) (node (lf 140204578824383) (lf 9445795905419894161444) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 99517413499043) (lf 1638512) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362575921) (lf 1135030264822464608) (lf 4362575921) (lf 4362575921)) (node (lf 136904835915945) (lf 120955675049996) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522881) (lf 8781650074967428808752) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 878304192388087836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 136353670168696) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 936847139790258212) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 8117360104038119899150) (lf 2056437) (lf 2056437))) (node (node (lf 188435) (lf 123154631360608) (lf 188435) (lf 188435)) (node (lf 466983) (lf 9298275991627431346204) (lf 466983) (lf 466983)) (node (lf 69825498701911) (lf 8781280757807751200776) (lf 69825498701911) (lf 69825498701911)) (node (lf 16846119099) (lf 8707800036183045177370) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730843) (lf 14228455464) (lf 121508719730843) (lf 121508719730843)) (node (lf 33538661785629) (lf 9372062976718496792620) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047258149) (lf 8707800026287440527368) (lf 7047258149) (lf 7047258149)) (node (lf 70927023611969) (lf 129754989428796) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8412526040113757855876) (lf 15301738596) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1153027620096901296) (lf 138552693194864) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040943843) (lf 8560136003903971360780) (lf 16040943843) (lf 16040943843)) (node (lf 3506547) (lf 8560280150977884684358) (lf 3506547) (lf 3506547)))) (node (node (node (lf 11208351879) (lf 1134993976845107230) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 139648178307184) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976533143) (lf 15570108467) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 8191291195521168441358) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642899) (lf 1135043454868357240) (lf 14429642899) (lf 14429642899)) (node (lf 2023575) (lf 900825489865179176) (lf 2023575) (lf 2023575)) (node (lf 140202699579551) (lf 6493947543058389352456) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768221) (lf 108862657576996) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122606218076303) (lf 136350985551916) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557073053) (lf 1135017069340753972) (lf 106115557073053) (lf 106115557073053)) (node (lf 61029942616135) (lf 7674485122781442850828) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358772929) (lf 122060555403356) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 26940786647049) (lf 774706007527227422) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 1135032458745348196) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127590573) (lf 8560280119092047478796) (lf 139104127590573) (lf 139104127590573)) (node (lf 3441023) (lf 8781641085360360095824) (lf 3441023) (lf 3441023)))) (node (node (node (lf 900803497552822404) (lf 878304193998700596) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 62125695672361) (lf 8486276978811053899804) (lf 62125695672361) (lf 62125695672361)) (node (lf 104576584825608357357961242) (lf 1112519963132674118) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298276040562678857908) (lf 6936714446720102334490) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120407194837147) (lf 15302066276) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416524441) (lf 1117009267095699496) (lf 12416524441) (lf 12416524441)) (node (lf 8657838175) (lf 8191093033839028895752) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513899808129212) (lf 8191246171619522560036) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 52780853346332) (lf 12483166266) (lf 52780853346332) (lf 52780853346332)) (node (lf 4228341791) (lf 1135023667215827008) (lf 4228341791) (lf 4228341791)) (node (lf 1908841) (lf 8707556834106585333772) (lf 1908841) (lf 1908841)) (node (lf 3522861) (lf 8117459201921619902512) (lf 3522861) (lf 3522861))) (node (node (lf 101716168319113) (lf 116559910731822) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925339) (lf 1112492471449255948) (lf 1925339) (lf 1925339)) (node (lf 139654017663206) (lf 6493947546356924235790) (lf 139654017663206) (lf 139654017663206)) (node (lf 12483387450) (lf 8781713149551467921500) (lf 12483387450) (lf 12483387450))))) (node (node (node (node (lf 1335429) (lf 17047249022) (lf 1335429) (lf 1335429)) (node (lf 59927477723173) (lf 1144019868669952064) (lf 59927477723173) (lf 59927477723173)) (node (lf 61579094270030) (lf 806229005224329230) (lf 61579094270030) (lf 61579094270030)) (node (lf 62129722499121) (lf 9445471634152094990350) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 774704907278172292) (lf 126457260105830) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466515) (lf 1026930676673052700) (lf 1466515) (lf 1466515)) (node (lf 139103053766869) (lf 5239505895649074839560) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315186360) (lf 7305757414586021543962) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 237581) (lf 105563719991326) (lf 237581) (lf 237581)) (node (lf 33539064504365) (lf 9298023798844391161900) (lf 33539064504365) (lf 33539064504365)) (node (lf 140752589652176) (lf 7305757404690416893960) (lf 140752589652176) (lf 140752589652176)) (node (lf 9445881521099733975230) (lf 114361021104176) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 95119098552453) (lf 14363033686) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228421268288241712) (lf 126457259884646) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 128108474212521) (lf 130851279847436) (lf 128108474212521) (lf 128108474212521)) (node (lf 3490139) (lf 8117459208518689669180) (lf 3490139) (lf 3490139)))) (node (node (node (lf 90169349832837) (lf 107212853608476) (lf 90169349832837) (lf 90169349832837)) (node (lf 1062946280693858444) (lf 1026943870544150624) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134155184283858) (lf 12013928496) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056439) (lf 8781442890692871716878) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 1035953271707844708) (lf 14161240211) (lf 14161240211)) (node (lf 1564857) (lf 1026937273877037086) (lf 1564857) (lf 1564857)) (node (lf 69825364418591) (lf 78074452492296) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889492573) (lf 8560280126788628873242) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 120958896808090) (lf 11275206696) (lf 120958896808090) (lf 120958896808090)) (node (lf 106115557187765) (lf 109962840637486) (lf 106115557187765) (lf 106115557187765)) (node (lf 128108474425509) (lf 8781641045777941495816) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889525345) (lf 120959567364166) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 11342766243) (lf 16643981424) (lf 11342766243) (lf 11342766243)) (node (lf 1630279) (lf 9150621006130030886998) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 8191246158425383026700) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424633) (lf 8560289158177139441734) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7305658333200028598407) (lf 109962438205480) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071953480082833550) (lf 954849992890368028) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1108007568553853078) (lf 16577822828) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566517) (lf 8560280120191559106574) (lf 8389566517) (lf 8389566517))) (node (node (lf 101165338640520) (lf 10470227996) (lf 101165338640520) (lf 101165338640520)) (node (lf 3825639465) (lf 116561655693352) (lf 3825639465) (lf 3825639465)) (node (lf 1144037465621446814) (lf 8117261021547782684680) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224719085) (lf 127554355527716) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999886538786652302) (lf 14228504622) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100905971885) (lf 864793390553235514) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407277777123) (lf 8707502790911056789516) (lf 131407277777123) (lf 131407277777123)) (node (lf 141303956119745) (lf 127558247841886) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 89464347790445215167578120) (lf 1026913084218572840) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 114362699792520) (lf 1144050653250650224) (lf 114362699792520) (lf 114362699792520)) (node (lf 1135037413930598572) (lf 8560289126291302236172) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 10470121500) (lf 8781650092559614853200) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 900812294652502148) (lf 107214464221236) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 504438345926295596) (lf 954858788983521308) (lf 504438345926295596) (lf 504438345926295596)) (node (lf 14832853147) (lf 990906275217506384) (lf 14832853147) (lf 14832853147)) (node (lf 974935) (lf 9445471640749164757018) (lf 974935) (lf 974935))) (node (node (lf 120407194820755) (lf 16912679036) (lf 120407194820755) (lf 120407194820755)) (node (lf 11585104751533025091634) (lf 8486529186987256873000) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 70925010313297) (lf 96766150443016) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023825007) (lf 8191291207615796346916) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 15235063971) (lf 117660629778496) (lf 15235063971) (lf 15235063971)) (node (lf 12953575611) (lf 9298167925027583557696) (lf 12953575611) (lf 12953575611)) (node (lf 66528037642343) (lf 6493992581253686394892) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391797) (lf 8781541988576371720240) (lf 3391797) (lf 3391797))) (node (node (lf 128104984289417) (lf 1008905282778824756) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465223) (lf 936847138179645452) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712696983726) (lf 8117261024846317568014) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 1638539) (lf 8781713150650979549278) (lf 1638539) (lf 1638539))))) (node (node (node (node (lf 1335431) (lf 107215269855296) (lf 1335431) (lf 1335431)) (node (lf 103915728511141) (lf 125357748584548) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712328) (lf 1153057303823384590) (lf 1712328) (lf 1712328)) (node (lf 70926083956785) (lf 114358739402766) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 351306061715726346) (lf 117661972848726) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 93091568025198314593337380) (lf 1008892085954936860) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103322218653) (lf 6493884492663606050824) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114833147) (lf 7674737332057157451802) (lf 17114833147) (lf 17114833147))) (node (node (lf 6241361933) (lf 125354929586206) (lf 6241361933) (lf 6241361933)) (node (lf 68723570860077) (lf 109962706419756) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772459235) (lf 8781496930589865377800) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841401) (lf 129754184122416) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 99517413499013) (lf 1736816) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557171377) (lf 1026943874570682464) (lf 106115557171377) (lf 106115557171377)) (node (lf 1049465172316979368) (lf 8117360102938608271372) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3408231) (lf 8781641074365243818044) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2617319431) (lf 878294296917508126) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 1144037460855996512) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 16577511494) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 8781496933888400261134) (lf 2056419) (lf 2056419))) (node (node (lf 426002) (lf 1144039662764933220) (lf 426002) (lf 426002)) (node (lf 1564851) (lf 900814494748737576) (lf 1564851) (lf 1564851)) (node (lf 123710025195735) (lf 7674485120582419595272) (lf 123710025195735) (lf 123710025195735)) (node (lf 68727329366077) (lf 8781650062872800903194) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1302559) (lf 102266124582956) (lf 1302559) (lf 1302559)) (node (lf 103916399665325) (lf 837768494254080052) (lf 103916399665325) (lf 103916399665325)) (node (lf 134706081079461) (lf 8781713103371979554824) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926621089857) (lf 130855172161606) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 11745419427) (lf 139654620758136) (lf 11745419427) (lf 11745419427)) (node (lf 127008023060679) (lf 1135030259722092640) (lf 127008023060679) (lf 127008023060679)) (node (lf 558507933760831588) (lf 9445624755439914237964) (lf 558507933760831588) (lf 558507933760831588)) (node (lf 3375485) (lf 8707908146763358076998) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2684428294) (lf 1116999921246863400) (lf 2684428294) (lf 2684428294)) (node (lf 1450033) (lf 7084306414808068325404) (lf 1450033) (lf 1450033)) (node (lf 983126) (lf 990895284127760444) (lf 983126) (lf 983126)) (node (lf 16712114389) (lf 8707863079980758712334) (lf 16712114389) (lf 16712114389))) (node (node (lf 101165338640520) (lf 11678187566) (lf 101165338640520) (lf 101165338640520)) (node (lf 8120639529) (lf 109962437984296) (lf 8120639529) (lf 8120639529)) (node (lf 53332690051153) (lf 8781343808202534502408) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224522429) (lf 7674638258362913259556) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8191210140077751713934) (lf 105565196386356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401697964) (lf 1026922977138868282) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108608413863) (lf 84671790792716) (lf 128108608413863) (lf 128108608413863)) (node (lf 1157564759124213952) (lf 129757942218856) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 97318121824421) (lf 116559776514092) (lf 97318121824421) (lf 97318121824421)) (node (lf 127557309112456) (lf 936847137911209992) (lf 127557309112456) (lf 127557309112456)) (node (lf 62129856897071) (lf 8707908114877520871436) (lf 62129856897071) (lf 62129856897071)) (node (lf 11275427880) (lf 8781713142954398154832) (lf 11275427880) (lf 11275427880)))) (node (node (node (lf 1155211) (lf 1144021520219095098) (lf 1155211) (lf 1155211)) (node (lf 106114751783081) (lf 900818891990007836) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698569883) (lf 1062963873282097232) (lf 14698569883) (lf 14698569883)) (node (lf 2023639) (lf 114359544709146) (lf 2023639) (lf 2023639))) (node (node (lf 8043618171440365453450) (lf 95667980976156) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393243) (lf 9150620980841263448104) (lf 138001394393243) (lf 138001394393243)) (node (lf 794705) (lf 120955406614536) (lf 794705) (lf 794705)) (node (lf 115457138711704186634616894) (lf 8191345250811324891172) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 29140078370853) (lf 12885819456) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 1135012667536048192) (lf 12819325103) (lf 12819325103)) (node (lf 62129454227497) (lf 8191093036038052151308) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408183) (lf 8707800048277673082928) (lf 3408183) (lf 3408183))) (node (node (lf 8560081976655523119240) (lf 1116991673835913268) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6375989319) (lf 999876089398845452) (lf 6375989319) (lf 6375989319)) (node (lf 62129856946225) (lf 8781343811501069385742) (lf 62129856946225) (lf 62129856946225)) (node (lf 15033524320) (lf 9445804950002544263272) (lf 15033524320) (lf 15033524320))))) (node (node (node (node (lf 1597579) (lf 126456924668006) (lf 1597579) (lf 1597579)) (node (lf 130304812916909) (lf 123159530635360) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698586323) (lf 990890334647713818) (lf 14698586323) (lf 14698586323)) (node (lf 111225898279994892218925104) (lf 129751902421006) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 95667109314694) (lf 14228217968) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857885867424759972) (lf 1026906484464451612) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1135030266232520860) (lf 8117197971152999383048) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17114816747) (lf 9445624763136495632410) (lf 17114816747) (lf 17114816747))) (node (node (lf 6241624093) (lf 94569274638376) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311925) (lf 9371954890327439704108) (lf 68723839311925) (lf 68723839311925)) (node (lf 8634112179769926238370) (lf 9445624753240890982408) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023808609) (lf 114361826410556) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8412526040113757855906) (lf 15033303136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445602264933595545776) (lf 1035953272848695396) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449976939) (lf 8781442889593360089100) (lf 7449976939) (lf 7449976939)) (node (lf 3457393) (lf 8707800060372300988486) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10134560903) (lf 1008893187278503966) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221927) (lf 126454038659174) (lf 131403519221927) (lf 131403519221927)) (node (lf 103367511432038389123694614) (lf 16577593424) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859763) (lf 8707754993589701623822) (lf 1859763) (lf 1859763))) (node (node (lf 10671562903) (lf 136348770959472) (lf 10671562903) (lf 10671562903)) (node (lf 1564823) (lf 900815594260381736) (lf 1564823) (lf 1564823)) (node (lf 123710025162911) (lf 8707502788712033533960) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792889672658288700) (lf 8781713113267584204826) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6375596047) (lf 123156845821996) (lf 6375596047) (lf 6375596047)) (node (lf 139100906021021) (lf 864790092018352180) (lf 139100906021021) (lf 139100906021021)) (node (lf 1099005867797004452) (lf 78074720927756) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141304359002337) (lf 127557308317776) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15503515783) (lf 810733705034629148) (lf 15503515783) (lf 15503515783)) (node (lf 963880284776317062) (lf 9372081019704308629600) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 558507933760782380) (lf 8707800028486463782924) (lf 558507933760782380) (lf 558507933760782380)) (node (lf 3539325) (lf 9445804931310846591046) (lf 3539325) (lf 3539325)))) (node (node (node (lf 92919001325701) (lf 1008900883859898412) (lf 92919001325701) (lf 92919001325701)) (node (lf 35737416622121) (lf 9150341751067296202780) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241869907) (lf 1112510067527876678) (lf 6241869907) (lf 6241869907)) (node (lf 16980549813) (lf 9445795893325266255886) (lf 16980549813) (lf 16980549813))) (node (node (lf 3320549056651515281418) (lf 1638552) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 16711622837) (lf 963886879764824104) (lf 16711622837) (lf 16711622837)) (node (lf 8657838175) (lf 6936714436824497684488) (lf 8657838175) (lf 8657838175)) (node (lf 139104127525053) (lf 7305757420083579682852) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6510092317) (lf 138550545711156) (lf 6510092317) (lf 6510092317)) (node (lf 9298023808193998979228) (lf 109964048597056) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9076870068535266394278) (lf 7674539165976971395084) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408169) (lf 140753327095916) (lf 3408169) (lf 3408169))) (node (node (lf 128104447402121) (lf 1116987275789402156) (lf 128104447402121) (lf 128104447402121)) (node (lf 876635) (lf 1112473779751305228) (lf 876635) (lf 876635)) (node (lf 140203773485287) (lf 9445795892225754628108) (lf 140203773485287) (lf 140203773485287)) (node (lf 11678081070) (lf 9445732885811436437596) (lf 11678081070) (lf 11678081070)))) (node (node (node (lf 1879154698) (lf 1035935129564659776) (lf 1879154698) (lf 1879154698)) (node (lf 105564995961004) (lf 900822190524940316) (lf 105564995961004) (lf 105564995961004)) (node (lf 68176164135002) (lf 1112518865231642718) (lf 68176164135002) (lf 68176164135002)) (node (lf 113643749955258445950943288) (lf 7305703371390492999706) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1946378253) (lf 13423050780) (lf 1946378253) (lf 1946378253)) (node (lf 9224227824150620029082) (lf 900818893063749676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490653) (lf 130851011411976) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358887647) (lf 8560289139485441769508) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 450384154677518370) (lf 1736904) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 17114325167) (lf 14228717680) (lf 17114325167) (lf 17114325167)) (node (lf 540493534982864936) (lf 96766418878476) (lf 540493534982864936) (lf 540493534982864936)) (node (lf 3391803) (lf 8707854091473201627184) (lf 3391803) (lf 3391803))) (node (node (lf 1417261) (lf 102264782848058) (lf 1417261) (lf 1417261)) (node (lf 6375989263) (lf 1044912086343639052) (lf 6375989263) (lf 6375989263)) (node (lf 70926084202577) (lf 6936714440123032567822) (lf 70926084202577) (lf 70926084202577)) (lf 15436636262))))) (node (node (node (node (node (lf 1106053) (lf 16912572540) (lf 1106053) (lf 1106053)) (node (lf 59927477755949) (lf 1026926278358106176) (lf 59927477755949) (lf 59927477755949)) (node (lf 6443114574) (lf 1112518859728715788) (lf 6443114574) (lf 6443114574)) (node (lf 62129722695729) (lf 8560027918612425900046) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 85771370446980) (lf 1135012668542779456) (lf 85771370446980) (lf 85771370446980)) (node (lf 1482931) (lf 9150449837458353291292) (lf 1482931) (lf 1482931)) (node (lf 123709890978005) (lf 1153057309863182440) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445854497302812360888) (lf 8707655920994969059354) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6241361947) (lf 92369580261406) (lf 6241361947) (lf 6241361947)) (node (lf 35738222026797) (lf 900825490133614636) (lf 35738222026797) (lf 35738222026797)) (node (lf 140752589668572) (lf 8191147077034557440008) (lf 140752589668572) (lf 140752589668572)) (node (lf 140203773386943) (lf 9445804912619148918820) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125905692565667) (lf 16644636792) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862567473) (lf 1144037464077221984) (lf 70922862567473) (lf 70922862567473)) (node (lf 128108608430249) (lf 122055186694156) (lf 128108608430249) (lf 128108608430249)) (node (lf 3547567) (lf 8707908134668730171440) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 864776899690758172) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884109) (lf 138552693424252) (lf 130304812884109) (lf 130304812884109)) (node (lf 8043744303020015894674) (lf 1112503468176310308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007267) (lf 8191147080333092323342) (lf 2007267) (lf 2007267))) (node (node (lf 221203) (lf 123158389456992) (lf 221203) (lf 221203)) (node (lf 516135) (lf 9371720695450234617886) (lf 516135) (lf 516135)) (node (lf 53332690001951) (lf 9445363544462503018504) (lf 53332690001951) (lf 53332690001951)) (node (lf 9372081034554964132026) (lf 8781587012478017601562) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121508719730829) (lf 123156577386536) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810925) (lf 900825490267832366) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315693605) (lf 8191345235418162102280) (lf 7315693605) (lf 7315693605)) (node (lf 70926889590897) (lf 130854501072956) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 3154452519) (lf 136354743648356) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 139652204839024) (lf 1630403) (lf 1630403)) (node (lf 16846282987) (lf 8781496932788888633356) (lf 16846282987) (lf 16846282987)) (node (lf 3539315) (lf 8707854103567829532742) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13355835527) (lf 1144001176099864606) (lf 13355835527) (lf 13355835527)) (node (lf 131404458745999) (lf 1135043455740772472) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568553951430) (lf 15570722920) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131109) (lf 8560226076996030562318) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671546503) (lf 1135043458626453624) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361316282518) (lf 8265006128515753967656) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144037465621479638) (lf 6936669400828223897608) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 139105067180253) (lf 114360215797796) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606218043535) (lf 138550008840236) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472877) (lf 1008922876843917364) (lf 139101174472877) (lf 139101174472877)) (node (lf 61029808365639) (lf 8117206980551277395980) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304224751841) (lf 127558113624156) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 57727649128485) (lf 810734804546256926) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 1117019159479058534) (lf 128106595147913) (lf 128106595147913)) (node (lf 138554371817700) (lf 8707854071681992327180) (lf 138554371817700) (lf 138554371817700)) (node (lf 3473791) (lf 9445723872015111913552) (lf 3473791) (lf 3473791)))) (node (node (node (lf 900812293645844612) (lf 878307492533633076) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62126769446957) (lf 774704905331245084) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967087323) (lf 1153030368271532102) (lf 14967087323) (lf 14967087323)) (node (lf 991351) (lf 7674584209669826576410) (lf 991351) (lf 991351))) (node (node (lf 102814874558611) (lf 15436284006) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622825) (lf 8486466136592473571368) (lf 16711622825) (lf 16711622825)) (node (lf 6510321745) (lf 8707601867903835865096) (lf 6510321745) (lf 6510321745)) (node (lf 9335178535360133824700) (lf 8560181053094384680996) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6442975262) (lf 138550948364346) (lf 6442975262) (lf 6442975262)) (node (lf 8523341883) (lf 1144030866470584384) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243941) (lf 8781343810401557757964) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359023) (lf 8191246178216592326704) (lf 3359023) (lf 3359023))) (node (node (lf 128105521160357) (lf 1008901984243941422) (lf 128105521160357) (lf 128105521160357)) (node (lf 1794187) (lf 891811141905858572) (lf 1794187) (lf 1794187)) (node (lf 131407344877742) (lf 6936669404126758780942) (lf 131407344877742) (lf 131407344877742)) (node (lf 13087752250) (lf 9445795936206219739228) (lf 13087752250) (lf 13087752250))))) (node (node (node (node (lf 1597573) (lf 86871620280350) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 14228717720) (lf 59926403915789) (lf 59926403915789)) (node (lf 7516979281) (lf 12013649934) (lf 7516979281) (lf 7516979281)) (node (lf 70926084153425) (lf 96766553096206) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1171471) (lf 13422911600) (lf 1171471) (lf 1171471)) (node (lf 3825639461) (lf 1117002669220626460) (lf 3825639461) (lf 3825639461)) (node (lf 139103053766813) (lf 5682227753418909384712) (lf 139103053766813) (lf 139103053766813)) (node (lf 8523849851) (lf 8117414153830718210074) (lf 8523849851) (lf 8523849851))) (node (node (lf 499741) (lf 14228373534) (lf 499741) (lf 499741)) (node (lf 33539064504349) (lf 9371810775139363586092) (lf 33539064504349) (lf 33539064504349)) (node (lf 6913040483) (lf 8117414143935113560072) (lf 6913040483) (lf 6913040483)) (node (lf 9445881518900173848766) (lf 120958090969136) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 125905692598437) (lf 15034122336) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421873) (lf 1117019164847833190) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835670185) (lf 140746884644876) (lf 136904835670185) (lf 136904835670185)) (node (lf 3514795) (lf 8191246184813662093372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 1116999920441557020) (lf 1105927) (lf 1105927)) (node (lf 1062952877965025420) (lf 123155503775840) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16376307922) (lf 16577331248) (lf 16376307922) (lf 16376307922)) (node (lf 2023651) (lf 7305757407988951777294) (lf 2023651) (lf 2023651))) (node (node (lf 945853788618670227) (lf 125357412712548) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1515687) (lf 9371954882630858309662) (lf 1515687) (lf 1515687)) (node (lf 3542202753600629358622) (lf 6493893499862860808200) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 70926889492541) (lf 8707854079378573721626) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 990895282651873420) (lf 136350717116456) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557187757) (lf 9150593962542034059310) (lf 106115557187757) (lf 106115557187757)) (node (lf 130307497681061) (lf 8707863076682223829000) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889525313) (lf 122059079008326) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 11745435815) (lf 16912449648) (lf 11745435815) (lf 11745435815)) (node (lf 56080865017927) (lf 9150612004428334268512) (lf 56080865017927) (lf 56080865017927)) (node (lf 62129722662957) (lf 8560181039900245147660) (lf 62129722662957) (lf 62129722662957)) (node (lf 3449251) (lf 8707863110767084290118) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 1026927928699289640) (lf 1122313) (lf 1122313)) (node (lf 1071961176731410574) (lf 9371657643955939688476) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 9076798001593970114710) (lf 17181335680) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 8707854072781503954958) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268885128) (lf 10604445726) (lf 10268885128) (lf 10268885128)) (node (lf 8120639541) (lf 1008916278968844328) (lf 8120639541) (lf 8120639541)) (node (lf 1144036915530088606) (lf 8191047997842755108872) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224719069) (lf 129753378816036) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 999903581552459926) (lf 123156980039726) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905971869) (lf 9298023806540972556346) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108608643271) (lf 8781289767206029213708) (lf 128108608643271) (lf 128108608643271)) (node (lf 1157564759124410592) (lf 129757271130206) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 89464347826474012186542088) (lf 1035920283473330216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1044949476249747592) (lf 1144052852273938544) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 138554371768492) (lf 8707863078881247084556) (lf 138554371768492) (lf 138554371768492)) (node (lf 13087506460) (lf 9445732879214366670928) (lf 13087506460) (lf 13087506460)))) (node (node (node (lf 106507) (lf 1116999922052169780) (lf 106507) (lf 106507)) (node (lf 504438345926279208) (lf 783712104586002460) (lf 504438345926279208) (lf 504438345926279208)) (node (lf 14967070931) (lf 999913478498795600) (lf 14967070931) (lf 14967070931)) (node (lf 2040055) (lf 96767358402586) (lf 2040055) (lf 2040055))) (node (node (lf 6862900449933387776138) (lf 17046896766) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 94905178124558541550665754) (lf 1026913081534218280) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321745) (lf 103363220307976) (lf 6510321745) (lf 6510321745)) (node (lf 70927023726687) (lf 8707800041680603316260) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15235080355) (lf 123158187999296) (lf 15235080355) (lf 15235080355)) (node (lf 12953575599) (lf 9371954901322555981888) (lf 12953575599) (lf 12953575599)) (node (lf 62129454243881) (lf 7305649320498383061004) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424565) (lf 9445624775231123537968) (lf 3424565) (lf 3424565))) (node (node (lf 128105521160329) (lf 1026919681288339508) (lf 128105521160329) (lf 128105521160329)) (node (lf 6376005711) (lf 936825696293617676) (lf 6376005711) (lf 6376005711)) (node (lf 62129856946281) (lf 8191048001141289992206) (lf 62129856946281) (lf 62129856946281)) (node (lf 1638595) (lf 9445804944504986124382) (lf 1638595) (lf 1638595))))) (node (node (node (node (lf 1597575) (lf 14228676760) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 136352864862328) (lf 97318390243469) (lf 97318390243469)) (node (lf 1835217) (lf 806234503587856410) (lf 1835217) (lf 1835217)) (node (lf 111225898279995991999184976) (lf 120955809267726) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 2877899257575230226438) (lf 123159530528864) (lf 2877899257575230226438) (lf 2877899257575230226438)) (node (lf 103916265447589) (lf 9150593952646429409308) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103053717661) (lf 6936606350433440595976) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599019) (lf 8191246166121964421146) (lf 16980599019) (lf 16980599019))) (node (node (lf 6241624093) (lf 10604118046) (lf 6241624093) (lf 6241624093)) (node (lf 68723570860061) (lf 1117002670294368300) (lf 68723570860061) (lf 68723570860061)) (node (lf 15772475619) (lf 8117459179931387346952) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841393) (lf 130853695766576) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 125906229502117) (lf 16644735096) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728433) (lf 1035951073825439840) (lf 141300197728433) (lf 141300197728433)) (node (lf 1117020816129196200) (lf 8191147079233580695564) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3424615) (lf 8117504250012521594950) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4764803079) (lf 783713205909569566) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060943) (lf 1035953268822163556) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839151175) (lf 13959299123) (lf 5839151175) (lf 5839151175)) (node (lf 2056403) (lf 8117459183229922230286) (lf 2056403) (lf 2056403))) (node (node (lf 3489890322) (lf 126456924340326) (lf 3489890322) (lf 3489890322)) (node (lf 1466535) (lf 954857690277183528) (lf 1466535) (lf 1466535)) (node (lf 140202833862875) (lf 8117206978352254140424) (lf 140202833862875) (lf 140202833862875)) (node (lf 68726792364093) (lf 9445732849527552720922) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2080595983) (lf 105564659515436) (lf 2080595983) (lf 2080595983)) (node (lf 139100906021045) (lf 9297996781644673400884) (lf 139100906021045) (lf 139100906021045)) (node (lf 1099008067021611234) (lf 9445795890026731372552) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926620958785) (lf 140750776959046) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15503515811) (lf 139654889193596) (lf 15503515811) (lf 15503515811)) (node (lf 127007083520135) (lf 1144037459111051360) (lf 127007083520135) (lf 127007083520135)) (node (lf 504463088763568172) (lf 8117504218126684389388) (lf 504463088763568172) (lf 504463088763568172)) (node (lf 3391869) (lf 9445777909713082318918) (lf 3391869) (lf 3391869)))) (node (node (node (lf 327689) (lf 1144021519011135528) (lf 327689) (lf 327689)) (node (lf 26941189365801) (lf 900812294920142876) (lf 26941189365801) (lf 26941189365801)) (node (lf 983136) (lf 1112510066856788028) (lf 983136) (lf 983136)) (node (lf 16712114357) (lf 8707908115977032499214) (lf 16712114357) (lf 16712114357))) (node (node (lf 12349284488) (lf 12080840756) (lf 12349284488) (lf 12349284488)) (node (lf 12953526453) (lf 1117002670025932840) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329693) (lf 9445426594857286320136) (lf 70925010329693) (lf 70925010329693)) (node (lf 139104664527069) (lf 8117360116132747804708) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362330141) (lf 13423247412) (lf 4362330141) (lf 4362330141)) (node (lf 9298023808194401697948) (lf 1135009369001164858) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131407143526599) (lf 6493947545257412608012) (lf 131407143526599) (lf 131407143526599)) (node (lf 1157564758855778496) (lf 130857453863016) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 92919941079177) (lf 1008900884732313644) (lf 92919941079177) (lf 92919941079177)) (node (lf 745551) (lf 806222408020246540) (lf 745551) (lf 745551)) (node (lf 69826572574767) (lf 8781695091172493295628) (lf 69826572574767) (lf 69826572574767)) (node (lf 13087604776) (lf 9445795929609149972560) (lf 13087604776) (lf 13087604776)))) (node (node (node (lf 1171595) (lf 109964048818240) (lf 1171595) (lf 1171595)) (node (lf 106114751766697) (lf 810733702350274588) (lf 106114751766697) (lf 106114751766697)) (node (lf 16846119067) (lf 1071971072536854608) (lf 16846119067) (lf 16846119067)) (node (lf 2039929) (lf 122056126218266) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 98966515908636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 138001528610971) (lf 1116985074618597416) (lf 138001528610971) (lf 138001528610971)) (node (lf 1056865) (lf 122054918258696) (lf 1056865) (lf 1056865)) (node (lf 115457138711701987074490430) (lf 8707854084876131860516) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 55528357437477) (lf 136352327729216) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325087) (lf 1144019866925006912) (lf 12819325087) (lf 12819325087)) (node (lf 66527500738601) (lf 8560027917512914272268) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424567) (lf 8781587024572645507120) (lf 3424567) (lf 3424567))) (node (node (lf 8560118005452542083208) (lf 1135006072345428020) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7449731143) (lf 999897532962947084) (lf 7449731143) (lf 7449731143)) (node (lf 70926084202601) (lf 9445426598155821203470) (lf 70926084202601) (lf 70926084202601)) (node (lf 15033983072) (lf 9445804952201567518828) (lf 15033983072) (lf 15033983072))))) (node (node (node (node (lf 1335443) (lf 13087473776) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 125358553890916) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 1112510064575086618) (lf 14295916691) (lf 14295916691)) (node (lf 1007733) (lf 130851414065166) (lf 1007733) (lf 1007733))) (node (node (lf 95668115988618) (lf 14228676720) (lf 95668115988618) (lf 95668115988618)) (node (lf 1098981675520925874) (lf 9150611967044938924060) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1135028616763703452) (lf 8190984947447971807240) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17114816731) (lf 8117504225823265783834) (lf 17114816731) (lf 17114816731))) (node (node (lf 51131384569869) (lf 95668786282536) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 1116987273641852972) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876069) (lf 8117504215927661133832) (lf 1876069) (lf 1876069)) (node (lf 70927023808577) (lf 120958896275516) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8412490009117514285188) (lf 136354475212896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151800) (lf 125358553563236) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040960235) (lf 9445525676248111906828) (lf 16040960235) (lf 16040960235)) (node (lf 3482023) (lf 8781587036667273412678) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 107212987826206) (lf 11208302727) (lf 11208302727)) (node (lf 105015240155279) (lf 1117019161626607718) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976631495) (lf 14765416540) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 8781541969884674048014) (lf 1728691) (lf 1728691))) (node (node (lf 10268893319) (lf 136352529055856) (lf 10268893319) (lf 10268893319)) (node (lf 2023615) (lf 900818892795314216) (lf 2023615) (lf 2023615)) (node (lf 140202833862815) (lf 8781289765007005958152) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672121417788) (lf 9445795899922336022554) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52228882915343) (lf 125355869110316) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138605) (lf 9298023803242437673012) (lf 106115557138605) (lf 106115557138605)) (node (lf 1099008066820260004) (lf 6493893502061884063756) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304359002305) (lf 129756331606096) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8486285992611741450374) (lf 864776900563173404) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 1035953266137808996) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104127639781) (lf 8781587004781436207116) (lf 139104127639781) (lf 139104127639781)) (node (lf 3359103) (lf 8191345275000580702288) (lf 3359103) (lf 3359103)))) (node (node (node (lf 110511187370117) (lf 1026927928967725100) (lf 110511187370117) (lf 110511187370117)) (node (lf 62125695688745) (lf 6641602571436743295004) (lf 62125695688745) (lf 62125695688745)) (node (lf 8255152219) (lf 999907980940656710) (lf 8255152219) (lf 8255152219)) (node (lf 16443547861) (lf 9445804900524521013262) (lf 16443547861) (lf 16443547861))) (node (node (lf 3320675157441081655306) (lf 1736856) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 12953526441) (lf 1008922876038610984) (lf 12953526441) (lf 12953526441)) (node (lf 794719) (lf 7305649318299359805448) (lf 794719) (lf 794719)) (node (lf 9445872513900345131228) (lf 8117414159328276348964) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4295213084) (lf 105565599039546) (lf 4295213084) (lf 4295213084)) (node (lf 4362592315) (lf 1008922877649223744) (lf 4362592315) (lf 4362592315)) (node (lf 9076843046387410583718) (lf 8117261023746805940236) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424553) (lf 140753461313646) (lf 3424553) (lf 3424553))) (node (node (lf 101716705222821) (lf 1135001674298916908) (lf 101716705222821) (lf 101716705222821)) (node (lf 58280156708874) (lf 806234502648332300) (lf 58280156708874) (lf 58280156708874)) (node (lf 131407411994799) (lf 9445804899425009385484) (lf 131407411994799) (lf 131407411994799)) (node (lf 13087653934) (lf 8707908158857985982556) (lf 13087653934) (lf 13087653934)))) (node (node (node (lf 2952896522) (lf 105562445316160) (lf 2952896522) (lf 2952896522)) (node (lf 105564995961000) (lf 837755300114546716) (lf 105564995961000) (lf 105564995961000)) (node (lf 52782799994908) (lf 1112519964743286878) (lf 52782799994908) (lf 52782799994908)) (node (lf 141303956283625) (lf 7674638252865355120666) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4093878299) (lf 14228357148) (lf 4093878299) (lf 4093878299)) (node (lf 1126003273486450842) (lf 9297969755648862617644) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 141302345490641) (lf 140746616209416) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358887615) (lf 8707863092075386617892) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 450388552992464930) (lf 15034024032) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 17114325151) (lf 136353670561912) (lf 17114325151) (lf 17114325151)) (node (lf 128108608659657) (lf 103363488743436) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375425) (lf 8781641067768174051376) (lf 3375425) (lf 3375425))) (node (node (lf 33538393350181) (lf 1144016570135068730) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731087) (lf 1044933529236733964) (lf 7449731087) (lf 7449731087)) (node (lf 70926084202545) (lf 7305649321597894688782) (lf 70926084202545) (lf 70926084202545)) (lf 1138800))))))
set_option maxRecDepth 524288 in
private def p33296 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19bc827468d8cde1a32177c2490376179206dc0db100e0bbc405834910320e82177c2ef101620c43e48819908a202c39f8819218120c642280db07ce42bc418484581b6201c177880b0e961f2685b87d085df202c86288450f9a056417787f50f9213f41709078908b431440580db108a206440383490e7e0e82422c80b01b641bc403481987ce132c40c84c68f7f424c3df480b90161f22420c66f2041202e868880a907b01e403b90b29017412406d807900ea423441e880b110e430c41c480b9e32036c1f38841218a133c405871f0cea1f2440190b1100d210642388450e3e210433790b10f9120f68468f1920920f9c26590c5107a20e43928846a11b41241f3908f00f201d4860909909fa04aa824c7c901b64124846909d100e1cf4855509da092423406d909d0e7a13fc8628844a13b036c4038f190ce242c484e8802a187431485584fb05de04ac41350aba1561432858c2e92041423e26590c0903301e403b8371102703240a5480f9032203c4095049a1621fa206dc7c92182423c06d9048a18301e403b814d218d4126170904901a142be24e82eea093007400d800900220304824508f81b61fa486990ae8deb02f406840db81b643043f440db8f92036c37a907987461df615e80d08deb0b843e4436b80ee0dbc84740dba182036c3f442ef80f201d48658d57050b045474040db8e9a1d1438990d700f201d43e8880b0ffe200c86190c50cd20dac347864509fa1bd43df87c30f821ee43da877d21b604bc83c87cd0fca0c5c14280db05dd436e18186bd0d7616c43ec8345065e1f343f2810121b30a1417750d7a18201e403b87e906e2052c05e87c8a1ab0ac4156814aa16f01e403b90b6a18343043e890d38f92434603c8077219f02f40a590cd855a0342865c0fd02023652864c7c10f7d4306860838100f201d409a812b2131430686084fd1e321cbc3ff50c1a182431e3e890c580f201dc8618e83026e389a861c07900ee04e409e8de4a18301e403b908d029a13f478c8719101542fe231813f01b942f615e83a2a177029c06e50b98caa418285bc37107460ac40a5504f8b1e413a85ac0c90836112a859c37b04920b040a547858f0a1e1c3de50b180f2007400d8009002201dc857814d098a0dfc0a590490f9142be3e8815b0fe91dbe3d7876e8ef71f043bd480f82b6203a856c37b049142ae24a90998f9a42643e847dd84b21f72854c7e910061c7c40550a78366157a066c2bd019942962958640a0e319bc1739070a14719bc2c58686a14319bc838509f86e20e8a45ec1af0491229631b86e291070df42f3487f9106229445e873710fd220e441909f0e6621e284fc7350e6e2292845c65d05411dce1bc908a8eb71d6c3b9509d8fd21cd43ff509b8ce21a54384509982ae1fa2837c49520dd425e143834305ae197414f506f80f201d483750958af2223a849c7c10f514246403872b0fd11d863cf8760a11f0e8c1578248a11b01e403b84bf0299422e03c82890d420c02844cd8502023552843c7830f5b1ebc3d650858cb21b8a151c287054541e603c828920f1420e3b0879f0f61420614382d7053d05463b687aa829b053415e8150a0ff1974371507d8eb61e1283dcead01fa371283cc36d05f141de337865705ba1a1a83ac5130abd1db63dc876ca0e71a84386475f8f5e1d7a838c6510d0d1e763cf879ca0df0d24097506d8c720b1a454c6610541220e441873911510a76143829c85430a1c15048c99e2a083c6be48c5918a232438c8882a0d7084478450698d220bb614282ec849f1a54385424d849a0aec127506793ae28bc2d78a2c837f05ac0df50658002418e14880b4a0c3106c21746e988da03c214dc28705351b9637486250dc9417e144869b05fd2b9633786532095150614482f88a7719bc57243a58ce606dc28c855c81af14ec3138540819f035c15880ce87430e9415683a0a0bb0b9406a82c103ed416e5b98bcb0e322f3282cc65f0a6d415e0159038a0ab0b8406a439387320e4c163408980ea08940158088a0a70aec1ce477785c61a323b4c23905521da43d78776877f0e9c1df50518cde413e173868c886714843018bc2885710ac3148432a09b189431b84288ed7085c04446f78cd20da437b82390f8e1e7c3b541fb836615820fac1f5055e07ea825c2e70d15412605e80bb09920f9c0124a1b94362892823c2e90d192b96174868a95bf2b9456ecadf08a22b7250dca1d08a2286a822c0770139410e3298684a0830324262837f089218dc386503f840201fa81ec07701360274033806501920dec1729008a077181c81b503980ea022281bc5210b6d40d616b839ea067072402a50318b3e0faa817c46f0c8140b636b8640a057167c2e45029846e024a813c47307d501fe037807ea04b0714811c03700a940863288688812701c4049501f802a003480ec1ed00cd406e17381f0a0330b841d150178f721e8a80ac5f50b6d404e11a827aa0230784033500f8072024a806c1e900cd402e1bf86950ce212fc39e870ca01319cc0d982c685fb0de435082fca00f060c0c98024a00b0b840684bc78ce2178c57bc1bb0ac52bd657b8bc70aea2bd257bc5670ad62bda59dc2cf05a62cea801c1b30ab940062b3850f0a513ffe060844883b707ac0ed82c69ffb01241e04ffb8a1e152a7fcc181031a00924fac2cb13e9) (ReplayFast.packedGroup 6 0x1aa422c8482a35b198415151ab8336067c29a829ea3530ecc11a85430bcd0ec621c83b0a05b0fac24e85a32059469e89a86410b460faa8d2c077232b167c2999194a34718ec224514987ee45228d0d0750bcd467e2cf90b0a3130ff48c4519d85ba1a228cdc1f51245466600f819ea32f0b7414f51958a5a46428c9c4750c811e563ca87910a5146462e391218dae1b1c89a91210c81463e1ba878ea31b167c10c85c8a317046c03e5189827e02028c3c6cd0c81461636885c6a3071c443aa51818a860eca8bfc3790d421c42852c531214945f6289855ca2f71cec3715179883611228bbc027207140a61ff9028a2eb072c02a517388c603728b8c45b08fd456622d9158a2df14cc2e4516d8056085c042516b83d2018a8b4c41f015d459e37e84c6a2cb029c08380dc818f030c0638024a2c70bec3c786370c4a4586217849ea2bf1ab430585bca2bb18ec29f515b8aa20eea8acc4d308fd455e0208024a2ab01b40315029806240a28a9c3e50bc9454638887508a5b05b4296514f847e0bea8a6c16b0049452e23083de81bf118405380dea29315141d950e9805243a2893c03100a543a60f08062a1c3090c82250bf88721e7a858c5510bcd40f601880808a5b14b42a6851c9ff7090c04f4fb18062024a3e0c04701411ee6350837905f51ede11b900e8cd704fc33580010101176e2ce82370bb51e9e2a883be8f3f00e41d8476b808e026a379c0bd01a919f601d903c8cdb081c893466b80e642fa334c0750ed5199e3358ffa8a9719ac2a5443d8cda10f214ac6670cf90a0e33486f281bf01cc06f40dd80e6037204ac0710129025e1418294812301c404b408180e20242037c06f01011e3e14490e08f0f43a41f68fb08ecb1e1c3b247638f0e1d8a232c78f08c91e4e3cf87928f471ee43d147a58f721eda3c8c7b90f211d9e3e087668c431e9c310478d8f4a1882232c78d08c9429e03c80770299403e1fc8071201d211e33790b086d30da442350a38ce6429a465c4231195093e338824ea11f0b9c85150758ce641d2374c0790dd141063389040a08f19bc82350438cde410a3bbc66f0eed412e337904a83f719cc0fd40f380f203ca077c07901dd03d603c80f481ef01e407b43c1874e0f021ddc3a70775028603b80a09ffb0e9c7fe47098ce21c224fac2d313e90c06144830085ff0a2417f47118ce21c42385c6710e1503c603c80f0884f0ea4213408b80ea022a042c07501091a2e337868a8d0f19bc34346858cde1a12387c6710e1d02be14680ae853f0a1c14f455f8ce6157a57bc67315ed158e33985628ab719cc2ad50038ce6400a2aec6730ab915863398560877b0e9c1de451d875614720b8c28b02e1026e03b809a810f01d40434fff8cea3ffa223c675088d113e33a844e889319d4224444d8cea1132319c633211d2b962c58ae48afb19ec2be4bcd8dde2f3289ac46b2269451e11d81bea28b08ec16351438dde176a8a0c2430bcd44fe107807e80db00f4036407d80de01f2036c03f058d01ae035800700d944f62808416a02f1adc240477589d605a2154c2a90c42405c3ba41a583ce0b1a0cec1a5001a067204ec077008a091404e513b8cb21b9a89cc41d08f144de0a082c6a26b11a4320513389be43ba874d0e907ea0fdc7e641ef83de0b1a898c00f07d5440608991008ef30aa43c38778a25f045c07f8e9ea25b16642cb85130ac544ae33f8758a25300a40f481a4a23301dc239814522313a3e7478d590202368a747c0fd022a3a3a893c2091afd44960c781f4a2470e2c794512187520faa88fc03700a544761048f2485fb0a2417e511b88ce126a88cc0f10026026a88bc69f0e194456102807ea2271bfc12385e8a2170dc48858152a1db0e148765111822603fc08b8d5ea21f048c0a5510d92f625bc38e8976a2170ac41cd481386f6204a3d7c4670f5d442606882af04951ebe094849c8f2f1ebc3cb510788361902882c1cb20451e8e3d18620a15f1adc8575103802a067a880c0ff1ab943fe275847ea1fb02f482740cd85c203341cd50fb857a0e6a82ac0bd20a942d686286fd098e19d485a50f98eaa1d3c171839aa1ef13ec20b50f5835e092a17dc28905f543ce2d385a50c8143c605380b2813f01dc04f50ef870a0592876c22f126d43ae1178a62a1d33ec47cf83fb1f313ec61f883ef1f61439e05380b0a1cb1c1c26550e38dfa17a2870c69b05f5437e1d5864084db0e1413650dd85c20e6a86dc4d70901435e0e58c98a17713fc20b43db81f60f6c1eb90baa1a700ec822444b8cea112a868c07f1b01432e03f8db4a18f13d420750c588ce1bf427e84caa187196c37050b380ea42ca860c077216542de279840ea16700ec04d50af840e16e2855c4f9213b185420750938cea19c426750918cea19c4263508f856e18f42ae508d8d02190283cc20900fd41ce146828b00493f7620383d708fd3f3e8398fcf09b6139c7ee4fcfa0e63f1c2698fcea0e7137427984e91f7d023600c800b011941be037810d00f9413e033806505ca0342824c2e501a940861f284c89197031422448c58ce20de4839470d8ce21c32445c33b0d361b82443c2e703f1211e34786690e2e175c3794845850e0b6c14f42f985120be2418c8c51062221c38a888a90631c7c39588ca9033424440142f986ee0be2405c37307391a2633786888f93)) (q (ReplayFast.packedGroup 6 0x9be0ff826ea5570ff4955532b80564caa997c64121e60eac925532d8056088481c4775870a045c3ba532b84420212994c2db05354c9e0b88024a64b010403353238486434a990c3e300494c7e1219256a63b001c0425103800e440a98dc015074a0efa98cc03922914c5e1e28041077d4c56289855a8ed30d843b4531385b20a6a988c1d702d6066a987c1e105014c3629a852f0c814c2e1a386e4a613011c2ab83bea60f184c207479f87f21e7a982c59f2496445c1f553038a66089481551a9807246a40495301833e06740b692ff8532190297ec227011509be1c2826ea5f700ec97cd0fd2181405e08b84d908b6405a97bc11300dd4bd687e90b28f3f00e43cf8081086a49ea979c03120650ece01b83b2a5e313ec20952cf87164b3a977c1c900ad4bb607c807ca5d7106c974c0c908914b9e3138430a5cb14cc2e740c180ca0ef4060904ea5c702b421352e189fe104296fc39504f14b7636985cea5b70e540ef8280a5b3119c27e9222a3a301248e852d7824648ea96ac14501ed4b4e05e84c889e7183c207440d89e61032968c0cf14354b3e27b8168a59b0dc40a782b1073d4b2e1d383ea937b0a444de503d87e640f2964c04707794b1e170839ea58b030422552c3857a0ab406a47918f221eaa960c00723a94afe1f892bd8c02102295dc3f3256d4ae61f692b789ea101a95ac01f03414ace8ea8062a5630c1c4aa52af87f21e7a956c385137d4aae09f903ca553082c03752a785223c12952c4910cb61b7a703c4bf06fe1c3a5c7cb8f1c0e14847044b8f8a4a149c72b4afb824e0212530c44914350c7e4ad8975060a2592189c31f064a0c4c5984a5f94c20c2452f830514c50c265308309061e2bea569cb8f15ae15b45694b178432493a588cb15162215cc58b42119eaa08447914b0187de49b257cc5510bce09240238449078129865308af906362c02951c20520d63c5293fcee11b3544ae93f8d90960b1b3c8954affa5462c3457f830516094a8e9518b0106222bea951c30b063a2be2950c20704063b0a05dc0bf017600927d8c3f31f614a7e0e38aee8cd70ff4335529d8a5644d294dc0c500493d862ab83c09da708441078ed29dc33b847b0820b1db53b8610282011dc14a660ff8d789aef35dc2938dd4942f1b3c32f84a08f871a3c92a86bd0f4a1f0a508ca111426114450b5297a07e37925a9c329061e2d4a94ac4db07de1032949c1cb038e339a4edc9df13b616b44ec52038c92480a948c75b0f794a3e3d6879aa51b193435d528b8ef61ed25c7c5790ade2e3a944c3e5250f19cc33885e4a50b00e40188d00a50700c402a4bc580920efa5aac11900f92d265e28b5506222d22940c57f20e92e2e2a6913497134a045c58b890aee2e425c5c5750af22e2a940cad515ae15cc568527f8872365a93ec145218149ee09a84c8a4f3118408090fea4ef00e41d9527586f6092a939c02723e549c609380df8436022a05bc0df016e0c44241516588c24592937c3c5082549b626d8406a4d703ec8785269800e004c236812301ea1ba4042849d06ee0cec3c752678b1e412a932c1bb0ab9498e23980f2a4c3009483981b5058d1a5e34b869907d5497e17480d4a4bb001c00a81a2a4b70f1c02087a6a4b30d041cf5257808e411292ac68f050512ee31286290976112415e870ca4a740dc1ec8408a4a30fcc204524f8b3e172a926c6950e19436e22d90daa497119c1f5524987e217e4204524786fe1c42922c4272361490e091808a8cd300ac3345241a042131c1bf870aa47f167c2e347618ec21dc291ec3e50b9148ee236849a8ebb40043c8875ca10f0a54843838ca47313f48b3523788da03d291ac46108fd48ce3378592a363173c2e48697236148c60f1922f84320a02916c10300f948ae1f285c6a45318ec2d4522787e6101a912c4ef080d488e3688498a4431e3c07b51a18b3e090c04e91a10b91487e27e849ca43b0b6c068521b88e6054a909c59f0bd105f63309212800705f4001805483df080c0f75219a28a051e0a3809aa42f144c320521580720fe40405213832e0a72908c6fd0bc9483e859837b21a548360a490b2a41708dc04a51c581ea4714078467d808219f2904c02723f1481e356920589e21212901c2cf05294806160824aa3c7478c37451fda3fa02ca8ffc49d0936196c34b8640a3fb00040295173814e45ca1bcc6a106f21c2a8fdc46d02a60ddc07a51f98246021a8fbc145216547d63d286baa3e7087c81c51f1806e452287ed0fd00c947be01891cca3db06dc28c817083df149c0f7467d877a19f41df5015819211320f7c59d202907760ee81eea28b026c8a29044a3d70dd417d50e9807643a28f4c14702920b1a8a2c37b2289479e37e8135099d479600080b2a3c7050c8f0c3eb01ea1a8c17d51df88ce1262220c441084d477621f8426a3b7062401251d9855a053a8b9c13922e5475e0218045058d44de0a1913681bb118409b80dca3ab00540d051d3874e40c28e8c04b058d47361fe91cca39f033c46651cd827a02028e5c03907f204dc04051c98b3a17542db51c78b3e409e03c9026a38b0ddc3c751c38392408a8e0c027010d46fe2a88594a37b08940158084a377087c04551b98da221028cec657233945ae014916aa36f10e41d7c3f70a8a0eba8dac5c5050146ce2d191b18b4219028d7c5cb07d6) (q (ReplayFast.packedGroup 6 0x51caa3fd44728fd520618e8150a8ab149ca2a547fa3ee13d4a3d83ed080944268698147241a4422a3dd26b1cf93146a2380270076018c03283cb22d6161c2c688e90c1217cc6288c530a4e2392629cb011db13146013803b00ee51ec8398c5318a20f8c908547d81520092a3dd20d028e0772a3cc28705160682a3bd26b1ce151d61f683ef1ecd51ce202929509de3de2a38c03b004e018c81c818f2382048c03b90b328da030c3fd8ff8a8df062c16c834b053551b6907814f216551a61ec9468a8d749ac7435469a56e0fb47995467804e470481c8127045551962fc9294a8c70f2c4c25461850e0a2c315863d0a6e0682a2fc2c1055e0342a2ec2bb029d5166a2c83d9257236c2a2dc1e503ae0b1aa2cc3d9288e4ae46c854499602365a33ec0bd058d102e306840884db081c13640eb818603aa1ecc03b00ee0e9ca2480272166434c839867d078e0f64205803b074e01dc01390730cfa0f1c1ec93a51ea90f66a2380271e26181427a840507b240dca2bc1fd207151562ce85b688173e1c27a807724d6114c7438435028a102c1e08f831f16177c9d793c91ef9514e9358e6ea8a3181494a544f8c264a52a24d4491b36513c9c78d9ca89f51246cd925b1b32513630290c6a893511ca2492bf1bb5512e1ba824aa893511c27a925b260e3752a23c60d218d511600f819aa1df03fc87754438292091c3e05345828a4d1407b543f88c250faa20c59d07bd50fe080847ea87b02f405486e8a877091c0a480a082cb0e2c2728164834b07640d25439815203daa1bc12308da127aa1ac10f02d106fe2a981bea7fb048c23680f280e701cc9fe54338a4e080c2db5431a3fe0faa93ac76b24ea495aa17c371073503ae1bb80eb029d4bd601d802725e950b6090814ea283167c8a0542b8076011c1e85429847e027c1b8827ca3b706648ed5427833a425c140519980164662a12cf3b275e3ce2a11c2870516068aa10caf707861572a0fd3f901ea02b48d9541d84163b1a0a3c043028d506e7758eeda75e3bb2a0cc145282f028400980f6a82b0e9c1e787eea8270f942e55411808a4512a07c23f013d503633986752817011c1e0540987e217f4206540788c2116c6675405843a1b742e754038ce60f02a00c3cb00cd4ffe2e383e50931438e2cf90e2a7fb118c1ef4ea188c2116c7504f4589de138c7a253fb850e0a241ad53f9851a0a2407a53f7828a026a9fac1e500c5464e23b9192a7e70f942e653f18cf6115a9f7c65d053d4fb61ea83bea7d7003c011819aa7d30a5c0ce53e78c4a18d429e53e587820f429f1c50b09394f860958352a7bf19d406482c6a7bb0d54071835ca7b71b4c92652338ce648ca9ecc58d05014f5e16b9356a28315448a053d584f609f416f81f6a7a70e4c13c514387f6450a5e4c5450bee1bbc5e453d1872a0a029bfc6ef1361037608080dca29701cc8a55087a1364dfa189c269210d0c2618983088bb717d42ed48478432211a80ec3c9203905461678150a79f184c9285361a0864d829b9c72726e542fe1fc90bea5470c0c9514ed384123b4a835c20920d5496616b9258a2df08648b7501f8792407a0d5c56703554dc61679370a62300a4988527787f249da296c5a50a59232e33a88caa11f194c84753cd8dba08742e549b7936a25ec39589b6a7970a7c0ce53c988da4b2a808c041078a40429e3c1fd00fd4f161e18414908f07b40148533033a46340cf816b02da173c36893c5002a211a9e2c3c70ac646742c94847908e01a29e1c3c90829211e4238598a7831b749d853bf8bea17629dec1e900d512be22d84aea7770f1420a4883910617929b4c02926d14ee6289858120054ede2688406a76b181420453b3804e02129d8c46d024a127a205c3f10bf2102a9d7c11122b14eb61139038a757167c2f35011805240429d4d0c124ea434a9d3c6270ca6158c2ca53a589ea4c1a060c02700820f1406053a3885623fa9d0c48907d54e7e0ed8280a73b0fbc26a8406a737116c24050df8752437a9ccc0cf11bd478e091846d00ea021c005800f23c545ce07d9172a72f08942e6539587ae101a9c9c11123f94e4632a8684a71f0fc49c6c5f308114e2e2f385eb06fe169c9c4c4bf0e194e1e01b83b0a70b024c02a825f08114e0e1f99224a7030cec8c74151a6e20544901514d874e012c8a643b187ea0ec29bfc70f118a0dcc1ac537d8bc20faa888c6910d793a3e32586910b5a1aea333d1111d1d06ae0d585d50ccd4dee16a829485df0fa403b82ef049905560648154a0d31dec83453799082171a9bbc7351e31421e16885790c921cd4843537586ea09229b9c6450af20a529b8c649012d0a7632e829ca6df1d241718840a6db1254286536b8cf637529b4c1e1033d4d9e1be870ea6cb0dd4180536386ea17a29b0c01b0012467482881a0a6bf1e943d5535d8cc641829adc2d90cc20644150535987861e9a9a9c65726a54d5e1b8839ea6ab184c204480fa14e203a9a9c2dd0d154d4616e8657053946a61fc91a8a69f08642e5534d8e1a17929a5c6d30b954d261ba8540a68f1b742e547f58fee1fd4012480b85c61d0c40553458026026a9a1c42b131d4d0617282c6a67f1f248238062a67b0d141d0533b80520a5c0f2819aa67307fc1365337824e4caa99ac12301091b6e36d8640a663119c998533388de131a998c4fb0995) (ReplayFast.packedGroup 6 0x51626a9d26b1aa5561e83792731aab49ac6aa55858b96173c2d0853caa7f0454a9f558386ba4f7409550e9a1d20784a7f5581a4d639e2a7fc0bd200a0a02452c60f29fd173631488a4891f123c2e6557f8dde268aabec21d2a5d543e10e950eaaf702f40a7556f8dba532aa84c1ed2a6200ec033800f00d64c8c03b809b017a55bc06892c92a1155e625e84488db71b54a6546cb8d961b6aabbc0f701e20cc419c8280aaeb0494a1e4f339e66083c762506d8c5a41b2ab9c6e12ae3189c2d45551aaa23c72ab7c0bd01a20b8417482810b3217041f5842109861122614c46d02512e4605e9004971b04546144ad395a62e445c6857115a955b631d853ca7e3416431d842e89d313a49f8556b8cf613dc22b54e3833a4664a71556983be07541635567866203daab2c041078a0ef2ab1d41d1e39509e10c9426aac302b4217555fa4c206e4163555d96aa3c72a13c1e30a66509c972555384f20abcaa9555ba8265566976849caaaf4b2c1e855558b9e1724815828104f616849b78af70b25537627d94dcaaa70ab4129555189f23ca2aa7c21d0b9e1b648d8554d823e436e35890daaa9704e46f55549879a1662aa3d40505f61e3c2d185c6aa8b087496e554387ca127aaa0c36d04fd2e065c0872f16b5446e27d911aaa7f03f47574f8f87f20ff47c75245a47a4912a9ec6c30c8154ee36e85cc8c6318c4214553985d20342a9bd19d0d12194c0d0553586e617a2a99c37702a5549e11e9526886719ec21955318ce619bc2cb552f872e0a02a96c2c505660342a95c2870516066a992c3c5264954a6249842aaa4f09041635525a3163baaa8cc04306e25462a91c4f1290552ae09a94aaaa43076c13d5519a4665462a8fc8410d12195424f551d872a09faa8dc39304fd54660d094bb850e52eaa8bc3c30821451e02381d50ab2451aa8ac1250dd1544e9c78cfc837f01140df55118e2a0542a87c39704f91c96375910d0e3e1c944cf550d83c200a4a00550b88f20faaa84c2e92259541e1e88414aa0b135ca81c45b08f94dfe2f8937eaa03149c2dd54ff89c21012781c5270a423c0aa7ec5270a423b32a7dc55122b62f142f28883089218dc38654f987fa0f7aa7bc6ad0b7153d631b86dea9e7151479654f1a3a211141e054ef89da50faa76c60524a116d62ce85f10b6953ae2ce85ef0b6953a608c8f1ca9cf19c42f554e58c0617bc78354e3866e03d2a70c28705120d4aa6fc11b090946fe1e191be9a23116c68854dd88ce1e7aa6dd24d0bd116e62f885b8a9b30ed450d54d78cde19c43ab47a78aa21e9c5e294cd03b553563c787b90ea9534e1e39324a9a34bdc78e54cfa3163ce23d3c5510f4e165c5e2804b0d060b1ca66c2410dfe17aa069c2af01a5059607e813902c9532e236812509395326280841098bb503462e51df89f6477a9cdc4d927355066239941887b341bc1ec50378b3a17bc81b54c786da0ccc3c754c5a26e1f02a61c38b02d107766128c2703b9530609484a0a97f15dc54e4561837615823dfc7bf050552f61f894aea9770b5c16354b98c0a40da806c029201952de1008ecea96b011c1df94b3a4ae06ec93a50af8bea167485754b18bc6164aa57c59d0bb151562f99454a44b0fc491254ad89aa50faa55c435099d52a61f7860d294f136c2025201a402026aa52d1651d71528e1718592a9431cfc127489588722252a4fd2951b0d527646583c0a9370dbc1ce54759602373a201c36f04950f661ec840328ea526c786417f841a02c6148810f016205fa873c0ff0522439aa4dccf329363cfa058c0050161526ea478ec729364e4c79c549ba66e4bd478e54978afe0f02a4ac54d0bc9523e2938203290f0714001547b88c243faa1ac385286951d62018d829edf0dcc387440387b2100c7b792b707e23c5a7b7c4031ede521ca3a92b69edf5254a478403290e5264a4b92b707da3dbc862814528f54cbe36286cf265d526630490b6a92f4e4c88f8f64a4a718149295495a92a521e0238763290d525620192b91a01524e35182fea91f100ca478f8b29230fc495b548f8806342427a911f1ed652360239487291710d42295487877a0f042a883d4a90b15641e0547181f247f2201c40309ea431c02992f5260e185400080b508ae015c0e28150a8db0f042a1857aa5eb043c8fe521f89ce103a626c467243d100ea238403257e34d2201d3a51a624adc1f68d19008e15441e090c7086a100c2294c3d8aa20f022dcc59d0b7130be38186a68f2b1a042c9454b8a1e1e542a54763886a13d422943d987b230f41ec8c2f189a503420583ed18690f661ec876325ea51c4a4290b3290e00ec8b580bd28da52269049424a8e352148599471290f519ca125471a84a3cf4904852128da02f4a385485a3ee51fe9358e74a8e736e4a34c4df28b310e422952f587b2360a3b1cf3f07b30f64a2c876328d1480609a9164a213113450d4e8b857a4802628c371068a0e6a5a3c63b0a6d1d8ea238c5128e618143048e8b0ec6519c78893af1e1d1d8e0b992f500c2013c859920f017a053c22680d124120b2416d82e91e8a14142158adf03a61d8c3d98b9b24062d1a745d4730c123144a23814723ee034488482e905c23a2c37e875128fe1aa427a926b1d02520e08884849d1749ac745547f8dfa13f43ab547398a2511ca3f94752166483c05e814f2412)))) (q (q (ReplayFast.packedGroup 6 0x571e38a8978ab871c944d155bf8b421472069c2c101a545a606180e122d156ee276909ca16b119c85a55b9a08a0dec04d55b5822204346e251d58052475403442ed8d260bb2ad7c4b707d5530e368924e89e313c4a6140c58846031405753f98caa1a229cdc92d1242098448f4c4f86e60db43534c3f808e0efa618c60f24a1308e10c81e30a66067260bd18b187d2fde2cf924a975710e43f949a183e6018a4b1c40507b125664b18959062226825c6c7e50fc20c143f448f985120a1c10e95b887db25844ab830512d10c3e1f682b7056a0aac15c8bab2b5e0c3c83c8c4a861f2e341878c232b5e0954037903f11f203e407e95ab2b6a088c60b4bdb8f5a480a47ccb8d061e308c47c95ae971b0ad415582b907da4fe247cc25500de40fc07c8b8d044656d2187d5af18620e141f682552b760ad4155839b05120a1c3f595c712aa257c2e189750c2a0c3c47c8bdb01b204bc3688c4e97b756bc30a86a907da56fc5ed8c0b204e1b445fb939b17e156fe611806eab7756bc6118255056a0aac1cd8c31070a24da611c3ed2b5e308cad9d5bb040a30c2611c3ed056e0ad415582b918462eaa894c4ef1fb9308ead7825503fa4bb4ada4c19844614cc89443ed984656f401380752b5e095415a82ab2b6630cc1f68c0f007641cc9d6839b243630c21f6c3ed00720a241468c18ab6756bc12a840107b2303cad783f30816312a60cd1cd010256fc60c53fb804e4eb290dc3850fd5308eae1921b2b5e2f4c611948f18964fecad955c3ab5e486c12a82b505560e6c61883852b8556d615a82ab05120a1c1a9835b0da60e8a90dc08917a656bc12a840107b256d24dfc121243505665028159137d571e14482872b8b25544af831112f1306604081371831570e6118255056e0aac0f88bd3038a2482ae0c31d06162cd2adec0752b79564610b9590ab7f04d407b8473188156f6013828aab770ad415582b927f30adc5d5521b856a0ae4144828d01de486c9fc55b98da60d52ad7d5af2576303aadbc2192b2156d68938c0eab674e4c61f559183c25642832d06500a556c69fb8128ab5f30b420282ab057256b606a862b0c7e10bc46f53ab84864eaa8abc50511c50a2e145828d074e455a9a2c47326892a26544831114f556ae09295a4ab530aac15c80d4a223193488848f985120a1c47c88f7060a23eaad3c2270109037605380dcab4b11b49fc53fb824e1b7411393faab4708740f1853325ca0d3c0ce51b1a3621b5c2e75327808e0e9c03b92c9077e232c2aa9326ab4314c48d34d119a22343a0eac047281a07540ef91e901351c063ac87550d061c04163559f872a1a22acec449245318dc914559b8a2e1572accc6610c81565e9c79315a0de360a94ec531253907ee0fd9315074a067aaaac1e30a665552acac12323f211b4005916381e203d41bb9162ab27048497e558da4d6334aac3d26b198d33069358cc0aa130e4c14054ff8d5a548aa44d09704f151fe0a280a0a8b35164202911f19e551ce2398145099151661fb92b6a8af1b442e749f793ee16b44f74c2998521282a0dd3931b6d4f46239814501e14c8e499932911a523761e688dc8b6b1ab42da51a38436048404551438d6e1212874c52702fd3bf635b94829dcf10ac46f4ed18cba0a8a29cc3a502e2468c1e045158a2a16a4312853897c7018c15786f4953b2a7452d817914ed216642c817910bd2f7631b86e08bf308749e84405880a43a45f144dba7ee563a202c40509b64c8c76844db880a542401d84db21a643049e1823f17ba19a40139177238203040fe82710436018c20b80bd09a217e48fb9209228640dc77394591df9450e77f93af1ded405e6d794691b99136e20284db202e43a48a1926b1ccd450e8fb92092835405e9c79016a1d342cc10b90e8a02f136c20286692a123b3a6aad26b1cd510162028be3004e542401d93231aaa45dc8e090d3218209c410d823f00c6105c05e85f923c647dc8a18f271e96405c7a851439fca4ebc7f64d55880a4c8c7a08d552286101401d932328ae4fdca32d26b1cf5515e7ab94511ea1355620293231e822f8c0f6802729a610149918f3509ea49aca2c8e7b23ee3d42202cbe3004e542401d840522ee470486990c1278607f4138821b01f208fc0318417017a17e48f191f71aaa40dc7a391591e993d162928fde8bf304b427d814e880b2f8c0139465080a4e3c79e9457206d1016a3295091e7e2f8ca8483f12b0247dc9048f550bf23d14202546597c6450ca32947f23ee5222a32cbe303da009c01d806328aa07f4a7f90b2a2872f8c0139509010e40e407c821b1aab02e41488f2497c74c8c8378d8d17bb136c8698235278654248378bdd2b1a361a5eecd8b0b3a3624ac385ef227a450c6c744dba0de00ec26d93f71aa9136e83784db1b0641bc5ee44dba0de136c6dc947309be2f8a26dd06f2a12361c26d8be309b64a542f994591b612f8e1e3948b25912f766c394651b112eb65ee8bdb058d2eae5f18be1058d2b9e5738bab0af22eb2ac8c0292a55563e9358d66ab1355dc09980f0aa1349cc8379509082a105c1e284d12b12563693e8d54ab133604a2c8d86ab0f4ebc6c25509ab0e49cc837803b2646026c0a295091b1236346c194651b0d5426869823b24e641bca8483c71b06361cac48d80a8e751cc6d4558b87e20fbc6e8558989ea) (ReplayFast.packedGroup 6 0x86c21886890dbe0e7cb23855f17422e745cf8ba316761c9c322856d1d1d2fb608e847e97cf0c3c6208be718de595462f4be798820ae46168405056a054c187863d0c5618fc8378bed2cae2f9c608959124e6105409e853f18c610bc1e496471559595e1878c4120de59545f6cbed2b7a3162a30cc2d2b6e0784a30565580820f14af183bc988351a462045f38a8617ca96ac289051a11cc96a56538ada2232b28c3d314212b9e2a2843915cd2ae62928ab8a7db011c9f6564f81ca053a615c66918555936a2a90371d99592e125809eac93167481d546180525182b23c521188d259e1878c3892bb25741828966ac8b130488b564387560f8cb1e56418d4e437aac2d58501ad58fe1e480d6ac7b172c29f5543aa864d1ab1dcd851e1e0804764563986e61c32b1bc3730e860e8a844c10d211158d634f902e9b3f367c3568d9a9ccb00a473248c99192080c6b5532186e20dbca4043e987d24c82b19c3e707c20092b18c7150f8517662ec88c8ac5f0f9c24f4e6583ae399283dd07b2c5e04546b1562f820241eaa08c2c3282158b664a8d99039235b2081c1070206372ab15d3f3099558a640087df04be1f5a4cdc46f0995246e2c49352922315e49bd44ad88da1262253c4ad094e246c2528910894f129c254899aac4f026c124562586e2053aa85c36f037252eaa42c04b29094d7e8378dd89d5b10148378d4a9ccb05ac0cf4c578cae4f2c9a84aa5a6be1ae24ccd1011e3912b64d18999095a244a54dc66f0ce21d3a54cc5330b31297e52f8a990e5a1c5c54d4a99954a1ccc54c4bc397863a440808f929787045c07f8eac95eb45342ae4af18a3e2bd45784bc181fa399257ac5770ae6214a578c855117e15d44584aed95da2bd45e18af117812f9608b820d0d6e542a3bdc77b17e6045c5f2477b822a044c62b444b808a026a0d8c3b5089506b60d881ac85db1dec17650218056021a2f0c3e5099e40842f0837d09fe1c2ab11c5a707d5588627781151fb9587e26085e4a4f701c41ef808108b249eab0ec8832499586e8378da4a303167c04e824327564a0404f85e92016171a1fcc03907f24602b0cc685208619442e356178b3e048c236821f011a47142e55615827a2ea29a0c03b013a019403395b9017e4d020d6c1ad0049584e248842a8c8f191c2b98294ac231a74384555988ce1b44aac503180ee40c2b07c76b0136010c226560d85c6547ab05c49506921b92324c649240658268fa87aaaa7b54f48d986cd0a62173aa9ec5c90b9614c4295953ca547581c76b92a319c5581eb038f7b038a34a2b03c1c703923412154c5470a920aa2b02d0bb1e51580e1d383d0ac0315d4afc55ff8c7618d423c550baa020f742404eb18c4a18d429f4bbf8e9a141a28dc02302e218ec31a851b2a152bce05e84bf029d2b262b7856715912bc62b78af095df04f409b8eb095db2bb45df8aef0ad22bca5dfc5770ae22efa747ce8f05292bb62bc856d0ae62bb2afed28f05291f1e2c290a28507174c14143b9919600941dc80cb08990a0e141861b0f3a1f1aafdc04f01a955062a083752a8157e60bc8eccabef0aec15681f0abeb17a42f281bb0abd57ce07e866aabe34b0cabd55e1827a5782af7c65b20c157b612380a0a517107c20e80f4a1b3091489b4f038f2e1e6a747d28f0c351e16397830b071a1e1474746c18d221aec94590d88d7f3c0c7f9461f8d7e187c360517d8afe45f2af5c327062a2cc2464c8c91d812cde183832106322cda689cd1328f30714951c1cb1d99344e68981c719b941ae951906aa2230c44888420b8402082a0dfc1d9037d4f2603c93c8a5b7085496d5421837650822edc3ff0bb505b6297816c85db0d9c17648f9872e23e29b9c00723f14c0610c92e4a3ff0b549b94ba581922e9263ac30f18e9478603c91e0a3cb51e49804e0787ca47fa5c2c69d07d52e067039367013d12be5c08b8480a3479402843f587ea12baa5ec4e708fd46068c085e4a4db0fcc93645f38be652f2af4c4ff1e4141ae8358f24abcf02244b155a18a5656820b6c16d0aae56faa90d0e10086090ca149520a343438402391a0abcb08942e4492b8a8a24aaae3c883049152de2a891d325cf17944419116a41718ec9734ba987fe482a024c04901520ef406486e8974f0eec5e29178974b12f48bc4b678d5a1adc7944b65857a09225b1cb6316ca2d9c3978ba896cb1c5c3918b6496c72e945b18719174d176610494b687ef17bc2a2859d07ee1762770c37d0e15073e16681ce9da73b4c770505b802a00340334bcfab72092a5c9c71f0e6a2e4a4dbc9b72bca416c5e795c6abcb1c6c391871716f12f3e39a871f0e562f3aaf1c2b90c7e1122a4dc27505be526a6bbcd770a4214946bc55e189be0582aefc6ef11dd134e2ef81bb2b3512be21c84d3095d5776a09849ca4c704cc93155db844e2beaaecc2af2b35575e0909118a8974fdc0a29345008a512c04f55d5819e233aae9c6550d1557460a284caa42f11bc23883e50dfa493c2e485e50d9a485aae7c2272b9b1b4c92755cb8972105aae4c1212655520601d80a08a3306dc28c855e95470b8c329874d0d111d863959480839f025c3b081ce8c63188c3184a7b8c7e18ac2144a5f95462a8438e8a948613297c1848a7b14e20c1c5394a7b86320c3453d420b84163c2205fc0bd017e026a4c7cfcf131d)) (q (ReplayFast.packedGroup 6 0x58645694b25ad4241d42f24acd823200ac00780090a6616fc3548acd183a31ec5ff8c03164931ee26894de983b2b3431f8029001e002429985bf0cb234a4b31965a959b046431f8029005614cc3548c85159a31ec7ed8b1d270e3e9258ec009000e16fc58e92ca959b13448c58dc52a06373208cc63f005614cc5668119183a10646dd4c1d8832462c7e04119959a18fc0158533061e046460e91311afe48946eb51319b8a35feada807c82331aa46bf8dc51fb60fbc03e81191f26101c36984e11fc535fe8c58dcd09aa4e52642cd2923163282604c0090b7e4b2c9448c08983b0bf42df8b7d0bc9302600485bf18124b2c34c930c96ff1d243434acd85fa2b349b78533183a18fc2158a0e959b18fc0c98acc96fb19cc00780090b7e2c961f58697164711bc9864b1dacbe0ef258dc47126192b362158acd16fa15e45bf4ae3924632144c2463f832618fc5718b1b15a619cc29786591afe10444b39135001216fc8984b1b963619cc6bf863f001e002429785bf0cb20fac208896722692c6e6bf863f0d8e1b4417e800f001214cc2df83eb082217942348967164a4c3238ec71d16462c7438d8b1a9aff003c00485bf274132162bc898698e7122424a91c497a73ca41028f18964b31cc6439409190918fe32c85c50b7e14cc00480290c7e001c29795572cbe44d433993e496471c843998b248e3b2c7c591871d16312b8e36885330b7e5862498c943123a097c49842fd8a6616fc2e2865905fa2aee014863f975a18fc5e942fd8d2a19c40cc802b001e002429785bf0b8a19649868ae307d611d417e9117232e44d4462837d0dc60d4c07c81930b8a09e400780090b7e171403e91af005200ac2998dcb193a37146ca861115750bf636986d10e7e04c417e83090cce01f46bf55b38502305e4828f0898170aec2af88829813002400383bd0842474a571c6712c6a0faa55dc1cb032624b231fc04f04aa18fc15582b7011207e460b8bff03962aecad993470da610c4605861115c52aee31f8abb0bf618446048c0b298610c455b4c1780fe56cc9a38c16acbf19d434c965e8b2f07b42cb56cd8e0e17a2b65c53d043214dab64c2bb0dfe1572b63c041037a157ab62d0d526ad19f6172867c859f0b3c32356c3870209a49cd56c1822236529f8c65f27e15afe08681111b4551f603c803d28f9574623995d0ad7b197c2439654ad770dc41b7809ead730dbc13a83a2acd309d4b34478b8c3e4a4404b4771812e1dc4800475b8eb61e2ab5bc72f04d20e32abcc0c92af144ee2e2913aad6b0ce462056b383164c4ab58c2df04ee0e72b57c2df04ee0e6ab56c36107195aae16b833f07353c0e2ea81ab1e06186ab54d08f0b9d5a9e233849ca3a347441e04d5f821a357a8ebd1d701415a9616b833f07395a8e33981bb058d50be86a942ead4317940dd85e8ad3f086c8bb569d8a32157c1d58024ad37167c2f25699821a57829d4d4fd127d232686981af2751176646485d91b1523262ec88c8ad2f167c94390df226a40c2b4ad68b206119f60d7867cad27088c2e7457d8a4a071c2be45bd8a4216f25dac46b0d2e127a5d9cbb3176a1cac5b456918792104aa18d1352861458631b86250d4a4582b47c2b1055a054ab46c5bf07d5550e36e9542ad1711a41f395a0ad1311d4986568787c6089c05b85caad0b003c81c40b78d921b6486f40a7814e118405b50c38d2e430ab41c2bb055a07e2b40c5cb2cff1aa4240567da78e4d1a974c4c325d159ee1b88152acf30c041ab56778b3e58629cad39508f959d623980f0aa334f14a8c567380820f1c03456718c26181478492731e4959be1018f08acdb0f54984538580620fcc9c2566b8842130423c470b8e861c2ab34c2df035e07c2b33c125246d599621f83c0acc711bc1f556618a6255542e5565f88424c32b2ec24d049600ecadc555989fa5562b2dc04f019e10bc5075659ab72053ab2bc03122e90efe0258559077d595620e842c974f15445d3564781760342aeec3970ea156f62cf93ccab5b02e40ba8050a303105c20a824324ae4602279c4ed09e556461ea92c8aaab1b24320551984325552a7cc243037e078c870809f04fe001c00a9518a9a74114021827b285255a2a30c07129f12416479890504d223ea9ebc37d0d2a493412786e317ee1b8294dc73b24991a1e1718686a32f0dcc88b4c63873e4d5c1b680f28cfb0dec33e4c578c9a0c7404b42dd85ba315a62fc34127ad312e19f9328988f195c8cb4c4181c60be2619c65705ba0a82065c0cb253530ae05d921c983b411c29d86510ea91dc63c987709823584484d85ca981f009c5f8c1ed29a52f9e11381270dba57725f0c12725f92f7e1f983f11a9d2eb615c87f9055656b25d1c49108512e8615b82b505560ae45d6810117e12e7608a80fd18392cee2b989868ff3259c3fc85d1185a101459d8633262e2e746078ba1263230ca5d0d06f17fd2e763fc8b3b185a49cc8bb81fd189640dc6234b3b985a0aac15c83c903da034403547f9861e30e420a8be7185a43dc31f862b08522cec31e82b705560ae41e283c90abe518429e906f0ff249cc6158c8301a2226e2928a1e8ff330245ff8bdf180a149420b859f11361fe4ad785e496772cec8378be096772f9c616896721ee10042d5863d0c7218ac15b82b5055618fc14395912b7a45dc85d93c30a7e) (q (ReplayFast.packedGroup 6 0x15e445b482f905e15e441650df87ca490244fc2b9113d229e1b988a6a16b194ca814a8186362a02464c40511912e861d49662973b2e745d04d53843a4d2a627c6712c692dfe2028cee86430c84af548c78e96582a0dfc245037d23063288b7e9177108497448b586e65282385c6a90e151c06a6b8700915711a49f1489f856253c20eec1e903b9224ea98912c91130444059487589fa42d2438c1112251216e1f2941e8f8f0eac1d387c690971c2c404484991122032385c27711561c2a3f7c3ab074e159442a855f11711c2e402883305c619bc44483ab074e1c2c627839f056a0aec1b9836d272a437c8ce887110ea158c32186530622224c3e488568e17216c41982e311120f8c1f0802106061fbc46087c90b0616248ce868928de190c312885706e658dc63d870b0bce09cc8378c8b2aee354c0bac175109e212c0bd884890af230c42b88bb116a21c42d682cd113305e43b8485b90660b8c9fc827711321cb444f4825904a208c18b885a904b0cac18a8824906720cc3f548ab8e4e2002444c8891012486c13b48a787c60f8415f836d2c81228638d8717118d222613b88a711421c5c44f4833870209dc44488331142229e1d494de906709dc45388ab258e20cc13b872f113d20ce1d486552a6e20cc21455378752124ca9b538986721ee2579c37f15e531ee1bf9388918331ecb0148ab81f209dc1c088c111562222460c2770e5e10ac44f48ab87c20ea4a6f849e914f229c46087391155229e3978731114d4b1e9638276aa83198429f55378caa10a2a9ac3ab0ca614faa81c3ab0a6e14fc2c593ea906709dc1f083a91066127c395882f29bf1954217546f8046003c1719536a7cb0d0c81a539587c64e061b7953490bf16b442f4af1915e16cc460460195e218029b6c3ab0046003c06b85370532066a99fc00f002e0e9c42cd4012829074e02783cc839b074c15281cc82eb21640ba817710d12e8e32d8ba2849f0dfc127532987c6162c2e352c78e562012829c2af20a54b1645c857311593f9e1f183ab074e302a42ac8551fce22fa912c5670ad6214a62bc6710d2a437a165c2cb18ad486e38a88049fef194c29e4fe78ae2214a782c5890fdd313e1f183e105c6313c1cf48899112230445f872b1101222678288890e4e2212782c7350e5e231a13bd06f04ed39b685187fc9b4b0b7cb5c445187520e9c40284510f964b143f9463f87c218fa42ac56d0ade21526bfc1b30ac5317e3fe85d3101909de13b8d8e902f044c408c1fd00dd175e299822884ef175c13b8f428baf175c40887eb001e40e404391f3267920462eb9685043e089c40b8f188baf175c33488108baf175c007808720724cf43f545d78bae317c9968f2898bf19a41c28f188baf204478c85d7102f0e1479445d790223c642eb800f102e317c69b93931fce049c0434c5fa91e33fa40bc5d7074e3ba488f8cea9023175c0079039010e105c10d80f909a23ca44088f05228649ac77d81231cd9204679480cf0522204440b8c418cc60a8a439d4fd1afd175e2eb8f292382049c60445d7a38245dc2eb933d24363c623bec867062221ca2ebd17703fa47041f183ab001e005c1d3866923e6407406b877d04e2428ca3785e71eb2175c6d2477d802e003c80e830300c6411c9948f5901ae175c78294fd0c0322bc42785791161175e148852510d109de00786011e3247cc3008f190cd2180478c933f001e40e4043821b1e5209dc62093950fce1fac62f96c50fc647e418886e5101109de3008f19001e40e410d8f2904ee1f9c91287eb0f964b1c170877c84ef180478c800f2072086c7949381010e100413b87eb26da1f2c99487e284ef003c81c821b0f7220343ef8f2907c609dc1b688010bd255043c785d723f220247f486b71fed4db63e98023001e005c010815b063a1fd49b68808a703003c81c821b04e61fac3e593290fc60c1418e87e7270220229cac00f010e31043f3830b060a20243f186e5053a048c86a533f801e005c04d90452072021c33482732d6a086c3f587e71e524896185830510123b443f14c8b801e40e41a280868c03200430683a70c02322c7dd46018c1a180464592251fed322e12a830f0c02322cb4383a124363ca2912c60d04aa10041f183d9235239728f8c7eb10120c743f14c8b87c6322a85ec6cb093d369678290371e0d35fe2928f049ac747c46ef4c8ba50e322a642c3a7079a1fba082c59d29fa16da053c105014d31ee0078017267d307632c8536981310ac3f8419580ee11c4b114185830a06540124bdd856242f258ed0bf1b552b366ae81071b6d2a265448a81860a0c74540420f9d9a083c1068da4957701e423691d28d3318a45ee463f804203c419c80f685fb10ac213429fa4d6358a0ccc5331b11064e157829f2621046608c8acd0cb217142df85330c7e2aec17e86d30332064c0158009000e4b2cb2f83c117fe04cc3398b1d0d32417a08cc533023200a41e84acd85fa1d2c56642fd85fa2b3620b8acc8d331a64b4448a587de2292307c60f1e310bf631f82fd0a0d2df6592855a959b0464014853307a90bf608c8029001e002400385330b7e171432c8abb16fa0fac1e884b5078104660c98acd02320bf43a38ae297ff043cb5f4b1d861256ca17ecacd05fa064c29985bf0b8a196455d8bff163a30245924b1d8a5e14cc58e855a97ff) (ReplayFast.packedGroup 6 0x1d86007874386721bee043822c8ccb0fd40e6822b0cc91a4e432877c8ccb003c81c86178c2e1f6a30cc1ab035e07341fa82df03e61594b3488090e161c4c1f1800f002e18642e385cb26521634402806518961f8c3328303065e192434887e68ccb0dbc007801700ca2184114461985be0dbc30c8c8b0735186611687a88c2f3c94769929924fd0fd6404870b0e260eac1d3817307ea162c0c78191100220143ed87e3064e05442b2856d1cd90fd61fa87ca8bab19bc338875087eb0b3c1f185c718ea06ac0e683f506de143a294cc5f1001143e0d783e3002e589c87a92870cf90fd616783f503d232121fac017059e0f8c2e38c7503560fd4337867d013606bc0e682491fce09321fac2cf07c6171c63a88090e1606ac0d781cd002e1d44338837d0a1d0b3e404870b035606bc0e68017074e105430c83f507a2163c3a8867106fa0b3cad4850f8cfa589a167c801101206ac0d784150baa18641d383f507a215942c6858f0c2e19940b9850f031614a4325870b0e261a4c43e888510ce40043c882ce8d27192c4fa8693117221bc18e87708d27192c3858713052a1d843d8886b0f264002332c1730eba062c37d85ad0a51185e4008415074e0fd41e8858f100a06ac0d781cd07ea07c41648809082a1c2c1d383d10b1e0f8c2c685c7225a18643a8837d0aca44f420b84ff08021c4c14a87b10f3a199482687110ba20a9c30b4665835606bc0e683f503e20b641558809082a1c2c1d383d10b1e163430c875106fa19c41d583a90cca190437c824a8b671c2c38985b287eb186420b88090e1613fc0d581af082a17542008713039a0f2403083f503e60ab416482e705b21d4443486932c7e4f9c2d587110ba2207c40287432bfa185a3a1c56d10391a4e0d581af039a10541e483f503e60b9c2ea841710121c2c27f83e30b8e1e143498743117d1e163c287978ff616b44004785874e0ea42238fb517563faa3a1c693116e15a445743f5882a0f2430c81ab035e1754404870b227a105c27f81cd07c6005cb2e92871106179437c96270e8204d43a1932d07ea1e140c895828f0b0eac011800f0752068ca1192fe87eb05cc1d3818b031e088c37d86930a5216b47da8fdf07ea3faa3a1c1e502e610541e48619035606bc2ea88090e1644f40e683e3002e1d44338837d21ea0924b1387430316063c2e386fb0d2614a42d68c831fbe436493c8eb88e871ee4404870b227a0f8c1f0800f004240e42e5813301ea1d0c333882c8e870f84010882501ea3c9433385b110451bee45b8881117e22bc431886c8d274b142b3856d1161186620b88090e1606ac0d784150baa07341f1836f0e8a179412545d587560e9c834436791420d9c34987bf240506ae1f185d50bd218640e68809101a1f7c40087fd0e161c5c1b487c50f2e1eb40d587fb0b161d44402856d24061f8c14381910cc2590c45396aa8b17162c3d945d590121c2c2ea87450e86217a32acf0d046e385230cc3ab074e35fa2eac8090e1607341f18023001e005c01087eb0fbe200413086550c321f1c3a085e70ffa105c3fa85d51eee138c7c246198fbe200413083610e161c4c1f183ab074e201432282d30df6179c0d9855f0aca161c2c08295251e186237dc2d30c8a1c2c389917f0fce0c2c3c2838d0ff61e0c9dc87ad0ffa15b414a46558fd620041308bad0e1619c41d583a90df6190432a84bf0fa6055c3e795290fe1195638587590caa1fc2834c5870abd3fc6996812c9e070ac416081f895e30ea41d380c9089d22ce02783d090d31934322886e90c715a43b048619916437242fc023001e005c010845090b340e43d4c5d90fb516ce40287e705a60a541af830b20d21ea2228c4510fe914a6459887b11621d84434450f90661c4c40487fd100a1fec3f587db0c8a0b4c2d9850f052a1e4429447b387c60eac7fb8653031e172c29b475d8eba218c42f88608ebb2bc42d885af116507360e688090eba07b43d98c848c331594400870b0e260eac1d387fb0b2216b42b185d10c311ece2b2870b10021c4c12a8401082a16342c785870ff620143fe85ad1e0618743ef879b04ea1eb43f582d30c8d1d761d3875d2a0e50523aec3a70756073485187fd100207843ae856d0ace20147fb87fa8ebb07340f083a70756428c404880107c6003c3ae82710fb640e42e585b120de37523aec7fd10020f8c00787df0bce17548378dd723e6035c7f882a78b5a1fea0e6c2550fae20240e68283900a20041d391ff0af21ea486482a72106013c642841505060f42153c70b0e260eac1d382a7034e06a490d87df0ffa203457b85d124a90a0e8ff87b320fa1ec43ce85790c8a0b5438587130802105c20a8e8f0c3a13fc2e885ad0ff615fc62f874522fe1fac89487e6839b1c2c389825510b215944008177190a100420b84150e9a1d042c187eb101a0a0c3fe41778aca1f5c0078017009e019c2c485830ff61ff432585ad039a05dc0bc87db0fc61d740b993508ebb0cfc19a87eb0fce0b441af8784839b1d740e64859801e005c1d3885926a61f8c3eb8023001e005c1d38801082a0f44031853b0ca61fec0d09600a4370eac1d381a703521f7c5e387fca25b0eac321864b0c8a14fc458508385aa420a432c31d06162192841c1d1210647fa894c2d106be0c2cb5b42838d1e0d8c1414ff787563fda3f7c7ef10aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5c40088050fc64dec13287ab0fb61e9404b8c8b068a0cbc3e780f50fce422423d9110812f01943eb801d100a0b54141880910d21f8c0ba85650e161c4c9bd87ab0eda0b3404b8173100209943ed81cf039a0b3c3f386910c9217d430683671e3a20343a28416859f1c2c38987b9101a08ac34785ab0c910b3614180650fae200413287db039e58a41b787e3101207341f1801706060b4418887e70f725ad404d96272d420932141c01d03bb01940d5c7d7050620220bac01d00ca06ac3008023001e06840ba8ecc8357007403281cd07c60f841d5800f002e0e9c0d581cf10121c2c0ee82cd00c60b3c2af855b05820aecb5086fd013a218486e87452cf60d2c1b1849d0c7e42241af42cd83560b3403281cf001e005c0ee806305c207341b1839b06de58a21b1c34506950b36032800f002e077403383a70796003c043806503561c4c0e7801d07c60eac1d384170e8a2c945be8809100220143f1880d05a2317c0a8868f1bae44fc32441ab803a019400782cd069607f40d5808700fe07346cc8801100a01942bc87d686bf20bc41041ab80ca0b341a581cd175a00741d583a701f20d1441985d50ea206acb4388111b320b3c2af855b2d920b0404e86fd02a634fc6cb813d106a20fc2bc884283570074166806506960d1441987590ea20ce407c81fd039a0f841d5801700420e9c06b8537265a1894153835f01ee12fc92380bd06fe054c822809d178e06ac0378d9886bf007441982a70eb21d4403281cd0756005c1d38af301360d7c167855b0dfa01bc6cb8d3f0cd6355a1afc3a71ed23a148e58e2886970f8c2e5936c859b0b3415342d190121f8c19487ce859b0734784801d00ca0eac1d382cd059e157c15d90dd23e10b3e42a8851116e15e445c42cd839a3c241d391f121ba0aec9ca8f8920ea43741b98528854f0194007801700c60776b018415282906ae3f7885510a10076032801d0356194c007801700ce018c2c4853a835700740d584150b12580a0d5cf052829007600e80650046003c0d083e30b8e07340ba81d11db505d603281dc803b0194011800f03420f8c2e3801d060607340e782e3101621243a68175045e021c62881ab03bb1f5c3f181790ff506ae1f185c7035607463cb880883570f8426580170046003c0108eff101a1fd40d4c4a90fa505d60328023001e06841f185c7039a40e43ae8616803b01940e683e3003a172c9f590b503521d7420b81751db6073c3a6884a803b20241f181ab0352105415385c7082e13443378065039a0eac1d483a70e161d043a681cf175a3c240ee82cd0c82190c33f9603009e00742ad885703a2213c42892250b5a3e1a0e8c2cf10fa219c56481d0859f1a3c385871305a20d8cb5b877f0f0243243d292550d76174c2d688ac803b0f8c007801d002e00841d396a12d3a1792166c1cd07c60f8400787430d4d0a9e2c48ff683bb1c2c389885310da230c44082cd0c9a1a3c1b1838d0f061e043b787a5012e1aec0bc85ab2a6a22ba0e7c7d7100209a43f541a980ca003c00b83a7190a013c03383cb0aca1624404858303521f5c3f187fb0f2e1ff4166864d113106a642988af10da22dc0bc864b0352073a0e8c1dd0c9a0b3438588ad114606a43a0874d03a2215c43d875f06c61e0cb5b41dd82f216b476d41ab80ca008c00781a10ca6005c0d5933f082a580c29d806283570194011800f0342005c2c48067082a3212032c80906be01940d5835f07ea20220d5c18f0f2d0196032835f0b5620240e681ab04660fd20d5c06506be16ac0e6800f045640e2032c35f0b5620241d580650c5614fc3cb406583ba06acb3481af039a0b7c0f9836f001e005c153858d0a1e0192153c8090f2e0d7a0eec35f101207742c5879683bb0d7c2d582cf10121c2c0d581af039a0eac1d38751178e0df415382b9055618ac0f981f10a7e1644030830f03ba149c40d42a7854e0ac42d8834b06aa06ac404870b0ea20df43ac835f0b5606bc0e680170492026c25f87848b6320241af85ab039a1d841fac3f510010a9e0d588090e161d441be85d5035e07340f981f1054e0b1a1fac5b10fb50a9e404870b03561d441be81af039a0924404835f001e005c97c80bf0b1a0a9c40f434b86be0fd4b59834b0b56062c0e6800f0df516ce1d5954087eb0f8c1d5875d03221984b1e435f87c619942e385cb06be0fd416c817c87eb0f8c33288090e1618642e3858b0ea20d7c3dc8693059e0d7c78e81cd10120f8c33285c70b1621a430c86c103561c2c3a8837d0b9617541fa83a9045243d428786f9214a449440f88152ce216ca360c28705120c3c3498f1c86bf06ac404870b0c320f8c33285c70b161d441be87590b9617541fa82cf035e073400b962721ea1be41af86c106ae0a2428787ca8d830eac1d482872b310d7e25f83a927120d7c0f9896721490d7e1a5886906061c2c38982b105ca053c06c88150fce0d7c36046658c320fd4404870b035606bc0e6800f002e19943b882b1055a0b9c16c87510eb2589c25f878520721df41ae4785839a1d84116942d06ad1df607c8619039a1fac40087db04ce01f46cd477187ea07340078859035606bc0e683f503e207cc33282cf18ea18640078017045a021c09387710b1e019482782bd0a1d1dc6404870b0baa0b3c0d581af039a005c3a8875906fa0924b1391e90a09) (ReplayFast.packedGroup 6 0x21f636e969290f71c4c285486f844654ea436c22325b921ae5808c9e90d3002c95a48098b462022433c615252906de0db969c90cb10842234863994a10146a74861a18a04d490a485f8b3e530c9e68f288fe71fcc728485986fe57b242bc46b07d5215600591c490a758ec03f485185224c8a206c6090819213e8b082fa9097048c8104849824611b4ab7849d0b8602348e2484381e2002c8fc483faac2471241ac40107b2383a419cb011c4d20be1ec8e2a905b049c8e0482581120f62411cb7f1961208601393ad103f04b4043481d879e248a09fc13f2429206e65e91c31c11205610181ff1e4920463fb87a50dc61534908480d87b232b2404c47107d520161d087db12d120068938cfc8ffb1f6c5414015802a00f4a85819a8ff7101470b47f788e2169c1f547f3880a34b23f8c15108ad0fd68e091f71fe10e3616282bf0296424a0c2c59f07ea1d0c943838d253a06123f7c4f909c6374a3f5c59f23091f9e9b990e08fc7167c943835e8fbf033c46e47db8f263c641c48f088faf009c03a920d0076434c12590f5055e06d43ae8062835706ac2ea47d380ea1a423e7d3212d5d1f2e36e81272d4d1f1ea9c88928f8b386c2028f128f7f3ac489d47b3849217aa3d8c21b02424eca3d5d38f1e951ea6121849a8f4b1a4c3c8479d843e11423cbc54d2b7d1e4e1c291228f234a1c81783ea8f0b045c0808cc6830b1b742e3400f801e06123c1c00f28f9065600781948f03003cb46477f801e2ed23bec00f28611dc600790c28edf003c9d040c7801e031a3b6c00f2abd1d860078c2a8197003c065475f801e4f5a3aec00f2c8d06b600781ac8177003c05d4743801e40c21dcc00f07711c8600791c68e17003cad746fb801e2fda362c00f2b411b0600791da8d77003c8d346a7801e4df234dc00f26091a5e00790728d27003c34b4691801e492a335c00f24c1199600791e08caf003c816464b801e46ba321c00f204d18fe007900687d7003c1f54619801e3fe2012c00f0049185e37e85048c0311ccab396748be7088c97245b3870e25d21c6c00f20625a2c1c645b18b3e46a22c5c6fd2955160627692268a6f003c904920f0076009c859809d00ea02245fb814f05620b1405f835f134114a600790b3206203948e042ff8d4a0bfa287c425261912a60f5951c86bf003c2cf903100ea2fdc1af968b0a9a171c8c284a5ac3a5a6a24dc67329cd11468708007207110c610d8afa88530f343f643f58b3e4eac943854d06bd0b7620384d105b90f8e37e8b2487c347a48eb43ab8432308c98081e3048652221d4c2170486534a1d3c46724710d8e0fe8362871b08a491e4367870e2b2a1b1d4c31e310d7e007859f00ee5a548c8434b8c5211e214ec34d05390bd60d7827103e106ce0d9858120e90b7636893c72ab505660ac815b02ae270a16ac4210846474c57a42d18cbe441a167c29101710b361ec8e26859748dc19b94ca854f003c1bc8bf7118906f611789d6836f003c0db81bd00490a560079117170a1c32142c9a50aee26b2141cb8920ea2b4a13bc0fd050907760239257046a17cc1e041d1a8f23e040e581c91db102de18e80b6839f0834b3741cda75e2fea0d4c1af0bcd05de15890fa82eb54946b840b78c9a0b2c94886ba80cb44bc78e40238242569a00ec2612d59005e32282d32c120a52007c7f103a202dc3f58c09003a003c24b87f0801f302400e83e10f9e126c32d801704ee1b5436286d100461f8c18d800f1e4a2eb420b88010c1a3c72011c01d18121b1436786d507560ea4143864105664fba010c6950ca245ea00bc7f7016e1fac39c8800801f008c010800f002e1fd400e83e107560ea462b8641101a42440328f20816f00743f8865b039a1f3c0d4800f010e0eac1d48175068e1f6c0e78177016e0e8c15f86410d96413205bc34706860acc16f80b727d617620bbc01d001e008c00b802102ed073e0e6802107c2007419980f50352003c04382ab056a0e8c36a8b9c82eb0eac1d483a1039e06ac32082ab02e906ae15982bf073506a600781cd010e00741f183e10756008c1d48017004209540d5873f0e960e5c5d687f10fea20343e788010cb601940e786410ce64a1c84881a8839f0f84010869b0d8a03d433341ab84aa00745d687f10cb6315c40681ab039e1fda0e8c01d07522e8a0e7c01d07522e8c3f841cd803a0ea43f8865b092e10c20d5c2770e4220020d4cc5f18fd019603281a882ef1d2c3a4845082eb0ad41cd40978a4a149c7c340658946129457887f2803b06ac00e935302ea025c0328809100205dc64241ab812e07720bac01d035605d42d581d1032e16ca0bac1cd003a025c0ba8833082e13fc1d383a9088e0f8c0e786610cc6171c7b588951f05073e0ba8833075244f421487f0835705d4419913d082e13fc20a85d5012e00741438065039a0f8c1f083ab001e0ea481c85cb03561d4432b891b0c820b743ae86a705ea073a0d5c1751066105c04b80650e8206aa0e7cd9b1f063df4a9f915882eb0f8c00e8175067e172c196802107c20d0407a8c8b012e073440483f50f9e366c07e8e8682eb007416b828700ca07341d583a707360af415d88a7272a487433086570ac6164c153409780ca1f5c00e8065039e0734400962904ca0dbcb5587da803b0a0c404870b0e2600744348065039e05d42b283e10042)) (q (ReplayFast.packedGroup 6 0x22de45b92b92ac653425e8c07d1b052df68378d4486bf0d7c044906f116d0d7e1af8b7c950f1fdc852902a91bb1ccc543449f8546198c36b849e86bf2f4483792b9075a0d7c6c98e230a6e312a1afcbd120de4ae41d68c09116e23746128c2706be380246ec3ad257230248378bd1116e312c95c902519690d7e1af88dc9897237461c87e298132f4483792b9116e385429bc02700ea00ec34b853697a330243908bd09857197cab6842e97af2f5c8938d209813167c83788b700ea1a44603d2b91e762f5e01c918917ad2fde1d0890c97b3089c9a34bd7a57239d25e8d2b917a1285e50b8469085d2f4685f8f3a979f465c2f44bc7a34a06125dac74308d61fac5d5c52f0a6a5a5a5d1c58314352df695c8f3923162df25cec7f70f212df62d892b916fa3ce25c2c52910412df65be92b9272633ca5becb7d10424ae45be926b1ab92df65c287212572447c5be4b85a572230c2948d8295f7447c64d4037806e2bea5bed3af1a4100de2d5918b006d2c8e00390e095f74ae479c4af5a7ce2bca28dc4790a3610940124af3abfe11e4314853c95e341d412240378b6200da569c70b052929a634a873d0dc522b63ea87ff04d21fa21fac73d24990916ae385e6806f00dc70e8a6907ea49cc01b83ad048a541c456424587ea29a410f82449593209488b434b8b8e1a4c1a586e294d300dc1fa8a6915923934569939319752b4e2cf807507d611648e080f9082e134423f4ac9806e0fd45348ac915a638949c98cae95a70fd401b8a69159244146564ac98b3e01d41f591772382089c20b84d101f211641d6812d0e4211d4223847f0856392c21c898c94d34ae470a4a65822213c2461d3af24f239143908dea87eb00dc6a3811122b2352439092791a7100de01b8077075a0fd420282431186411404e809f000e00bc5329039010e105c10d812d028a03941f585a50abe17ac9c5874504fe070402b83b11a5d29961219045005e10140298ca287eb00dc4618d8b07ea296252ec1c91db529661d6950687eb4704860813522ee0eb41fa80d7045604842158a5d14b2264429294a494bb49ac7574a59a2ca39aa1fac027238245dc01d90c100ee4cb41fa812d0282038430c800f004a018c0c380d105d206647ef93af1fd529469d78dce91874ae479f48af9a263c22453d6ab07360b8c0ccc1a10a322bb201bc0370332087c8d04199a30222da01bc037075a06643a188af114e230ca8349f5964a4f9c412870c914f167c03b82272056209445349a194b629642b98a5c925324b44948573125d246e0e28922915f22bc3a192b9075a022446188dd879e1d048cd48c3a1664704072812c917f109405748afa5720eb41139177079e02240fa8ab50e8322bc6794199806e066445b464b8e421c340a195ed002603ba0ccc3ad03321d04a8382290c951d061d695070e86167c8608417013a12e43a085c711731b4c28347418b3e4f9c592907518f61d046c4842b132626542b6899683330eb40cc8223113b04cc5ff93a28333167c815924f03322c9444e802102662ffc5348a670ada15e453281b314a122de95c8d82916307fc76348afa8f23dcc0e48ed4903751e4b16475f85560adc0fc952a80ab1d0c0ca8b22806f07f401b824500aa1d7c6a68e5722ee206a3afc1fd075a167c69e807524e640ac92786590a7a144c4568b25082e20942f3873d114e1d7a456d2b91c8e32d48e18e0080ab101402a84511af2328c8e18dd4848b091445686691a9922b604492b91a8a167c9a786a91a8e105c26bc4d12905091602a86690486301460394d280ab101495c91810f3a506c64d403789ae4ae44568055006e22dc6fd90331c51015602781f5006e22bc12280d700aa3b6c7c381c9012e24a2122c1fd075a40ac2cf924f104a196429e85130bce091445c90391162001cb1348b9916e35b48e18d98916f00dc02a48af809e00dc95c83ad079e015402781f51daa3dcc0e4892280ab51e402a48ad915a07f445f48ad83fa0eb445788ad22ee40e4003809b116233ea456c5d903fa324c325c8b12181135e26b803703fa192c82b8d4b22ea34fa325c03703fa192c82b88ad1b3645d46ea48ad83fa415c03b83ad0b3e493c1f586a908b222745ff84831b092276815859f104a01dc4534825857641d4441464b806e4ae44128d9322ea36ea26bc4d703fa415c6c244d783fa22fc32581fd25720eb4457905709ae362c815859f0e86493c29a8b250d3e22da26bc1fd20ae4ae41d6889d04ca135c014842b25f6249403088de8c9707f495c83ad1172192c4568d4722ee32da456c0771186415c64e88ad1b8d230e68f95e71b6d22fe69e9177195922e60fe88af20ae362c815859f164a493c29a8695116f1b8c39e8416916340ac2cf8417164a402c92748af83fa33cc8bb8d82913b01dc44e90571b363254456c03b2b72229a44ecd0322ee364a325c1fd075a22b444e807522ee4cac65e80f90b3e192a44ecbd717b23534815859f164a493c29a852f0d2a1aa436986411aa254146a48ba108562272456c1fd075a22b482b84d797a2328c815859f164a493c3a185350a5e1aa43698459189e329c23e84d7193d22b68608135022213ac0b048a7a056167c20b8b25249e1c2c9ed48a3844640aa450cc4f09991db63b691d6913318547f14895a3660faa442c11502263e52440cbcf2089) (q (ReplayFast.packedGroup 6 0x19643ce84592326144c2f3823510363ec470b481b8d52120a271c37f24990d8e2cf92870a6214ac100d19323a506164998935060a24da0bac3d51245042698a810920de35aa084c10920de05d2084d06f181241bc084830f0b3e08048cf81850aa25a6c441869b06c608d42cf8245035e1f540e28fb11a7d0d8e2a8830f2d36167c441869b0022006c2718b011b0d0806419906f06c608049368d4a86c720cc1f7906f021203f498f881b10a62294292935506c6000a429cd9910ce07f4a61885290cf000c28f87eb10a7219c6ec4833906641bc1008d88906741bc08480770df6361a34dc59f250e0fac34d929d0fd51e5e37d853787aa1fb21dec3d50779138e2cf9287233e1544120969b113e0f0438181db2a4e10fc85285930f2e42321afc14f01925642084c0fd021233640848ec90212462c1af91271a750d7e9ce8109231600dc6b7931f1ada35d41af85512d361bf490f86151af50d7e6b68c5f1d990a7e9e78f08821341bc0844277898a0f02084cd85273a139c084827706be05d407e84e3008e14dc0e28d9727ee0a7a29bc0fd0ed6027402385371246249c1ea85050aa212fcb4d453781fa07d40f882e50aa25a6c1e084c522ad138e2cf8243228217a43e08dcd098a56421afd2ef02e909de9c18d3c84034bcc69e417581fa324a084c109006e3cb2084d18b1811040626a922681fb0404202820101fa0404084835f02ea09dc9168e6684ef05d481f827682eb03f46c14109821209dc07e903f02e909de07e82770201042607e85ab006e04246b8925b1b7636dc088915909c509de2028f0c821300dc79580fd8202101410080fd0202167c084827706be14dc03e91152cfa2f0229bc0770df62c046ba427781fa040420282772316214a13bc8711ae5042620280771ada09dc08486fb18a504262028e6302123b5a13bc40506be588476b40fd8202101407e82018a6e2e1207ec101106608042028077207e01f4580827701fa1bec741426facb2026a084c461021252f2100c20124b620cc080840500ee09bc37d89991b2a4e946e2499989de2f442779307053f49e46ab426f8202080492d8833053e26641374bd1a0f63f724ccc613293d08060808405006e080403f8c0890670404202835f10665884429483386be19e64388d8484df1014a24410182023854612810104de2aec33c8e75004e576c03a86fb24e63c7479d813709be43bc7864679984a09bc55d810124b619e407c89992b7a1b745e888330df6313406d962f2722200c81f8dbb0cf63702419cabb133256f40a6883297a3399c07e8d7090672aec41980fd207e39fa419cabb1a8a35746dc81370fa2474c26f8913090e243a33cc10117a109be080867904de49ac74f426f84de04040118f1d021e040433c8e4304de49cc7b8872100463c747df813d226519e61378027020220cc33c80f92b4e019233ccc250b3e19e41374833820209bc0118f1d022e30942cf867980ea4b2c22c90fe84df040413794cf1b6d09be0808c2524b609bc8c58dba84df0404088826f00fa35c2137c26f094600dc2d584e3a1fe117422f84eb090a0b3c271426f822201f4080826e89c713ac059845308ae029421e867b0cf247d43c4426fa2b236e2080cc2524b6351c03a9273004e4aec0808abb2bb61bec70d883304de38146f08dfd09c63aba137c613038e2c041378f2082034aec612859f1a8e01d4965845924b639ac7268eb91be20404a5e4eb9a4b6167c03a92cb08b2008c7198e6d822e52f2735cd47257649cc73693a51cd53abe09c90ee9cd738947358de49cdb49cc3908833289e317c7254e39826e04f47344d47984a351c55d92bb1cda38e4ade922d252e378271ccabb245a378471c8de69cdb4aec69e4d47a576351cb108e169a8f4aec4388d469c73044c9544e23a3da0f02612cc25006e388c95d8e3900ea167c37d86431c6e37a4735c4ef02023f7271cc03725762c0471c4e458522043c5394e23806e4aec8378d429ba70abc1cd4d9b96023d9a100c2011b01348603f8dae8047009c0114d1380fe364264acec51e3607fc7854c8b96023eb23fec3a10a161ff2642d2bb1a85320e03f8da098f7167c9658af50b8e1b0c28dc51b08f21084a424c758ca61a2a62fc613243d263e281842b131d315e928860f8c26183a628c8bb0781313e11485ce98974e0c7d24c27a0ea17aa612c0371e5508061008f0a981300dc6c04c0787de0fcc71c401583c200a400a950c97af167c90b83ea83e748d46b0406d80da02ac01241ad835a07ca2d8c22327d10fe6349907e875b173c91e922086bf11b43a1403786be0fe43ce927300ea4ae42cf83ad006e4f3434896171c2a4ae45eb43ad875a4ae41af83f90f3a38521d6c3f906be087c92780752056196412a8bad0b3e14ac3d29273075a0f342d893cd2b9e2df6282842b1f9e2dea2d8c3f906be16c493983ad15f70f3421588b7819e283a2d8c3f906be087c92780752056196412a8bad0b3e14ac3d29617180d0fe61af92b9075a167c45b821907f216c46a280770486484c1d5803729861a6c412918c87f30d7c45b92b90b3e2bec9e6803716fa0d7c45b859f15f64f3401b81e304324b94611834304f214ccaa2919d29620fe25bec3ab16f92bee95c955c916f4ae41af88b70b622bea45bc35f0b3e22dc9e692b9299d2bee6a2840515f5) (ReplayFast.packedGroup 6 0x13e498343bb83a204241878003044e06e418d859f00ea03f401b879d20562c941e7870b0776449c71b43bb89de25fa1a5c59f00ea0fac113924f0db21e942ab961f1ec1074618780030372042411381d10637167c03a83eb08de4a1c54341d18212167c03a81b907d61fdc0018227061e03f492786d90f22155c2f284c107aa0eea0dcc1090006573c01b81d103723e8c7d5829f87de138420341b983720746084804b0005042e2cf855125cd012e03a91d32b9e089c2cf902b249e4b9c36c85510aae14f2001c04b000600dc07e8cf08007012c01b8f2d02120c3c0e8811d0b3e01d41f5846f0fee042c025803700064a1c85285c710221b3414f834b24a2185479b429f9c4256ec7204003821200dc025810b03a20c3c08e829f00063c2c9e78f308007388471d8525038a07fc001429f9c5e0a7c7c8411d8b3e01d41f587f7043e4a1c08e41d1809600dc79681b9806e4e74797410b806e012c07e8cf1006e012c796810b038a00dc084804b061e1e740dc8f1b0e8611bc03a87f708b203f42cf81d1250e42942e386a9063507460fa881c821700dc084804b0f3a06e478d87430e4211647b28e7d021652f20dcc037009603f4678803700963cb42cf80370212012c3a1879d192a06e40e884b508b2130a28dc3cd07d9130e2778117038a000c28f967f0b8d12d67c68f21295a3a320e8cf651e12029c73e41b9806e012c3a1845901fa06e468b8e6d1a1906e6025874308ea11dc01b830f08b2167c0dc9287214a171c35481d106362c047d1431b822e13bc24041d190e23e320dcc04b021200dc3ce8c9501fa07d41e7891b1ed21494433404b81fa20cc08481b90e420c6c080804b061e33d40e884b509e633fa25accbb0b0234ca1a5c5811e310c6e07e8109037201d48e98721008e14741ea92c909861daa0dcc0fd106604241a5831b020207d402581b919f2071c309892c820301d48e9859f02010c6e1a5883302120c3c18d816f80ea474c23a84770b3e154494392e7214a05bc2e3431b81fa0c6a0dcc1b91a090d9e3dc936305f505be366816f23250d2e1a58366877b167c88990f886cf042403a91d3008e147407e83d5259222ec3b5434b82120c3c07e831b001b01d48e9847508ee50342cf919f0aa24294123923d0b8e5a6c17d88a5001a192a18dc4f50a0a0f544bf400d80ea474c452859f0b8a1b3400641b9a73a341a08ecbd70969012e419811d0636012c084807523a60c3c07e859f03a204040fa83d50372586456b8ad50c1e22647ac84ed0e362b3c3858ada83a3167c943807523a611bc3fb90e30dfa1794b508557049219041b786cd0ea2194c2e341b9a8f24a8c0e48f190b0238a2025c31b023a20cc084807523a6167c080859f06360474419810900ea474c07e8af50b8e1a4c23c84210096001c1de404b80ea474c2cf804b0203467c2a8851d03720912025c07523a6167c0fa8af50b8e1a4c28d804b048a0edc4919479254607240e881011c510c6e07e8833021201d48e9811d008e14740fa830f0b3e0c6c0ca836306ce12d218dc07523a6011c28e859f15ea0d2c2e3923d01061a4c23c8629083a0a8c40d831b1249206e47b890302f223ca28ec5512d360f0434f966a896b1724842941286cf07d41b3947903923c4a1b3c1fd07420d9c28f800286cf171c3718651125a2484494892f0e6a3d621b1c10900ea474c07e859f0dfa5a6c2ab8b9d0d9a171c329874f096a56421a5c04700ea474c2cf8af518f60d2a18dd4790392206a08ec109061e20cc2cf928700ea474c23a847708e603f408e851f214a0c6c32c85cb03fa147218dc31b021201d48e9859f250e0c3c08e88332326144c03a91d308e6167c23a824505821124a42431b9066042403a91d308ee167c943830f08ea0474852851f08e60c6c32c85cb03fa219a18dc10901fa01d48e984770b3e4a1c1878475023a4294b369192823b0424187883306c6167c943807523a611cc07e85c7247a07f418d816f23261b34a5b851d0a4a206c08e889924a2393208ec11d270a38ca18dc59f0212171c07c807523a611cc419830f01fa0034366865d133214241d081f506ce07243078acb15d22b0418d955086cf0e8440d81c502223f8c44c83671f25206e7bd811d1e110d8e2cf9287021201d48e9847508ee11cc4198459061e03f41b185c92826147c85286592326144c2f382352cda206c28e8fb11c6207fc712493385460baa1b1c10900ea474c2398833061e03f40fe89330a3e0d8c28ec0030392000ca3c851d254524ce49981090b3e4a1c03a91d308e620cc18780fd0b8e05bc8c986cd296e07f428481f510ce149449a96072506393249ac4ef0a3a0714493451da73a3e020b7c5570a3a05bc1224933821201d48e984731066116418780fd0b3e229449985c5001a1b3432e89351333467c2a88247222e5a6a49ac1f5153a52f444cc60f11323dea006d2872326155c28e800d010d24ce084807523a607f42cf847310660c3c2e3851f06c6219a452c0e50ed5219e0018b0103a120ce08480fd10660c3c8dd80750b3e4a1c10f91d328261a4c2e486590dc62f5c07c845910ce2c04693486789de5a02419c109237603e4084830f00ea167c943821f23a6504c34985c90cb21b8c5eb883315e611e42a8842110a70f0401780529067167c10f85c9061e01d494391d32826)))) (q (q (ReplayFast.packedGroup 6 0x296e22280ab05f9295e22292d294ab2da458c826315d1294e5b58b39158e2da44d9c57902a126c62cf92870b9e1b64aaa49af973a24bc3ff87e926ee200a350c6a1135e1cbc39a89b2935f25dc393897890cf11bc58d47dd84921f7478c473985be16c2399c7390e6625da396c72d10cd26b684489008e4b443439295c30e6e26d2498d3db06b5237649888dd15421cdc54248dd8e722372498ca97152a1cd4541425784ae24c248fd3530ea1040e0818d5f231635a212bc91f125a095c4a849a3935a26c438a89ae8e4725bc4ce87231345247e132825b123d2276001808911390c1e1838b5c934f2c1c57e83051605268629d804115ca018a4ccc42b1055143e02084f300520a2c012850f23a5259627a8f1c92bf00a41cd90dd27e9185e3ac86170ea1080602084f300f20a2c100495d92ea259418589ae926b1ee41ad492f8fd21f6413387fe92531f943f08311100d246e005944492075a0c16f811c840301e4100471f8052079416d8062896b12d438f87350e4626d238fc9ad0e3e26c247ec9b706363ca2350c9af135a1cac4ba42f786ce1a8417b96a120d923de0bb9004830b130c0c248f3930a2cec4c048c388560f544be48a5969a2cf41888b7491332a1453f830514ed1e763ce8b5316660c5c5a248678e661ce45bc483390662a1452d825d14dd20ce419826104be2952419ca5304d229aa40dc7b926c61502408cbb310222ee439a8b6c90231cbc396872716d51e9e38b872d16dd1e765488a7d062229d23c8ca8914e229e41858a728d370974479464b86fe0a522c0cbd31b1d14762388c2e89f326244c38715131513ce33a940286970d2c78e44c389860c3495844c392a60c644af44b592ea25dc38d897a885b0abc0b5811d03410a1649482850af215d44d34363870e2d720aad3df02aa1314b50435bad4209242f4430786320c1c59a434b9e423ca4270897e864357045a5830516ad0c6eae2895d06160c744a941d18eb21be48c341a985de17a208ecf03023a07e20b7c37f06f617a208ed0090351042e00d819a821326840848579297d04265508575153d00360018219001904060808aff06422cfc1868b4e818b0904062410187022cdc57f40fd9272255c193830d13121e3c4b040c5a4260dcc13c406597fe04cc1ea88fc801b0904909837304f9000e0018037001a3caa025c74b0e8a2c94915400d821201d42cf91d300961bec234800d00ca1544b4d8883023a1a6a032c109009601d48e9846b0b3e4f240328227024e1b74a9d80c506020314156836d11520d72062c35b06b20b5c4544065800603f467980030212012c2cf93c900ea1bec0328e751c2a4aac79d40658212012c0018f1d01fa00343a081f500ca530c06288b11e1903163ed83a1156501960018c39021201d48e9859f00964f2417f80031e3a03f4006874103ea0194084804b0b3e4f2400180fd001a1d040fa83d5008e01d41df93092592295c0b880c501060092032c3d5281a01d42cf93091586448418b8ad8801b09545d6800c8097042403a91d301fa167c02585512d36220c03282272b9e40ac085964515a614c418d846f22b610b4ad4858914350196084804b00ca01d48e9816f0a3a011c080416f8b3e1544441807523a611cc23a816f023b0ae415b8af880cb000c084807523a6116410f924f0d5246ec07c84831e71012e07e800319e6000c0258065023a3b5400181092b9e3bcc5328eea823b000c08e800318720194a12940d0212089c03a91d301fa1fdc23793ed0aae190436c9412823b38549798f3c81bb2ad45628319157d0196001804b023a000c0258c3901ba03f43a081f5025a509403283630fb60e8452a411d81fa1d049418e1481bb042403a91d3000611cca12404b800604243ce81d11dd6380408e804b0e420374733411d821209545d6800303a23bac08e8eec83a304243ce800303a24bcc9c98fc083a3000c4618e42800700dc0e88003021201d437d8b011e5d0746084807500061bec187859f23a611a40e8810b250e1b143f541d183a23b34084807500061bec76583ef061e00349aa8ec083a3042400180fd03a233e403a86fb061e0034676935507de33da0e8c109000603f4187800d03ea07440e4817483a3042400180fd061e00340fa8f13038a05d2006c07523a61bec2cf821f249e4a1ca6191210aae4b9a001c30f021200dc001800d044e0744771834b1d9a0c6c9ce8ee48697573c2798ee883a3042400695cf044e0c3c03a91d303a20c6c08541d182120034ae7800301fa3b340e8834b195630c467543bb822211fa1a5c1d100060424006807523a61164113830f249e012c1a586a9000e569c07c8483224e380a0e8c109001a1e7400195cf03a23b5c8558efa83a30424001879d03a1003601b8003001a3b120dcc6a505f50036187810903721c8408e83bb001a04021ddc00303720424187811d1d9207467668c5f1d8106e6084807523a60c3c2cf81b90aa2042c943969b02de087c815924f0f4e1cfc9ec416f801a05bc080400d80ea474c023800d0a3906e60018ec90212000c0dc8ecd00ea474c22c8c5f1db213545f68f08837301d48e98459043e46ec92780f90d52120c5808ef48007042407e80370006573c0dc872103a20eec68b8d1d29de33221ddc1d102120c3c001822703720c6cae7803707764e4c7d58fa51eca) (ReplayFast.packedGroup 6 0x3ecca278f18883b02240014365800614d4297800d083a0f3c0c48173006e167c2d584430fda0d94338913507d50d961b290770d0e02da221c5350a5e1d0c61a9134883b00341e98b7c87cf3e6c2768fa486ef15a4798436589f20d4e7d08fb71e324f3c720434b9b5e3e947d6954d1f210d067d5918b1b690c4e7c88f1d1e42513c78442ef8636320a16ace2f1e3a4e0c7c640b79312255c4c589690d1e1c6405b42999f363e949ce8fac83a326244c389850e4e3e847db86131e31062658b8002802b000c10c800d002903f607e816c8197032c227416fa0de36ba0b6cf1d1f1a4e74790400d800600340b789670aa25a6c34a859f11064a1c299816d0312227c37e81a50b26467432892c12cca19020c4c59f0aa2220cb4d92870a66467c0b6924d07ea4a6c39f94b103a2079c0d2844323a105be006810b8b3e000c29985c682070c6c3338131182d00364b3810302161bec006800302de1b449b086dd1576417c36386d7003201dc233804109e605b4320843f23ba124426490d52d8a0c4a0b7c10302161bec03b8abb02de43141d3881321c505be081810b0df6000c58b88070b3e06249b087e910061cac32282d31e321f6c23d81730b560c0c111886f0f161f643f0826303221f52085c96702de042c00680410206000c2cf818929864e04111895e8313000c0c4810282df042c081816f05de0b543688298862721fc9f78b8d1e510b56177816f0006003401481031576167c16a87eb2986206c29a818f032e429c3e889a10ffe1fa418d88030faa1f843f2836506250b5617783e702de0b52179d35d09310b5608582d485df000c006804109e6040c2cf816d22424b2c100c46b08d24c342e3416f8006040c2cf816e8217003402084f3000600a4081816d0b3e0864ade81e12b6e2c5c08594c32242142c00d91ab0052006c0cd82db101d003608187970206000c2cf800d0216080415582b502de0e6a100c003020600340858abb02da05cc2cf82010e262ed43f594c30da24a1c9c08903126214d40cb91350a820e6c8e982e30ffe200c3ea892913661f82100c0030206003408581898b3e0e840b7c223268d042e2cf82192b7a46349439381298614d41cf81df021500360818abb001a05bc15c82ab056a0adc1878bad17aa31bc60d814f03f231c40e58139120d05be00681031576000c0b6859f02de1faca6186d10baa14d4111818f032e08020b7c00d0206000c0b6859f031205bc177829922410bbe0018103157606240b7800d02da167c177939705aa44d417f850b07aa0d2c18d866329810bbe001816f02da14d489a82d5a3a60a663ed87e88313040c001816d0b3e21bc36e8535031219bc338940d09e626dc0178c81239a3052006c1031576000c0b6859f04aa0864ade918d162e2eb4943881b2986003429a86c722421c3434290a905021f6442f819109850a2e9c0835a821705b415582d7226a474c004810a8403206c89a91d3125222b47844189a26a14dc8e9416f8b3e4a1a081c0030b3e22744618029008213cc081886d02de062439c820103c20b52100c2230b3e06748cc9097065a10ac9f9851d23ba47920c4c00310da1434014822328460104279816d04021c1c0c4828b0c8210fc999428b84460a6436c835506ee58aa100c00310da143410081e50052088ca118e65008213cc0b682c70b9e1b64364864108de296a100c0030052088ca11804102da16c40ce829900c6034437a84451142295a0c4c59f0d920bcc28e416f8006040c44e886d131d056e4b7899f0e6a26720aac59f247a05bc0aa84268207230c02084f3000600a444e822302da14d4ae6820102b6410c286810303c207940c483a3056a0dcc1b888670995062600182232b9a14d40b6859f051626ba081c2230b3e54ac43392cb003601d40cd908902060d044cc415b8006230c44e82232b9a167c0ad818903c2079416ad38107450626001889d0446573429a815b0d0e230c014859f03120af4156837306de17b4020842b01a201a41da86c0835304f4aa541898006227411188c3005254acae6853502b61a1c284804109e606245ee83a326760b8400d91d303524c3414bc421083a286a0d4c637209a29820c4c003113a088cae688c300523f3c29a815b0a1205b41009273162e0d244d6415b8006227411195cd0a12230c0208029031206440c181a9052e143c00c90a70fea1f440ad87e8852f1b2417983548353000c11181e103065734284859f1f9e0a5c36493db0352143a14bc00304465734847818303ae06440f08355118a29c4418807710f21f7442e428b80521fe4497828a8313000c44e82232b9a14240b688c30a6a00a4100804109e60c0c2cf952b20863f3c14b82ef057a031453586c9261a220c0c4887f23a60b5420e83528313010427980292a564c348218f1914aa062443c826710b90626014816d02e6474c28782d5083a062456f826914a529ae0018a7311391b06284835381a2286a177c00302da14d40148201052e088ca95804109e6167c1a986c927b64c34b5085e9058e02ac180917705020bbc36093e086a729cc00142978052088c156829714d61b241808353011204aa539c223249d040e11195cd0b3e54ac43392cb0036066c21585cb10fe0d3c081882a9263088c2cf89310b9529c68e986a50a1d29ae111819b06aa006c18086a523a5)) (q (ReplayFast.packedGroup 6 0x341e580dd00060034287803700ca01543d9830c8313088c2cf83f903111ece2cf90a120e20ab42d8802106b516ce28780dd006e003403285b300a90c361868968832b428483886510b62065437145b3879e25a43e89071061b261c4c288f30619143e06e8037001a000c10c850f03c24da40ce851920ee2bb40b7450f801a000c06e8219079e00dc0b7844300ca015483888f28887067483b8b88885b000c04480dd000610b48c68037001a019402a86dd0a1e07f4221450f806e003406e8003085a463403280550dba1eca221c4430626344c28785b28f6713b422183131a260e1c49b479797062e4c5ad442d885a00dc006806500aa140c83883410f173f3c0ad41a38b3e068c28c82448d0f0df404f442d8b3e000c06e95e5032600dc006806500aa1f4481581fd085a0a14690442d805241dc85092c105d2018a0c9d22f0005037601b800d00ca0154001859f0a5e14d406e8b9d098601dc0c990710366179c0d7824503c20f3c448816f2ca6223a0c9c59f006e00340328055000614bc29a80dd173a006c08c85c5033641dc4d78003006e003403280550b8a14bc29a80dd098609e411e83cb0859037601b800d00ca015400185c501ba064c83881910d0e022439c88c50f151a1e0068193006e019402a90710d0e1b742848fcf27f6056c1a0478b830a0c4a3c1c4ed134e0c4a098c59f026101b6036930c8e7312d41e9cf291e3244546da4193801a0f2c0c94363a0ea1eca0c9c7390b3e000c006803700ca01542e280dd07a61a1c29a81931f6e3da47c8850f06c5064e0c982828e7300dc006806500aa167c1e986dd15c60a62343c00d006e019402a86ff01ba1a1cb4181b3249a22f42f546878b3e003401b806500aa0f4c34346ff8b3e1d0c5648b248d0f0f3c343924d05760a0c7984687879e2b8c25a8fb687a742841568131a49a2c9206ec037001a019402a80030b8a03740f08279047a0f2c098430798b62c04630413183c249cc21640dd801a00dc0988037001a019402a83cf060e41c406e430d8e6a3eda183c00d006e01948da80548263322c7cd40dd801a06cc05bc985130e15b44c14069934e0374183856f16a20c345a14065861e316202ac00d000600dc2cf80b700ca015437e9381164a5a842f293970fd621b409885cf0a32157c0fe863505f65abcb5581a1026600a41e9879d190501562cf85c700062c5c0348065016e1a1c01d805528760acc1d14687800601940068b170b3e172c111905315e10f9e01d943b03a30e840c7c739074501a62cf85c700062c5c03441318432173a034c003001a019401b8535079e1a1c0e84065816e0034001859f00d21bf43aa8751164a5a842f284fd26a64e5c436855f0c4e0f2c29d904b23aa0192034c59f0b8e00341e580b7031e04c401d943b00ee1bec00185350a5e00a400680370b3e4a1c59284c30e060d04986806d00d2517c821850d05060f9c40844c38b3e01d45ce442da0860a0c0b74131801a0f4c26180b7026200dc006800300ee1bec2cf93970859130e00185350a5e02dc09880770b3e2e72216c341130a25a43978988826300341e981310006003401b859f031e173c10c818d03165a0c0e8842d110d063e0988003031e493a098c003001a00dc09885cf04321e5a098c0030a6a14bc05b800d006e167c9278219098622b45ce411d9b42462c7c640b7801a000c01b859f249e07f411282190446047401480b702624e04b5788a71a4106269608869034206dc0b58244826300341e58003023a04c42cf928700524d02098c00d0312167c37f83cb02611bfe15686ff18161d44313868a826300dc0068003249e086411281fd044606242cf80b706264a1c3f5811d005224d43c581810316516c3c181310cce1e423c5c78b188e0c6a3c5cb891a41065e15d837306de309a05bc003001a493c10c8223023a065c0c78037062602dc1e5806b1312255c86e831106da258205bc037001a493c001821904460c4c0cb81730b560c6c3dc83cb016d060eb198426823b000c92782230432062400680370b3e1e2cb41818b1206047418982e703061d423c5c003249e08940fe878b001a0f3c01b8923130a26042ba8d208f17000c006924f044608641128037032e0c4c1e789231312255c194807d0f16435c6d747d1879e1e5e4c08969124626142ba82691ed1060e3dc831a80db00a40f2818300da516a3c5c07d1b211b061cb861686cb0f3c571816e83130d942cf800303121b042e347198076026cadc807700520ac416280bf018e06048aa46c18e8611ac5d544e19ec613847b34189831200dc0068f370986518c287c6110c2a3e6a1b2c00301120624001850f04460e8401b800d0312110c1b286c11f9e142440880030052003433787188d83000c287822303fa0624006803708860d2c3c58d13070e1b0435883a112f11b063608f968f173c2478e86c1980e4d52287c50f0b9d041e0868dab020e356a276c4ed1e35143e00183650052003428786c10ce21c661e593408d830034227450f86ca0624287451d80520b0415781d7262248748aa450f801a000c29780290a1e14740eb94008bdb25144a38715129114de1c388a48a3b41d427944ed89da3c2a287c03f2d8e13ce2cf824489db08146c044c39ec63da462b8e208197108c065444f8b3e2c921b2c59f06ca171a221cfa11f6e) (q (ReplayFast.packedGroup 6 0x5401b800d0a66167c08f806d0fd6171c79b84b5249a0af415d804d000600542968037001a0194299859f0b8e1b5c36386710c8240ac0ad818d03021fac92682bd089a465400c887f0922060a036c069006e003416a806d02da05be001800d02de062c28d416f800600540ec8037001a01a4981805509da167c1228587127104c66cd8f6280db04c403680690d86167c1b3416d823e056e00180150a660034aa4406d826200dc006806905aa047c03684b5118a1a5483f831f0e66140c0ad4131806e0034001801500d20b5408f853325ca1a8403687510f720c6c0c59548823f000c00a80550b3e047c0ec85850489047e0018037001a005402a80690cde14b42998065079a16542a9810b0ca204c43f586c7226a46e48ce864105620ab4434844d249a1e3c12484270922047c28d8f28826300dc006810b00d2008409886c305aa167c1b38c470a3504c67e7806d0a061c8a085c10b0029047e391955109c20e1c9cd89750233097c4a540fd926a206c15e82f6816f000c00a8533205501a60018015006e0034296853300ca167c11185f310de21b491e9287136201a405b8015001a0f340018a99260600dc032842b01ba069438384b5068103760558440816f467442081e7033901a600180150a6621b42cf886f006e0034034806d0a061e2a036cfa11f564e0c7204069802a000c2f9853310da01b42c2806880db167c2524069802a000c2998223247a21b42cf886f0be64c0c0ce9199069e0cdc07a85091f9e26b202ac0032462005601b800d002a019402a86d100d223043a583cb00da23cc4bf8f9b09ce3e92036c037001a0054032805501ba01a60018037001a019400a859f00aa1b4c03680b70d860d9caf2806909da046436883cb1a422c440c5811d02662ffc07e4119816e00dc006806500aa0054366904a81fb2a3444c8573151d02de07e8037001a019402a800300d2005403680b70b3e579436986d10e42199c0978109120a3da207ec037001a019402a800300d20054036859f2bca02dc36986d10d520c4c07e83cb171102de0368037001a019402a80150da6000c2cf873b016e00a42f28519188e068205bc037001a01b403487d080db000c044859f001a00541f1803700ca01542e2800300d21b0c3698119032202dc03b9113250e1e3c03683cf0f0502de00681190366000c2cf801507c600dc032805500d21b4457280b703ae13ca08cc00d079600dc006806500aa1aa400a86d10006167c1f186d302da03f408c85c5031200dc006806500aa1aa400a86d10b3e0f8c03486d302da03f42e2811f057641d42768b15156a15bc589411f8b8a311c3c7878280d310740018219006e00340328055002a1b3436980690e7e0e6408f921304ea4f2a08fc01500d200dc006806500aa037639f844e80d3000c8c68015001a167c1f18003006e003403280550432005436986d10d5203740f08279048208f43c7816d01fa0f2c83a8283188e01a207ecf9b1f5a36bc7d2845b09aa047c24040dd802a00340c981b3299a000c0c883cf006e019402a82190da61b4407e401580060224006803700ca05bc00a80770df61bfc00180dd0262067a0b7c037001a019402a80150dba03744608003032a05bc8c683a082df00dc006806500060f2c0cc816e832b00dc006806500aa03740ca88c10b3e17240fe83cb11e634820cac037001a019402a80150d8e0374b1c86dd032e06548298362832b00dc006806500aa005436380dd2c72000c08c85c50dba23041868307079e05bc0c4c283055e065200ac0dd006e00340328003002a01dc09881a305320f9c0018037001a019402a801500ee068c14c81888347000c01b800d00ca037400a81310dfe067e2cf938103a1062606e81311182167c1e78f3112062e22098c59f0432090c94394d2802b037401b800d00ca01540018131002a067c014834303460d0c014859f270240acb528189003606821a1c59f0b8a065c59282990e06006c842933b07450a662cf852f0a6a2e7200ac0dd006e003403280550006167c10c9381250e067c01481e1002a4f942f385190335067e0988037001a019402a80dd1182000c1e7816f11e606662cf852f0a6a2e74448888f212a15b442681b3111904c601b800d00ca015406e8003033e0a6401481310332068e0eb82df0346088ca4d96b106e61ecc2f541a38b3e068c1a19381073906660988003006e0034032805501ba067c14c8f3700522304815822320a60d2c57681990abe18d483f4131806e0034032805501ba065c0984299918201941e78987016e260414c881d05be3c0cb41900906ee260a14cc5771f36312c71d40b7879e0a6405b81b315c5067e06e8037001a019402a80030b3e08640cf81e1060e06749c093e4860f000c0f080290432037401b800d00ca01540cb924d27ca066c28c85eb060e00520cfc0030432037401b800d00ca01542cf83cf02de067c221938104ea536a0cfc0dd006e00340328055032e49340cf830d836609d42f5419f801a00dc032805501ba23041b2419582d646aa06ec003011210b406e8037001a000c0ca86fb231a01dc1a99361079621dc4488735111d065621680dd006e00340328055000616cc014830d00ee00ec0ca943b1e62067c0a3945b18ba462c5f4419f95da066428c819f04460fe23d9d0a30a1f189c31a86e2861b) (ReplayFast.packedGroup 6 0x814587411980063ddc0b28ea718f231dc27293c707161c4c0858f1d0742044c1028b0914c62c2c24a87171619042e36e93c1024a4d1c2e788ab0cbe46ca032c06909ca0a7c389800300ca3c741c48183043e3d04377810b28b219a48f9808b000e048c08c91731d29042e001821f18223c74085846d024645b4046849f0dd25a3c9ab8a8b161e0c945a0410b9e3a000c08781a9029a05f40854183853e4c520becc11154e293c24a85cb1562524c18a8aa8821706a40a6810b1ede2aaa085c1a9029a2aba032c7130006139408586ef0a161c4c10e8c110dba504ca02806509322ef432f87270312567c5dd410b8a16000cab780aba2e63a9a034c4e5053e1c4c001850901563c74034810b02fa045c86d417d9f8a17fc7b84069853e1c4c284817d043e1c4c0018c1109ca55fc03440658e2601945db838121364d9c40896a904f102ae272829f02fa4bf407c8121015611fc8b98e9e82fb0a7ca678d8282635844384869f07d504762858be68233101492b876b04de08ec96682b101923ff414092c90b0e07da085c3a10fb62da2083c11122e1040e285956e81bb000ca048f50816f426c156853702fa171a055cea108c63a7a036c0031e2d01a60018f4080cb2edc7b78b6880ab093453740158b42158a007c00f002a3cf201bd39b006e5b0c08c403792ea09744a8402187ca080200ac5f70c223dda007c6150c1e17f47c4400d8372150403c83ea8007167c001800d002a00dc296806500aa01dc007802102161b343d24021801e005402a800d006e01942cf92870322000c1d580770a5a4c0c03483a10fb614340108643025e199c0368a8309ea3e82036c59f025e199c46e86511739008603480150006003401b806500aa0eac1d0859f001e00849438191037e4c0c0a382c7034a01b401d927d0e3e1504081406d879a2012034c0150306000a010c2472d99003e00a8055001a00dc032859f250e000c1d5852d0a66003c9c0806d10da008436686c30e961d2432090dd052e1d0a010c0150006003401b806500aa0eac299806d10da167c0079381250e0644972839b2d5e5aac17192c10a0a02dc1de400f802a0154006803700ca167c9438191000614cc034806d10da003c01d81e90156008405b40ab802a0154006803700ca167c94381910006003c036850500525a6c3ab85832681003e006803700ca01a403686cd002a167c02a9287000614b436186410a6621b4889819107564c0c007802101ba1d0c21280aa81bb0fd4276893d126e25941c28130816f52c4822400f80da003401b806500d21b3400a859f00aa4a1c001852d0d861904299886d06ce444c1d593032d36484c05b8743084a003c055c19900ee06940218618801f13b403b868319065a8c021800f0a3501b600a8055001a00dc032859f250e064400183ab26063f3c0c1813317fe1ff2034c003002a01542cf800d006e01949438191037e4b94034911300da185c3418719058d01b603480ab00da1d62055c01500aa167c034911300064b940fe85f30a5a003401b806500ee4a1c0df93030d0619fc1e68c83058e010c036875529aa1be432080ab001e0fb2036c055001a00dc03280150b3e4a1c0c8850480d3000c02a80150be601b42cf800d006e01949438191075601a401d8fcf0a121f6c42c870d209a2d7a034c00300aa00542cf92e503fa003401b8065250e064498190cb079a01a2036c003002a4b940fe800d006e4c0c03689b7219501b602a80152d36160c2cf800325ca003401b8065250e064498181fd219601a67e78503095d015600a859f01ba01549c08003001a01a4299828b0dfa041c405839d05be0b5c1708a99258201b2083c6fd0b3e4e04299818e81bb037402a8069002a000c9818533023a041a0ccc3cd1531065ea0694c4832b524c40d419387ca2f3a0c8c7e3178d063627584568317049416540178e56005a065c00b0195062639787a6830714cc451416f8cea0b4208fc2b7023d05b623791dc82d71dcc153415b8a5659820aac0712881047e1609410823b167c43686c901fb58e414540dd80d2000c00a8037001a4c0c2f980dc80db45ac1e6406980aa000c00a9301212e308a02ac003002a14cc9818037001a167c02a8069108e21bc06e4069802a000c299806900da21b407e4107806e003406e406d80d201b407ec037001a000c00a930301bb13b4868406d802a000c299805503d201b42c98553006e003498192330052019411185f318321b242d891e5069e48f48cc842b29c6055408380fd01ba0b1c87284d1020e01f46d5943f1ab503f67e78503152501b60348015000614cc02a81e90052167c8ce92c1034205ac1228583201901a602a800304324c3a02ac00d00da015421486fa80ab005408e8003001a0f34299859903ce01a402a80372606167c27680fd02de320a08ec06d0b3e005408f86fd2d42438c94380690006015401b800d0a5a0194341867f01fa42b408e86c30e8e266c320411d802a000c981800d006e047208fc06900da005401b800d00064c0c02a811f07a605b4381815b0d4241fc27687b90a36320a0b6d69b0b0a12d208fc069000600540068533023e55240adc01500064c0c01b800d016e00840fe87b9233a0bba08ecc470636047208fc069000600549818055006e003439c80150b3e000c02a853306b60ab49bc406d8006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59c01a8033165630045fe876888df10942379127094a087c20080032922490c24044a5a24e11bc252821b042e12bc25592f51e4912be97a8ec2895743a470844a5884a11bc8939491094a51c48b644a5a572127c99a80071c3e384c2528e0909ea114c21a8c3d25de395a252c4a509ea114c2208435187a3b32252c4f529164bbc61e8e1a893f49ac6f14481a4d637d2237d06f224e34f2227d14b1cd110a67a480031e9510962278401257211bc2128003263e3e9c214939d1f5d10a67fd92b9263e1004001814524f23a6a212c46f0852113c5d684250802141427a9342884b21c40a392b918ba10947d38fa9043e47cc04580072b7248649fb812d24920e549cf8fa4884b109404494911fc9109695c8c5d008e4864adc81470902086c1ca84251df24e7c9778fe0884b4ae462e804724320e5410d95b9028e4e7c2124481808e4fdc1a78f4888df113c2378871263e0b2a237c8710f55118e023876b04de032471180c6889f21c48938e1688870fcc1f88e508883181420742778486011c13b87c0885b114c21a8852885341bc33c4425a4923d1a179d3ed07aa0e9417992c888470fb4a02430593e6282418289fc86cf0d9c652441da24e38221fcc5dd07810fd60b6953c87d304dc73d43d394320c444fd42f3808e01dc233843f10120fac2d084d32366400c3e086d7028a12f41e982f30cae45a40b7812907d200b410e819c87db011c03b86c5087e0f9ea4b92c887c70b04a2e43d388ce10fc25e86bb0dae12621e7c4fd07261c021ded5971b190eae10e83972a1e0eac9b2835487574d6caa988a886b345fc84386d306b10e761ba800c873322ec1bdd4b3078103c6465844908ea03c21bbc40101250c361f9830c86cf565c6514365828a1daa1b1c21d0da6247c1ae434b8d460d2a006c2fb0d4600321adc04724ae1dac11d81410a710d4e71f80031c790d3e10f812d011509de2a882770bd5078e0f18a99188e308a1a5c6a507d50d0ea7e80d71229076601d87cf03b2018a1a0c6b70a4e120c1ee85ba866f47dc41043259632299c58588c716410c7e014945b00c50c5635786b11ef90c4ea768e24861b0fc47164307840a447217bd0791f4d0bbe11b8d8c85ab19b48358d8a85a308dc79a42cba5723cb2153d047233a414482192b2853f4ae46b7429987e60fbc6a44283963e134439b87290e3a2c2c45a8b2084af08dc7a542498c26183472b4247a71e38b20d4c46108b63a5a0c7d2b91e69062695c8db282cb0484784415383fa4cd208ec7450515024e08e8b0101263c32055c12308da4b5c124849c8127024c580811c81273cfc1ec8093023a02ac0b2818902a605340d48deb119e03ec141812711e1054e8fc802b02a506261ec90791a8905961ec80ab012604740c48165266e00ac8fc814d0352091a0b2c11d015605940c7820919364aac6ae418f84ae57cc6c14165831e047404980ab07b20a64b47829f024a1bcc466810d02c90a7e1ec8f1d221643b214cc13d2ba90a0e78e80cd070a24320c4c3d90312054c8b98e74848f3c741c2890d019a233a0a9d1f90246002c04592370dd25a3c0a982c103e208ac1979375006d06260c4824704ae57cc8c480311935095e03f8d5c848f06241ec813d048e0a0cb4781530582030c0f8822d04ae04949ba923682a7054cb3d95f7053d0a0e1168908848f3c741198385126e442c48440ab823a024c1ec8e1507b2091c05593371e3a48240d484df21de39d209fc1e92ce502ae123802707b248240438299050604fc2fa925b01550a0e06b94fd05050a7e1bd80368533048c0d4814d122d0a0e091814d0352245209fcf2b027e39d2124c6cf107d013615c82b7009a1a5a0b2d1271935024e08e8b011e7e0924049828307b2390c8938d1e81270f6470a811d08b60a0c1fe829f053233cc01890291e8251840b2809285330a6408e429f850633ccb2b8f3c853342fc79542839e720a0c1ec811d1c2a0a6479e925b2c2a3d0214cc60709b214142158b9885070a0c79542978eb20dcc3a74283823a0f6485f8e1484eb108421180f4849352a408e4241848205520ebc60703ad091e83c8d8282cb166c0b24245808e49d4a59949d229909062ed84ab175108f676682911f25080695c8d8083cf4054b0741d9a64243720ebc523253d07461f581bf89a60f020dcc0cf11c506ce26f8452834b043c4de41a38b2235fc2cc419f8b5a23b20ccd68f0de9063e1048d828197007c0654189840608246b8411d823a3c420c1c0cf145d047679d93a5023a3d320bed0791b0d04767888f3b023a0f6472a83f302fa4e14697417da5723ebc92d92bd1fd9047679d83d90239059611a90b0823b183408cd2511c31042e95c8f2e81bb000c7ab40b7821a04446e440698b864642032c0651e760374032c71300060a7c03480650216046478e83a10fb604742368123237a490c24f81650dde02dc7228ed482cb3914778411d8e261f6c78e8003023a02ac37780b71e1904763898003182202ac3778b770bfe45cc73f41198e260472085c06500d20a7c389800302161bbc08c81651e3a0e843ed817d016e4f1c6c940b78e2617fc5bb870f22fe584405b417d8e26000c6088b770bfe3c320b2c87b2add046614f80651b063c340b28e7482171c4c0018f7718ee31e46df838b02ca3a9c08c93c7000630440858f1d0742) (ReplayFast.packedGroup 6 0x396c95c83531c9e13bc200825507b2487c21685510491077695f81dd02f200d4938938f05e6020c4388d2a83bb07741f8840b01060bcc67d41dda5720bcc05ac1dd19e1020ea488401000633f416e8371016a2f8405a808305e610040018089224e38d48328e0a816b020c17980b50802000c8938d4e81070dc41878083061a4cdc09382270dba2f642e795430b42197c1f3853c861b0c3417980b50802000c5808dd0861b0dc404186dd281a0bcc05a8033061e1004001830d044e1f2c26884fd213a4c1c7fa83ed0b9d0c36001804709b5020e86383e101120bcc20080031e4e00cc1b882f307c21854187840100060c341f78083071a3c1a041c2550006020c7a8430d80660bcc30a840100063d7c019825506e20bcc1f08613061e1004001808306be0c347ab83e7808e503403b86c508360f9a1afc6d1230a0f9420384d110920d7c24e40838da250343e98c4d25b2168404185cf07da197c29e4083808e503403b808324ae1dac93a95b9028e45a4157866a87c302d4179840100064bd46d3437186e200cc863826500ad0dc605a80330802000c179837110e2372411390c70802000c30986151fc23fa436992dd0be6147ca438ef886e3100400182f310e24bd47ca42dd80664ae42008003257e3cd205ac2f306e2100400180b505ba2c047a842dd8802000c85b83e0816b00cc20082f306e2000c30a83e11ea20fbc16e80b487c355647af437185e610041b3c5ab231610a2179d2bf0065077601981dd20de21aa0eec03502f200cc5d6837107c20bcc1b381dd08dd0d9e200906f06cd0bce20083e10006503421182f286e300cc438837083bb011c121947e830b00b401240358882077401a803323c60612046c12308da087c0469162871b0a4408780b883bb4ae401984a503ba00d40bc8033091e0e341f0d06f257632321c6cb550486011ca3f886a83bb4ae40198cf100660774a488d1483bb00cc0ee8b5510d508ee016932683bb00d40198365030b4aec656416da4d6330a0a5c467071a13f41d390c50dfa111421f814b265e0f8201acbad006605e42208481006a49ac95d8ca8806b4ae420492b9006a33c43348b7f008e495c3b5826f04760be415880c905364b241e0917d02da33f40ee8cfa82db087ca2b92cd030900d695c8cf1080205b401a95131a6a502469b44a5a0de3262247d06f192d1206019846fa0de49ac6474441806621c467a442587264e7a204d31f19e10dc68378c9c84ef1e1468780ff1999091e03a8809028a575c9a291eb013d05e60198cec81a749ac662403381a600cc0bc8f1929321004893882e82f300cc069824702f24ada123c2770066100406983d9081201d45d6846709fa4e6412390c5074e1bf434890910192106c85c85a5265e1d4c7038371221d1026019840101a6024c01980d304ee091c862813508020f64837903d1a7d0f861b88754848f00cc20080d307b2449c2008247105d034e01980d307b72c04788430d8da20f6c091830c87b71b449db84a0861b503403a840709a21264a09802106190d7e03a85cf044a0c360418462859b3a2c137416b87d611a421786270cbe4642069c0330802034c001830d256d034e019827701a6119c20080030fa6524427a926b08a647f4744843501f221240a280f309fa05ac26740d38802000c01980d320de3672069c2770066034c8938d3f2ab20b32069c0332572034c8378d9081a700cc20083f100061dac02394b324ea0f0406984c511ce23bc2e98408859b502478c42778066100413b83d910e2449c712427780661004001887129223dfa0bcc40107e60fbc166403388022eb4212846f006605e43ef41d588da048c8fc8855093905e6938807708024c7c02392570ed656e48f1823b02f2087c045816d029e03247fe92c922fa515c96681d509a6123c1f541d58b0e0a020b6d1f30016087c04592570fa60754a0683ed2362173c24b816c82f349c48f1931f02f209dc7af949924d63af213bd38f28123d720bcd27123c64c7ca3292710cd2011cadc876b23c6100401a814f05620a6c064931f03ba495c11d876b008e56e40a780c91ffa4b248be80bf08020d7c2c388e511a2235c0bc8ece806b495c11d80472b72503493886690fa6051c90c84fd0726033c01a81d589a64fb201ac1db0d062c14499403388de10945d6803320de00d205ac401000602d495b4035806a1004001958b256d02d61f883ef1fdd00d683792b90802000c01a94911b6500d62008003281a0bcc1f6940520de10040018047006a4bd479494091b4d00d636895b1189900ce01a846f006602d48379474816b2eb405a8b010802565c837940d1b9a37449da92530882090c0fe87ef0f8204d41ed92ef00ae35846ba81c10282451c9e940b58802565c8378047160237443b18c3c806700d483780b508de2eb401981d5281a524413b8dda816b11bc2008bad00660754a06817320de565c05a82778486451c13b83e0816b02d4a268dd6816b159402984f523fa0004207810f0c121fc405a43e1a8860f843e084a3011e100427a83d5259212f42628a13159e2ca45c382e920aa069c3cb86f6806700d4237803320de35e4a488ddb04ee4bbc6ea4035a57241bc6c0403388022eb42378047281a023c83795971b1a090c13b943b0f824fb46bb80d7026a15641f082c9080213d402983d50882)) (q (ReplayFast.packedGroup 6 0x11a412685a907d601e485383c684830b2c1e4824106ed0e9628086da84834bc43db824086ef07ec6be42cb9a7a07ec01485d10596559498b83a5049a0ddc1dc807901b6429c11b83c7906e04f435a4377878a4bc2165c1fb06ee0b2a120cdb1048236b2165c3c71b3107ee01485d103c240449e183df043243dc14081fb227a1ddc7b783f70596350c6a48bc91aa10fde10c81e104f60a041b782550ff2300c12942cba63236b41658db487bf4f0c80881e107be352c6a68d43206e07f480983f687bf4f0c38b83df1b111c5e8088377202d0f7e014913d054e13ec80893191b6236d429084f70cf62e6c9f88bae8217042c1ef46b5826e35821efcd3d075f449c649424f8b3a4efa085c06d07be4f0c69d93bb1a86352c2e8914902160ebc935800108ce13ec21a8d3920c644f412794cb1a811aae27d96a688cb559498b83c526364bc41dc43df80da4f0c03683df277636021efd3191b110d7e98c8dd481230d7c7664071841a149c2ce83ff00e200e485f95010d6a1aac1ef92af24ee10dc2a391c90f1a024409b84648e1313ec88d87712d4d1c1e88d96a70cb641841274703804e07b480e806b0e0300fc01e87c68dff08dc6be44c99a0242fc683424187fe0902127c24f099100ce01988b08df300cc3a046558066195237bc03315991bce0198e8e8d9f00cca7446c380665072352c03322011a8e0198fd48d0700cc78e467f80662faa33cc0331b7d19d60198bee8ce300cc6de466d806631b2335c03318d5195e0198c9a8c3b00cc6ae461b8066370230ac03318f1184e019861a8c1f00cc30e460d80663f42304c0331a4918160198eee8bfb00cc7ce45dd80663cfa2edc0331f9516ce0198fd68b6300cc7ba45ad80663dda2ccc0331ee115de0198db68abf00cc7e1455980663f022a0c0331f8d14e60198fbe8a6f00cc6dc453580663f32297c0331f8914b60198fd88a5700cc751451d806639d228dc0331d49140e0198e6689eb00cc74f44f380663aa2277c033199513b60198e9489cf00cc73f44e580663dca270c0331a45136e0198fc889ab00cc7e944c5806630da257c0331e1912ae0198f2a894b00cc79d449f80663cf2247c0331e8512060198e1488df00cc7a04445806630ea221c0331f3d11060198f98887f00cc6d4442d80663e5a214c03318b5108e0198fa0881f00cc68f440d8066340a205c0331da910260198ce0880f00cc763440180663baa1f9c0331ae10fc60198d9287df00cc6dd43ed806639221f3c0331c8d0f860198e0087b700cc65a43cf849a25321e3c7b71b5d0dde98c8d8086cf4c646d8435fa63235ba1a9c03319e50cae193832b01710d0e0198f38862b00cc7b990371ee9037601980dd1e79093e12784c684a71474129410ba63246dc6a440dda06e3cfa036cd830067037418a803300da0f1c3b192c881bb4ae4a4884010216000c79a406d80da524420080dd021501b6a48806d068610041b3810a86870c540198405068613d498383da868700cc18a8405021601b4aac84f50c1e103a18ad4912576100408580031c3d01b69d28033062a1014a48840100da042a18ad4912576100408580031a9e52442008033021649cc00192bb274a38b2165c67b0dde26d2085d2bb006610044b1810b1c390a6608b82ce821741bc085414b9e120c5478c410b8296042c1bb4119843654ba085c2990232052c5808033004e2fc4085429996020464019814b0802258c14c8033257236b492d938d1ba104660a582cb06ee19a45808119006610044b18e5306864e0c7ed4343823200cc20089631ca648240a68aef06850466a288605006610044b18118862708341a042cb82960b2c5808352859700cc200896302960a64a538299276a37320a5c871079e0d7c200814b06260f6401982cb24b6110c20543cf86be052c4388f0e862721c40a5835f08020f64a2383131ef50d7e0a588710066101495d8e168683045c1a0430f8eb610f214fc6ad2905052e0a592bb288e20d20c4d26b1d09052e0c4830f0066101414f8075004e482434890390b3607f41af83f3079e496c0a594b9081a3d621e7d2b924d639ca1afc033080a127a14fc03303120a7c92d92bb289a3ab214fc033080a4ae464241898312511c9c78f16831f49ac7314189806606240c780270861062601984050312063c0138bf1207219a40fe964d1c3e0fcc9da8f56831f00cc027818f2576218a100c6a9079d063e019840517be4e320c4c1890cd208020c4c189031e00cc013903903fa4ae4a2a8ec483130d7c14f820d28aa06221b8c74b05010d7e95c8da086a7373c3028dcc861b00ec04d8149208a43d45f1824a85e719ec6fb42dd82423aca0eec47307d505e626983ea816b386c11b8f5681070954a3c81f5125900d62a8915b178a1122019d2bb0106100401a82550066203201ac2dd006605e401a80b503ba32b410d90e11ff6001c0218085024250a40a741dd8066077467e42dd806a05e405a9271006600d405a92b905ba32cc68b95d709de50fc66442dd83ba00cc0bc8035016a4ae416e931f10e232da16ecd1b197e011caeb809b24e2335409a91650fe502d695c803301690926091846d108500ce01993850066511c0418401006609541ec824916023952124c40103ba020c019825507b213d412480cf218e238c30a84fd1cb90926200825507b2) (q (ReplayFast.packedGroup 6 0x456404785d105320e341658121075655ac66b42cb99ee42ec2748f2885333394ab58293a17633aa147c0cf08f610ac06b829305320a3c6984299819e226a149c0d719ce0a3ea7e8a1e820b5a7c9399177238207f407c84eb020a12147aa86b71e450416165810504db0e34792423d8122023c02a842b047a033c6948ce30a4a0e349358a1f1a1e3334ac980d6847b5a7c9399177238207f407c8f49206e08f405c4091811e042c275847b000a10ac0488ca1019e4ebc50e8c9f09fe13a46534091811e042c275847b04da16ac9dd809106be56d46008bfd1b5e11fc24280b301720a640c6927708be1174052828f0526005c2a4854702c6188409d877886bf4c649d784e907be42ec6da426d84da0d7c9dd8db084db023c085847b085613ac06b8d77172a09b4ada91591b9a53fc27f8dd884db35dc06b842b04d90016002841d0811103e0478055081d001600292730a2219d43d887230d0519fe93c851a8ceb13aca1f851c8a2300140478055080249ac27a838d087b1ec43414005811e042c1f983ef263210fc020843f0a4a13ac33f8675275e044423f8453111202e41ee845f08ba10d400280a5052610f41e087890a8614443d147018792407438093bc8e070304381472389d63bf42ee470387921c0a227c6ff1299029e0538cc2835316741ff844f0a4e055423094070352408c2da831303823adc08c8f208e3f0f249de471d8a4e08342dd446380ee118a0ecc34503b1020e027808286c70e5c1b1471989d6114a049c00301250a9e01482a685ab095416a47178946019237cc3e525cd047e157811e8cc711d497140cb8032032a32ed1810005104620880028af7105c0014523882a000a277c079021a01d407d8d6100ee04f469c415b82b61722270d127081913167bd93191ec911967b593191f0d0d9e1b38dd4888b0ffc2ce914a886308242ee415587fe0552205d0a50b910f9e1e2897c87c3341483c8d2a87bf4c646d6432b9aee2642136c5ef173d055e2cc90790abd0216a8b8cf080ab042c02a832b224e1b6c06783df0ba233b4136824d046e048c4dd8ba9026a055c9fe86e913c6002c197808484db033c1368123034a33ba1efd1270ba2336c126823711a90ee61b78dd2865701541e380cf21ee0534467813d026e39da179ce39119d09b6151865d0cc650da0e3d26b09dd015601893c300a903762fa823704d9015601880270ba20154126865501ba12bc0e382f3070a0c56091810f1376252ca1e9004838f12bc0e382f38d06576c2ee41c7870a0c0c32a85d1049a252ca17890b026e147206ec055095e07bc2034055804e49cc60784310d06177420384c5088a01c425540318062015470d80550cd2022406e9337005638742ce903b03fa4cd4103926b1bcd037699b8f0901ba38ac8de812324d6379206ec521206e0caca75405580aa19a40e380dc84d704dc5d441c780aa19a499b802b0ba2071c0919335237a07f412680cf05e608dcb24826b1e490bce81b8f1484d7043c4dd41c78cd2063c814816c831f49ac8938cc480ab00ac03a85d10cd201548bb9209011211940fe826b031e1edcb24926b1d35063e93590371d0d015624f80890cd2063c2fd8237266e1a0c2e8810f038e048c02a41c785e60f7a0c7c1c7237a048c0c741c7805649ac18a815309cd063e93584e6806300c40c78e1b077207d46fc83e1038e033c46843e19bf20ee40fa8caf0392149406789cd071a035c5f08f088773386c01380750ba212048e08465024e37e41dc83db071a38ba1edc5250a8a071c2fd857a87730e34784418f8062063c1dc80dd81ba3c4a1dcc1f50ba20ee41ed8237038e033c12689c887b7449c67643b99d8240a466c42f3840e59220bac1f50df205d20c7c03100ea174401382f3077245dc904846503fa063c135c1890f6e2ea409b8e98831f063ca2982370bf6071c135418f831e1edc76243b9893e009caed8683077208dc2fd933924d6482428143b98d060e3420542f38062519a06ed02919f100c62e880dd24e6087c01883b921ee1b6c045913d01f2304420b84950b9e410c17990f11be10bce8788def1bee0bcc2fb8bcc8773033c1f383e107aa14945078c2b07b500c6939821f019e00c487b86db011649c40a68417092a173c8d683b9224e561c66181370522271a1dcd127198100c69398407083a00c481983b8883b0f5406784e10a4a283c6158a1481bb037493886db083a38cc38b8df0883b10746fc80d7171e0f6c93880cf0db6148c0e489cd142a44f43e48a3b0cf60bcc794871781fe43c2291ccbd1046083408243db87ce0f6c1ea81c915a2417450a441d84aa009c8e091f9207207f407c841d21e237ca20ec7c5020b17bc08240dd81ba1b6c067852308391b6e93895948a47035c2918f5529fa2392291c5230d6b449cac645238bde148c51c441da4e2033caca80d719822394a7e841c87bf49ac28d43c7a24e0d4a1dcd12709c10376013903903fa47e421880dd01820ee47668f551e62312462280711e450ee681b9580859740dc767410b8216361209fcb1d1b85042e036810b1a7a449c09f8c928483447c6da41fb936e0404794413f9a7a07ec16583c9027e14cc0f4887d048235f42e8824d046e0dde5968abd04d22c9a120d4c9074104fe1658241262e153c014813f2aca0f240fd85d106ee08dc9788fff0c6e) (ReplayFast.packedGroup 6 0x37693c82ca817341bc01c80b10072449c088842b1a1210342759279275e11fc1af83dd039d02c66ca80dd09d60fc49d7948308a611fc6cb8d9f086a116408a4039a0de02e41108039016219a4b4f826d1ded02c61a186692d3e45dc9e180c129fa035c0fe810701623b8c1c68f8c816310ac05890bf173e3bd430190bb1df502c60588f1e820f3b341c68f92807308842bb81071b8a4eecab58dab1b9600e41d890bb1b85041e9e1857681730884002810701723d6c27580052d3e470407c91431e4d02e608585dd0cd25a7c8e08f2501f202e485d93af071a3bfa05ccf2509d6520c05c86b1254d042e275810b24f206a411b8efd0d061ec4a4184e9031a1aa427986770d8108de29587b102aa1a0a0d4c4eb0216159427581a90d062f94038410bad3e470420b80f9090a45640854107a0de001411b8ddb000a13ac12781071ba1093e33c84eb29061aa435b86ad1b4e377c27f83970eb219dc0c64237a0de08dc33884eb29061aa435b86ad0d06186c1cb818d0cee185a11bc23720de08f69d78d86846f41bc110823709d6114c21a95651b6249dc0c685430cee08f49b590bb1bb908f61e48596846f41bc08892072176363a110c0cf1dcd07b69d78d2e82af42ec78c411589fe459a085c6b70d5a0242069c1f715d900f62ac925b0859005e2378005811e00f400b80d300f60a3c110800481a7005c0478250800b005c01e8005011e41bc085828f1e1d005e12781ed01a600f42d59127000a33b406080891e163b0401c9149002d037623d81152d81034e23d842b01a61744002808f079d034e002918b0dfd01560ab894f09fe1f6a01ec0050ba2023c069823701ba0a4c03d823d08f600c402a802b266e3c941c2826b03d2093414f83c900ce252c9de803d20090a7e1c2926b062a146a135d12701a60374149823d08f601ec047805500ea18241358cd32c2a0d9c6974293811e08f423d8251a0de042a0abc94f129613fc1d040dd81a608dc00285d1011e055c03d823d08f600c402a933701ba0944341920907924bc4126814d1e4204f4485425181a6055c047823d08f60374893807b00aa4cdc015926b23f2331a11ec0d3044308dc00285d1011e08f20abc0d3011e055c23d90790215055e0698237224e00141ff808f04a2042c0ab87b704420f82128c0d3049f08dc00285d1011e0942110c2f7049e150c98b40d3a24e001414980d31a120884904946a8443001414980d3224e34242d891c11efa13ac93c8e87024203049d7948308ca3e0c0a583c925c1034e149808f044211ec01881ed27860a4c11081ed000a11ec03d808f00aa036c893829f1a0e034c1b3c4fb266e048c187c0ab0e110a7e002847b00f6023c02a93371e12043caf042218526449c002829f04423414060917723823d9426281fd28d20f249358f791d024b840908f19029616e2110c11109d60014a1f8293053e10ac8939159061e0d7c8bb82211dfa3c221afc4eb1a0e331406795c91e12287435b84ff0dca289a187c0050b3a13aca1f9127039e0b2e8e081551e12048473741cf885633140678cdb0a4e270409081ce853f001421585d1011e1664275943f0222139c0aa8f090242093432a8a6c8533413490585a88527023c149847b02160434149808f08f601f40854293800a023c21582930216113c2e8823504a10a4e002918b1e1d0a3e044805484a70f24a64425188f608f621583ce842b0444af04213a8be094415e90cc839f3c240e786b70b7507b62578005a0de00120f0c4f709d61502082c42d217e14e205dc47508ee4c3491e40a5ab5a2752002d127000900fe26784ff06f1001601f808f000a19a408584eb08f605cc12a842b019e04444e08133060608544ea80a51946084cad1847f0eca288c650845f0f7a520c05c85f7251902960478005020a19a408584eb007e033c23d842b143a04448ac8c9f09fe0a7c653403f820a001480881e1011e19a412a8bad0ba2029401f8219050209ec1b783f726322fa412940a5a02207840148700807f001408290110cd20d9c0028669007e023c08581730222023c085915909d6520c229847f016602e4356845d014a06340a8937126320c3a01fc08f000a0414334810b08f610ac80881e1005217441818117026620ac0f683c9203e40749de80bb007e1f1a0f6c08f000a0414334810b09d6404477e836683531ec428e415589d63bf2082c06d0cd20012038c11109d6520c05c86ad0d6e05440c640058ba200142b28071020a4f1438181ed02aa16ac00b8cd882ab0a3c00b84eb08f60554a1f845b047a3bf4149821b011604840d490bb19ad0a4eb028d10851f11ec21580cf19ce337c51190bf0be20a4c672423d8a4e16d20f6c071020a17440028703011e015467a4105811e042c23d84eb000a01c42b2842b278632440678a1d020a005a0e3d0a52a9d041608894ff22b2329c27f8c9e812357a4794407180da00142b2807108f610ac0488409019e04444e08017038e0c4c0908682812313ac2b281ed0122005c293943f0b6a3bf434187b1023213ca048d27309d61814222850329061ec435b868280e301b4002808f00aa19ac3368401081e49cc607855f085a49ac038843d09e9005e08884eb08fe520c05c845f0522063400b8168800b0014048823d020a0a3c67c821f011603e427584850d52173c2e585a324f2)))) (q (q (ReplayFast.packedGroup 6 0x5834802813b074a049423684fb0e0d04ee5ee812508da11ec181808f1ede59ec07986e905e20cbc199832d07460b7c48d85d913ba27144ef89e10c8a04ecb18415fa45a3af2083c107006a41bc002958e822b001408a8d67026e057a0a9c137027a3ad208ac10d01f6359a083c017006a00e4002808f020e0e2c1d28ddf021a049412a88cd2aea084c06888f505ca1a6a083c0350072041c0868255011e236c10982ef1295041e09288fa81030e140404017806a005a082c3a102ee50bc37e84ff25c2133426584210362454a078c6070c2234da040c2550101036612a82d521d5024e85f8f8c810b245c48382691219020611782d5126d01ce30588e880e3082403640418a0a238c26f84eb0a7100f688d95ef0d5500d601e822100e249ac020803d019e449c01a807309f65374a8b8cc880e7023c667814d027a233a01ac073024600d427d94dd010900d6047803519ee42fc6784071a4d600f40388081224e334a040c07100e600f4067803902463d5412a902103ea4a4c4684071a4d600f40678039224e0204668860700e24fc45114081a24e01cc01e80cf00ea11b41f585a5031233e4038c52111c901061e3803d80e600e4078842b008215949e180710abe085493585db007a146a038c42b24b64f0c2b2825524d6024c01e84f509da13ac08890ff00e2403c0b483dd04c250ca01ec473007a50d4341812111fe04441a1403d89a213ac3cf803c808303c421580730072023c0208081238245dc07c88df2bc2041406c8137219e243a082c255020a42ec99e896b07161e4c0908ebe820b0b7408240818abe13ac088821521fe299405984530bb60f5c22c85b3000210d48f38080808310ac02091c101f257848bb88df0182009c03a825524d625f4059806100b6028c49281b71326041c85d933d208e25ac4cb825d0ae2403c7984107a38204140908e76820b0954790838501bb23dc4b54041808249ac06e84f509d60444278871921fe0584279843508b2479a06ec47301ba1564275811109e21c640b0858b09a90376239956b0686123c27581110e321bf4a558160808314140838041079604142758b7a8083010406e41078ab2085426d40f181e24f0c2ee80f124b601cc9e18039020e01d4348859b08ce12ac430879f091e134430594352866045420341078072095404940f1807201cc078926b241239e2078c07501e21a442cd802724d6041c8e092090182537407c90bb259e3a72083d26b020e127a08ad3370d05041e81d81530a3903c68e0920901f257849358e7681bb148430384a509be04f41fe845302ce025421a825d28d901ce039842b273241bc03980dd085601b41e4897c81bb41bc01c807301e201b4215926b01ba3714ada8dd509d6520c23f80b308a61ab41eb83dd000210d46ec84ff24f5037606e8dc71aca13ac532847308a6377421a811481e3041c0788a511b8d041e6e293af1b9903c621580dd8c0e2652039c0f100e643dc83780dc80e703c4083807309f65a42083d06f01e200e408384fb24de53746c0410787de19c4290956b0c360e9c27e90c50dfa10d422a8677020e1d4c5c888df27e22392083c6070d521b542de82070d0503c607880cf020e059446f9127217e57840868c990162195a083c8df27e223940838165a0de449c64f4107a24e57840868ca30a42041a078c03900e603c40b295e10366043407d8435087255946ad4165a4d6358483c8eb281e301cc01c80f102fa41bc6e740f1811e578407c810d009242fc6c04049878a559402488cb23f603c205cd06f087d01ce837806c807300e403980b902ca00140ba91271a1505d6002920924d63a220b2c17f02ca00e405c8073019e05d427084fb2a2e063c23384fb2122036c34885a5185a048c1b3911b0d56381c32d8875083e4a2c34c853f1e32062c19d84f713da275c516906702f63b6a0bac17f02ca02e403980db0072063c3488123035205d427d830e82eb40840ba41a98246033c233933702ea13ec88d86ab24d21b5432d868520c2284426383f907a105fe0398165031e01cc0b280b909c200e4047812302fe06a401ac3c3006a456c02482752a6603c20d4d28500a613220bfc07302fe3c2408795e123fa341a0c4d3f1183a50da0bfc073031202e401c933701ae05fa0c4d1271a1105fe99b94fd019e23920b2c039017201cc0b293c3238245dc9048127031205fc27d90bb1e324cf43ed822b09ee19ec1538b6a82ff01cc01c80b902ca0304904926b1d0642fc73e416580e612ba0abd1271949052e85f8db280e700e405c807321ee052a039c0b90072023c0ab866924e21b6c0a68073019e0bcc35a8527224e49ac0bf8cc680e7105420b913d0db649c433480752786470406091772c7e124c24581fd07d6166c0398f25071a3552039d4fd02ca16dc1c68f291e423e3c30190bf00e63a620b2ce3929fa2ab20abc0390172052e1e3866924e24824085c68324d60e342814107a24e328205cd06f017201b206ed1270cad02e601c80b921ee4f0c83793bb227a405cab58d8e817341bc1d740b187862e9a01cd06f000a00e40588f8b1efe367400291271a164704275927929063a2435b8164816300e483780b10172449c682859927863dec0608f65217e3de4ab58156817302e4275906f007202c493c80dd1d0e16c48e093af290604847c190bb0295) (ReplayFast.packedGroup 6 0x20949264009802e000c87b8035002e000c2cf8023011e053401c812900b20024008801b0742148c2bd909907d61dbc37c85c70aa64a0200dc0170b3e000c0118035007204a402c80090022023c0a6916f005a006c36386d7009a025481590992c7209cc9094095802e1b1c0118129011e05342e280950b3e16342bf80c52699013694383eb009a2e2c37c401b806a005c2cf8009000645bc0168023007204a402c8011011e05342e38531003658bc2178637012a15fc84c96390bc9006e2cf928707d6013494e4011878653ea004c017004600d401c812900b2023c0a6859f00120e843ed857b21320fac243896a8013005c01a80032a0e005c0118035007204a402c9677019e004436386d7016a002400d80cd2c72484c13980b72055033600b8023006a00e4094808f029a426205bc59f2c72420490985e51b4a155c0cd853c816b167c1f5876f0df21234049d4d9082100460118017006a00e4094859f249e171c04980112c5e197c8308f612d95024e00b859f269e171c9f38023006a00e48d6802d032a04a402c967707d611a437c91ed01261e74893958681270edc01280af05620af41cf870d11f900e6001859f2b7a1b749a385c70446148c2bd913d005a00e42c6857f0bca179c37c86a701b60dac4564039a27a023c0a69507224a4f9c07e803909160fac45680da807342649f383eb08d21be42ab83b723da14f40128661015e0af45ee9678806b005c00190f7006a005c2cf80030046023c0a68039025202d402c83a10fb6024c1f580b72d221dbc92785d70b8d02de235859f007e171c244857a807f00fc592405980061fac368850100b102d6094808f029a167c00192872aca0f14af194c907421f6c04983eb02d611a47ff8a028127209c27788388073005c001808f006a00e49e18092812b20a4277883a8127167c9a3822300061b742e393e7164a209489e870c80b3127450b84a0807f1c3437c82bb20e900e62cf93470446000c36e85c724b655941e29317077e49bca6485570a7a18a425d844916ca484a01ac0170006167c011808f04aa4f0c9e6913d0ff243dc0949677029a00d42cf9287021e1f340b588fe806b3c84b0d8f29027a19ec48c4023806a052c00b8039006a01e4002808f24e6008c01f805922ee0304126809303ba4f0c2d085c10ab642ec1d087db1e2e25c44b9894b12ea159c05a4093811e093421580050126253416890bf1ea1024e0028f6d217e3e1202cd273000a14bc2d680558eea1a0a01fd209007300d401c906f020d00e601a803902be001405b807d000a00d401c80b700aa11cc9dd8db3255e48540598435026a028c3cf803f01ed01560028679231614ba01cc039006a043c002807d1b190126367807c807300d400b80050072012427d956f20de369a024d06f006a00e4002808f1b4e04ec0928048807300148378678806b00d401c80170b3e01e41f5846d08b21c8402c80170126015497a8d2680ab137c09e80548127005c8e0917701f20894af0838d1de900d600b859f00f20fac22c8039006a016608b90fe806b005c390859f00f20fac236803480ab0ff404a84b1046a1bac9094035806a01548938d2680ab47bcb4c8c9c8073005c2cf807907d600e4067846d1dcd00e600b859f000601e41f5846d08b21c8401c80c100463c8410a8092807300d408890fe806b00d48378dc2806b10ac00b80032bc204341f3813e802f00e401a8385002e016412a842b01ba3b9a01ac059006a015200bc035002e052a054c4fb0e7e00f42634055800a3c9a00bc01721ee00e401a805900aa4824054838504aa0014047814d02a6243447b88ce815300149358e9280ab00e401a80590152015400288850199015602a8035020f00140ab40a9815200e402c8164819b0c1c03740a98072095402a8059002e00d40028ca51b4e0e148f78dd109f602a427b913d1bbd02a64b780cd11c5015601c803500b201540b280051b4e0e1408a405580b201540838bff026602a2083c00500b200d401c801700aa059c837807903ba166c0b484f71bbe094c08341699bb6369c10384fb04aa06f20b3c035000a059c26f8f5082cf016401c816500b200d401c8005286a369a02ac05509d611ec02c80170072095447b81110266059c48088fb09fe1e4a0b3c21501031dd4790405580b200d401c8255000a23dc02a8f9502662ffc1c288fa80ab005c03c8059006a00e4002805501020774978859b0792041c0b2c30700fd041e6ed8da71bae081c81d408189be095447b80811e41015601c825500b223dc04780350426005c08384fb00aa4bc44b7806104ba249a083c059002e00e40478199020e04f4a1a8f20820f095448985010f262fda02cc1071dce041c02c8035011e433c002842b07d2243a054c42b1381017609593a280b3041c01a803900f2059402c812103ba0a648e080cf04aa023c12689c113ca044412b4059820e3b9c0028039006a041c0b2808f04aa084c05480b7274611cc21580cf12d6253412c825d1276249419c805d00c2016487e9439209d02a65c89005015218020b2c107006a00147a582151ea1057e00280b72bc200147a84107806a041c09391c102970014400413b800a052c6e84107827600d4002810702be376a083c0350276041c1c0803920f2045209dc107002e00d401c8255000a11b409283a517ba)) (q (ReplayFast.packedGroup 6 0x1472e4199800a38120c4c005182505fe0cc806d02fe062434182050d9e01ba0c4c19b009e462c0c4419b8316258c91693c10a3906660c58195009e066490491f703124ebc2524199831614740ca819922e612920ccc4050fad06560c5800312c50456002811480e30fc4038867082ff05fc0c5400f801e000c0ca860d0c1613920cac6110c0616c207dc0fb021a18720c7c385025223ea0c5c00509010626076852e82ff1014257417dab2e110a0bad5970a6905ae0028003022905a60028e0e81db03b47878cf5000a1fea0afc11f226e050428381df2a1103b667a80ed02ca00ec0af802904aa17440ba415f83de3b22076ccf502be05ac7a480050ba204540b2803b02d209542e890d3119256e4745824b03764c5c076817d128253cc7a3417d84aa174403b816902fa0fac0bf84172d7a26520bfc5d104aa05f4869803b2b72092c0dd82af119226ac49685c7134a0a742b595f912b505f6869803b2b72092c0dd88c90b8226ac49689a50ad63d1a076d0d3036a0adc161803b2b72430403b8029063e00944a180ed07d617043b081a081db03b445f416b82d64f0c67a4169800a17440b48e1704aa05ee01d802702eb434c46495b900c6517c12541698bf605a40b5c0050ba204520b4d3c32261059e1e194b482bf057c67a81fd04c605948bb82552c76174401483431192434c9e193251e8e15844958f2c82cb001470b415f800a33d470b8343007609542e893c32182434c0af81650052018c99285611e8e3cb42a28b9112e505960fe91772c75057e2e888c882b305641f5415b81ba33da0acd0df02a6131a0abd31305360b5c140415388e21a741f5414b8d2655ca00cc28d003202b48c98894827f0814257413b800a395a08ac48100ab01541a141078d4651642fe405580aa04ec083840515f5041e20284eb019e041c1b29156820f101406784eb008e56e4a068255175a052c215813f0d0604540838505028e076c08c414b8296045c27591430cfd052e202842b02960f3445b414ba3e610ac005821f04aa2eb4202940d09d6033c09f8107022a0fd4282413b80aa04ec8c5813d877a19c209dc13d02761014067918b09d604440a5821d0cae10ac05281071382568c1f9414b880a033c023813313862704282904d028a51fc8a79262827f10ac50e413da31619e4a2c843e827741bc93c861c826f14d4a2c844080ab01541a1411583c2143450e405587b2045402a813b27f604da09dc11500aa033c09b811108562704935812109cd04de8c583f0822b462c02a811527f601b208ac42b09d6033c50e81070a1a1b4c2f98a23022a275411393930cad0456133826504b6280c4e5966913c9041e1ea8a0e80ab0154257410580ee1db207ec0fb027226e206ec1212381005e9e18089002e15ea05dc219017502de05b924e819b1344a1f40c5844a02ea01cc51f007253f205acd2d19d20c4c68a40b18cb6595204ac59f0bca220c9ed409389a22fb2047d49305fe0faa03cc6af0d6e150202cc62929e90136314915c80730f0c1df8551237e406c2c84023878602c4507401b80f211b41f540178b3e01d41f595ff15ea141cafa873d0b8d00462cf84b9097e0fac41e92128013167c00d8a7313e90016002802328ca005c2cf8003001201d41f59287004600442338ba1085600e409682272b9e40ac8bb924f0cb2033c026815b05561a2405a85e50afe1052026d24f22ee40ac2cf807507d64a1cb3b80b50bca02dc334802b0ebe219a01cc0170b3e002403a83eb0022119c2158ba10fee4a1c011808f238246ec0678039009a016404988410ca20aac37182270815024e8dd859f00ea2e843fb83eb08ce023c05a80952056089c14587db12d5016600191bb009a470402c404d8006167cae792e109fe1bf490881050b061d5a01cd1c1019e46ec8de859f00ea0fac233842b007259dc04980b50bca02dc81582270516013205bc6590a2614f205ac4b70189024e00191c123760166067924f044e0414026c7db140500e600191bb2382167cae792e109fe1bf408283d10bca01343ab85570d9a1a2c15584c28023005c2cf800900ea0fac0118039002200d409682272b9e40ac28386f90afe104201ac59f00ea03341f540118012005c00180392786033c2cf807507d6016421580350a0e1be400884110b06219450d4035802e002401c80032786033c02c95cf006a005c00180392786008c05b4035802e002401c80032786033c02c859f00ea0fac22c803480b3167c001807507d611a402c86f90022111c049876f091a2e8c20840938b3e171c2bf85228073005c2cf800900ea0fac01180b5085600e409682272b9e40ac8bb924f0a0e59dc37c801b019e024a01cc0b50856023c011814d002e167c004807507d646f48e091bb15ea033c0fa902b0b8e089c34984790b9a00e405bd12704ed00e601c874726de02da05ac0170b3e002403a83eb019a005c00480db019e167c03a80592cee03743b780b507a2104206ec59f17b201648dd87db011e01d41f5846b01fa46f437c85c70a2614f432f896a81b7167c03a83eb23820336245857a818b130450d40b782b226e204ac59f250e42142e290a505165382004c02300120176844805c809b167c2f285c70eaa1d3c2bf82e318e900e6526810915dd00d60478023029a10ac5268137027a43fc755401b964a) (q (ReplayFast.packedGroup 6 0xfac04686290c762e8423a8095069e105c08e814d0a7a171c53495f5002e1dac0fa88af2be223420a6c07507d611d45d0814c82d34a042e3414d806a022479093c3278a0534784812d010e022c0678007208a09bc158817705ea241413b81c511a1053666e93871db9047601a807507d602345d08475012a0d3c07e8007103d03f6166904481d3011c1bd40c19102010c0a7964a812b089c20b88b90b95023603a83eb01823c7c03a83eb011a030407e8417023a02542e380e90e264ebc04840e9806a105c9e280e90112141c371850f0972194404f844b15ee092cafb8592812b023403a83eb0182053408e8415082e17142c480951e520e84283870b136d025620b8713012202540d590a4829b047403a803507d6022c81c85c90b96001c84295b9208a026c85d8e8b2c9d047620b8415043e17242e5858d06e2421207ec075006a0fac04680e914b203f410f91f3082a047ca8380070b9245f4628876a81fb00d40608f1b008e0e643b540e9806a42cc8e092730076434c19b80e50599030601a92fd275a048400384792b96026a052c0ed1a59023603a803507d619742bd808d25fa4eb4090800708f2004404d408d806a148c2bd865d00ea0fac0468479094642ec008870b01220e8404d85e52856160c25a408d806a197494380890c8614a479080cf012a02342e390a503ea22bc468408d819e3b440464095a75e3152046c643013a148c2bd865d250e02341e885070d9a1cf4a4a8640811b4f143b581f50a0e44dc3a3874b05d500d6074859f011a00d4321801b012a3c849d7829c812b0224074859f006a006c0b280e90b3e00d4321838d032900d604680e900ea167c06080350d22025414693930539025617980e9011a00d403a859f0d2204b48de90e7051500d604680c1006a02548de91ad014a0b448b98198814b0294062c10f019e26f204ac035029a0234074859f018240acaf281b1019e0a2c0d282f701fa3c8201ac08d01d200d4096408d834203a4113902b249e1b642cf8bd900ea0fac0468169012a03145ce85130bca12dc20b40c585aa49e40c440958342031407482272056493c2cf8bd900ea0fac22c809515ea15fc20884d1077604720d0c0e9044e493c36c902b00ea167c1f592870c8626fc8c985130129031607482272056493c354859f17b201d41f58459250e03048de802b0cd24c0c3af80c501f2219c241811d840a45cc18940e9811a0942060c08d04a202340b491c101f245dc113822524e601d42cf80db0af60fac26884590182141c00b80e90362047414c81a112a625541c2830b09060bfa0d0c29117da06820d8c59f044e089476891ad0b8d030606d87211041005e06d80c1002d05a6001824e814b3c848b982f6811b06c40b480a5011a062c87b82f322e60822052c16924e6073c0b281b102d2062c334821f02ae46ec07c9273082e134421580cf13aa27aca418327014a09b20d8c16924e649c41104169836205a45f0821482d309340b4808b01f20a64167828a849b05a482b4215a72605920d8c16922ee073a0b4c225031606c4060816903de0f24145821507b608da0f7c415031500c623d8030836308941458169044a062c0e79025042a4f1411b80838bf6020a002c18b000a4e4c0d44005800a073a0d4c1b1000a05940d4826b2042048c93582ee835306a40b2803103de06c4197828e83df4cdc00281ef078653241d087db019e28020f7d11f042906c60d481ef02d106a60d49271234649ac18941a98cd206a40d090e9053906a633486db00624f1487b81a9071a49ac17b4005a2ee07f40c585d1009e167419c80ed000a06c42db85f50bde16ec35b8f090e0609320d8d17703fa0374b4f859d0b6e17d493582f0800b013c19c80ed031645dc2d581b10792001410b932d0a420a7c857824c83630ce40c5917703fa009c03a833b082613fc293851f009e03b40c5852129ee06c419981bc8677147c027833901da062c060802700ea149c0d4932d066613ac2908efd04990ce60c5847b278600c2199c3c903d21c7c806905b0eba0b6c96041a9835251a40cc432f83de0a2a196c69325490c6e3148b46832b4ebc0cc417fa0de0d4c0bf8683032a0454416806c832b06541a942f9886212ba0ffc3b9080505fe1a9817f080e0be40ff818b080a04fa17cc1ff25ee01b2105d40d085107feaf3818a827f04fc036417f82fe0d4c0ca811482ff0d4c0c5817f080a07fc90491c1004e125c81c81d9060605cc0bf8c4103160c6c17c9349290107fe0c5840503fe0c0c0b98229060605cc42841ff8606082c0ff83f082ff06540bf4005800a2e3a18fc0051bed0c560028cbc862700146f64239800a08e2187c0051c790c1e0028e2a85ff001471242f7800a379a179c0051bc50bc60028de485df001465442dd800a37a216ac00518190b460028de0859700146f842a7800a37ba14fc0051c510a760028e30853300147084293800a32ca147c0051bf50a360028cb0851700146fc426d800a37f2135c0051955098e0028c8c84b300146f94257800a34f2129c0051cbd09460028e1e849f00141f6424d800a38ca11bc0051c3508560028e12842700147134209800a3862103c005197108160028e4a83c3001472a41df800a38820eec0051c81073e0028cac837b001472c41b1800a38320d4c0051bfd06860028e028337) (ReplayFast.packedGroup 6 0x8940028220812700d49d78208806b00140b2403181f2046c8e082568047037409080cf13810016103847b0316093403a80cf004609448378257006a00c40d4800522e6096436d8307223e23a418785ff078653240cd4023849a01d40678207031641bc12b824503be024c8378257006a062c47480230336447c029860703ba00bc9ac81bc804741bc12b803503161844305813b223e008c18741df83161b6c10984df28d2114c0ef843508ae091c78c867b053e0f0c8ad42478316024e2808092848b062c122917328d20b749e28246849b081c0c5906f04ae48249e18247a27a09148b982cb2ad60c7a122d26b054d08969e1818a840f062c27d8417031507de8bf84a683db28dc2b68a3a83af26dc40c8294839f097456a41ab821a270a0ccc6252ae1062615782df112505a637783fb00ee011c3b59257278a04d40b4416d86960c020adc5a3014d02d608f86d3043a354c1cb957d2852168c0fb82e722a102aea158414814f01dc1f540158b3e005203ad06f00ea324a052c72128950206006814306ea027a03ac081014a01d467640a5814e03f43044075816a073c03a86690156005c20b865d2376087c8f98303014a43dc89e812302ae001c04780f1259a026a05ac47b0156005c1818199044902ae67d80a7810233b405381cf0102056c05280b50156468c10d90391986001c90040b582b619a405380a5060602d466c859d0d6e1c720adc6db02d9052e0a5876e81e3022c24a8100814f02040e780a7015633b4334838d19b1029e0e7808119da438400380a681572dfc78440a7810240e4043821b024e048468292791989024e1d280aa8103029c67a817f01e242ec04993af0101024e049815a81e3024c078815ba65a3362078c0cf014e09543c983a10856280a053c17f04aa033c89e80a720424cb482b933d0f26236a053ccd90127029c0ad80930c1210540d58609227a34dc06790f71a5e03c469883c31a32079c21c88e081e303c42be415b82b607bc0ad809304aa10541ec415b812609540ad817301ae07d40eb8cf882b7029c0ad818b07860a4c87b9469040d056e053809304aa0f641e190f719ee51a467840a799ea024c05381ab02b604e40f6415ba4f2330a053c353014e080c293915f19fe42ec20b84d1287e330c9d7815a814f33bc10183408127024c03d818901fa005c18191e3198645cc87b8cf6812701ec0c48093014a029c1238225a75e33da053c093014a029c00b4093802e01ec0c487430af611640498cf4842b119c848911b0836381a102ca0505a628c20f5d47914b9078632886de83a3043437b407185f201c20e3c36d066200320dac487174a07420d8c02b0cd201dc122415380ee0f942f08153099d06ae01a8314834b13dc5b441a1a09a44e20cac2c1008622020a4c149281d062601a826282f704940064169896212cc22c8435037e555a09cc145268a575c1ce809e800b00d400281e081fb02242038017012a439c28e40db809e033a04ac16b006a005c18191e2812315bc2bc8b708097167c02540859d160264137888101c206d4012408386fa0a5200bc075002e168c34985c7002e168c03a80350106021434183eb0d3e11dc349808910124f9c20a84170b9616242bf821f0bca03f428380450ea25aec06040858d92168c11385ca8107005c31a86250c7218dc31680750d75005e00b808317c21a0a041c017006a2f848f1913d0106087c202865d2376105c20a811f23e643dc24a80070b9e026c137917d259a03247fe82810b1a541a041c035002e2f848f18083004e00ec06d830d01f9020e00b803517c243dc7908f09227a3ca48f1808900ea0e8404193c5082a105c04680fd0312011406095f70272021404c8036811b167c3a1809d0df21dbc0b44083802e00d489e8be1074243dc7848f29011201d40fa88af0106167c3a1857b0df24e6c3b785e32c3226da041c0350112005c5f0913d21ee478c45781f51e120e8404187db1589020ea1582cd2735005e00b808d012a0654041819902f63c7c01a8089033222bc0fa824701223a445e1947a8123128c7848417125a18440484199806a091c1a74083832a025400b8f211e3e116c26c80831e1246ec07c847e810702242cf825502f633bc0418f2282f7167c0bd80348107020c7934195811a4f0c11041899e120e8474985ff0fb625d20a6d2470d0e1c4204ac035011a005c2d0859f07ca4bf49d681210016001c822809b012a09bc15c82c501923a2c20a94210782053417e81c6829b4fec1e84095802e00d404693ad000e026c82285a10b3e02549e29265023b0f0425e8416812b005c01a808d275a001c04d92fd024241149b2800b27f6167c1f2811d012a095420b8415175a12f421583d1084e071c9358c20823b023401a93ad000e411400b85a10b3e2bdc04d92fd02424d94adc93fb044e047420b8415217612fc06783d109a209540a681eb0b1a173c3549483175a48649358c1e829b159421585ab05020d2492c85cf0b120954514814d0312290c4f98a410d1e19220c4c60f0ba61e6c51f8bdb13e105364d18a290ba61c6c51f411d806a4eb4003859f012b220416182b7012a00d49d680070136002c11384170b9e12f436c96132489025601a859f275a001c44082af0136089c04485bf115242ec84f8354811b005c2cf8114802f05ac01a80750112))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec164816f01ce1b6c20a8417278a11340b88185031a41bc5fc8dd117ea17c45228a2b0de21bb421b843b039a29048ce85830b1227cc51e8a390c9e0aa20e6c0350cee268c1968a22831b41bc6d64185800205c4202807526fe4e1c8378db282e30004202807502e2447caef8fb882e3447c7d7416f814602647a981530db64f1407b906f1b6903de0008405270e01d205dc001014603bc07b815b023e101403a82c7281a02ec7a9938718d102ee05d815b8002010c0a0809a8177000407780f7023e41b416380010cde03bc051870f0032101403a84f70176056c63f8c7d0be241bc5178bfb0db6141a0adc001281a1bbc9c38c64817729145148a49146a1c9c9528a4a813309545d6800101321dac05ac4052a0d026600081410132000400d80a30032047c202959d0155026600080990cd202d40a080ef01461c3c00c811f080a141c20c83d1281a0b1c96d86e502662ffc05d850714be1ddc5b14099800202d40a08405019e0264073841502be006c00c815b03321a120afd42b0001056e00086db003600640779045031a09c4139823105d60d349d840e78146054a04cc001080a02d40a080a3023e4f5404c80e702a7141c20b40e7800200d4202811f019e03bc051870f0032006c36d84172b3606340cc868502a604941ca877f0b5218ec22483c1096a000420280cf00ea039c469911f1e65054e00080350036066434285150102052c15181fb05be2bb40a985ed13b63fca0a9c211041e362a05ac0010282028c08f840522f202d205dcf29021e054a05ac0010156141c90584190aba056c1e840ab8002006ca83959b2815006600080ef023e101432e8417082a006405180ab0282042405d80b50a0e006ca0293c12b561684acd816f2a0e056ea1583c0822707345f94109800211dc0ad40bb800210140558417014602ec28380ef0032047c32e801b2b3611b436d8141026a10542689507285650341e095e31196199407c8109043255a4140838102c504260008035080a0d6c0c240bb800202ac05180ef0032105420b84d10cba047c202913d07a250aca06925702be029c22c80e5117646ec1e0917d0c6617242e380bb04e21aa43a3810908fa05c408982851b8905c6000840500ea3b7c9778f92821304240b8415f8002105420280ef00320f44a06942b227a1c4c04080ab0282028c32e85ab023e0f942d0959b0782578c465844922f24f7c1c986650c520b240af853d0266005c10f82a30502499c0008405019e095418281df040e183c3cd87ad0c8e2892103c30503be07be2b38573147d077e4ec89ef0632281a0afc0010156028c20b821902bd05c60b8807d1b8905c68c591591b9902ae00080ef0032026c0558000816b000432e8405016a23e4abe86d3072e1754ab440ef800208fc0a1809e80330004202801901464f1403a8c43270e30d200cc001278a5464077809b01ee050408f8405058e076c0ef81ef006a006c2d085a3002a00b40b88025015a0064852879483df00040ef80ef0136050408f93c501ee0b1c0ed85f90146105c20280750a0e0e4c9cf81fd00fe36146c3938722b2045c6d041df800203bc04d8141023e03dc16381db0bf2028c20b91e3043e109428340f784aa2eb2077c25501ee2eb407740f78002001c8f98415082e0acc311862d03be020407b81ef04e65abc1cf809f246644f42e086310ef6029c07288fe83df000420b841503be19bc00980a3278a101403a81ef0a0e31cc0eb911f18d107be00391f3227a18c43bd813311fd03de000801301ee16342e783ad18e61b8c04c874b04f903de0008013050209ec1cf80990e96504c07b41df8002004c051821d03be1634abe850704f611b404c957683bf0874a0292dd0a0d03be0008043023e0b1c0ed85f90102077c00391f30026028c20b8507072609fc9cf809903fa03dc07783e508b211d423b80f9214a171c354848300de36120efc001006a17e4040801301464f140f38417023e006c2369237002a03dc24980990cc609fc36294a283bb42e43ac41d9a9fa3d1477b41bd90e61afa066c0cd082d04ae0b2812a83530004110805d004e051c0b291c1025a4cb420290bb104245dc1a881d900024becb1f83c90856237c06882e905ca1a841428fe324f23aea0cdc321150227da0c6c001023e41b42d4862f0c7a45120c5c8e911b609a4468405d82ca017209cc1390001054e0008405239d05160008473014e0514a3984cf02a613fc1bc941682cb046c09dc0a32896000208dc001023649f41108035000211cc96a814509f64cc4348947321ca1a9c2d2941902f6085208dc0010e42028c1ec40b3867a463a051c0010166028c02a81451ff5028e00080b30146010c0098473028a424c96a81490272046c0ed95888237000405580a281cf36d46b18dd8816700049a2911901ce02ca06ed06f027902ce00093d1024a0514239808101ed028e9fb800081271b742f940778252446a02dc21b103d00d603b800080631dbc2e34005878a01d2000c035272601d40c581ef078a024c002842b014600c408d84eb00b649acab580b329060c7c0ee800101ba1c848a4825280b7062c01884ff00b5028e08d823680b713ac0598453031a225c5bd8a1d014610d41e2805f00b6018456e81b70ae22e5a06ec03124d604ec3568b67063e037403e8256827704ecab5819a8237) (ReplayFast.packedGroup 6 0x1ea051c069024a0004121804728fe006405c84050a1601ee06780b90032123c27b81aa80d301ec02cc0b9003203d409280a300b202cc071850b09ba039a02cc01901ea028c05c8102803b000402c80690032007405c840500ea028c285813703aa447c06540b38172006406a852c80d30004023801900b2007405c80a30a16075403492c9078215fc2a785550b0603cc059810701ba55bc03285cf0d06205c30d4107806a075400c810704aa2eb424b865b0efa0374aa3928a8167000405180b90032142c20292d080d3000405188cb01720064285801d00d208fc09e81750166112431486372476000400e80b90032028c28581d5080a049406786830dc2006c03294270b86186c36188d2816700042368141040e02cc374413d8002232c23691790282081c0bd86e880d3000405188cb00320164083801d04aa2eb410487c1089245e40a1863b03b601a42aa83b5032e05f409e817482fb000400e80b90032028c28581d5080a55bc0f1823a827b18dc31480b90dc204f496f4069806a000400c8059020e09545d682090f82050c0ed801d0172028c28581d508da01a40ba878101b905d605c80190146142c25640698c52007405c80190146142c0ea8059020e09545d685930d120b8c13c806927fe0372034c0350c7601a409ec6370c521b84445966680b3000405c824300b2011c2a887c1187a41042f54059800200d412a8019175a090c24d8209003a000c23680b9080a01d4051805902ea17ac2a9817d030a04f489b844d0a16060c06783950ee2286a0c2c00102fa090c05c801d08da028c02c81750032101403a94c70307142c392818482fb000412180b9003a11b4051805902ea17a42d385eb093600640018255175a19442c290f30dc202b409296672c1a222c13c4175918a138c09e40598002090c0c6817500b2028c00e80b9003205f425693f9055a532c8ce800d0305063600080190172101403a8185a23e108a0bac0010146090c24d801d017209545d681750036169cb1c85eb0aa606141b682fb072a077a0c2c001048602e40518175003a006c2d396390bd6154c236825500322eb424d8209027a050c89b94bb072a0b840c1c6830002006420283cd07a627a20bec0190172142a0bac0190172142c099413da82e0002099c8110e5a04cc398872916e504ce3968b750e6e2f2a00ec0a30002006400e8054820f0634000401d8002041c00e801901723f3c2848255175a000c121849b0412064c09e85eb0aa604cc156839505ae1b94341800d12b104ce05c8255175a0b1c1c7813318c504f601a80b906e60a52083c001003a02e412a8019175a025407a824309364384228809d04125aec003821b261652ec3418fcf0a12021c0e3895881eb000400c805481e7000412a8bad055a08fc0cb40d5ab2e16ca065c0190172108c38b810680b3000420282e90032073412a8bad0412035200ec001003202e47e785090aca09545d68405022a174400182430936082402c919d0196497c51789e7140a27b400e8a328197078434a80ca803b0d8418e872f00390166000825500322eb408a82430936082400180b91f9e14242b2840500b203d407982c901aa081207ac001080a060a02cc8110e4a0164926869508924b0c36f865b143503ce0008019022a090c00185d101723f3c28482550a823d4c2d9861308b61e643b380f30de61acc23e40f38002101412a8a3116d62cbc824836115d6069c11c40cb8b4e17a200ec6130f321e843b3907d04720a9400e40b98002095400c8bad01720454121849b0412028c282840521c24c7c7fd809d041640540a180f303bd02e6000801908da032c09e80b902ea037409191f90492002c0a180f518e6213a0bac0b9003204f493880dc817304f405186d1017208741cb812506b20d741b195dd25ca30ca05cc0190d0602e406584d1021e058409a815c8173000400c840500ea03f488f80b8820f05f4083415d8ed6000209ec00100321f9c202807520de04f488f843e827b0004202801901961344a4640e78002101409e80cf0355038e0ba85da819700040ea80a3003210140658125019e1a0c073815d0ed6038c0ad8001080a033c0008255175a057408f940d0726238c46d88d909be0c2c0ba88ed0da2176a0aec001026e137c47140e78002095400c8bad0006090c04e815b0936027c1c981430309032e00080a304aa00645d68405019605040a180e70486438498f809d03ce126c105913701e7076c82482e72ca1039e00080cb028209545d680f3281a047c1c980e7119a238c0ae88da81e7000400c80a3080a04dc26f81b88197000423680a300321dac37480f30026032c87081f7026d075693881d484170004022951a8413000415882bd0282475a103c001028250e20efc001226e475a0e6c001041651643d48614831b082ca2c8614820f041c000418584fe09f4ab4823082e306140b889cf0aea28da0c2ca3d13a215ac51c41718ace15bc4e640ef8f220c8c1948317166100660008405019e006205ad3871b0d02667d393af1f5d006600c913d1dcd006612a8bad0146026405a81530002090c0ad811f093603bc16384a92a42027c00c86db082a105c118938b0afe53e205ac001263e02d20b7c6b10d5a3c9205dd3871f79026600080bb0131039e00080bb880a033a04cc09901de028c387815b0032)) (q (ReplayFast.packedGroup 6 0x6da0f5c0070bb1078eb5d800083c300d43b740c7806a031a0efc0350eb9076e3a1800083ab001c95141cd800e3c620e3d473000102fe05f8000838330fc00041b9ab7200020d5c0350df5069e993800083374b240004197800e52d400041958002001c1ec4193a81a00020c6c0071d15061600392750001060e89b800082fb1f04000417b806a1a9a0bcc035259505d692b800082df001c99e4169800e44aa0b1c0350d2d056601a9190813b02740004157806a18fa050c0a1000105460038e82808b01140004043808600020a5c0071f0d05260038f14828f001c7c04143800e36520a0c03507d504f6003824a826f001c6ab411f800e0e6a08cc0070741042e00383a2820f001c7bd4103806a186207fc007045d03de003822881eb001c11540f3800e08ca078c0071e2503be00384ae81cf001c76040e3800e3d9206fc0071ecd03760038f0a81ab001c0fc40d3800e07c201dc03b0001033600381f48197001c76d40b9800e3b6205ac0071dad009601a80248137026c00040b3a08a0002053c0071b2d028e0038d7c813f001c6cc4047808e000204cc00728f207ac7c340958002001c0ca406d800201140d7904480bb001c15782bb0745016e01a80010c96020c04f405980b228f45208569147101660f781ec80ab08b4003d06f000d01460008035259230fc92b876b117605e200cc03509f6119c0ac40078032000402a806d21c2001c121809f263e101420a841700b601ec89e80592a0d0066000801900da090c04f90e1005e197498f849b00a2047c6028db123d20ec46e740198002015403690e1000e090c04f801900d243dc02d805c80db00040538055014601ec03680510032101403a805b000e411404d826f0192105404a83c101324e1c9358eb2814f0154051807b00da014400c8f4f014e45cc75e40a780020144051805500da01ec9388f4f080a033c89e80191eba00d4000808f1e4a04c427b86ef146a27fc0a58a4b07120c4450689f92d7640d2051c0511b16015405190f700b9028e0008055082a105c08f8019080a028c1e8803180620002051c05500324f1405180a68063011c3b5925700620f04064826e814f356c8b98dac8147000420280b500e901b601a80010cd2006420b8017237647cc10f807b0606001c096808f02ae026c89e92cd01e100c601a917d2b3600c404a405180a2029c0364051814e028c02880191b8649e46b0405980b2161c9c540a78146015487b8051003249ac6b040598002006402c40a38002014402a811f0032128c0518047263e1dac137806901924b247fe83c30a8645f42ae86270d16029c89e841709a202cc6eb84331bbd02ce00080550786495c11a840507f605a46ec85ef295d029e000801909460154051876b008e09bc06492c9263e3ff404a92568147014407b8d8080db0174028c05500a2000433485ab023e00642028415082e01ec0368ec324e2086c02d8007208a438404d826f012a01a40648ffd014e028c76680d701a5028e0008415082e006403d866900da3b0c938821b00b6001c137809b0192411487080951ffa029c0348405019e15942838713072e04642c680a30172054405940a380020a848458625014502e651d89dd0b5e2902059c9d313de16bc4f940a7800210145df83d10b1e0a0203dd0f7035101b601a800100320c0c0478405082a105c06786690b5601b403d805b025a001c045904521c2026c138827300d20a6c1e88507012a029c2c4874701de066c50540a78002164c75887bf014705343a840958002508428b95ff014d01ee01a800100da16ac1818405082e033c334913d00f21abc03d849502962c8c043407b800200d41c4807b14162e0414a87052c7101ee00083030712292c5218a0b0e365aec1cf82e3148d01e677494691e0101b601a80010b560064181808f082e1054334811f008e4f1498f876b24ae09bc76680d729fa01a40648ffd05365084acd80a72bfe122489e94e516910146028805480b7006402d903880b3411413f809f00865892028c001080a01d400c841709a20164874806d01be086c07c9039000e026c09a816307020a040e0805080db3c7c0668e7080b349c400c90e928ed015602c806d00aa00648b9851c80ab1294000807900f60154341407b8cd201e42ee807b080e11bc2ce820d039a02541069036812b000408f814704aa2eb4247849f022a0804a80407b800201e42ee801902920c0c08f81cd04aa2eb40a382c70e261abc237851d080e03fc1c494590be20834255925700f62dd454286e5092a069203dc27305c60a0c19240798002006408f81cd04aa2eb40a48147058e090c1d4810b00021014254821b27a901a615891d880b303f4036401d806a1c4434e88568033006400e806d00320164024401d80d2085c00c809500b21a0c00e80b900f21b6c372807a80f3006404a85dc80d3006404a80590172490c03485b30abe05bca91406980d203e400c80590172490c341807906864814247407b80f2035ca7e89a880d3000400c809500b202e492186e50d0600748b6911901ae17742848fcf00f253f45d840598002016403490e10242086c98e4069800201a400c807b087e101488f807480f7000498f80598002006402c8055a4e20152034c00100d2006420287de80d300040348243008e51fc05192ed0002006405c8509080a) (q (ReplayFast.packedGroup 6 0x49e4730406780ae07f481c80270062022c82b8ecf102a049c7a481a9275e3d3a02bd06f0146038c02b80b11b0d015e03881eb00ae019c02794691b01015e06d805704ca23a2071c0711b0a06a411e40df85d257ea06cc37701b2073c5ae40d984be098456240c3891605e205ec2b1018602f40638063030206b2054c06d043502760ad809d058d029e08f82fb0201021601681a680ef050c9d780a6807b13ec04286d103fe0772008c1650152004407786830d4a063a008c03d002201dc058821508ce13ec263869d03b61b4486f403d802200f403bc1290d5500f60088077092e00f2054c011015243dc0bf40a982ee039c05486830d4a04a446640a9802204a408c84fd08ce02a4b534011802205dc06c80e7025e199c46640d9835205fa008c0df01c6361400892791ab100466c2803b025e199c00892791b09004604d8d67026e13ac1c28a8300220362071c12f0cce036c0718143255a368a071c0310cce038a073c2e12bf5038e3ba90ff08c2356206fc5d103520452065c2af055a04f2033c0290196031403340d5807602ca028c04709f6026c0ba92eb036a0f0c0cd404f800a0142016c04f0059034e02780d4819b013c0694075809e0332033c06700e9018e031807480d701ac03a40cf83ca01d2030c06100e9032e0f4807480bf017c03a40c5879201d2013c02700e900a60148074807700ec03a408d811a15ea05cc35503f502de38981d6816b4e9c44940b1a1ee0652055c13902a5023e1718188810302040474033806603ba033c03b00cd018e01d8062813f4f0c03a400f8e26003a04cc1cb0061025e02383c080b30b7c085404d833248a42174039821a07c2018c221006200e406e804701de06e40ba815d009e43dc89e93c5082e073402683c10376134c93280ab03c2189c104868503de075a026c0c9117611249148178806300e406e804701de06e40ba815d278a105420b80590062013489e81b508da037c9e080e902a2232c3324059882e4f140ba815d008e12f40df8228809b0164026809725de02e204bc0dd007203a421a81b2809b03bc06e93c5028e041c8ac918b022e005c04f403981ba016402380ef26b200e40ae83c11176076c078804f023a0324224804d019a2bb407780dd008e00e41e0804f26b204740ae80c9089218a429d80591176076c02680cd02e100e604c805901ba00e402a80ef009e0474110802d1576084201cc0dd02ea177c2ab8059032603bc5d6841702f2134422c8039016202d491f81590d52025a05ac0b10072005c06e81750bbe03bc0bc8459082e134402c80b717da02d2058c039002e03740ba85df01de05e42ab804f00b2011c9ac811d02ba02c429e8661016e2bd407280c4816f016406e804701de4d642ab853d0ca6026401c85c5044e05d42ef811d037205749e4913d039a4b340eb40b1816e037402380ef007205d42ef817900b2155c0279359019a064c5d6923f02b21aa405880cb03aa2b82065c0dd02ea177c077817908b2105c268847c816f00e406e81750bbe03bc0bc8459082e13442ab804726b201640c98bad0a3e48fc0ac86a9012e149423e8106812f11f405a403981ba011c077935900b2013c05b8039012d02de02c80ef01ba011c9ac804f019e035c02780cd139a03c40e480e6813303740ba85df01de013c0239359023a01640ae80b701ae026420b808b02f203e4072848b01c60684af881d9143d02de05b85c88133037402c804701de4d6406b81eb2752035c02780cd0296032c04c8ab8812f025c065405980b2105c077405981de016406e93c500a2011c0dc817502ba059c11084fb036a061401881092782054417d80e904ea55e2018d3c502ba0f8c018418581de016406e93c50442167c55d822482cf03bc02c80dd278a037c280822081bf1a34b3b82af0309016606e804701de01649ac816680b3037c06e804701de05d40ae811d0456177c1e080c908920c6c02780cf01ba057407780470782032408e84490c5245e40dc809d175a4f7c034822d109644f4342805920de027a116ca231442287c2b38107275e051a115c0df01ba05e4112846d0441089607780dd082e047402381b902ba01a4110913d03c207340858224823b0474114c15d2b9605e208ec17502ba011c2ef811c82a303bc2808495039a04640eb40e3a2b249e40a840df81ba03bc0ae80e9117605e49149579082d037688f80dd272603bc06f90f701c503769c380dc8443013c11042258d1a075a10fc3e5253a105c0f085c6843b076c10d40c183c60b8c08f40858a02488c3688c2880032e040004007800e03040004035800e000401a8084829b053400040e9800e03a4000416d806a05b2040c0810001059e00381670001020e01a808283ff001c0ff421b800e2204000413f800e04fa0dac035036906c60d88000843300d4404408d800200d404640a5800e02940004071800e01c20f3c1e70001041608280008023001c0084217800e23da047c035011d00e60038038842b00d43484213a8fe0002108c4630001083e0038402835b00d400381ac826300d4098420d800e313a105c0070b01003e003800e841309bc000419183220002103cbb50001081600387da812f001c04b4177800e05da100c007203107e6ae8800083ef001c87a41f5800e2f4a0f8c0072d8107be0038bdc83db00d43c041b7806a) (ReplayFast.packedGroup 6 0x84389802b01b623b4474803d0e9a1d1401a88eb11de191434786b90f761ed43d690c912220da446888d505be01d201ec17f01b603bc07e868311c6137c88a8536805700340778683070a00ba010c00d01de1a0c1c28119005d007607e8003027603ec0948c4d023223ea006c0070056003427d81ab04324bc4355803f006a04a40af8145042607e401e8ee0801b105c00e800d040a046402280070b5611ec34680331ea610540af805b016606e4010800503ce02342b0804903ee2482024c975012225b421c8fb6804301c44bb897512f625e4490864500ca47fa00ec04505620abc20a815f041211b410e400d805601cc0038501001a1d3c14b801d249e081c07b400d800e011401580870a022a6c03982070042050402485a30019021e10680f70ca65612024ca9b0042574c24c4045813e00d42b2802b000e16ac20a913d00b6030401885890b06163c102919d041a24844ba897b12aa25c44b981730386193c2e9854a805743dc89e8119040a0114015809e808b005c20a815f004e036c067403f89f6477c35590b9038e04a200ac2af05ce00542ca403781960362019c0b7136e0dfc1be80010e0a05f42cf81db007e48fa008c41500b6057c4db80b32cee003e065868c801b0ab41719182800f1b4408c800d000603f400386d1001e00d442080cb0da2003400380fd001e00d442082e7006e03ba007c683010e03bc1c3800f0349003620b8007802212240ed84950dae1b440a081ed0232170c019866f10820abc156800d10b6001a008c4950da213ec10a8119040a03f434185c3027e00443678a6280671b5c3688035205604c40198089011e125424b87250092082c02280cb00ea067442289d4808b00cc01a80450165023e01a8033008a1b4481585c90dae023c05980cb0149023e024808f0a1502969e58075835e034a022c0450076497488182d901a500ce368902b026200d403a80a50e4a01240e68f2928f2029c24b8ab7082e00ca053c6d11e52029c7688308814f1b4479481cd231e043c41940a5806a1b4481585c90dae142c24a808f882a020404a815f0412086c161885a80eb01d401d80a88093105c0bf4035806a105402440658d1e2a92024c06500921b4434180fd000600d404785cb0b8e14cc07b408f8b4616840cb814d03461d4429991ad0b82023c0f180a680cb012436880fd000613f4b53813b0251012634180fd000600d40248215023208142d0813f032e24dc2e081a280931a0c07e806516aa186a01ac0ab000603f401a8205023203bc4ba80490cf217fc30d403581561a0c07e8003006a02940bf80db11ce23a405c86cf0162233205cc0ef0cf2174c1c2802f0e8a23ba058c0ab014a13f424581410b461b44001814d0ea207fc0ba80b303a600ea052c6d1015603f400182970e9e007405287ae815744f40398097078600d420b84fb03ce02ac36b8495091212440f081ed0b86164c036821d0026471492282bf000d02ae0398097013e13ec08c8001136e3d4c0408119136e3ca44ae820512e625ec2e980ba812f076c9448190806b19cc01a80ab00e60f0c0c88096815700d400180ab076a03a2055c003012f2bdc2b180450165021e30d81f525ed00d62bf86730a8618f42d0854f0a9a08548c280350f0e021c0bf83b30845021e2d082150ce618f40328035843e0502013c0b30136009c0439039006a02f40ed80e50411022e0f1810a80b3078c02c4079a2b207ca039c41700e618e431582b7056a0aac15c8289050e13ec280870d0d12042c045803b00f2058c104802908da5694ad5821d092a03cc05c408b80e6140415a84fb0c721c3415582b92bf6042c31586892bc62eb425a911f18ce066c1e18071031501e601d802702c501ce15582b914f6034446f407180da034a011c0230329014e0f780e6805f05fc015c0db11b5008e011802b278a027c0188417005e523c02984fb01b601c4996807300f101c606d80678232081446d405380ce105a017d13d0056027c018841709a24f14011948f00e20554029911f005e026c09a816101f23b149958f1a80e3027c9e2911f1dc651c481040678352141a015c02b00ce00ec013809b207247e405e90f70411019e015807100ce22cc20a406790964084023817502ba06e487b814f082e032406184d3012d00ae015808b0352019c038c03128f201d4038402b804602ac05881a9082a22cc0af80b30136408482b932d005604b40ad80e501c2050401284d30b4e061c04b84490c521b9c06d88e5033e23a2058c0ab035206c421580db1166283a055d021005600ec06a809b015606a401a40aba0ae00ac01d809b017a03540dc804f20424cb405590bb082e053c07280e102f6009408181b7030e018c10b86f505d21d4457686a909ae3e94a348fda81574cb481080ab0259022e02b80f52072009c058803080cf00ec013809b0372021c81c80bd2859008e04580671e9210ac9358111004639e2033c08b265a3b3c0a48127010e009c0e2806700e1022e04580f924d639e409c81231e9e45647a440cf80620e1446d40b1a8f201d448e408b8116408407a40a3819e018a038c0db11a1019e996806d019a0b7c1738075278a019c215913d21ee105c02d8491136e3eec9c38f5280cf4cb403680cd05ca237a02bc1fd00ae065481c90570116009c018806704064a8409381211d92)))) (q (q (ReplayFast.packedGroup 5 0x152004c41701aa13ec2808083009e00ec04d800100ae008c004801b164a179410480690a3207bc34680c7096a00a40de8055127d002620b84fb0076026c0008023001a01540048029017a0822006c00100ae234a004c3e50b36105c06a84fb0a02020c01d81b900e6000402b802301fe015409280032a3e022c04e84b51912321c81d81cc800f00ec06b81570052018a001c02901450006001913d0006105c00184150002000c27d8f53001a41bc0038303002e1b74007803b013e035402781b9001237642b08db503ce377c0fb8ae6801f13ec0e68241008e0f0c0ba805102ba06e49d880692af6022c03a818a801b41bc0018001000e0c0c00b8011001e090400683c30eee0052006c003000e0c0c00b80010022003c837800d00420902007c09f001e0352008c00300e6025cb3b400d8006001c36e81ab23be42e400c40018006105c0098001001a000c38984fb003a0054015801103364144346803701b900563e480310316025406f401380021c4c171808a8003000c003800d09ee1c4c36e800103de039c0098a33145e1c9c51840138e2613ec02d88ef11d61c5447640018e26000c00386dd026626dc27d801d00010026004923e802300cc015819b000e1b74008871300064bc420c801d026226dc337919d001a01cc18180170126004c9fc8689005e4ec431482bb07c602bc01681048027066c3378003083201cc00386dd055a1a0406580150142004ca8a816d06ae124c24584272366050200ac2ad00064bc400386dd029e4f7400d85c1002900be0178688806700ac0cd80070dba0044389800325e2106400e8131136e003415882c10d1a1a24049802f819a02d2015c00308324bc4008801d0056113480a8043031a0282015c003001a001c36e80110e264bc420c801d026226dc18180170043070401080930a9e0212010d6192bb21a3200ec713000601cc00386dd012e59dc019401180064bc43898073000e07bc008801d03b6025c00484690892066a00ec00308320044551871325e2001c36e813109f10046001871325e2001c36e85c70b9e48fc1f2961102de583427c400d8e26000c00386dd013e035487b8415000a0044046805d041d000e006848f00060034077846f02fe0e2c2ff897500a623a2006c00d000e03bc0bf8003005e036c00e88e90446099c469401d81de05fc01780db031623a413088d5019606bc066400d800e0c0c00b817f07221c4c00180ef0dba16ac23d80db11da23a430f87bb0f6a1eb4864801d2ade03ec466834511a6096c132800c803b1d343a288eb11de47fc1b4800d91a207dc46a40078b5611ec003800d01de1a0c0bf8385003a) (ReplayFast.packedGroup 4 0x88401d807b00360064011401b8002006c215807b0076026c06a8073003a007c089899511be09a433e8924803f006c03f401d800200e4037801e8037000420a842b00f600140f3801b0072007200fc00100ed00764c6807d02d1006e13389948033027c013401785c6042a00ac0010a0d004e045805905c201aa008c001001206a400080090e26054a007c00103520022006c00121110026000816b0329000600480db001a0024018800f08f6004403383030026238c27d805b11de005446d838b002e23b43478001066a467446c88eb0c8a1af417687b48003004c471801711be121c0008140802f004c471849111bd0006008800f0026238c27d805b11de23b40048031001a019c00a88db07060e2c181800108f6235c32687c30ba2013200ac3030062016404582e3067e0d1c46888eb11ae23b404c81c52a21004e00784d1082d004689e800f80020652004c17f013e002401d81b901360354039841521ee44f4002805f00c2079cabd8083208e080400d84b509a6517c10d85a5001e007c89e9047096a105c05f8001004654b406882db0022020463988fc802311b403981250022198c85e401180024164576935e801f07340ef80252a5a0b6c07580e1015a24140878f290d960d5a004c03b037203540008023001207dc031800d0052)) (q (ReplayFast.packedGroup 3 0x4401640138076001400f803920de00f4013823c8023076c21c804b005d0016022801f006a003c008801509be00cc00981ef002e40140029108808b00ec0dc4043813600ee00f803a8013105c0044041809e0022002c005001100fe062800880030004089401180223d4a01ed0bb001100e604f8008806f0004076401b8036060a01ac0010855006600c896a806700644b7403180322d82017c01912d900b60008dc8805700046e1402580322d62010c0011b55007e0008220803b00046c2401b80e6002200cc001003205ac0118001003205fc08a80db003604ac08d81d11199006e000801902fe036c02040198002) (q (ReplayFast.packedGroup 2 0x3c00180011b0d000e00280228003137c00f80430012003401f80350002000c5c880188007007c002800300c6002c01480070655000e021801f000a01b400d800305be035c6bb8030801b007400680788013010c01a80251722283a002c03b000a007c01c8009007a010401381e720de004c01b802b0042) (ReplayFast.packedGroup 0 0x1807f0001000e00280568003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33296 : (runProg 6 (evenMask 217) (s33296,get4 s33296 0) p33296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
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
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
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
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h34 h36 h38 h44 h72 h74 h80 h85 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u12 := (R u44 (R u16 (R u10 Z578 10) 16) 44)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u177 := (R Z3773 u202 202)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u152 := (R Z3546 u196 196)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s33296 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1107,(R (R Z5002 u12 12) u36 36),Z1107,Z1107⟩,⟨Z2011,Z6087,Z2011,Z2011⟩,⟨Z2869,Z7087,Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),(R Z4540 u120 120),(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5136,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R (R Z2353 u38 38) u174 174),Z6688,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨Z3093,Z7337,Z3093,Z3093⟩⟩,⟨⟨(R u16 Z675 16),(R (R Z4761 u8 8) u72 72),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R Z1499 u85 85),Z5443,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2475,Z6820,Z2475,Z2475⟩,⟨Z3247,Z7560,Z3247,Z3247⟩⟩,⟨⟨Z910,(R (R (R Z4862 u8 8) u36 36) u72 72),Z910,Z910⟩,⟨Z1606,(R (R Z5770 u36 36) u120 120),Z1606,Z1606⟩,⟨Z2677,(R (R Z6962 u21 21) u85 85),Z2677,Z2677⟩,⟨Z3615,Z7678,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4128,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1138,(R (R Z5024 u12 12) u42 42),Z1138,Z1138⟩,⟨(R u121 Z2102 121),Z6288,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2929 57),Z7109,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4616 u42 42),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1357 u74 74),(R Z5187 u120 120),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2381 u102 102),Z6727,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3144 121),Z7372,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z705,(R (R Z4788 u8 8) u72 72),Z705,Z705⟩,⟨Z1515,(R Z5504 u120 120),Z1515,Z1515⟩,⟨(R u34 Z2553 34),Z6858,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3272,(R (R Z7583 u21 21) u85 85),Z3272,Z3272⟩⟩,⟨⟨Z933,(R (R Z4887 u8 8) u72 72),Z933,Z933⟩,⟨(R Z1656 u80 80),(R Z5804 u42 42),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u101 Z2732 101),Z6983,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3832,Z7775,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4242,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1183,(R (R Z5051 u12 12) u120 120),Z1183,Z1183⟩,⟨Z2209,(R (R Z6430 u21 21) u85 85),Z2209,Z2209⟩,⟨(R u121 Z2945 121),Z7144,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4716 u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1390 91),(R Z5348 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2420,Z6765,Z2420,Z2420⟩,⟨Z3184,(R (R Z7489 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z761,(R (R Z4808 u8 8) u72 72),Z761,Z761⟩,⟨Z1538,Z5607,Z1538,Z1538⟩,⟨(R Z2593 u98 98),Z6890,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3296,(R (R Z7610 u21 21) u85 85),Z3296,Z3296⟩⟩,⟨⟨Z989,(R (R Z4912 u12 12) u42 42),Z989,Z989⟩,⟨(R Z1817 u103 103),Z5854,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2786,Z7015,Z2786,Z2786⟩,⟨Z3881,Z7804,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z187,(R Z4356 u120 120),Z187,Z187⟩,⟨Z1210,Z5090,Z1210,Z1210⟩,⟨(R u37 Z2285 37),Z6584,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2981 121),(R (R Z7307 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z645,(R (R (R Z4743 u8 8) u12 12) u72 72),Z645,Z645⟩,⟨(R u91 Z1426 91),(R Z5384 u42 42),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2443,Z6798,Z2443,Z2443⟩,⟨Z3206,Z7519,Z3206,Z3206⟩⟩,⟨⟨(R (R u16 (R (R Z799 u8 8) u12 12) 16) u144 144),(R (R (R Z4839 u8 8) u36 36) u72 72),(R (R u16 (R (R Z799 u8 8) u12 12) 16) u144 144),(R (R u16 (R (R Z799 u8 8) u12 12) 16) u144 144)⟩,⟨(R u27 Z1558 27),(R Z5719 u42 42),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2645,Z6927,Z2645,Z2645⟩,⟨Z3512,Z7640,Z3512,Z3512⟩⟩,⟨⟨Z1027,(R Z4965 u12 12),Z1027,Z1027⟩,⟨(R u101 Z1898 101),(R (R Z6050 u21 21) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2847,Z7054,Z2847,Z2847⟩,⟨(R (R Z3998 u8 8) u72 72),Z7838,(R (R Z3998 u8 8) u72 72),(R (R Z3998 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4044 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1111,(R (R Z5008 u12 12) u120 120),Z1111,Z1111⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z6094,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2873,Z7092,Z2873,Z2873⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4548,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5146,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2358,Z6708,Z2358,Z2358⟩,⟨(R Z3101 u108 108),Z7341,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z680,(R (R Z4769 u8 8) u72 72),Z680,Z680⟩,⟨Z1503,Z5457,Z1503,Z1503⟩,⟨(R Z2485 u80 80),Z6826,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3258,(R (R Z7567 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨Z918,(R (R (R Z4866 u8 8) u36 36) u72 72),Z918,Z918⟩,⟨(R u16 Z1622 16),(R (R Z5775 u36 36) u120 120),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2687,(R (R Z6967 u21 21) u85 85),Z2687,Z2687⟩,⟨Z3718,Z7683,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4150 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1142 u85 85),(R (R Z5028 u12 12) u42 42),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6378,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2933 121),Z7114,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4662,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1377 27),Z5257,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2392,Z6732,Z2392,Z2392⟩,⟨Z3158,Z7376,Z3158,Z3158⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z4793 u8 8) u72 72),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1519,(R Z5544 u36 36),Z1519,Z1519⟩,⟨Z2563,Z6870,Z2563,Z2563⟩,⟨Z3276,(R (R Z7587 u21 21) u85 85),Z3276,Z3276⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4892 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5816 u42 42),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2748 u85 85),Z7001,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3858,Z7785,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4256,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1195 u85 85),(R Z5055 u12 12),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2219 u108 108),(R (R Z6435 u21 21) u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2950 57),Z7150,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4726,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1394,Z5367,Z1394,Z1394⟩,⟨(R Z2430 u103 103),Z6770,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3193,(R (R Z7495 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z770,(R (R Z4812 u8 8) u72 72),Z770,Z770⟩,⟨Z1542,(R Z5639 u120 120),Z1542,Z1542⟩,⟨Z2613,Z6896,Z2613,Z2613⟩,⟨Z3303,(R (R Z7620 u21 21) u85 85),Z3303,Z3303⟩⟩,⟨⟨Z1005,(R Z4938 u12 12),Z1005,Z1005⟩,⟨Z1863,(R Z5865 u120 120),Z1863,Z1863⟩,⟨(R (R Z2802 u102 102) u120 120),Z7025,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨(R (R (R Z3974 u8 8) u12 12) u72 72),Z7808,(R (R (R Z3974 u8 8) u12 12) u72 72),(R (R (R Z3974 u8 8) u12 12) u72 72)⟩⟩⟩,⟨⟨⟨Z191,Z4448,Z191,Z191⟩,⟨Z1219,Z5099,Z1219,Z1219⟩,⟨(R u101 Z2307 101),Z6600,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7315,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z654,(R (R (R (R Z4747 u8 8) u12 12) u72 72) u120 120),Z654,Z654⟩,⟨(R u91 Z1430 91),(R Z5399 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2447 44),Z6804,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3210,Z7538,Z3210,Z3210⟩⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u12 12) 16) u144 144),(R (R (R Z4849 u8 8) u36 36) u72 72),(R (R u16 (R (R Z803 u8 8) u12 12) 16) u144 144),(R (R u16 (R (R Z803 u8 8) u12 12) 16) u144 144)⟩,⟨(R u27 Z1571 27),(R Z5734 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2649,Z6931,Z2649,Z2649⟩,⟨Z3539,Z7656,Z3539,Z3539⟩⟩,⟨⟨Z1031,(R (R Z4981 u12 12) u36 36),Z1031,Z1031⟩,⟨(R u101 Z1903 101),Z6068,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7059,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,⟨(R (R Z4006 u8 8) u72 72),Z7842,(R (R Z4006 u8 8) u72 72),(R (R Z4006 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4072 u12 12),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1115,(R (R Z5013 u12 12) u36 36),Z1115,Z1115⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),Z6134,(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨Z2877,(R (R Z7096 u21 21) u85 85),Z2877,Z2877⟩⟩,⟨⟨(R (R Z322 u8 8) u135 135),(R Z4578 u36 36),(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨(R u10 Z1324 10),(R Z5155 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2367,Z6717,Z2367,Z2367⟩,⟨(R u57 Z3112 57),Z7349,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),(R (R Z4776 u8 8) u72 72),(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1507,(R Z5467 u36 36),Z1507,Z1507⟩,⟨(R (R Z2511 u33 33) u177 177),Z6834,(R (R Z2511 u33 33) u177 177),(R (R Z2511 u33 33) u177 177)⟩,⟨Z3263,(R (R Z7573 u21 21) u85 85),Z3263,Z3263⟩⟩,⟨⟨Z924,(R (R (R Z4870 u8 8) u42 42) u72 72),Z924,Z924⟩,⟨Z1636,(R (R Z5783 u36 36) u120 120),Z1636,Z1636⟩,⟨(R Z2694 u120 120),Z6973,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3776,Z7701,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4182,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1146 u85 85),(R Z5039 u12 12),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z6406 u21 21) u85 85),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2937 121),Z7122,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R u10 (R Z480 u2 2) 10) u12 12) u138 138),Z4684,(R (R (R u10 (R Z480 u2 2) 10) u12 12) u138 138),(R (R (R u10 (R Z480 u2 2) 10) u12 12) u138 138)⟩,⟨(R u91 Z1381 91),Z5312,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2406 u175 175),Z6737,(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨Z3174,Z7388,Z3174,Z3174⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4799 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1529,Z5587,Z1529,Z1529⟩,⟨Z2578,Z6878,Z2578,Z2578⟩,⟨Z3280,(R (R Z7601 u21 21) u85 85),Z3280,Z3280⟩⟩,⟨⟨(R u91 Z970 91),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),Z5841,(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨Z2768,Z7006,Z2768,Z2768⟩,⟨Z3862,Z7789,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u8 8) u12 12) u132 132),Z4296,(R (R (R (R Z162 u2 2) u8 8) u12 12) u132 132),(R (R (R (R Z162 u2 2) u8 8) u12 12) u132 132)⟩,⟨Z1199,Z5073,Z1199,Z1199⟩,⟨(R u44 Z2229 44),Z6486,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2973 121),Z7161,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z4735 u8 8) u12 12) u72 72),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u27 Z1399 27),(R Z5376 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2435,Z6775,Z2435,Z2435⟩,⟨Z3198,(R (R Z7499 u21 21) u85 85),Z3198,Z3198⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4822 u8 8) u72 72) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1546,(R Z5667 u36 36),Z1546,Z1546⟩,⟨Z2626,Z6900,Z2626,Z2626⟩,⟨(R Z3312 u120 120),(R (R Z7625 u21 21) u85 85),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z1014,(R (R Z4948 u12 12) u120 120),Z1014,Z1014⟩,⟨(R (R Z1868 u98 98) u108 108),Z5954,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2806,Z7029,Z2806,Z2806⟩,⟨(R (R Z3982 u8 8) u72 72),Z7812,(R (R Z3982 u8 8) u72 72),(R (R Z3982 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4468,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1228,Z5115,Z1228,Z1228⟩,⟨(R u101 Z2316 101),Z6614,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7321 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z666,(R (R Z4751 u8 8) u72 72),Z666,Z666⟩,⟨Z1476,Z5405,Z1476,Z1476⟩,⟨(R u16 Z2451 16),(R (R Z6809 u21 21) u85 85),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3220,Z7544,Z3220,Z3220⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4853 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1585 91),Z5744,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2656,Z6951,Z2656,Z2656⟩,⟨Z3568,Z7661,Z3568,Z3568⟩⟩,⟨⟨Z1036,(R Z4986 u12 12),Z1036,Z1036⟩,⟨(R u37 Z1961 37),Z6078,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2861,Z7064,Z2861,Z2861⟩,⟨(R (R (R Z4016 u8 8) u42 42) u72 72),Z7849,(R (R (R Z4016 u8 8) u42 42) u72 72),(R (R (R Z4016 u8 8) u42 42) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4094 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1134,(R (R Z5019 u12 12) u36 36),Z1134,Z1134⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R Z6242 u21 21) u85 85),(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨Z2881,(R (R Z7102 u21 21) u85 85),Z2881,Z2881⟩⟩,⟨⟨Z343,(R Z4596 u42 42),Z343,Z343⟩,⟨Z1351,Z5176,Z1351,Z1351⟩,⟨(R Z2376 u102 102),Z6722,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3137 121),Z7366,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z4781 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1511,(R Z5490 u120 120),Z1511,Z1511⟩,⟨(R u121 Z2529 121),Z6853,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3268,(R (R Z7577 u21 21) u85 85),Z3268,Z3268⟩⟩,⟨⟨Z929,(R (R Z4876 u8 8) u72 72),Z929,Z929⟩,⟨Z1650,(R (R Z5798 u42 42) u120 120),Z1650,Z1650⟩,⟨(R Z2699 u120 120),Z6978,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3826,Z7771,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4210,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1173,(R (R Z5043 u12 12) u120 120),Z1173,Z1173⟩,⟨(R u44 Z2175 44),(R (R Z6418 u21 21) u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2941 121),Z7140,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R (R u10 (R Z485 u2 2) 10) u12 12) u42 42) u138 138),Z4700,(R (R (R (R u10 (R Z485 u2 2) 10) u12 12) u42 42) u138 138),(R (R (R (R u10 (R Z485 u2 2) 10) u12 12) u42 42) u138 138)⟩,⟨(R u91 Z1385 91),Z5321,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2412,Z6743,Z2412,Z2412⟩,⟨Z3179,Z7392,Z3179,Z3179⟩⟩,⟨⟨(R u16 Z728 16),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1534,Z5601,Z1534,Z1534⟩,⟨Z2589,Z6885,Z2589,Z2589⟩,⟨Z3284,(R (R Z7606 u21 21) u85 85),Z3284,Z3284⟩⟩,⟨⟨(R u91 Z979 91),(R Z4904 u12 12),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1811,Z5850,Z1811,Z1811⟩,⟨(R (R Z2777 u38 38) u182 182),Z7011,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩,⟨Z3875,Z7794,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z175,Z4320,Z175,Z175⟩,⟨Z1203,Z5082,Z1203,Z1203⟩,⟨Z2276,Z6570,Z2276,Z2276⟩,⟨(R u121 Z2977 121),Z7169,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z618,(R (R (R Z4739 u8 8) u12 12) u72 72),Z618,Z618⟩,⟨(R u91 Z1422 91),(R Z5380 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u16 Z2439 16),(R (R Z6793 u21 21) u85 85),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3202,Z7507,Z3202,Z3202⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4831 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1550,(R (R Z5708 u36 36) u42 42),Z1550,Z1550⟩,⟨Z2639,Z6921,Z2639,Z2639⟩,⟨(R Z3316 u120 120),(R (R Z7629 u21 21) u85 85),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z1019,(R Z4960 u12 12),Z1019,Z1019⟩,⟨(R u37 Z1880 37),Z6032,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2829 u183 183),Z7033,(R Z2829 u183 183),(R Z2829 u183 183)⟩,⟨(R (R Z3990 u8 8) u72 72),Z7817,(R (R Z3990 u8 8) u72 72),(R (R Z3990 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4526,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1249 u120 120),Z5125,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2325,Z6624,Z2325,Z2325⟩,⟨(R u44 Z3066 44),(R (R Z7329 u21 21) u85 85),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z671,(R (R Z4756 u8 8) u72 72),Z671,Z671⟩,⟨(R Z1494 u85 85),Z5431,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u16 Z2455 16),(R (R Z6814 u21 21) u85 85),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3239,Z7555,Z3239,Z3239⟩⟩,⟨⟨Z898,(R (R Z4857 u8 8) u72 72),Z898,Z898⟩,⟨(R u91 Z1592 91),Z5750,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2665,Z6956,Z2665,Z2665⟩,⟨Z3579,Z7673,Z3579,Z3579⟩⟩,⟨⟨Z1040,(R Z4990 u12 12),Z1040,Z1040⟩,⟨(R u37 Z1971 37),Z6083,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2865,(R (R Z7082 u21 21) u85 85),Z2865,Z2865⟩,(R (R Z4026 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4038 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1108,(R (R Z5003 u12 12) u42 42),Z1108,Z1108⟩,⟨Z2019,Z6088,Z2019,Z2019⟩,⟨Z2870,Z7089,Z2870,Z2870⟩⟩,⟨⟨Z290,Z4542,Z290,Z290⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5141,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z6690,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨Z3096,Z7338,Z3096,Z3096⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z4762 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1500,(R Z5444 u36 36),Z1500,Z1500⟩,⟨(R Z2482 u108 108),Z6821,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3251,Z7563,Z3251,Z3251⟩⟩,⟨⟨Z913,(R (R (R Z4863 u8 8) u36 36) u72 72),Z913,Z913⟩,⟨(R u16 Z1614 16),(R Z5771 u36 36),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2681,(R (R Z6963 u21 21) u85 85),Z2681,Z2681⟩,⟨Z3616,Z7679,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4132,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1139,(R (R (R Z5025 u12 12) u42 42) u120 120),Z1139,Z1139⟩,⟨(R u121 Z2106 121),(R (R Z6350 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2930 121),Z7110,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z406,Z4652,Z406,Z406⟩,⟨(R Z1358 u74 74),(R Z5189 u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2382,Z6728,Z2382,Z2382⟩,⟨(R u121 Z3149 121),Z7373,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z706,(R (R (R Z4789 u8 8) u36 36) u72 72),Z706,Z706⟩,⟨Z1516,(R Z5505 u120 120),Z1516,Z1516⟩,⟨Z2554,Z6859,Z2554,Z2554⟩,⟨Z3273,(R (R Z7584 u21 21) u85 85),Z3273,Z3273⟩⟩,⟨⟨Z934,(R (R Z4888 u8 8) u72 72),Z934,Z934⟩,⟨(R Z1657 u80 80),(R Z5805 u42 42),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u101 Z2734 101),Z6986,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3835,Z7782,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4244,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1184,(R (R Z5052 u12 12) u120 120),Z1184,Z1184⟩,⟨Z2211,(R (R Z6432 u21 21) u85 85),Z2211,Z2211⟩,⟨Z2946,Z7146,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z550 91),(R Z4720 u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1391 91),(R Z5353 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2421,(R (R Z6766 u21 21) u85 85),Z2421,Z2421⟩,⟨Z3186,(R (R Z7490 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨Z764,(R (R (R Z4809 u8 8) u72 72) u120 120),Z764,Z764⟩,⟨Z1539,(R Z5612 u36 36),Z1539,Z1539⟩,⟨Z2594,Z6892,Z2594,Z2594⟩,⟨Z3297,(R (R Z7611 u21 21) u85 85),Z3297,Z3297⟩⟩,⟨⟨Z995,(R Z4914 u12 12),Z995,Z995⟩,⟨Z1850,(R Z5857 u120 120),Z1850,Z1850⟩,⟨Z2788,Z7022,Z2788,Z2788⟩,⟨Z3882,Z7805,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4364,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1212,Z5091,Z1212,Z1212⟩,⟨(R u37 Z2291 37),Z6590,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2982 121),Z7308,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z647,(R (R (R Z4744 u8 8) u12 12) u72 72),Z647,Z647⟩,⟨(R u91 Z1427 91),(R (R Z5386 u42 42) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u16 Z2444 16),Z6800,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3207,Z7533,Z3207,Z3207⟩⟩,⟨⟨(R (R u16 (R Z800 u12 12) 16) u144 144),(R (R Z4842 u8 8) u72 72),(R (R u16 (R Z800 u12 12) 16) u144 144),(R (R u16 (R Z800 u12 12) 16) u144 144)⟩,⟨(R u27 Z1560 27),(R (R Z5721 u42 42) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2646,Z6928,Z2646,Z2646⟩,⟨Z3515,Z7652,Z3515,Z3515⟩⟩,⟨⟨Z1028,(R Z4968 u12 12),Z1028,Z1028⟩,⟨(R u101 Z1899 101),(R (R Z6052 u21 21) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2850,(R (R Z7055 u21 21) u85 85),Z2850,Z2850⟩,⟨(R (R Z4000 u8 8) u72 72),Z7839,(R (R Z4000 u8 8) u72 72),(R (R Z4000 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4046 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1112,(R Z5010 u12 12),Z1112,Z1112⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z6098,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨Z2874,Z7093,Z2874,Z2874⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4550,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5147,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2359,Z6712,Z2359,Z2359⟩,⟨(R Z3102 u108 108),Z7342,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z681,(R (R Z4770 u8 8) u72 72),Z681,Z681⟩,⟨Z1504,(R Z5460 u120 120),Z1504,Z1504⟩,⟨(R (R Z2486 u80 80) u108 108),Z6827,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3259,(R (R Z7569 u21 21) u85 85),Z3259,Z3259⟩⟩,⟨⟨Z920,(R (R (R Z4867 u8 8) u36 36) u72 72),Z920,Z920⟩,⟨(R u16 Z1626 16),(R Z5776 u36 36),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2688,(R (R Z6968 u21 21) u85 85),Z2688,Z2688⟩,⟨Z3724,Z7685,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4154 u42 42),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1143 u85 85),(R (R Z5032 u12 12) u120 120),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6390,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2934 121),Z7115,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4668,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1378 91),Z5261,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2398,Z6734,Z2398,Z2398⟩,⟨Z3167,Z7383,Z3167,Z3167⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R Z4794 u8 8) u72 72),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1520,(R Z5545 u36 36),Z1520,Z1520⟩,⟨Z2568,Z6871,Z2568,Z2568⟩,⟨Z3277,(R (R Z7597 u21 21) u85 85),Z3277,Z3277⟩⟩,⟨⟨(R u27 Z954 27),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5828 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2753,Z7003,Z2753,Z2753⟩,⟨Z3859,Z7786,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4264,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1196 u85 85),(R Z5056 u12 12),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2220 u108 108),(R (R Z6438 u21 21) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2951 57),Z7158,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4730,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),(R Z5369 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2432 u103 103),Z6771,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3194,(R (R Z7496 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4815 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1543,(R Z5648 u120 120),Z1543,Z1543⟩,⟨Z2616,Z6897,Z2616,Z2616⟩,⟨Z3306,(R (R Z7621 u21 21) u85 85),Z3306,Z3306⟩⟩,⟨⟨Z1008,(R (R Z4943 u12 12) u42 42),Z1008,Z1008⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5869 u120 120),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7026,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨(R (R (R Z3976 u8 8) u12 12) u72 72),Z7809,(R (R (R Z3976 u8 8) u12 12) u72 72),(R (R (R Z3976 u8 8) u12 12) u72 72)⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4452,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1224 u8 8) u152 152),Z5104,(R (R Z1224 u8 8) u152 152),(R (R Z1224 u8 8) u152 152)⟩,⟨(R u101 Z2310 101),Z6605,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7317,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z656,(R (R (R Z4748 u8 8) u12 12) u72 72),Z656,Z656⟩,⟨Z1446,Z5400,Z1446,Z1446⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6805,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3211,Z7540,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4850 u8 8) u42 42) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),Z5735,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2651,(R (R Z6946 u21 21) u85 85),Z2651,Z2651⟩,⟨Z3540,Z7657,Z3540,Z3540⟩⟩,⟨⟨Z1033,(R (R Z4982 u12 12) u42 42),Z1033,Z1033⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z6069,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7060,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,⟨(R (R Z4008 u8 8) u72 72),Z7843,(R (R Z4008 u8 8) u72 72),(R (R Z4008 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4078 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1121,(R (R Z5014 u12 12) u36 36),Z1121,Z1121⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6146,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2878,(R (R Z7098 u21 21) u85 85),Z2878,Z2878⟩⟩,⟨⟨(R (R Z323 u8 8) u135 135),(R Z4588 u36 36),(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨(R u10 Z1327 10),(R Z5158 u42 42),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2368,(R (R Z6718 u21 21) u85 85),Z2368,Z2368⟩,⟨(R u57 Z3118 57),Z7351,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4777 u8 8) u72 72),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1508,(R Z5468 u36 36),Z1508,Z1508⟩,⟨(R u121 Z2516 121),Z6835,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3264,(R (R Z7574 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z925,(R (R (R Z4871 u8 8) u42 42) u72 72),Z925,Z925⟩,⟨Z1641,(R (R Z5785 u36 36) u120 120),Z1641,Z1641⟩,⟨(R Z2695 u120 120),Z6974,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3780,Z7719,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4184,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1147,(R Z5040 u12 12),Z1147,Z1147⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z6414 u21 21) u85 85),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2938 121),Z7124,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R (R u10 (R Z481 u2 2) 10) u12 12) u42 42) u138 138),Z4688,(R (R (R (R u10 (R Z481 u2 2) 10) u12 12) u42 42) u138 138),(R (R (R (R u10 (R Z481 u2 2) 10) u12 12) u42 42) u138 138)⟩,⟨(R u91 Z1382 91),Z5316,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2407 u175 175),Z6739,(R Z2407 u175 175),(R Z2407 u175 175)⟩,⟨Z3175,Z7389,Z3175,Z3175⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z4800 u8 8) u72 72),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1530,(R Z5588 u36 36),Z1530,Z1530⟩,⟨Z2580,Z6880,Z2580,Z2580⟩,⟨Z3281,(R (R Z7602 u21 21) u85 85),Z3281,Z3281⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4901 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),(R Z5847 u120 120),(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨Z2771,Z7007,Z2771,Z2771⟩,⟨Z3864,Z7790,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R (R (R (R Z163 u2 2) u8 8) u12 12) u36 36) u132 132),(R Z4300 u120 120),(R (R (R (R (R Z163 u2 2) u8 8) u12 12) u36 36) u132 132),(R (R (R (R (R Z163 u2 2) u8 8) u12 12) u36 36) u132 132)⟩,⟨(R Z1200 u85 85),Z5074,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44) u172 172),Z6490,(R (R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44) u172 172),(R (R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2974 121),Z7163,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R (R Z4736 u8 8) u12 12) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1401 27),(R Z5377 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2436 44),Z6776,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3199,Z7501,Z3199,Z3199⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4826 u8 8) u72 72),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1547,(R Z5670 u36 36),Z1547,Z1547⟩,⟨Z2627,Z6918,Z2627,Z2627⟩,⟨Z3313,(R (R Z7626 u21 21) u85 85),Z3313,Z3313⟩⟩,⟨⟨Z1015,(R Z4953 u12 12),Z1015,Z1015⟩,⟨(R Z1869 u108 108),(R (R Z5978 u21 21) u85 85),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2811,Z7030,Z2811,Z2811⟩,⟨(R (R Z3984 u8 8) u72 72),Z7814,(R (R Z3984 u8 8) u72 72),(R (R Z3984 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4472,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1229,Z5116,Z1229,Z1229⟩,⟨(R u101 Z2317 101),Z6616,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7323 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z668,(R (R Z4752 u8 8) u72 72),Z668,Z668⟩,⟨Z1477,(R Z5408 u120 120),Z1477,Z1477⟩,⟨(R u44 Z2452 44),(R (R Z6810 u21 21) u85 85),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3233,Z7545,Z3233,Z3233⟩⟩,⟨⟨Z883,(R (R Z4854 u8 8) u72 72),Z883,Z883⟩,⟨(R u91 Z1586 91),(R Z5747 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2658,Z6953,Z2658,Z2658⟩,⟨Z3570,Z7663,Z3570,Z3570⟩⟩,⟨⟨Z1037,(R (R Z4987 u12 12) u120 120),Z1037,Z1037⟩,⟨(R u37 Z1962 37),Z6080,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2862,Z7065,Z2862,Z2862⟩,⟨(R (R Z4020 u8 8) u72 72),Z7850,(R (R Z4020 u8 8) u72 72),(R (R Z4020 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4100 u12 12),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1135,(R (R Z5021 u12 12) u42 42),Z1135,Z1135⟩,⟨(R u121 Z2093 121),Z6262,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2884,(R (R Z7103 u21 21) u85 85),Z2884,Z2884⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4600 u42 42),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1354 u74 74),Z5177,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2377 u102 102),Z6723,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3138 121),Z7367,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z689 10),(R (R Z4783 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1512,Z5491,Z1512,Z1512⟩,⟨(R u121 Z2532 121),Z6854,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3269,(R (R Z7579 u21 21) u85 85),Z3269,Z3269⟩⟩,⟨⟨Z930,(R (R Z4882 u8 8) u72 72),Z930,Z930⟩,⟨(R Z1653 u80 80),(R Z5799 u42 42),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2700,Z6979,Z2700,Z2700⟩,⟨Z3828,Z7772,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4214 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1180,(R Z5044 u12 12),Z1180,Z1180⟩,⟨(R u44 Z2179 44),(R (R Z6419 u21 21) u85 85),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2942 121),Z7141,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4708,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1387 91),(R Z5323 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2414,Z6744,Z2414,Z2414⟩,⟨Z3180,Z7394,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z732 16),(R (R (R Z4804 u8 8) u42 42) u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1535,Z5602,Z1535,Z1535⟩,⟨(R Z2590 u98 98),Z6887,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3291,(R (R Z7607 u21 21) u85 85),Z3291,Z3291⟩⟩,⟨⟨(R u91 Z980 91),(R Z4907 u12 12),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1812 u103 103),Z5851,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2778 u38 38) u182 182),Z7012,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩,⟨Z3876,Z7795,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z176,Z4324,Z176,Z176⟩,⟨Z1205,(R Z5084 u120 120),Z1205,Z1205⟩,⟨(R u37 Z2278 37),Z6572,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2978 121),Z7170,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z621,(R (R (R Z4740 u8 8) u12 12) u72 72),Z621,Z621⟩,⟨(R u91 Z1423 91),(R Z5381 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2440 44),Z6794,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3203,Z7509,Z3203,Z3203⟩⟩,⟨⟨(R u16 Z787 16),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1551,(R Z5710 u36 36),Z1551,Z1551⟩,⟨Z2641,Z6923,Z2641,Z2641⟩,⟨Z3339,(R (R Z7630 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z1022,(R (R Z4962 u12 12) u120 120),Z1022,Z1022⟩,⟨(R u37 Z1881 37),Z6038,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2830 u183 183),Z7034,(R Z2830 u183 183),(R Z2830 u183 183)⟩,⟨(R (R Z3992 u8 8) u72 72),Z7833,(R (R Z3992 u8 8) u72 72),(R (R Z3992 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨Z247,Z4532,Z247,Z247⟩,⟨(R (R Z1250 u72 72) u120 120),Z5127,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2329,Z6658,Z2329,Z2329⟩,⟨(R u44 Z3069 44),(R (R Z7330 u21 21) u85 85),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R (R Z4757 u8 8) u72 72),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨(R Z1495 u85 85),Z5432,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2463,(R (R Z6815 u21 21) u85 85),Z2463,Z2463⟩,⟨Z3240,Z7556,Z3240,Z3240⟩⟩,⟨⟨Z901,(R (R Z4858 u8 8) u72 72),Z901,Z901⟩,⟨(R u91 Z1596 91),(R (R Z5754 u36 36) u42 42),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2670 u36 36) u180 180),Z6958,(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩,⟨Z3589,Z7674,Z3589,Z3589⟩⟩,⟨⟨Z1041,(R (R Z4992 u12 12) u36 36),Z1041,Z1041⟩,⟨(R u37 Z1972 37),Z6084,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2866,Z7083,Z2866,Z2866⟩,(R (R Z4028 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4040 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1109,(R Z5005 u12 12),Z1109,Z1109⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),Z6090,(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,⟨Z2871,Z7090,Z2871,Z2871⟩⟩,⟨⟨(R Z294 u72 72),Z4544,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5144 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z6696,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨(R Z3099 u108 108),Z7339,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u10 Z677 10),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1501,Z5452,Z1501,Z1501⟩,⟨(R (R Z2483 u80 80) u108 108),Z6823,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3252,Z7565,Z3252,Z3252⟩⟩,⟨⟨Z914,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),Z914,Z914⟩,⟨(R u16 Z1620 16),(R Z5772 u36 36),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2682,(R (R Z6965 u21 21) u85 85),Z2682,Z2682⟩,⟨Z3619,Z7680,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4144,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,(R (R Z5026 u12 12) u42 42),Z1140,Z1140⟩,⟨(R u121 Z2109 121),Z6370,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2931 121),Z7112,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4658 u120 120),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u27 Z1364 27),Z5190,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2388,Z6729,Z2388,Z2388⟩,⟨(R u121 Z3150 121),Z7374,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z707,(R (R (R Z4790 u8 8) u42 42) u72 72),Z707,Z707⟩,⟨Z1517,Z5507,Z1517,Z1517⟩,⟨(R u34 Z2557 34),Z6860,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3274,(R (R Z7585 u21 21) u85 85),Z3274,Z3274⟩⟩,⟨⟨Z935,(R (R (R Z4890 u8 8) u72 72) u120 120),Z935,Z935⟩,⟨(R Z1658 u80 80),(R (R Z5812 u42 42) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u101 Z2738 101),Z6988,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3840,Z7783,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4246,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,(R (R Z5053 u12 12) u120 120),Z1193,Z1193⟩,⟨Z2214,(R (R Z6433 u21 21) u85 85),Z2214,Z2214⟩,⟨(R u57 Z2947 57),Z7147,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4722,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),(R Z5363 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2427,Z6767,Z2427,Z2427⟩,⟨Z3187,(R (R Z7492 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨Z765,(R (R Z4810 u8 8) u72 72),Z765,Z765⟩,⟨Z1540,(R Z5615 u36 36),Z1540,Z1540⟩,⟨Z2600,Z6893,Z2600,Z2600⟩,⟨Z3300,(R (R Z7618 u21 21) u85 85),Z3300,Z3300⟩⟩,⟨⟨Z1001,(R Z4922 u12 12),Z1001,Z1001⟩,⟨Z1851,(R Z5858 u120 120),Z1851,Z1851⟩,⟨Z2797,Z7023,Z2797,Z2797⟩,⟨Z3883,Z7806,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4424,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1214,Z5097,Z1214,Z1214⟩,⟨Z2299,Z6596,Z2299,Z2299⟩,⟨Z2998,Z7309,Z2998,Z2998⟩⟩,⟨⟨Z648,(R (R (R Z4745 u8 8) u12 12) u72 72),Z648,Z648⟩,⟨(R u91 Z1428 91),(R Z5387 u42 42),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u16 Z2445 16),Z6801,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3208,Z7534,Z3208,Z3208⟩⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u144 144),(R (R (R Z4845 u8 8) u72 72) u120 120),(R (R u16 (R Z801 u8 8) 16) u144 144),(R (R u16 (R Z801 u8 8) 16) u144 144)⟩,⟨(R u27 Z1565 27),(R Z5723 u42 42),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2647,Z6929,Z2647,Z2647⟩,⟨Z3534,Z7654,Z3534,Z3534⟩⟩,⟨⟨Z1029,(R (R Z4970 u12 12) u42 42),Z1029,Z1029⟩,⟨(R u101 Z1901 101),Z6060,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7056,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,⟨(R (R Z4002 u8 8) u72 72),Z7840,(R (R Z4002 u8 8) u72 72),(R (R Z4002 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4048 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1113,(R Z5011 u12 12),Z1113,Z1113⟩,⟨(R (R (R Z2036 u8 8) u36 36) u168 168),Z6106,(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R (R Z2036 u8 8) u36 36) u168 168)⟩,⟨Z2875,Z7094,Z2875,Z2875⟩⟩,⟨⟨(R Z298 u102 102),(R Z4570 u36 36),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5151 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2361,Z6713,Z2361,Z2361⟩,⟨(R Z3103 u108 108),Z7344,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),(R (R Z4773 u8 8) u72 72),(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨Z1505,Z5462,Z1505,Z1505⟩,⟨(R (R Z2487 u80 80) u108 108),Z6830,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3260,(R (R Z7570 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨Z921,(R (R (R Z4868 u8 8) u42 42) u72 72),Z921,Z921⟩,⟨Z1628,(R (R Z5779 u36 36) u120 120),Z1628,Z1628⟩,⟨Z2689,(R (R Z6969 u21 21) u85 85),Z2689,Z2689⟩,⟨Z3739,Z7699,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R Z4176 u120 120),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R Z1144 u85 85),(R Z5036 u12 12),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6402 u21 21) u85 85),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2935 121),Z7116,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4676,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1379 91),(R Z5279 u42 42),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2401,(R (R Z6735 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3172,Z7384,Z3172,Z3172⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R (R Z4795 u8 8) u72 72) u120 120),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1527,(R (R Z5547 u36 36) u120 120),Z1527,Z1527⟩,⟨Z2571,Z6872,Z2571,Z2571⟩,⟨Z3278,(R (R Z7599 u21 21) u85 85),Z3278,Z3278⟩⟩,⟨⟨(R u91 Z964 91),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1765,Z5829,Z1765,Z1765⟩,⟨Z2764,Z7004,Z2764,Z2764⟩,⟨Z3860,Z7787,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z139,(R Z4274 u36 36),Z139,Z139⟩,⟨(R Z1197 u85 85),(R Z5064 u42 42),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2221 u108 108),(R (R Z6440 u21 21) u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2953 57),Z7159,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R (R Z4733 u8 8) u12 12) u72 72),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u27 Z1396 27),(R (R Z5373 u36 36) u42 42),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2433 u103 103),Z6773,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3195,(R (R Z7497 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4817 u8 8) u42 42) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1544,(R Z5659 u120 120),Z1544,Z1544⟩,⟨Z2621,Z6898,Z2621,Z2621⟩,⟨Z3309,(R (R Z7623 u21 21) u85 85),Z3309,Z3309⟩⟩,⟨⟨Z1012,(R Z4946 u12 12),Z1012,Z1012⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5870 u120 120),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R Z2804 u102 102),Z7027,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨(R (R Z3978 u8 8) u72 72),Z7810,(R (R Z3978 u8 8) u72 72),(R (R Z3978 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z4456 u120 120),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1225 u8 8) u152 152),(R Z5106 u42 42),(R (R Z1225 u8 8) u152 152),(R (R Z1225 u8 8) u152 152)⟩,⟨(R u101 Z2311 101),Z6607,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7319,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z657,(R (R (R Z4749 u8 8) u12 12) u72 72),Z657,Z657⟩,⟨(R Z1469 u21 21),Z5403,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2449,(R (R Z6806 u21 21) u85 85),Z2449,Z2449⟩,⟨Z3213,Z7541,Z3213,Z3213⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4851 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1580 91),Z5736,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2652,Z6947,Z2652,Z2652⟩,⟨Z3564,Z7658,Z3564,Z3564⟩⟩,⟨⟨Z1034,(R Z4984 u12 12),Z1034,Z1034⟩,⟨(R u37 Z1959 37),Z6070,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2858 u103 103),Z7062,(R Z2858 u103 103),(R Z2858 u103 103)⟩,⟨(R (R (R Z4010 u8 8) u36 36) u72 72),Z7846,(R (R (R Z4010 u8 8) u36 36) u72 72),(R (R (R Z4010 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4080 u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1132,(R (R Z5015 u12 12) u36 36),Z1132,Z1132⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z6168,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2879,(R (R Z7099 u21 21) u85 85),Z2879,Z2879⟩⟩,⟨⟨(R (R Z324 u8 8) u135 135),(R Z4592 u42 42),(R (R Z324 u8 8) u135 135),(R (R Z324 u8 8) u135 135)⟩,⟨Z1329,(R Z5174 u120 120),Z1329,Z1329⟩,⟨Z2371,Z6719,Z2371,Z2371⟩,⟨(R u121 Z3132 121),Z7362,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z686 16),(R (R Z4778 u8 8) u72 72),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1509,(R (R Z5469 u36 36) u120 120),Z1509,Z1509⟩,⟨(R u121 Z2519 121),Z6837,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3265,(R (R Z7575 u21 21) u85 85),Z3265,Z3265⟩⟩,⟨⟨Z926,(R (R (R (R Z4872 u8 8) u42 42) u72 72) u120 120),Z926,Z926⟩,⟨Z1643,(R Z5796 u42 42),Z1643,Z1643⟩,⟨(R Z2696 u120 120),Z6976,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3786,Z7721,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4192,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R Z5041 u12 12),Z1148,Z1148⟩,⟨Z2170,(R (R Z6416 u21 21) u85 85),Z2170,Z2170⟩,⟨(R u121 Z2939 121),Z7126,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R (R u10 (R Z483 u2 2) 10) u12 12) u42 42) u138 138),Z4692,(R (R (R (R u10 (R Z483 u2 2) 10) u12 12) u42 42) u138 138),(R (R (R (R u10 (R Z483 u2 2) 10) u12 12) u42 42) u138 138)⟩,⟨(R u91 Z1383 91),(R Z5317 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2409,Z6740,Z2409,Z2409⟩,⟨Z3176,Z7390,Z3176,Z3176⟩⟩,⟨⟨Z724,(R (R Z4801 u8 8) u72 72),Z724,Z724⟩,⟨Z1531,(R Z5594 u120 120),Z1531,Z1531⟩,⟨Z2585,Z6881,Z2585,Z2585⟩,⟨Z3282,(R (R Z7603 u21 21) u85 85),Z3282,Z3282⟩⟩,⟨⟨(R u91 Z973 91),(R (R Z4902 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1799,(R Z5848 u120 120),Z1799,Z1799⟩,⟨(R (R Z2774 u38 38) u182 182),Z7008,(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩,⟨Z3873,Z7791,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z4304,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1201,Z5077,Z1201,Z1201⟩,⟨(R (R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44) u172 172),Z6510,(R (R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44) u172 172),(R (R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2975 121),Z7164,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R Z4737 u8 8) u12 12) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u27 Z1403 27),(R (R Z5378 u36 36) u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2437,Z6777,Z2437,Z2437⟩,⟨Z3200,Z7504,Z3200,Z3200⟩⟩,⟨⟨Z776,(R (R Z4827 u8 8) u72 72),Z776,Z776⟩,⟨Z1548,(R Z5694 u120 120),Z1548,Z1548⟩,⟨Z2630,(R (R Z6919 u21 21) u85 85),Z2630,Z2630⟩,⟨(R Z3314 u120 120),(R (R Z7627 u21 21) u85 85),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z1016,(R (R Z4957 u12 12) u42 42),Z1016,Z1016⟩,⟨(R (R Z1870 u98 98) u108 108),Z5998,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2813,Z7031,Z2813,Z2813⟩,⟨(R (R Z3986 u8 8) u72 72),Z7815,(R (R Z3986 u8 8) u72 72),(R (R Z3986 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4512,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1232,(R Z5117 u36 36),Z1232,Z1232⟩,⟨(R u101 Z2320 101),Z6618,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7324 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z669,(R (R Z4754 u8 8) u72 72),Z669,Z669⟩,⟨Z1483,Z5409,Z1483,Z1483⟩,⟨(R u44 (R u16 Z2453 16) 44),(R (R Z6812 u21 21) u85 85),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3234,Z7552,Z3234,Z3234⟩⟩,⟨⟨Z894,(R (R (R Z4855 u8 8) u72 72) u120 120),Z894,Z894⟩,⟨(R u91 Z1590 91),(R Z5748 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2660,Z6954,Z2660,Z2660⟩,⟨Z3574,Z7664,Z3574,Z3574⟩⟩,⟨⟨Z1038,(R Z4988 u12 12),Z1038,Z1038⟩,⟨(R u37 Z1969 37),Z6081,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2863,Z7066,Z2863,Z2863⟩,⟨(R (R Z4022 u8 8) u72 72),Z7851,(R (R Z4022 u8 8) u72 72),(R (R Z4022 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4104 u12 12),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1136,(R (R Z5022 u12 12) u42 42),Z1136,Z1136⟩,⟨(R u121 Z2096 121),Z6270,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2885,(R (R Z7104 u21 21) u85 85),Z2885,Z2885⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4606 u42 42) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1355,(R Z5179 u120 120),Z1355,Z1355⟩,⟨(R Z2379 u102 102),Z6725,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3142 121),Z7369,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z4784 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1513,Z5493,Z1513,Z1513⟩,⟨Z2537,Z6855,Z2537,Z2537⟩,⟨Z3270,(R (R Z7580 u21 21) u85 85),Z3270,Z3270⟩⟩,⟨⟨Z931,(R (R (R Z4885 u8 8) u72 72) u120 120),Z931,Z931⟩,⟨Z1654,(R Z5802 u42 42),Z1654,Z1654⟩,⟨(R u37 Z2703 37),Z6980,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3829,Z7773,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4226,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1181,(R (R Z5047 u12 12) u120 120),Z1181,Z1181⟩,⟨Z2196,(R (R Z6420 u21 21) u85 85),Z2196,Z2196⟩,⟨(R u121 Z2943 121),Z7142,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4710 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),(R Z5330 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2415,Z6745,Z2415,Z2415⟩,⟨Z3181,Z7395,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z733 16),(R (R Z4806 u8 8) u72 72),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1536,(R Z5604 u120 120),Z1536,Z1536⟩,⟨(R Z2591 u98 98),(R (R Z6888 u21 21) u85 85),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3293,(R (R Z7608 u21 21) u85 85),Z3293,Z3293⟩⟩,⟨⟨(R u91 Z982 91),(R Z4908 u12 12),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1813 u103 103),Z5852,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2779 u38 38) u182 182),Z7013,(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩,⟨Z3879,Z7796,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z181,Z4342,Z181,Z181⟩,⟨Z1206,Z5085,Z1206,Z1206⟩,⟨(R u37 Z2281 37),Z6580,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2979 121),Z7171,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z640 u141 141),(R (R (R (R Z4741 u8 8) u12 12) u36 36) u72 72),(R Z640 u141 141),(R Z640 u141 141)⟩,⟨(R u91 Z1424 91),(R Z5382 u42 42),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2441 44),Z6795,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3204,Z7513,Z3204,Z3204⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4836 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1552,(R (R Z5713 u36 36) u120 120),Z1552,Z1552⟩,⟨Z2642,Z6924,Z2642,Z2642⟩,⟨Z3509,(R (R Z7631 u21 21) u85 85),Z3509,Z3509⟩⟩,⟨⟨Z1025,(R Z4963 u12 12),Z1025,Z1025⟩,⟨(R u37 Z1885 37),Z6040,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2843,Z7035,Z2843,Z2843⟩,⟨(R (R Z3994 u8 8) u72 72),Z7836,(R (R Z3994 u8 8) u72 72),(R (R Z3994 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),Z4536,(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5128 u36 36),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z6680,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨Z3074,Z7334,Z3074,Z3074⟩⟩,⟨⟨(R u16 Z673 16),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1496,(R Z5433 u36 36),Z1496,Z1496⟩,⟨Z2464,(R (R Z6816 u21 21) u85 85),Z2464,Z2464⟩,⟨Z3245,Z7557,Z3245,Z3245⟩⟩,⟨⟨(R (R Z906 u2 2) u146 146),(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R u91 Z1597 91),(R (R (R Z5757 u36 36) u42 42) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2673 u36 36) u180 180),(R (R Z6959 u21 21) u85 85),(R (R Z2673 u36 36) u180 180),(R (R Z2673 u36 36) u180 180)⟩,⟨Z3591,Z7675,Z3591,Z3591⟩⟩,⟨⟨Z1095,(R (R Z4998 u12 12) u120 120),Z1095,Z1095⟩,⟨(R u37 Z1973 37),Z6085,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2867,Z7084,Z2867,Z2867⟩,(R (R Z4032 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4042 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1110,(R Z5006 u12 12),Z1110,Z1110⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z6092,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2872,Z7091,Z2872,Z2872⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4546,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5145,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2356,Z6700,Z2356,Z2356⟩,⟨Z3100,Z7340,Z3100,Z3100⟩⟩,⟨⟨(R u10 Z678 10),(R (R Z4768 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1502,(R Z5454 u36 36),Z1502,Z1502⟩,⟨(R (R Z2484 u80 80) u108 108),Z6824,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3257,Z7566,Z3257,Z3257⟩⟩,⟨⟨Z916,(R (R (R Z4865 u8 8) u36 36) u72 72),Z916,Z916⟩,⟨Z1621,(R Z5773 u36 36),Z1621,Z1621⟩,⟨Z2683,(R (R Z6966 u21 21) u85 85),Z2683,Z2683⟩,⟨Z3620,Z7682,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4146,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1141,(R (R Z5027 u12 12) u42 42),Z1141,Z1141⟩,⟨Z2112,Z6372,Z2112,Z2112⟩,⟨(R u121 Z2932 121),Z7113,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4660 u120 120),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1371 27),Z5221,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2389,Z6730,Z2389,Z2389⟩,⟨Z3155,Z7375,Z3155,Z3155⟩⟩,⟨⟨Z717,(R (R Z4792 u8 8) u72 72),Z717,Z717⟩,⟨Z1518,(R Z5532 u36 36),Z1518,Z1518⟩,⟨(R u34 Z2560 34),Z6869,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3275,(R (R Z7586 u21 21) u85 85),Z3275,Z3275⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4891 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5813 u42 42) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2740 101),Z6990,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3841,Z7784,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4250,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1194,(R Z5054 u12 12),Z1194,Z1194⟩,⟨(R Z2217 u108 108),(R (R Z6434 u21 21) u85 85),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2948 57),Z7148,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4724,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1393 91),Z5366,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2429 u103 103),Z6768,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3192,(R (R Z7493 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z768,(R (R Z4811 u8 8) u72 72),Z768,Z768⟩,⟨Z1541,(R Z5618 u42 42),Z1541,Z1541⟩,⟨Z2606,Z6895,Z2606,Z2606⟩,⟨Z3302,(R (R Z7619 u21 21) u85 85),Z3302,Z3302⟩⟩,⟨⟨Z1002,(R Z4924 u12 12),Z1002,Z1002⟩,⟨Z1854,(R Z5863 u120 120),Z1854,Z1854⟩,⟨(R (R Z2800 u102 102) u120 120),Z7024,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3884,Z7807,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4428,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1216,(R Z5098 u120 120),Z1216,Z1216⟩,⟨(R u101 Z2304 101),Z6598,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7312,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z650,(R (R (R Z4746 u8 8) u12 12) u72 72),Z650,Z650⟩,⟨(R u91 Z1429 91),Z5392,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2446 44),Z6803,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3209,Z7535,Z3209,Z3209⟩⟩,⟨⟨(R (R u16 (R (R Z802 u8 8) u12 12) 16) u144 144),(R (R Z4847 u8 8) u72 72),(R (R u16 (R (R Z802 u8 8) u12 12) 16) u144 144),(R (R u16 (R (R Z802 u8 8) u12 12) 16) u144 144)⟩,⟨(R u27 Z1566 27),(R Z5724 u42 42),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2648,Z6930,Z2648,Z2648⟩,⟨Z3536,Z7655,Z3536,Z3536⟩⟩,⟨⟨Z1030,(R Z4972 u12 12),Z1030,Z1030⟩,⟨(R u101 Z1902 101),Z6066,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7057,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨(R (R Z4004 u8 8) u72 72),Z7841,(R (R Z4004 u8 8) u72 72),(R (R Z4004 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4054 u12 12),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R (R (R Z5012 u12 12) u36 36) u42 42),Z1114,Z1114⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R Z6118 u21 21) u85 85),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2876,(R (R Z7095 u21 21) u85 85),Z2876,Z2876⟩⟩,⟨⟨Z300,(R (R Z4574 u36 36) u120 120),Z300,Z300⟩,⟨(R u10 Z1321 10),(R Z5154 u36 36),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2365,Z6715,Z2365,Z2365⟩,⟨(R u57 Z3106 57),Z7347,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R (R (R Z4775 u8 8) u42 42) u72 72),(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1506,Z5463,Z1506,Z1506⟩,⟨(R u57 Z2490 57),Z6833,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3262,(R (R Z7572 u21 21) u85 85),Z3262,Z3262⟩⟩,⟨⟨Z922,(R (R (R Z4869 u8 8) u42 42) u72 72),Z922,Z922⟩,⟨Z1634,(R Z5780 u36 36),Z1634,Z1634⟩,⟨Z2693,(R (R Z6970 u21 21) u85 85),Z2693,Z2693⟩,⟨Z3763,Z7700,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,Z4180,Z88,Z88⟩,⟨(R Z1145 u85 85),(R (R Z5038 u12 12) u120 120),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z6404 u21 21) u85 85),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2936 121),Z7119,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4680 u120 120),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1380 91),Z5297,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2404 u175 175),Z6736,(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨Z3173,Z7385,Z3173,Z3173⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4796 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1528,Z5569,Z1528,Z1528⟩,⟨Z2574,Z6875,Z2574,Z2574⟩,⟨Z3279,(R (R Z7600 u21 21) u85 85),Z3279,Z3279⟩⟩,⟨⟨(R u91 Z967 91),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),Z5840,(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨Z2766,Z7005,Z2766,Z2766⟩,⟨Z3861,Z7788,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z141,Z4292,Z141,Z141⟩,⟨(R Z1198 u85 85),Z5072,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2222,(R (R Z6446 u21 21) u85 85),Z2222,Z2222⟩,⟨(R u57 Z2955 57),Z7160,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z4734 u8 8) u12 12) u72 72),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u27 Z1398 27),(R Z5375 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2434 u103 103),Z6774,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3196,(R (R Z7498 u21 21) u85 85),Z3196,Z3196⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4819 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1545,Z5661,Z1545,Z1545⟩,⟨Z2623,Z6899,Z2623,Z2623⟩,⟨(R Z3311 u120 120),(R (R Z7624 u21 21) u85 85),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z1013,(R Z4947 u12 12),Z1013,Z1013⟩,⟨(R Z1867 u98 98),(R Z5871 u120 120),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7028,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨(R (R Z3980 u8 8) u72 72),Z7811,(R (R Z3980 u8 8) u72 72),(R (R Z3980 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4460,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1227 u8 8) u152 152),(R Z5111 u120 120),(R (R Z1227 u8 8) u152 152),(R (R Z1227 u8 8) u152 152)⟩,⟨(R u101 Z2313 101),Z6610,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7320 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z665,(R (R (R Z4750 u8 8) u12 12) u72 72),Z665,Z665⟩,⟨Z1470,(R Z5404 u120 120),Z1470,Z1470⟩,⟨(R u16 Z2450 16),(R (R Z6807 u21 21) u85 85),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3219,Z7543,Z3219,Z3219⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4852 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1584 91),Z5737,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2654,Z6950,Z2654,Z2654⟩,⟨Z3566,Z7659,Z3566,Z3566⟩⟩,⟨⟨Z1035,(R Z4985 u12 12),Z1035,Z1035⟩,⟨(R u37 Z1960 37),Z6071,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2860,Z7063,Z2860,Z2860⟩,⟨(R (R (R Z4012 u8 8) u36 36) u72 72),Z7848,(R (R (R Z4012 u8 8) u36 36) u72 72),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4088 u12 12) u42 42),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1133,(R (R Z5018 u12 12) u36 36),Z1133,Z1133⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z6238,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2880,(R (R Z7101 u21 21) u85 85),Z2880,Z2880⟩⟩,⟨⟨(R Z326 u135 135),(R Z4594 u42 42),(R Z326 u135 135),(R Z326 u135 135)⟩,⟨Z1344,Z5175,Z1344,Z1344⟩,⟨Z2374,Z6720,Z2374,Z2374⟩,⟨(R u121 Z3136 121),Z7365,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z687 16),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1510,(R Z5470 u36 36),Z1510,Z1510⟩,⟨(R u121 Z2525 121),Z6850,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3266,(R (R Z7576 u21 21) u85 85),Z3266,Z3266⟩⟩,⟨⟨Z927,(R (R (R Z4873 u8 8) u42 42) u72 72),Z927,Z927⟩,⟨Z1647,(R Z5797 u42 42),Z1647,Z1647⟩,⟨(R Z2698 u120 120),Z6977,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3787,Z7770,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4198,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1158,(R Z5042 u12 12),Z1158,Z1158⟩,⟨(R u44 Z2172 44),(R (R Z6417 u21 21) u85 85),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2940 121),Z7139,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R Z4696 u120 120),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1384 91),(R Z5318 u42 42),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2411,Z6742,Z2411,Z2411⟩,⟨Z3178,Z7391,Z3178,Z3178⟩⟩,⟨⟨(R u16 Z726 16),(R (R Z4802 u8 8) u72 72),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1533,Z5596,Z1533,Z1533⟩,⟨(R Z2588 u98 98),Z6882,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3283,(R (R Z7604 u21 21) u85 85),Z3283,Z3283⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z4903 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1801,(R Z5849 u120 120),Z1801,Z1801⟩,⟨(R (R Z2776 u38 38) u182 182),Z7010,(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩,⟨Z3874,Z7793,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R (R (R (R Z167 u2 2) u8 8) u12 12) u36 36) u132 132),Z4312,(R (R (R (R (R Z167 u2 2) u8 8) u12 12) u36 36) u132 132),(R (R (R (R (R Z167 u2 2) u8 8) u12 12) u36 36) u132 132)⟩,⟨Z1202,(R Z5078 u36 36),Z1202,Z1202⟩,⟨(R (R u44 (R (R (R Z2249 u12 12) u36 36) u42 42) 44) u172 172),Z6512,(R (R u44 (R (R (R Z2249 u12 12) u36 36) u42 42) 44) u172 172),(R (R u44 (R (R (R Z2249 u12 12) u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2976 121),Z7167,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z4738 u8 8) u12 12) u72 72),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1421 91),(R Z5379 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2438,Z6778,Z2438,Z2438⟩,⟨Z3201,Z7506,Z3201,Z3201⟩⟩,⟨⟨(R u16 Z780 16),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1549,(R Z5703 u120 120),Z1549,Z1549⟩,⟨Z2632,Z6920,Z2632,Z2632⟩,⟨(R Z3315 u120 120),(R (R Z7628 u21 21) u85 85),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z1018,(R Z4959 u12 12),Z1018,Z1018⟩,⟨(R u37 Z1879 37),Z6030,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2815,Z7032,Z2815,Z2815⟩,⟨(R (R Z3988 u8 8) u72 72),Z7816,(R (R Z3988 u8 8) u72 72),(R (R Z3988 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4514 u36 36),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1238,(R Z5123 u120 120),Z1238,Z1238⟩,⟨(R u101 Z2322 101),Z6622,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3052,(R (R Z7327 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z670,(R (R Z4755 u8 8) u72 72),Z670,Z670⟩,⟨Z1489,(R Z5412 u120 120),Z1489,Z1489⟩,⟨(R u44 (R u16 Z2454 16) 44),(R (R Z6813 u21 21) u85 85),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3236,Z7554,Z3236,Z3236⟩⟩,⟨⟨Z896,(R (R Z4856 u8 8) u72 72),Z896,Z896⟩,⟨(R u91 Z1591 91),(R Z5749 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2662,Z6955,Z2662,Z2662⟩,⟨Z3575,Z7665,Z3575,Z3575⟩⟩,⟨⟨Z1039,(R Z4989 u12 12),Z1039,Z1039⟩,⟨(R u37 Z1970 37),Z6082,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2864,Z7067,Z2864,Z2864⟩,⟨(R (R Z4024 u8 8) u72 72),Z7852,(R (R Z4024 u8 8) u72 72),(R (R Z4024 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4108 u12 12) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,(R (R Z5023 u12 12) u42 42),Z1137,Z1137⟩,⟨(R u121 Z2100 121),Z6272,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2915 57),(R (R Z7105 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4608 u42 42) u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1356 u74 74),Z5180,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2380 u102 102),Z6726,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3143 121),Z7371,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z691,(R (R Z4785 u8 8) u72 72),Z691,Z691⟩,⟨Z1514,(R Z5503 u120 120),Z1514,Z1514⟩,⟨Z2541,Z6857,Z2541,Z2541⟩,⟨Z3271,(R (R Z7582 u21 21) u85 85),Z3271,Z3271⟩⟩,⟨⟨Z932,(R (R Z4886 u8 8) u72 72),Z932,Z932⟩,⟨(R Z1655 u80 80),(R (R Z5803 u42 42) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u101 Z2729 101),Z6981,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3830,Z7774,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4240 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1182,(R Z5048 u12 12),Z1182,Z1182⟩,⟨Z2207,(R (R Z6426 u21 21) u85 85),Z2207,Z2207⟩,⟨(R u121 Z2944 121),Z7143,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4712 u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1389 91),(R Z5342 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2418,Z6746,Z2418,Z2418⟩,⟨Z3182,Z7396,Z3182,Z3182⟩⟩,⟨⟨Z739,(R (R Z4807 u8 8) u72 72),Z739,Z739⟩,⟨Z1537,Z5606,Z1537,Z1537⟩,⟨(R Z2592 u98 98),Z6889,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3294,(R (R Z7609 u21 21) u85 85),Z3294,Z3294⟩⟩,⟨⟨Z985,(R Z4910 u12 12),Z985,Z985⟩,⟨(R Z1814 u103 103),(R Z5853 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2784,Z7014,Z2784,Z2784⟩,⟨Z3880,Z7803,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z182,Z4348,Z182,Z182⟩,⟨Z1208,Z5089,Z1208,Z1208⟩,⟨(R u37 Z2284 37),Z6582,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2980 121),Z7172,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z643 u141 141),(R (R (R (R Z4742 u8 8) u12 12) u42 42) u72 72),(R Z643 u141 141),(R Z643 u141 141)⟩,⟨(R u91 Z1425 91),(R Z5383 u42 42),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6797,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3205,Z7516,Z3205,Z3205⟩⟩,⟨⟨(R (R u16 (R (R Z798 u8 8) u12 12) 16) u144 144),(R (R Z4838 u8 8) u72 72),(R (R u16 (R (R Z798 u8 8) u12 12) 16) u144 144),(R (R u16 (R (R Z798 u8 8) u12 12) 16) u144 144)⟩,⟨(R u27 Z1554 27),(R Z5718 u42 42),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2644,Z6926,Z2644,Z2644⟩,⟨Z3510,(R (R Z7632 u21 21) u85 85),Z3510,Z3510⟩⟩,⟨⟨Z1026,(R Z4964 u12 12),Z1026,Z1026⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),Z6046,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,⟨Z2845,Z7036,Z2845,Z2845⟩,⟨(R (R Z3996 u8 8) u72 72),Z7837,(R (R Z3996 u8 8) u72 72),(R (R Z3996 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R Z4538 u120 120),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5134 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z6684,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨Z3089,Z7335,Z3089,Z3089⟩⟩,⟨⟨(R u16 Z674 16),(R (R (R Z4759 u8 8) u42 42) u72 72),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R Z1498 u85 85),Z5441,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2469,(R (R Z6817 u21 21) u85 85),Z2469,Z2469⟩,⟨Z3246,Z7558,Z3246,Z3246⟩⟩,⟨⟨(R (R Z908 u2 2) u146 146),(R (R (R Z4861 u8 8) u36 36) u72 72),(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R u91 Z1598 91),(R (R Z5758 u36 36) u42 42),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2676,(R (R Z6960 u21 21) u85 85),Z2676,Z2676⟩,⟨Z3614,Z7676,Z3614,Z3614⟩⟩,⟨⟨Z1106,(R Z5001 u12 12),Z1106,Z1106⟩,⟨(R u37 Z1974 37),Z6086,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2868,Z7086,Z2868,Z2868⟩,(R (R (R Z4034 u8 8) u72 72) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33296 ok33296)
