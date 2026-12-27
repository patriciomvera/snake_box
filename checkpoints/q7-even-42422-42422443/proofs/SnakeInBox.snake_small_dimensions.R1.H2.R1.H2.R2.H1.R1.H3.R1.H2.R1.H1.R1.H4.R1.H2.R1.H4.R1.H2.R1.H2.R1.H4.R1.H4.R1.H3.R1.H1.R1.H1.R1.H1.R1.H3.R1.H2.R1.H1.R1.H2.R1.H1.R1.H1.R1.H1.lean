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
private def s19696 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15301738596) (lf 90119) (lf 90119)) (node (lf 1071953480082833550) (lf 8707754993589701623822) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 3542202753600629358622) (lf 141304358887647)) (node (node (lf 85771370446980) (lf 1026913081534218280) (lf 85771370446980) (lf 85771370446980)) (node (lf 11585104751533025091610) (lf 130856648556636) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1892455) (lf 3424615)) (node (node (lf 120956816408716) (lf 8559928836122088685576) (lf 120956816408716) (lf 120956816408716)) (node (lf 869299194305118384) (lf 130856782774366) (lf 869299194305118384) (lf 869299194305118384)) (lf 130307900350637) (lf 878300894658461736)) (node (node (lf 57727649128457) (lf 8191093036038052151308) (lf 57727649128457) (lf 57727649128457)) (lf 14698586323) (lf 16980549845) (lf 125354526933016))) (node (node (node (lf 1335443) (lf 810731503327019032) (lf 1335443) (lf 1335443)) (node (lf 97318524526761) (lf 1343524) (lf 97318524526761) (lf 97318524526761)) (lf 1843297) (lf 70927023808609)) (node (node (lf 14161240211) (lf 7084387492795500675124) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311925) (lf 120957285662756) (lf 68723839311925) (lf 68723839311925)) (lf 62129454243941) (lf 3359103)) (node (node (lf 11208532131) (lf 90169080578056) (lf 11208532131) (lf 11208532131)) (node (lf 963880284776317062) (lf 8560280145480326545468) (lf 963880284776317062) (lf 963880284776317062)) (lf 139654017663206) (lf 107214464221236)) (node (node (lf 128104447385737) (lf 8781442889593360089100) (lf 128104447385737) (lf 128104447385737)) (lf 122060220809414) (lf 140754200363192) (lf 14228455464))) (node (node (node (lf 11208302727) (lf 6346436651858344083484) (lf 11208302727) (lf 11208302727)) (node (lf 134153036538020) (lf 1818718) (lf 134153036538020) (lf 134153036538020)) (lf 123709958095056) (lf 141304359002305)) (node (node (lf 1253401) (lf 1135012667536048192) (lf 1253401) (lf 1253401)) (node (lf 139101174472861) (lf 8707863092075386617892) (lf 139101174472861) (lf 139101174472861)) (lf 136904835915945) (lf 13087703092)) (node (node (lf 125905692565667) (lf 9445777875628221857800) (lf 125905692565667) (lf 125905692565667)) (node (lf 58280156708874) (lf 9445795942803289505896) (lf 58280156708874) (lf 58280156708874)) (lf 62129722695729) (lf 1144019867797536832)) (node (node (lf 59926672416781) (lf 90169483231246) (lf 59926672416781) (lf 59926672416781)) (lf 14832853203) (lf 70926889492573) (lf 105564793733166))) (node (node (node (lf 7379454317793297612932) (lf 8264952085320225423400) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362543129) (lf 129754989428796) (lf 4362543129) (lf 4362543129)) (lf 7047258149) (lf 3457321)) (node (node (lf 1286173) (lf 1117019159479058534) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 114362497499206) (lf 12953575583) (lf 12953575583)) (lf 15906726115) (lf 16644137080)) (node (node (lf 3154452519) (lf 9445426597056309575692) (lf 3154452519) (lf 3154452519)) (lf 7449731087) (lf 2007251) (lf 1144039662764933220)) (node (node (lf 1062952877965025444) (lf 8781388847497343172622) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 139103322218715) (lf 141304224653501) (lf 139650862661696)))) (node (node (node (node (lf 1106053) (lf 17046683760) (lf 1106053) (lf 1106053)) (node (lf 26941189365801) (lf 8560226076996030562318) (lf 26941189365801) (lf 26941189365801)) (lf 140202833862875) (lf 140204578824383)) (node (node (lf 1171471) (lf 1116985074618597416) (lf 1171471) (lf 1171471)) (node (lf 137451571470490) (lf 130856782774366) (lf 137451571470490) (lf 137451571470490)) (lf 131407277777123) (lf 3539315)) (node (node (lf 52228882915343) (lf 90169080578056) (lf 52228882915343) (lf 52228882915343)) (node (lf 1153027620231119024) (lf 140753058660456) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 130307833233580) (lf 1116999921246863400)) (node (node (lf 89464347826477860678565896) (lf 96766418878476) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14698569875) (lf 16443416757) (lf 94568469331996))) (node (node (node (lf 9463472261) (lf 8412580072309605793816) (lf 9463472261) (lf 9463472261)) (node (lf 97318457409704) (lf 114360215797796) (lf 97318457409704) (lf 97318457409704)) (lf 6510338129) (lf 70927023611969)) (node (node (lf 3489857554) (lf 116561655791668) (lf 3489857554) (lf 3489857554)) (node (lf 68723570810909) (lf 130852890460196) (lf 68723570810909) (lf 68723570810909)) (lf 62129454243881) (lf 13087473688)) (node (node (lf 1351717) (lf 108860778528776) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 8781641079862801956934) (lf 114912455614601) (lf 114912455614601)) (lf 1144045712696983726) (lf 1116994971498381370)) (node (node (lf 128105521160329) (lf 8707754992490189996044) (lf 128105521160329) (lf 128105521160329)) (lf 8120967255) (lf 8523833403) (lf 136350717116456))) (node (node (node (lf 13355835527) (lf 9150359765465805717532) (lf 13355835527) (lf 13355835527)) (node (lf 1564857) (lf 2097280) (lf 1564857) (lf 1564857)) (lf 140752589652176) (lf 141304224751841)) (node (node (lf 12349284488) (lf 136353670561912) (lf 12349284488) (lf 12349284488)) (node (lf 7084401006900703232156) (lf 120958090969136) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 128108474212521) (lf 13087801408)) (node (node (lf 125905692598437) (lf 6493893502061884063756) (lf 125905692598437) (lf 125905692598437)) (lf 1794187) (lf 70926084153425) (lf 138552693776508)) (node (node (lf 59927477723149) (lf 108861181181966) (lf 59927477723149) (lf 59927477723149)) (lf 16846151899) (lf 114852675792889672658419772) (lf 105565196386356))) (node (node (node (lf 122891) (lf 8412580081105698816040) (lf 122891) (lf 122891)) (node (lf 12953526453) (lf 122059079008326) (lf 12953526453) (lf 12953526453)) (lf 128108474425509) (lf 3522869)) (node (node (lf 33537051025421) (lf 76974940848136) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325179) (lf 130855172161606) (lf 17114325179) (lf 17114325179)) (lf 1126030764565946594) (lf 17047249022)) (node (node (lf 11745435815) (lf 103363488743436) (lf 11745435815) (lf 11745435815)) (lf 6443114574) (lf 137455329886418) (lf 136348770959472)) (node (node (lf 8707709976289488437388) (lf 120955809267726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 123709890928797) (lf 139104664395965) (lf 16644636792)))) (node (node (node (node (lf 1597573) (lf 954849992621932568) (lf 1597573) (lf 1597573)) (node (lf 62125695688745) (lf 8707908115977032499214) (lf 62125695688745) (lf 62125695688745)) (lf 140202833862815) (lf 1153061709118423230)) (node (node (lf 2877899257575230226438) (lf 7084387488397454164012) (lf 2877899257575230226438) (lf 2877899257575230226438)) (node (lf 35738222026797) (lf 140753058660456) (lf 35738222026797) (lf 35738222026797)) (lf 128108608413863) (lf 3449251)) (node (node (lf 122606218043535) (lf 108860778528776) (lf 122606218043535) (lf 122606218043535)) (node (lf 1859779) (lf 8191246178216592326704) (lf 1859779) (lf 1859779)) (lf 1957999) (lf 1008900883859898412)) (node (node (lf 97318121824393) (lf 120955675049996) (lf 97318121824393) (lf 97318121824393)) (lf 16376307922) (lf 13872528070710125199416) (lf 125354795368476))) (node (node (node (lf 1105927) (lf 1008922874964869144) (lf 1105927) (lf 1105927)) (node (lf 4094074917) (lf 129753378816036) (lf 4094074917) (lf 4094074917)) (lf 8657838173) (lf 70926889525313)) (node (node (lf 10671562903) (lf 109964048597056) (lf 10671562903) (lf 10671562903)) (node (lf 106115557187741) (lf 8117360116132747804708) (lf 106115557187741) (lf 106115557187741)) (lf 66527500738601) (lf 13087522846)) (node (node (lf 55528894341157) (lf 127552476479496) (lf 55528894341157) (lf 55528894341157)) (node (lf 114362699792520) (lf 8191345275000580702288) (lf 114362699792520) (lf 114362699792520)) (lf 62129856946225) (lf 1026927930309902400)) (node (node (lf 8560118005452542083208) (lf 8560280119092047478796) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8053850198) (lf 16980598971) (lf 98967589650476))) (node (node (node (lf 1610686470) (lf 9371954881531346681884) (lf 1610686470) (lf 1610686470)) (node (lf 1564823) (lf 122057602613296) (lf 1564823) (lf 1564823)) (lf 15772459235) (lf 1157564759124410592)) (node (node (lf 87421711769747) (lf 125358553563236) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592315) (lf 130853695766576) (lf 4362592315) (lf 4362592315)) (lf 1049465172316979368) (lf 14362894422)) (node (node (lf 125906229502117) (lf 8190993956846249820172) (lf 125906229502117) (lf 125906229502117)) (lf 6376005711) (lf 111225898279995991999184976) (lf 123154631360608)) (node (node (lf 103915728511117) (lf 127552879132686) (lf 103915728511117) (lf 103915728511117)) (lf 9224371956933029675162) (lf 141304224768237) (lf 136351925076026))) (node (node (node (lf 1269899) (lf 1117002670025932840) (lf 1269899) (lf 1269899)) (node (lf 12953526441) (lf 140750776959046) (lf 12953526441) (lf 12953526441)) (lf 134705812644005) (lf 3408193)) (node (node (lf 6241361933) (lf 8190984947447971807240) (lf 6241361933) (lf 6241361933)) (node (lf 1581121) (lf 127557308317776) (lf 1581121) (lf 1581121)) (lf 62129722662957) (lf 878294296783290396)) (node (node (lf 15503515811) (lf 122055186694156) (lf 15503515811) (lf 15503515811)) (lf 7516979281) (lf 8121131061) (lf 1135043454868357240)) (node (node (lf 131403519221927) (lf 7674638246268285353998) (lf 131403519221927) (lf 131403519221927)) (lf 1008927827197329564) (lf 9445872513899808129212) (lf 15034122336)))) (node (node (node (node (lf 1597575) (lf 774702706307989528) (lf 1597575) (lf 1597575)) (node (lf 62126769446957) (lf 103364428267546) (lf 62126769446957) (lf 62126769446957)) (lf 1008928926708973726) (lf 70927023841401)) (node (node (lf 95668115988618) (lf 1008900882047959084) (lf 95668115988618) (lf 95668115988618)) (node (lf 68723570860077) (lf 96768029491236) (lf 68723570860077) (lf 68723570860077)) (lf 1071984270166999206) (lf 3391869)) (node (node (lf 999903581552459926) (lf 127552476479496) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56080328089606) (lf 8560289146082511536176) (lf 56080328089606) (lf 56080328089606)) (lf 4132570630350539702318) (lf 878304193998700596)) (node (node (lf 97318121808009) (lf 7674638245168773726220) (lf 97318121808009) (lf 97318121808009)) (lf 6376054855) (lf 140754200461544) (lf 95668786282536))) (node (node (node (lf 4764917767) (lf 1117009266021957656) (lf 4764917767) (lf 4764917767)) (node (lf 103366442524836) (lf 1540156) (lf 103366442524836) (lf 103366442524836)) (lf 141302345490653) (lf 70926620958785)) (node (node (lf 14429642899) (lf 1144030866470584384) (lf 14429642899) (lf 14429642899)) (node (lf 106115557138605) (lf 8707709969688055742500) (lf 106115557138605) (lf 106115557138605)) (lf 540493534982864936) (lf 13087637548)) (node (node (lf 450388552992489509) (lf 8117360100739585015816) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 745551) (lf 8707908158857985982556) (lf 745551) (lf 745551)) (lf 70926084202577) (lf 1116998270033264704)) (node (node (lf 26941055082509) (lf 8707908114877520871436) (lf 26941055082509) (lf 26941055082509)) (lf 6376104027) (lf 16846250171) (lf 11543642156))) (node (node (node (lf 110512261243017) (lf 9298275991627431346204) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362543157) (lf 108864268189756) (lf 4362543157) (lf 4362543157)) (lf 15772442787) (lf 1157563659344150720)) (node (node (lf 6862900449933387776138) (lf 1144052858045317244) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341871) (lf 122058407919676) (lf 8523341871) (lf 8523341871)) (lf 7449976939) (lf 15302418532)) (node (node (lf 8412490009117514285188) (lf 84671790792716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7449731143) (lf 1007733) (lf 1035953271707844708)) (node (node (lf 130304812884133) (lf 6493992582353198022670) (lf 130304812884133) (lf 130304812884133)) (lf 558499136593936412) (lf 139105067049149) (lf 126456722931776))) (node (node (node (lf 24191134965770) (lf 1026937274548125736) (lf 24191134965770) (lf 24191134965770)) (node (lf 16711622825) (lf 140751448047696) (lf 16711622825) (lf 16711622825)) (lf 1062977070778040484) (lf 3391845)) (node (node (lf 121506572230797) (lf 78074452492296) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197744817) (lf 129757136912476) (lf 141300197744817) (lf 141300197744817)) (lf 558507933760831532) (lf 107212853608476)) (node (node (lf 8486285992611741450374) (lf 140746884644876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1835217) (lf 16712114405) (lf 85772107743256)) (node (node (lf 131403384938639) (lf 8781442890692871716878) (lf 131403384938639) (lf 131403384938639)) (lf 1826911) (lf 70927023726687) (lf 16644735096))))) (node (node (node (node (node (lf 155655) (lf 15435956326) (lf 155655) (lf 155655)) (node (lf 1071961176731410574) (lf 8781541969884674048014) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 4649011904371877330974) (lf 141304358887615)) (node (node (lf 94567463469188) (lf 9150611973642008690728) (lf 94567463469188) (lf 94567463469188)) (node (lf 138001528627387) (lf 140752253354076) (lf 138001528627387) (lf 138001528627387)) (lf 61029942616135) (lf 3441009)) (node (node (lf 120958896808090) (lf 8707502788712033533960) (lf 120958896808090) (lf 120958896808090)) (node (lf 9445602264933595545776) (lf 140752387571806) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 139104127639725) (lf 1026927928699289640)) (node (node (lf 89464347790445215167578120) (lf 8560027917512914272268) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 14295916691) (lf 16980549813) (lf 10201464856))) (node (node (node (lf 1597587) (lf 9150395792063801491480) (lf 1597587) (lf 1597587)) (node (lf 106114751783085) (lf 96768029491236) (lf 106114751783085) (lf 106114751783085)) (lf 6510338141) (lf 70927023808577)) (node (node (lf 115459056910483) (lf 9297996781644673400884) (lf 115459056910483) (lf 115459056910483)) (node (lf 68723839311917) (lf 122056797306916) (lf 68723839311917) (lf 68723839311917)) (lf 66527500755045) (lf 3383707)) (node (node (lf 15235063971) (lf 7305649318299359805448) (lf 15235063971) (lf 15235063971)) (node (lf 1035937878814244998) (lf 8191345269503022563398) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 131407344877742) (lf 1116999922052169780)) (node (node (lf 101716705222793) (lf 8560136003903971360780) (lf 101716705222793) (lf 101716705222793)) (lf 122060220809366) (lf 2056315) (lf 123156577386536))) (node (node (node (lf 13355786375) (lf 756690506821730332) (lf 13355786375) (lf 13355786375)) (node (lf 466983) (lf 1900648) (lf 466983) (lf 466983)) (lf 140752589668572) (lf 141304358969569)) (node (node (lf 204809) (lf 9298276011418640646208) (lf 204809) (lf 204809)) (node (lf 103915996946589) (lf 103365904662576) (lf 103915996946589) (lf 103915996946589)) (lf 128108608430249) (lf 12483387450)) (node (node (lf 125906229436579) (lf 78074720927756) (lf 125906229436579) (lf 125906229436579)) (lf 1794243) (lf 70926084186193) (lf 139651400097918)) (node (node (lf 33538124849165) (lf 1163278) (lf 33538124849165) (lf 33538124849165)) (lf 16846135515) (lf 70926889492541) (lf 13423198254))) (node (node (node (lf 900812294652502150) (lf 810740299420041256) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8120705081) (lf 130854501072956) (lf 8120705081) (lf 8120705081)) (lf 7315693605) (lf 3391797)) (node (node (lf 1946378253) (lf 1135043453861691504) (lf 1946378253) (lf 1946378253)) (node (lf 17114341567) (lf 120959567364166) (lf 17114341567) (lf 17114341567)) (lf 16846266603) (lf 16644595832)) (node (node (lf 6912548903) (lf 90169349013516) (lf 6912548903) (lf 6912548903)) (lf 1712209) (lf 2056419) (lf 126456924340326)) (node (node (lf 1062946280693858444) (lf 9445471634152094990350) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 123709890977949) (lf 141304224522429) (lf 1736904)))) (node (node (node (node (lf 1138821) (lf 138555109113976) (lf 1138821) (lf 1138821)) (node (lf 35737416622125) (lf 8781587005880947834894) (lf 35737416622125) (lf 35737416622125)) (lf 123710025195679) (lf 140203773386943)) (node (node (lf 351297264616030214) (lf 6862999537914772619308) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 137451705688218) (lf 140752387571806) (lf 137451705688218) (lf 137451705688218)) (lf 128108608643271) (lf 3375481)) (node (node (lf 87421577519247) (lf 1114120) (lf 87421577519247) (lf 87421577519247)) (node (lf 1153027620096901296) (lf 140753461313646) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 138554371817644) (lf 1144021519011135528)) (node (node (lf 97318121824421) (lf 103363488743436) (lf 97318121824421) (lf 97318121824421)) (lf 8043744303020015894674) (lf 9298276040562678857908) (lf 98966515908636))) (node (node (node (lf 11074084997) (lf 864774698855563288) (lf 11074084997) (lf 11074084997)) (node (lf 105564995961004) (lf 120957285662756) (lf 105564995961004) (lf 105564995961004)) (lf 8657838175) (lf 70926889590897)) (node (node (lf 3489890322) (lf 1144013269855240244) (lf 3489890322) (lf 3489890322)) (node (lf 68723570745373) (lf 6936768495413189017636) (lf 68723570745373) (lf 68723570745373)) (lf 66527500754985) (lf 10470121500)) (node (node (lf 29140078370853) (lf 114358336749576) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147913) (lf 9445723866517553774662) (lf 128106595147913) (lf 128106595147913)) (lf 62129856946281) (lf 1144021520219095098)) (node (node (lf 6789194545579406164104) (lf 8781541968785162420236) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6510272537) (lf 17114833147) (lf 138549740404776))) (node (node (node (lf 13355901063) (lf 810733702350274588) (lf 13355901063) (lf 13355901063)) (node (lf 1515687) (lf 108863462883376) (lf 1515687) (lf 1515687)) (lf 6913040483) (lf 141304224751809)) (node (node (lf 1269787) (lf 1008923978503028822) (lf 1269787) (lf 1269787)) (node (lf 9298023808194401697964) (lf 122057602613296) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 136904835670185) (lf 1638539)) (node (node (lf 125906229469349) (lf 7305550241306580729868) (lf 125906229469349) (lf 125906229469349)) (lf 1925259) (lf 70926084153393) (lf 1035945575126450262)) (node (node (lf 103915728511141) (lf 114358739402766) (lf 103915728511141) (lf 103915728511141)) (lf 14967070875) (lf 114852675792889672658288700) (lf 138550545711156))) (node (node (node (lf 221195) (lf 864783494948585512) (lf 221195) (lf 221195)) (node (lf 12416622761) (lf 127556637229126) (lf 12416622761) (lf 12416622761)) (lf 130307497681061) (lf 3522871)) (node (node (lf 51129237069837) (lf 76974940848136) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819226783) (lf 140750776959046) (lf 12819226783) (lf 12819226783)) (lf 1941613) (lf 878307490654584856)) (node (node (lf 11342766215) (lf 108861046964236) (lf 11342766215) (lf 11342766215)) (lf 7516856398) (lf 2007157) (lf 136352529055856)) (node (node (lf 1433647) (lf 122055320911886) (lf 1433647) (lf 1433647)) (lf 139103322218653) (lf 139104127525053) (lf 16913072252)))) (node (node (node (node (lf 1138823) (lf 8412471985918548705304) (lf 1138823) (lf 1138823)) (node (lf 62126769446959) (lf 8781695092272004923406) (lf 62126769446959) (lf 62126769446959)) (lf 140202699612375) (lf 1153061708313116862)) (node (node (lf 96217938911367) (lf 9297996777246626889772) (lf 96217938911367) (lf 96217938911367)) (node (lf 68723839311931) (lf 130857722298476) (lf 68723839311931) (lf 68723839311931)) (lf 131407143526599) (lf 3473785)) (node (node (lf 122608365592719) (lf 114358336749576) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630279) (lf 8707755012281399296048) (lf 1630279) (lf 1630279)) (lf 69826572574823) (lf 1026927928967725100)) (node (node (lf 128104984289447) (lf 122055186694156) (lf 128104984289447) (lf 128104984289447)) (lf 134155184283858) (lf 141303956283625) (lf 10604118046))) (node (node (node (lf 1006706695) (lf 1026937273474383896) (lf 1006706695) (lf 1006706695)) (node (lf 11363716799950966136868) (lf 130852890460196) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 70925010313297) (lf 70926889394241)) (node (node (lf 10268893319) (lf 1026937276158738496) (lf 10268893319) (lf 10268893319)) (node (lf 103916399665325) (lf 8191147092427720228900) (lf 103916399665325) (lf 103916399665325)) (lf 66528037642281) (lf 11275427880)) (node (node (lf 234211372563734562) (lf 129751499767816) (lf 234211372563734562) (lf 234211372563734562)) (node (lf 1044949476249747592) (lf 9445723872015111913552) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 70926084202601) (lf 1035935129564659776)) (node (node (lf 8560118009301034107016) (lf 9445723834631716569100) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6443155480) (lf 17114816747) (lf 102266124582956))) (node (node (node (lf 2684428294) (lf 1026906484464451612) (lf 2684428294) (lf 2684428294)) (node (lf 1368215) (lf 127555160834096) (lf 1368215) (lf 1368215)) (lf 15369789603) (lf 1157564759124410560)) (node (node (lf 102815008792731) (lf 136353669906544) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592303) (lf 140749300564016) (lf 4362592303) (lf 4362592303)) (lf 1117020816129196200) (lf 15033524320)) (node (node (lf 125906229436549) (lf 8559928838321111941132) (lf 125906229436549) (lf 125906229436549)) (lf 7449747535) (lf 111225898279995991999184944) (lf 123158389456992)) (node (node (lf 130304812916909) (lf 129751902421006) (lf 130304812916909) (lf 130304812916909)) (lf 1810525) (lf 141304224768221) (lf 138550948364346))) (node (node (node (lf 1155085) (lf 1144024267790204968) (lf 1155085) (lf 1155085)) (node (lf 12953526425) (lf 127557308317776) (lf 12953526425) (lf 12953526425)) (lf 134706081079461) (lf 3440961)) (node (node (lf 6241624093) (lf 8707493781512778776584) (lf 6241624093) (lf 6241624093)) (node (lf 70922862567473) (lf 129756331606096) (lf 70922862567473) (lf 70922862567473)) (lf 68727060930605) (lf 878296495806578716)) (node (node (lf 11745419399) (lf 127552744914956) (lf 11745419399) (lf 11745419399)) (lf 15034097864) (lf 8389566565) (lf 1135043458626453624)) (node (node (lf 105015240155279) (lf 8117360104038119899150) (lf 105015240155279) (lf 105015240155279)) (lf 1135030266232520860) (lf 9335178535360133824700) (lf 15302557796)))) (node (node (node (node (lf 1204363) (lf 9297933715856727310360) (lf 1204363) (lf 1204363)) (node (lf 62126769446953) (lf 120956614574106) (lf 62126769446953) (lf 62126769446953)) (lf 1144037465621479582) (lf 70927023841393)) (node (node (lf 783713206178758790) (lf 900825490267832366) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 68723570860061) (lf 103365099356196) (lf 68723570860061) (lf 68723570860061)) (lf 1044962122311188646) (lf 3416479)) (node (node (lf 999903581552459918) (lf 129751499767816) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 127008023060679) (lf 8707863098672456384560) (lf 127008023060679) (lf 127008023060679)) (lf 131407411994799) (lf 878307492533633076)) (node (node (lf 128104984289445) (lf 8191147079233580695564) (lf 128104984289445) (lf 128104984289445)) (lf 122609976631495) (lf 1153058410180968632) (lf 102265856147496))) (node (node (node (lf 4765048839) (lf 1135023664531472408) (lf 4765048839) (lf 4765048839)) (node (lf 1098981675520925860) (lf 1622086) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 141302345490641) (lf 70926084087873)) (node (node (lf 10671546503) (lf 1008911877164236864) (lf 10671546503) (lf 10671546503)) (node (lf 106115557138589) (lf 8117459195324550135844) (lf 106115557138589) (lf 106115557138589)) (lf 128108608659657) (lf 11678081070)) (node (node (lf 95119098552483) (lf 8191147077034557440008) (lf 95119098552483) (lf 95119098552483)) (node (lf 876623) (lf 9445777921807710224476) (lf 876623) (lf 876623)) (lf 62129856716849) (lf 1116999922857476160)) (node (node (lf 59926672416805) (lf 8781695091172493295628) (lf 59926672416805) (lf 59926672416805)) (lf 6241869851) (lf 16846119099) (lf 136350985551916))) (node (node (node (lf 756688309476966532) (lf 1117002669354844190) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3825639465) (lf 120958896275516) (lf 3825639465) (lf 3825639465)) (lf 8634112179769926238370) (lf 3547567)) (node (node (lf 8043492070650799079562) (lf 1035953266137808996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8523341855) (lf 127555966140476) (lf 8523341855) (lf 8523341855)) (lf 7315742819) (lf 15436636262)) (node (node (lf 8412526037914533249156) (lf 6493947545257412608012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5302181903) (lf 1666398940121808978) (lf 125357412712548)) (node (node (lf 130303739076749) (lf 7305649321597894688782) (lf 130303739076749) (lf 130303739076749)) (lf 68175962783772) (lf 141304224719085) (lf 12885819456))) (node (node (node (lf 24191134965770) (lf 1117009267095699496) (lf 24191134965770) (lf 24191134965770)) (node (lf 16711622809) (lf 122060555403356) (lf 16711622809) (lf 16711622809)) (lf 1099005867797004452) (lf 3457381)) (node (node (lf 121508719730843) (lf 78074452492296) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557171377) (lf 130856648556636) (lf 106115557171377) (lf 106115557171377)) (lf 558506284292014124) (lf 1116999920441557020)) (node (node (lf 26940786647049) (lf 90169349013516) (lf 26940786647049) (lf 26940786647049)) (lf 15034097864) (lf 16712114389) (lf 92369177608216)) (node (node (lf 131404458745999) (lf 8117414147233648443406) (lf 131404458745999) (lf 131404458745999)) (lf 53332690001951) (lf 14093889002893577404478) (lf 139652339056726))))) (node (node (node (node (node (lf 286727) (lf 16643981424) (lf 286727) (lf 286727)) (node (lf 8781505959783715618958) (lf 9445624756539425865742) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 4649011904371608895518) (lf 141304358756543)) (node (node (lf 94568470126730) (lf 1035920280788975656) (lf 94568470126730) (lf 94568470126730)) (node (lf 104466222637210) (lf 127558247841886) (lf 104466222637210) (lf 104466222637210)) (lf 13208364209916567371814) (lf 3457393)) (node (node (lf 120958896808076) (lf 6493947543058389352456) (lf 120958896808076) (lf 120958896808076)) (node (lf 1153027620231151800) (lf 129757942218856) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 139104127590573) (lf 1035935127954047016)) (node (node (lf 89464347826474012186542088) (lf 8707601870102859120652) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14698602707) (lf 16443547861) (lf 138548666662936))) (node (node (node (lf 1597603) (lf 954865385784950808) (lf 1597603) (lf 1597603)) (node (lf 106114751783081) (lf 103365099356196) (lf 106114751783081) (lf 106114751783081)) (lf 53332690051153) (lf 70927023743073)) (node (node (lf 3557007385) (lf 8265006135112823734324) (lf 3557007385) (lf 3557007385)) (node (lf 68723839311901) (lf 127554355527716) (lf 68723839311901) (lf 68723839311901)) (lf 57731273498665) (lf 3441023)) (node (node (lf 15235080355) (lf 8117306057544056471560) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575395639430) (lf 8560280150977884684358) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139654017663150) (lf 1144021519816441908)) (node (node (lf 128105521225897) (lf 8117459182130410602508) (lf 128105521225897) (lf 128105521225897)) (lf 118211594469526) (lf 8523849851) (lf 125355600674856))) (node (node (node (lf 10134610055) (lf 8486276978811053899804) (lf 10134610055) (lf 10134610055)) (node (lf 516135) (lf 1933420) (lf 516135) (lf 516135)) (lf 1153045214564942032) (lf 141304358969537)) (node (node (lf 10268885128) (lf 117661972889686) (lf 10268885128) (lf 10268885128)) (node (lf 139100905971885) (lf 108863462883376) (lf 139100905971885) (lf 139100905971885)) (lf 136904835899593) (lf 13087752250)) (node (node (lf 99517413531813) (lf 6051171644292049518604) (lf 99517413531813) (lf 99517413531813)) (lf 1925315) (lf 70926084186161) (lf 117661972848726)) (node (node (lf 59927477723173) (lf 96766553096206) (lf 59927477723173) (lf 59927477723173)) (lf 14832853147) (lf 70926889361469) (lf 11677859886))) (node (node (node (lf 900812294652502148) (lf 900825489865179176) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8120639529) (lf 140750105870396) (lf 8120639529) (lf 8120639529)) (lf 107598678076773038304280612) (lf 3424565)) (node (node (lf 4093878299) (lf 1144050653250650224) (lf 4093878299) (lf 4093878299)) (node (lf 12819325103) (lf 122059079008326) (lf 12819325103) (lf 12819325103)) (lf 16040943843) (lf 16912572540)) (node (node (lf 6912598055) (lf 1146892) (lf 6912598055) (lf 6912598055)) (lf 62128917192783) (lf 2056403) (lf 1117019164512288870)) (node (node (lf 1062952877965025420) (lf 96766553096206) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 139103053766813) (lf 139104664527069) (lf 15034024032)))) (node (node (node (node (lf 1204357) (lf 139654620758136) (lf 1204357) (lf 1204357)) (node (lf 62125695688749) (lf 8191345238716696985614) (lf 62125695688749) (lf 62125695688749)) (lf 140202833862871) (lf 1153061709118554334)) (node (node (lf 351306060709052422) (lf 7084360466799689891884) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 1548349) (lf 129757942218856) (lf 1548349) (lf 1548349)) (lf 131407277777095) (lf 3408249)) (node (node (lf 105014032031887) (lf 96766150443016) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630403) (lf 8707709976285125509168) (lf 1630403) (lf 1630403)) (lf 1135037413930598572) (lf 878300894926897196)) (node (node (lf 92919941079177) (lf 108861046964236) (lf 92919941079177) (lf 92919941079177)) (lf 134155184283858) (lf 2039929) (lf 14228357148))) (node (node (node (lf 11074117765) (lf 116561655562264) (lf 11074117765) (lf 11074117765)) (node (lf 105564995961000) (lf 122056797306916) (lf 105564995961000) (lf 105564995961000)) (lf 70925010329681) (lf 70926889590849)) (node (node (lf 3489890328) (lf 9298023806540972556346) (lf 3489890328) (lf 3489890328)) (node (lf 106115557187765) (lf 7305703376888051138596) (lf 106115557187765) (lf 106115557187765)) (lf 66528037642341) (lf 13087506460)) (node (node (lf 55528357437477) (lf 120955406614536) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107132035209) (lf 8707908146763358076998) (lf 128107132035209) (lf 128107132035209)) (lf 70926084202605) (lf 963877535526600768)) (node (node (lf 8560118009301034123428) (lf 9445624755439914237964) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8120885273) (lf 16980599019) (lf 139649252048936))) (node (node (node (lf 13356032135) (lf 1008892085954936860) (lf 13356032135) (lf 13356032135)) (node (lf 1515671) (lf 114361021104176) (lf 1515671) (lf 1515671)) (lf 7181492323) (lf 141304224555201)) (node (node (lf 32437673631771) (lf 1117010369560117334) (lf 32437673631771) (lf 32437673631771)) (node (lf 9298023808194401697948) (lf 127555160834096) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1117020816129425608) (lf 1638595)) (node (node (lf 125905424130181) (lf 7674485122781442850828) (lf 125905424130181) (lf 125905424130181)) (lf 128657491771530) (lf 62129454063665) (lf 117660831318102)) (node (node (lf 97318390243469) (lf 120955809267726) (lf 97318390243469) (lf 97318390243469)) (lf 14698569883) (lf 114852675792889672121417788) (lf 105565599039546))) (node (node (node (lf 1155211) (lf 1008916278968844328) (lf 1155211) (lf 1155211)) (node (lf 12416622745) (lf 129755660517446) (lf 12416622745) (lf 12416622745)) (lf 134706081112293) (lf 3359035)) (node (node (lf 51131384569883) (lf 6493884492663606050824) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325167) (lf 120960238452816) (lf 17114325167) (lf 17114325167)) (lf 68727060930667) (lf 1035935126880305176)) (node (node (lf 15503532199) (lf 114358605185036) (lf 15503532199) (lf 15503532199)) (lf 61579094270030) (lf 8389599349) (lf 138551552344176)) (node (node (lf 61026184060943) (lf 129751902421006) (lf 61026184060943) (lf 61026184060943)) (lf 139103053717661) (lf 9445872513900345131196) (lf 17047289982)))) (node (node (node (node (lf 1204359) (lf 900814493674995736) (lf 1204359) (lf 1204359)) (node (lf 35737416605737) (lf 9445804900524521013262) (lf 35737416605737) (lf 35737416605737)) (lf 122610245099679) (lf 1148555359906676926)) (node (node (lf 86871016292486) (lf 9298023798844391161900) (lf 86871016292486) (lf 86871016292486)) (node (lf 33539064504365) (lf 140753327095916) (lf 33539064504365) (lf 33539064504365)) (lf 131407143297191) (lf 3539321)) (node (node (lf 855771350710796430) (lf 120955406614536) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 56080865017927) (lf 8560226095687728234544) (lf 56080865017927) (lf 56080865017927)) (lf 62129856897071) (lf 107213927350316)) (node (node (lf 128104447402121) (lf 127552744914956) (lf 128104447402121) (lf 128104447402121)) (lf 16376365269) (lf 136905641238713) (lf 136350046027806))) (node (node (node (lf 4764803079) (lf 1035944472729141272) (lf 4764803079) (lf 4764803079)) (node (lf 103916265447589) (lf 140748495257636) (lf 103916265447589) (lf 103916265447589)) (lf 8657838161) (lf 70926621089889)) (node (node (lf 14429659287) (lf 116561118363712) (lf 14429659287) (lf 14429659287)) (node (lf 103916399599773) (lf 8707655926492527198244) (lf 103916399599773) (lf 103916399599773)) (lf 540493534982881380) (lf 13087604776)) (node (node (lf 450384154677518370) (lf 130851011411976) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 127556839325832) (lf 9445732879214366670928) (lf 127556839325832) (lf 127556839325832)) (lf 62129856913489) (lf 105562445316160)) (node (node (lf 1417261) (lf 8707863078881247084556) (lf 1417261) (lf 1417261)) (lf 8053850136) (lf 17114816731) (lf 105564659515436))) (node (node (node (lf 2684551177) (lf 1116978477548830748) (lf 2684551177) (lf 2684551177)) (node (lf 104465954029718) (lf 129754184122416) (lf 104465954029718) (lf 104465954029718)) (lf 15772475619) (lf 1157564759124213952)) (node (node (lf 120407194837147) (lf 138552693194864) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523358271) (lf 108864268189756) (lf 8523358271) (lf 8523358271)) (lf 1117020815994978472) (lf 15033983072)) (node (node (lf 6641602578041397330052) (lf 8707502790911056789516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5436465167) (lf 111225898279995991730552880) (lf 1117015862219309152)) (node (node (lf 130304007577741) (lf 130851414065166) (lf 130304007577741) (lf 130304007577741)) (lf 68176164135002) (lf 139105067180253) (lf 14228652096))) (node (node (node (lf 1879154698) (lf 963886879764824104) (lf 1879154698) (lf 1879154698)) (node (lf 16711688377) (lf 129756331606096) (lf 16711688377) (lf 16711688377)) (lf 1099008067021611234) (lf 3522881)) (node (node (lf 51131384569869) (lf 9445363544462503018504) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241712) (lf 140751448047696) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 68726792429613) (lf 878304192388087836)) (node (node (lf 15503581351) (lf 129751768203276) (lf 15503581351) (lf 15503581351)) (lf 15034097864) (lf 8389566517) (lf 1144050654123114616)) (node (node (lf 131404458762415) (lf 8191147080333092323342) (lf 131404458762415) (lf 131404458762415)) (lf 1135028616763703452) (lf 9445872510601273245884) (lf 15436775526)))) (node (node (node (node (lf 1335435) (lf 954862087250018328) (lf 1335435) (lf 1335435)) (node (lf 4132358929828213522472) (lf 129752707727386) (lf 4132358929828213522472) (lf 4132358929828213522472)) (lf 1144037465621446814) (lf 70927023841345)) (node (node (lf 221203) (lf 116561655742510) (lf 221203) (lf 221203)) (node (lf 35738221977645) (lf 108862657576996) (lf 35738221977645) (lf 35738221977645)) (lf 1071983720075411622) (lf 3473789)) (node (node (lf 999903581552427150) (lf 130851011411976) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 127007083520135) (lf 8707908134668730171440) (lf 127007083520135) (lf 127007083520135)) (lf 140203773485231) (lf 1026927929504596020)) (node (node (lf 101716168319113) (lf 8560081960708442816524) (lf 101716168319113) (lf 101716168319113)) (lf 118211661586583) (lf 140754200461496) (lf 105564391079976))) (node (node (node (lf 9597689991) (lf 1026904285441196056) (lf 9597689991) (lf 9597689991)) (node (lf 134153036562613) (lf 1704016) (lf 134153036562613) (lf 134153036562613)) (lf 141302345474257) (lf 141304359002361)) (node (node (lf 14429708439) (lf 9150593972437638709312) (lf 14429708439) (lf 14429708439)) (node (lf 139101174472885) (lf 8191246171619522560036) (lf 139101174472885) (lf 139101174472885)) (lf 128108608659625) (lf 13087653934)) (node (node (lf 125905424130211) (lf 8560280116893024223240) (lf 125905424130211) (lf 125905424130211)) (node (lf 647179) (lf 8707908159957497610334) (lf 647179) (lf 647179)) (lf 70926084186217) (lf 1135012668542779456)) (node (node (lf 33538393350157) (lf 9445777877827245113356) (lf 33538393350157) (lf 33538393350157)) (lf 6376087579) (lf 9372081034554964132026) (lf 138550008840236))) (node (node (node (lf 900803497552822404) (lf 900814494748737576) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8120639541) (lf 122058407919676) (lf 8120639541) (lf 8120639541)) (lf 1876069) (lf 3408169)) (node (node (lf 8043618171440365453450) (lf 9150621013826612281444) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575611) (lf 129754989428796) (lf 12953575611) (lf 12953575611)) (lf 8255283307) (lf 1138800)) (node (node (lf 8412526040113556504708) (lf 8117261023746805940236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7449862223) (lf 2056437) (lf 1117018065000661092)) (node (node (lf 130304812884109) (lf 7674584203072756809742) (lf 130304812884109) (lf 130304812884109)) (lf 68176164134940) (lf 141304224719069) (lf 136352327729216))) (node (node (node (lf 95118293049477) (lf 1008898683024703528) (lf 95118293049477) (lf 95118293049477)) (node (lf 9150449853405299277976) (lf 127558113624156) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1099008066820260004) (lf 3539301)) (node (node (lf 121508719730829) (lf 6936615357632695353352) (lf 121508719730829) (lf 121508719730829)) (node (lf 141300197728433) (lf 140752253354076) (lf 141300197728433) (lf 141300197728433)) (lf 558507933760782380) (lf 1135014318951071772)) (node (node (lf 57727649128485) (lf 6493992581253686394892) (lf 57727649128485) (lf 57727649128485)) (lf 49483795292178) (lf 16712114357) (lf 94568200896536)) (node (node (lf 855780697969049742) (lf 8560136005003482988558) (lf 855780697969049742) (lf 855780697969049742)) (lf 69825498701855) (lf 141304358985967) (lf 136354475212896))))) (node (node (node (node (node (lf 286739) (lf 16912449648) (lf 286739) (lf 286739)) (node (lf 1450033) (lf 8191291195521168441358) (lf 1450033) (lf 1450033)) (lf 123710025195735) (lf 140204578824415)) (node (node (lf 774704907278172292) (lf 9150620980841263448104) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 137451705696443) (lf 129757271130206) (lf 137451705696443) (lf 137451705696443)) (lf 13208364209366475784230) (lf 3482023)) (node (node (lf 1302559) (lf 8559982879317617229832) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151792) (lf 130857453863016) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 138554371817700) (lf 107213658914856)) (node (node (lf 89464347826477860678582280) (lf 9445471633052583362572) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14430134419) (lf 16443547829) (lf 92369446043676))) (node (node (node (lf 7158066364012550996100) (lf 837753101091291160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 864788446912544936) (lf 108862657576996) (lf 864788446912544936) (lf 864788446912544936)) (lf 70925010329693) (lf 70927023743041)) (node (node (lf 1879244818) (lf 9298023803242437673012) (lf 1879244818) (lf 1879244818)) (node (lf 68723570810925) (lf 129753378816036) (lf 68723570810925) (lf 68723570810925)) (lf 66528037642343) (lf 3473791)) (node (node (lf 124255955353763) (lf 96766150443016) (lf 124255955353763) (lf 124255955353763)) (node (lf 128107132035271) (lf 8707854103567829532742) (lf 128107132035271) (lf 128107132035271)) (lf 139654017630382) (lf 878307492936286266)) (node (node (lf 128104984289417) (lf 8191246158425383026700) (lf 128104984289417) (lf 128104984289417)) (lf 122060220711062) (lf 8389615675) (lf 11275206696))) (node (node (node (lf 11208351879) (lf 774704905331245084) (lf 11208351879) (lf 11208351879)) (node (lf 1396149973103722518) (lf 1949806) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 140752589668560) (lf 141304358772929)) (node (node (lf 12349284502) (lf 123159531028576) (lf 12349284502) (lf 12349284502)) (node (lf 139100905971869) (lf 114361021104176) (lf 139100905971869) (lf 139100905971869)) (lf 136904835899561) (lf 12886040640)) (node (node (lf 95119098552453) (lf 78074720927756) (lf 95119098552453) (lf 95119098552453)) (lf 1925339) (lf 62129722499121) (lf 14228676720)) (node (node (lf 59926403915789) (lf 103363622961166) (lf 59926403915789) (lf 59926403915789)) (lf 14967070931) (lf 68726792364093) (lf 102266661453876))) (node (node (node (lf 106507) (lf 8265006128515753967656) (lf 106507) (lf 106507)) (node (lf 8120639513) (lf 120959567364166) (lf 8120639513) (lf 8120639513)) (lf 130307766132963) (lf 3473717)) (node (node (lf 6241361947) (lf 1144052852273938544) (lf 6241361947) (lf 6241361947)) (node (lf 12819325087) (lf 129755660517446) (lf 12819325087) (lf 12819325087)) (lf 16846282987) (lf 16913031292)) (node (node (lf 11342766243) (lf 96766418878476) (lf 11342766243) (lf 11342766243)) (lf 61579094270030) (lf 1859795) (lf 1144040762276560998)) (node (node (lf 1062952877763625100) (lf 114358739402766) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 139103322218709) (lf 139104664527037) (lf 1638512)))) (node (node (node (node (lf 1335429) (lf 139654889193596) (lf 1335429) (lf 1335429)) (node (lf 35737416622121) (lf 8560280120191559106574) (lf 35737416622121) (lf 35737416622121)) (lf 123710025162911) (lf 1153061709118554302)) (node (node (lf 351306061715726346) (lf 9297969755648862617644) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 35738222026805) (lf 130857453863016) (lf 35738222026805) (lf 35738222026805)) (lf 131407277777063) (lf 3424633)) (node (node (lf 122606218076303) (lf 103363220307976) (lf 122606218076303) (lf 122606218076303)) (node (lf 1728707) (lf 8117459201921619902512) (lf 1728707) (lf 1728707)) (lf 138554371768492) (lf 878304193461829676)) (node (node (lf 128104447402149) (lf 114358605185036) (lf 128104447402149) (lf 128104447402149)) (lf 14765695186) (lf 8658034793) (lf 123155772080156))) (node (node (node (lf 90169349832837) (lf 963886878691082264) (lf 90169349832837) (lf 90169349832837)) (node (lf 105564995944616) (lf 127554355527716) (lf 105564995944616) (lf 105564995944616)) (lf 6510321745) (lf 70926889525345)) (node (node (lf 10268893331) (lf 116561655889984) (lf 10268893331) (lf 10268893331)) (node (lf 106115557187757) (lf 7674638258362913259556) (lf 106115557187757) (lf 106115557187757)) (lf 62129454227497) (lf 10604339230)) (node (node (lf 55528894308389) (lf 122054918258696) (lf 55528894308389) (lf 55528894308389)) (node (lf 127557309112518) (lf 9445804931310846591046) (lf 127557309112518) (lf 127557309112518)) (lf 62129856946257) (lf 1008911878976176192)) (node (node (lf 8560081976655523119240) (lf 8560226075896518934540) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8120967193) (lf 16980599003) (lf 95669054717996))) (node (node (node (lf 1122313) (lf 9298167905236374257692) (lf 1122313) (lf 1122313)) (node (lf 1564839) (lf 120958090969136) (lf 1564839) (lf 1564839)) (lf 15504023779) (lf 141303956119745)) (node (node (lf 3320549056651515281418) (lf 1117015867118256224) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 9298023808193998979228) (lf 129754184122416) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1117020816129425576) (lf 1736899)) (node (node (lf 99517413499013) (lf 8117206980551277395980) (lf 99517413499013) (lf 99517413499013)) (lf 5436465223) (lf 70926083956785) (lf 1026943873429831776)) (node (node (lf 130304007577765) (lf 122055320911886) (lf 130304007577765) (lf 130304007577765)) (lf 16846119067) (lf 114852675792886373586534460) (lf 12483166266))) (node (node (node (lf 1171595) (lf 109962437984296) (lf 1171595) (lf 1171595)) (node (lf 16711622837) (lf 130855172161606) (lf 16711622837) (lf 16711622837)) (lf 130307766132901) (lf 3375425)) (node (node (lf 4093878285) (lf 7674476113383164837896) (lf 4093878285) (lf 4093878285)) (node (lf 17114325151) (lf 122059750096976) (lf 17114325151) (lf 17114325151)) (lf 68727060930661) (lf 107212585173016)) (node (node (lf 11745419427) (lf 120955675049996) (lf 11745419427) (lf 11745419427)) (lf 61579094270030) (lf 8121131109) (lf 139651063988336)) (node (node (lf 97318524477583) (lf 130851414065166) (lf 97318524477583) (lf 97318524477583)) (lf 1135030266232520916) (lf 9445872513900345000124) (lf 14363033686)))) (node (node (node (node (lf 1335431) (lf 8412490000317058220056) (lf 1335431) (lf 1335431)) (node (lf 62125695672361) (lf 1261594) (lf 62125695672361) (lf 62125695672361)) (lf 1144037465621479638) (lf 2105473)) (node (node (lf 95667109314694) (lf 116561655726124) (lf 95667109314694) (lf 95667109314694)) (node (lf 68723570860085) (lf 140753461313646) (lf 68723570860085) (lf 68723570860085)) (lf 1071984270166999238) (lf 3375485)) (node (node (lf 999886538786652302) (lf 122054918258696) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 47284235067398) (lf 8560280138883256778800) (lf 47284235067398) (lf 47284235067398)) (lf 69826572574767) (lf 1135014320024813612)) (node (node (lf 101716705222821) (lf 129751768203276) (lf 101716705222821) (lf 101716705222821)) (lf 1761367) (lf 141303956185273) (lf 94569274638376))) (node (node (node (lf 4764852231) (lf 116558434009112) (lf 4764852231) (lf 4764852231)) (node (lf 134702859460773) (lf 1441840) (lf 134702859460773) (lf 134702859460773)) (lf 123710025212113) (lf 70926621089857)) (node (node (lf 10671546515) (lf 1135023667215827008) (lf 10671546515) (lf 10671546515)) (node (lf 139100906021021) (lf 7305757420083579682852) (lf 139100906021021) (lf 139100906021021)) (lf 504460889471877160) (lf 11543863340)) (node (node (lf 450388552992464930) (lf 140746616209416) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 127557309112456) (lf 9445732885811436437596) (lf 127557309112456) (lf 127557309112456)) (lf 62129856913457) (lf 107215269527616)) (node (node (lf 33538393350181) (lf 8781650055176219508748) (lf 33538393350181) (lf 33538393350181)) (lf 1794139) (lf 17114816699) (lf 125355869110316))) (node (node (node (lf 110512261111941) (lf 1144000075715706908) (lf 110512261111941) (lf 110512261111941)) (node (lf 1515577) (lf 130853695766576) (lf 1515577) (lf 1515577)) (lf 15504007331) (lf 1157564758855778496)) (node (node (lf 102814874558611) (lf 139652204839024) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341883) (lf 114361826410556) (lf 8523341883) (lf 8523341883)) (lf 1925227) (lf 15301959780)) (node (node (lf 8412526040113757855906) (lf 8781289767206029213708) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 6375989319) (lf 111225898279994892218925104) (lf 1135030264486920288)) (node (node (lf 103915460010125) (lf 140747018862606) (lf 103915460010125) (lf 103915460010125)) (lf 52782799994908) (lf 139105067180221) (lf 123158187999296))) (node (node (node (lf 2952896522) (lf 1008922876038610984) (lf 2952896522) (lf 2952896522)) (node (lf 12416524441) (lf 130855843250256) (lf 12416524441) (lf 12416524441)) (lf 9003074085041039229092) (lf 3547567)) (node (node (lf 103914386186381) (lf 5682236760618164142088) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806492703664705601592) (lf 127558113624156) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 504463088763568172) (lf 116558702665756)) (node (node (lf 15503515783) (lf 130851279847436) (lf 15503515783) (lf 15503515783)) (lf 1712328) (lf 16980582645) (lf 1144052853146370172)) (node (node (lf 131403519221903) (lf 8560081961807954444302) (lf 131403519221903) (lf 131403519221903)) (lf 1135030266232471708) (lf 2089087) (lf 1736816)))) (node (node (node (node (lf 1597579) (lf 8412526029114077249560) (lf 1597579) (lf 1597579)) (node (lf 504438345926279208) (lf 114359544709146) (lf 504438345926279208) (lf 504438345926279208)) (lf 1144036915530088606) (lf 70927023808625)) (node (node (lf 14161207443) (lf 109962840637486) (lf 14161207443) (lf 14161207443)) (node (lf 35738221977629) (lf 114360215797796) (lf 35738221977629) (lf 35738221977629)) (lf 1908841) (lf 3539325)) (node (node (lf 2617548835) (lf 140746616209416) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575462789314) (lf 8781695110963702595632) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 140203773452463) (lf 1035935128759353396)) (node (node (lf 128105521160357) (lf 8707655913298387664908) (lf 128105521160357) (lf 128105521160357)) (lf 122609976533143) (lf 136905574121656) (lf 13423149096))) (node (node (node (lf 10134560903) (lf 9150620972045170425880) (lf 10134560903) (lf 10134560903)) (node (lf 134152768102564) (lf 1802332) (lf 134152768102564) (lf 134152768102564)) (lf 1153045214564942032) (lf 141304359002337)) (node (node (lf 7895918115861830975622) (lf 1116998268758130752) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115557073053) (lf 9445624768634053771300) (lf 106115557073053) (lf 106115557073053)) (lf 136904835915977) (lf 12080734260)) (node (node (lf 99517413499043) (lf 8707863076682223829000) (lf 99517413499043) (lf 99517413499043)) (node (lf 876635) (lf 8781713156148537688168) (lf 876635) (lf 876635)) (lf 62129722695761) (lf 1135014321366990912)) (node (node (lf 59927477755949) (lf 9445804899425009385484) (lf 59927477755949) (lf 59927477755949)) (lf 14967087323) (lf 2072701) (lf 139649520484396))) (node (node (node (lf 900812293645844612) (lf 900815594260381736) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362543145) (lf 127555966140476) (lf 4362543145) (lf 4362543145)) (lf 7315726437) (lf 3424553)) (node (node (lf 8043618172539877081226) (lf 1117018059967430756) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575599) (lf 140750105870396) (lf 12953575599) (lf 12953575599)) (lf 16040960235) (lf 1597552)) (node (node (lf 8412526040113757855876) (lf 8191048000041778364428) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6375989263) (lf 2007267) (lf 1135032463510175844)) (node (node (lf 846773498580074636) (lf 8707601871202370748430) (lf 846773498580074636) (lf 846773498580074636)) (lf 123709890978005) (lf 141304224653533) (lf 138551351017536))) (node (node (node (lf 774704907278172292) (lf 8486529186987256873000) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1414197357364871227) (lf 129757136912476) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 1099008067021611172) (lf 3408231)) (node (node (lf 103364630364300) (lf 7674485120582419595272) (lf 103364630364300) (lf 103364630364300)) (node (lf 141300197695665) (lf 127558247841886) (lf 141300197695665) (lf 141300197695665)) (lf 139104127639781) (lf 878296496611885096)) (node (node (lf 57727112224777) (lf 7305649320498383061004) (lf 57727112224777) (lf 57727112224777)) (lf 14430150867) (lf 16980549861) (lf 14228324376)) (node (node (lf 1071961176731410598) (lf 8781496933888400261134) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 4649011904371877396558) (lf 141304358985919) (lf 139653010145376))))))
set_option maxRecDepth 524288 in
private def p19696 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37a192c30d06490c7e186831e813701bc04d4b43861a2d0a411c2631045036e03880da87170c3c1c5408580da021203fc06d00fd0c86186832088b70c4422d409580de0252040c06d010111e626384788cd70f0c3354bd38b1e20125e8c1ef04a92eee0fb852295cf071c03b4a03807e280a03ac06700e9280e0208254896b120c25a406581860142031c06300120192500c43d06f1057e0cf825482af057c0078156812f01bc02381f9012d19de08582548cd70f042b441a98352095203cc0791479091e12386770cd501e603c834f0a8e2b9a4acc4d509a6113c24e45c58b26196203cca0106b617144e385c5140201e41ab8a5c80f301e407085c51406081c4ac80e114ca2f1c3484a6580de0f2c0878bba8d2325a452d80eb143101e62e28a0106ae2b6450180790b8a1a445324a9b829206ba532c33d14c229940da81bb05fe2a6a532c33b14c9262e187834c80f317144c585c500f22b72532c4f914ca170452d4bcf877e0fc25ddc0db002a02525dac5b50c212eb612481fe940f06f403b45c58b8a28041ab8a4092b301b45dd48c1918203d40768958918325bc0748a1a8b8b1a44501833d0be2081c18385c5152a29fc1798a068b8b0cf42f88207060e06fc5d68a9514fe0bcc2e288c0975b0cec5d647d78fc21f5c31087dc822b0bac08a4bad89f2170c2e38a8280f3070403c4691978e280a340c6910d012e6e1bf856894ef06045ac4a0394020d3c5018ad69417171c5d64a039402280c53b4a078b8a1f7a501ca03140206fc1a7833b09f2171c5764a039402280c5058439140d280e5008a03140f281c53bc34f15e5281e19d81bf09f20d3c2e18af4940728041a78af3067606fc27c8a0106b20d6c1ab834f0b7e281c2df8a011406282e1ab834f15dd280e1ac834f140629da503ca0714160efc5cd4b9981621dda501cbb702222e62500cad5176a280c5008bb5179e29b421e85c314e12f3e1bc8a00979702f41d24bc7886e0de2575c16903fd28160c0805581860152500cae1176a2804501ca6d0b8e299a500cbc706a60d545da85bf077e2bac5008a030b862812575c353176a16fc5758111179629bc5cc8a70979b2f341a64b99877e10e430083ef1732105a5e6c4e709ca15a2575cbb515d62f2e2e18ae695d72bac1a98a6e97930274053409980de02625e3c35115c92bae5db8aea940b281421c8b9b976e18041f78b9b082d2f16305841a978718042924bc18b620a1a5dfc3110ad12ef6139830097770204042802d03c10cf621d837880f30cf403c4bb9807a2dea5dacbb5067613e45734bb7877e180421c841a976b2b540df8ae6975f01b45d74bb380de2eba5d8c43506e12ebe01e8094975b06fc27c4bab8b2a15a25d4c1c100ed2cde2178a7a966b0da4599c33907ad10ae2158b31966210a42178b36966310ac5998423166910ae215843508622cc2043c01b001a021a3bbc05f00ba09dc0634771868e10623aac0b907451d0617487548a2f169430d85170bf51cf63b887770e7a18643a047778c4618b43bb4b8d971a1b825d3c2e705090c0e1718302971f07f40ba85208d432e3c3504b9780e201bc5cb4115817a04525d2c0b1018d2e8e126824902291a8e35186a097430ef408480ce973f09441844b9d89962dfa5cdc0bd17330dfc1d24b9785d607f412981148ceb19d433b869e8ccb1a44332466d8d4619b235dc07100de01b44b889590212250a105c20b0d752e560b6849a9727119c2b44751898e166a39cc2e106111cd617685228cd319a43a887690c721cd2334c7390cd218d439746698c6e18e43a8465b8cb619a25c8c2bd04d208f62c1823c971f1a8c3454b8d8dca18b436346618d0e1982347c6910d1d2e2e2bf85ee9713198434386928237198c3464117822e094408d4b878cb619d2567c57d04de166a4c4c44f0935198e34d86628eab16dc308465f8d22197a342c6870d0908fe2c3823e8e731ce431d87548eeb2b3c0e389888ee31dc43ba861d0e7109fe2d3827e840716ac30742018402093c1014179824205e2472c003046202a2471c37f072117d61e280da8be317d42ae85f088ff16c414444798af220e2185c17108ae1262064c4790abe11fa062c0c9049a0312183c30b04920c1a45fc8bf11c618744724b858b0a11d25c1c64705c6184217fc02d16e10be617f82f904a9020e03681db005a020a5c0c2750b410c8e186832296ff09e42d0439588be14f446f438f871e15841ca4b7d8aba15941c641b3839a020a0d7c1af049606ca41cc2790b3d20c6418883890f709ec2d0487784f6167a43ac87b10ee0ea443a4831906220be1d4882e96f701bc04b4b798af216625bbc1b900ed2dd60378095012e017c02e80bd05d609dc5a54b738a822db25b8c06d01052dbe07083f496db117c27b4b6b82fe014a5b4c025003a2d9e26f834c96cb0f1c2b44b638bca15a25b0c4df0a112d7e0f6808c96bb0f2c1a6407780ce01da5adc17b16b300d40294b578aee1672046c06901192d560be846102692d4e0d3805e96a3066402f4b4f806e02325a6c2ef0b56104431f8610969705b412a414d827a05340134b4984e6031a470c51f111305d424e4887911223842578886911312842528888968f05b424c4b458942112c2324193834a064c12a4b4380960c92242c44b0909051e09d8147004d208e12c82611045) (ReplayFast.packedGroup 6 0x9a181c2750c8a0c0a695c015012934a61c787f09a4f2e7443d805a9a4b0afc1834c6b877231aa691c02b046a06740aa4d1981fa3462690c42f06d917a62f485689a3b0efc68e4417878e105a68fc235033e055268ec437083534660168d189a3700b40eb8b709a33075c03f4d178ba615a268ac26d0471344e09380269a23010c02f4d0f83ee2ee2686c345004d342e0fb8c9e9a1300dc5f54d07889e125a682c26b0471340e239846b0ad134060248493064533fe2a6837097430d6c5d04cfd86a60daa67dc4df191e2ed41a64cf988de076c5b04c25806e30940464cf782b2055c0918cf5846e15a2679c1dd010933c601e8b9997322eca677cb99175d10d621a8368974300dc5d0808b072e32d2676c03316d50dd621b837499d7038403a4ce9817a0e8a673c55f07253396237850e816b017419080b50eed338e050838a99c317842874c7785f6065c1174c33877e10e463b404b809630ca66fc0b1083133762a4837086df10d41b74cdb85c20464126830499b300cc0324cd7861a0d3266ac0490641334e139830499a302d41d24ccf8cf21a3261bc009186d33361a98ccb8a760daa664c2910f91331e1ad8ba0998b03bc582c1c300f52b6e20882ef0c25225607e807e91270e8c4184891839e324a447cb0503922b6a446c3511951177655c899e8b8b17742e2488b91162254447828f1125222e4458891052e2232445c2930542222a661c0b3015e009a5efc35517bd2f5e1af8bd68cd7119c3354b0d89260c92555c1c9038e2aaa55ccab9161a070c55a4ab9837a06e455c4cc1836e261265fc0b7004d260e4c184631371024601b835b0121206e214835106dd206640d881909de205a630c57118c11a7e32d869e997b1a3c34146978cda1a5a467c03300a523360258322919703bc03a483190621a1c1d5c8cd0756233a343c687075a232a65dc4bb131132e62a3836c996f043c5d94cb5820e1062659c037063132c617581fe995f00a46294cad81fa07440424cab8b8e0f6a067c3bb019d32a62148368994f10bc1b44ca58c261834124855d0b3920e62658838994705d424c45af804e05bc12a45ad8b5a16bc1a64ca18656010c5ea4c9f80922dea64ec5a50bf5326e5b68c9986760daa64bc5470d3532561aa836a9927137c2854c918b561842647c3bf069932361a9853506d5322e177861499130e2c61441b3805a06ca3b8c771082e0bbc3074c8789be141a330c6610ccd32161a385088cbb2d1433c865c97f310e45fc4c83878a0372640c0eb18ff0eec1eb4c298a1e14242d68c2898fb038c03a4c7b8ace13a263cc35506d131de2ef83ee983f137c0fb8097183e142263ac43907e52f361868bcc98e709b40634c6989be149209ac58718d1001609a800500a531c65e8811182220252637c44f0ad131b601b835b011531ae1cc840098d3054411d4c67975e0bac5dc4c6582262eba5e0c0dd1782036a417c043105d318e0148c5898c309742c84c5f84a607fa621cc430be9316e62d80a698bb0fcc1f885810b5a15a262dc00300a1316607c808098af043c5d74c558d121722629c1d516e1314601a8bea97332e6402e4c4f82e2115c093482f864220bc19141a9817a0e9a0cac19503510ef61de835d06812f4604a8bd116f531360fc81fb04a9312e01e8be698930444089825497a30bac5e84c47805600f45a84c45870e0e92621c10d18830d3406e85b9050d30fe1cd838a987b050c0134c3b8492046261cc045008e095233bc10d0ced30de00b815a986b0c345b34c33809a09523bcc0c50ef12d7626f807116b92f061738bc096b305fc5ac4c3180520202617c1db005a01fa616c1d5010930762be8c1c97f700ac5fd435987320d6424183149857138c614c4e10ad1309e2c382408d3302740718698984b0c640f584810a450c5e1cc831696c70d341f984e316c5308e335856909c60d32234c06f09be11bc2344c218ace0e8a5f5c35917d5307e4c4852297c3137c5f04c0d86be303260ec26f0b39306e0d7879e983300840ac446988d2305260bc3cd0ad13056283898b8bca1754335898b0ad1304e1728bc09823137c0e78508981f03c403a4c0d8212022a605c5db0ad130262ef85068b6f120418c42e985d216dc30a4b9388da2e4a603c44f0931301631e85ee98070dfc1d14c0180522dc25afc36116bd2ffe0c0805297eb0ee45fa4bfd805a073403f4bfb8342016a1c1c38301452fe63008416819f027407380ce817702dc05d80268b830a1c5e085650aba0e441fa45458b82151427e4bf78ace11f25fac42307ad2fce501805a96bf00cc5af4bf18c2a194a234c12308d12fbe090802697db0eec1a04beb89060c625f3c02b17cd2fa6019805097cf066402d4be583ee2dea5f1c39917412f86246852288d311a4244845a97bf00cc0464bdd8092026a5edc5b705d20a1a5ecc1ed0a2d2f5e08486990006022a5eac48d064506460c881a304a92e8601b831696eb012404a467f8cfe1a242e5482f807a2dd234dc34f06d51a660358ba0836701b40d94687875e20ba067c06b019d023e034808e812301a4048408b80d2022a03dc06700f519ee343867a8d131a6c34c46798d3619e22adc6890ab52d3e038806f022d145e1ad8069169d0b6616c85168eab0e1c3aa475184f21d422fac0710be9036603880d881bb01c406e40df80e2)) (q (ReplayFast.packedGroup 6 0x32661a98ca6992f0eec07383d698eb09d4267474587321d1262fc7550649316e16f81fe80f301e451e4a7985e629e227cc4bb0649047e0bd800480f3047c03c8964892b2234528407980f228da238c03500c90dc62dc828886771254192407980f229140eb8a2080f3291448580790676151c1b8842f147d0cee2a3837108420dac1a8833b199a34642388a8914c60efc0df84f90b7e2eb41f944719a32151c1b8842106d60d4419d802d18b6290c51c8a41037e2ec427c8a4908e216fc1fb8bad81c22eb262dc54719362f360df8a3880f3151c64b836b06e201e468c842f14cd11c6024848d064a0dfc03783bf1a5618041cf8bcd0a4e057c23885930b1237425fdc0c307652eb60618c5a96ab10bc1b8467f884a245a32bc3bf18e9100630385bc843b165426741d78a8e326208fca3d023e08742008a3703ae2ebc083867f0182373c08786568cff2d545d781070cfe00a401e805b00ba132c5d6844116aa2ebc0838dcf071e042c1d38830975b315c6e741d7805200f45fd81d717722eb40638bc984a2317a0ebc03d00522fec06081d70caf290451d84291791075e33f8baf007a00a45fd80b1018e315c0d08baf020e2ee401e802917f601bc136827b04e62dc42a381b503ae33fc1df8dd108ba195c51c8a490b8613f26e8c15b004a0d3428d84ce97f701745fd832e9b9f2d5467f4dcd85c20afc1804dc78ace11d2517c46308be28ba67fca3f019f033c50b46578c0210e432b4bad84962eb2677c2a10235121e2318dce8803087408f803d0cfe29b41a78487150e10a41cc8bc901822fec5aa8a7f077210040838bae97930e641d94487805200f462b8c65022228740ca805b0182121a5aac02918622dc407e81e08cff0cbc67744dd849e046210ec975043a259a26dc0b104a9087664b821c8973151c1b5421d92d6047e1898dc71ba200a45dc882f0656047c52a8313177200a4417832b023e28c4546817d08c2153425c881b150e315c50e821d075e121e61880e11791087667f8a8c823f047c51b4139836a2dc208fc1eb0a8e290c22f8a21037637340be84f716aa0cec26d84dd09b2047c27e821d027212e41b384870c5a0a842b8842f0cfd37464cb89671b8e151c4b18c9988c606ec64c84f69b9f136427b4dcd82fa12da6e3c9651b8e28da6e5c53f1035371e6e38a449b93153440d4dc79b8a315c5d78107061a33bc195802b00de290c50b80cf147e0efc5b8834d036a135c5b94dc58a8e206c5204dc385ca07fa010c02102a934ae08981fb17b9123e0878d2b01bd057e0c7815e82f3123c0bc4cb196ea32c464f4dc181f60fda677c03d005233ba6dfc0f702312eee26f8bba987b00f40248334943707cc04c82e1045503c607180f11435054e0a98c3c9b7b055c5c8822e9833003460c4dbb91120c9c24c43bd9482291c1de8a169b7303740508c2a9b6f070c54f4111808a04426dac10f0136005406f4db3861a0ccc3664db1868e142a6d7c04717a136b60f980989b5701241924da981e203bc52d4da794c603d4540436f86a614e41b74da581de01ea6d1c1d31b3317ac2874b4b86a60d3c53741a38bd636646be4191884a10cc5454057993e07cc5ba803d0346064402b8323064202f45a541918346069c64f81f303de2dd41868d0f007a20bc6c58325061606426d0c32f00bd2f0e26f8bc29b3f065c6c84d9d807a31c26cdc10f0129305e1e78c169b330d1c1f94d97868e14326cac3370645364e008802502a9364611a81569b1f15742b1847a9b1b04041644d8b817a09526c4c2cb01a60b3a6c3c5e119213616264822e977712345dd4d83845208ac65fc2710361064601e806f0322015c65f4d8185f608ba5f6c5f9101101ae0358bec9a8b15cc6a242f78c5a0bda5a9c32d16a5046e12e811a9aff153464a400b96f2002a6a0c62b1a812f8e1ad8be295570704555468781821a1a0b2c4a102c932ce1ad8cb28ea315e43a84d7d8bd6074c285480f901a1f84316880e96a3010c1948b509af706d403b4d79864e0dda6bbc32d06ed10d61aa8434840b0b7c1024d758bd6359a6b9c3b9080135c619483768e6b1cd42904d6f889e12f45a34d6d88420da26b5c53f06d535a6014807e9acf0f1407d83f49acb07745b84d6389be148a5a8c02b16a135862af8579093a13426afc483096d35761aa8ca6816b00a4021832901691e361c7878c9ab70f841a64d59832608ba6abc351084a0da25dfc30f177d355662f81189aa703143bf4c4381f20f140368081001a00446214d5186720da26a7c3531a9b14bc1b54d4b87720d5c1a04d498a46149c17784e71a8f10443084d3f806a0c5a046c08d00a608441b5408b86be022a5f7c4d90a5613da3e1c1ed04021f0a08dcd3f0236318250cc30d009a2fba18bc357062d147628e834c918328640848a5c8b97169c2e546918ae6169c27785c8890b2304348416582ca14542424d45854613d42e44b8f84ca1642336c34b00de2e3c100427f8cda09fa6a1c63715a535062b684b30b210bde131856d0526169c17b86750b9134fe2b882328c97192c13a8b569a7b0bb43094d3b85ca0a2a005c01d001630745bf815a9a7316244714d37864e2f52137c57d04dd34d617083049a6715341b5426f84de167a11dc26f0afa08ea612c35b184934c60e7850a9a5f17842854d2d8bd6142a369c6d50da6) (ReplayFast.packedGroup 6 0x4bc42541398e1a04bc38940ad83a6360202bc057015a28845d781cd0ff902b60568df7177102b602b802908f200f409c8c0118622ee45d98d77036a08840e880e103e6016c1bc80c1016213546218c57015a376457b8bf515fd13560818437023104e602b802909aa238c6a78af102723762471c479148913564718a3d00ae069c014803d00b6121c0da84d5175d238e02b8029007a069c02d80c108f202045b880e103a202b6056823115b921ee04e8c9a8a1b11846af42b18562041406d405780ae259223cc057195e25921f2c50b0a1e138423d405780ae1f9a033c2cf1b12040202bcbb30a1a019c02b8d771a1e2ee41bc8bb3020e07cc03b8dd707ca32dc67f43e588860bf41158beb0bc211e46c78bf080cf0f940da8bb300ce1ff6625819909a9019e1f280571aee02bc52281b51bae17ac6d18d7d1b62138423d858500cd0f963f38bb307ca14366258199039e13560588b49045d0f9602b8d7707ca074c2f58da31afa36c4270847b0b0a376a1f2c8e300f50d9e2a48366877b0dbc56f41c987ca143202bc0570fcd019e5b7807480af015c03b81b517721ff462581f303de1354033832f16ea02c463b825480cf06d40cc87fd189607bc1978b750162072202bc4d500ae01dc6eb81b5045e0bec6ce80771bae343c51e822b088e019c43d8d2880cf375c0338d7d1b82135c1de405780ae37aa115c1d30455376e6ed83f49bd7069c19744d589aa2ee451e8def148537062f58dc089ab02bc6ff81ef148a069c01e805f0022018c687806f012a02c426a80c719aa37aa6ffc1a71bfe018a2f4c40f074517662ec85e88563037c06d82b1056a08ba701c5ed1c03157c2744a5d94ba2b5a26ac0b1018e09cc13d822f09aa14041a68385082a0e8a6ffc03d013608b46fec0b116912fce5f989cc9be70e3c3f94de98a922b7a6f1c1970316095265aca43011f32d46bb808f0347303c51f408f9386023c03b81a3147936de6db8ad69baf28e40e18a20834706d40d18c791bae10842ef85e2869f0d3c1b44ddd981e27326dec5af02e609526cfc0c3105932d64e18a6199b2242a50ec8cb15ad238e0778a388ffb066c2378dbd19c9068e67581a28c5303d403a45e39b6210d667583f2811f367c6bb8077015e29d40578c0f086a023c53f4435815e232c530408f9b3e01d40d38629036a02bc0718a1d078a0d54654843506d22a1c54a84210ffa178c17e81eb0b8a023c4718cb49baf01d421a8ddc9b3f02bc48d8cd90c51334e66b83349913143c2848b61045e08a4270864b1112133a466c4371199297656f842d14b9311e0e9850f0bce30a25f9c0f5138d2fae0e98ce097ab0d1c1fa4bcf886e2f3a5c2c175099d280e6428c88834731e421081a291a70cac190487b947e10cc52447e7815e29123b4c5eb0a1918a605789ec8a8709ec06341c9845208bc16f82f919a502be0578077039228e228bcc1d0b3a15e40ad445385c614920f8c1f11bc50e562c78394815f02bc03b422b85fa08ba057c22b09d606d40578dfb188e312c28b8bb917660cb42294517845602bc27581b51bf6145c623832f18962dd464f8453816207cc0638d23046a0bec6cf845308ea15742bf8d8905160b2a28bc22b036a02bc6fd85171a1e28f4523836f1491145e17e8de8815f06d411585170a8618a4275849f16a206640158a3b138600dc5f58a4718ee08a411781f103ea0bf412a8a0317e62924057853d0b1e21ec3b4839511a6375c5c245438a2e28f46ef89c28a2f06d411585170a86290c0cc802b065a2d4c63b8063007e031a2a1c22b038e145c55281b509d60cb40d3822f05f60bf42a187e709e61faa2a1cb5717a9145e3148a43045606640da89c3147a32542a1852f1492291c3fe8ca103d6145c51d4de383ea095265fc04505c237ca554cc0f122908ae115890a9003064c114422b9bc637c41158077036a07244008df716f6011c0228a3918ee286c12a4801839206d40338c511002327c51d480189b214440f78a3914762dd463b867718920ef2115cde31be2117c24f84eb019201dc0da88010a562aa45bd822b0452011c65f4aa983ee2aa26fdc1c7144137e65ab859d0af60fd26fbc1f7148d37d617d822c9be7374c0ad4de380ee07240da86291be2290c0cd8a1b045208bc0fb81ef1472291c63b82fd04aa2924088852d1bc629026f8ccd9138537be0fb8c8d148d17d607d85f482f3011c0bc47fd85fa089a314cae7144117de2fb87d70c4618a43fe4ded87a20d326f5c27b12b137a60cd822e9bcf0cd41bb4aa9838e2aa26f2c42707720f525f6c52d17d90d9e216836686bf118c27b434186be0d026f1c5f90c2620226f0c04b073e0c926efc53f192937760778ade919b0efc5d045438a863252293c46309f913b627683d489a7123426988cd0a4e064a688c32b1a2136966d28ad697ab37742bf84d48c07303c57644d3891a2f5426988cd009a165c12a852783ea180c2934ddd89aa134c227847c9bb7038403d4dc1878a03ec1f94373887a0dca03cc079146d178e2f18dc09b6b0f2c6da407980f22ea45224dd989b214ac5b64cab877232aa6ebc3110246009a350c6a10bf537561a985189ba709a412a4dd18a7e2db2553c1b9154d373e02483231a57327c0ba8cb0941714c426c8a0a8a3f147c267451989b21462243c52f090d326e11880e50155))) (q (q (ReplayFast.packedGroup 6 0x3ec64144838382120c52244b587360c92258c3c70699120e6cc81b9036a288471a846f148638cc51e8483140a242a241c46f148e081c015848319e21f0c4e144839486291c29b845d065228ec6838483096a12dc2c684b09c6b06f451c81b509be34b40d14e338a9a323434d8a4714760c341b58c9506a2270c520806f1bae068a6ccc1bd036a068c6cc8a38985f08040ff803d1c0d10d621c8434975b2eb46174d119c0e046266ec03317fd0a961dc8bf5054a0f52661c02b0342344265fccc3018d2bfe26f8d7c8b6f0de41bb81f7193e16da31ec43319b917b619b8cd486db073c57f417983ee05e40cd8be5013208b40048017197d0d0629f836c84532dec02282291436378a034c0690681080e17685ab1922080c2f78dd70bd9166e31e8c9089b709d42cd42eb85d6136a68ac575054208ca5d3c2b91a29034e0698ba68ccf19ec3334e31834e3442717c0fd19e538b61aa835312ad38ae1f3838c9c5307142434e2781e60f5a644c481191136560248d949c4b07fc04c47fb8bf20e643fd4e2389b22dca3e9c1d715491f2e3e5828f0fa538862098bb4896312c425982170f7512c625888049c3f0c441a28bd49bf716f45df43e587ca0322071c0e3142d343619680c88f5b18643d64bd58a1611f2553cbd51a5926ce1718645061103c6078896491db16d45b24121805604823bac775037625ea46fcdfb14890d2e1a58d0c912b00a444a48dd954e1dd2090c18d0241221e476899d02fe25f2440c0e701c626ca42ccd970835214636f86bd04221ad2427c4c504dd10a62148b36908702540fe463585c2046219dc04d0675056602b885512a5048609081588c5f210c48846218c4218d4317861b10a118d642c8635109d200e50c8498896312ac40144af88ba12bc25884ad0e0d12be384876b095e1d7243fc87f110e237c44088dc82d7011c04a416782d6059a70ec02d0101386e273834c9c33104c2904e178e6a32422dbc4df012e07dc67f8cbb013214945a6850686b700dc1ad85b69bf316645bc85770a0d331e26f80f9078a07540438bc10a150fee1aa8c6d198e0fec1b4416782ce009a63bc3e7071d15be2b784ad0b2116ce2d9860c886b0efc2ef843496cf01bc5b34c5596ea025402283a6956309d46fc45718ae2318462a868c924b24f45588c77124924f670b8b1702f624f270bc17d02fe24e26f6cd3f14cd236e1868334918312bc70b45678ace158c1e84885945e23045464459804a049c2b3856308b237b2441c0b108220462434c4a9094221a2440c4a9110521fe43f88db1102128c44248db896212ac46d45cf8b9e164243fc4b3094e12b443f4a31997a1642460c45f08c228c2353c8c1138d13062608b948bf7144c2fd85550d0a1a9a70bc12f1549382e127824903551a5e1a38c2481cb027407280a68d2307ec04d46758d021a0a2e7ccbd0aa91736318829305ea19d434842818b4e172434b82808ab317342ac85ce980f09ac12a48a38976301a450c2a7053222823bac77515310a4614882a3053a228a6ddc17b18ef060455245cb852e172a0c7c1b91c1505e60c781788397072c63b468782ea36ea17bc2d105ed0eae34383aa824711ac0914d41839e3392622c2651a8122d605e88b4817302e46224c4180e2310262ec34718b934f62d9834c95b72b6c69e80989ae70d5c6b94ce7885e0f5a2dbc5b70a4132a61aa8ca8991314bc6ea4c1f88762b62582c0831ac52ae67028ade9557119c64441238246124c704480197ca01140fb8a1b100123665f28049183d235e39a81fc91ab123461a88b98a421cd45da48b78ace339a45ac40f1805187630e88b5117218c446c48b58c36189c45b461d91aa22d430e88d6954f070455347b78f721ef427787b691cf03d4582418584b60612461caab157122fe00b800f00bd203e70381fe8fbf203c46188bf11ce1f7a461c61f0c4e186c46148e78c6e188c31688e69307260c22f84611309385628d817516dd35ce1cc84231ae532ae0798caa9c27092c5b74e1181ee2992707cd9b021e123c0238dc3013131be1e383c9068e180464985090a42176c6374e0d83ba33be2f08c9290af102c1bc445782e2115c24d485580ae32d2426c2750af2193c2ce46618c5a33ba0c2c2330cc20612310c85710aa18844264e0b83862b0a059c0b1016602523f8c42b0fe11f7e30c87de8fff17dc3ff4e0989c2116a1c1c0b701a20e0a703cb7b05d60252204c409069938162ef8c92811700cc0454dff8af616726fbc7a70f3a084c3cc4def85c60b742de4deb80920c8a6edc1cf033611bc0ab4dd789be323a6cec3990da136060d6805a9ac7015c03c46c38d861afc14786c699d733ac1664d5f805235923e4c7c90f9a0a5c3ef4d138186239647280649a1f05fc3bd4cff83ee358a247c3cb091d172e2ba85ca80ff077403f4c29985217942874c9b80920c340378cd506461d542488d12991311b4611418b8092062c0cb8c49012931ee32c86550b2e181412a4c4b874630862b28c7a96df115424c4b498b0e15a2335c46d0cd52bfe0cd846f19112bc607c8c59078a00342e0c0db01ba0b9c2e048e385f208ba429cb91044d212e1e5810f0831210e238877e8ffb177c287477f80ae242a386c3cb021e036a274c38f0efd13560748b0488ef0c2c0938c210649114622884e90aba11da23cc8531086) (ReplayFast.packedGroup 6 0xfd430b86e70db61b8c36c86c90d7215b413184f508961644667846484770d1418887090af205242858474844b089438b87130e29089639684f309e21d7a09cc1390dce08ec0d382251c35091624f86df0262185c188830d0db21334277849d0a22154a112c49f02621b7c30b820706c60ddc26484cb09861b6437186db09de15542ab86bd0d06089434786c904c615ba11dc30d0476379c6d9423b861a0c4409c8b950db61b7c0cc823b094e128437187090db108ee02b813903320c341888b950dce1b7c1a280110476088435c8b710a1613cc65a89b884771b6c36f834500221af42918515196a26ec62980c9167e060e27786d88273081c35a86e70272058637186df061a3114259868b0d460584387804f1c360ddc0c1833482c304c430b8311061a09140b081630e4a1af436d86e91112144464e4183988a1a545c386930d0a12cc2b682650262185c1b1837906ee173c2ab843b0a2213bc36c84bb1cc6191c17486c90e161b1209cc1310c2e081c0c1849f0dbe04b470d836306f20ddc3278643097e1b2437485fb0db504b624f86b500220064027805f098a12fc36c86db0ae613bc09c812d025e1ae436082b3025208ea159c2b905661b24362825f05a2173209cc65d0271060e0088019061a060c13786c10d6a00940088019061a1b7c1bb833500b621dc2bc86d902b62302392c311061a05840b186bd11c21b6a23ec3110ad615cc2b6847d0eb91c3e132870e8e330a8414987188e1f061c5c48c448e17097c16882931c8117ee2d282d50bf51c261888dee85bb0b7425484b30ec51bee37d84b30df11c061a387708c670b8c31946ff8af239ba258c30f09611bf60e98d2e85470a8c45046ef870a33a2098c5bf026118ae1268de08c1f0d1c6dc44c186220c34260451782621b9a1c8c3910dd104c6524862b02610c161d686ee85bb0c44186849f0952126c3b241318dc60fd413a839106220c34098873f060a093c17182dd1b422efc60e87250e5612742b58579052e1d0c5ce86f482630fd413a8391068a0a343668753173a12fc2628c1d0b3a145c283856b0aba1bd417189b30c1e148c11187e71cba258c095c12b0e061c0409886fe8deb1dbc38587670ec21c94277825b055704bc333429b8212285a14cc2990de60a6c387429985560a6437a43f587ea1b22315c62b0dbd0e461c886e71cce2922319c34506860b746fd46318c3e186c3b9439194920e443a4861b0e8d0fd61788a490e120fd43a48391861e0e421faca490c660fd473586fd149218c43a346fd861e15ec69386fd0719349e18783e91ce5220e15a8bda8edb0bbc441475785de351a3a9cd2711b50fd60708a4905e21d4c1fa87088ea72924318838f0e8d0fd61a1830f07220fd2319c6330eda18ec3ab46338c6218cc3a94e6b9cd62922734c30f061a39a273ac58708f939ce2bd838c9ce30c442bc847c9cdf0c4423a847d098e364a37eca4906860c3c37e83f50c5a1bec1c8c57b0721145e012801104ea145a6d0c34508a70b7c229471389de1c4a052c6ad0d820294354472d8eb613d43b644af895e1cb2121c311004a00440648475046e05520c4c01100320c340c1cda11b6504e60c48243030504ae09c812b025a1c72715c5811c5539b61a284c70a0d39ae31686e29cd310341d04e498eca12b43ac44ab868a0c441868e48895312a4255876a894b128425287069a2b16ac5df425984b23452733c6190dc537be2bc847a895712ac3834cd1898a1b3239fc345068609d46f783048e131c243b6876b0c5a1cda384c7090e7e18ac39d47098c6e18c43b946d1972a1b6a1d4c30f061a1b8c1d783a90d52334436840db8686036a254c4a709521c22732c16d0939398e36d85130dd1398603b89789cbf06d403d47278e360a5c393472d8eb61c0c259875c8dd71cec37583ad0e5939760088b71057e020272dc6c90dce0a843604133800e04ca071c0e300e9386e18683310d99349e00880191a4d2e7e1c786ce829f01bc1e48e1a827f04fc0a78026934709345cf48d38086234a0e3caa5038e07144d14e5980e20f1461a40db8046036c15a80de9caf0e3c1c54e5588de26521b3c35106cd394e2a48ad29ca3125c727c17513121482726c3c91a05392e1f083eb17811ee656f81bd15a51ebe3dc879704221eba724c24f09361cd269acba31a690bae13b82ea84bb09742b74e4785e2086c6fb4e439b52390c079896e9c8b293c2178a4c84db06740158063117e09b40aa4e439b5225a246fc2e105be026234fc22511bd15662ac869f0465199e119866716893906318821b05e917a605e85e881a70ad40694e3f828a341233ac26905720c022aac51502ca19d42aa404b80960c924aec0e312b930e661c809a82eb14840ba85249c7b115c24d8311004d237626f85208eeb1dd446e89968eeb23743ba4e3b9c6a2d9a175c16905d513f622f84fc8a1b05f42864e399af6381271bc4ff06992a9e2f58aa69c6b0f041a48aaa8907120c03b4e33868a077428585d70bce2efa1ecc50b0b7e0f626cccd7b1a5933a620a8ce89aa30b8408e4d0789be37e2680cd5107a901a61dc80688d2f0f2c06d458d8d2e16321b6cd7906d92e862a6853f158632bc56e408d866e3402019c03306aa0232502c38508260f42307c6450c1d237e138816903551f0e46f89648b1b2e84210834e896f)) (q (ReplayFast.packedGroup 6 0x19e02c86e700ce065416c4067819609340a28067059602fc37381310ca60bb432c805909d605a409c801903fa025420881e2828b1b9c02c84eb02720a9c09ac1350dbd032e05f86e70262194c1768169027206b40d580cb04a904d627986b881971b9c09880bf0ca60bb40b4813903fa1b9c02c8011003202545cc80b308ca13240c1829880cf01640338e3f058613ac0a2813900220982052c3111ce9019e1a28311044a052c2c38bd480b30d1412c85070a16029402c826b026901661a282590dce04c41228507032a194c0528bdb04ba01640528ad702721b9c1a282590a0e06542aa8245017e04c432982ed0a1605740b4830f0032077c4218aeb047611942fe8b9315360a643758ba100cd029605f86e7026209141a282590a0e065432982ed0cb2142c0ae8169027200644218aeb08ca17f406582770476029213bc311061e2d22065c411061e220c0658b930359032e1618555051a04c430b824d04ee046406586eb0d8a0b441404259848a05743738131017e05a409c801100320964159824d049209e413586530cb2210c20881e316e20b4c16741e382720a9c0f18dbf05990b4e070824502721b2436f86b9043201d44cf42b382ba04e400884f1017e05a409c815d035606b412c8245002200640f1808101fa0acc265805d0eee094411d42b38dce04c402c80bf02d204e400c86530cb20bb40fe884318921102153c01104ff0ad4130c08103c509660ae813903c2096212ec7190e4d09660088b71040b081435c4245817e05a409c815d04e206b424f869f0dce04c430b83450022006412285070a1639b426486e300ba2e9c3608259051a0abc2b885a70d89096616f80110032017428a81de848b09c416f82451cba0c02122c1e30999081656e88c3198217720aec6e70262185c188830d025205740ca814902961b7c37186b90d820a9c08d849f094e1b420aec6e7026202fc188830d02ba081412284c111c2194a122c1290262185c188830f0dbe1aa436486d90db609842b98b450cfa19e433d865b0d1a1a7412c856f0d821b8c2be81450ad21ae42d18d44840b0d142838059017e05a409c824500f20812122c0bf00b21b9c0b48311061a0974122849a84bb04c41a280250022006401185210c8a191c1d442579cc61b7a11dc169003208ea0aec05902ba09160d08e1a82bb006405f82eb012a05a409c81fd0956080202cc6e7026202fc0b4813900320c341bb824500b20cd4265865305da057411dc2eb1085057636f86e7017e05a41bb823b048a0c3402c8335093e1324265815d04ae04a41598145089615cc098861704fe1ccc39d871b168a333c12e427f8ae6208c13f87650e460a84333427f8ae604c430b85910cc21a4c38f867b1689095e0948225028a0b5c277844a82bb1b7c1bb830d00b20cd426586e3017e05a409c80590356095c373837702620c3419a84cb068a1324283847d048a194c176849f14020de421d83630c2e1644349868502ba2df430a8511030615420aec0bf02d204e402c81ab04d61b9c1bb8131061a0cd426584c9048a194c1768311061e162c2b485fd03fd019e098861704fd0166122830d061e0de4373813108760e8405f816906ee08ec1b1861702720cb402c8067035a092412b827904d6194c2aa815d1a1a363c27586150a220a6437182d314621542169c4a70e960eb437642998ed60c143a6415d817e05a409c8377065a019c0d6827904760de4373813108760d14283829905a605743b5429985320b6636c84ef0dbd0a66186830f07422cb46ce8b3c82bb0b4c3b184a30eb5019e1bb832d048a02fc0b4823b0dce04c45008379087604e41a28019185e1cd429085fd1086190c08382991a360b640ae814b00cd0576188802500220c3c67a815c85b304a418681450292076416b82d3089613bc5968b391ae62cf214cc12906ee0cb412280bf02d208ec3738131068a194c14c81450292141c16b82d3089613bc546429997b61b9c0988a01068a0d0c008802316e2142c08280dd0532121437c42998686008c14c80dd15ba121427986f285af1d8c39b876b0eb6154c39042d39c921284253875c848b0de43738131017e05a41bb823b02720d1416f86470a4207fa11dc311061a17ea0b2c63105ae16a43508c60817f0d1405f8525048a04e437386e90d7a1b7c36d81310c360b6435286810d1e059436c81950ca61b8c2538c610d82052c2c38e1f0c6619d20cac4c7047502fe05f82e307ea181416986430dce065436442d3817e0c4418782e307ea17fc2b4840d0dcd02fe3738131017e191c32284f4848b0c441868e64832b1af436f821305a604c430b834506220c34371856d04c60654291816d0936127c26184bd0b2232f4122419584c615b4098861705d21b1414985cd05ea1b643398d6f0d1e1b6c2538590817f1b9c0988195017e1b32206c1310cb215ec36741958d7a1b2436f821300322dec09c830d1386292c528819506f239a46ce4195827229446548a4c817f0cf400c8023061a0cbc19885cf032a0164208840d017d17ee261849a8b9f0c341bc865909960cba2abc04f066915562ba856d0e45154e25186608a2b39745de44f5804a004400c8023075113c65b884cd8eea1ae213fc6e30d8a098c2c882d1052609fc34543a987521b4a232c30f061a2f2a225c75f0e621d74330871c8567) (q (ReplayFast.packedGroup 6 0x2f940048b70837f33fc2448134832b35ac4b94189996a25ca06dc3690842036a0c3cca712dd06160e78ddb1a82066c0fb8852830707dc11441778a8e29120b8c3bf17f105b669f8a8682c306d40b0416583be32120b1c2f310d505867028ad282bb259c6078a4e82a3355c52841458906293a09cc471147504d600884df00de38ec60a41318ac20f42096c42f166504ae02b862e823b05b425e898881b7177c069cd7b0bc5032e1c28387186a200a05fc58517350296008817102ee009a033c011176a34f430840598092327c0f58c89064900666dd8b19030205fc55940118d9e02945cf801900220fb43674011973e00641a183f10b02004452485d3177d00962d585771809004600886d4804706fc522401180221b2431d86de80230064367858100b21ab4012801101020c4418780230ad217645be402386220c3c0118306804b004402c808100320c44187802505fa1b3c3568581004715a41a180230b62174c06e8484804b006436785811a2a1ba401280670da9029600c830f1c55019e00c830f1c561b3a02cc019061e1b3c2c083ed0725009652486250dbd007e230846316390066033801904de009400f80590dce1b7c0968e1a80cf007c06d40258032019c01284eb017e054405240258272006400f802507ea0de421d830d061e0e841a280cb0b0e16242838b130e8a2c6a065c02507ea0c3c500838d0d9d019e01283f506ee007c00c8139068a142c0338653109e089452a4067804a0fd41bc801f00b2190c0334025868a006401282b90a16007c09c86e7026a2952012c01904d2016409c8311061a0c04128824f0c66368463985870afa12742678144803f016435a801900b2032c09c86df10a2085c16f86750d71006608e86e70262185c00f855500b2032c012849f0686008c35a86df0dc61b045c782170d1a1ae434480191cba0afc15786ad01ba1b1407883d30b95006602c86b5003e1b8c132811d0dce15543608025093e04c430b8b8f0d1a198c00c823302521b7c10b86b9019604e406986c50b4e15c4298854702ca2b5c374864706f1034e098861717b61ba40f085a509d615c200cc11d00b21ad436f82170d72032c42882df0d821b9c09c834500320a340c182970d8a2f6c0698095108605d4100411d803e036e02c80678d6a0584373405d8a5e2682012c01f00b2019c25780250022056c02e8aa480cf007c02c8139068a0d0c188801100320c3403380cb0dce04c4095815d00b6058c24d849704a6093c0ba8601012e14545de86471aa206140c383f301b603c408e415d80ce057402c80cb00220064095805b04e604e40c3830105be21420c3c2bf0309057602c8011003204ac02f830d065e0044040805900ce185c065801f068a0c4418683790c8e393c72886e70dbe1b8c36086e90306398c08d85a513762b9c2b84067803e0164008815d030a06d4033808100ee04e44ce86df0dc6016425986b4823b1bec378406780b205740c2813901c2019c7198e5f12cd019e00f815d00b2061415f83f50cb2194c15a80e1036a04e41a183110032008c18680c908ea346c2ae8145030e037c2088c8b01620bbc08e8b7b012e2384033807b1339061e00f83f5028a1964329805902720c4400c830d0eda02545298163092e180403d899b12922f5c4ad4185868a142c121415d82ba05120c1c6e70d820aa4356415d82722b0c00f805906220c340ae81630936093c5de8e5a82c712a4382876309661d920aec13915860c3472d8bbd049e368458f8989177a0b8c12b414580b2004400c805b0257236c1bb8db280cf0b742548704803f016400f80670af2004400c805f00b6131443b4067803e019c1bb84c511b5019e6688db2803f007c02c80250022056c1a285070272017405f8ab480bb0164095401f80b20094008815b068a141c00f828d0272032c13a83030722193c02e81e501023734033812b8d6a1b0409786d880cf0d142838067017f0b6437340678686106c00c80250022008c56086e90da60ff4358405d80b20094008815b068a141c09c8b71044a081200fc05902720d1400f850b1b261bfc05f822506f204ac55a80cb0c9e145a00fc6e7068a017405f837702ba141c1bc842100b204e4188830f061a04c4321864f01962b0c0a281630ad215ac2c988db009e007c24b86f500ce1c0c38284a509de2c72033c1830e661c6c434806683071694098861704be0b54720866f0ce21a8c3448c9d0b92144c2778758803f0d14008801f0032008c18681751c7a14820b1c139068a0d0c008827f0b7905762628708828b04c430b87070e421dbc39b825b0aea169416a82f50ce619c433286890466172409784eb1ce21d6a065c6b50dbe086c36440bf80b2004400c830d1c36013c02f832f093e131437384bf017e1ad436086d905b21b6c12d8575055502fe383875b0e421d8c097857302c60612033c0670aea096c09887590e9e058c321864f030e1bd4398865f05aa19cc7204067825e13bc55a405d80b20094008815b0af2006402e818906ee236c43b805a80bb0164012801102b60064262805f06ee386a02cc6e700b201740338059026a1b9a033c14905b1017602e805909d61b9c09c806703d204d2033c05d00b213ac09c801103c22dc202ec067017e1a7c0b4813904e206b416f80110032032c264823b00b9032e37382d900b1) (ReplayFast.packedGroup 6 0x2ecc0838c01062600440f080f7019e29fa008c0291862300401e8bb300de346c081810b01a2051c008802700b60504063827b004a2a32213c34315e5056e56b8a79149900960ad845710fd007e00f802503aa2362012c5b70405007e00f8313004a0aa4213846508ea379a244ce4f1b1e121c308446589be01bc0ee8b61090e119223ec7a70f4a12b43d44427884e0aa41a18313010611d40f1c33303c6306a23acbaf18620354081442786860c4c0ee8c010666020c0d7885d03c7078c4954025803e00941014305854e18440868691002a0362012c313004a0c146f381df084d0c161898de70552137c5d98379012e102c1828507068b1784221430589be363c72789890eae190c4ca838f0fea1fdc25387f8804b0c4c01281d9023b0414721878c804b137c5b08c931caa393c24b8025020a390c4248847094e12cc422811d1081080e1a1898e83f3180421d841a83c736ec58a817f155d00d66dd8886803f06d400f8053006a078c4aa8a1118020c120f1c1b50626137c4a3806d195e2d84649857f08f6113c0c18e4f06f2121c291863f08ca080a0c1c343141223fc5ac89dc806b015c01a81e3130a23cc5ac89b880a7060c02981b312a9014e0418942806b0d0c2db82d112d9007e1a2834308ea007c01a849b13b22dac4fb401f809e06bc01a848903f203240298ab5163a05fc00f87a483f306d41898b6109be324c243857f08f6113c29181f909462dc423e80091085128e24d897d16b2267224dc03500a51226027803506860c4c1998053009e06bc5578b1502fe1e7a029cdbb00a511d623a81b5091111d60da831308ea126c6008b710012025423e893289371dd40da88eb084f11f45d94345884e00d40da834505fe254c5ff8948868b00d40da834505fe126c4cf8bff1371126e0da82ff00de0c4c26f8c9302ee16fc1db84971c860f6c4c8449796c2137c243806f08c9121e12789890e690d1601a8343068a26645ff89ae884f109c0da82ff1321109e0da8489036a0d0c189847505fe109c4cb8b6109be0aa464984731c9e16d42434427836a0bfc1898427036a2ecc23e8a448913251c60088fa890f17bc31f837888fb2d8426f83791c9e2d346494475836a24ac600898e884f23cc5b084df1c9e324c154847308d616fc2f083b711da23d41ea842711e111965b084df06f2393c64982991b0d112e582896c883b23b420e42b3856630e2206c54f16751026615817687fb203c5bd43fb83b21da21fac1d919c106fe27181be87e3153c40d40a5814a38f21d4c54917610e4e0748ad8872306d40e184df1c0a35f456f438d81f238721a7c0f9078a37041f98503010e2f021a6c36300f227921a2c08300f10c46014831086870c4c09543119aca0c3e081808082130424636430d810e1a5a182c90316b2277a181c07911f506fe1e4817682cb0f242738176827f137c0df82a902ca19ac09f430189be302217ac02900da319401e8bb903fe2bac125816f0556016a175cbaf1772319c6aa42e984960aca16ec06d04c901762a3805c85b3150c4ac42d783a203dc6b442d59a9e2bea169c26f05850b460ea81e2859f122470442c396ca05da095c12b147504fe2f585068023004409f414f8022053a15fc0111c6d0ae60088d5a8177004405d42b3802236f2101c01104050aae0088cbe82cf00440b342a980222d9a153c01116b90a660088408851300446eb428180222aaa0a9c01102a509fe0088c2284ef004428e4275802233ea137c0110b5909960088c8e84c300442d7424380223102114c01116c50536008814c82ef00441a641478022051a013c011004d04ae0958177015e04ac0bb81c180ee05160e08a36825705dc0a287e702ee08a41308177028a08a409580570486137c6128ddc848705dc0a282290256215434d8535048504ae09c812b09be35f45544145948a08a40bb814504c317ac6bd834f0842178a119c1d919c905166078144845308a40bb82590fce08cc1308855039e0994702869b0a922922132c4df00ae01d46128bf284c308cc42a80750d3614d40778a62825704e4095891d11f2097e6848cb484b3120c51b4243981e2a020bbc17712c908a612f81770272259411482610486215412c87e684c3232c512425f82ee259412e8cc509062b0a12ec483144505960088b671c6a059212dc4df184909666628077191a1a6c53181b50a922ae2114c22904b2015c42a8c8d00ea2fcc6d383fb0b1a331456c42598272090e662890e845328943148a2a83d3303c515417782ee08a409c8a3b0366242c0148caf16e206d452289c304b6291c2438a2082ef28ec0f484eb02ee28da0f4c2590452090c12e81e902ee29520f4c01100da375c0f4425d802201b44e98dd7111a273a12cc2591aba28fa12dc58d03d105de0bb869a84b308a44e14205840a0d546ab8b3706d1090e114824284af10cc63c42439386291c51d8bd9146d08a609c877f04520d8c119824300f202ce0088c6318ce00f40148baf012e01b40418dd70232093405981351b01090e119802906c6090c6b28078848708a41198363048601e4122c011175e2d9c06a8c30848708cc0818c30847716ec14442338272242a114cb4b146e332c52342258712340a0d2c1a51be904d600884df16ce01b46eb81351c6a12242838c091c2e2372102cca914f507a61fd8a4083c7))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc68580131cb201bc144803506a2066c26f8b7700ea03a46cc8ac2833724146998906806b2ddc49d4013848a066c122815109be00d45f0813f091a237439a8275002607ac26f801f02d21acc0bd8bdf1291004e24688dd09be1cd413a8013003a07c40b0c88d132500d612d8245006a06b46548952806b096c1a8824502a202cc685803506420d9c2308d3302c20012190c99d072206d470283208723001422e830106430fc44de425b84b609140d6899484b709140a8806f0512264a122c151048a04fc24f84df196a096a122c88d048a054400881e306420e420f1caff03c601da13ac4df02ee09d43358300872302cc1c884a719da2ddc4fa439185120cdc365424582a20914198432180de0a245bb8aca848b342c12242cf866e0c820f8cbe1091a07d446e862b064a181c0c981f107362e4c26782cf1755091665a817f08c200141d4839082a302cc0a8892102a22a840a88c0f048a33644a242459aae0544607801112fe342c4be8981048a123446e860116aa153c4c3424592fa12945524151816609140a8892c898f2eec65a44959a1632d20a8c965048a054424a8ced16ee022465a8b1717c207ac5ef449582a22594122849516ee2b2224acd0b13d10916607896483d335744a341ad99da251a0aec0b311d505460a8801115c50546607819a81cf109463c40b3947a039c02b80b302a2039c037815d035a328455281e90512372451641e982a207a44b141ad8022054454e415d80ae288a0a8c0e700ae0544059c0b3048905460a880e700ae01bc0d6828916ee05720d6c15116ee06b2102cd11012906b60738057092905460a88ca101ce015c03781ad051225cc4b384a512dd06b60a88ca101ce015c4b989671b9225c20a8c0e700ae00440d680770335039e51e84bf194208140368caf01ce054414489d1138a37244e7415181ce12fc1028ca1195e27344e884a51389039e25f80e7040a01b41448caf02a23284521415186aa34cc24a40e786aa12fc65080e7194e29f2073c355097e137c102806d19ae0edc6578151142e34cc52780e719cd05461aa8205195e0a9c6998151149d081625f82051cb2131c26689c1142e2ddc26a89c515fe271a266c947098f259425f82051cb2328450b84c7154a133457f84f18906294a266ca1709aa297a263c4df1b32070c51280e900e9070e71c81c2840b08144e144c1989e0c92102c355097e328410284c11aba29f46998a4f06d61524541836905fa178430084210ca913066ae8a2b14b633144b741ad835a263225fc011095f04ac57041e3953a078c4c644ab89be335c1d085070ba20e261c483d1070a0cea254cb77158d129e5bb8b188387070c03b44a58a9a2d5221fc43f071e1fc2225c3af1929070e1aa81c31bd20daa1d7c54d1ca50d6e3778324837b01dc0c78aad037a2ada198c4df04b701dc0da8d2d031d080e4a58d5d1349078e0e18ad48373004457041ad83722b120cdc0111319061626f8c6f02ed059e63f895e8267059c0d640ab83b2364201bc231026602aa008c1850106078c0c282d100da0d0c26f819b002235f41328cc7006e279a0cdc19b0686078c0c282d113cd066e0c281e303aa324c0368b610afe137c23382d3195e0c4c198819b1afa3834220838f0856231a0cdc18503c60754649806d16c215fc26f846705a6066c220834315ae32bc189833104820e3c0628897118e22a4416829d115e192c1d788c8833706140f181d5192601b45b0857f09be119c1698cc7006d06160f183430626137c10181cf0336096c4a6806f03ee31a40c280111c0a09d42438c108337078c101834309be12946be80110896078c10184df094a35f4008819b039e33946ed82bd044e11bc5f58c1d0a3e0d6a225c49f030a112a252c3431439080e1a1896d03c6137c1018d7d0686180a24dc0891969080e10183431b6e369223ac0ff0d55112e65a894c83c7078c04184750405078e0f1844a892f05945c98b6083c7125c23a83430626126c4cc89f10166078a24dc49708ea0d0c189849b040612940f189dc894b0c4c1a1849b08ea125c10181e306862d6c47f41e3826a078a24dc49708ea0d0c10180b313cd125e24d82a7092d126e26f8475040601b4132803786862bbc01b8c0d0935128e0ee8d2c89370d0c50f449786862f8c5774475890611d2234c469027d112e1a18aed181e112a22cc1650585112e12d844a848b0914188444b8896125c22c8311040511662258459092f0d0c526891316b628a222cc343139609144c7444b80220d0c67c894d089611c4477444b8686112a008c01108b111d61a18ac688cb244c5ac8a28802313ac607801088b30d0c57644278a962f4a1d0cd8f03050e261e884590712009a0c1c56707a2158423d401184b600420b6c6070bfa110a032c5ab0c7e17ba029c63f1921007e46b8522802300444f68065003e32bc008831300a6379c0c14053803e01940ea80528263141c13781310bdd019600889d10022271400f801100ca05b453b88fa82db137c0368177180230c40ee8379084203841db831302060a9c1e683a107ae0e3c50683990fdd01961a189e6803f250c008c01f0022015c0fb8b7b01320024018806516e202040e88103021e05b418b893e80cb07dc5bd803100ae01944794011803e109c4cb80110049115e061877a804b0c4c6f340119862) (ReplayFast.packedGroup 6 0xa2426f81d5192638144c58493117100160098011000a003c0ee801f157600d4552814f1aae2af201ace0d0c7a2afa00fc0050026003c0368c35076e0774649804d006a16fc004807f01c204ba007c011000a003c54e40198b760a1a007c013024a0a9c00c808d001e007a046c005154200140ae8013024a0064552808d01ce18f46bf89e281cf039c4ec415d800a04940ae8aa1154a18f451a4125802601b461a8163091a014446e812503aa2d8464984d30c823612092c00f024a007a007c06d186a0124007818282c700145508013000a058c552806d186a0edc2528ab3084a389c561416380da30d41db81d5185a324c07085bf025f0f6c5154005800a04aa01ac4df00da05dc0ee8c930bce0b4c2498e1916190016002803500260774097814f89be01b40bb83c7092d04be00984df00da00d40bb8165000a07740598c930bce0b0c249852108260cdc18f4035802600147068011025e00d45918b2b02630d442168368806b00d4097c013009a0012028c4df091a22e2026c06d186a38340ee84df16c2324c45c85e7091a124c23d401989be01b40bb816503aa006201ac0111aae2b92002c12b016601440098035054e013400f8005125a0234097863d126d04be48082571281039e12b8ad2809b02cc009803500da30d4153804903060cdc66a841516e900d605980510026039c026801f035e001401a893102fa15343d3401f80da30d426f801e809b039c0288013009a04960368c35079a0f3c26f848d11722e4c0928506809b02cc0264035806a24e2092c5db024a305a073c0e7002601b461a8049030602cc19b8cd50dde2dd2073c01301660134007c06d186a0f341e784df17c212345c981fb190a141c46e82870336003c182404d8852110419b87e4801f01b461a819b09be14142ed800e806b355c49d4019830a058a002c051006a001400c801300da30d405984df011a007c0d78337009a37e4438886f075e06f458484330c3e21b414c8872811b137c0368c35078e05945e186010a4205d424981fd0ad20b7c2ed86530af2141a026cdbb124a05fc569825713ed0066002803500a2004c0368c3509be007c26f8005006a0144009806d186a02cc1d0850704de0f441c2801900120b3a00cc06d186a137c00c801f97c212340c18173003d00660368c3509be06bc1d0850704de0e24026801f063a1e7c6dd892502fe006407389f6800b02cc028801300da30d401a8049030606bc26f808d029e05740028162811b01b461a80490306137c1d081310a0e321403e826f07a215841c08241025e02343d0412f8f161e4409787868307123446e83250b6a28120b1c509171636c2002c1af030606d4183816308ba00120b1c5070bde15dc3d3879d08fa1ea431b8b0882bb004c0368c350166137c30088dd092611642ed85070af2194420385ec826301240368c3509be0e842558130811b36ec0bf815c806b004c02884df00da30d41e683cf079602cc01a845d172602342bf850b036a06e2046c08d002601b461a803500a2305c227806d186a0f2c26f83cd003e094c1d1833a811b0144009806d186a0f3c26f83cd006a2e4c22e808d0afe142c0da818e811b004c059806d186a0f3c1e680351726023460b40358026014401a84df00da30d41e580b30a0e32140da8163024a305c2ed88d5037211840ae8191037a3254507419181e600cc4fe416389be004c28380e100da30d41e580510166003c2ed85830386111418381af02c605fc1d7886b10fa218c14f8a5c82c70c1c0ae817b03222cec0de8163164106460c88a5f10c20a7c433415d962e03cc561403589be004c0368c35079a0f3c1e58051076e02cc0ae85091b6211745c9857f182e113c29181eb011a00d40dc8bdf13f606dc4f941ad848209f20aec01300da30d41e58051016606d40d6845d02ba06e6002817f000a36ec0dc8924835b06b400984df00da30d41e580510166141c0928c170bb623540da8445035e063c23081df127a233c50741df832206e40bd87a28373355c58c41258926116c092801e835b004c0368c35079601441db80b309be066c0d68505001e176c2c181b903872f8424681fb176a23720dcc1af08f206e40dec3af081a2c5a0dcc19107ad003e60b849308b6003c04041ad802601b40da84df00a2141c22e815d031d066e06a8b74831f00140c1cdbb02fe294a028c01301660144616806d09be075461a8db104de14242bf85ef030a03841db89150cfe0f62028c013185a0384009806d09be075461a8db104de14242bf85ef030a063c0c183d117c212342698385070207d446e84c5064a014c01883ab00a1063e26f81d50a1201b461a8db10afe0b441db8c17089e148c0f5803517be27a201ac5bf07b5004e0098a9f002600d40dc415d88da119c0a8cc17186904fe3d887b3051e1ed2071c3370f3d00d6009898f006a02cc009892a806b00d400984a8806b004c685849519da279a009c01109be0544009803512fe038c24f813f196a36640de40e38022004c059803512462a940a8833301c62ab40d78dbb0a9a21ba071c1e312fd00d6009897b02a2396407140138166004c0088929002605740a884df006a123446e873504ea066c6cc818e8337127c263403582a200d4198418f831e077c35b4035806a054472c801301662bfc65a81c311ee135447e403582a2)) (q (ReplayFast.packedGroup 6 0x54e1b1815282cb0d540b2419f821e2dd20bac5b902e9006614385b90031066e0248c9f16ea07bc08584768323274c0c6c00513a906160ea8103010905d62dd817682e7171c23183db067e13ea0b8cc57062105961a989f882bf0d541a8895082bb377c56641378a76153450940a98b8a345a003c137000e02a20a9ca41111a054a02ec53f00b9054e0a98ac680bb2674650805c82b70d0c0eb89da82a729044468af31b8a28f206ec385070e03720a8c0c31235053e0248cb11a56317c50c414b868626320a1c1a918a904f60bb81359c2a0c92098c4ef0f0904a621785c71a01048e64a89ea8243151c5aa411d86aa12e208dc029065620ba08ac34315c9032e08a8aef022a032a03ac39300e904560988a3c81d316cc30685b502ed032e002836f1601031e0028ad0813f138424e40139bee027c7238012813f1f6c10787c4811b0d1c046401980320a140388176800b001425f4061826a11a2029cb790335012e1e38c3e803f094c6d7401d885e2cd2009c2110f81003e2af85630bdd002e3dd87bd0c321efa002c0050016003c24688dd0b56137c39a846f0246004c315860102be133c60e8577186e12d42b4401389be123439a88dd08de2f840918c9100a6166c320851f003e067c0af839d0095003e00584df000a11bc283400b801e004c144800500c2177c00585eb1cb211fc2ea85e5003601bc1df81230ad20e6c61f83e708322e8c69a801c80c3003c009828900de39640308bb702e204545e14061801e004c144806f000a224437284df00c2002c36386e10c5a15b41318ad3013e056c4eb844b1521027e1e9812909d60a340ec83fb0ab21adc35f821502961aca030c00500c2003a00ec669047a1b0c56f4013813e0d24036801d002502ae69c83ee8027004c007409f800a003c26f81231316335c046c3c30782340c283401d800a003c26f801c80c3137c183801d83b234b2009ce59186a0aa45a786af142e1aec35380e908e9003e00284df023a053c015800f07ea004c00e81b9011a0664030408d83b2137c0ab8c1917220ab41c78d97011a30fc67b401d800a0fd42248123013e182c00e80ab0ad20e6c20b40ab83b208dc2f382cb05ce216204fc00507ea112404f819d03b2048409182550a1e179c2eb8569078e07c204fc0050056076402181230156055c11b805b018e2e941cf841d03c5007626f85d705060232009c005001e04741fa843e801f053c002802b023a0764091847319de05440078b790892004c0cc819d003a0c2417182e10386106a00ec00503b233bc239812309be0572009c1d909be070c66b801d00da05540788185057605ca007c005029e04740ec8cef09be003c0098199033a018622983088027001408e81d919de11cc00784db029e00ac26f801304a2092417182df0a52010c1c780c700c20c6c0ba4013800a04740ec814f19de11cc00784db088a004c4d183091a4609cc00e8c35013e340c1c283811061027e2b28b7d1125004e002811d03b233bc0a7842b08e6003c222812302a232bc44882c10321003e002811d03b233bc222814f008600ac007814b027a1d44009809f02ca006c36986c70dc218e4598409f8bae0a0c1654013800a07640cc813d19de111426f842b013e175c6c3801302c9027e00281d919de1d4409e818d02960664165874103fa1cf4037872f037a1c42007c005023a076467784450246053c239802b02a20a3426f8b79085607d404f8251001e082c2eb8d030e6a046c3348c3501960e040a9411b9a062de456981df02361cbc10c8710823700ac0918129186a05940658381028621d410d811a84170014104811c82eb11140a9c0c71061027e002812308e605440fa81d90086137c10585d71b0e340c0ba852504aa027c1458c01045e19b40a98d8c8417082400241f580560764124823503ea175c14582c901060402104c1d9192506160ec8cef09be070c66b801d02aa0e3c2858669058e061437b41fd986a16ec0b241f583b20554165801d051616ec61a41f1873e027c72b41e3873e337a0efc8bb1132085443e411b917a229443388bb0966046a0aec45902ba1b743638d430dc1070e1e38e4c837b07f41058ad2837309c4055419b959e2dfc0ab419181e21e3a0c7c7d70bee1ffc31c880c82fb05f43d7418591022574607896082fb05f43d382090f89060e40288090c32201a0bec217041a1e6208ec005010604720b9c38f0ded0596021802b004e089461a41638fb61f3c149880682bb1b1c35b82190db90086006802082a301c40a8404d809a057431b8627101905764028623101104fe3ef803515bd049609287aa80a3014409f414f871e0cdc3f1412f97622b7a092c79b05ee1e72073c7d110160a4c3ee40e38f561eb43d440b385de019a046c3c9080101fe3f587e90c321fb2028c051052a3322028c7c7053a1f32026c7db0fba187c3f040358f921f2c14982a10f8d007e32c85fd1815004e33685248023004444582a3114e0a54456400f83ea003a008c2f10522222a007cc6905c6089a002ca3d0256004c0368005051230d41e0800f00a20a04180400f80222a94009806d000a0a245518351001e34cc54c4011802600140598011126201b4144800f124e34cc1a8892e8023004c00280b3001e06bc008817f01c5004600980050166003c0d78acd02f6038a007c06d186a) (ReplayFast.packedGroup 6 0x25dc29a897281530d8c02e800514ae35fc547405d948a017400e83631ac603040548ba9138903061aa84b9003a04ac06080a919860572060c05d15ce2a64054c7e700b9029e17c84390152077a02ec05d02a60304053805d111a00740148e310229030644680a7003a01741b18d6302be00741a189a7194235344db40a780ba029a055c2d7142d029e5218dcb0a7e00741b18d63024502760e280f302e5017604e836300ba029c03c801d0256010c650832b0646120406080ab085e270c1aa8cb88157151c4e680ab1501030600e812b1942293c52b81650a5e3482053c09d06c601e402e8a3f0242293c0dc89c514a60d541a0409d80ba033c06d809d003a330c095409d947e00741b1811d065e010c5f380c117fa0384094801d014e027450b82d701f904760e68199005201b41368063117e0aaa06dc01d019e00a406d8e310255036e02e80da81fb297c29f812d06d5036e0648a2f1be5033e02e80cf003a0d0c02b838f0fc60cac10140cf803a015c02e81e3003a015c4a78ddf1361017600e8363019e036c02e807901fa225468c81b5023a0d340ad8ca1025e1f4a08ec06d04ca007444a81b509ae374408e801d0256328452940fd86c601e407e811f069904be2a3806d04ca135c5b6411f80da099426b801d02562f346508b7313a103f608e8a3680bb036c1b180790296251c1aa801d06d6151c02e40db819e007406d806d00522dc40da826509ae00740958ca11ba2290a06dc01d019e04ac650801d00ae250c1aa8194819f353c52340ab83da375203ec64d045d016629d853514a500ce70a8176803b076c00e8547192a00ca00ec01d00f900ce02c836303b6081c181801d803a00cc02c8363003a081c03c89c280fb246c02cc363000a016449a8ccd03b5016610b80cf00fa38bc03e805903de0d8c002808319b2030c4ff88e513c101f602c81ef042a0d8c0028cd912ad0166067805901b6346407e81dd0bd6128c2878aa709c2161408f847a80b3036c5d6807d00b207bc00e8363000a28cc097817b036e087c1798a9680fb0d8c00e8207019e036c03e805903de0014105836a80fb001403e405981b6020c00e80cf03de036c2a78363000a01641a88a97040e001403e8b0080b300740f7854f06c60014585801d040e033c0f780db0a9a0d8c002807d01560164583811f809201bc140837f03e902ae2ef8c09068e0da4210834f01560fca03ec5df05ba195c61984e100fa143c0fe858508f501f6024806f00fa327c5ba8cb11c0e04441c1824b04c1036e1b1800503de08544bb40cf803a033c11281ef06c6001406d8c9513dd036e1b18005041a2f7c4f740cf844a08640f780cf042a007406d81dd16aa0d8c002854f1aba04dc50a8ce106c6001422e846f0066047c4f040db86c6001406d422586c600140f78a81043207bc5aa821506c60014653833906a20d944bb81dd1512325c1eb8a1701c2043c186421986c600140f78a8116aa07bc6538363000a0d9419c8e2714c5033e1b180ce842f00741a18363000a333457442158906007207fc4eb181e03fa0f7cccd003907a60178026810f03e41e281d5010e17020edc01d1215072617c8d58835b07141af418b8b86071429340db9c5a329a02cc5df01b603e402c40db8bbe35b41fb405980da0da421083ef1b62023402c40ab80da143c0ed805980fa07a2025cbc90409007651b801d1be202ac0958cad00de0d8c6858049193e2dd47038c4303de01640ea80850096046405e8b4319aa228c3fe8cdb01b638540e4817681b7130c117404b98a600340ea8085193e0b740c581fd1852143c1f6804a80b306cc6568d0b00b20854523836f152a38a451a4059995a310c685836301b601247038b75023202f45228059148d036e64f81ef0092381c65681b305ba0444638843905f2031406d818b9c2a365206dc1930b2e17140d640ab9be200740d18363000a291c055818b01b60dbc4468a8a81b70d8c00280db06a6082e1a88a8883170584055c12b06c6001405581fd1b46062c1058435042a33145104215877a298a105c9691a26258a0c5c1fd00de0efc0bb81bf039e062c6a087fd185230641cd804b07ce1c020d1ca45030b02bc4b240ff95f2033e0028afa803b068c10a801d01fe068c0678363088210a469440cf82562dd408380491b36033c0888343030a2c9c59481d518a602140048e0718e2366c0818c8d05f635645924185830a2a040248c7105f6074470381111ab2082a0c2c0491b36061457c401d8346007410acd0b0255007600e82d51932355c54441e980922dd410280bd098202ea00ec0ff03460b5400e8e1102562dd408380ce803b00740f48a64803b353c00e80ed14c5068e0d189c283d3038400e41a39aba33644f440ff834603fc1b180050fcd03fe0d180ff03d226420f1cb551aba14fc4a941a38346078a105cc8d15ed078e4c88c9912ed02ae6ca8337061602ac66a4157904220ac147882681ff342c0a540ab809201bc1df839b037e05dc2708e1518562d1c5ee85e5021e103c0f180ab04520e0c05f80ff069600bc0e9815683fb01240378281073607d627c8cd483e3094c26e41e3877e0e6c207827f0bca0fba0efc43905f231ea045c29b01150766172801883af01245ba8c9f1962381c08580d105d103b60768a1683871bbc0decd2b064906e61e983631c89))) (q (q (ReplayFast.packedGroup 6 0x406002811b17521f9c06740f399b223a2060c071078a05da021c0431aee057c0b0804302e62f1c06080f30906047450b40f381820ca41b98d070906022408b8a5314a22b4c14d858f10b5030626f8d7114020304079817702021b5c608885508c228820b9c043178e010c4b88d7117c625aa0afc16502be010a07cc48301f105860b0816584b225920b0c3c5008601c40bb84df02bf35c45e387e712d62f8c4b84043800a046c02187e70381057626f840b082205dc5cb8c6882b7137c0808209091105662bf844f08f500fe078803e8203393c2438c9081e7137c69884890a0d03061e184df00d6141c1f0812880d7393c3088137049e262202cc4df0dfa110c094403f82021e32003c089000e0164241803e800f001c079806b14c2031c05a815902b628ec0608a4282b7292c6848a5282b329846bb80c680d729141e980890a2203cc53080c700d60e3c01f81ed1a3602d4003820102b2342444e832d1416297a0acca0b14b101ae522800714c203cc6188c0103c203dc0358a1681e700fc055c48312c900fe51b800799b200fc0448cb5007e01cc0448007018e02ac5a8890a8157342451d4087879a0f3c6818c84807f00fc0618be9007f00fc0d98964807f02ac04380f30a2200fc48541539726311a07fcc1f15bd02ae04380f3121602d46578c01036a22145218bef1a1229b2043c0ff01e6054c65780870236027403580ab0039054e044805881e70224003403f816a0cb401f403781e600da0a5c35718d504de1a388b8803f092c00f412d879a338a095c5b7000904a61bc800481530ddc002406b86c213640354007800e25940478258800f001c094812b015204b409b8a5316be246209bcb7719da2432096c12d196904be67689148153001c094812b015235c412f8a3a82572a946848a271ae204aa094c00712c625cc684896b1ae233b447440db93061fca003c0070086303c06d400787a6001c09480a9144104a609483d3011e001a094ca43025204ac096cced121504ae66c890882530f4c003812904ba0f4c0548006825304dc094812f0bd635d40e98da30b0a0f92094c12907a6001c65a812b1ae23314096413787a6001c5218a17026e35c40634137826e2f1c34c8a40826f3424257412f87a61f9c003412d9a122962095ccc5003904a655280871ae234245134123995a2bc2090c7df00222b7a08fc89f10be086c44d40e58a66060a02cca3f000f016400380419af2031a003c965000e270c063804106ea0394063804118620dec1f487e2823b292c0848a5081cb03945af80f994962f8c52840e592222f8c48b4041865a242c5af8a36800f25940638bc7000e27244e78377065a34fc47c4007800e0dda01fc029034e00fc5a94007978e32b4196800703aa021407c8a17008224440728a58808304245204007995a06cc020891114da289c52c80c3038a08c42318006808306cc5228041195a2f8c231891715b2030c0e28231000d01065f18a2c807f018c020803f05b1039606180e4803b007456b411b803a29d208ac01d15e903fe00e8912810f007454f4059947e031c02c808713a2336448c408780b2259404389c301fb0174053ccdd1215017666c890c80b325946318a17016a016453589d102122334542405992ca02d402c805d018228ea02cc0b5014e30040da805901fa2f646ec89d281fb388c5364059816a016452540a7816a081c6578059014d036e00e8aec810f32b40d980db178e0de40ea8085010e0fac1f4850f0a16309c1b880c51216045c061883b1022207441282970d4d036e50081b3195a032444280db151a297c5488aa50a5a062a06dc0c5140206cc65683790842036c06183b50b1e20f42958a9481b7246c295891b121e242426c81ac818f007451e40c1810614dc2868a2080bb01740608a4b195e0cd41bb84ae8183263402ec0c1018e294c063805c819f007452640c7803a020c657833506ee29cc00e8464818326540218bc71a120d644a840a7949632b40d98a59110a29b451384d90a56071427b405980b227445f18bc71509016602c805d9a12271202cccad0366016468489d280b3376462881b5180224240e2890e8087263c00ec3630086007406380ff00b9010e00e80c700860d8c02e84eb01fa064200ec01d0906031c06080ce803b031c06d80a700b2127c42a801c81b7031c021836300ba001400e80c1014e32bc4ab40c7803a033c02b8259018d033e02189c2818f031c00e80590256046c4b240c786a6031c66580431389031e02e8043003a32bc4a34059818e016406d801d00ae0d8c02e8005019d036e02c80c701b603f61b1801d00ae01bc02e8005025625dc0148c3102e2075c17540db80b2031c060c363003a015c02e8005018225da063c05906c60174021818c81830bd463182ea80b3030402c8cfc8183007402e8caf008632340ac40a786c6031c02e404386c601740028043192a030405380cf8906295a060c0890086023c1b1805d000a291c64a8535148502a65bb8a36808701741b18043000a02a44468a888153007402e80a9195e029c64a40a982c2010e02e8363000a291c64a801d015201741aa8043195e029e29d8a36808704ac00e804306560c8c248848b11a60e6c1cf805d06c600144bb853b0a72259c4bc80a7030d02a664a805d003a03046578059015103061b1805d000a) (ReplayFast.packedGroup 6 0x3ec05a810501f2043c1e580df056a32dc06280d701ee0cd40888d9b189a0e9400480171a3e010c3be87b702a103de062890b0186205203ec06f000e04f41e5810f00f900e6003806f027a0f2c087803900fb09dc20f4039800e03ec05a8cb7121601f41cb80b90e1a051407b8979007225ba0a2c007027a043c1e580df03f6006209ec007021e026207cca45028a259205ac06f000e0f2c08784371a3a09944258bc504ee13946da80b501f103ee00382a7019a01e206bc2b718250336063800701ae04f402280150796043c066809701f6064c15840fb800e03fc09e40d7800e123c53280d7000e1c3407d810f0796021406f413d9b36001a09bc5eb046504d60e8830e80df01bc003412f8572141a08ec3291215019e3ef8b8d00cd045e107886e820f157470040a98bf20d74037804916ea327c6bc81070151044e0ba828a8213138c07e4101803e17840e986fd05fa08ac50d84e3036209e45f840ff987a0dda07ec06f02ed027e26f809e810b006408682e5013101a603482b8802302141f5801081f32f3c1bf8c5c81eb0f7c45a813c81df03bc4bc4089809e022202ac17f00a903ce01681b300de053a046c2b9011903ae129804507f903360898dac816b03ec00c40a9880610141db8397026a334a04bc10f091e38440ec809880fb0f2c08781f880db013c062404b9792024c10283fd01a205bc013401d85da019a007c06d001e138c1378507001e138c036800700fa025c00e81770b6a0f3c1378083037e363c1bb83790a16131425d81d50a42012c22180470ca6237c04540978bae138c0ee850a8123137c1548097026e0ae4048400f801e01f67178a38801f28e400380c7001e138426f834719e6359407b800d00122dec04a807d040a02f45e483770d0e0c940548e5702a502a66af833480fb003c00380c71aca002404a8b7b09c2137c03e8d791946029e192840f06f101f606380071aca00245bd800f012a33cc07b8d3b001a357c1a3807d06f20ddc207838f066a0e2c0a9407d80fa001c6b28009012a00340ee83790a1e103c2f38c77140501f600384df1aca00241fe824b012a077404184ff047e0cf439c82ca801f031c036800f096201f451c40919976141a025c04b16f5023e02481bc81170ff402281191c4901f60ee8379068a142a007c06d000e05dc045808f0122020c0538d7906f201f45c98507001e185c19e864901fe0f44531835d0152043406a808100122dec1fe8aeb170902a604a809902d600c40ff8e0b099e120418c8a58801f001c1bc8d790122020c22185ef001e102c2bb809902d622240ff8e0b099d01f61bc837703aa142428584c900fa2e2a053c06d000e05dc0458091004a029c0ea8c5306ee007c6f380090a12228c1ad8b74814f001c0478ad50092070c5ba4091800e2ebc6188caf007a2ee40b880d50095023e0038cf31aca03dc00483d110ae0252045c06d000e05dc0958129147233cc6b280f700120f440ae809480770e3c6a9403988622fea001c5611b8d00061cc835708460ee418b831502960ffc1d883b307aa0004001803900760b6c2d2856d04ce352c1be8247089a156a003c0071385021e00f86770216110c0cb88e280eb0c9c6e740719a0a08e4134822e80d309bc701401b8036028460b840880bb01bc159405986e208ec0bb40438ac22fda003c007148e010c53080c71aee290a021c0c700b2127c038804301fa01b426f817703660ddc1bc81d518a60cd45b08c930012056419285210e6a18fc710404380e2029c02c807100ba127c063804303660e3c06280c9110a0de446888330842054429e807501120cf404383b909da01a2044c0c3123d021e061891680eb030c48a407180b201b40218c3101c201c426f812902ee10841db83d7147d01c60638059180206d461880e100e201d451b8a4508be2fd4520833d0a8a2922038c04300b2127c0d9838f0192019644287f280b305940448965011e25940d1805900ca010c044818900e2288426f8ced11ce243c37e81d3015216fc6494071825e28aa02cc0750346031c1bc84211aee35c426f8043010e320450b8071054e05dc02c83b707ae03d452c8be315b1021e21080c709be010c4b9896b17c625c4659833d054e12046838979142e148c29087350b1e0eec0f5816d05320a2c1eb8091019a1ca203ac043147d0196021808b00ca01d426f8891039e30442df8087142e0eec05a86fd090a0f6a05ac3bb016a03ac1ed408780e2021c15f40a9923e10c46f28c810152245a05ac979086237941ea8971077602a61538a1680cb01940218cd91229022e03284eb0fce03ca032c0c7008606146bb806500eb1f9c4ba406583322d4401584df06f222440e78c111c9e15fc117846b02da2e0c4768065057a2da40aa404380862f1c063404399b2010c063807514822f8c51d4075816a242a021c007148e010c4b28bc70201010e03a8043093e259424d80f880eb0104021c96500ea022c50b8043150a042453540438086259403a808b066a02a40af408b8182137c08d40758112259403a8cb509e101d6044804312ca040408e811702be01d45008d070116058452884271515058614d88cf0f2612cc3ca408b8112045c48b890d123e0a6c2a5879280eb285c57f890b011601d20afc7e702be022c66e8a5082bf246c5d4890c823b396408dc7e704b1)) (q (ReplayFast.packedGroup 6 0x2be0048306815b002418440a980de051a050c00903c9026600481e0812f0024565409580122b32049c009019d02260048b0e810f0024588407b80122b12038c009035500f601e800680af00240d7402780de009a028c095000d01265bd8006807f01240034033801228da018c007001203aa00fc007008e05a45bd401d884625ba00dc0090496093c184400b80de001c059801d013100260058009142d0046003806f19aa37ac64f8b750dde00ca004cc7d0036001c063801117ca00240fb80991a16015c1bb8379010e025c500807b1bcd006e003801b002207dc04c8be5006204ac6858051003e26a462483171369006e00380c700222f9400481f70132002c0328bc7010e00fa008c0510036031c0088a44803701444cb80c700362f1c01f401b800e031c1bb8379003e002c02b801b066a01a603480068037031c6bc801b12d501a60248b75193e01a419280bd0409006e00380570036242a008c06f000e06cc0058379001e30b462981d5012e0a34004810300b201c404a8a0119b60042034c06f11462dbc097809280a30144050808880a30144034407b80f6130c6a440a180a2031c5e3806980d225c203dc007001601ea028c00700d2031c00f800b07f201440248d0b16ea081403280bd19aa2d0c1938481114612642af859f014228041bc8421015226ec1ca89be8153001c0638327193e07ac02b835d015226f429585188143001c00583f9018e01445ba8049040a02f466a8d0b1686024c64f405180d201444c64089807e01a60348088812f2f1c00b4093800e1a1c22a856701f902260d98a2080d301a40634087801604d45b8407b96f608b404c80450c6901a60058379084201a40058cad142e21ec51c4069942e325c51f4065849a30ea010cb75000d002e063800700ae0314005401b9a7e264a005c00700ae242c061800b140213a2005c0cd00160084026800703ee00e400f807b04aa069440080990036048c1bb837903ce352425d81788043001c685802080a734fc597400b801601ec06686130072006c0348053024635e41d38065010e02bc4b84087800e019402b890b17da34fc05789aa80cb2a1c03287fb14d90196032897680d303340058b03009a006c0918d79152a014405789ac80a3001c02b8d3f121500e6003804502160252005c00700162dd4010c0571bcd002e003810b0016001c06080cd0036007c02b8c4b0041002e003800b03660144085807b019a184c00d801f04aa072c2f881051c8600e4221862117021872005c00700a2042c02b80c50016014c1bb807d0182006c03481070b3101f661e800680d3001c091801b16f601f4110822303ce09f41628d6680a70334026400b800e015c08580cd003e360c049800b009b110c1bc400b800e015c00f80c500f60334309801b12160304091837916de01f4083859900160bec026800700ae031448580890f861df2005c00700de0304083859908a202140348241024209c443f80530016022440c8b4080a7223c0e3899680a3001c08580cd003e015c60180508073001c02b890b15be03bc044803880a3001c0108443116e0dec24c80510669008600380c11bce2dbc6d5401b800e01ec00f805702560de41bb801b019a028408580250042025c22180c11b4635d42708b6f017e379c028cc3d0649009600383cf0211008603780070142042c066807b00360ddc1bc84210256007c02b805101d2110c0608b6f004a073c6f18053045e379c61e8dd3064a00841cb8e4b1486001c02b890b148e039404483b2804b01bc0038025025601ec00d80cd01420144074801f06f2110c0608b6f00ae0314091810b1216021c5388a6b14b229a45378a27015a08c429985f9180e22aa043c0070092001c066807b003604ac1928755010d02b653580ad144d0096003807b0036015c01240ad8186343a043c00700de015c0cd81e880a3001c050807b00360ddc1bc84210256007c02b8a01066a30f402880fd076e1bbc19288a30a0e16fc1ea8a3e80a3001c1bb805700f6006c19a8c3d14020214050810b019a0de4210812b003e242c1a384e116de0c943aa83a305f2090c2b080e1010e11ec082800f03aa0314120822f0a1e20e42df83dd14fa030c0ab8051094212b441f4051902e207c14e8828806b00d42818050810f001c05080cd06f2073c04340a1800e01ec00d809501fe001a04bc0070256015c0808de3045501ee00381f3021a026200dc0071af20db404b80950216007c02b8255032602d403d806f01821384271809f005e049c01380a100362e4c10e407b800e02d404b80950216007c6bc8255032602b4066837900ae242c22182f91ab206d405c8da900f502e64c98d3f12d502d60038097012a042c00f8255032602b40668379188607540e48442812f001c022801f04aa064c0568085012e00246298015019a0de422182f9045a356404981b501be03641a383b7079a0f3c0708b930a0e16fc1ed807b1321025e003806f015a021400a80cd1af2050c1bc801f01820f14641809f01be0fa4049812d045a0a0463a4065815e2a4a00bc007002e00fc01d8311186200a4081838f19e2346c1968d0d00c900ee48580c3007501f65e88006807f005c01f4043812e001a01cc00700ae1de200bc017019a383c0034017802e067c0034017800e0334153803900e604f403e80b90e1a) (q (ReplayFast.packedGroup 6 0x2ac403f400b806a01240238617018e00142f58bc706f2002c00984df020e324c64380611a0e148403780c51b76038a009c0350036031c5e380470c2e00142f58031003204bc00a801302160094093808b004e05f2009c617178e002c3ef8013183a03dc675401b818e185c5e3800b000a17ac1258101003607c43ef8dff1ae900660638bc70c2e00142f580188093185c06380050bd601a40278bc706ee047402480890036049a023c0350c2e031c00285eb01a6366421b84df008e000c01880690033006400d8048806b031c00285eb149210f4069401980fa04841e2808c800b001402580c6800b031c02c8053087a01841fc8005194a00d4057801900d6024c6ff861c80d7031c02c80690006014c21e8005015e004e1bb84cb0025019e1258279013e134202cc035018e014c21e80af07f2006402440558b422dfc04980ba800f019c3ef82ef05da001c30480d909be041c0358c8680930ddc005807d0fbe012468380930b4100d602980c7087a0fe41e980ff15be00d403c8a9106ee020c03e8a3500aa00a201ac0c700a610f456f80af000a307407c8059006a02d203cca0700f1014e1bc80c68033031c1bc808107c2041c1f585e50bbe02d408680af0a06014c5ab824b04920064307808a810310dc06340538bbe2d840748053000a177c5b085090bca111c1f5837700b200c403e860f0241014e0c7837902290016002804786ee031a002c0c714020c9c0028379086e04b402385e507c20f9c084810d0a06133c00f808d002a280a023c06100d210dc05780070fbe2c0c1e98059008e01cc0888e60808f02bc3ef8adf010e13ac0b1813f01ce011c10d812500f209ac00f808300e1011e3ec87e10a26014a002c081000a0c9c0308046800b020400280990636023a04cc005008f222424e80470091020625d84e11812020408a84e10256032c040c0f90169012e5e38a4080530124028802901022dc402580b1020e0354090407992f210f44b7407581f6362c028402582160092036cbf502cd00fe4b2803b8906000a01cc02100f100b66f68a7a804f0abc25b4021804201a46bc81388043009c010803d005201445b88c5901622f1c0904021804e00b4010855706ed00861c68e1d007e033c01080fb178e04641bc80bd016e385401d402d80ae000c6dd80c900da22140618812804f009c04c801701c2000c6dd8057071e03244428878804f291403a80a5002e0ddc2ab807d0092014470e82ff1a3600b4081803901aa034405a80271c2a139c0a0803b074615842f9806d01861e040988782814b01d400b80f3071e01b42ab8d9e80eb0bfc016803d00a202c407d80111c3a346c5228075067a04640688027015202940a0805b174a09ec43f8a5f14fa32ac54240759a36387403a81028133002404c8b710052037400140e1807a00a402880fb01022dc40588dbe81bb36ec02b8796812b025402d40d780da115a004c1b500122dc417f8029000629140dd8a20818b052425e80568177047c05d8117116102ee108821310c902de1f180d68163093405b80b10176016c09d8122816704147218788815b00bc07740a7802e031a049c24b049202ca02fc02b0126024402f404f807a0122008c11d002100be027802e80e3013c0384057809e015a02fc05f1215016e02d890a80c7018c4854095833a242a049c1a112150246196890a805300a4485402b8056242a01ec03d12150226048812880cf185c03340859ac2256203ac04300990166042805880bf00f402f405b807a016a034cd77121501960c08002807700fc192402584e202b2001c00306f2024a001c0930006021c6bc8011007e03ec067802100ea00ec21b80f500ca01a40128d75026a0a1c04780dd0bd101a66bc802103e201a2032c0930006021c6bc803b09be396403240758126000c0438d7900ea10f401d40758b42341c12580e08007021c01f8093000634dc03a40038112021c01f8093019e008405381330a360c9405e83a30006013c06280870042024c01f8325017a029c60180c3106e20d441984a1012904ce044808701ae01941e2803a80cb024c0438379014e00fc07d802100ca00ec500810901fe02b409940a7814e008442b80d6814f033c010803f0a36029a09ac093087a0fac07f80af00cd022604380930042023c37780d7184217a41bc408788e204f409a8093010e2f1c044413d9a7e01ea09ac3d30077013c01d41338b42019a07cc3470cd60de40848506811b041c0974009801203e2003cadb000d01be037808c81170024045800680970024003806f0095023e004808f000d044e0378112810b02140034075801201d4003412f80120ff400340f580de03d2079c0f3000d0246003806f012104b60a1800680bb0174003405980de0162095c06f04c9049e0048c5a824701bc004813281d301bc0744121840a001a030c061000d044600487b8821f00244d1410d80de0afa052c06f0149042e46f8006821301bc15c40bb80de02ea083c2a9000d04060b5800681ff002456940fd9bd6001a07dce07000d03de0048dc281df326c00340eb99aa001a03cc007001201e2072c009179103860048cb1000d037e33b800681b32f7400340d780de335a067cc9f000d03360048d24817f01bc0a6409b8136001a023c047000d011602280068173002452740b580de05da059c00903fd) (ReplayFast.packedGroup 5 0x403b8002800300040044003802a00140018992800b000401c4003800a000c010800f0022007401a80071bfa0062003c0030002001c02d800d0056002c06d40078042000c000801f01be001c13880c9130600ca008c027002601b2007c0170042000c0078035005e231c3278dfd1192018c416801f04e20eb403a88c48003000400884830061004600b8003007e0044020801b004a025a00dc00f002e000c01f8041005202aa000c00f0006005c01f8011008200a44b88027000225aa00bc0030046005c00d803880430144007c03d0007008401d802d12ca020c0078003144205ec0db80368037006c06340118022031a00ec091018d0016002801c80830cf4063403f80d2031a01ac005071d005e00b8978803300643ea4033803222ca018c005017100be00c88ae805b00bc00b80c7000a0c4c541833d005900be0028a67008200bc4b2808300ae035a017c005000601946dd80831361009e00289908043046c063802112c9008e6078017000a2bf200cc023051a009c00c8964805b00140164027890600ca012c00100f5008e01980c7004628e41bc8421004a00141528a3e804b009421d8a40804b001400b84211506110c01f804301da31fc50b4023800a28e401280c7004e01cc01180a10165009e0028027007225ba013c023007225d404e802712c6150402f8972804f171c04e896300be13f44b94025818e28e450389650037005c034803d00520cf45244019801e00e200bc005018e005c00280c70c2e013200ac005014d004e0788005800a004c4b24005800a046a009c0050071002e01e80c9017e00ac02d400780560252002c005051a003c4b28035008e185c06380050bd6002c1bd83750026001c07487df00aa009400c80eb000a17ac0098617018e0dd41bd800701d21f7c60e8049051a003c09b80151bfe167400d8d670ac2093c0f880a3005e017200ac0eb018e0dec00285eb049216540498027013600542fa8113059a0fa41f1838b185602d2013c249018e0dd400285eb02323624060850100cd006e00d859c804b006407580050bd6004c30b80c706ea0dec00380e90fbe012412682530b42167409b801b80e2021200cc0c706f60dd4009800700320e9c0d4804501ca026a00cc0c7009200142f580130c2e0dd41bd800701d21f7c146800f01fa006409b848b015900666fc8e130b41001e30b80050bd6018468380068027031c1ba8617000a043c0098019020e01840ad83c1074603aa00cc0c706f6004c426861706ea00142f580e900fd004e063861706ea00142f585070a1e321c1a385b3019a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19696 : (runProg 6 (evenMask 217) (s19696,get4 s19696 0) p19696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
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
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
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
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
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
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h34 h36 h38 h44 h72 h74 h80 h85 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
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
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6297 u16 16) u21 21) u80 80) u85 85)
  have u89 := (R (R (R (R Z6298 u16 16) u21 21) u80 80) u85 85)
  have u59 := (R (R (R (R Z6299 u16 16) u21 21) u80 80) u85 85)
  have u123 := (R (R (R (R Z6300 u16 16) u21 21) u80 80) u85 85)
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
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u146 := (R Z3495 u202 202)
  have u152 := (R Z3546 u196 196)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s19696 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1197 u85 85),Z7142,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R Z2404 u175 175),Z3245⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5404 u120 120),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1470 u25 25),(R (R Z7477 u16 16) u80 80),(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2594,Z3787⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z6744,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R Z1653 u80 80),(R (R Z7625 u21 21) u85 85),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2786,Z4264⟩,⟨⟨Z1008,Z6954,Z1008,Z1008⟩,(R u121 Z2096 121),(R u121 Z2978 121),(R (R Z4745 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4987 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1228,(R (R (R (R Z7398 u16 16) u21 21) u80 80) u85 85),Z1228,Z1228⟩,Z2435,Z3270⟩,⟨⟨(R u65 Z450 65),Z5587,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1513,(R (R Z7495 u21 21) u85 85),Z1513,Z1513⟩,Z2648,Z3880⟩,⟨⟨(R u65 Z859 65),(R (R Z6793 u21 21) u85 85),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1813 u103 103),Z7719,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R (R Z2853 u103 103) u120 120),(R Z4456 u120 120)⟩,⟨⟨Z1031,Z6980,Z1031,Z1031⟩,(R (R Z2217 u108 108) u123 123),(R (R Z3103 u108 108) u123 123),(R (R (R Z4790 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5073,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R (R (R Z7418 u16 16) u21 21) u80 80) u85 85),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R (R Z2483 u80 80) u108 108),Z3294⟩,⟨⟨Z565,(R Z5748 u120 120),Z565,Z565⟩,⟨Z1542,Z7558,Z1542,Z1542⟩,Z2682,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z916,Z6880,Z916,Z916⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),Z7850,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,Z2872,Z4550⟩,⟨⟨Z1111,(R (R Z7068 u16 16) u80 80),Z1111,Z1111⟩,(R u101 Z2307 101),Z3172,(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z5345,Z191,Z191⟩,⟨(R u27 Z1400 27),(R (R Z7441 u16 16) u80 80),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u34 Z2557 34),Z3512⟩,⟨⟨Z671,(R Z5863 u120 120),Z671,Z671⟩,⟨(R u91 Z1585 91),(R (R Z7597 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 Z2732 101),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),Z6931,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u37 Z1974 37),(R u121 Z2933 121),Z4692⟩,⟨⟨(R Z1143 u85 85),Z7093,(R Z1143 u85 85),(R Z1143 u85 85)⟩,Z2358,Z3199,(R (R Z4858 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1202,Z7148,Z1202,Z1202⟩,Z2411,Z3252⟩,⟨⟨Z300,(R Z5412 u120 120),Z300,Z300⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7481 u16 16) u80 80),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2621,Z3841⟩,⟨⟨Z739,(R (R Z6779 u16 16) u80 80),Z739,Z739⟩,⟨(R Z1657 u80 80),(R (R Z7629 u21 21) u85 85),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R (R Z2802 u102 102) u120 120),Z4304⟩,⟨⟨Z1015,(R (R Z6959 u21 21) u85 85),Z1015,Z1015⟩,(R u121 Z2109 121),(R u121 Z2982 121),(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5006,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z7403 u16 16) u80 80),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,(R u44 Z2440 44),Z3274⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R Z5608 u36 36) u42 42),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨Z1519,(R (R Z7499 u21 21) u85 85),Z1519,Z1519⟩,Z2654,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z883,(R (R Z6809 u21 21) u85 85),Z883,Z883⟩,⟨Z1851,Z7785,Z1851,Z1851⟩,(R Z2858 u103 103),Z4502⟩,⟨⟨Z1035,Z7006,Z1035,Z1035⟩,(R u44 Z2229 44),(R u57 Z3118 57),(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5099,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1379 91),(R (R (R (R Z7422 u16 16) u21 21) u80 80) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2487 u80 80) u108 108),Z3302⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R Z5758 u36 36) u42 42),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1547,(R (R Z7572 u21 21) u85 85),Z1547,Z1547⟩,Z2689,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z922,Z6889,Z922,Z922⟩,(R u101 Z1902 101),Z2876,(R Z4616 u42 42)⟩,⟨⟨Z1115,(R (R Z7073 u16 16) u80 80),Z1115,Z1115⟩,(R u101 Z2316 101),Z3180,(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5367,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1421 91),(R (R Z7456 u16 16) u80 80),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2571,Z3570⟩,⟨⟨Z679,(R (R Z6716 u16 16) u80 80),Z679,Z679⟩,⟨(R u91 Z1592 91),(R (R Z7603 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2748 u85 85),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),(R (R Z6935 u16 16) u80 80),(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z4710 u120 120)⟩,⟨⟨Z1147,(R (R Z7101 u21 21) u85 85),Z1147,Z1147⟩,Z2368,Z3203,(R (R (R Z4865 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4928 u42 42),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1208,Z7167,Z1208,Z1208⟩,Z2418,(R Z3260 u123 123)⟩,⟨⟨(R Z326 u135 135),Z5443,(R Z326 u135 135),(R Z326 u135 135)⟩,⟨Z1502,(R (R Z7485 u16 16) u80 80),Z1502,Z1502⟩,Z2630,Z3861⟩,⟨⟨Z768,(R (R Z6784 u16 16) u80 80),Z768,Z768⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7655,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2806,Z4342⟩,⟨⟨Z1021,(R (R Z6965 u21 21) u85 85),Z1021,Z1021⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z3074 u59 59),(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R Z5022 u42 42),Z88,Z88⟩,⟨(R u10 Z1324 10),(R (R Z7408 u16 16) u80 80),(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R u44 Z2447 44),Z3279⟩,⟨⟨(R u91 Z544 91),(R (R Z5713 u36 36) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1529,Z7506,Z1529,Z1529⟩,Z2662,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z901,(R (R Z6814 u21 21) u85 85),Z901,Z901⟩,⟨(R (R Z1866 u98 98) u108 108),Z7803,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,Z2863,Z4532⟩,⟨⟨Z1039,Z7023,Z1039,Z1039⟩,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R u121 Z3138 121),(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z5177,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1388 91),(R (R Z7429 u16 16) u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 Z2519 121),(R Z3311 u120 120)⟩,⟨⟨Z645,(R (R Z5803 u42 42) u120 120),Z645,Z645⟩,⟨(R u27 Z1554 27),(R (R Z7576 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2696 u120 120),(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z927,Z6896,Z927,Z927⟩,(R u37 Z1960 37),Z2880,(R Z4658 u120 120)⟩,⟨⟨Z1135,(R (R Z7078 u16 16) u80 80),Z1135,Z1135⟩,Z2325,Z3186,(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5379 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1425 91),(R (R Z7460 u16 16) u80 80),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2582,Z3615⟩,⟨⟨(R u10 Z689 10),Z6726,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1606,(R (R Z7608 u21 21) u85 85),Z1606,Z1606⟩,Z2766,Z4128⟩,⟨⟨(R u91 Z977 91),(R (R Z6941 u16 16) u80 80),(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R u57 Z2950 57),Z4722⟩,⟨⟨Z1181,Z7110,Z1181,Z1181⟩,(R Z2377 u102 102),Z3208,(R (R (R Z4869 u8 8) u42 42) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4962 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1216,(R (R Z7296 u16 16) u80 80),Z1216,Z1216⟩,(R Z2430 u103 103),Z3265⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z5490 u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1509,(R (R Z7489 u21 21) u85 85),Z1509,Z1509⟩,(R Z2642 u123 123),Z3874⟩,⟨⟨(R Z773 u80 80),(R (R Z6789 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z7678,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,(R Z2829 u183 183),Z4424⟩,⟨⟨Z1027,Z6974,Z1027,Z1027⟩,(R u44 Z2175 44),(R (R Z3099 u108 108) u123 123),(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5026 u42 42),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R (R (R Z7412 u16 16) u21 21) u80 80) u85 85),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,Z2464,Z3283⟩,⟨⟨(R u91 Z554 91),(R Z5724 u42 42),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1537,Z7519,Z1537,Z1537⟩,(R (R Z2673 u36 36) u180 180),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R (R Z909 u2 2) u146 146),Z6823,(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨(R u37 Z1879 37),Z7837,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2867,Z4542⟩,⟨⟨Z1107,Z7031,Z1107,Z1107⟩,(R u37 Z2278 37),(R u121 Z3149 121),(R (R (R Z4809 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨Z187,Z5190,Z187,Z187⟩,⟨(R u27 Z1395 27),(R (R Z7435 u16 16) u80 80),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u121 Z2532 121),(R Z3316 u120 120)⟩,⟨⟨Z665,(R Z5816 u42 42),Z665,Z665⟩,⟨(R u27 Z1571 27),(R (R Z7583 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u37 Z2703 37),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z932,(R (R Z6917 u16 16) u80 80),Z932,Z932⟩,(R u37 Z1970 37),(R u57 Z2915 57),Z4676⟩,⟨⟨Z1139,Z7083,Z1139,Z1139⟩,(R (R Z2353 u38 38) u174 174),Z3194,(R (R Z4854 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u38 38) u134 134),(R Z5384 u42 42),(R (R (R Z271 u8 8) u38 38) u134 134),(R (R (R Z271 u8 8) u38 38) u134 134)⟩,⟨(R u91 Z1429 91),(R (R Z7467 u16 16) u80 80),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2590 u98 98),Z3776⟩,⟨⟨Z706,(R (R Z6733 u16 16) u80 80),Z706,Z706⟩,⟨Z1641,(R (R Z7620 u21 21) u85 85),Z1641,Z1641⟩,(R (R Z2777 u38 38) u182 182),(R Z4176 u120 120)⟩,⟨⟨Z985,(R (R Z6945 u16 16) u80 80),Z985,Z985⟩,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R u121 Z2974 121),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z1193,Z7116,Z1193,Z1193⟩,Z2382,Z3219,(R (R (R Z4873 u8 8) u42 42) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1198 u85 85),Z7143,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R Z2406 u175 175),Z3246⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5405,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1477,(R (R Z7478 u16 16) u80 80),Z1477,Z1477⟩,Z2600,Z3828⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z6745,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1654,(R (R Z7626 u21 21) u85 85),Z1654,Z1654⟩,Z2788,Z4292⟩,⟨⟨Z1012,Z6955,Z1012,Z1012⟩,(R u121 Z2100 121),(R u121 Z2979 121),(R (R (R Z4747 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4988,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1229,(R (R Z7399 u16 16) u80 80),Z1229,Z1229⟩,(R u44 Z2436 44),Z3271⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5596,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1515,(R (R Z7496 u21 21) u85 85),Z1515,Z1515⟩,Z2649,Z3881⟩,⟨⟨(R u65 Z866 65),Z6797,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1814 u103 103),Z7782,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R Z2855 u103 103) u120 120),Z4460⟩,⟨⟨Z1032,Z6988,Z1032,Z1032⟩,(R (R Z2219 u108 108) u123 123),Z3105,(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5084 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1364 27),(R (R (R (R Z7419 u16 16) u21 21) u80 80) u85 85),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R (R Z2484 u80 80) u108 108),Z3296⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z5750,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1543,(R (R Z7567 u21 21) u85 85),Z1543,Z1543⟩,Z2683,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z918,(R (R Z6886 u16 16) u80 80),Z918,Z918⟩,(R u101 Z1898 101),Z2873,(R Z4588 u36 36)⟩,⟨⟨Z1112,(R (R (R (R Z7069 u16 16) u21 21) u80 80) u85 85),Z1112,Z1112⟩,(R u101 Z2310 101),Z3173,(R (R (R Z4816 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5348 u120 120),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u27 Z1401 27),(R (R Z7442 u16 16) u80 80),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u34 Z2560 34),Z3564⟩,⟨⟨(R u10 Z676 10),(R Z5869 u120 120),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1586 91),(R (R Z7599 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 Z2734 101),(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),(R (R Z6932 u16 16) u80 80),(R u27 Z945 27),(R u27 Z945 27)⟩,Z2011,(R u121 Z2939 121),(R Z4696 u120 120)⟩,⟨⟨(R Z1144 u85 85),Z7094,(R Z1144 u85 85),(R Z1144 u85 85)⟩,Z2359,Z3200,(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4901 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1203,Z7150,Z1203,Z1203⟩,Z2412,Z3257⟩,⟨⟨(R (R Z322 u8 8) u135 135),Z5431,(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7482 u16 16) u80 80),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2623,Z3858⟩,⟨⟨Z761,(R (R (R (R Z6780 u16 16) u21 21) u80 80) u85 85),Z761,Z761⟩,⟨(R Z1658 u80 80),(R (R Z7632 u21 21) u85 85),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R (R Z2803 u102 102) u120 120),Z4312⟩,⟨⟨Z1016,(R (R Z6960 u21 21) u85 85),Z1016,Z1016⟩,Z2112,Z2998,(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5008 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z7405 u16 16) u80 80),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u44 Z2441 44),Z3275⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R Z5649 u120 120),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨Z1520,Z7501,Z1520,Z1520⟩,Z2656,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z894,(R (R Z6810 u21 21) u85 85),Z894,Z894⟩,⟨Z1854,Z7786,Z1854,Z1854⟩,Z2860,Z4512⟩,⟨⟨Z1036,Z7007,Z1036,Z1036⟩,(R u44 Z2230 44),(R u121 Z3132 121),(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5123 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1380 91),(R (R Z7425 u16 16) u80 80),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u57 Z2490 57),Z3303⟩,⟨⟨Z618,(R Z5789 u42 42),Z618,Z618⟩,⟨Z1548,(R (R Z7573 u21 21) u85 85),Z1548,Z1548⟩,Z2693,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨Z924,Z6892,Z924,Z924⟩,(R u101 Z1903 101),Z2877,Z4632⟩,⟨⟨Z1132,(R (R Z7074 u16 16) u80 80),Z1132,Z1132⟩,(R u101 Z2317 101),Z3181,(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5369 u120 120),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1422 91),(R (R Z7457 u16 16) u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2574,Z3579⟩,⟨⟨Z680,(R (R Z6718 u21 21) u85 85),Z680,Z680⟩,⟨(R u91 Z1596 91),(R (R Z7604 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2753,Z4080⟩,⟨⟨(R u91 Z970 91),(R (R Z6937 u16 16) u80 80),(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z2946,(R Z4712 u120 120)⟩,⟨⟨Z1148,(R (R Z7102 u21 21) u85 85),Z1148,Z1148⟩,Z2371,Z3204,(R (R (R Z4866 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4946,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1210,Z7168,Z1210,Z1210⟩,Z2420,(R Z3262 u123 123)⟩,⟨⟨Z343,Z5452,Z343,Z343⟩,⟨Z1504,(R (R Z7486 u16 16) u80 80),Z1504,Z1504⟩,Z2632,Z3862⟩,⟨⟨Z770,(R (R Z6785 u16 16) u80 80),Z770,Z770⟩,⟨Z1765,Z7657,Z1765,Z1765⟩,Z2811,Z4348⟩,⟨⟨Z1022,(R (R Z6966 u21 21) u85 85),Z1022,Z1022⟩,(R (R Z2168 u74 74) u98 98),Z3089,(R (R (R Z4780 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5023 u42 42),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1329 u25 25),(R (R Z7409 u16 16) u80 80),(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2449,Z3280⟩,⟨⟨(R u91 Z546 91),(R Z5719 u42 42),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1531,Z7507,Z1531,Z1531⟩,Z2665,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R (R Z904 u2 2) u146 146),(R (R Z6815 u21 21) u85 85),(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,⟨(R Z1867 u98 98),Z7807,(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2864,Z4536⟩,⟨⟨Z1041,Z7026,Z1041,Z1041⟩,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R u121 Z3142 121),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R Z5179 u120 120),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1390 91),(R (R Z7430 u16 16) u80 80),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2523 121),(R Z3312 u120 120)⟩,⟨⟨Z647,(R (R Z5811 u42 42) u120 120),Z647,Z647⟩,⟨(R u27 Z1558 27),(R (R Z7577 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2698 u120 120),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z929,Z6897,Z929,Z929⟩,(R u37 Z1961 37),Z2881,(R Z4660 u120 120)⟩,⟨⟨Z1136,(R (R Z7079 u16 16) u80 80),Z1136,Z1136⟩,Z2329,Z3187,(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,(R Z5381 u36 36),Z247,Z247⟩,⟨(R u91 Z1426 91),(R (R Z7464 u16 16) u80 80),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2585,Z3616⟩,⟨⟨(R u10 Z690 10),Z6728,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1621,(R (R Z7609 u21 21) u85 85),Z1621,Z1621⟩,Z2768,Z4132⟩,⟨⟨(R u91 Z979 91),(R (R Z6942 u16 16) u80 80),(R u91 Z979 91),(R u91 Z979 91)⟩,(R (R (R Z2058 u102 102) u103 103) u120 120),(R u57 Z2951 57),Z4724⟩,⟨⟨Z1182,Z7112,Z1182,Z1182⟩,(R Z2379 u102 102),Z3209,(R (R (R Z4870 u8 8) u42 42) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4964,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1219,(R (R Z7301 u16 16) u80 80),Z1219,Z1219⟩,(R Z2432 u103 103),Z3266⟩,⟨⟨(R Z352 u103 103),(R Z5532 u36 36),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1510,(R (R Z7490 u21 21) u85 85),Z1510,Z1510⟩,(R Z2644 u123 123),Z3875⟩,⟨⟨(R Z774 u80 80),(R (R Z6790 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1799,Z7679,Z1799,Z1799⟩,Z2845,Z4428⟩,⟨⟨Z1028,Z6977,Z1028,Z1028⟩,Z2207,(R Z3100 u123 123),(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5027 u42 42),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1355 u89 89),(R (R (R (R Z7414 u16 16) u21 21) u80 80) u85 85),(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2469,Z3284⟩,⟨⟨(R u91 Z555 91),(R Z5734 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1538,Z7533,Z1538,Z1538⟩,Z2676,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z910,Z6824,Z910,Z910⟩,⟨(R u37 Z1880 37),Z7839,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2869,Z4544⟩,⟨⟨Z1108,Z7032,Z1108,Z1108⟩,(R u37 Z2285 37),(R u121 Z3150 121),(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5274 u36 36),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u27 Z1396 27),(R (R Z7438 u16 16) u80 80),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2537,Z3339⟩,⟨⟨Z666,(R Z5853 u120 120),Z666,Z666⟩,⟨(R u27 Z1572 27),(R (R Z7584 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u37 Z2706 37),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z933,Z6920,Z933,Z933⟩,(R u37 Z1971 37),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z4680 u120 120)⟩,⟨⟨Z1140,Z7086,Z1140,Z1140⟩,(R (R (R Z2354 u38 38) u42 42) u174 174),Z3195,(R (R (R Z4855 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),(R Z5387 u42 42),(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R u91 Z1430 91),(R (R Z7474 u16 16) u80 80),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2591 u98 98),Z3780⟩,⟨⟨Z707,(R (R Z6735 u21 21) u85 85),Z707,Z707⟩,⟨Z1643,(R (R Z7621 u21 21) u85 85),Z1643,Z1643⟩,(R (R Z2778 u38 38) u182 182),Z4180⟩,⟨⟨Z1001,(R (R Z6946 u21 21) u85 85),Z1001,Z1001⟩,(R (R (R Z2062 u72 72) u103 103) u120 120),(R u121 Z2975 121),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z1194,Z7122,Z1194,Z1194⟩,Z2389,(R Z3233 u59 59),(R (R Z4882 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1199,Z7144,Z1199,Z1199⟩,(R Z2407 u175 175),Z3247⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z5408 u120 120),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7479 u16 16) u80 80),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R Z2616 u59 59),Z3829⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z6767,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z7627 u21 21) u85 85),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2797,Z4296⟩,⟨⟨Z1013,Z6956,Z1013,Z1013⟩,(R u121 Z2102 121),(R u121 Z2980 121),(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4993 u42 42),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1232,(R (R Z7400 u16 16) u80 80),Z1232,Z1232⟩,Z2437,Z3272⟩,⟨⟨(R u10 Z471 10),Z5601,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1516,(R (R Z7497 u21 21) u85 85),Z1516,Z1516⟩,Z2651,Z3883⟩,⟨⟨(R u65 Z872 65),Z6800,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1817 u103 103),Z7783,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z2856 u103 103) u120 120),Z4468⟩,⟨⟨Z1033,Z7003,Z1033,Z1033⟩,(R (R Z2220 u108 108) u123 123),(R u57 Z3106 57),(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5097,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1371 27),(R (R (R (R Z7420 u16 16) u21 21) u80 80) u85 85),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R Z2485 u80 80),Z3297⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R Z5753 u36 36) u42 42),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1544,(R (R Z7569 u21 21) u85 85),Z1544,Z1544⟩,Z2687,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z920,Z6887,Z920,Z920⟩,(R u101 Z1899 101),Z2874,(R Z4592 u42 42)⟩,⟨⟨Z1113,(R (R Z7070 u16 16) u80 80),Z1113,Z1113⟩,(R u101 Z2311 101),Z3174,(R (R (R Z4822 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z5363 u36 36),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u27 Z1403 27),(R (R Z7443 u16 16) u80 80),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2563,Z3566⟩,⟨⟨(R u10 Z677 10),(R Z5870 u120 120),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1590 91),(R (R Z7600 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2738 101),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),(R (R (R (R Z6933 u16 16) u21 21) u80 80) u85 85),(R u27 Z954 27),(R u27 Z954 27)⟩,Z2019,(R u121 Z2940 121),Z4700⟩,⟨⟨(R Z1145 u85 85),(R (R Z7095 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2365,Z3201,(R (R (R Z4861 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4902 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1205,Z7158,Z1205,Z1205⟩,Z2414,(R Z3258 u123 123)⟩,⟨⟨(R (R Z323 u8 8) u135 135),Z5432,(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨Z1500,(R (R Z7483 u16 16) u80 80),Z1500,Z1500⟩,Z2626,Z3859⟩,⟨⟨Z764,(R (R Z6781 u16 16) u80 80),Z764,Z764⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7640,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2804 u102 102),Z4320⟩,⟨⟨Z1018,(R (R Z6962 u21 21) u85 85),Z1018,Z1018⟩,(R (R Z2164 u98 98) u108 108),Z3052,(R (R (R Z4759 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5012 u36 36) u42 42),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z7406 u16 16) u80 80),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2443,Z3277⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),Z5661,(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨Z1527,Z7503,Z1527,Z1527⟩,Z2658,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z896,(R (R Z6812 u21 21) u85 85),Z896,Z896⟩,⟨Z1863,Z7791,Z1863,Z1863⟩,Z2861,Z4524⟩,⟨⟨Z1037,Z7008,Z1037,Z1037⟩,(R u44 Z2233 44),(R u121 Z3136 121),(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5174 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1381 91),(R (R Z7426 u16 16) u80 80),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u57 Z2499 57),Z3306⟩,⟨⟨Z621,(R Z5793 u42 42),Z621,Z621⟩,⟨Z1549,(R (R Z7574 u21 21) u85 85),Z1549,Z1549⟩,(R Z2694 u120 120),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨Z925,Z6893,Z925,Z925⟩,(R (R (R u101 Z1904 101) u102 102) u103 103),Z2878,(R Z4636 u120 120)⟩,⟨⟨Z1133,(R (R Z7076 u16 16) u80 80),Z1133,Z1133⟩,(R u101 Z2320 101),Z3182,(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5375 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1423 91),(R (R Z7458 u16 16) u80 80),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2578,Z3589⟩,⟨⟨Z681,Z6719,Z681,Z681⟩,⟨(R u91 Z1597 91),(R (R Z7606 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2755,Z4104⟩,⟨⟨(R u91 Z971 91),(R (R Z6938 u16 16) u80 80),(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R (R Z2035 u8 8) u38 38) u168 168),(R u57 Z2947 57),(R Z4716 u120 120)⟩,⟨⟨Z1158,(R (R Z7104 u21 21) u85 85),Z1158,Z1158⟩,Z2374,Z3206,(R (R (R Z4867 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4956 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1212,Z7172,Z1212,Z1212⟩,Z2421,(R Z3263 u123 123)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5462,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1505,(R (R Z7487 u16 16) u80 80),Z1505,Z1505⟩,Z2639,Z3864⟩,⟨⟨(R Z771 u80 80),(R (R Z6787 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),Z7663,(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,Z2813,(R Z4356 u120 120)⟩,⟨⟨Z1025,(R (R Z6967 u21 21) u85 85),Z1025,Z1025⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),Z3093,(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5024 u42 42),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1344,(R (R Z7410 u16 16) u80 80),Z1344,Z1344⟩,(R u44 Z2452 44),Z3281⟩,⟨⟨(R u91 Z548 91),(R (R Z5721 u42 42) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1534,Z7509,Z1534,Z1534⟩,(R (R Z2668 u36 36) u180 180),(R (R Z3988 u8 8) u72 72)⟩,⟨⟨(R (R Z906 u2 2) u146 146),(R (R Z6816 u21 21) u85 85),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R (R Z1868 u98 98) u108 108),Z7811,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z2865,(R Z4538 u120 120)⟩,⟨⟨Z1095,Z7028,Z1095,Z1095⟩,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R u121 Z3143 121),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R Z5187 u120 120),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7431 u16 16) u80 80),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u121 Z2525 121),(R Z3314 u120 120)⟩,⟨⟨Z648,(R (R Z5812 u42 42) u120 120),Z648,Z648⟩,⟨(R u27 Z1560 27),(R (R Z7579 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2699 u120 120),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨Z930,Z6898,Z930,Z930⟩,(R u37 Z1962 37),Z2884,Z4662⟩,⟨⟨Z1137,(R (R Z7080 u16 16) u80 80),Z1137,Z1137⟩,(R (R (R Z2350 u38 38) u42 42) u174 174),Z3192,(R (R (R Z4850 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R Z5382 u42 42),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u91 Z1427 91),(R (R Z7465 u16 16) u80 80),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2588 u98 98),Z3619⟩,⟨⟨Z691,Z6730,Z691,Z691⟩,⟨Z1628,(R (R Z7611 u21 21) u85 85),Z1628,Z1628⟩,Z2771,Z4144⟩,⟨⟨(R u91 Z980 91),(R (R Z6943 u16 16) u80 80),(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R (R Z2059 u72 72) u102 102) u103 103),(R u57 Z2953 57),Z4726⟩,⟨⟨Z1183,Z7113,Z1183,Z1183⟩,(R Z2380 u102 102),Z3210,(R (R (R Z4871 u8 8) u42 42) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4982 u42 42),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1223 u152 152),(R (R Z7304 u16 16) u80 80),(R Z1223 u152 152),(R Z1223 u152 152)⟩,(R Z2433 u103 103),Z3268⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z5542 u36 36) u42 42),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1511,(R (R Z7492 u21 21) u85 85),Z1511,Z1511⟩,(R Z2646 u123 123),Z3877⟩,⟨⟨(R Z775 u80 80),(R (R Z6791 u16 16) u80 80),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1801,Z7682,Z1801,Z1801⟩,Z2847,Z4448⟩,⟨⟨Z1029,Z6978,Z1029,Z1029⟩,Z2211,(R (R Z3101 u108 108) u123 123),(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5043 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R (R (R Z7415 u16 16) u21 21) u80 80) u85 85),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2475,Z3291⟩,⟨⟨(R u91 Z557 91),Z5735,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1539,Z7534,Z1539,Z1539⟩,Z2677,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z913,Z6870,Z913,Z913⟩,⟨(R u37 Z1881 37),Z7843,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2870,Z4546⟩,⟨⟨Z1109,Z7033,Z1109,Z1109⟩,(R u37 Z2291 37),Z3155,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5317 u36 36),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u27 Z1398 27),(R (R Z7439 u16 16) u80 80),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2541,Z3509⟩,⟨⟨Z669,Z5854,Z669,Z669⟩,⟨(R u91 Z1580 91),(R (R Z7585 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u37 Z2708 37),(R (R (R Z4034 u8 8) u72 72) u120 120)⟩,⟨⟨Z934,Z6926,Z934,Z934⟩,(R u37 Z1972 37),(R u121 Z2931 121),Z4684⟩,⟨⟨Z1141,Z7087,Z1141,Z1141⟩,(R (R (R Z2355 u38 38) u42 42) u174 174),Z3196,(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨Z290,(R Z5399 u120 120),Z290,Z290⟩,⟨Z1446,(R (R Z7475 u16 16) u80 80),Z1446,Z1446⟩,(R Z2592 u98 98),Z3783⟩,⟨⟨Z717,Z6737,Z717,Z717⟩,⟨Z1647,(R (R Z7622 u21 21) u85 85),Z1647,Z1647⟩,(R (R Z2779 u38 38) u182 182),Z4184⟩,⟨⟨Z1002,Z6947,Z1002,Z1002⟩,(R (R (R Z2086 u33 33) u42 42) u169 169),(R u121 Z2976 121),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨(R Z1195 u85 85),Z7124,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2392,Z3239,(R (R Z4886 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1201,Z7147,Z1201,Z1201⟩,Z2409,Z3251⟩,⟨⟨(R Z298 u102 102),Z5409,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7480 u16 16) u80 80),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R Z2620 u59 59),Z3830⟩,⟨⟨Z724,Z6775,Z724,Z724⟩,⟨(R Z1656 u80 80),(R (R Z7628 u21 21) u85 85),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R Z2800 u102 102) u120 120),(R Z4300 u120 120)⟩,⟨⟨Z1014,Z6958,Z1014,Z1014⟩,(R u121 Z2106 121),(R u121 Z2981 121),(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4998 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1249 u120 120),(R (R Z7402 u16 16) u80 80),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2438,Z3273⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),Z5606,(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨Z1518,(R (R Z7498 u21 21) u85 85),Z1518,Z1518⟩,Z2652,Z3884⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z6806 u21 21) u85 85),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1850,Z7784,Z1850,Z1850⟩,(R (R Z2857 u103 103) u120 120),Z4472⟩,⟨⟨Z1034,Z7004,Z1034,Z1034⟩,(R (R Z2221 u108 108) u123 123),(R u57 Z3112 57),(R (R (R Z4795 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5098 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R (R (R Z7421 u16 16) u21 21) u80 80) u85 85),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R (R Z2486 u80 80) u108 108),Z3300⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R Z5754 u36 36) u42 42),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1545,(R (R Z7570 u21 21) u85 85),Z1545,Z1545⟩,Z2688,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z921,(R (R Z6888 u21 21) u85 85),Z921,Z921⟩,(R u101 Z1901 101),Z2875,(R (R Z4608 u42 42) u120 120)⟩,⟨⟨Z1114,(R (R Z7071 u16 16) u80 80),Z1114,Z1114⟩,(R u101 Z2313 101),Z3178,(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5366,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1404 27),(R (R Z7455 u16 16) u80 80),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2568,Z3568⟩,⟨⟨(R u10 Z678 10),(R Z5871 u120 120),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1591 91),(R (R Z7602 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 Z2740 101),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),(R (R Z6934 u16 16) u80 80),(R u91 Z964 91),(R u91 Z964 91)⟩,(R (R (R Z2032 u36 36) u38 38) u168 168),(R u121 Z2942 121),Z4708⟩,⟨⟨(R Z1146 u85 85),(R (R Z7099 u21 21) u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,Z2367,Z3202,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4903 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1206,Z7159,Z1206,Z1206⟩,Z2415,(R Z3259 u123 123)⟩,⟨⟨(R (R Z324 u8 8) u135 135),Z5441,(R (R Z324 u8 8) u135 135),(R (R Z324 u8 8) u135 135)⟩,⟨Z1501,(R (R Z7484 u16 16) u80 80),Z1501,Z1501⟩,Z2627,Z3860⟩,⟨⟨Z765,(R (R Z6782 u16 16) u80 80),Z765,Z765⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7654,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R Z2805 u102 102) u120 120),Z4324⟩,⟨⟨Z1019,(R (R Z6963 u21 21) u85 85),Z1019,Z1019⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),(R u44 Z3069 44),(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R Z5021 u42 42),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z7407 u16 16) u80 80),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R u44 Z2446 44),Z3278⟩,⟨⟨(R u91 Z541 91),(R (R Z5708 u36 36) u42 42),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1528,Z7504,Z1528,Z1528⟩,Z2660,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z898,(R (R Z6813 u21 21) u85 85),Z898,Z898⟩,⟨(R (R Z1865 u98 98) u108 108),Z7796,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,Z2862,Z4526⟩,⟨⟨Z1038,Z7012,Z1038,Z1038⟩,(R u44 Z2242 44),(R u121 Z3137 121),(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5176,Z141,Z141⟩,⟨(R u91 Z1387 91),(R (R Z7428 u16 16) u80 80),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2516 121),Z3309⟩,⟨⟨(R Z640 u141 141),(R Z5799 u42 42),(R Z640 u141 141),(R Z640 u141 141)⟩,⟨Z1552,(R (R Z7575 u21 21) u85 85),Z1552,Z1552⟩,(R Z2695 u120 120),(R (R (R Z4016 u8 8) u42 42) u72 72)⟩,⟨⟨Z926,Z6895,Z926,Z926⟩,(R u37 Z1959 37),Z2879,Z4652⟩,⟨⟨Z1134,(R (R Z7077 u16 16) u80 80),Z1134,Z1134⟩,(R u101 Z2322 101),Z3184,(R (R (R Z4845 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z5378 u36 36) u120 120),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1424 91),(R (R Z7459 u16 16) u80 80),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2580,Z3614⟩,⟨⟨(R u10 Z688 10),Z6723,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1598 91),(R (R Z7607 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2764,(R Z4108 u120 120)⟩,⟨⟨(R u91 Z973 91),(R (R Z6940 u16 16) u80 80),(R u91 Z973 91),(R u91 Z973 91)⟩,(R (R (R Z2036 u8 8) u36 36) u168 168),(R u57 Z2948 57),(R Z4720 u120 120)⟩,⟨⟨Z1180,(R (R Z7105 u21 21) u85 85),Z1180,Z1180⟩,(R Z2376 u102 102),Z3207,(R (R (R Z4868 u8 8) u42 42) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4960,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1214,(R (R (R (R Z7294 u16 16) u21 21) u80 80) u85 85),Z1214,Z1214⟩,(R Z2429 u103 103),Z3264⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5464 u36 36) u42 42),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1507,(R (R Z7488 u16 16) u80 80),Z1507,Z1507⟩,(R Z2641 u123 123),Z3873⟩,⟨⟨(R Z772 u80 80),(R (R Z6788 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),Z7674,(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,Z2815,Z4364⟩,⟨⟨Z1026,(R (R Z6968 u21 21) u85 85),Z1026,Z1026⟩,Z2170,Z3096,(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5025 u42 42) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1351,(R (R (R (R Z7411 u16 16) u21 21) u80 80) u85 85),Z1351,Z1351⟩,Z2463,Z3282⟩,⟨⟨(R u91 Z550 91),(R Z5723 u42 42),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1536,Z7513,Z1536,Z1536⟩,(R (R Z2670 u36 36) u180 180),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R (R Z908 u2 2) u146 146),(R (R Z6817 u21 21) u85 85),(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R (R Z1870 u98 98) u108 108),Z7836,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,Z2866,(R Z4540 u120 120)⟩,⟨⟨Z1106,Z7029,Z1106,Z1106⟩,Z2276,(R u121 Z3144 121),(R (R Z4807 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,(R Z5189 u120 120),Z183,Z183⟩,⟨Z1394,(R (R Z7432 u16 16) u80 80),Z1394,Z1394⟩,(R u121 Z2529 121),(R Z3315 u120 120)⟩,⟨⟨Z650,(R (R Z5813 u42 42) u120 120),Z650,Z650⟩,⟨(R u27 Z1566 27),(R (R Z7580 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2700,(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z931,Z6899,Z931,Z931⟩,(R u37 Z1969 37),Z2885,Z4668⟩,⟨⟨Z1138,(R (R Z7081 u16 16) u80 80),Z1138,Z1138⟩,(R (R (R Z2351 u38 38) u42 42) u174 174),Z3193,(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R Z5383 u42 42),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u91 Z1428 91),(R (R Z7466 u16 16) u80 80),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2589,Z3620⟩,⟨⟨Z705,Z6732,Z705,Z705⟩,⟨(R Z1629 u16 16),(R (R Z7619 u21 21) u85 85),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R (R Z2776 u38 38) u182 182),(R Z4154 u42 42)⟩,⟨⟨(R u91 Z982 91),(R (R Z6944 u16 16) u80 80),(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R u121 Z2973 121),Z4730⟩,⟨⟨Z1184,Z7114,Z1184,Z1184⟩,(R Z2381 u102 102),Z3211,(R (R (R (R Z4872 u8 8) u42 42) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4985,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1227 u8 8) u152 152),(R (R Z7324 u21 21) u85 85),(R (R Z1227 u8 8) u152 152),(R (R Z1227 u8 8) u152 152)⟩,(R Z2434 u103 103),Z3269⟩,⟨⟨(R u65 Z447 65),(R (R Z5547 u36 36) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1512,(R (R Z7493 u21 21) u85 85),Z1512,Z1512⟩,Z2647,Z3879⟩,⟨⟨(R u1 Z833 1),(R (R Z6792 u16 16) u80 80),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1812 u103 103),Z7683,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2850,Z4452⟩,⟨⟨Z1030,Z6979,Z1030,Z1030⟩,Z2214,(R (R Z3102 u108 108) u123 123),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5048,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R (R (R Z7417 u16 16) u21 21) u80 80) u85 85),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R Z2482 u108 108),Z3293⟩,⟨⟨Z560,(R Z5747 u120 120),Z560,Z560⟩,⟨Z1540,Z7538,Z1540,Z1540⟩,Z2681,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z914,Z6875,Z914,Z914⟩,⟨(R u37 Z1885 37),Z7849,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2871,Z4548⟩,⟨⟨Z1110,Z7036,Z1110,Z1110⟩,(R u101 Z2304 101),Z3158,(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5330 u36 36),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u27 Z1399 27),(R (R Z7440 u16 16) u80 80),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u34 Z2553 34),Z3510⟩,⟨⟨Z670,(R Z5857 u120 120),Z670,Z670⟩,⟨(R u91 Z1584 91),(R (R Z7587 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u101 Z2729 101),(R (R (R Z4036 u8 8) u72 72) u120 120)⟩,⟨⟨Z935,Z6927,Z935,Z935⟩,(R u37 Z1973 37),(R u121 Z2932 121),Z4688⟩,⟨⟨(R Z1142 u85 85),Z7092,(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2356,Z3198,(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5403,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7476 u16 16) u80 80),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R Z2593 u98 98),Z3786⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z6740,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1650,(R (R Z7623 u21 21) u85 85),Z1650,Z1650⟩,Z2784,Z4256⟩,⟨⟨Z1005,Z6950,Z1005,Z1005⟩,(R u121 Z2093 121),(R u121 Z2977 121),(R (R (R Z4742 u8 8) u42 42) u72 72)⟩,⟨⟨(R Z1196 u85 85),Z7126,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R Z2403 u175 175),Z3241,(R (R Z4888 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19696 ok19696)
