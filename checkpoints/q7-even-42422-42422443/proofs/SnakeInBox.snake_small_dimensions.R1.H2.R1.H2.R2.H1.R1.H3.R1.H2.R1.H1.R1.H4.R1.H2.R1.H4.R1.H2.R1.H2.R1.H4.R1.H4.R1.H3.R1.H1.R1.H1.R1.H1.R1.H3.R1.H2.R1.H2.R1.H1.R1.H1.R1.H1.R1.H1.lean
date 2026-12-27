import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38853 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277089) (lf 122056126218266) (lf 57349)) (node (lf 88253503491431971867082756) (lf 1008913531397734458) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575395639430) (lf 7084324429206577840156) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117020816129425608) (lf 14899634270) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 774704907278172292) (lf 3195229) (lf 9445777888822361391136) (lf 774704907278172292)) (node (lf 4094009381) (lf 86871619387416) (lf 4094009381) (lf 4094009381)) (node (lf 122609976533143) (lf 1116985074618597416) (lf 122609976533143) (lf 122609976533143)) (node (lf 70926084153425) (lf 10737680392) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 32437673631771) (lf 11275427880) (lf 17180917820) (lf 32437673631771)) (node (lf 1098979476296319140) (lf 138550948364346) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825498701911) (lf 9298276011418640646208) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615707) (lf 7305631306099873546252) (lf 8389615707) (lf 8389615707))) (node (node (lf 88521357615255) (lf 1035935127148740636) (lf 88521357615255) (lf 88521357615255)) (node (lf 33538661785629) (lf 774702706307989528) (lf 33538661785629) (lf 33538661785629)) (node (lf 15369789603) (lf 1071933684510515212) (lf 15369789603) (lf 15369789603)) (node (lf 70926621089889) (lf 7674539167076483022862) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1138823) (lf 3440943) (lf 8560289133987883630618) (lf 1138823)) (node (lf 8412490009117514285188) (lf 1116998270033264704) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925339) (lf 900825489059872796) (lf 1925339) (lf 1925339)) (node (lf 1941613) (lf 17181892736) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3424615) (lf 114360215797796) (lf 1204243)) (node (lf 129753983254668) (lf 139648178307096) (lf 129753983254668) (lf 129753983254668)) (node (lf 1549291054145634328) (lf 1008916279237279788) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2023603) (lf 491528) (lf 2023603) (lf 2023603))) (node (node (lf 120409073901723) (lf 14362435670) (lf 140751448047696) (lf 120409073901723)) (node (lf 2023575) (lf 16913072252) (lf 2023575) (lf 2023575)) (node (lf 122610245099679) (lf 8265105231896812109908) (lf 122610245099679) (lf 122610245099679)) (node (lf 68726792364093) (lf 11812306956) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8191210140627843104918) (lf 1116979578335592478) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341871) (lf 837753101091291160) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132901) (lf 16577151002) (lf 130307766132901) (lf 130307766132901)) (node (lf 1157564759124410592) (lf 9445471634152094990350) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 2483134469) (lf 3277117) (lf 891800691847692320) (lf 2483134469)) (node (lf 1384489) (lf 1135023667417153620) (lf 1384489) (lf 1384489)) (node (lf 184724396580942) (lf 9371954881531346681884) (lf 184724396580942) (lf 184724396580942)) (node (lf 138554371817644) (lf 1112519965414375528) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 10182981046451145162756) (lf 3441009) (lf 9445732855025110859812) (lf 10182981046451145162756)) (node (lf 131404458745999) (lf 98967321215016) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832853147) (lf 9297996781644673400884) (lf 14832853147) (lf 14832853147)) (node (lf 7852564533) (lf 1044949469739221000) (lf 7852564533) (lf 7852564533))) (node (node (lf 51131384569883) (lf 17047249022) (lf 8191291226307494019142) (lf 51131384569883)) (node (lf 12953526441) (lf 16912449648) (lf 12953526441) (lf 12953526441)) (node (lf 53332689952801) (lf 1117019159479058534) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023726687) (lf 130851279847436) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 87046201075363972919820312) (lf 878300894926897196) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 11806492703664705601592) (lf 9150539907251877609496) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131407277777063) (lf 1062947929088426016) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227913) (lf 140747018862606) (lf 3227913) (lf 3227913)))) (node (node (node (lf 891803995751956615) (lf 3195211) (lf 9445624766435030515744) (lf 891803995751956615)) (node (lf 1044931881915957412) (lf 1117018065000661092) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14698569875) (lf 864783494948585512) (lf 14698569875) (lf 14698569875)) (node (lf 131407411994799) (lf 1152998479010824200) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1253401) (lf 3539325) (lf 999913478297469008) (lf 1253401)) (node (lf 434227) (lf 136350985551916) (lf 434227) (lf 434227)) (node (lf 139103322218715) (lf 1135017069743407162) (lf 139103322218715) (lf 139103322218715)) (node (lf 2040055) (lf 8559928838321111941132) (lf 2040055) (lf 2040055))) (node (node (lf 990879889489084556) (lf 810733704162213916) (lf 8781650092559614853200) (lf 990879889489084556)) (node (lf 35738222026805) (lf 6641539518842936737816) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025113761) (lf 130853897093128) (lf 123710025113761) (lf 123710025113761)) (node (lf 2105473) (lf 8707854071681992327180) (lf 2105473) (lf 2105473))) (node (node (lf 1008911880453079192) (lf 1135014320159031342) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1597507) (lf 9372062965723380514840) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 491571) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195157) (lf 7674584209669826576410) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155655) (lf 3227941) (lf 140747824168986) (lf 155655)) (node (lf 125905424130211) (lf 1135014320964337722) (lf 125905424130211) (lf 125905424130211)) (node (lf 127557309112518) (lf 9297933718055750565916) (lf 127557309112518) (lf 127557309112518)) (node (lf 1117020815994978472) (lf 16577790056) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 774704907278172292) (lf 3342685) (lf 936845490522816548) (lf 774704907278172292)) (node (lf 7315365933) (lf 98966247473176) (lf 7315365933) (lf 7315365933)) (node (lf 1108007568553853078) (lf 900818893063749676) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13577380161132188991568) (lf 1153009474127265800) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 50031738707987) (lf 13087637548) (lf 114362497499206) (lf 50031738707987)) (node (lf 1564857) (lf 123158187999296) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424664186958) (lf 1117009269243183188) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599003) (lf 8560009903114404757516) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521357582479) (lf 1116999920441557020) (lf 88521357582479) (lf 88521357582479)) (node (lf 95507501207548606221221916) (lf 7084360455804573614104) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8634112179769926238370) (lf 1152998479011700748) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 116061638510497148659695712) (lf 792721504877150222) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 1204363) (lf 3522869) (lf 9445777885523826507802) (lf 1204363)) (node (lf 1368103) (lf 1144021520621748288) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 9298023790048298139676) (lf 5436465223) (lf 5436465223)) (node (lf 68727060930605) (lf 1071965574978715718) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403111059) (lf 3178861) (lf 129753378816036) (lf 10403111059)) (node (lf 4228243471) (lf 102265050841116) (lf 4228243471) (lf 4228243471)) (node (lf 6376104027) (lf 7896161321232462676012) (lf 6376104027) (lf 6376104027)) (node (lf 1859795) (lf 13288128520) (lf 1859795) (lf 1859795))) (node (node (lf 8043618171440365453450) (lf 15033983072) (lf 130856648556636) (lf 8043618171440365453450)) (node (lf 3825639465) (lf 138552693194836) (lf 3825639465) (lf 3825639465)) (node (lf 1144037465621479582) (lf 9298185950421209350228) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 139105067180253) (lf 1062946278478807052) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1318945) (lf 878307491728326696) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 8265006119719660945432) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041039229092) (lf 1112479278651703328) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 1157563659344150720) (lf 999895883829723150) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1071944679626866720) (lf 1105927)) (node (lf 57727112224777) (lf 1144031966183538774) (lf 57727112224777) (lf 57727112224777)) (node (lf 184725470445649) (lf 9150620974244193681436) (lf 184725470445649) (lf 184725470445649)) (node (lf 62129856929895) (lf 693631310173929480) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2080579607) (lf 3506547) (lf 13288996934) (lf 2080579607)) (node (lf 1071961176731410574) (lf 116559507521576) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698569883) (lf 954873084245606452) (lf 14698569883) (lf 14698569883)) (node (lf 16712114357) (lf 1071978764487606280) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537319477261) (lf 878307490654584856) (lf 8560280150977884684358) (lf 33537319477261)) (node (lf 16711622825) (lf 139654889193596) (lf 16711622825) (lf 16711622825)) (node (lf 6510321697) (lf 1144052852273938544) (lf 6510321697) (lf 6510321697)) (node (lf 141304358985951) (lf 8191246158425383026700) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 106113677910173) (lf 109962706640940) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744817) (lf 963853890657894424) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266394310) (lf 11006271524) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178765) (lf 8781587005880947834894) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188972292462395396) (lf 3342667) (lf 8707800039481580060704) (lf 1188972292462395396)) (node (lf 3154485283) (lf 1135033563021803622) (lf 3154485283) (lf 3154485283)) (node (lf 134155184283858) (lf 1035937876733116456) (lf 134155184283858) (lf 134155184283858)) (node (lf 139654017663150) (lf 78069352218632) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 2214797321) (lf 3441023) (lf 1044956071641022556) (lf 2214797321)) (node (lf 1482931) (lf 116559910174766) (lf 1482931) (lf 1482931)) (node (lf 139103322218709) (lf 1116994970223247418) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034793) (lf 792718206208000012) (lf 8658034793) (lf 8658034793))) (node (node (lf 120957017759884) (lf 837755297094647836) (lf 8707863122861712195676) (lf 120957017759884)) (node (lf 33539064504365) (lf 9297870665461944008728) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345474209) (lf 9395658764) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023841345) (lf 8707863078881247084556) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 319523) (lf 954870335466537012) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 7822131141761518780444) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040680) (lf 135804450734140) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326229) (lf 11812421658) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548883) (lf 3424553) (lf 8117504225823265783834) (lf 548883)) (node (lf 125905692598437) (lf 963877535526600768) (lf 125905692598437) (lf 125905692598437)) (node (lf 745551) (lf 810733702350274588) (lf 745551) (lf 745551)) (node (lf 8255299691) (lf 16577822828) (lf 8255299691) (lf 8255299691))) (node (node (lf 1216014783430770703) (lf 3277151) (lf 1071953479344177188) (lf 1216014783430770703)) (node (lf 59926403915789) (lf 116558433779736) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167513) (lf 900822191598682156) (lf 5839167513) (lf 5839167513)) (node (lf 2023669) (lf 936838887815544840) (lf 2023669) (lf 2023669))) (node (node (lf 10404369013426366930962) (lf 12483387450) (lf 129755660517446) (lf 10404369013426366930962)) (node (lf 1564851) (lf 139650862661696) (lf 1564851) (lf 1564851)) (node (lf 105785658223678075989245982) (lf 1135030264822464608) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 17114816699) (lf 792723703766220812) (lf 17114816699) (lf 17114816699))) (node (node (lf 122608365609119) (lf 1144000076588236828) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564735) (lf 810731503327019032) (lf 1564735) (lf 1564735)) (node (lf 64328745951333) (lf 9529876494) (lf 64328745951333) (lf 64328745951333)) (node (lf 141304359002305) (lf 8781370833098833657870) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1597587) (lf 3506487) (lf 90170691190816) (lf 1597587)) (node (lf 6912598055) (lf 13423370352) (lf 6912598055) (lf 6912598055)) (node (lf 6375989319) (lf 1135017067730141212) (lf 6375989319) (lf 6375989319)) (node (lf 13429788193594314407980) (lf 1153057308252569680) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5704458259) (lf 3309933) (lf 8191291207615796346916) (lf 5704458259)) (node (lf 61027123585039) (lf 117658213859356) (lf 61027123585039) (lf 61027123585039)) (node (lf 6376087635) (lf 1144008871808729132) (lf 6376087635) (lf 6376087635)) (node (lf 2007157) (lf 15570108424) (lf 2007157) (lf 2007157))) (node (node (lf 18143888236557) (lf 1138800) (lf 130856782774366) (lf 18143888236557)) (node (lf 8120705081) (lf 136354475212896) (lf 8120705081) (lf 8120705081)) (node (lf 6510338141) (lf 9150593984532266614870) (lf 6510338141) (lf 6510338141)) (node (lf 139104664527069) (lf 990868890009960460) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 35736342749209) (lf 1008913530189774888) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325179) (lf 954873082366558232) (lf 17114325179) (lf 17114325179)) (node (lf 1099008067021611172) (lf 10738393120) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3260675) (lf 1044913185855340558) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 122056528871456) (lf 4764803079)) (node (lf 97318121824421) (lf 123158389456992) (lf 97318121824421) (lf 97318121824421)) (node (lf 1835217) (lf 9298275991627431346204) (lf 1835217) (lf 1835217)) (node (lf 69826572574767) (lf 9395339272) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268893331) (lf 3424633) (lf 15570698344) (lf 10268893331)) (node (lf 106114751783081) (lf 136350717116456) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725987057749) (lf 9298167918430513791028) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547861) (lf 5903597691702104670220) (lf 16443547861) (lf 16443547861))) (node (node (lf 6241361933) (lf 107212585173016) (lf 8781650087062056714310) (lf 6241361933)) (node (lf 4094124059) (lf 6641530511643681980440) (lf 4094124059) (lf 4094124059)) (node (lf 8657838161) (lf 76973799997448) (lf 8657838161) (lf 8657838161)) (node (lf 140204578824415) (lf 9445624755439914237964) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 106113677893785) (lf 1026927928967725100) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197695649) (lf 1008889886931681304) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870067985174806694) (lf 1112519960850972708) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293453) (lf 720660606801412122) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1171595) (lf 3260753) (lf 8560280130087163756576) (lf 1171595)) (node (lf 7181033507) (lf 138546787516483) (lf 7181033507) (lf 7181033507)) (node (lf 134155184283858) (lf 1144024267790204968) (lf 134155184283858) (lf 134155184283858)) (node (lf 70926084202605) (lf 999877188910170120) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 3825410057) (lf 10201686040) (lf 1071978768916922462) (lf 3825410057)) (node (lf 1482805) (lf 13423247412) (lf 1482805) (lf 1482805)) (node (lf 1135030266232520916) (lf 109964048597056) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141303956185273) (lf 7674539165976971395084) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 34636831121435) (lf 109961632899100) (lf 8781713150650979549278) (lf 34636831121435)) (node (lf 68723570860077) (lf 9150341748868272947224) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564941984) (lf 936847138179645452) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023743073) (lf 8781713105571002810380) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1017911383462019235) (lf 107214464221236) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12027664488512300269574) (lf 6641584557038233780252) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608659625) (lf 13960110160) (lf 128108608659625) (lf 128108608659625)) (node (lf 3244315) (lf 999895884635029530) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 8781587012478017601562) (lf 1138821)) (node (lf 125905692565637) (lf 1026927930309902400) (lf 125905692565637) (lf 125905692565637)) (node (lf 876635) (lf 7822257242551085383708) (lf 876635) (lf 876635)) (node (lf 16846266603) (lf 16577839214) (lf 16846266603) (lf 16846266603))) (node (node (lf 86871016292486) (lf 3391845) (lf 1044925280483246116) (lf 86871016292486)) (node (lf 130304007577741) (lf 126454038577176) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120967253) (lf 900825490133614636) (lf 8120967253) (lf 8120967253)) (node (lf 2007219) (lf 1071946878649925640) (lf 2007219) (lf 2007219))) (node (node (lf 120407060603027) (lf 13087801408) (lf 122059750096976) (lf 120407060603027)) (node (lf 1564823) (lf 15302459492) (lf 1564823) (lf 1564823)) (node (lf 140202833862871) (lf 126457259884646) (lf 140202833862871) (lf 140202833862871)) (node (lf 2072701) (lf 7674584201973245181964) (lf 2072701) (lf 2072701))) (node (node (lf 122606218043535) (lf 864777999202385950) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523358271) (lf 7084387477402337886232) (lf 8523358271) (lf 8523358271)) (node (lf 130307766132963) (lf 1153019920428040206) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304224751841) (lf 7674584203072756809742) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 872488965) (lf 3506491) (lf 891809493980594208) (lf 872488965)) (node (lf 15503515811) (lf 1008922871206674499) (lf 15503515811) (lf 15503515811)) (node (lf 6375989263) (lf 9298113862040845713436) (lf 6375989263) (lf 6375989263)) (node (lf 139104127639725) (lf 1044957166320730163) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5704491033) (lf 3285391) (lf 8781641061171104284708) (lf 5704491033)) (node (lf 105015240155279) (lf 138548935098396) (lf 105015240155279) (lf 105015240155279)) (node (lf 104576584825608357357961242) (lf 9371981913024715604014) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121131061) (lf 936857579513495560) (lf 8121131061) (lf 8121131061))) (node (node (lf 4093878299) (lf 16644595832) (lf 140753058660456) (lf 4093878299)) (node (lf 12953526453) (lf 136354743648356) (lf 12953526453) (lf 12953526453)) (node (lf 6510338129) (lf 1035953266137808996) (lf 6510338129) (lf 6510338129)) (node (lf 1153060609606910172) (lf 120955675049996) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 53328528777241) (lf 1116999921246863400) (lf 53328528777241) (lf 53328528777241)) (node (lf 9371810785588751483038) (lf 1144024266716463128) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 108203214782563847118569510) (lf 1112511164489383968) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3547567) (lf 122055320911886) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3260743) (lf 140748226822176) (lf 11208351879)) (node (lf 128104984289445) (lf 1144037459110920259) (lf 128104984289445) (lf 128104984289445)) (node (lf 14698586323) (lf 8265006123018195828766) (lf 14698586323) (lf 14698586323)) (node (lf 110621361578709332567834702) (lf 999876089398525960) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14429642899) (lf 3187075) (lf 936857585956028486) (lf 14429642899)) (node (lf 105564995961004) (lf 102266124582956) (lf 105564995961004) (lf 105564995961004)) (node (lf 12839492374438441861148) (lf 864793390553235514) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 991351) (lf 7305550241306580729868) (lf 991351) (lf 991351))) (node (node (lf 121506840682651) (lf 711654512359882780) (lf 8707854109065387671632) (lf 121506840682651)) (node (lf 104466155454618) (lf 7822122132363240767512) (lf 104466155454618) (lf 104466155454618)) (node (lf 123710025212113) (lf 108863664209928) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445881521099734106302) (lf 8781587004781436207116) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 864779649745649816) (lf 1144021519279570988) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1153027620231119008) (lf 9150620972045170425880) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 57731273498665) (lf 2023600) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244303) (lf 8191075029336124031002) (lf 3244303) (lf 3244303)))) (node (node (node (lf 147337511018500) (lf 3227993) (lf 8707863089876363362336) (lf 147337511018500)) (node (lf 1342130966965370924) (lf 1135043458626453624) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6376054855) (lf 1026913081534218280) (lf 6376054855) (lf 6376054855)) (node (lf 70926084202577) (lf 999883785980035080) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 12349284502) (lf 10469531676) (lf 14898937916) (lf 12349284502)) (node (lf 134702591025317) (lf 105565599039546) (lf 134702591025317) (lf 134702591025317)) (node (lf 1135030266232471708) (lf 1008911877164236864) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1121531563521933496) (lf 8707556834106585333772) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52229017165839) (lf 963856091493089308) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311925) (lf 900814493674995736) (lf 68723839311925) (lf 68723839311925)) (node (lf 6913040483) (lf 1044933529236733964) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590881) (lf 792718206342217742) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 29140078370853) (lf 878307492936286266) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007083520135) (lf 756690506821730332) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835899593) (lf 14765416540) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440927) (lf 1062934181703024666) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3326241) (lf 127553684439066) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1035935129162006586) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035271) (lf 900814493943431196) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425576) (lf 14899142750) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 85771370446980) (lf 3244381) (lf 8781713116566119088160) (lf 85771370446980)) (node (lf 3020201997) (lf 92369177608216) (lf 3020201997) (lf 3020201997)) (node (lf 1108007568553951430) (lf 1144006672785473576) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 111225898279995991999184976) (lf 936836688792256520) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 50029859676187) (lf 13087604776) (lf 990900775847247932) (lf 50029859676187)) (node (lf 134152566751396) (lf 13423345728) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332690001951) (lf 963886881912307796) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389615675) (lf 7674566187574735667212) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521357615247) (lf 85771236016156) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810925) (lf 9150359763266782461976) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772475619) (lf 1071933685114978316) (lf 15772475619) (lf 15772475619)) (node (lf 70926621089857) (lf 8191048001141289992206) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1204359) (lf 3391797) (lf 8707863086577828479002) (lf 1204359)) (node (lf 8412526037914533249156) (lf 1116999922857476160) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794187) (lf 7822284264148849655836) (lf 1794187) (lf 1794187)) (node (lf 62129722712109) (lf 936857586157355078) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 188435) (lf 3539303) (lf 120957285662756) (lf 188435)) (node (lf 1062946280693858444) (lf 92369446043676) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1549304248956272664) (lf 1035937877001551916) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2056419) (lf 108856349261832) (lf 2056419) (lf 2056419))) (node (node (lf 6862900449933387776138) (lf 14362894422) (lf 122060555403356) (lf 6862900449933387776138)) (node (lf 9076653869361316282518) (lf 17047289982) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699579551) (lf 9150548947436481200212) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792889672658419772) (lf 891809492638416908) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8191210140627843104910) (lf 1134993976845107230) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341855) (lf 9371783742546483036184) (lf 8523341855) (lf 8523341855)) (node (lf 134705812644005) (lf 891811142845382682) (lf 134705812644005) (lf 134705812644005)) (node (lf 1157564759124410560) (lf 11812323342) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 303109) (lf 3309885) (lf 990879885126238240) (lf 303109)) (node (lf 22542605918217) (lf 1144030866671910996) (lf 22542605918217) (lf 22542605918217)) (node (lf 184725470322766) (lf 1026906484464451612) (lf 184725470322766) (lf 184725470322766)) (node (lf 1135037413930598572) (lf 1071986465699643500) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10182981059645553180690) (lf 3457393) (lf 8781713118765142343716) (lf 10182981059645553180690)) (node (lf 855780697969049742) (lf 102265856147496) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14967070931) (lf 7822284277342989189172) (lf 14967070931) (lf 14967070931)) (node (lf 16980582645) (lf 1062963868517138440) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214830093) (lf 878287699444989976) (lf 8560226107782356140102) (lf 2214830093)) (node (lf 12953526425) (lf 17046683760) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329633) (lf 1144040757645934694) (lf 70925010329633) (lf 70925010329633)) (node (lf 115457138711704186634747966) (lf 140746884644876) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10625756967207516225564) (lf 837764093187670060) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 96718788228421268288241696) (lf 9298113859841822457880) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 128108608413863) (lf 1112518861070893088) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260681) (lf 8191246159524894654478) (lf 3260681) (lf 3260681)))) (node (node (node (lf 22541666164743) (lf 3244363) (lf 8117504229121800667168) (lf 22541666164743)) (node (lf 1044936279962468516) (lf 1135032463510175844) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8043744303020015894674) (lf 954873083440300072) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452463) (lf 693632409685573640) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214797335) (lf 3359103) (lf 1044949474571255888) (lf 2214797335)) (node (lf 483379) (lf 138550008840236) (lf 483379) (lf 483379)) (node (lf 123709890977949) (lf 1008908578629353530) (lf 123709890977949) (lf 123709890977949)) (node (lf 2089207) (lf 8707502790911056789516) (lf 2089207) (lf 2089207))) (node (node (lf 120957017759898) (lf 810733699330375708) (lf 9445732879214366670928) (lf 120957017759898)) (node (lf 35738222026797) (lf 7084261376612771282968) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345490593) (lf 135805658841096) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023841401) (lf 8781641047976964751372) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1008911880453062808) (lf 1144021519413788718) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 581699) (lf 9372080980121890029592) (lf 581699) (lf 581699)) (node (lf 62129454227497) (lf 1466428) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227925) (lf 8191093043734633545754) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286727) (lf 3309861) (lf 7674737332057157451802) (lf 286727)) (node (lf 125905692565667) (lf 1144021520219095098) (lf 125905692565667) (lf 125905692565667)) (node (lf 15570903238) (lf 6862999529118679597084) (lf 15570903238) (lf 15570903238)) (node (lf 1925227) (lf 15838576691) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3162463) (lf 990888686051360804) (lf 1171471)) (node (lf 7315234829) (lf 102264782405656) (lf 7315234829) (lf 7315234829)) (node (lf 9076798001593970114710) (lf 7822230229749414133804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007733) (lf 96768029392904) (lf 1007733) (lf 1007733))) (node (node (lf 10404224882845128286226) (lf 13087653934) (lf 120959567364166) (lf 10404224882845128286226)) (node (lf 1515687) (lf 12885819456) (lf 1515687) (lf 1515687)) (node (lf 105784551419033653416149022) (lf 1144031966519083094) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980598971) (lf 8707583855704349605900) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606352326807) (lf 1134992877333479452) (lf 122606352326807) (lf 122606352326807)) (node (lf 95509714830349899919622172) (lf 900818891721572376) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1876069) (lf 1153057303689166860) (lf 1876069) (lf 1876069)) (node (lf 116061638510497148122693696) (lf 720654009731645454) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1335435) (lf 3359031) (lf 8781713113267584204826) (lf 1335435)) (node (lf 3154452519) (lf 123158725681248) (lf 3154452519) (lf 3154452519)) (node (lf 6376005711) (lf 954873082634993692) (lf 6376005711) (lf 6376005711)) (node (lf 68726792429613) (lf 1112519963132674118) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161240211) (lf 3195245) (lf 130852890460196) (lf 14161240211)) (node (lf 7449600047) (lf 105563585773596) (lf 7449600047) (lf 7449600047)) (node (lf 6241869907) (lf 9150539918246993887276) (lf 6241869907) (lf 6241869907)) (node (lf 1859763) (lf 13959299080) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539877081226) (lf 15302418532) (lf 140752253354076) (lf 8043618172539877081226)) (node (lf 8120639541) (lf 14362214486) (lf 8120639541) (lf 8120639541)) (node (lf 1144037465621446814) (lf 1135023662652325972) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224719085) (lf 1071953477733564428) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 18144022470681) (lf 109962438205480) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114341567) (lf 8412580072309605793816) (lf 17114341567) (lf 17114341567)) (node (lf 1062977070778040484) (lf 135800423940128) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3162371) (lf 1044931880103510030) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 108862389141536) (lf 1006706695)) (node (lf 57728185999369) (lf 1026943873429831776) (lf 57728185999369) (lf 57728185999369)) (node (lf 15034097864) (lf 1116978477548830748) (lf 15034097864) (lf 15034097864)) (node (lf 69826572574827) (lf 720652908340805640) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5838675991) (lf 3252619) (lf 13960085584) (lf 5838675991)) (node (lf 1071961176664227982) (lf 123156577386536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16846119067) (lf 1008916279774150708) (lf 16846119067) (lf 16846119067)) (node (lf 16980549861) (lf 1071986461069115400) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129505521677) (lf 954870333587488792) (lf 8781641079862801956934) (lf 51129505521677)) (node (lf 16711622809) (lf 5829873772398985314328) (lf 16711622809) (lf 16711622809)) (node (lf 70925010313297) (lf 1466487) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358887647) (lf 8560181039900245147660) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 123705863954589) (lf 109964250415148) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744801) (lf 9150548914451132366872) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870068535266394278) (lf 12013830180) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195149) (lf 8781650056275731136526) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740061028098481635332) (lf 3178833) (lf 8781587015776552484896) (lf 9740061028098481635332)) (node (lf 3959808045) (lf 1144040762276560998) (lf 3959808045) (lf 3959808045)) (node (lf 14765695186) (lf 109962437984296) (lf 14765695186) (lf 14765695186)) (node (lf 139654017630382) (lf 9529573384) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 270361) (lf 3473791) (lf 1062970470150537308) (lf 270361)) (node (lf 1532083) (lf 11677859886) (lf 1532083) (lf 1532083)) (node (lf 123709890928797) (lf 1135009369001164858) (lf 123709890928797) (lf 123709890928797)) (node (lf 113643749955258445950943288) (lf 693631312455745548) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1302559) (lf 878304192388087836) (lf 8781650099156684619868) (lf 1302559)) (node (lf 33539064504349) (lf 8412471985918548705304) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345375905) (lf 12013633548) (lf 141302345375905) (lf 141302345375905)) (node (lf 70927023808625) (lf 8781650055176219508748) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11208532131) (lf 1008913530995081268) (lf 11208532131) (lf 11208532131)) (node (lf 1859779) (lf 7895918118056491204636) (lf 1859779) (lf 1859779)) (node (lf 13282196226605860028456) (lf 13289021510) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3227927) (lf 891809493577941018) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548899) (lf 3457321) (lf 8191291202118238208026) (lf 548899)) (node (lf 125906229469349) (lf 1008911878976176192) (lf 125906229469349) (lf 125906229469349)) (node (lf 876623) (lf 9297969746852769595420) (lf 876623) (lf 876623)) (node (lf 909419) (lf 15972810803) (lf 909419) (lf 909419))) (node (node (lf 9961593105864873598982) (lf 3318163) (lf 11006345252) (lf 9961593105864873598982)) (node (lf 59927477723149) (lf 117657945423896) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120967255) (lf 8264979109117012951084) (lf 8120967255) (lf 8120967255)) (node (lf 2056437) (lf 990882084149297160) (lf 2056437) (lf 2056437))) (node (node (lf 10404369013426501148690) (lf 12482797626) (lf 130855172161606) (lf 10404369013426501148690)) (node (lf 1466535) (lf 14228717652) (lf 1466535) (lf 1466535)) (node (lf 123710025195735) (lf 1035953272043389028) (lf 123710025195735) (lf 123710025195735)) (node (lf 16846250171) (lf 738667308729532428) (lf 16846250171) (lf 16846250171))) (node (node (lf 87421577519247) (lf 1144000075715338268) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592315) (lf 9150395792063801491480) (lf 4362592315) (lf 4362592315)) (node (lf 59930430971941) (lf 12013649934) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304358969569) (lf 792723703900438542) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1597603) (lf 3522871) (lf 7305649331493499338784) (lf 1597603)) (node (lf 11745435815) (lf 136352864755832) (lf 11745435815) (lf 11745435815)) (node (lf 7449731143) (lf 8412670146501176623132) (lf 7449731143) (lf 7449731143)) (node (lf 13429788191944845590572) (lf 1044956071842349148) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5704491027) (lf 3342701) (lf 8707800041680603316260) (lf 5704491027)) (node (lf 11142328850567594819598) (lf 125354795368476) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8255168603) (lf 8264979110216524578862) (lf 8255168603) (lf 8255168603)) (node (lf 8389599349) (lf 15838576648) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537319477275) (lf 917571) (lf 140752387571806) (lf 33537319477275)) (node (lf 3825541145) (lf 138553498501216) (lf 3825541145) (lf 3825541145)) (node (lf 53332690051153) (lf 1144031961552912470) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513900345131228) (lf 1044912086343712780) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 53328528793625) (lf 1026927928699289640) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819226783) (lf 1008916277895102488) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 16577200160) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 108861181181966) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 127554087092256) (lf 4764852231)) (node (lf 128104447402149) (lf 1117015862219309152) (lf 128104447402149) (lf 128104447402149)) (node (lf 15034097864) (lf 9372080982320913285148) (lf 15034097864) (lf 15034097864)) (node (lf 69826438324327) (lf 891789696731021320) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10671562903) (lf 3449251) (lf 15839133804) (lf 10671562903)) (node (lf 106114751766697) (lf 138549740404776) (lf 106114751766697) (lf 106114751766697)) (node (lf 68725718556701) (lf 9298185932829023305780) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443547829) (lf 792711609138135052) (lf 16443547829) (lf 16443547829))) (node (node (lf 6241624093) (lf 1116999920173121560) (lf 9445732873716808532038) (lf 6241624093)) (node (lf 8254890043) (lf 6862891440528599253016) (lf 8254890043) (lf 8254890043)) (node (lf 6510223393) (lf 12012978184) (lf 6510223393) (lf 6510223393)) (node (lf 140204578824383) (lf 8117504218126684389388) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 123705863938201) (lf 107213927350316) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197630113) (lf 9150593950447406153752) (lf 141300197630113) (lf 141300197630113)) (node (lf 1908841) (lf 1441843) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 87971265249306) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1269899) (lf 3293521) (lf 8781641058972081029152) (lf 1269899)) (node (lf 7181131811) (lf 138551552344176) (lf 7181131811) (lf 7181131811)) (node (lf 16376365269) (lf 954855487496159272) (lf 16376365269) (lf 16376365269)) (node (lf 62129856946257) (lf 10334978056) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101165808427158) (lf 10201096216) (lf 13288128572) (lf 101165808427158)) (node (lf 4094107701) (lf 123157382692916) (lf 4094107701) (lf 4094107701)) (node (lf 1008927827197329564) (lf 954868681635692608) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153058410315284712) (lf 8117261023746805940236) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 52229017165851) (lf 954848892238331932) (lf 9445795942803289505896) (lf 52229017165851)) (node (lf 68723570860061) (lf 6641602569237720039448) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746397716005126304) (lf 1112503466565697548) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 70927023743041) (lf 9445795892225754628108) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1351717) (lf 1116999922052169780) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 900812294920142876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835915977) (lf 13959618640) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277083) (lf 1044931880908816410) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 9445669799132769419290) (lf 1204357)) (node (lf 125906229436549) (lf 1035935129564659776) (lf 125906229436549) (lf 125906229436549)) (node (lf 1486246157188972610) (lf 8264979100320919928860) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16040943843) (lf 17180917811) (lf 16040943843) (lf 16040943843))) (node (node (lf 95667109314694) (lf 3457381) (lf 1062939679261163556) (lf 95667109314694)) (node (lf 130303739076749) (lf 10201464856) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510256153) (lf 9298023798844391161900) (lf 6510256153) (lf 6510256153)) (node (lf 2056439) (lf 1441800) (lf 2056439) (lf 2056439))) (node (node (lf 120409073885339) (lf 1638539) (lf 127557308317776) (lf 120409073885339)) (node (lf 2023615) (lf 15436677222) (lf 2023615) (lf 2023615)) (node (lf 123710025162911) (lf 1117019164847833190) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889492573) (lf 8117306059743079727116) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122608365592719) (lf 109961767116830) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341807) (lf 900822190256504856) (lf 4228341807) (lf 4228341807)) (node (lf 128108474425509) (lf 10335182874) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304224751809) (lf 8191093037137563779086) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 73733) (lf 3178813) (lf 936845490254381088) (lf 73733)) (node (lf 11745419399) (lf 1008922877850550356) (lf 11745419399) (lf 11745419399)) (node (lf 7449731087) (lf 1008892085954936860) (lf 7449731087) (lf 7449731087)) (node (lf 139104127590573) (lf 1044957167327445086) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5704687641) (lf 3309935) (lf 9445723847825856102436) (lf 5704687641)) (node (lf 131404458762415) (lf 139648446742556) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967087323) (lf 7084387492795500675124) (lf 14967087323) (lf 14967087323)) (node (lf 8389566565) (lf 999907975236206600) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241361947) (lf 16912572540) (lf 130857722298476) (lf 6241361947)) (node (lf 12416622761) (lf 15435956326) (lf 12416622761) (lf 12416622761)) (node (lf 8657838175) (lf 9150621013826612281444) (lf 8657838175) (lf 8657838175)) (node (lf 1139548161054703836) (lf 122055186694156) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 53330676293657) (lf 1135014319756378152) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 7896161310237346398232) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 1044923081459916832) (lf 131407277777123) (lf 131407277777123)) (node (lf 3383707) (lf 127552879132686) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 8191246169420499304480) (lf 13355835527)) (node (lf 128105521160357) (lf 1144037463741677664) (lf 128105521160357) (lf 128105521160357)) (node (lf 14295916691) (lf 900814494748737576) (lf 14295916691) (lf 14295916691)) (node (lf 110620845065368920025317422) (lf 1044912086343319560) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671546503) (lf 3219847) (lf 999907980739330118) (lf 10671546503)) (node (lf 105564995961000) (lf 105564659515436) (lf 105564995961000) (lf 105564995961000)) (node (lf 12839492372788973043740) (lf 9298023806540972556346) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1040503) (lf 7674485122781442850828) (lf 1040503) (lf 1040503))) (node (node (lf 121506572230797) (lf 756690508633669660) (lf 9445723872015111913552) (lf 121506572230797)) (node (lf 137451705688242) (lf 7895909108658213191704) (lf 137451705688242) (lf 137451705688242)) (node (lf 141302345490653) (lf 120958292295688) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099733975230) (lf 9445669791436188024844) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1008894837821505688) (lf 878304193596047406) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1153027620231053472) (lf 1116976278525575192) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 66528037642343) (lf 120958090969139) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260687) (lf 8707583863400931000346) (lf 3260687) (lf 3260687)))) (node (node (node (lf 147337511141389) (lf 3277145) (lf 9445732852826087604256) (lf 147337511141389)) (node (lf 1342130966965354530) (lf 1144050657881211000) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 52232641372183) (lf 9150611973642008690728) (lf 52232641372183) (lf 52232641372183)) (node (lf 70926084186217) (lf 1044919782924828680) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 101165808427158) (lf 13087506460) (lf 15570108476) (lf 101165808427158)) (node (lf 101167217918116) (lf 13423296570) (lf 101167217918116) (lf 101167217918116)) (node (lf 1826911) (lf 9298167925027583557696) (lf 1826911) (lf 1826911)) (node (lf 1153058410315186360) (lf 8781343810401557757964) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 17044242358287) (lf 963877533110681628) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738221912093) (lf 7822194189957278826520) (lf 35738221912093) (lf 35738221912093)) (node (lf 7181492323) (lf 1112516660705427468) (lf 7181492323) (lf 7181492323)) (node (lf 70926889590849) (lf 693632411967373326) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 55528357437477) (lf 109963646165050) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035945575462789314) (lf 9150341751067296202780) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136904835899561) (lf 14764925020) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490079) (lf 108861986488346) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 286725) (lf 3178789) (lf 129752707727386) (lf 286725)) (node (lf 88255274414894044026257412) (lf 107214866874426) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127557309112518) (lf 8264916049926136627228) (lf 127557309112518) (lf 127557309112518)) (node (lf 1049465172316979368) (lf 16577708126) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 94567463469188) (lf 3277149) (lf 9445795903220870905888) (lf 94567463469188)) (node (lf 7315234853) (lf 94568200896536) (lf 7315234853) (lf 7315234853)) (node (lf 1108007568553951382) (lf 6862999537914772619308) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13577380161132323242088) (lf 999887084514967560) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 50031738724379) (lf 11543863340) (lf 1044943972181000252) (lf 50031738724379)) (node (lf 93696104730989123072213014) (lf 116561118134336) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701855) (lf 1008922878186094676) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114833147) (lf 8117288045344570212364) (lf 17114833147) (lf 17114833147))) (node (node (lf 105014166282395) (lf 107212853608476) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810909) (lf 9297933715856727310360) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504007331) (lf 1112519959240359948) (lf 15504007331) (lf 15504007331)) (node (lf 70926620958785) (lf 8559982882616152113166) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1335431) (lf 3424565) (lf 8781650062872800903194) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1135012668542779456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925259) (lf 8265006121918684200988) (lf 1925259) (lf 1925259)) (node (lf 68727060930661) (lf 1062958375723958342) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 221203) (lf 3211625) (lf 122056797306916) (lf 221203)) (node (lf 1433647) (lf 94568469331996) (lf 1433647) (lf 1433647)) (node (lf 1549304248956256280) (lf 109962706419756) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2056403) (lf 120952453562376) (lf 2056403) (lf 2056403))) (node (node (lf 8043492070650799079562) (lf 15033524320) (lf 127558113624156) (lf 8043492070650799079562)) (node (lf 1515577) (lf 123159530176596) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479638) (lf 1008922872280514644) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224768237) (lf 990888684440748044) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8191210140627843072142) (lf 1144001176099864606) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575611) (lf 900825488791437336) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079461) (lf 1071955127940530202) (lf 134706081079461) (lf 134706081079461)) (node (lf 1157564759124213952) (lf 891809492772634638) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11074117765) (lf 3326269) (lf 999887084515196960) (lf 11074117765)) (node (lf 57727112241161) (lf 117657073221718) (lf 57727112241161) (lf 57727112241161)) (node (lf 1513271053890756686) (lf 9150611967044938924060) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 138554371768492) (lf 1112519965682810988) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 10182981059645553131524) (lf 3482023) (lf 9445795905419894161444) (lf 10182981059645553131524)) (node (lf 1071961176731410598) (lf 105564391079976) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16846151899) (lf 8265006135112823734324) (lf 16846151899) (lf 16846151899)) (node (lf 16712114405) (lf 1071971067906097160) (lf 16712114405) (lf 16712114405))) (node (node (lf 4093911069) (lf 878294296514854936) (lf 8707800060372300988486) (lf 4093911069)) (node (lf 16711688377) (lf 138555109113976) (lf 16711688377) (lf 16711688377)) (node (lf 6510321745) (lf 1135043453861691504) (lf 6510321745) (lf 6510321745)) (node (lf 115457138711704186634616894) (lf 7674737324360576057356) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10625756967207516209176) (lf 878304193461829676) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11806492703664705568800) (lf 9371900836136794882072) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131407143526599) (lf 1112519960582537248) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293449) (lf 8117504219226196017166) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740061028098481635332) (lf 3260747) (lf 8191291205416773091360) (lf 9740061028098481635332)) (node (lf 1044936280432255142) (lf 126456924340326) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1744981) (lf 1008916278968844328) (lf 1744981) (lf 1744981)) (node (lf 139654017663206) (lf 720654007852449800) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1677910025) (lf 3383707) (lf 1071971072335528016) (lf 1677910025)) (node (lf 417827) (lf 139649520484396) (lf 417827) (lf 417827)) (node (lf 139103053766869) (lf 9298167921729048674362) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023655) (lf 9445372553860781031436) (lf 2023655) (lf 2023655))) (node (node (lf 990879889489084556) (lf 878300893853155356) (lf 8781713142954398154832) (lf 990879889489084556)) (node (lf 35738222026781) (lf 8264852997332330070040) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345474257) (lf 1112477078286237708) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023841393) (lf 9445723834631716569100) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1335331) (lf 878304193998700596) (lf 1335331) (lf 1335331)) (node (lf 680003) (lf 6641539521041959993372) (lf 680003) (lf 680003)) (node (lf 66527500738601) (lf 974908) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277077) (lf 8781388854094412939290) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548871) (lf 3326245) (lf 8191246166121964421146) (lf 548871)) (node (lf 99517413531813) (lf 109964250579008) (lf 99517413531813) (lf 99517413531813)) (node (lf 127557309112518) (lf 7084360458003596869660) (lf 127557309112518) (lf 127557309112518)) (node (lf 7449976939) (lf 15839158380) (lf 7449976939) (lf 7449976939))) (node (node (lf 1216014782356905990) (lf 3211615) (lf 999895885306118180) (lf 1216014782356905990)) (node (lf 33538124849165) (lf 105563317338136) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510272597) (lf 9297969755648862617644) (lf 6510272597) (lf 6510272597)) (node (lf 1007715) (lf 90163980304392) (lf 1007715) (lf 1007715))) (node (node (lf 10404368998033204142098) (lf 12080734260) (lf 122059079008326) (lf 10404368998033204142098)) (node (lf 1515671) (lf 136352327729216) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424664121374) (lf 123158725001312) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816747) (lf 8781370831999322030092) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014166282383) (lf 1134992876326379548) (lf 105014166282383) (lf 105014166282383)) (node (lf 95509714816837451367415836) (lf 7822230218754297856024) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 59930430972003) (lf 1112477078420455438) (lf 59930430972003) (lf 59930430972003)) (node (lf 141304359002361) (lf 87970459942926) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1597579) (lf 3408183) (lf 9445795899922336022554) (lf 1597579)) (node (lf 6912548903) (lf 126457260105830) (lf 6912548903) (lf 6912548903)) (node (lf 7449747535) (lf 109961632677916) (lf 7449747535) (lf 7449747535)) (node (lf 13429788193594314408036) (lf 1153057307581481030) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 945853788618670227) (lf 3244397) (lf 140748495257636) (lf 945853788618670227)) (node (lf 7449468943) (lf 13423050780) (lf 7449468943) (lf 7449468943)) (node (lf 8255152219) (lf 9150548925446248644652) (lf 8255152219) (lf 8255152219)) (node (lf 1728691) (lf 14764703752) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 15436177510) (lf 127558247841886) (lf 1286173)) (node (lf 4362543145) (lf 125359358771296) (lf 4362543145) (lf 4362543145)) (node (lf 1144036915530088606) (lf 1144030862041284692) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224719069) (lf 9395732492) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 35736342749213) (lf 109964250382376) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325103) (lf 864774698855563288) (lf 12819325103) (lf 12819325103)) (node (lf 1099005867797004452) (lf 10737836064) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3195139) (lf 9529950222) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 114359947362336) (lf 1543577607)) (node (lf 10920940896786378440740) (lf 123154631360608) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15034097864) (lf 1134992876326748188) (lf 15034097864) (lf 15034097864)) (node (lf 69826572574823) (lf 96766418583560) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5838725143) (lf 3375481) (lf 14765391964) (lf 5838725143)) (node (lf 97318524526761) (lf 125355600674856) (lf 97318524526761) (lf 97318524526761)) (node (lf 9224371956933029675162) (lf 1135017069340753972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549845) (lf 1153051255569743880) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384602653) (lf 963877532842246168) (lf 9445723866517553774662) (lf 51131384602653)) (node (lf 9150449853405299277976) (lf 6346382606463792283672) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332555735073) (lf 76969236594696) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358887615) (lf 8707754992490189996044) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123705863954585) (lf 1008900880973979692) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288670369) (lf 9298122867041077215256) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076843046387410583718) (lf 11006828580) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244301) (lf 9445732842930482954254) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188972293469052932) (lf 3211601) (lf 9445669802431304302624) (lf 1188972293469052932)) (node (lf 3959791651) (lf 136348770959472) (lf 3959791651) (lf 3959791651)) (node (lf 134155184283858) (lf 1117002670025932840) (lf 134155184283858) (lf 134155184283858)) (node (lf 1144045712696983726) (lf 891790796242665480) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 204809) (lf 3211649) (lf 1071977669405294684) (lf 204809)) (node (lf 1466531) (lf 102266661453876) (lf 1466531) (lf 1466531)) (node (lf 139103322218653) (lf 1144016568390123578) (lf 139103322218653) (lf 139103322218653)) (node (lf 141303956283625) (lf 84671790792716) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18144022454295) (lf 864776899690758172) (lf 9445732885811436437596) (lf 18144022454295)) (node (lf 68723570860085) (lf 8486258962213521129496) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564942032) (lf 9396215820) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023808609) (lf 8781695091172493295628) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15235063971) (lf 1026927929504596020) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 8264852999531353325596) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 16577511494) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162395) (lf 936845489851727898) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 9518817198302440767492) (lf 3162411) (lf 8560226083593100328986) (lf 9518817198302440767492)) (node (lf 125905424130181) (lf 1008911876090257472) (lf 125905424130181) (lf 125905424130181)) (node (lf 745539) (lf 7084387479601361141788) (lf 745539) (lf 745539)) (node (lf 16040960235) (lf 15973376110) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911367) (lf 3342687) (lf 891802890870947876) (lf 96217938911367)) (node (lf 97318390243469) (lf 123155503644696) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510272537) (lf 837764096207568940) (lf 6510272537) (lf 6510272537)) (node (lf 2007267) (lf 999889283538255880) (lf 2007267) (lf 2007267))) (node (node (lf 102815008792731) (lf 13087752250) (lf 140750776959046) (lf 102815008792731)) (node (lf 1466519) (lf 14362935382) (lf 1466519) (lf 1466519)) (node (lf 140202833862875) (lf 125357748256868) (lf 140202833862875) (lf 140202833862875)) (node (lf 16846119099) (lf 90169349013516) (lf 16846119099) (lf 16846119099))) (node (node (lf 105014032031887) (lf 1144021518205829148) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592303) (lf 9297969744653746339864) (lf 4362592303) (lf 4362592303)) (node (lf 64328745918501) (lf 9530433550) (lf 64328745918501) (lf 64328745918501)) (node (lf 141304358969537) (lf 738668408241160206) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 7674584212968361459744) (lf 7158066364012550996100)) (node (lf 15503532199) (lf 136352865214584) (lf 15503532199) (lf 15503532199)) (node (lf 5302181903) (lf 954848890426392604) (lf 5302181903) (lf 5302181903)) (node (lf 139104127639781) (lf 1112518865097424988) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5704687635) (lf 3211631) (lf 8191345250811324891172) (lf 5704687635)) (node (lf 97318524477583) (lf 10469900316) (lf 97318524477583) (lf 97318524477583)) (node (lf 6376087579) (lf 8486367060699206123566) (lf 6376087579) (lf 6376087579)) (node (lf 8121131109) (lf 15972810760) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129505521691) (lf 1597552) (lf 129757942218856) (lf 51129505521691)) (node (lf 8120639529) (lf 139653010145376) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329693) (lf 1135030259722092640) (lf 70925010329693) (lf 70925010329693)) (node (lf 1153060609606975724) (lf 108861046964236) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 53330676293663) (lf 1035935127954047016) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325167) (lf 109961364242456) (lf 17114325167) (lf 17114325167)) (node (lf 61029942616135) (lf 1112497970349654048) (lf 61029942616135) (lf 61029942616135)) (node (lf 3318163) (lf 114358739402766) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764917767) (lf 3211591) (lf 129753110380576) (lf 4764917767)) (node (lf 128104984289447) (lf 1117015865977405536) (lf 128104984289447) (lf 128104984289447)) (node (lf 6107586579) (lf 6641602572536254922782) (lf 6107586579) (lf 6107586579)) (node (lf 61030076833839) (lf 936825693675814920) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10268893319) (lf 3473785) (lf 15973351534) (lf 10268893319)) (node (lf 864788446912544936) (lf 139649252048936) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839492374438441861204) (lf 1144013269855240244) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443416757) (lf 639588116927201292) (lf 16443416757) (lf 16443416757))) (node (node (lf 51131384569869) (lf 1135014318682636312) (lf 9445777909713082318918) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 7084252369413516525592) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838113) (lf 1466376) (lf 8657838113) (lf 8657838113)) (node (lf 140203773386943) (lf 8191291194421656813580) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123708011454621) (lf 1116999921515298860) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194036617376) (lf 9371954879332323426328) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129454243941) (lf 1466544) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162383) (lf 7674566195271317061658) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1155085) (lf 3342673) (lf 9445723845626832846880) (lf 1155085)) (node (lf 1342104577880981538) (lf 139646433361987) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1761367) (lf 1008898683024703528) (lf 1761367) (lf 1761367)) (node (lf 70926084202601) (lf 891797393312530440) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10738671766) (lf 13087473688) (lf 13959299132) (lf 10738671766)) (node (lf 4094074917) (lf 12080513076) (lf 4094074917) (lf 4094074917)) (node (lf 1135030266232520860) (lf 9298113881832055013440) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445854497302812360888) (lf 8191048000041778364428) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 52229017165847) (lf 954848888547205148) (lf 9445804950002544263272) (lf 52229017165847)) (node (lf 35738221977645) (lf 6862963498122637312024) (lf 35738221977645) (lf 35738221977645)) (node (lf 1153045214564843680) (lf 1112510063635562508) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70927023611969) (lf 5903651735997144842254) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 24741763391523) (lf 1135014320561684532) (lf 24741763391523) (lf 24741763391523)) (node (lf 98531217821735768159698950) (lf 8412471988117571960860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915945) (lf 16577593424) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293467) (lf 10335256602) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 8191345245313766752282) (lf 1335429)) (node (lf 6641602578041397330052) (lf 105562445316160) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794243) (lf 9150422815860589019164) (lf 1794243) (lf 1794243)) (node (lf 16846282987) (lf 17181335680) (lf 16846282987) (lf 16846282987))) (node (node (lf 95668115988618) (lf 3359079) (lf 1071946878650122276) (lf 95668115988618)) (node (lf 96768634421388) (lf 136349643374616) (lf 96768634421388) (lf 96768634421388)) (node (lf 8120868889) (lf 954873083708735532) (lf 8120868889) (lf 8120868889)) (node (lf 2023651) (lf 120958090969096) (lf 2023651) (lf 2023651))) (node (node (lf 102815008776339) (lf 1638595) (lf 129756331606096) (lf 102815008776339)) (node (lf 1368215) (lf 1638512) (lf 1368215) (lf 1368215)) (node (lf 140202833862815) (lf 136352864600176) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889492541) (lf 8191093036038052151308) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 7010483411371519295630) (lf 954870333990141982) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341791) (lf 7822257240352062128152) (lf 4228341791) (lf 4228341791)) (node (lf 130307497681061) (lf 12013748250) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224555201) (lf 8707601871202370748430) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2483101701) (lf 3195197) (lf 999895885037682720) (lf 2483101701)) (node (lf 15503581351) (lf 116561319690324) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 9150593952646429409308) (lf 1712209) (lf 1712209)) (node (lf 138554371817700) (lf 1112518865231642718) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5704687645) (lf 3342703) (lf 8707863092075386617892) (lf 5704687645)) (node (lf 131403519221903) (lf 92369580261406) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832853203) (lf 900822192135553076) (lf 14832853203) (lf 14832853203)) (node (lf 8389566549) (lf 990906273405468680) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537051025421) (lf 16913031292) (lf 140753327095916) (lf 33537051025421)) (node (lf 12416622745) (lf 136354877866086) (lf 12416622745) (lf 12416622745)) (node (lf 6510338081) (lf 1117018059967430756) (lf 6510338081) (lf 6510338081)) (node (lf 1153060609204256988) (lf 127552744914956) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10625612834976808796184) (lf 1144021519011135528) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862567457) (lf 8265096191712208519192) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108608643271) (lf 1044923082466983968) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178761) (lf 129751902421006) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 8560181050895361425440) (lf 13355901063)) (node (lf 128105521225897) (lf 1035953271707844708) (lf 128105521225897) (lf 128105521225897)) (node (lf 14698602707) (lf 810740299420041256) (lf 14698602707) (lf 14698602707)) (node (lf 110621361578709332567638062) (lf 1062926485121237000) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14429708439) (lf 3375485) (lf 1044943977013116998) (lf 14429708439)) (node (lf 105564995944616) (lf 13423181868) (lf 105564995944616) (lf 105564995944616)) (node (lf 12839492374438441811996) (lf 954873084648259642) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 974951) (lf 8117206980551277395980) (lf 974951) (lf 974951))) (node (node (lf 121506840682637) (lf 878294296783290396) (lf 8560289163674697580624) (lf 121506840682637)) (node (lf 1126004372998078618) (lf 8264843990133075312664) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025212065) (lf 135804584968200) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445881518900173848766) (lf 8191345237617185357836) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8265006124671624773784) (lf 107214061568046) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9445602264933327044768) (lf 1134990677303492632) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 62129454243881) (lf 120958091190364) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326223) (lf 792723704705744922) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1206988891270258692) (lf 3490139) (lf 8707908125872637149216) (lf 1206988891270258692)) (node (lf 1342130966965370914) (lf 1144052856904466556) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 122609976631495) (lf 1035920280788975656) (lf 122609976631495) (lf 122609976631495)) (node (lf 62129722695761) (lf 1062934181702746120) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12349341849) (lf 10604339230) (lf 15838576700) (lf 12349341849)) (node (lf 1098979476296319140) (lf 123157785346106) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690034775) (lf 1116998268758130752) (lf 53332690034775) (lf 53332690034775)) (node (lf 2056315) (lf 720652910220017676) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915343) (lf 1008913529384468508) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311917) (lf 7895981166252251250712) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504023779) (lf 1062947927746248716) (lf 15504023779) (lf 15504023779)) (node (lf 70926889525345) (lf 84671925010446) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 55528894308389) (lf 109964250529850) (lf 55528894308389) (lf 55528894308389)) (node (lf 963880284776317062) (lf 6641602571436743295004) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108474212521) (lf 16577691740) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178785) (lf 114359544709146) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 130852219371546) (lf 548869)) (node (lf 95119098552483) (lf 1116999922454822970) (lf 95119098552483) (lf 95119098552483)) (node (lf 13960290502) (lf 774704905331245084) (lf 13960290502) (lf 13960290502)) (node (lf 1117020816129196200) (lf 15570722920) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 94568470126730) (lf 3293533) (lf 11812503588) (lf 94568470126730)) (node (lf 4094009357) (lf 95667712540696) (lf 4094009357) (lf 4094009357)) (node (lf 1108003719927611542) (lf 7084360466799689891884) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13577380161132323209296) (lf 1062937480237678600) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 50031738740763) (lf 11543273516) (lf 1044956066809086012) (lf 50031738740763)) (node (lf 1515699) (lf 117660629778496) (lf 1515699) (lf 1515699)) (node (lf 52232909938719) (lf 116561655234644) (lf 52232909938719) (lf 52232909938719)) (node (lf 16980599019) (lf 8191075021639542636556) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606352326811) (lf 1116978478823964700) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570745373) (lf 900815593186639896) (lf 68723570745373) (lf 68723570745373)) (node (lf 15772442787) (lf 1152998479011143692) (lf 15772442787) (lf 15772442787)) (node (lf 70926084087873) (lf 9445426598155821203470) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1597575) (lf 3473717) (lf 9445732849527552720922) (lf 1597575)) (node (lf 8412526040113757855876) (lf 1135014321366990912) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 128657491771530) (lf 864776897878818844) (lf 128657491771530) (lf 128657491771530)) (node (lf 62129722662957) (lf 1112518863621029958) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 679955) (lf 3309929) (lf 127554355527716) (lf 679955)) (node (lf 3154436111) (lf 98966515908636) (lf 3154436111) (lf 3154436111)) (node (lf 1794139) (lf 1117002670294368300) (lf 1794139) (lf 1794139)) (node (lf 2056371) (lf 127550328635400) (lf 2056371) (lf 2056371))) (node (node (lf 8043618172539944263818) (lf 15033172035) (lf 129757136912476) (lf 8043618172539944263818)) (node (lf 4362543157) (lf 136353669906516) (lf 4362543157) (lf 4362543157)) (node (lf 1008928926708973726) (lf 9150593983432754987092) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224768221) (lf 999895883695505420) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8191210140077751713934) (lf 878300894658461736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 7822284261949826400280) (lf 12953575599) (lf 12953575599)) (node (lf 1099008067021611234) (lf 1112519960179884058) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 1157564758855778496) (lf 936845489046421518) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 11007000709) (lf 3350935) (lf 1062937480237908000) (lf 11007000709)) (node (lf 31338833158153) (lf 117660831318102) (lf 31338833158153) (lf 31338833158153)) (node (lf 1513271053890756686) (lf 1035913683719208988) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1957999) (lf 639588113840177160) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645553180676) (lf 3391859) (lf 1441852) (lf 10182981059645553180676)) (node (lf 1071953480082833550) (lf 13423149096) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14967070875) (lf 9298023803242437673012) (lf 14967070875) (lf 14967070875)) (node (lf 16712114389) (lf 1062971565098647560) (lf 16712114389) (lf 16712114389))) (node (node (lf 6241394717) (lf 837753098071392280) (lf 8781587036667273412678) (lf 6241394717)) (node (lf 12416524441) (lf 139654620758136) (lf 12416524441) (lf 12416524441)) (node (lf 8657838173) (lf 1144050653250650224) (lf 8657838173) (lf 8657838173)) (node (lf 141304358985967) (lf 8117459182130410602508) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88521357631641) (lf 878307491996762156) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115691323553) (lf 8265105198911463276568) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143297191) (lf 1153057305031344160) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326217) (lf 8191291195521168441358) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188963496369373188) (lf 3293515) (lf 8560226086891635212320) (lf 1188963496369373188)) (node (lf 1044936280432255140) (lf 1117019164512288870) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 761941) (lf 1026930677478359080) (lf 761941) (lf 761941)) (node (lf 131407344877742) (lf 96766552817672) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1677910025) (lf 3408255) (lf 999920075367235676) (lf 1677910025)) (node (lf 417811) (lf 13423198254) (lf 417811) (lf 417811)) (node (lf 139103053766813) (lf 9298185936127558189114) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023639) (lf 5903651734897633214476) (lf 2023639) (lf 2023639))) (node (node (lf 120956816408716) (lf 837755301926486044) (lf 8560289170271767347292) (lf 120956816408716)) (node (lf 68723839311931) (lf 8412426949922274918424) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890896033) (lf 135799081762828) (lf 123709890896033) (lf 123709890896033)) (node (lf 70927023841377) (lf 8560289126291302236172) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 303139) (lf 878307492533633076) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 7084261378811794538524) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 2023484) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293461) (lf 9445471640749164757018) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286739) (lf 3375401) (lf 8560181047596826542106) (lf 286739)) (node (lf 95119098552453) (lf 954870336271843392) (lf 95119098552453) (lf 95119098552453)) (node (lf 15570960585) (lf 900818891990007836) (lf 15570960585) (lf 15570960585)) (node (lf 893035) (lf 15838666860) (lf 893035) (lf 893035))) (node (node (lf 1216014783430647814) (lf 3244383) (lf 1062946280089419812) (lf 1216014783430647814)) (node (lf 59927477723173) (lf 13423018008) (lf 59927477723173) (lf 59927477723173)) (node (lf 8120885333) (lf 7084387488397454164012) (lf 8120885333) (lf 8120885333)) (node (lf 111830139851395718072385586) (lf 11006148616) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404369013426501156891) (lf 13087703092) (lf 127556637229126) (lf 10404369013426501156891)) (node (lf 2023609) (lf 138551351017536) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424395685918) (lf 1117015866312949856) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114816731) (lf 9445453618654073847820) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606352326799) (lf 1135014318951071772) (lf 122606352326799) (lf 122606352326799)) (node (lf 95509714830349899516968988) (lf 8412526029114077249560) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 59930162520101) (lf 98415820636174) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304359002337) (lf 8560009904213916385294) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1335443) (lf 3424567) (lf 792723705108398112) (lf 1335443)) (node (lf 3154436131) (lf 13422911600) (lf 3154436131) (lf 3154436131)) (node (lf 5436465167) (lf 1117002669220626460) (lf 5436465167) (lf 5436465167)) (node (lf 13429734148749317144620) (lf 1044949474772582480) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1946361875) (lf 3260781) (lf 7674737337554715590692) (lf 1946361875)) (node (lf 61026049777679) (lf 116558702215196) (lf 61026049777679) (lf 61026049777679)) (node (lf 6241869851) (lf 9371954890327439704108) (lf 6241869851) (lf 6241869851)) (node (lf 9224480056518695862450) (lf 14898937864) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214830107) (lf 15436636262) (lf 129757271130206) (lf 2214830107)) (node (lf 4362543129) (lf 15033303136) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 9372081013107238862932) (lf 1843297) (lf 1843297)) (node (lf 141304224653533) (lf 891789696731414540) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 53328528793629) (lf 954870334661230632) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325087) (lf 9371810764144247308312) (lf 12819325087) (lf 12819325087)) (node (lf 1099008066820260004) (lf 12013797408) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227907) (lf 891790796243042318) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 120957017227296) (lf 2617319431)) (node (lf 10920940896786378440712) (lf 123152819290179) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1712328) (lf 1144000075715706908) (lf 1712328) (lf 1712328)) (node (lf 62129856897071) (lf 76969840574472) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 84023517438318590189256710) (lf 3408249) (lf 14899609694) (lf 84023517438318590189256710)) (node (lf 106114751783085) (lf 11275206696) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810525) (lf 8412670159695316156468) (lf 1810525) (lf 1810525)) (node (lf 16980549813) (lf 5682236762817187397644) (lf 16980549813) (lf 16980549813))) (node (node (lf 4093878285) (lf 1008913529116033048) (lf 8560289158177139441734) (lf 4093878285)) (node (lf 1531963) (lf 6420169582758764707864) (lf 1531963) (lf 1531963)) (node (lf 70925010313249) (lf 98415686025224) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358756543) (lf 8781541968785162420236) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123708011454623) (lf 1008913530458210348) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197695665) (lf 9371909843336049639448) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266164902) (lf 16577232932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260685) (lf 9445777878926756741134) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155211) (lf 3244369) (lf 8191345248612301635616) (lf 1155211)) (node (lf 7181131821) (lf 136352529055856) (lf 7181131821) (lf 7181131821)) (node (lf 16376307922) (lf 1135017068535447592) (lf 16376307922) (lf 16376307922)) (node (lf 62129856946281) (lf 936826793187459080) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2214797321) (lf 3309953) (lf 1044957171152650334) (lf 2214797321)) (node (lf 1466515) (lf 105565196386356) (lf 1466515) (lf 1466515)) (node (lf 139103053717661) (lf 954873085050912832) (lf 139103053717661) (lf 139103053717661)) (node (lf 136905641238713) (lf 7305604284502109274124) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 18144022454287) (lf 878307490923020316) (lf 8781713149551467921500) (lf 18144022454287)) (node (lf 33539064438813) (lf 756688307798474776) (lf 33539064438813) (lf 33539064438813)) (node (lf 1013431976714698912) (lf 16577036300) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70927023808577) (lf 9445777877827245113356) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15235080355) (lf 1035935128759353396) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504854511682) (lf 9150296715071022415900) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108608659657) (lf 13959299123) (lf 128108608659657) (lf 128108608659657)) (node (lf 3195163) (lf 990888685380272154) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 8707800036183045177370) (lf 1106053)) (node (lf 125906229502117) (lf 1008913531800387648) (lf 125906229502117) (lf 125906229502117)) (node (lf 876611) (lf 900822190524940316) (lf 876611) (lf 876611)) (node (lf 15906726115) (lf 15972884590) (lf 15906726115) (lf 15906726115))) (node (node (lf 783713206178758790) (lf 3514795) (lf 990882084149493796) (lf 783713206178758790)) (node (lf 130304007577765) (lf 125354526933016) (lf 130304007577765) (lf 130304007577765)) (node (lf 8120885273) (lf 9297996777246626889772) (lf 8120885273) (lf 8120885273)) (node (lf 2007251) (lf 1062939679260966920) (lf 2007251) (lf 2007251))) (node (node (lf 120407194837147) (lf 12886040640) (lf 120960238452816) (lf 120407194837147)) (node (lf 1564839) (lf 15034024032) (lf 1564839) (lf 1564839)) (node (lf 123710025195679) (lf 1117018065336205412) (lf 123710025195679) (lf 123710025195679)) (node (lf 9372081034554964132026) (lf 7305649320498383061004) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606218076303) (lf 878300893987373086) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592287) (lf 9371756720948718764056) (lf 4362592287) (lf 4362592287)) (node (lf 107598678076773038304280612) (lf 16577052686) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358772929) (lf 90169483231246) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1089541) (lf 3391803) (lf 11812470816) (lf 1089541)) (node (lf 11745419427) (lf 138551888470140) (lf 11745419427) (lf 11745419427)) (node (lf 7449862223) (lf 9150539909450900865052) (lf 7449862223) (lf 7449862223)) (node (lf 130307900350637) (lf 1153057309057876060) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 3557007385) (lf 3260783) (lf 8707854084876131860516) (lf 3557007385)) (node (lf 131403519221927) (lf 136349911810076) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107586587) (lf 9150620984139798331438) (lf 6107586587) (lf 6107586587)) (node (lf 8121131093) (lf 17180917768) (lf 8121131093) (lf 8121131093))) (node (node (lf 1946378253) (lf 16644137080) (lf 130857453863016) (lf 1946378253)) (node (lf 8120639513) (lf 15301738596) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051105) (lf 1144037459111051360) (lf 53332690051105) (lf 53332690051105)) (node (lf 1153060609606975708) (lf 114358605185036) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 35736342732825) (lf 107213658914856) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325151) (lf 1135017067461705752) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563847118798886) (lf 1112510064977739808) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326211) (lf 120955809267726) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134610055) (lf 3227975) (lf 130852622024736) (lf 10134610055)) (node (lf 101716705222821) (lf 1135030264486920288) (lf 101716705222821) (lf 101716705222821)) (node (lf 14430150867) (lf 6862963501421172195358) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291503) (lf 990868890009567240) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429659287) (lf 3539321) (lf 17181311104) (lf 14429659287)) (node (lf 97318457409704) (lf 98967589650476) (lf 97318457409704) (lf 97318457409704)) (node (lf 12839366271999406669852) (lf 8265006138411358617658) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9298276040562678857908) (lf 78074720927756) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88521223397517) (lf 1144021517937393688) (lf 8191345275000580702288) (lf 88521223397517)) (node (lf 138001528610971) (lf 900805697581842456) (lf 138001528610971) (lf 138001528610971)) (node (lf 70925010214945) (lf 2023432) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445881521099734106334) (lf 8707800028486463782924) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123708011454617) (lf 1135014320024813612) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027620231119024) (lf 1035911484695953432) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66527500755045) (lf 1441911) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211535) (lf 8117288053041151606810) (lf 3211535) (lf 3211535)))) (node (node (node (lf 147336437276676) (lf 3211609) (lf 8560289137286418513952) (lf 147336437276676)) (node (lf 1342130966160048162) (lf 139651063988336) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5839151175) (lf 8486529186987256873000) (lf 5839151175) (lf 5839151175)) (node (lf 62129856913489) (lf 936833390257324040) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101165808427158) (lf 10470121500) (lf 14764703804) (lf 101165808427158)) (node (lf 93091568025198314593337380) (lf 138550545711156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1135028616763703452) (lf 9371900858127027437632) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153058410315284664) (lf 8559982881516640485388) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 34636831121423) (lf 954870333855924252) (lf 9445804952201567518828) (lf 34636831121423)) (node (lf 35738221977629) (lf 7084324427007554584600) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214430625952) (lf 1112511163147206668) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70926889590897) (lf 6051225688587089690638) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 55528088969251) (lf 1144021519816441908) (lf 55528088969251) (lf 55528088969251)) (node (lf 127008023060679) (lf 8486258964412544385052) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608430249) (lf 14764703795) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326235) (lf 990876586591354906) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 9445723842328297963546) (lf 1597573)) (node (lf 8412526040113757855906) (lf 107215269527616) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925315) (lf 9297996768450533867548) (lf 1925315) (lf 1925315)) (node (lf 1126030764565946594) (lf 17180917879) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 783713206178758790) (lf 3408231) (lf 108862657576996) (lf 783713206178758790)) (node (lf 129754184655012) (lf 138548666662936) (lf 129754184655012) (lf 129754184655012)) (node (lf 8120967193) (lf 963880282963492908) (lf 8120967193) (lf 8120967193)) (node (lf 2023635) (lf 130853695766536) (lf 2023635) (lf 2023635))) (node (node (lf 120407194820755) (lf 14228676692) (lf 130855843250256) (lf 120407194820755)) (node (lf 2023591) (lf 16644636792) (lf 2023591) (lf 2023591)) (node (lf 140202699612375) (lf 138551887888496) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889361469) (lf 8781388846397831544844) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8191075032088930599054) (lf 1008893187278503966) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228243487) (lf 8264979098121896673304) (lf 4228243487) (lf 4228243487)) (node (lf 134706081112293) (lf 10335739930) (lf 134706081112293) (lf 134706081112293)) (node (lf 141303956119745) (lf 8781388847497343172622) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 106501) (lf 3244349) (lf 10737909792) (lf 106501)) (node (lf 8486285992611741450374) (lf 1117009268907638868) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1513271053890756686) (lf 9298167905236374257692) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 130307833233580) (lf 1112519964743286878) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10182836931263069306884) (lf 3375473) (lf 8781650068370359042084) (lf 10182836931263069306884)) (node (lf 131403384938639) (lf 10604118046) (lf 131403384938639) (lf 131403384938639)) (node (lf 16846135515) (lf 8264979113515059462196) (lf 16846135515) (lf 16846135515)) (node (lf 8389566517) (lf 999913472794427400) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237069837) (lf 17046790270) (lf 140753461313646) (lf 51129237069837)) (node (lf 16711622837) (lf 16643981424) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329681) (lf 1135032458745348196) (lf 70925010329681) (lf 70925010329681)) (node (lf 2089087) (lf 129751768203276) (lf 2089087) (lf 2089087))) (node (node (lf 10625756950164884652056) (lf 810742495423397932) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11806208975238779568160) (lf 8412670144302153367576) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 131407277777095) (lf 1112516662047604768) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211529) (lf 130851414065166) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 8781541979780278698016) (lf 13356032135)) (node (lf 828759099802173604) (lf 125357412712548) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14430134419) (lf 900822191330246696) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332299202606) (lf 1071933684510195720) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14429642887) (lf 3416479) (lf 990906279042711632) (lf 14429642887)) (node (lf 1466419) (lf 11543642156) (lf 1466419) (lf 1466419)) (node (lf 123709890978005) (lf 109963645943866) (lf 123709890978005) (lf 123709890978005)) (node (lf 974935) (lf 8190993956846249820172) (lf 974935) (lf 974935))) (node (node (lf 87971467575436) (lf 878296495806578716) (lf 8707863116264642429008) (lf 87971467575436)) (node (lf 137451504287898) (lf 702645112269930520) (lf 137451504287898) (lf 137451504287898)) (node (lf 141302345490641) (lf 135805524606984) (lf 141302345490641) (lf 141302345490641)) (node (lf 9408965512754617893054) (lf 8560280119092047478796) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1008911880453079196) (lf 1116999921649516590) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1153027619828400288) (lf 1143997876692451352) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66527500754985) (lf 135805659381870) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178773) (lf 90170288537626) (lf 3178773) (lf 3178773)))) (node (node (node (lf 95118293049477) (lf 3178845) (lf 8781695102167609573408) (lf 95118293049477)) (node (lf 1417261) (lf 85772107743256) (lf 1417261) (lf 1417261)) (node (lf 118211661586583) (lf 9150620980841263448104) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926084186193) (lf 1071941381091704840) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1269787) (lf 13087522846) (lf 15972810812) (lf 1269787)) (node (lf 134152768102578) (lf 12483166266) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332690034719) (lf 1144019866925006912) (lf 53332690034719) (lf 53332690034719)) (node (lf 8523849851) (lf 87970325725196) (lf 8523849851) (lf 8523849851))) (node (node (lf 86441664369572614550798358) (lf 1026927927893983260) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311901) (lf 8412490000317058220056) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772459235) (lf 1112518859728715788) (lf 15772459235) (lf 15772459235)) (node (lf 70926889525313) (lf 7305604285601620901902) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 55528894341157) (lf 954870335869190202) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035937878814244998) (lf 6862963500321660567580) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835670185) (lf 14898937907) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211553) (lf 120956614574106) (lf 3211553) (lf 3211553)))))))
set_option maxRecDepth 524288 in
private def p38853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f1c916499f9242435c47384230a523ea44cf89990eea2692490c8e7084624840d4807300de3ba4783855b02c1239e8ff83550352239c908922112761e3c7f752218352239c908835524421e3c2af8fa9134548861aa893b21ae1b8c5e39221126d48767d48fef0ab20e8c0b0896ca3ff239c0d49211245a245a7f7c1a9243a15da5e3c34b235924862948ee8833b01cc03883a901ba0672473d231122d0d561aa892511ce2f1c49088f0978f3ba4473835503522f1a774c1a900e601c40cf924c924301c40d48073036623f41d4819d01ba12544904bc7868603dc016802b0032008406b8bc691cf0d540d48925122e48bc0dd925311e2239606980f686ab0d54924891686ab0d540d483da906f0f7418c80f68e8b125c4904355a4920d5448b43a380e601bc4728ee902963fba1aac7970ec249540d4807300de23f449f924b1f521b6c1d186ff0ab61d1447388df106e05948ff88f712220dcc171810106a9495e1718354a4ab49240d4807300e2067c28d92551242245c1d4879f033a24dc069849711e149560d492492482245a929c07300e2493e1868309033949060398071248149269279249035201cc03788fd24a223c40db816511ed494603981a900e2034c0ce8f25861203da472c131026a3c92471c8e511c5493e92483bb035201cc037816b02c23c1a8fbd1f707814926924855b21ae1dfc4985249a492493647e8fa980e601c49258ff102de3ea2925c07300e205cc0bc8f78a49306a403980712422067c2ad90d70ed224fa923c6e106921bd2922c4b502fa0432921c0a5021949061d483dd061a067291fc10d247b466c3e451d38bfe474a91dc0dd2473115c2435237807e01da91ac85711961f62919c88b11b221aa427c84f10a22382918c1a900e600b40158019004201c4917819f0a460edc0ce8bc7124a06ec478522f91fa06d4492522d91fa06c4478482591a6209241ac8e5106948ae1d982c2a43b13b4783c8f7243a23f2768c07300e201bc7838ee702fa3b42914c917126e1dbc49f484b846a17321dfc84b077d48961d3922485fb1b2c1a082e904260bf2913c5990d5d47d6370834923e9489611982d10585488e37085fb0de929b637091f4949b08cc1654a218d4a1cda50ec3b50ccd284e5098a4d14da1e1450e4a139442488c3c08a12a4471e0c3c28a4ca353093418291a9101d475e0bf830523ae1fe28c5c1531de520a61d8918a8f731ee44145221922e1e0c498521f8dc61c143ab521d835a245a90dc96d0f06260a90cc13b1fa547c627681d523e1485e17483390d9e0bfa90ac5e7145d484e49d877b122d204e4628812a42301cc038851d033d462e03982eb2315483e42688d191a62342906c6cb0e6d0c0e1748302a3ff01cc17591fea4171c1439a520985d20ce417f41a39046233a0cfc19f0632068a903c1bf240b1f2c46d87fea3df0edc8f74fd986a23f62901c6cf0e6d48063dc884ea3ff0e941ac51ef80e601c406e91eea3fb1b8436291f906161bd28fdc6e10d920cfc37a51f98afa17328fbc84b1047237c411482b8e221d6a3ddc7bb10560c12408c84d11a6204244ec8e5113947d636186f49187231446151f38d4e0c8a8f8c07300de0582529c7050e6d2886510878714a547be29181a6a3db0bac37187110d5d0c0617483009e530a0c1428f289e23423c1458f10a3d72274472880ea3d30a2c307863085931c143ac42c7858e0c5c16451e783d608fa3f2c8b90fc9479622b846ea3c71304092473d830a060409482eb06b61a6c19142fb85d20bea39cc73d0d261ce28f0c2eb0e160d7a8efc6e10d8a2f2a8e5c2eb06b116c61ca83c5060a46a442445ab8dc2472a1efc6e5047216142e540fd8b561a542d840f581fa0c3407a43db87be0c241ed51dd8e5e1ea427883490d8e1be26a2c309062e098a67eccfd1a8a1da46a348a7868e09921e4c3cf07920c8a3dac7b5114d0216037829b008a02128edc34104ca476618b83d690430d1437d42b385660c1441091d791a620ba1ffc3e707fd475637091d386921bea452c341068e0782239c5eb1156236c452446b88d61a5c23951d18d261a9423451cf852a0212133c2350b9d0986130830b04cd2f2e1a486f8978f034c0688527084600d25e0cbc717822f2c2468bd2a39b0d2c37d51cb86961be25e3cbbb178e123c5de4bbb892612645dd4bc597c22f3c2478bc4a39301c404d51c7847a15f42e551c58d8a1bca8e1c06f0109205646c8814a3830ce41ec51bf8f9e46f645c8884a37700f41248068903b1ed440e51b98c2a109a405c893101546de26186aea36b1cc435751b38c2a18fa40bc8db102d465e8cb8816a363131c21351938082464c03c51af80a201a28d6c6c30ded46ae46f88c690a7236442951a991ca20aa8d3c0e9037d469640a88d90f91468e029808ea3230edc3829190a343104c13b519f8f92467646c87d4a33723643f651998fde465e46d87d6a32b22c444987d0a327080c3e68809919620228c8c6e30a3a1e3c3ad518f8dca08d4191518d8762462e388835ca313082410a80349a831b8c3318c81847a174263fcc811a82178c63f4c818baa176464051878baa34728c2c2350b95460e2ea85790b2d460619382e103fe0dd417b517f84ba0954191517d80ba10028bdc32706c20f028bcc5790b6d2e4e103820f00690cbe193832f1725) (ReplayFast.packedGroup 6 0x1bd2379c6e10de51d76371875c815b0bbc05642ff85d20bfa2e6c6e50b9932063728c808ba31b942e845c98dca1722360c6c12301461637291848b971b942e545cf8dca173a1fec3e707f916261f5858883e30bb40f8409980e20262041c06f0105120e373848289171b9c24544858dce1212244c6e709111a86350925ca3bf17ec8ef53478cba143445bc8b7112322e4448523f826e029491f807ca68b03b49a1c0390096019c3e587bea6831d046a35307897e4c1a99fc6e9167d4cf623c841b07e2218446d8854a6770ad48f3409780e2060c8f181df004602a41e383cd012e4ce615a83229177224c45d53378e8219728ffc4bb0aba47fa99ac2bd0ccd1f2e46d87caa667014c1f187bf0fae21540338069011a023c1f880cb073e08ac99247cb8f964cba998c7bf0fae019c04680e102d6076a997c28b00f14cb61e382bb05b549960379264a6570a2c03d53298f924c82993c60d0cb94c9692a806726470ccc8d45321851601f298fc4bb0aba149a988c03b262147ae8f5824ca63b1244033531b8b262c6298bc039262d4c66076887500ce1f1e42387c6a62f01dc3e9c7d3108e21d4221531590da4bfc03b531380ee1f2c46d87bf262303b4033530f8aca1142986c72109b14c2e0289254a357014497442bf860a1a3c8d5882c844f096c191421f844e007410f409b80e2016415f809aa613064c1915307897a1aba96ac00f02214a969528431086645827eacfd502924b527eacf03027a3f52969c27910a320743fa4833860a214441947ef91b61fba400d2d3100122169698884a60b1ffc0e253038dda1ea2302c4070c09324e1a88c929dfb4c0c77e8eeb026a3cc2981d3030262052c7fb5303a08604fc7e853018f7e4bfe46d87caa5fb084413052fb87d2109a97cc03b235d4bde02892f580764ba2979d0f70e3644028c6c2eb23194bc625d84f2a5df1c3c3ad52ed8e4218c21aec2eb075e0d72975c7cb11b61efc974c0ef00cd3b9e7738149026605347794ee7a5d205540a08ee6a5d33c1409e8fd6a5cf0d4457c52e596222c243b68b0ca5c7153c26c52e185d60d7264ac3511929228646988a0a5bf053c0a98f52a5bb158c3a587a4918f231c347483b86a2104441d52db854a16cc33552d7a5ae044296cc35120351fee44b87faa5af003c13d52d582663bc293cc2a502d6027241dc38b021e466c41d47f3a5021fcc93c88b910354b4e45c87c2a5a3119c26b52cf81de01b2966c173259714f48d352c981d600ec06052c7804e109a962c88110d922ae45588db10d94b0e0a7807aa5830c6407c52bf8f7e1f8646d87e0a57b0c641ea52bb8f9e49fc0e2523b8dce48ea95cc0eb01811f8e46587e2a56f029408852b58ab21142959c23305894ac6076806d807601b21adc2eb06b54abe0de87ed8fda23643fe49a189762682956c8751007211c40152aba552109a91cc6e724714aa630e861b0d5d0276038809ca54f02941a88110a54b4a8c8a3843722814a8e216842b22a14a8605280bea53f159c226529d8ac21142925c56324951d563aa8528a5371d2c33452998e160d6a94bc3eb0d5d4a5629e80ef038920f646d883ca52714d426c5279882649e2948c81511514a3e2b58450a51b159c228528b8a5e1142944c55f08a1210645c8840a50f211c3e95285827a01ea941c139021d4a062089242a4ff22e4400488191b6220293ec1571569121e3738486a4f701c49338017013149e61a88278a4ef12ec294527389761d2c9395275897649ce2ad8528a4e3152c224526f8aae1122936c6cd0e6949ae0a684d8a4d31544224526780e249960ae8082a4c700e403c52618826492292fc6e70dc6149292ec3130d56172a92dc5bf0ccd496637786aea4ab00e4034525391721fca928c5531dfd49362a28553209d492e3a58528a493487403c52418e420a4c0aa92318c62465403d522f8c6248b6458888687970f2c1e88322a4430bbc1768034a43b465431852138a8a3d72908c551225547fe0c78526a3e321d444484410822135a8b1d1f122c614e42a2916ca2c747c48ad853122c547c629d85510a8e455a044c029003602228e9c03f028601da8d6c189031a0c8a7f7c22d22f122c644988b09f530364242482b8dc60ec4415475b8dc61d6a774c6ff0db61d943288742944b0ba419e82fe86b30bac1ac49a580ce1f563ea88d90f79069e1868309034d268e90989369343157427a499f809624fe03c87cb11b61efc033486990d2106a490c07911e3110441bc7d3108e21d21acc3af06b11bde37086f68f831b848e946fb809601e43e680690747232c3e043558dc21bea0cec2c3047a199207bc355127603dc0d483db074603dc0d48791033a3ba21d1c35512760e8c07b81a90f3a490447e43a381ee06a47d4892111ee06bc0d583a3124a23c42ad8343106d24867d480f706aa24840d4819d12761e441ed492181ee0d548f8893a833b108c294819d0a49239e3eb874591b622aa07bc8e712421d140d4807300e2108c0cf852501ba494c4928917037603dc478474586aa24ec49f892100e606a4038819f0a36494c473899f21ae1e6449b874511e1267e3b0922913331b848d6493fa4a224864738355035201cc0378921133e24fc512921d133124fe86b8355084626847d4852d127e1dbc373922d126e2f1c49d49a1934a268c3b789a10dc2)) (q (ReplayFast.packedGroup 6 0x66c191533987664ce222fc45f090d51c60b58098a75714dc9d5546f854a4722a36c16b11b1518ea3191aaa6f746ac028843108f24deaa35c19528d3109c09494678e260d6aa32c4bb09e1518e3df92ff269d51860b5809ea8bf11f4231542d807250b48d5545d86120682a2dc173096a04329e9c14327a64ba2a2cc61304ed4d5e02b805906454c262199356a3d70654984422d845a47ac44c54578fda06fa975c04b25d551560128222a6034c048d552b988ce4ae2a29d197012151461f391b8a89f05ac046544d82f214f4a25d43d289306fc3edd27f0fb550e60759438a88f1ef48ce943ca88b017c191544384fe09daa1ec4392879510607a8a7ea50305bc940808ca87f0294060543d82f20232a1dc3af06b550e607a8a8ea33f02348cf8076a86f18548d8c073236150d61d7888aa86703d40748a7ea86309248d7542f81de4d4aa16c7bf28574bfc8e9542987464ba2a13c53509a9509640e87b2a8470a6c0228080a8430a64043541f80ee50763f287cea8371f8c3f854198e5e26629f6c6c927d923160be88c4a82711e4a095417887205f404854158ad213d2a09c4330b6a0fbaa08d2ff00f1503e30c86170d5d50363749340a8171b4c1815409814a04dc9224221843a08842d282fea80f1cbc320540587e60a942d98666a807215c441540188f20fc29ffc28326d3184c0f39368a36b109c27a861923694ff698386af0c32109a9f1c6150b424f8a9fdc83111194fe63098830a7ef172c9fac6a909094fce8f18666a7e3185492d53cd88724f322dec1ed0b7a16229f7c5a1052e09643228609043e1cc439793ed867e1bda9f5c261158d4fa60178220a7cf0cfc17f53e587e648d48d153e3a5464f629f0d263260249528c9c00b23254ac69589262a7bf132435753cf809600e421d93cea7bb4a6415e809b031a06248d6917f27b70f3416d53d98c7a4bee3988729260e4bec35753d7875a222a9eac16b248704dc92153138072054498953d3a60201da9e8c615052e18fa9e7c2ad230e03b44d253cd82fa02329e5c28324c61f249e4d19d27654f1e40e87e6962b11e458a53c58e561aba9e1c72f0c79232e3e887c9103a467446553c18f564efe3e4807ca77b1ea43d393bb8e0a1d7a9dcc3b10e221d7a913c59f244d4ede2be85caa34346848c353b58f1a1cda9d9c43b247d4ec603e91a504ed4ebe04c805706454ac63e683a32561115e22b8484a75b494c20d53ab8952135a9c2c4a927094ea69438076a74f1f2403b53a58b4218fa9d1c50b2743224442c539f8d9a1cda9cec8530f794e6e02282950101492e925874b26e114963a58524a73322c43d95397814a04ec086435d8e2a0d729cad19d01194e4e0c2812927230d6c44586a5271f1a4c23784f68127024c9c6d19704ed4e2e0ae8086a713079c13b53878b7e0fea9c2c53109ad4e0e3d587bd00d14e06210924aa6ff12d4052937d8c1e079c3dbc7b710d14dee3de885307e14de641688a8a6ef005c04c537584ee4dce40f8868a6e31084332536f8ebe1e8a951c1ed25454db61e981e0a6d71a942435369855a09da9b3c5b308ea0fd29b2c05b054a027a9b1c1eb00694d86263924aa6b7466c257935b02194d7e0a8807aa6bb466c257811126b700444165359895e4ada9abc5b507e54d561f9865b1176216a9a9c04b00cd4d461a7827aa69f00e403b534d857a47229a5d17f05b54d2623c88daa64b12d4462531780960232952c28b24c54a8e2cd85bb0b114a6615e809ca47f012c8e7c2ad011d461e025808ea2f7016c04f423f8b8208fa8bcc03f00f13fbe2948bbb8e220ec41ad48ef82fa4914004808c91bf16fc1ff48db80a60fc246cc05b0131234e02587c9233a023a465c08f001609da464c47507e1231e01c93248e7b01cc39e48c5807e48fa45cc429262d226e214844291331b747f7489780de473a3a1c49f17751bae36e91788b731b742dc45b78dba16da36cc6d90dd51b6e36d874287eb0f8c1fa43ef87c60fba1f9c3e307e50bde2eb918685c30b8417b43f187c60fc2449c39322f5222e1759298908f4a9421492a28fd7234c3f547b7908e1eda422c8471089207e423881e901b211c40647f7908e1fda3f4c8470fd11f7642387dc9063236c41847ad91b61eb2403c8db100d12e644b84b890fb231444d487b91be231a43cc8df1131219e44988ee9087224c4214865917221ea067c8cb019d1ebe46587ae90c7232c43c48579196215a416c8d910591eae46c87aa90c32364445468f91921a3a25cc87d0971106e432841a90bf218c20d483190c2106a417c867083520b642f841a860b20c418247eb905e0c123d8c82d0609033e3f580ce802b1ec400a47ad8f5a00523dbc7b700291ece3d980148f5f1ebc00a47ab8f56005292ec07300e2067a911c1570105468e21a91a2978f1b845e34ee987423ba2425c6e510953ea622f8fa885931b8c16451fd8692488a8fcc5ed23f9478e37291f8a39b01cc8f151c78dc247328e2c6e123892086370882097971b845e551818dca471a133c6e504cd049e0398126824701cc091412980e604a2095c073025510061f3840087f70f9c1fd409f80e2027a8bec3e722f91d5e3718756865f0cc4197435f85d60d7a3afc6e30ebd1d663718758824b01cc092446387d2118a043c06f010d020603780808df31b8437c46f58dc2) (q (ReplayFast.packedGroup 6 0x3ef42c98fbaabbb12145e055db95ea2c2c1b08afe990b0dec1c0836f197530066428c8717fa0d8460055bb807e00ec7274c87990a0d941b58c8698d356ec63685db18d1571e14b9562a607012ca908068993710ac29c8440992f029401f95c70221323e2df86670586016c2428400990b2ffc6428377191d3236396930281ab035464d8c8d06c2325a06ac0d5191e0db464340d586ce0de464240d181aa034401a55d9885e023aaebc42f134b012c4d2808eabab21ac22148efa336467421c88eeaba7494c43855d18b324c1aae7c04b00a6394aae6c0532ac9572e06c8034ab93171420055c7a4a61f3c03e55c58e5a1b4427c45b1845616c2ae1c42f012133861c2836b19c1570629c95bf8856111aadec42f088552965c28b810c4a2dfa470c6b929491ee63dc88e0988f234446048dd8bbe311a41ac83511b956ee2f385dd1a3556e621095b78dca1b8c3324d31809601a2693c05d07fd348e8cc924497832f043a18d219a4212542488d269a43348c24d8d308e8712743a184971a4156d62f791e2ab6716ec9834c6798ce56cc68a85e51a3956ce2f185e71a2d319e6358c6d0bc2319aad8c4672b5156be306842d10594e5602593950f9156b60b584750a1d53cea798444ab5705ac29355a982a255fcad3d1bf09ad5696254842b1061568e02983f2ab430ecc162559f8a8a1102940c12f2501561e97f919d2b0e01daa33c19728ce009c04c559d8e821432acdc01b0105487690e807cab3305648e65597898e061c293559585164c929cbc4af272d564e2339384ab231fdc444558f83060262ac6c83708894e4e9c98124ab1700e40259187011a4954033839f019208ac463558990d61102ac3c00101195616307827aab0711044369581a5fe55fe01f815100ed55f602883f0849f0cb4127557b8eba1d5c18486930ded55e62ff8bcaaaef08f42e54811898e049a11bc035244208dc191424f849e20441e247078e0e1c2421343a187421b6aabac017004a0892ab9c2c12ae3063404e556f895220baab6c15d09e546560208593232955ae0ea83d8aad3016c8e455678d221a7c2375565885e110ca7a808eaac7185432055618e0a1d6a949c4a9252552fe0be84b5297e0232aafc4bb084d5576020829100f1556e2168677088555663a5866aaaaf0144aaad3090cee554a2f4c5e90f6a216aaa9d4dd113555460a5931529d5553e1db875eaa9b152c33c843eaa97182c38c8640aa93056c0434897808a225a04bc159012d551e25d8526aa8b108431f554382b2550626084f2aa7f015c1e4553d8db2483c1e0553b8ab61492a15d42b10d91f563ea9316aa73154ca9592e8aa6f54cc41b94eaaa6b4a1c8f85533807254c60a58076aa5f0e8c8d555038072540aa96c553235654aea718440aa530574a105527869e54962608128aa4701449885521a72a1ef29a8c81725fe183c145883100f2129c00293510251547e09f84af09ad547640b92ff0c1e0a2c418807b00f20414002827aaa37106c8de84d4aa331b84301551784b2545614b82dca7830a0c0f393c0891b00fc09b80a500ee1f243e688530fc60fc424684950181544e0c78098a9134e142549488aa23063c0ef550f8e5e15a427a84210c795436354861eaa170a9404e55098ff605faa83c3d3030e077a98cc051263154160b59272aa0701e4a7dd2ff29f621b422054fb80a21f243e68853074653eaa80c1e70f5953fe01d9318a9fb03b406054fb80ce12541f854f987a60b72a7bc16f29e310bca788440a9eb1f7443a54f3905a21aaa78c86b233a4c5aa77c0a5095e4df2a74c28529d153b60b7808ca9d7153422054e98cfa183c2c9862f29a2539e40688b2a9cb19f401e94311136538e3e38874a98b183c33e80510852226c436886b10de1d1442983a30c5e53141f954d98852536445c53d380724f4aa70c72f09e1537e445812aa9af1f443e4880b10a60fcc2ee85d5040553460f38202a82310a401c94d12822535aa6ec85710dd4fce30a82bd01364fcc31f54d780a21efc42a94d6a9b74b1426e54d980a201dc3e487cd10a60e8ca6bc3f30bba4c2aa6ac62f29a722ac44d51958c5e465403c54d18072533e44d94cd906e01e2a65c4af106153260c79298a85300eca1454c7807653162ec91aea987156c27a52ab87ce4aaaa60c6150cd152fe3ee8868a75b4eb408854bda7f6142aa5dc03d26f552e612082d6a7f310cc9fc419983320262a5bc57d0d5d52a6a54810ca96b183c41654b380a610d4046485f90ae217aa58c7dd2879520e0779482a95f183c41854ad8e961992a55c60f04ed50d60949435024952a60078276a94f1c6c2a784dca94b0cac36c54a3855a468aa50c31d058951aea3591cca93b5274060549f89ea13cc36687070d5d52760048066a9370294a2d43b18e220ec43ac5499a62e50a43ec549782b6020aa4ac2992385524e1dd81c0a92305ac0df548f90ca2162400c801037d024e1568092a89705e429b944aa91b1fa44345467832e131c04c809d084e008c15c94670255522e028803b26124e749745489a37a106a940c03b00964ba43df87bd0fde4674940448d891a0fc2a43c16f262d5216050834f0251520e025944ca90301941788241043951fe11c858503e151f606e8488a8f712d4a3cc43710594ce604c9339239151de3f48888a8eb0eb41ad54738332) (ReplayFast.packedGroup 6 0x1dec5a4572b85fe087ab94c4c12c115c9e201844eae4b13040ac84f4ae4712a428557218ca2143250eca1d0cc95c7e2be85f123095c7625d855d09e55c6e40e9584ae3319f422157178fca0052b8ac0e9017d4f1e9e380beae2710a4b1a571180121ffc3f080c0ae1f14f423c84310a155c361a586f6ae1710bcacf57098aa65a52b83c80910314c7698e83f0ae0b52bc436533180964cc2b81c4e1084d5c068bf82dcadff10ac2998440abef10acafb56fd809650f2b7dc00b25d15be625484d8adef109c94bc3e9252d511e025944725d152460969490a8d7056c260806f0106006c00f946aa93704bca4d51f1817a2e2a321c29b0c851fa68f887c70fd25272b7ac0e9287f04bca1f54e9807a53a2b79c00b04055bc621686730885540e2149502addf1f2c43656ed854a52e2b75c3e3095210c441656e98cce19ac1db861d0a3a1d6aa74c24929d15b9e21483a310de567ab72c051280157b626b842b237a57b2a9ac5452afe05442339534adc7092401e967086bb04841ae47d5885e53aa32bc7d525e90fd623c805307c6183421d84a90a6221a420d88310fba224442a850907ea195c04756e1895251e2b6fc67d1135068eb6a81a311c14eb61a8861327594d8e1f3805f26c550062189400adbb05440a78ea49fb301cc7ec56db9fa205f48224efd8d761c0c31287229dcf3b9c77e46eb8462193c37556d9933218f2a9ec78321ad1ae619685e70d721e0ca9e56d78d66179c36c43c386621acc1b387030786213c39156d58d720b82b69c3392da31b3c18056cf8f360d144cc4f7580e601c47c583511ee94e6630781e7273218bab66c6c30de509be039826ead970ed43ae56c9875a19a2b63c6c314a54e562179395269d53be02194eea5ab20548cd827904ea106496a54538876514c9b4495b92b6179c4c356c38d925b0ab62c3a907b146863e4919d0fa220748d056c3867e1be2b60c33f0d920c02a02c43528090e3609e835100fa0e3442087ce884b1094b5fc2970c81486e90d8986ad7b1d6c33247b7915618c2137c3ad239509b6136826f0f6d5aee297844492530f9c1f48f24924b24a44928034ad73008c04c56b7828601eab5ac6c70b555ace3ee8894ad63220426c56af8c26196ab56c15b01015aae2a28444ad53094c2e191e6ad4f04c403b56a5831e027ab51c05b006957a621c95e8a5531abc95483eb2abd59862a68444a4f312bc1a89661001e49e2b50c147234d5a7e3f69396ad3b538c224566f80a259bab4dc05b11b20ff40b584750a1559beb37889aad33063c93d433d867a0beab4bd42b08895a5607581be8cbf016c439865f1176106432c535d86a2184c9ae5693814a1f843f7883d017e0e2608581b107115a462338ae8ad1f119c250568d814a5a2e2579660ad1310b42a5871f2a9a4b1696284d8a933012ca4c5687a22244ecb42c2bd2ad134162a284671a095a0ea158442aa435484033568180964bd2b3fcf3f050e43f2b3ec269015e1eb2b3dc16f200950c601e9430acf310ccb1a48bd903e22f2b3bc57d0b9159d614193ff234a4d7a95fc06b257e02fa9ced39d00d559ce43692ff2cd559c6217804b088659bea718068a617226ca71930aacdb226ca14d42910dd59ae1418078acd31ef48e7d19d239d46be02891af273a4c22ac0d5810fad599e20a8011082e59841a896658fea598e40e827aacc30d440a08110acbf02a40c08124acbb0cec17d565ba37e01eab0bc6132c2d59662d2859d0d5d4d1e04c91c902d60a949a3465f90e621ac45d88610a1a14240b58475013e100415285b30cbd595e0e588d8ab7f14ccadf5655855a575ab29c42d085644c2b28c7210c1a4872b27c2e3073a20cab26c1792605592e02d85c507fd592621686730889236e21a88daac8f154c0779604ac8b10b422156438c2a557c9778426ac83168414d91b2a80b014c8ce8853280a023ab1fc60f05120d4420d882f24a62074088800f2b0952c69a4805329622172b1ec05108f24e8c1f8563b829a14dc254930cac73052403e5279a3362054087927904e958de22288ab0c5d56ae2a8844091b7214c8ce805311b6023423a95aaac6b01441f9444d8ab21132b19c0f5176958c601c814b28c50f2e04c81e100ae01641e5562f81ba1212b16c69508e158ae2d08644ac53060c46c562782964ea626c93a911115896263847d2c4702ac23156218abe112ab0fc18f11b1587691e8076ac370d3c152827cac33095c16e54e18976156ca7055a7ab4e01eaa22c0392c09017602e9444aa83056caa056178e8219621a9c353057d585602593d2888f15442235613827a23bab08c5550a7641e2b07d27f2bdb21c42204cc38752068418683d8971357b45c480b9198558364788076998702dc661560b80964c425c4cb8916a958261f38426974f03a45a8c2f516a12e265c480bd174d581e02d83fc9e4b035c24348cf86323c9243cc879119d2ac655b8aaf091e2ac2b02c04b085e54aea958066a8ab005ca2a5603809624fe01c893eac03205413a55ff87e65374221543b825250ec09255fd885257ee2a98440abf300bc11155f78a821102afac0eb152157ce1b18aeeabe310d446d55ef94fe2a9c05d8aaeabdb2d5460680bb184557ae2178440abd305f498b55e7829e5796146807c9a0711e468155e389d21b3439955e18a3a0edc3ae55df9f2e)))) (q (q (ReplayFast.packedGroup 6 0x199450e84850d4a1d6a6d3cda51b4e0c8ac30c71b2f8d617e8d09262b0bb0bd45fe585b8eba2d0ac2cc41b237a136a1dcc1850771615e3528732b0ab01742408400b0a719f4ade462d8c1a19c431658518ace13d2c27c14f220d54860259520b09b1b8c33557afaf5e5bc2ac5d19d0746562ac25c6710e362d02c24c6711681237e33888deb08f12ec46d58438ce21834c2158458cfe60e2c21c71d24916106ab08668af8f19c4be3583f90da1d14c18583d87ee2f02c1dc6e10dc61e9ac1cc42f2999608e21d804b0f921f348ce83a3011a023cc118066b06f078c06981deb06b103c58e46078b7e181c693982522fd60ce4299348b06318343398630b05f1834339862eb05b0ab4465c8cb00f160ae9ef812ab05315ac22958278fb2215c9a4564d86160b2a46fc1552c99181e2df88df0c0e349c02f86f10646609615d874d0cd5608e064839f055e231ac10c351027a4b549df581f82964b8e38d92e2a63b014498e581d8aca112aa32c55928c9606e09b8076b03319fc93457498ce65d22464c853119247fac0bc4370a155f0e29e97c2b02b0a94a5556f98a6e5be2c09c35125a95e36263978ca08f04f40989046b0230564bd2580f874a222a15fc39b057d5df60ac84c12ef9603638d921c816302c4033576b88625daa833d14320ce50b47605809a3d645eab0ec1312c3a6022308c15f09f112ce30884b31059602e2f28c42b01304c4a2d58078d9616bac02c5d50f7a214cb89580386720c8ac00c05b07fe5686ab4823d2b415ff6bfe9222afe303b409d80c08eab157425d87548b471abc2d197f09fdf3fbc09557ff8cc6180abfec0172b1d5fee1a88aa8aff3121c29657f7a9ba5002bfac6e70dc614aabf9c18f24e55fc6191822724b2180abf7c72102821362bf6c35117fd5fae1a28602afd3060cacc57e790de5702bf2c3a707ad4a8609980e905ea4a82bf1c8532dc95f8630696e0a55f05cc957949aafbf051406057dd8bde1002bedc4750a5e149abecc60d086620b2bd4c0eb2f515f5e099945aafab0eac3ae468f88ea55f225cc4b90d1d4aa6393872d255149e60a09278afa703ac5d857d18e260d7abe7c5c708015d8609983512ec15f3609c92b6a8c30124a3054c38976530abe3c60d0c614d969b281c28ddf1bbc30140b181621eaa44fd7c72ad1226643d889f11315f2e39d87a2af9312a4b8754a186325282969c4b5275911ee3a5855b0f4d038e1bc81a2819f4b4c085405581460154071847b019d5f1e15297beaf8b0d3c13e57c388f2142abe0c0d306454c9e39f9326af7f183c1429388af7b12bc0a0963eaf770eb4162536582d64d92bdcc02f04395ede0cd97b5858245eab5cc1972d7204aa26bc4af09ad534630794d12f67539c319483f8fc620fa459c8451165135e09a84d6af635bac43f963aaf5f56bc435422784a6089abd6c0a902555eae0ad84c109ed5ea60a281c4a3cf17048f3450b82e612d4285522fac761c8491757a782b65e962608126a97b12a429b94bcab432364ad09568af470ea41ea57a182d645eab9dc6152e755e7e1de81c2af3b016c205579b857202741d482d89faf04dc0a181511fad5e6610f921705b94fa600d93e8af2f320420185caaf2b5d7c09480ab281d5e4e0a4815520c55e468df807c8333015c0cc578f895e04fc26c578d832e027c011812aaf170f9cbc4c40912395e1e2108640af0b016499c578380b623640c49338af031b94373977f80b61002bbec183024d5dde14b85a104b2546410f82e92eed111e2168679088d4e3e0c184c102b24734093802301565dec1ad888b271d4276141828721395dee15c818d013d5ddebbb82b505724cd4bbcc3cd04ba0b72bbbd1c9013a0b5c02b818d22fd036e15e97472ae6185433480db05b21a9c1e9875aa99b5334221507b8a66152c83d577582a241c2a2cc1e728b15dce15e97718c2a4a6abb7ce7729363afabb6c42b2ed712d441654798952184ca3c576981d24bd400480beaecf01449845765885a10a48a55763895e12a48095761896a05cc087575f85de0bac094575d8a82155c8b6575b8132064c99c5759832e0262babc15903065ae48e653df89964f7abaac54108565632ba9c6e909495d4636782feae9f207c43a574dab1a01daba5c40f07fd5d2603c842d0fa55d1e0c7809cae8b007c019821cae8750acaad43018da60c029d7c6930d4616b299ad1ad275d036e15e8615266a4d3433482d705b2027406d83b70682463aba0c40108155cfe37380dd064554663729518ae7b17f416e573b8b7e4cd2b9cc2d705b20d041315737826e042a99bc437266d350e2da86750e82350ab9ac3cd05b95cce36585acae631d045a15651add621aa1c6c28707194d760a0935cac9b0a4cb2845b1865a16c29e0c041278152fe21c94bea8a70ab4a2943c38ef60f0ab1ec4312c7952c621a94b0ac2f10e4b264c87886e585a642cc85190d231625a88c4992f04dc64b54d9807253628cac291232955be215956eaa9b10b4aa641a38656068ab6bc7772dad599e0099666a69310d49a45639807258e2942c29325091d0e0708742aad70ce4ab553a5852e4e92375c5d50dd55b5619596d4ab4710d4ad15361830e4d829acc13b26b122662ec8898ae5f1e645e340d781ae48e2951c61b25453ea63738fa8a3fb1b148fe572d8c2609ea5a4cb471622) (q (ReplayFast.packedGroup 6 0x5c02b8083207e0bd4a33904f08d6649aa33c3ed261e1564276905920a212245dbc71d08f22f3241fd6b701ea0fb45db94bd01de1834219883f28ce3c52c49c2892125519e07a83e300e211442979893214611ac0a3846716b2424c0b1872128ce546c25490a4b127114429792b528d64294849850b1fbd20fe14280f5297a00ec077805107c6079cc958451107e11acc4981e700e26494a33855f02c6020c00b91c9054a516440c881b0f5e21040528fff1fea40240a382f530f5649689190f908ce0bd4c9258938a5e00ec02884fb08f25b942b8885510b2217440b88650f8e5164250806b054a119c12091c91bf2624a41fc4510a5e00ec98792b528d664c489990f92002051417a987b107e4a82c98c03b01de01441f184792dca215442c87ef107a1eb4432949b09423fd480480b3016a61eac95c0ef01ea64ac79c992f88d6119c548592d895258f2c95c3ed261e4ad4c958f431e760264338847900ae12245e4592b8c8e4c3c95a84511e86578479d99298ce21d045ef592788ce64963908b8d178662563678302a97b3a3c7288043050a3a8417a9895050a079c306843307c65164b9682a506a2472404e8e73002e05aca4b81971d5a52f47575895828a03ac40c881b0fc62104063987b08ce3adc9878eac976f428420380eb21ea0bd45c5830305f60ce434986cf06122e941ad8bb706ce2e6ab5bd6b7206200fc82682912fb2015c01380231d0203b40288071324a63ec04e81e7324e1f243de935f264201ac827812d04826252c93c3e310a61eaca0080a520a2065c7e959259032207442b87d128024d7c82892b5209d5f66740805107c6472415281e728b2206442b87af2802029482897591fa55adec9199252392027402483e3285a3a3c14896b70f92214cbec94011d5e4ad40cb8ead095e39cac92c03f054a050ca168e8f052251648d29320b24750b4755542ba8565c62917c289245d59ce02096731935539ea73862eb2430bd41a88c0aac6f0a14b1b55fda3a64bfc43695fcac6f183c2c9867d2c6d647e0a8935f3207640c3e756bb88661d0429d84790a1d579602095e4a7eb21ccb5d464987de1924ae045a987be07c49fa84008aff15fc30f86930b51504e33b97e7282562d6c5a8078b23b178c1005755aeaa474abf3c8572fcd646e142828b1e29646679d91d320a1645e6218bf903fa3042c8ac6a50e69644e1a182dcb223010c0a282f5017d48ce919850e916722ccc3d590f83ce5cb2b32c4b502720d440f386130502599495b590d850e0a0c849590b85ea0812c84c42d31a962d697f98b4b20f00fc0218f14b1ab50acafd450b88f205cc28584b50266223444787ef10ae6354086432186424cd2c82c2893101042e428810ab20746f4ac959018e8234cab99c3eb083e1904b99863e9e5f0a0479758ff8aae10fac7ec7ef111a1432a5ec479297963ee1529458adef04dc7fb4e458e521cc431c96f69c87390c722832290471a04411509985060a1c84c4a218d2e2882ba7d74f088d4dbe378834d06061a4c367936eb1f30f4c2b481e29b8711e41f74dc19b82370c19158f786025b44322465991761962069c0d303415cde0529736b1eb19dca6658f386b604aac78c6a90b9563be28d8484b1db4694a2c575d8a9a5d72c75c54f22ad63a66128c3f0ed231028f9c69b23e5639e39a98e58d2a187a822d04521e9638eac68078b1c30a2c84d58df98d2347468c85df18d52aae55a8aab0ee62aea087c10b021e003c823c41904f53fe68238ff902923f6a1c5c3bd0715426e143909a84a3095c1288322b1bb05aca9058db895e136ac6cd1a526d1635e42b8818af330a5cbcc58d580125002c69c0ab08dd08de11b823b06456346100800900c602fa746c2871d19633e1439100af3309642d097992c55633616a82cb86160b2ac65c28721e96326b04840ab18f191431f91b305ba0b5c30b96cf318b320430158478ab2611ac61cbc72d9e078a165c30905951cf639e8124a08b44042ab853f20896306208841325ad62fe1a7972cb17b1c7c94958bb880e1822c5cc72f0ad21e92a7dc42929f562de1d282dab16b21b4afd58b3a5d601dac55c42f315562c621c9520a5e3156497858af847a180a84dc283213536a61418da8837306bc0dc9520b15b1c943574e8d85063a32c55cd312dda461ac54c69f08d1567643595aa897310ec25a817d2b3911de23b84b8b14f5f1c4558446b14b0eac334589f856e627ac51c2e905da0872c50c4eb08d5627e15d8322b123015c1d49890b13b468c32795a2b13702ac3575899a2fe0b5ac4ac4510ab26252c48d5193121625e4cc86f70d8e13dac4ac2db075206842609468b127016402b83c905b56246c0182228197032c033580385d2600ac47c40308954cee02d82510b8e4ceab7dd6fb04ed623603c92ff10da1f248ce842f133e4c5c0d995eab1170524965588981de1554c43c131240b06fc90280768c0b16cc302588585165d228f3c05923cd620e09e988186a25614007810ab0ff1e649f6587da8565bc2c3dc71d077a0e3ac3cd4ab00164f4ac3bc73f25ca1dbc3ba8b30b0eb1a4434d86e32f9561ce429957cb0e351ec435586f899a109ac36c4cb30d70d6c0915869a8f205549df586784b20b72c32c40b089d5f1e38e97c6b0c7101c56e48238a7e10fa1dfc823077d4e1e2df93871a4e) (ReplayFast.packedGroup 6 0x10f4c934d5985d63564b5c8e009ab335640b58d9d1c2a10b4097855301d6583c0df4d59887a0c4c1888307062a0bac46c8d591c4a369c71483e30852014404c8017292a390c30780f31ac203a497a8a8b0f7e041c4184e2591b210f400a8099002e5254712867311b23564183831501e6368e0748a9a9a9f375421e8311062a13ec6a781a1253223646b081731b4a00546d14d6191b23564183831501e6356e0748a809ab3358400a8d589a9f353c6ad96ff10da22040a39592b0d30af4c17c6150ccd353e17582ef09825a0c095812d02b605ac2a0842b2c1a353c07481bf24fe21c4afb560d807e5832478c8f1269d356e6ad854109f610f4183831501d203cc2b78a94af8f05cc25a963ca85310a4028942929d55da601d9646ad73131cb5c55f588ce57d2b76c4c7025530a6614836d18295aae183831501f52a260758a8895fb2bf4579836116115a0e260975eaba3466cb4555af850e61a29fec59f27f955be185831707b15536124806ca8b704c4a2d550d801a56baa6ac29329994b2e93f92ca90032004036545ba33651ec008945aa97b0534a5e52418cde49023a7c7a90f4a1bc43a78322a8db0a4cbe3542b890a1a94a86539188ae13da258c5830b950e5ea3681be857f4e4421682bf072e3944a158eb0872f03a415f80f5081e2a3a15fd3910ce610b415f96831ca10afe9c88673085a1834074803b30fa110c436886b10de21d497f87450fc2205c1d1880325ea01b4005800d009e013441883971e2a091c2589769025a04bc15f8eec8967051c79c42bf894e19cc21682bf3232065c0938285317d12c60fe81f9305d0afe6b48d6d0c1a12cc25882850c5e18c4b9694ab0d76163c15f439783e601340278d691ada03a42e98553072e05147964397838a06fc19683972351534e0b592caa7233aac87a8289272243d29fac16b06c206f29c8c015221255a41528f372c721f4440e9878a63722c443996aa9fa346fc26e4e4ba9a660c25d9c0392e9122be1438ea0915b167cae848418c1a2102455c2912e91210633994d4907f0a049c446598cb2216a21fc289087d16c612c85a1318d005698d8e81176620fc725931b002a40c401e805107c621048e180170c2640fc17a82810b625534827975920a25bb4ab74841853241522f4c15b292e130400d80a3824a04a41d79390802b4c6c740883f2636392c5d98015014617a482940a39c964c6c8184015a06200f402883e3002a0a1405185b1810e056caa64015a06209fc00a80a3807a01441f181e71b5a36c481f904f05ea054c4558721306222a445688af102a1eac40488412f7e028c2d8401584fe00f4028867308660f8c00a80832a9a006c2608129239a0d3c1d7990f111620749fa84f4802b09fc028867307c604b40ad80f5320e3f4405280ed0029641e33983ed0c8e0bd4076993eaa9b40fca458fd2a637392c5d999072636553474783ed08123acc14c8ea12cdb0a0456e531b907e392cc83966d32660fb498d593990da5bc298dc621081203f498d8eb0b2673a3cb36c6732cd960fe1408ea0887f19cc2a68721307e10fab36c0512cd9641eaa68e4b320d64ae04382991d65641e1f68e8f0c8e64cc75082f5080e2bc2b5bc28115ad5536074992a8b6308042d8838ea917079cb5b483f9c9620fc850506987920b72725c8971767392c5d98f369fdf5d640cb80231fdd419e90b82d49767392c7558bb31c960fb4826948b20cd2ece7258eab285a392c5d9979920d20a2c02880ed127d392eaa68e4b320e3944a458f3cb20f55347288e4b2a9a2eccbcc80f500a203a497a87bd0746214c43799389c9755345d98e4b320e555c784594590de226ac83ce4b00a25e64ca08f0aaa9b641caa6552d807254b2aa6d54d1d01650e01f9884aa9b553401c988520a95536aab8bb32f32414a455d54d11566182bf3d7e72dc9650698894e32de164fec998b90b27b1cbc3225939ade264ec21994eb1ec23dcc2a994011ed2156c54a58fd8c9e51629e0c0a527814e660b9949b096a63f200ac03d03ce4e643d680150f7e1f9403581fd017d64ce18186d32d820c0c17d833b0c061a5418585d0b20f10ccc6a4c879176321a5d9cbb31d1e40c4a168f149767641c219993300a220fcc9c8eff01d2019c1d1886f29d63ce4c9d8f431dfe03a41f680f5080e154c9bd8bb30ab63ceac9dc5570cf21122c9cd907326f53ecb35483f9bea20fac99c4331d563a04c6a8e50ae2f10cc23c96e50e8221644488508ad6f02941a887af1032643aa37c2812d6d0e2640c881b0fc6494c4208389322120fe41f83e3223a4134755805132660a6404391c303ce005cb8b911703ce43d40b182812eb251bc88c56ed83ce202c40e82012dda5162c9acad7067a2a12a37c4a90c2610cc1f1946f26e95c5e01e815b21ea3ff495080a52e2d64ce79b9923b24641328d7c03d235d64c6553833d14fd64ae1f680f5324f101c54756b786a2643a971c4af026a4b8a8d7c249235d519e1f184a9273b217cb72438b8e3a0e2a55fcb432bc22afa316c71b0c5917a62da866f0492164c2f4967886a70144124939d2611029e17a81e700861f9c3ef880b103a1eac10282012f7e5cb405380a30b1e1654121824705560d4a41fd6b7107e519ac92c33504995f660a994bd8e421372a33c0f520623a048268eff008603b422882852fb2))) (q (ReplayFast.packedGroup 6 0x197e21b865ea93f0514b4952bf80764afaa4ec03b2939321e210949e90bf184c42f976690b75d9c2da8c8710b5662e3868426b3135784b65809c8f8b03a4a2547b58f6a1f12cc3c5492b4d0d4e01e8352a5d74baca99598588ce4b44a3b97f0a5a315149685207a40e4d3acc1c03b0a8a66060769604b2ff1ef4988597d807253ec9a7597b977614aacbcc04b055a5762ab6c4bb2ad965de029874b27cb19a433282a50b664f92c7ec42f31f961ce21884b530365c3c3e4850330e565d621880512fef14e4bfb59738a7612d4b8b568f8a625a3acb8c439233a20b4006943ca8af526c2a0812f01d2515acb7c55f21f165b60b79708a7fb16649fe596b807253ea0f6c1ed32d3171496b59678e5e5e1ca0a59658ff205facb1c44329c64d4ac4cd34d00ae0af4bcd9898b2c300e4a6653c9aab64f2443553f3a69a016c9f9553fa69a026ca9f552b885254aa3f4c03b0a8a03b43f4595f853618facaeca1d0585656e2df94512c5b199450e92eea3af01dc697c7d1103a4ffa696c6a92c5934ae029931299ef1ba454e4343851660b20edc1db0686077a67ac39f23ad33ce28d8456994f329c6798cf70efe34ba679c7650ee633d2653cd2b19e61da46964c9f993a329c2478c9eb2b30a2cc8f5957a46a57c2caac7391a554e8e0be93a2a6e7119c8664d01a58e0b1267ec4671e712d265a48d0119fa65549b94d018ed61dcc3b28d00b2ab1e0c3b7877b1a91654e18a86ad0909654616883412fc922960d388a4ad2b14f4b4a544b828e512aca7c17d272e4664a59594d88ce11ac5895903aafe0544c81594b80a25b9442e87c7262165263a08aa08cc3198411e84b0ab6312a429c95b0b28f04dcb0657f7afee1102b87c03f248648f4c0d53a1a8024e84b87560b90de0e8cb05593f8286481c8e958fd8a721104a6e9348a82b1cbca0a40b1807602c295cc08f0002051c00492b8b1a3131c0399608b153465c13e47e988ce1fa2c51c36d0345620e3fb8868ab33061cacc585380924d32a5bc4c3098a10843a595630c7e199439594b686870d0c07c5775885a567a2c2c03900f908e611c85850b995cde0b794b2a74710e423c93a32be15a2e1a286c50f3e1bda071c77b01c5226636e85791131554e863828d210d54de34898a8990b119c87b4c15989e312c3b68c3a980330046428c1518160d8c6064c1586ea0da460a4eeb9e6204ec77553738ec62c3a9a8d87716694b5e30b8588a47712ec292923b24e54b1e8e483b301313c2696397751e114b1e0a381431ebd492e28a8426a4631cbcab1517988ce449a6d2c13f00ed36662149536903f1b1c37b47f78fee207c96b4d8f81e637c26a9d5532e25040e0818d9297670a2c5d941038206354c0bd86731c29354e0bd828b085e0bbcade98a310da0ab49a8951d1b49040e0818d531b1e05ec33f8e1c9b1f45e4ade4d5382f6183c6cc867f1b1e1c740a7817b051648c2081cd9301e6040c6a9886d1b3a5a0cc688df92dfe38026a9c17b05de4d446ce410382f603cc963828b085e54743eb886d2bd614bc08187d10f9220748cd924b011a620c0258d52a4971ab418a816b02fa38043a5924b0a5616fc2434103885e54743eb860f05164cbc03d80050002001c046810102064dccac252c7a58e45e643692ff02f60a2c8bc5351a5fe10bc145932f00f6001c0969350aa3b4bfc99780072a394b1e0bd98531c0d3586062849b017d352e33e80410522465420994cc918f016c1ff42ed8fde043216fc0a503ce1ebc3f8968a82f73834079817b1ad606be6ea82df05d6508414c815715b206bc6f142df810a372c1408de282f705ec1438de282f73554706803f05be364c8bc817b1b961f341d187c9233a1f4440e8d310492381c6ea93ff1c2a1854c9f94051bd50b7e0bd8dcb22f21f2442987d1103a00fc03a8d55008e0bb46f594cf2e2616cc6ea986931fa38520bdcd55328e385430a81f322f24bfc43687cd07461f248cd87d1103a00fc6a580f305be3584b418d9d026e378c1a898213182325cb9b82a5073e110c20c84a7096a05ac13d8e01258e002c0f492731b2638740bd8681118d4b1e03892c7013d651e6ea842d05d25a8c6aa8e0731eb00e4c7a593f8c2a5cec92d8d93054a64ce2179186b1a3131c17582ef31a15a8e14b82590b42087a176c07105da0bbc1f396a2ad070564b4159278c2a557ac8cc479124538a6714808eb21700ec07695d6917f22fcad58684b20f2bec5788361160563460c3812ab18f002cc6858a3aaca0004c1c4c258ebe1e825aac1431b5d06ce4f88361140906be1a88d9c835706bc0d981ab184906be5d481af16a92bbe5778af906da2c3ac46c36d2b09369e355869905da0ba414a80451b4e169c1125425a84a56126d3c295008a369ac3ec0390cfa5332ac3c86d2b0e21aac3cc16b2e115e8601c988caddb079c021990a8caf04bcb8440f381e6195c6d7560f86a22a2aa96c2f505023222721c35118ad195e6c98d55085e012c32b82eb05de05ac0b781791b3a5bb47004e29a33a3896435959e9b4f0964c5140f381e636ba541c2491505353e214952c81e703cc6ea8d4f1aaa35aca168dea9ac354d46fc4d4f9aaa35ac2a991d3028603a4b0687cf085a49fc70a81bf057a5e82478c55311e103ce6ea8d4f01e535661a88aec81e70c5418380f31ab20af4ab48d5501d2) (q (ReplayFast.packedGroup 6 0x216ad14c5e1163d689e3b58bc89b4f369c6ea5a25a80a1f22d11c1832531688625485332751369601c8da50f9a1f8cbf8c0a52fe1687e0259312b0bf079c141985eb3f7467443596feae0b5bfc2549704a6fb0294083c28503ce4df4cfd87af0fae206404681072b09687633997e6b437176c49a5a198bee113ad07c04b341d49263389248ae97016cba55277822e068265cc039249132de2ae818f24ed217e1f1843310bd32d665a8cb90ede32da469c2a511a6498ad0bc5372e4568562c98acca32f465caec5a138c4268460bd8df0b41f4674aec5a0d81da658ad05c2a52bb1682601f94ce96032bdc1b08b00b40f148c1db80dd0eb61a9424547bb873e03243dd59fb902e079ca5781098f5a0424ac24c518a96153c8264c3d8a3e4bba59dcb3b167d2fce6178bf30bce30b261dc28b1e412fde6288c3d17ee30ea628d9fb18a21df46255a058e2e4a5a56ac76315a9680e1d5875a896767fc2598efeb4031c3c8db5219828e4862cffc1510286413acfcc03f33f1658e2179962b3fb108c20e8034af0b108c27b431f863e5e12cfdc779157167e60a8957f283a031acfbc4991271344e2618528874319441d04c3f95722aec3b18ab6983717e4b614c059836301461f42f785ee344a69dcd3b21f967d6cfb99f5209e04cc7ff59f7a1ee3fd409a903eb3eb05340a08fd2b3e7054c87a59f1829e431acf7d10121f214fc87a59ed81320b0abe7c28730413fe61d481a0980b0dc46024eeb80be5f3a620cc41183b1ddc3b18c4e97ef1ddc5fb4c199832307424c8c1a92f325cc4c3848f12f134ee7fc8d3a9a2b345477596f782a25bda775cd151dd567ae21d860d0685462e7998151220d37a687b81511e5936de5528aa906e22ae26d5cdab16020dbc5714dab870e0dcc56c4d1ba2fe182264fc287193d31fe80190fb027a3cf2629c6e10dc61e82626c5a10c11312662492f321f9312638f871d224d31066268c510ed6314a60acc1517ee1df43b28c4097ef31443c08c3e91bb312446e8bf70bb62fe246ec5e711b931265fd8c4b0bba312259dc5df16752cf62ee8b3c85ef0bdc68d85e11a3131ee2c58c7f18f534ee77c81331e15345e1448f2c9a2b053c09c918a9a27345c68985db1a2931fe2f285e1136d31ee4dc8a6f0bc6298263bcc7718fe34f463d8d3a9aeb36ac6b28d75029a359a6d5cdab1bd205246db4dab829605546d559e9874a0d6a02cc0590131679e02c82b5013d67960a98c38b3c7435433990cab3c30fdc24357f18076119cbf859dfaaee1002ceec15129b1676e46d87bcb3b3226ca6e95f0b10f00e4c4359d7a3361ff4b4a52eb80724baa6a3c6750dd2351ab90c179095210bc2a687d710da223404897212cc167562a3871b2f1d674eacf99d180a253faca3c19722f55c46a7f9718a89b05e4a2697112d2962c62469946a81305e4c58530980a64c2433b9408b39f2874ab059cd8c2a026c15e98692b6a027433491910c794f96029843527c9672e37991c50d8618f2ce4d53302964aeace3c61502b6130414c8089286a1902ce2d4b32be2140c22059c3885265dca02910110d61a0444d59c1841a6642cdfc6b50bc21b62386c70d0ead46e603891b8a9b71534a6d94eab37b236404c8057091166ee1a29896b37313b439c58adb15a503c395859f0c8962b631f86410b3e1664c564e9da11643a41248e9cb36f164c89258818fde205cc4059b586a25d840f388512b09024e30980928a1710c428558d7b1ae5b92cd9c351200966c61f3840ab0df0d448015467a1260d447ef4cfbb362414a2c0c58103e13346668836119f5408635486a309993f6e1a88fd29a7343f41a88fda99cf0d446734c7d8862519a2c3c03303e21aa4351858730dd31ee2ee8c7a98f305e40b7902098ef31dc69c8c790bae31f269cc5e50bbe34e277ecefd0db131de2f385db0bc231dac62c2cd318966c6cd79054adb75b6c7c559af8b2640c2cd6c5f5109523ae32688eab357191c64048eb8db61a1c46188eaa05344041a89028b16f472c1d698b6b3530c5c184825ea60705f498159a78fee22223eac54d258a1f52965c6690cca08f42e6400d801a54e2467d2cb0f9d034e46780d2b34b00e49bd5409a9ba56f28ccd409233257a2cd1d6e52806564acc2c0a5095e00eccc255d1aba21f7aa4ed5330f9a1f8c1d180e90286119ca4e59a188ce2ef2ccfc1470fd154ae028952ab33b236c2109404b3370a149b459998d9a47928f8c0a5027203025abcb57017247c25abcb570176303accbc2c1013d665622d84590251664e45088c09dfb311c343484f8efe0d9c1e0884f1df920d63818723106a495acc8c33b2da1663e174833b06454eee1da93bab31b17bc9db4cc199820da41c18381183d3306cc68c0b070e3302cc6c37106de304ac70c38306e232eabefc0e92fbd3ca61e0920f11c13c467948f10b0370d8c1be837519813c4e87e98e1050a3c4abcbd5f729ea50f29c1c3e300a24e0aa2bc17328ad5e0e01f981aaed706a400a51e784a6479ab94c3e32ed505d6039972880ab05d402a507b8a9a41eaab6c23d2f2d3486bc0978287870e4c1e147438e8634829fcc3e327f11d562ae956c83db16740f6419183221d52b6bc017292d5a4e14b962a99e70cd4b6b445f81ba33ca06cc0d908bd4cce21a9332a68f10dc9a3546980e651a28eed83b23b9) (ReplayFast.packedGroup 6 0x68825bcc79b2b9516ae164821b0c7611ac61596cf0b56112c87a8b7908ce445a5bccc9d19920dd467745ab8c76086c09b82c918565b3c2d085ab16f211ac6824b799d5a43dc0768b7917160dd45d24c2b859211ac10d8215008a1884c6f844b1a0e05ec61584671e725d0489185390856332c05e960cae831b949f3c01f003218d46f8c4270e0e130cb2c4d09b4660ff2615cc2b18c5341e23591173536119c615cd070bce34225abcac7163a179c58f478db4ba2d5c615454f89c213b4a1a42c98592007c00c86350a9e5c0c225454f8e5e16848e282c9042a007c00c859d0c6a1b2c2139a13260e1b94c6f8e0885931b2c31d86350b420064022821b0592005c2ce98c934664c1c372974085931cbc2a78311060e0bac08183d902be0b222a7c4c1319104de10d801f003218d431d878d026e153c26084268a9f011401b87191aaa35ac6fc81511b5e54c4a1687cf1bd646f4c6896f91c0104de1758045026e1cbc3c88167059330046f141378c4205ec1888705008a007c01b80190e321d6c1649927084e129c70e8d6b1be237e409b8daf0a9e4ea23c6c7050dc6086c10a8045003e00dc00c80170b3a168431a863b0d965964d00878d084e1324d4f92ef27ce0edc1da9997042a18ec16a9aa11d363e8c7f49199219d6a860228f20b53f1c64397878f0f22059c68a918d180243e487b8f2d3442114487a5a9785ba431a3c6c7050dc6011400d878d243e553c3af93b90e5e1e44c159a9702ce345460088dd21f51e363c68a6d06120b22d4ec3170b9a2872d00c6e33402109ad19c6e70e1268cad4dcc6d18c612646325a998b5a0a5c2d35a97862e1d342e55a9585764a6a9aac43326a9471e1a391c6b5271c14361878d0e696a4619599be9b5f040c6d75a3787520e9c04e43dd874e0b441ee482785a268da170c2e1104e460ad47c77f078163be06e98eeb51b17543435a8ba7f61432d44c34105a60f520ffc5e103fe068acc9c33907a9483e19883c5241e66fa343c64f0dd6664c3435a87897613d23e9c7d300f54d5e02e840092ff4d5c04f495d92ba25940fe897eb50b697477f812f1dd9593e064964eb5070ce41eb5a818dca08f419157a3a49e5e8ad3fc665047a19a2d3eccf11a3e0d9c66f55e78082579a11cc2390b9a0fac01a5a7b8c2a1992d3cd127336e428ad3bc7250c7969d65dd812a97fb0db45fe5a738c2a56dc94b9307237169c6d2991b8a38f08cc8e358e3885e638ad37c5690f51543ea879414b4db2ccc598877b161169ae29c9000b4bf19f4d2f5a69885614e4d33c28b1241543e456950eb4cb01e4d31d2ff10da326aa67c283299d19662da86592ecd698637386e507f504ded2b8143026e4a347e95a5f851660e2d2ec14f026e3fd2d2dd34d1ef969669189100b4af04dc0a88ffe834b0c3418481a4b4ab18d42135a53897a108c9fe5a518976156c91d84f0b49f1324b2c5a4d86720d041115a4b8c1e0a143175a498e4a1cac94b59258bda1992b17c5b51435509e254871b284d49b6383926ca4af0c5c18482648a431484b174839845664923fdc39d24ae05fc3fd8838b48f12a421b951ab48b1854ce5554b910220c4aa584d8a9e714cc25494f2b487131c0925a4180a201a42ee9712a6fb010c9be55ed8a6612a4af65a3fa37a21c4b7f5a3d8c1a10bc14582ad119600140009197295568eeb9385b0ac97103cb255a3988ba147c2665a37868208cc12f4b5f982202ec5af42edabd205f425a80a505da1f5a6dac47d080136366c697811b6968d62618426b4671174b2c5a31a58e0682a01d6e528064e122e3c05f0b8e0ffa236c45908d967362a28920a5db183c14492ecb243012cca0590f8cfa5b8aa84c29124c5267e0d083b70cd619a42c185cc860b00e49318435133e1f2446580e701e2467442982a9054e0c14a5993492a116246228844f057a55a4ce65821881e581a2d8c2970b61479e15e91e704b24d3404e82db002e0094c4857c1a392015c16b979b04a15e0e0228082ae2f0e943ce83d8ae1b1e34ab055cb868a1bd2a6ec3450f3e207a9f3c3ab25dd471e1d997c09b4f1afc1bc82e09b271b1cb864d598d924f9a08ac11506b1037e06f95ca8b57471c2d586c30f49209e43e88268ca71c3490f86408c971c84c1846498502643a209c4790832104c29c86491122142432586532b822e36a6e83ee8c9311e4209885910e219225aac53b2e2d06be5aa8103835e040c6b58de31b4e356417a8dca82072e34d1881031be12e366f18d551b2635ac5c696831b3a5e0c3e4919b026e00ec0d78e0d05260d44c1092b7054a12d4ba38e009ab32e34b418d9d05d60ba46ac4d93971a5a0c6ce81af05d60ba46f18da702ba04e4c908dca971b68c46f881af1aaa1a6418386ad062a0bac1748df908d2364c07c953508ce03b46b58b8d173a378c6d397fd05ea519a6c9da311be237e46aa99831b254b761e992dcb4634a346fc8d550d320c1c356831508e203e423380ed152106be0d78d6b1bc60a1c310817b1be24a747009a311baa68cc6e58297035e35ac6f1814f050e18840bd8df105d636741a89a3517fd68ce0d78d6b1bc6053c143862102f637c417582e905ea68cc6ce8351181668d69468166b46706bc6b5862102f637c494e8e0134635a0cc8f8df8b45f18f414b85acb45b13a42345a2b8c2610cc434485b8cea))))) (q (q (q (ReplayFast.packedGroup 6 0x25761f5802707ce1c2c94b86c327ae2eec44591c929820c5c1d28ed71e8217441568cb513ba19344f14305883e4e943e5841d07d200b41f396dd12ba2eec4fe8e4511160c641d7848708a214b42b881a9060a24d24fec41f0c7a27f453b8a730ec65d0453749fd883e18f44fe87770eca5d0453d49fd883e18f453e876b2e8229e24b7c5f91461257649a841f274a5b743e5841d005a27f40d497ad1c8a25ecc6e895d0f0605a44c4495d8c76107c9d2956f14a61b3c4ae919108a1257620e8031025605a44b5896f28ce0b4c4ae556f8f960fac1f39915059e0b4ca6086032ade1742c8aca290ed6288ac6ec97b03521f2c3618a5331ba5b3c0b4896eb1bb1dcc4a057adaf5a113ac68d89d144e1ddc511589d8f061dfc53c57ad883e18f42fc9788af231e0c52a57898f964a4e49c8777127927f620f93a52dba1f2c20e83e900620f9c182863d244e1c5c949904b13fa04acd0384510a3a646482857418bf2113a4fed03f1fb628243bb8a070bf227f2949c41f0c7a10740188451251a113c2fc9293025a04a4d2b5293a5261ddc3bf898903aa288a949c98f14f207543c18a26860b09fc20f93a50f96107401687191c8a5d04228929d0a5e113c4bd9293060a487cb7bd561265a17dc50e52939d5e3a3c75684a900822926bc884d892f71074018812d12f650d4b7b497b883a00c40968155027a50d47ff430587d20f9c241852f060a442c8918479149225ec3b981d514210c1601c802707ce01f43e791bd25265e3c26c910d2002380c6ff84192b1e0c147dc574184fe009c20f93a507ce40c481f8e81209e36c46d6904b0082055403e87cf237a4a4c828854709b25e3c20c8fd3060a5d647c656dd8f96107c1f4863f0c82489c382990d13a627643b987710ed6271c4e7968b13a957beb9987052cb13c963f788173209127e425892e87bb0d041ee449387d20f9c49c849f092623d47928922ab8700cc00f8027006215dc492542fa44e18f24dad19d10a662724d9c5d307d626cc4da85e30bce2974a178a66a9a366c422749a5807226924d9c3eb0bb617742ea89b9285e26caa47c5db0bba26e2a1dc5e7136950be3629a98a7cf08d42e852d1925e19344a051678d9e088a4fcc9e706da27e23e5ceb70f96416407480f511e9252e233894a938327044e3836913cd27061b183611381387e00f80829c37243c1b089149be35014435480f845609363dd880f04991f2e6f8841f004e435c8908eb722ce3d0c01c978b25a242b49d2913d0f963f049a69885227d1f2e20f8df11d6e459c7a1978b21ae4b4485693a5227a174c01c83e7222a387c70d87cb26654b4675b91671e860f9c88a841f2202579c3e4919d25a23f049d99405227d4b466f8912107ce445475b80510852459c7a190d72202579c3e4885307e200e41468921004e544c963934d22661d742808940a2cf0f9c88a8eb700a237c4890842921ae0f8400f92650106225ca4a912b02ae42b489e94ef20113c262e997889c670f9c203891c9be34a348958467251a11ac48f4d7bb3ee24924a6c48f093a2532684c28529a1341e2a0964910d64674677c2ad2b8530a6a4784a0983f30a41b08379183d332603984c128a12e9634b9914971712bc09d92d08ea70d74a1d46ad877a5ea231ac0eb31b916ae29e850a87a31d4ca60435d85de02acb2c42c983025eb210dc48531a2121a09bc5a1026e103c2d583d10c7618d4164835d1a122e9410d8215008a006400b960908a268cc2b5840102d21b946778d0723c116ae2d0840b026d0f462d58ba486bb2e2c5d287250592086c10a8045003e006400b86350c76332421391c901324b1c1ae83d102d233bc2d5c79d0b550f461ae9513030606242669a5702ce1ab4677879b07a26a0446e4cc99af62e2c5d282c9042a011401b863b199212cc0b48df1156a2a8c16e85e70f362ada6f8c4b300ee1f341d18fa3285e40da664cd7b19922e9410a801f006e006431a863b29f2431c0aa807702063e8c6ec87cd00960e8c03380e1084e2e9439296590592086c0228d0708b2059caf74d7b99922e9416482150c761c646aa8d572dba55fc3e791bd27ce3abcb7c8e8129f23a6a664c2c9174a43dc0a78b8b042a011431d90cd05ba53e43cd8169156e2a8c2f38ab497170b242d09125008a00dc2d087191af62e2c88d8cc908a135ee2d08e071c124f9a6bcc5a11e7916ae22885aa9a0f1c24d2748238856208a615c68121ad2e9636582c9003e006438387368b5704dc2d0840e826f0b2410a8045003e006400b85a10c6a16ac5d281371856341c183831314da637c8f184270a260ff2683c045042a0b242d58ba5026e30ac2d086352e82341a615c5630f3230aa09bc215174a16ac09b879916ad30ae0b484b317e504de61581371a1301146b54cef98026a5a615c5ab0a5e0b2401b8719026e38046158df8826f08545d281370b3a168431a8cef1a0a1724683d9cb31bd3416d3f91e30cc92e965d285ab0592011400f80370032168431a87191a0a341c6848d791af637c2684d11b0a5e15842138f09094e4ea2683c2c90b424492682c5ab0592011401b85a10e323ac46648e3322ce33bcca5914899df006400b86351a125822664c52f1e7a44b4615c4a902a24ea22d5c5a10b5630ac229911a985716ac5d2c2c9008a168479e953522492e2e79e912d02a2) (q (ReplayFast.packedGroup 6 0x107c20e83e912060d044f583d706360c441d583a50e2e50ba529c41f0c8127ae4818341012627ac1eb4a09883e17ec31f49eb87565b3c4f1c7cb13c324d449c876b1281277e17a89ea93bb26dc4d4877f137526be05d89ae932b0dbc04990d093030c2c8ec484b8a32120a1b7c5d3083e672c04987cb126a37542e989dd06de0fac1f389952bc232d4c6e89ad109631ec4c08a18935b299c2f08a5c932b174c04987cb126a19d486a89ad06de0fac1f3899506160d042e6943b14cd26b620f83eb07ce6a724cac09307ad0dbe4ca89ad136616cc049841f13be176c1b78a23143a0d041eb49df8f9626544d686e914dd277620f98c49367523c4f08a6e935b174cc8a89ad068a287c2ee89a8932b174c20f99cb1302175c2ea8a6e93030eec04987cb130226524d6c349322926562e983e914de57845308cb50c7637546ec95ee93031ba43e5497b8dc61e3638292968bb30c9c6d343e1aaa63c821b7c3e721aa16d4864426b8d8a16b2049c0930f1a25ec1f383eb0b921f2c20f802d06de09ac31f93d90c7a0a5c14c83e11302265452f85d70bb229bc8fa89b6932b17544d985db23ea29824c0c27f0f960dbc4bd90fb226e429c8928f3d26f6055432798ed2bc90f8620f80930f1a25ec135863f05320a5c13f863d0f960dbc01683eb27b20f9c2e483e1004e299452e899521f644dc85391251e7a19e40208155223656bcaf28981225a1f4494e881d02ca4da4bac8fba932b26cc2f091f514cd25ee1f383eb0b921f2c1838311020636bc6f18deb1c0e38541ec83bd2c5d09ae20f87cb01261e344bd86412e660dbc1f4965931ba09aa1b7c3e707d617246f68e092f5a3862135c0930f961e344bd973304d600cc00f91fb23fa0872135c41f0f96024c3c6897b0c821c2c1f383eb0b9210740188305135a32d4504826b14f6282c3c085db14b643ec89b836f06d261bc327899513ee04ac4f183b32ad509ae3b589dd140e0b4413589de9413299c3b58a6a93bb1dac32689b90bba44da4d6c7cb01261e344bd8305083e1904385973314de29dc502876f143e09ac4ee82d1242e5d124bdc3e707d61724d4c863b0d8a5784d0382d32ade25ec4d689b314de29944f0c5df136d26b689b82ad1f7525ee4ee89df0eee27823c6c0930f96107c20e803107ce56dccfb89ad1c0e28244bd8d0531ba680432087792bc21a4c36986d10532680c1d583d91e7a147494e81d503ae69d4202878c92f7282404999f7135a381c87d841f2b6e0fac016863f27b24f4431e827f05325b448538f3d12f657943e8884314a5282604999f7135a381c87d841f2b6e1f2c1f5802d07ce0c2c2e686670cca6804d0398dd25f61b3c31f93d1059e429c504937ab40f107c32082cf2bc1680620f83eb252e1c14d178640b3ef107cce55915883e29b437a94d78d8a18f251ac3070d321bd24d6c9ad012653424d6c0930f960fac1f399150d02535c7da98690812212c51a85e71359535e1f387cb01262574c8a86812212107cadb843500a667dca6b98dd1a09535e4ae83eb083e56dc01692fb07ce442487a863f27a209fc14c90a11e6e079c020897b29ae5792cfbc7cb01264a4cc8ac3e7080a28c2c6ec41f07d600b497d98d18e0a4832c62ce09318a56dc70c58c587ce37b437297ad8b6a19d453257418bf22472504c2f514115b1e3e592032d821c1465a4a098f9628244f3537b8f96297cb638a1f2e8229bc3b78a770e0a2eec901937b13e15d06b6086c313e24a5c385937aad8f0b4cb6989b703fa27c24e5c2812d8e17e44e556dd8072498c97f9332ad8f107c1f4863f060a1c149134c5198a2445c2ab904eabc363445398a6f0ef6287aab7c027059e47223bcc77914aa295c3bb8a508127024c7194a79931e26143bb89888ef31de4539878114f11de63be877914dd28ae5158a370efa28c2529c2f514a54dee3e58361140a1dcc3c18a0b2d8e281a529c7190f960e3c4f88a098ee61e0c4fb96c713e527f665a8a770ede29ba4b5c9eb0eea27da4aec1031b1d024e20f93a50f96007ca4a895d01260ba41838311020636bc6f18dcb07b20ef417a89e692bb007ca4a8027083e4e9437086e31ade355c6e78de72b6e0a3470c830513fa18ec9e595191b2e0b348e4430593b2274c3b589d48127107c9d287cb07ce0c1479a8f151ca23cb401e809313fa2eec4ae8f3908a2159c2ac8eff26f63cea4aec41f0f9627f431e841d00621c7c2288a7314120d4477681290256072cba083b70a3a5784c6883d931220692049c3051e5a107c9d28f150f9610741f5802d004e00c497d895d050225ac04989d3140a11441a88eed286a04ac0e58eff077a287c16791c92982277476b82ad1e8125ae18287cb12ba0fac20f802d25f63ce4796841d006211448c8812b1dda05041a8816712d5024e796841f274a3c543e5841d00620a0404989c513b20d443b987710ed63bb44e389cf13aa50d4095834503aa5b12049c41f274a3c540f38f2d0502009c72883e71e6a01443e5841d006218ec529956f1e8210ccb6e91c91dae0ab404989db02d60d440958eecadbb1f2c31d8a532ade3d043618e51083e4e9478a83e71e6a0fa41529459103211a442b96790c9a33f4521556fb4f639162f9844e94a7294ca6082cf196b64543b9878314f5294e1f583e71e82631401391c91dae0ab44ef876b13c5) (ReplayFast.packedGroup 6 0xb4c1eb8339017634542ae956085a706940e881d5006210740e78125047e463400f808303ae26a42e980930932269c4848915121623fc47a82d305420b8c080890303e6367c199880e893306940e881d5003e020c04982cf135d08fe0d281d103aa024c20e823f0e7266ec4f1423f834a07440ea8031083a073c092801f0106024c3e5823f189234544c7423f83aa107427b94dd252629bc53b876314e507463e5823f09321bdc3bc850b03a2294453b84ef0ece29ca3bcc4990dee024c3e58739189229cc52b877114f907460d2823f093207446ac878d0a1712640d2823f1ab2057437b845101261f2c28589c68933069411f81d101261f2c3bc873909de12643be8a55129e127451d477d8f0224e224cca5114de126451e46f781266a4c1a287cb083a207c2788c49127908fe049841d07d208fc39c896f09e5142e20f866932a219944e580930f9600cc00f83e7068a47e41eb8223059e26f44e7877113b108fe0d289a901261f2c20e8033003e009c3bc84f50dc20d146ac808308a21bdc28589c72ebe597c4e5832307ae095415b823e8def261453989f1070a37a205dc41d0a16075c05d84f729ba4a4a05dc50b1a2a29e44b280bb1285142e20e84f51a2a263c3be897c860b30ec86941a5926a0f6c049841d00621bdc4af89d10e720c1416982cf2ade114495a852f337206940948e1f01261f2c20f82a113aa1cd438286690a1619c469d88fa93ab00cc00f86cb22cd069620e8031074a1c2c9709717034a0492182c0930e72276c3e5830513aa0eac2ac956093a35b3c37b495f81261f2c4e389cb12be0d141ec495f8f96024c4e389cb083e56dc6c786f707b626a41f383d9061a257c16786690e0a1cd436584071a35257e3e580930dee007c4af99b913a227564e7878113a9257e20e80311c3e50d44d39a8512bd276e00f827f13a3470c4d349bdb23626f24e5c41f12970e9cc5246f78f964a4c1ed80930f960d1437b89c712960aec1ec494b868a107c33483ab07b11bde4a583451352107437b881f0d2613c4a329a030a5e272c22785f3083a00c41ec96c5074a04ac968850b87ce444c82b913121fe142c80349cb883e3914332494b9352272c4a58345083e113c2f98a1d07b1252e07a834501261f2c40f89d120aa449c075894a93a319c489490570e3603ac4aa49cb8f963144ae149c7938e19fc338911e938f447433c913a92ef18944e840bba9ba02ec4bb495192a202dc4f849c1a06e04bc7f449bda1363cfa4d7c9a7121126a63e58093126a53444d4867b0cfe446a4d4d1350d0244724d3d67f0516345a4c4ca5f0c5629ca4b7c6cd08dd1e364f88951017628f238bd0f506a23ff21b7c1011fe9024e20f836f012618f20d9c1311fd1024e1b780931bb2375438b81b304821f2c20f83eb0066007c01692fb0f1a286450f896f210e088c901870527da271a4b7c1f303fa5b1c4f3478d812637546ec90c707d6107c01692fb06de1e341eb83ab074a25ba3c6c033003e0ce4d26878d210d25be863841f083a009c01883d72fca0ea4334809f025647621b7c0931bb237541b790d10f961684843896f0c76272c863496f8f961c5c1b7809321a225bc4c48a3114565a2cbc4498981260dbc86883e90b3e1f2c1f585f92f1229bc539876314ee0eac8f69a83140a27c41b690c692df28342fc95e08e2f0dbc04987cb07761c5c868896f131126562fc8a3693131c5c4f5496fabc217e451b877f146125164b795e08e2f0dbc04990d101261f2c4a2871705d21b3c6ec92970e0a0eec4fe47178126107c1f5802d1baa1c5c6f392fb08d6321448f47178366090438b8093083e0fac0168dd9210e4bec3c6d0cd08d61e324a2c1b30482024c20f83eb07d200b437086c313324fb4183871725f611a486390cd210e1e3623382f513d11c5e019801f0b42088a0d9c78d03661b0c370841f07d60fa4016899927da2f1c1838349128a4bec4d38469135d06ce4d4878d036626543e5841f07d60fa41f389bd0e2e35041da863f0c065584ce089890f0a1e0c5288519148e123c4dcc9b9147926261f48a6f13e61e1c52a8989137228fa4c4c0bb017a254c4c481d301e91c5e3e589a90e2e27f24dec9a90e2e1f2c4fe878d132a024c1f486e30e0a375491349a98e2e26a43c687cb143e26f44e28cb4937b1c5c3c689a9143e06cc3e583b52ac226f44e28a22937b0fa43c08a170a3228442478a0f13731b34d16478d8e2e26543e589c10e2e27743e541b38e2e1f2c0d989a90f1a26ec3bf89b68f1b1f2c0498717036626a44dc86e10d8626dc3b989bd1baa1e324dcc9a913721e0c4db49c7996a287a0d9c717132a1f2c0d989c1abc2107c2fd863c87c343541568fa28367024c4f081b33352222a0d9c9e10f96024c4ca871707c22704cc880930f96431c48c8da7210e271c3c381b2938f007c04181cb13bd27161a489989383431c018841d0256107c48c89c11fd217d41a886671406276c502864f21a927067f48351140e1e0c50243e1853a0f845048a53138e2754cc8876f13b22eec4e289c1218d27864ca8a5d0b42107c31e8bbb05d61f2c445870b06364a5c36189e094bb265438b809314ba168420f863f338231ea8eccfa321aa3fa4156835113b5381e8638da7877a40da63dc91914d724544878361218d29762d089eb883e18f238bc9950126))) (q (ReplayFast.packedGroup 6 0x24c1e286891239134649a8093066a1074019801f004e00c43d48925047e1b1c49784f1123e193c26890ec878b242c48c83950126009c8e48335083e1de494783c50f5208fc33393b9122a0d9c86343c581261d841f3879312721acc19883c5109a234478486d88ef30cd41f38f8d207240f446084510ef26462460c335207a40ec1f398fd20711a2694483e7080d1a1e2fb85cc8d0b0c3418e826489170fa41f380dd091518ae2eb80e28b4f00cc00f80270062124e24989248b2f298c50c8a6101c627b22bcc0930ec224f449789391256246448486b3066218ac2bc86d910f2165a135c41f07d609ac36282110c82169a313c62713ae25dc4e94627931218a43138a62866b0cd449e89b10d0e38ca300c5d3126a024c3b083eb07ce24ac30086250ba2191c34246878ba6024c49a8761087a113c2fe85ff0bee24ac49c892f0c4a1a1c344890b11820b444688919066266fa3cfc62512550cd6481893d0f3e0cb649c893507ce38cc227840b19e6235c90088d51186179c359833501261d8421e8451089e3bf4344855f0c8e189449585ef25a21e5c9dc8919065a24523cfc0930ec226c42e989351c6610f4228844f0f3e1e4c2f98919128223ac49749b1a9a25e2a4d7c3eb0d621aec35985af14c126a61bc836713c90cb6196839306ce6a3a475c6ff073223aa4cecf2d0e423ce2135c3eb04d5265e01d97de91570c5445540b7875602da4cac61934ed263e1f49a349073179c41c498587c668aa4bec37d31c125be09d9984909710c4be1477d8ec2212a2dec03f0ef9166e2cd85bc92d7017cb5449658d862de2290c45d0a41029e14280a692bf0c249b7495780724cca4aac03930451d3ec1d874e92a310d4cbb494f8002631a4a4c2812915251621b92d29287466c93c4929898e3fba455c30d30a9212e21e9162903f156c91d480f80765c523c6c04111550afe0d482be8efb0a4cc2147358dc261d237bc03d25410dbe09792ae85a71084bca4097ad06025a11fc3eb07ce66b2116c17d1fa50746118890a834b0e94d4140b98a36068205bc41f083a0c6c1d29a04812708b409680b9012608fc0e881a5016e11ac16940b78f960744407822d047e1da44fa836f016e25521b7c0b903a208fc4fa822d1b261cd20e8c1d101721b0c370822d025a107400f8031312e020c18392970e1604a405dda5d1e5a04e4776409381761bdc1b78a27017208b409680930f96069462446f7817208b40968093083a1b0c382897b0e660c1cc4b436f817208b409680930f9610741b78d9309ee1df43bf86f7224e134c51e477d845a08fc05c836f1b2627d439ac0bd14810dbe11f822d06de08b411f87cb0efe25420d2c41d07d2069427b46f7845a0dfc979436f92aa02dc4fa423fa7da02e63e5881f045a04b404987cb083a00c405c836f05d21b3c37b812912f61df43b7823f0f1a345439a84e912ae1274521478d825a387a3bec2e90d9e25ec05d80930f9628a43b68a170e7228942748949093a283a279c3e908d10dbe05d836f13ce13cc2358a0f093a123c4a48929142113ce3e580bb045a1e343be8a290eda285c27484f28f1b04b420e975f1b3a04bc6d7477d8e0a1b8c94b86cd09e702f4507436f8f960fa43b7896f01261ce4116812d083a13cc096841d00620b4c8c88125231a1df41b789e5017a27fa1b7c36506dd1df64cb80bd13390b4e52180bd13ed02e611680bb0f96288c3be81d109d228fc16987cb045a02ec511877d09d228fc39a80b912a51cd63678a248def1b3c385873485a702f44f9422d845a203c37b88fb01761f2c16995e10f061e142768a5085a708b440786f711f61f2c16984ed0efb250c52a42d3845a02ecaf087ca845b203c37b88fb01261f2c11684ed3526212c3c3877314b508b63be822d101e02ec04987cb07d600cc00f93ed04460b4c362877f12891df63e5880f04821e343be4945928a169a3bec22d05a61dfc3be422d845a5b04116880f0dee23ec04987cb12721dec49e87cb09da1b3c905823e845b02ec3e5822d2bc208b440786f711f61f2c27689432f2229424a1c7870f0a29ba11fc23f14b61dbc52a423f8f0a1dd453d422d845a08fc3c6c8fb0dee13b440787cb138a1e32425ca770eea29423c6c9b70f0e26c211fc22d0d8623ec37b84ed047e203c04987cb0f1a1a9c39a478d8d861b8494b9a930e1625ac0fe909306c228043ba8a0a845b08fc3c689f5146e08b43e089ba845b203c19380930f9607f4854884b214e17cc5398a690ce208b2425c7cb0cf629ca3c6c23f101e1f2c3c6877f13e20de40fe90928f1b203c3e5877f0f1908fe40786f711f6024c3e5884b07d613b411f980714961e14530423f847e292c3c38a5e9097203c3e5884b14c61dfc52f484b8f96024c07e80bb101e08fcc4e8944901f02ec48c46f78176024c37b880f0e72289a40fc0bb2bc1203e3e5809318911bde3e586f70efe24d23c6c9b70efb1f04518477987d20f9c42546f781261ce449e450b8da616ba24cc285210d08fe1f5823e85a7024c1f582d30d8a26542d342d38066007c9f682230f8228da11fc6c50b5d07460498738834b1b1c23740bb8f9610740d281d103aa08fc1d580bb05a61574cdd956114f10b4e05d81a503a2075404987cb0e7231244c740bb834a07440e781d500621074092823f126a0eac00f80830f96) (q (ReplayFast.packedGroup 6 0xcde18b85c70ebd0cd6c6f918118cd0cbe00f92ef33161d6a196c4292bfd0bae59b85e5167d0b8663391e331bd0a8e01f9a5d00f909ae1f184a9267908fe8778249211900b61bc802c83ff19dc89a41d18cde43ea071c42911b6575205bc3ab068a1e541ec40938466199a019c30d257900c6433878a805b1afc2ec87b90e45009e1df86c0803f024c11f801f016e107c1f583e90ec21e643c78031005a16cc33280330662074417486cf04d624d44a092d1073207fc1e082a334921abc37e870b0db62454474836311a2242401380e285470c3c6ef8e412da20964c3382170c0509ae2d983eb0ba626cc28e82130b5907fe42488e3109a2344018839900660cc401680b7047e1d8436c868b0d6e1b6c326832c83a308fc05b878f128200cc016876103fe243c0e888e911a2686c47041d180620e64019802d0b6608fc05b878f0ec224d496889150bb61b6c470868d119a22742db93d703a107fe0188399006600b42d9823f016e1e643b0890f06620fac1b088931e5221342e9851d104a1b2c2d681f32da900ce11f80b70f3224e2016c23f016e1e6449c8935054600b449786e5006607fc018823f016e1e3c3b083eb07d2250448789030732238435c88d51c36204c175870b27ae1abc48586cb04d620e20ffc033006208fc05b878f0ec2107c1ca85f10cd20b84487892b12120dd40ff42e1806202dc9eb82cd14d500ce11f80b70f1e00c437286cf07d60fa417486af0e1600cc37e876107ce0b8446688e312820e8436d99ab12150b8605b86e50d9e0fac1f482e90d5e1c9c01883310ec21b6435b91d1123d00b611f80b70f1e00b2151c23f016e1e3c2e9802d805a24ba12fc7050d864ed211fc4511c65038e11f892a80670e641c98a0a8063007c48c40278d6a175c36c401f816e485c05b82a3123e1b3417088fb01c6007c01980270062243c27984e9124a097c19783a5122a0dac863432f816e0a8c48f86cd01c61f2c1eb8307068a25ec49c876d1281097e05b801f0066009c018825e84730c3c18d83d481c7007c1708083054602dc20f841d07d600cc1f480270062024c3c8879d07a611444ae891f124a250447d89350d9a038c19786af0dca56dc92f8238865f1074018870b0e4e04a4773432d87d226e2170c0b705460fa448f86cd09de11c2016c3eb07ce00b42e442a3812602dc019801f004e00c43ce879b1af508e69688e3e81c7038c11c425f8f3a1e6c2494223a13a0a0478f40e389f614042458922816f38cc11180b701c6188412f823f842e08fa071c3350446024c9479037083e038c369863d21a5038e04980e307ce0fa4228855f09064c3c111833508d2289448f894d1d3603bc4a940e39ab2088a05bc0b70126113c1118335083e190407187a31836189c86940e3812611440718793054502de05b8093251e38ca05bc22306720ba4071833507d60f9c1ea8317016e272c36986c90ba2180c4d842238446038c151c903065a24f2111c2230546113c2fc99b085475d04bc5422381c600cc00f8223083e18f419a82a304be423a151c0e304d7240c48781fd1255097e300893c8473141447f402d883e007c016802700620f9cd3f82390cc9038e49e80e304d60a8c071825f12790a8e108860084d7038c310893d066a09ac151825e84d7038c3108335003e0a7c8e1425f926a18a4484423f87d6142a071c0e3066a24f420f825f0c7a09ac170832f047e024c3d183b50c820c941f492b30e8e489c97e432f85d20bac0bd90f5135227e2170c23f104e24f4049876107d60f9c0f982e104d6084410989351272242448783830346174c2ed849e864b1b8437187a285c3107c31e825f866a434a071c093047e08cc19a802707ce1144227856b09a2102c2ff87a30dc60ed407196ab238e67b2071c935127a08fc119844f066e13441f3840b0ba617f42ff825f064a07cc2bc820d0b2e1aec049876101c6286c51189e7230621e4d4840e38d760cbc0718a6713e60de417040e38d76024c3b086d901c623544f7887d23050c960f98627041a169c312859684bf24d422783e7081617fc49c823f04660cd412f8325127a113c04983e7081617fc20f85fd0c7a26bc26887a3076a174c98784510abe10f43b086d911aa230c2fd91d10ebe191c3cf86828bf708fc119833504be0cec183844f01260f9c20585ff0bfa13443d183b50dc60fac1f486d70d5e1d1c162451d8a3a17ec53746019256189449a45fb8a3a29942eb8a5e8b4f299450f8a6f14be18ac4f8451d935a17542ed8a6089a31144049823f0466113c19b8335083e0e9c3cb866505890cde1f583e70d0d08fe20f823f0cd20e5419a893d1282242c49a892f01261d9477488e911422344375892b04d61e8c3d089390d66176c36c88e1066e243c47a82e90da6075c05b999284d717ec135423f812608fc3cb87950b4d0f161568fa6872b0fac1f393e6847f24f40498335083e00cc00f8027006224644858935078a13441ca823f0f26199c4978451124a193c872854121e10e564858935072a024c3b0841f07d60f9c49c86b30662147433382350b9a174c2fb85f10db2311c300451d86621acc0498761277224541b3884f078224ac426971f11a224bc2ed86d889a30cd448c8dd501261b8c1f583e90e961d2435784d10f26147428c893911fe248c0d688fb3142123c48f43c5927a) (ReplayFast.packedGroup 6 0x1ede33f871b0f6e5982084c1e7050a183c40b810910611ad635a9660840b10a410295ea91ab0534390846729b5192e147864a91a31c842ff48cd8e4249aa461c6dd0dbe0fba460c0f501d62a6a450d4291d6522763a5895108421494294847502d655f491a94b2913356e492f424d80a65bc4339886b2aca467412694b2912b1c1c43e4629853218a2449c2f508ce03ac06145bb8b764b5a43ed5b7236e109a43cd4291d1d1bf602986fc90a304e47e9484f8cfa21361459a08909314e44904839885201e449087c90a5e6672419c7070999007e00f9a54904f007c9364825803e5c0a11bc01f046d037e00f80de81a3007c0684813803e46e23fdc01f286d1f7600f924a8f97007cc9347b9803e4ff23cfc01f2c851e6e00f92208e0f007c3834797803e557a3cac01f28d11de600f91b48ecb007c8d84749803e4622213c01f084d1c9e00f8b92806b007c01a4723a0f641d2381c2a52f9d1bae14b85a10dd51bf6156861326a91baeb4993e90db75514a1a46d985024da2249c01f2372694c24946c98c2a5012363c09d00ae0edc0d046c1b23a5bb22ffc60f050217fa35fd369252260c2256cd23279912ae33e8686840b0bd402181e705120f8c436886b100e52bc1028853040212b425585951132568a35dd4a329ea5bc213ac4b52745044e1a884b502fa505c3eb87ef102e09d408946b98c1e10a41f1844110da21ac40b94af2b4a4674429827b095a52ccaf880cd0ff5105e009841729ce080a35bc86d11022e2a35ac86d0e8a4bb2359c8ef10d51a3630a89508d171c7c2a592c52bd509d60078274819f0d440674689a72e2144bdf4687a6364bb2067c0a5019d032e0658e808d071c541af462b895214cc26c4627acce5ef22ffd7b32dd916de44184558fc6030a1f3c01f0c2a46e4037992707ce694c2dd863d2786673cd3d43998c2612bc1a887f71309032e2db839908aa412c31385ff019610a47c68db11b5a032433f905901e663f482840f380a212ec939855b0c561492065c5ff206e189c323839908aa412c0459299269a0af4142816b002e5b5c0418fd306b204b4065867f057a00f402880f3207e62043df885500d25c4c12085b305b619ac82c86e32a7d195601e805107c621ac172886b073e214c36e97128c5705ac23a808d246a55f2121c6e53099032e01e805108520f8c44d966f1aa62bac57f886b10de090c12386dd05ca0e6c42983a30566032cabe45ffa09611541cc85ff0c4d18a69a68017238517fe3238429209e36b42ff903e8c4f0e6482580510c03650482b45ffab3e17ee142803d00a210a41f1886d10d621bca57820510a60e8c25584ad0b2a5c4c44c80688b93101c48d45c78c2a61a4adb85bb07cd0e661cc85b788aa412c77f85a7807a64da2cdc28328210e662e3839920aa115481b904b0532166c2fd8615246237c4214844320a61a0482c459ba06e0a6421e840908aa07cc2cd956323661cc42d683030afa61a4a968f8a8b37115481b904b0b4e16da1ccc5c707324152245c13905d90e6600f9037053201bc82584290732649c918859b091611022cdc2990c2a03cc6f885c887331154825805108520e647c6859b0886415c4da997e8baf0a041e0459b807a4c621ccd037053211540f98399010e41240ad828105ea3f4c56b83512cba62dc56c42b18a0655f2157c03d08520f8c436886b233a214c4da91a329665c4cabe966f055e195415880cd048e20c4b70859a8b8f41542e3845503e640dc8258429053217fcab191b30c2a1b2c2d6857d30d2413c2eb8f8c8bff115482585fba0ae46bc82945b79f1e46bc7c8457bab3e0e7e01e805108520f8c436886b10de467442983a3234652ccb89957d00d208c41cf80cd048e1fac41987f9114616dc2bd88312b4a12bc0bf45f185025bb22e3d04b206e171c82a842901e60a6430a904f0b92175e6f884412dfe152c828895120b117266d998991f19171e827904b0852171cacf886b233a528c82b45c7a06e3e342d3c39920ad166e3f584af32c9165e435886f10a60e8cd20457987561e44ab0451d80765312288c5332b05142e156990a89a301448ce88532bb24b6cb89424d9aa608c4b3799630666093222ad04b09a211548298eff28220a1c81f445589a211548258eff0a164154a7d932e8a1740dcbcc90308a0b51cc4bf4501852e5a8cb498259057a419a279c295057a5f02277c03b0749134681b88972061127e25d953a89270a74aa2448ba0a214fc82c4471a462435a20fc545083d115601c8efe883f03b4a95441da9c65bfa1f5c15526190fa633f927087cf007c30a807134e24f62102c60f03ce1d1440388170c66623410243e581da14e4b0240c9809610bc01e967132c6110cab28243048e21b44358745102e467404680c9073e1ec40f382850c1e5614318862f0e061aec2c7887b07ca1eb422a94ae87830ab48cb9368877f1a5c26643a5809610bc435886f233a0e8c047808d1a624d4c15482a701924c8a1d0c67d34190e6621e8395802a412a173c59b05390b9617282e70f5508d611a85f123c506d6340926e836312d40be8511111a22543f787dd022600249e641ad82fa10e409f919e835706ac0da81b1035a2d721c9c07309964aaa063c4672979030e063800301850e0698a993a86d70e141c08ae286772bfc55a836b15e90c0619d82130601)))) (q (q (ReplayFast.packedGroup 6 0xe8c3f5808d0ff205fcaf694f304e202c2117c4a90a664b14adf41279776049a0b8c10907da23d4bfe822f02e23eda117c24d045e05c41f688f50212055ca1097fd1f7a0424bfe8e6b055e5bc41f496ff126a3efa157c1092ffa3eb443687451b22192c2fd424d82e204241f6824d10f2032a126d7fd1f2d08be08483ed11ea5ff40b88fa2840b00eca04417187da23d4029810902ae05c4a108205045e0bcc2e980fd087a0fb42048b19049a660c85b424d80a65b8cc0291ba845f04240ab94210ba603f433e832d049a5b7c43687450cfa08bc747424dadbe21bc1d185d3087a0fb420494c716310816084815702e25084102824d224e04240ab94211d6606a42148e0f215244ec70582af088e1104b7f913d0a5e541c897424d840a04240ab81712842449c102810902ae05c4a10824d02120bce0ab992a849b191c0d484292152195422096ff0a9644bc9b0913c840b0934102891c849b0814cc18840840b04240ab824d05e63ab432381a900a6042407f83e30086183c142892f123221ac17285450409246608483e91d5e4d8475b42f385e637ec6fb80c90cfe44ac9b086b9b296448a179c03d0c8e06a4029842907c61954220852f2662205c307828503ce52bc4bb827b094e5212126c1091d1e428c01d8dcd1b920e941f496ff215a4d8485241719d3605c41269983324243b2126c1091d3605c4cc18ddd1bb6422c064867f21ae4d8448c420583ce081435c4171849a05c417990d5235e421a179c171049a014caaa8e9e849b05c474d90d302121fec01d90872dc6433486785972dfd05c68698939219904261798171021212ac7f4824d13521eb4028897e8f5b499400b9a5a85e705c408482f30d76401a179c3ed11ea12ac12681710c42042421489af32964002126c1091ce508be2c99a4a83ef0bd4140820082e326a40b88109095654a4802417182123fa20b6c3510512183c097886d10d6205cc4092d504f605c40b6822f000a0acc179949e83eb4ab432b4109935a26142558429087a0f8c1f680cb02ba02940fa9265010e00dc13f81f7049a01443d689530212079c43694252de20d4487f495383ea12ac1f680cb02ba4e6c21e895321251eb621e824d00a20574043827f24ca00dc00b939b014a0f8c9a68fad1f2e0d440f39424849b05741f689531d4107de0fa83ed019612ac0ae808704fe4e6c4c2842907c6014c3d6824d13421c640fb937d2155093612686bb22611eb63d6898509560fb4065815d049a1884214843d135e43e44a9c13912f51eb64c287ad10831aec75a47ad930a12ac1f680cb03ea05741269265006e4e6c052862100de1eb43aa89a1103e209a3d6c9531d29093602983e30c1e52fa0fac1f509560fb4065824d219e5a647d1424db2963a6a0fbc6731c9507d602980a5130a10a421e83e31d3600ec4d88dd733c6374c86a84432cde093443687ad03ea07dc42049b19d36029425583ed019626143108429218e26bc09c84ad219d26be0ae806f0eaa03cc41389a0930b26144d6c1a913530fb447a498587da032c2558985218e2626a9490fc930b0fb406581390956057421e83ed12f7101c556494982722ad24a2c13912891ece02987b2849b555c12647b38f5e1ade3d984192cc512ae1f688f500d23ffc21e83ed1d5a1adc255894921460a5487b828930c5252601d80511bfa37e421483e329ca4df408491251f6e21b49ee96f122511ade034803b00a23ffc1f1912709560a6404290a321ee0a044a4835122522b648f0956289574334034c3ed11ea01a435b897b200a39cc214898509563fd24c2c05120062614cc18f7c930b368421e895d27ba25feca0900684db010c3d741f99d1e164c75940698d6e01a414c843d07da39cca1480cb010a3f7c7fa82f503f210248018af10492597456341f99fea3f7cbbc98f72d6d01a635b88970d6e07e421e83ed0ba6102414c949515ba00dc05284af08520f8c4bf805100d209b49ac497fb07e3a3a0fcc6b707da23d40529495006e508409684af053210a41f1897f00a207e43d793ad130a42ac3148f9683f3525401b8299087a0fb484990fb080e079cbbc8add270663dc0fc8af0930b653c05284af08520f8c3d793ad0d164294855868d215925fe7478eb11d420a04bbc82f531ee2b5a034c05108521fc492983a310ae21c403497130bba110a35bc4290d6e3fa24bdc4290d6f1adcacf497780865402359c6b32dfd254e029842907c6041a3d7c139014a079c1a887af0fe24ada256c0530959254621497f6929b05bc1a88133021d25063978c532a1d24e61f688f512723a6c02897fd07c6421c7f490c700760b7a49ccfa3035210a41f18e9b1272528c15686130fae5694a658817210e433c7f4938902ae061c13f8089348524e649c90d4927b154cb1b49398c8e24e4b7f95eb0a96433c34690d69273195484349359f824d847dc492faca25bfa262c4c5084d24ae624912a873305041cc4925a5ea3a82491c0cb085253ac43783a325ee3a6a48fc4c50c3a109a48ec6bb22512466ca590e6922b0a9499344938c2a171cadb8492921f01c43e5490b8fde205c08749098c2a4f0a481d6d7269923fe1a88afa87cf1854adb83e691f7435c1de90c691eb03d4065843d080e03ac547423984720c92475c06f0f2d23a63b48b4291c7010c4a448e1917a4cda46bd4b11e75) (q (ReplayFast.packedGroup 6 0xe8485e43ef80f20394aab8109218665d417141af80f20394cee80e500f253640d7812d07da5044aab810907de353c065841f08ee140ca6482871f29140e7c9890f211511de072897b083e0fb40728079021253640d79557025a0fbc6a780cb32ea53241718f9c883f0fb4072807902125044a6c81af2aae04b41f78d4f019665d413f908d1f36036c14590bc87df0fb485c90911f3e37446a79975019642fc2ae818f2a22679c1e383cd26690396a9a810908520fbc20f847701ca185428190b50d1a5014ace90ba8a0711dc072861507de042403c84290a061a343fd99c3280a0a1c3e4886b00f656ac09e8fe68a0711dc072861507de107c029810900f210a41f698b11fc6228426085d302b2505486099cb0d024cfa072c3ef083e01e49848053021210a485c98b100f24c2408490bf08520fb47f288a102b2039223bc41f00f2042417190a8883f63f41f7441388521f5c42a886d33890fbe084807908520fb474983ef1d2a12ec1718e97083e3a6440987fb1eee3e54143813d0fa61a0449c8fa085c710a41f1867d2dbe0a2c307886d10d653344188745102e54744298005000247a4317958507e60fc438085910b1a0b8c36e847687df104c08480790852326c4a88479282621b443580011d324bfc4298935265e0fbc14385b31d2e61a47ca441f821201e421483ed0b6a556caaa886d10d6000497f885300ee0fbc23a88a123fe053c7ca44139d16042603c859b2a6a04221cfc72f25b9042603c83ed021226dc340839f025a050cd2e814f01963ab4260941522010e7e03c842907da228475685d3087a0fb4202839f1ce60294750804100ee1f343f184292c1a0bd46b0439f82b22ab2084c0791a963aca03cc06900f2140c08490a7007a0e7c20f8f5e873f21e408490a70a060fb403c88f5135201a421484bb0aba0e7c7b694c91dc2236c079886b2b563dba1cfc03d00a201a4214931101da1ef4429957d08ea47fcb2a8ee082130e7c281807900d22044084881100d20e7c03c84130a0601441f688f50aba23fc4e88f1e882701a403c839f12fe3c721cfc8790a060fb403c88f50352204447f8413139601a42148d6d1ad23ce47a0839f0d1a11042a58f42882723fc40888790a060fb403c88f5035201a421484131372273c2bd95ab0cfe19522bdc0690852361c6c4857b1ec9273e03c83ed11ea06a4281881111fe21e420980510ac6273c4e8d99d32fd273e03484291b02360c2bd8f62939715744dac4bb00a2676c988441380d210a46b68d691e7e3d0406480f3082523fe408850300a24c443de83a3136a6512408c9a907da01e447a806911fe204476b48ff90f20fb403c88f500d223fc21e84071e72151458e8b170cf2158c7a148ff90f20fb403c88f5135201a421e855d1ade3b5c2038f2d196e025c8c688ff1dd9195632a8f60937300f4028806907c6354c44d86dd10d6195417280c91ec113460288069233a1344a5993cd105605acc088eec8563467442982b1296525fecba850292a71dac59148118206204243cc0790a0601a441cd94b1e7520466b793dd1e81169e0818d7727ba3daa282c97f1cad140e03c82f2882719fc7a1407980f2272c747425584aa0974282407980f2169c020828312a501e603c83ed10f101e6209804113520a0c2148079124253343e4852f233a214c4088503136a44da408ce09087a0fb47dd809708123ac402893e1048243ecc5b986f15f5140e2148921296620e4af885032259104e20985a700820a0c214892100f21f248ce94b310a657c428194cd136a204475a448d85ea053c06144139352104c4dc83ed091a272ec869502938b272c71080971389272e33c853f2261271689998732011123608185c7087a3ad42038b1d0cf23adc1e9872f0ad232345818b2106063a841bc8af0882726a44dc85a7020626dc20994c9269a4f7402489511ab9104e214848d1abe3b2c33c8ecd0ad2025c73e84131d8e063c04c80493161104e21483e30a72104cc388440891b010421482910f1a24846b1852f0a72025c7648e7f031e0264024848c937b0af44ddc24327b926e62d38e6a936f0104a6749b3b1fa39624d8c0a5095926be21498b4935301a479090870b4e3a6a4c2c2f5326925fe20984290a8a110443583e32dc125ee0348f112a05254e21499cd1d5924e63979a50926b10a442449238d1e47fa48ec67f31fd24663058426914363540654879abfa032a420c053233a214c04794b3054a05ac3339367263d204641c8eae8dbf50047b444ab895643322fdc67f0a7e638a28ec155317912aea9a832c87d34e0494d432d80d23c82179c0691ca10426cc18f1a80d30bcc034815b02110bce1f688f500d20424157d265003609c62609392849b0024c88423182b6130427a8639011250d20b8d8d328690396acc855d030e204406c997a80d30fb40b884ab00d223d4058c157273501a6866806902e20fb447a939b02ae0422034c17107da02c403480cb010a2282034c0e5016205c403497fd02ae508c7de40e582e201a40ab94230162660c75940b187da248c0d4806901ca03fcbfe8fa32dbe21bc1d1886d0cfa0f8c029956533b21b7c74d8dd300761474033967d016103960b880692ffa3e8c0f9970b1d36375c6e984ee816300ec029842907c6110cae6832d2cde658c435886f055208c412580e5233a) (ReplayFast.packedGroup 6 0x1e4034842907da02ec08484c10f7a13d4429872f2afa58d423a85b305e650b406584770a5e00e48ff89c4883f09fc43783a30213001402880cd0072019c0709255048204b40d7807900d20fb405d81090196107c23bc14f1f59107ebf48183003600bc0ec83cd04410bce26098692366571c6cb87290ea504260028051019a052449240e3800a0334cf8934e800b033417980051d6611ec0028eb3083e19fc75b82f3035e10a41f1810901c63aba20fc0051d66213406640059d360bcc0d780cd00f20fb4750841f1d6a4c2475893a50c160ab41438004883f0a5c21e861524624e9475b828708123ac43408ca485e7033420f8eb305e6650c75a4331a5fe64e2179c41f1d6639ac6ab8d55019a0fb474d828b05e63ac49ee833101950bce20f82f31d65107e73581af019a01e421e83ed083e3ad474d8297002a5ddc20488af15b9107e7358d571aaa204c25f84bd2cb24f4474d41af80f2107c23b81af1bf637dc06681f309a212acb6e44d1835e107c066941109570a1c87b447bb47a3ad223bc0cd095606bc01c841f1f6e11dc23d912709a213f4c42912889fb4a640c19a5689a337f421e895d29b222e4892867327ba44a223dc477083e3edc0d784ab00f20a5cbbb80db224a555c8944477819a06bc1f68d4f0195107e06681af02a2107a0d7c1af1d59107ecbe80cc866300fc4d7432d9f7215a42094005819a10a446591a3000a4e32179c84f01990916a078426835f54d4066417f82a2613a079cd01239103c63568f42819b26b421480cd01e603c412284410a5e26d40d780691e7503c607981af019a0bcc07880690852091444d844102fe19fc297889d2e163d92079c1af019a0144179832d1b5e03c432383ed019601a421480f3048a5b7c44d84410cfe14bc19894c91dc23b94209c19107a660ec24f927308f6062c378989f2e7e1704aac43319dbe169c7b34245b3a20332079d4ff0882484ca64959f1db9038e0798412819b01a41f680cb019a06bc72c855d00d20fb406580f1065a03340d782f31cb2140c25d810909a2038a0d7d8fd035d03cea5780f32bd621ac8ce88532966141caf841af81e20cb44a88049269a0912079c4ff09fa03ca0bfc0692e163d72066c505083e0bcc07883ed019601a421483e31aa2353472b84770c1e1514b85886d10e621ac41894cb10ce467442981af094e39248d194b32be239840c382a7055211d4066867f0e3614b40bf873f0ff21e243c583310fd5141620f832d01e20fb406580690a07391ca648e5889a319fc730441f85e601a421483e32e0a395a179c50500a60fb40658069083e0bcc268850332960bca268c32d1b5e03c41f680cb00f201a421e8615052e48c49d293d12b8e3d0c79e84090b4a16743948681145e21f479d84d110d6208a20fc50500d20bcc20f99831ec1107e07880690852185479c857b083e152ca0295888af718546f896fe8a0b0cb407883ed019601e40348505065a36bc03c80f107da032c0348ee31afe0af49a69299013655cc02b91ad04a24f6a282c29701b63b5a281cf69262212ec2ae99da88ef01a44d943ef895e5fba078c0691e820fbc1f680cb08ee03c435d824488ef01a428284772de221ac72897e30a0511de23b85058a0a5bc443783a32a4619cc03484291cae1a1c727450580d210a47b099d31cb911de03484291cba0144ca593111ed223243de43ef88ee0fbc03c85050b4215ec196829704b264f412280790b4201a421e83ed1e8619e430286fc8af701e428285a107da032c179832d052e55142bd806908520f8c79c94a30c261f5c3ec919d125e532c42b886b1e763bb4abe95eb030e5f6a2bdc3ef048914161f780690a0a555c79e450580d2396c03493091c8d0fbe03c83ed01960fbcbbb832c8a0701a4214886b10a6248c79d44c5803657e2206c61909890fbe1f780691e7a01a4aab8f4087df0fb406583ef00f201a472d97771c990fbe1f680cb07de103403484291cbe39642da91ff2ab611d45c6440d80d2504c72f43ef87da032c1f780690852397c72c85b50cee556caaa8873009222ecb5282a52d5d0fbe03485051cbd039633e97e680f3039403480791e290ac622e848280f3039403c806908520fb41f794e5235e50c43de83a3233a214c437957d08ea1034a59816b056216442818f711ed23d84084931f0af5140e03c83ef28621ef48ce840d23460a9421488532c6a16ccc17850283ef43e40f381f68b2301e41f796e728610ac603c83ef28621ef42068429074621bc1588440881b0fbc03c842928621ef4429957d08ea58d42d983a310de539402880e500d2140cb72959f0b1a10342c898690dbe3d8424f8f728b233b7c76e849f1dc9103603c83ef07da10f42e9840d04924faa2c6c68124d115ee06581b51ee5140e03c83ef235e039423bc0691e81107e79d868d1e850fbe07282f285c7212c776424580d23b5a0d7c56333390426939849f02d611d4079d957296503c60348f3e81cb01e407281af01e6536409f8d990072014421483e332ea1514acf952b10d6165c07880e7233a0b949858d532b9a52cc12286dd19e903ce0d780e500a203cc0848615280a65fa084c0e500f2555c84e941081e706bc1f6807901ca00e408483ef1a9e65d4065841f01e60b8c85b40f3835e03940848079085203cc25d855d01c619f434090c4883f))) (q (ReplayFast.packedGroup 6 0xd761ae82708d6f0aec1e382d88d5b3ff499291188d1b1854a5b842685470a8c3e8881d1f0619560f3857a8c0b079c14082f500861b02138c15904e1169e322954529bd15ee1a89047192d11de260881286df056426088110c790b7e02181e706a20a043d780a50d6d033688b90a105be3ff203cc079010a03320dcc3bd06dd03362c880790c5201bc00283e30c2a11dc0dc95290f2e671c87a80cd1f3239bc7e38f81007a01442bd40cd800a014c066447780f21644314800508ee3ed22bdc4b50f5d11de03c85910532558c03791b30d96257430a8599112a00142bd84768b371ab4831457b8af6001487a80790b220a64ab1806f23661b2c4ae86150b322254a1081570b36181485085a71ff918168ab848b2021166e0028e911cee169c75e457b800a43d402980790b220a64ab1806f23661b2c4ae86150b322254a9499c7019b03343eb87d90fde0e8c2bd92f52edd15ee7e98e830916419203cc0051e6e164403c895d000a15ec2cd81b927a2571c2ce85a50e5269cc7da459b8a023ed22bdc0790b36164430a800521ea0a5c1f6857b037210143cb82871391166e00280790b361f4c826459b800a43d42c8829707da18542bd81b9080a48c49e895c733961694394868d09820564b2f875309121a7c2378c9e8af7164430a93a4895b18140954477a09a428475594bb22310336a59822d000a166c8324079819a11dc00290f50d925e4c32a80790b223ed4c3481270b66632c25687c910a615ec88c4127857a065c09346c98caa11dc0dc80050b22257430a826d1f69195623b8654824f131c09394c08cab001487a86550d921f2491b465582aa445a2e3c5432f3d11de03c84c100e61854213407980f22132136d5b727b901e603c800521ea0f8c1368f191ea6010c25784771ca909b603c85911a2a09b42e38167000a43d4c65807b0f9246748cd86550f660af4a60918d2ff5195600283e300a65cdc32a90348b8f001487a85910c2a53242e398cb00f61f248cd94050f675a347e2426d80f234540b3859104da0af4a60918d000a5fec87a44ad80fa010485040798c2a12b43cb8071000a43d42e3813d00f21baa2e3c3e31e323b6c02180a506a2079c14087b280f31e5c038800521ea04f4c65803f00fa1f242e380788dd7057c47b45c7886a2102256c00521ea12b47ea859107da057c2e3826d057a53048c690f508120d4460b45c78b2225742e3826c895b00142c883ed1096226c1368ef120263e04c659a5d0ff109b600290f50dd6001487a83e300a609b4029800521ea0f8c09e98cb095a4f04858489b80e20af4c34809b2ae653048f189090f3d12b625688ef00064efa425c0051ffa164408185c7000a43d444d956323c2212c375cedb31961baa425c00521ea0f8c029826d000a43d4c65813d10965fb244dc5910206171c00290f507c609fc375805304da1bac09e803f00fa1f243e688ef07464c4475f484b800a212c375cedb1f8e12d4375426d9e323d5425a826c90970014096884b007e01f43e488ef2231212e4258f5490fb247c91391b290f30c0c36a873109ed219e2048c5e909f49fcb4a484d800a3ff2425c12d02ba39541768ef0845b05e411648118e621ca4c4d94348d1b001488c8ffd00a61a323fcc00530661f2403e8003008212b47f047eb8b1624223e9c005296244623e2d23d2ec11e2e2a181c48dfb037c24446eb86a2325a36fc5f317811aee48f887c8d5b03a4a0491568d1b609c9e641b98372001488b41ad807206b232ad3c11fa5049e0b481268b4f010c029800507c612bc3d790f48b37014c002943d2e6e404a0dcc59b0b4e06e2302cbbb2981169e30a9a252afd166e2c883ed0812001487a8f3705320214b3690a08b2f3aac82687c5223106e6002911b0c4206e400290f502aa165c01f80770f9a0e8c85094311d55165e31081b90b220a5c0028fb501b6648a2c8c005219515ee2188dc28a0f001488d45058296661a281d3af09f913fe266858708c200d227ed021099a1a5c2d644d18f1e5582255c73f27c911eecae8666837306e41f6986500f111de02887ae877f18f438383bf0e6d06e60dc8109000a4472238d41b272d09a659d85e7167906e60dc826905324fca134d891019906e61f681b930ca09a2223cd05275e019c3ad441f97f22fd42f08bfa85e72b3c56685e115a10b965698ac106da2b0a134c00507da021420493eb015f02bc75541b9821203320d7c7fb0eb60654ccb8023024504261f6986481c711ac67e8aae819b001479b40afa1c609248444079800a3ed2034d94b1e4d019e18b91e31439001603380cd32d60012033c0cd000a4a94066800500d2038c03c926300ce269a03cc0cd0072014403c81f308520f8c3e487cd25fe214c17283a310da230cb1a9255088617744ab4067835e038c0bd80cd000a00e403c806908520fb49a79263025a09fc0338443088206e40659967015e042413482f304b204b437580ba85e744e4223913684d304b430a91b32b8e4e942d2859d0e52382463f93070ea504260668681319d02be214844300f202bc86890d70b42111c8d990d4815f00140d795570d0211c486a4067819a498c9a7803900a20f8c435886f233a0e8c8d1806704d202bc3d540e3819a001401c94fb000a0334034934f24c6038c4d3827f0852107c22184410a5e06bc0968005019a) (q (ReplayFast.packedGroup 6 0x1cdc34687190c52129c09384cd08ba116428c93f10b7e181c15282bb34f617e4268849309163eda28cc08d00de5144310817b0c2a56dc14c97870e0e18fc36587370d1a18a438c81270a05124e3a195d68917151426c91bd10e25bfc7dc41278c2a56dc310817b09924f7c913857d0cce0a94093842f0096023c3eb87d911020e8c8dd912d0c564492093cfb71f7268fc315408d811a049c850439f876e5582093c08d1136023479b839f024e02349f882a51d56617c7da439f824e0234b9d90ca85471854adb859f0b320a769ef945084df2b5c56c836115b509b6ab094c0824f049c04680af04c208a62078ac6824f023479b808d1d560a0c04696852236092402086fb1f69023603c808d213e023478a808d1d1e049c114808d00724fc41528cc921265f3c7ef4229811a3a3c0468127210e643493187c9233a18840bd968519923e5c7ef99332bd20a9428c90a4811b023403c8ea9011a39440468127008209b49f882a5199208a2136c041024e0234310817b04da3a34d328eae84db33244d48518845325fc7394203ad0a3a6a0d8c16b2e1d023604681b1126907de2e487ca83630234093862102f6185466481f70ba64fc424985bf34f6287439f879f004200ac414840108ea47bc10185bb1e5a3cec76b8eed08560d440d84203854a00f403c86150c8e11ec49688fd122208a411986dd0b72240445182472c9e575c76941f7840607dc093808d0856332401e826d04923b5c9818eec84db3bdc770848b1e65080e046826c83ef0a740468127007a18840bd826f0492080c217804b007a34c43df87bd100e467404782a50a3207da101ccc91dbe3b5476789ad0a32079c14083510b160a94402820284df3324310817b1ece3bdc79987cb0a320d441378910853b023409380710f963cea046c08d053a01e401e842b0a721954490429d80f2049c04682a30c4205ec249839f050618840bd84930b1a0a743e5439f873e195614690f2873f163430a876524c64bfc43687c923361f4440e90f31f663fec4a6842f01960e7cad591148b1b3f0c2bdc0ed2c050a8e0468079054610ac01e884d10910a8e046803d024e01e430a884d24c61f443e6881d07460a8c2c687650caa09248dd8d3100163ebc2bd8f7e8cab01e48828655201d163601e8fc3125e453a151c0710fa502361518127011a26bc310817b00f21854323858d0ba64fc42df9a7b143a1e7c010892d1052244416184010dba08a411991ef0b72240447e88a3048e3e8cb2782832c051e7e30a95b7084e1e7c45689088b1b049c04689af04c226d412489010f960a0c12492630fd622fc97f842f0b1621b4484858d1f9926d64da8283053b0a7448249b58f9644b24d9c7cb081e246a4d7c127011a26bc21589b305061fae124803d299a22fc3f58c2a936718840bd849321a126be1418127011a18840bd849300e21f2c11f92b0811b0234151c42b007a1eca046c62102f65a1415187cb004200ac2dd89ad0b1618840bd82a30f96008401585bb007a02341248283117f464c9f04519935a1f2c01084bb0c2a56dca6086670ea2171445f87310da2103c278851907f926b63e5802b00421854adb863d0e621ca4cb488bf8d5e11f43ddc40f07f916ee30a95b727e216fc15d9a7b115610043a8917f313e11f491386030b764962046c4bb0f96332430a909924c61f443e492ff103a46748cd886d0f7610bc02595bd2bd664cc046852f054a05ac29497710cce149c5dd99cb07ee28cc4fd878120511eee7c28fb1027a5f3c1a882a531825dc4ad58fce854743e4af387cd07460a34664803d0f76092469882a28f77579c97f886d0f9a0e8c3e4919d007a18843238fb9085e012cade99331a624d4c04682a50456091c9f88e3b1c721eec45f495783420374c1041b581da5112093c1272146049ca9a8f14824f255c75681b52ce606d44ab8127135a012c4d782492dc646ec9f086810f7a0a348ce9933054a448cbb89100935f448c4d791250b7e69ec3a59210935f10bc02095eb124221ac146919d32660a949f89106935b255c09389ad12ae43324d6d6851f6d26a673982a512ff5f3c750497bab02461a4abd535036925465978777166124e62918400836b06d479c490f8a46608241bc4750a1106d60da812704db5a1479041b5824e394430a8ed7085e012c0da8f3b04da3cf492d82a51c5109b602596e323761a043de8f43233a682cbb841b5809610bc30a841d1e7a496c15299fb011d049e09380792215049e4878935112a01044a881b50c2a18840bd8079106e09b4065854d2a621f3c8de910d2ee6445487981270e3e5e3c7fd483780f2443a0dac951127201e488694c92ee60a0c065911524c620dc0da4951808210ac29995511242032c13f80da927301e4754493580f23cd2487c079221601e4a9a890e925f09246984925809646ea487c90f1ca5248e0be853329e1243e76c99831e8d107620e91ba8d5b05ac35648ffb4620262402d601100923d60b781791fc523be28682a50e7e5302464c0eb0941161e015858691870a34490489d828a5a522a0c5570a82454a44dc0792211225603c90c8909b213478b8287212921361418f2e90971854b0485030c7a1c9427fc4ff099a117477548418d8a1be2408d90321491fe629084008fa71f2c88647b385062122364d1e30cd51b06215842f1f85) (ReplayFast.packedGroup 6 0x4284046895d00de0a64ab187072366514403f84fd011a2574a10807f003a18a40ab821b009600f42cb859a84373ed400ec21b00f23aa400e808d0582086c03c90c90c4205ec1f3806f0f9654a4ce38299019648c42a0823f05ca08b4a7842c1843601e484f821b00f23aa403c808d003a086c160806f0f9600f41ce83bf21ba092436090db1fd64c0c7d243bf80f2086c046806f003a1f2c1ce803d058213040ad90dd0492436c7d296171a62032c1d1941510de208c86b439d80f2023400e821b0582098423b88130d060efc1248493073a43ca249c01d08ee086c03c8ffa877f023400e807904360b0486e439d86a2219a160c06f0f9654a431499c70532558c065819f246215041ce8ebb1cea39b40be82c0873b00f41df8249047e585c172d4571efd086e046806f003a1f2c310817b0c2a514425e821b073a56dc3dc89088437086c046806f28a2185400e81750d0618840bd805f0f96431c8468fdd06a20b9481795f72ba65d8210dc08d003a086c310817b00be3a6a172c15d047704e4554421b811a01bca288615003a05d4341862102f6017c130821b0492431c11d8fe8843701bca28861502ea1a0c310817b00be098487d858d30de2b0a02fc06f28a21f2c30a82992ac656dc91892fb0b8a58b200ec05f00f2007484f41ef8e2a0d6a00ec62102f6023424987fb00fe07bc00e80bc83df017c851805f05ca0234249862102f601fc03794510ff6129c310817b0436431c7c981ef1fb90b9602f8493011a587c310817b05ca01bca2887fb00fe1a0c1ed90c7205e3f7447d92e68927023403794510c4205ec30a84930b7e0e74adb9a7b02360a648d995630c0e1e44b9e411b803a046c05e401d80de514402d801d0839124e046805f210e01bca2884a70c520a64a1091b32ac604b4281871902ae428c81887d51f2d122e30a806f084e130cadb887c877f453ca2b900e873b18542df962c858339d4751828123c2390a03fc61500de109c48f82992b6e01fa02fc05f112a023414c91b32ac61b2c03c805f21e60c0c14082f515ad08fe7e194f7201908ee1a88ac283fb101cc8341efa1ae050434540bd80de514430a80bc823701bca2884c9099618542df95b72c5a489c08d863c80bf017c2458e9a835f2eecb64835a82371cac0f793de803b01bca2884c909965e0430a93f10b7e489c16095450c7a69ec1ad8493035e01bca2884930c2a18ec395801c80ff1a341df405f8916046c03f805f011a01bca2884a70c4205ec30a8683043602f4130840f03fa672c6368c6b18be30ac28c90290a961dac63287dd18e1086e30a95b700de5144261891f2ee21d2c3329a7f0b8a0b0c35783a70e56535c3d141fd9d3a09247f990c721ae05043458faa824f202c3f1894e80bf01fc08d848b011a01bca288615017a185403f811b0916023403794510a0618f438384cd08ba017c00b87ba80bf01bca28861500be02f69f885bf083a08ec23d405f80de514430a82610a0618f438384ff00be11ec1fc8ac71d3a09247f9823f12463eaa03fc48b011a01bca28811b00b61074130862102f601fcb0f97b705ca472c1ce407f80de514402d841d0c2a140c10d863d2a8a01fc38384cd0d2e116418181fd024e2b2405e8ac083fb2a9c55981fd154510762df9a7b08021c3cd1c43bf8c7e4834bc3439d84c216341ed8acf158a2b0c6158e0720510b96046806f28a218543a59a7b0b8a1aec395863d0d8a1e8428998208437016c03794510c2a140c42583be824f0924093411b811a18840bd848b0c2a56dc03794510992132c08d821b244e098417286cb0da21634866840f18de134c63142e585ca023403794510c2a56dc310817b0436122c9ef857d00de51442638615099211ec1bbc31d090a3baa172c48b011a046cbfe82e5218e053481b42e5a09e051487b421b811a18840bd848b02361854adb806f28a2131c31e821b03de4f7c39586cd0d9e656c130858d054630ac63980bd18b90a8e87d81532249086e30a808d0c7a04b40379451098e122c310817b2ffa007439586cf0b7615cc1ed8261024e09246158c6118ea31741bb9044824f43a40a990c682371854adb808d00de514426484cb098e18840bd811b0c7e5e1c91386cb0e324f7cb25812682371854adb808d00de514426480ff091618840bd841d0b120a8c97e863b043617149ef86b10d8a1b4c2c68ad30b72045c08d8ad1159e2af456182e50eee0e7441a45b98b1a2fc417a90c68b1b0924868421b88f60c7410d8eea8b13107404686152b6e01bca2884c7091618840bd863d03de4f7c39586cf32b609842c681570ae61624bae8c5120b116265798acb03fa2cb20f7c5c50b1207bc23d441d811a01bca2884c7091618840bd86150926107431d801d0e561b3c2dc85bba7e216fc16092ef34f516e6130858db22e30ac8684519985643a200ed5b727be17142c4801d01051076046806f28a209fc30a848b0c4205ec31e82a3083a4332249c11711b11076263858b007a433cb7f886d100e124c12496f30839124eb7690fa89170234245862102f65084096806f0c2a56dc14c94512f0e1c1c31f86cb0e6e1a3431484931d5e39ac75686b31ce5124ebc3863f0d96055c08b83031d423abc7358e8102f20bd41408c5489170234a10812d007a18840bd808d00de1854adb829928a25e1c383863f0d96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ce2089da7f058619a206dd0f9220214fc58b40b795de2c041b3837915d902a63d48747278900be342802f04c9024e1db83b30cd100be8c78092804f00bc00e80b712ba009c172816680bf103cc6f4027804e43d496f802f1ab2007402f82130656446a02fcd59052e19141df97511a2a095c0b2911a805f02dc01390f50c2a56dc4ae801d052e07b402f82bb078e53041db8bbb1802059c01783d10b4a60aa02fc01d016e009c30a95b712ba07b405485a500be059c039829c80bf007414b80db21ea257402f811311160b04600922507a66344a60405f852e036c30a95b700be222c1608c0104a248941e9818b04d9017e14b8615084a5e1c08e858d00be345208ed5b71776472c08e9a7f083a5cd439e4113852e5e1c0ee81131a290b0614b888b0b360f4c60041dd852e5e1c2c691cb022700bc09240a9803a02dc14b80db004e43d430a95b712ba19140549575043e222c0b3825118020f4c91294c10902558205bc169016e007414b84ff073a1912068c2871e6d02de2598027058243d202fc02f0251009e0898167016e007401382bb078e11dca608bbb03b9009e0898d15003a009c2d2805f052e03441098d5924120b5415284d30657103c5f940d1822600748e580d11a2a009c2d280b70c2a56dc4ae81dd07a60f34ae5805d09fa15020eec0d10226345400e80270b4a02dc02f86152b6e257414b8c0121f6077412b832b0dea12b20eec01d0c2a56dc4ae829705aa0a947d683e7091610bc29784430d02440496e94b70a4a1c9423e965881a3044c68a801d004e169405b805f052e03441099209144a0bfc16a81a7054a0774297840f0916305c60183631841107e4ad898281a3007405b811300be0a5c68a80d105760f1ca608bbb180243e47d685190d663fd2068c113016e009c68a801d0b4a017c30a95b712ba0a5c8e5841f01a20f34ae5805d0a82082410a825132a25304ab084250b11150614b85410b3704dc90687070b2f00ac10e45418a8216366608c0917fa2ffa2a0d10121f61a0446e82d71896198c62040d19a2a257460090f922021504104821504a247f490d80d11f5a43ec28c868116be57b220fc113003a472c05b805f0c2a56dc4ae829703da0f4c60090f90b1a165c12b825100ba107a2cbc2970a81163605b83d3004e0074089805f0c2a56dc4ae8297084a150412b8209042a094402e858981be1eea2a0cd1505aa0a947d6848b0a6614667528f3123323fda013c11302ce007414b8645004e13fe36792092c325d42013c0270226007414b864523c202dc30a95b712ba55d410f82571a2a0cac53684ad078e13f6128848189021eea256cc012202103c27f432b8c2a6a542b183d3306e0942013c113003a0a5c32291e1016e06a402f81671a2a12b427e839105760f1ca608c010e9a097c88080270d0243ea013cc07189630446218c270656009a256cd1502ce356436792092ea2095c0b282d5054a3cf42568eb089ff30b46108783185d13f60898d1502ce007414b864523c21854adb895d03da55d410f8251083e558433482d118022aac880441f92ba1cac39286af08fe1eea0b2c41f02ca179cc0541659896178c62240b78226059477380b6847f2d2c5f4849d17dd01fe00e829700fd044e3fd8112844b053c0a98f6481531854adb83d108ee02a206ac23f01aa25f4663836919b5044e4ae801d02260894172c47705c9134e7588d79095b4d3c7dd9a0f0f91124e7a191332b6244aa245cfad07ce57aa23bc2970612046cba882130c890b9630a95b7073a02a614b86452a8a485c05482dc844b044c30a95b712ba00740f6802f07a216949ef8225003a257408983d1005e01cc30a95b705ca107612b805d0e910b9630a8073003a07b44ae95b702260f442d293df003e00bc1728297083a53e416e81d5081e458c6658ca10706344220ed0f929f20b7488095cb03aa14fc2078d0d1a221ddc68743e790da21ac97f919d2bb2000402580771c9d0f4601786152b6e0a5c3229545043e02a4112c2bb030a12b2054c25111160b22017c6152b6e0a5c00d802f015202ac10e82252cb2095c128989f07a10b96089801d0c2a56dc4ae829703da0b942d293df0ea6597c0948bbb06ae69fc8f982512e690efe14b864505ca5d4412b93e8873b0a5c2d2821324120b72172c6db0c890b0600e8297154a01fc553838306d22ae44458aa882370aec08d423f8776606c06a421b881e05d656e8af107060da4590888b15f5046ea6083ab05a9044e2598169016f103c556407f857653041d582d880bf007414b80db057a45eca6083b700be255c15e94c1121e45ea02fc01d057a53045dd917b076e4cec14b80db0c2a56dc4ae819723d6095c16a83cf016e15ccab0807f096605a402f8c05011b5d74391407f857a45eca6083b7032e558414b80db2202017e259816917ed007600e807922120234037861528a201fc3e584bd00be044c2df9a7b143a08fc3cf4113803a023403f805f0c2a05d403794510d06086a05ec1391fd9017e4ae805e80ff023403f811300de514408d841d00b602f208dc6150b7e28740379451098e132408d823f862a0c4c6474113803a43d4046806f28a201fc30a95b727e20a9414c973b23662574245859f0b324f7c8508ffd1f6a4464140811280ff007403f8eaa843702bc1308717158501fe00e90cb003a) (q (ReplayFast.packedGroup 6 0x84ca6082d12e55084e15b80db00f2009c0ba879112ca007414b813705c1036e15b801d052e036c03c802702ea1cac204910f04262f2c1b44213843e356463340db856e009c2688235304a0074109840900f20a5c06d4311880a0da488742e18b76102488781eb85c20c2c0f542b78622188403c802707ce05d415b8965003a102488783690c2a16742d286bb146628bc90a85db135608d4516431180f2009c18890c886fb102488783fd046a2d5a188c01d052e0adc03c802702ea1854204910f0622165c4a582d130810c4615b802702ea0df4ab083110b7708d4168866a8623009c03c8175056e259418841eb83d60882211c6950d461cda15bc5bb056e01e4013817508122c0c19291f5163e2c741b484228b77009c00e82b7052e102403c910f0b2e05d48fa83688b2f087c8fd8c668b130ed404e44d1aa2a0072240c233090243ca15bc079004e0adc864447f83164452211c78322a90ade15b802700f205d48fa910f0812009c11a83fd963a2c7c2ed8b1a856f01e4013840902ea18ec15b43e782f6388a1eac61500de1aea15bc2d5056e4714170910e874f063cbfc437d862e0eac1d386c886ab67f4231432588122c645638b1d0bc64372188c40916ae443a17cd0d90a7e436a0bac17504db009c44a42338466431a132cae115c61d8c5724233850e3c8a0f6c4610d5d068e30a8d0482fb02dc879402d96422bc45918b030dfe1da40164175ab8e007206dc17521e502a606a9a7d042631a416a823d05c1009e00e8621004e036cd0885bf34f61c1430a8a1d2b6e16840f680a911561d2c113860327da1b0ca2a8db50d5d02a630a85bf143a69ecadb85a127e207b4ab084d12e1a1e44bff80a904b6089c23f935681b7009c30a801d0b4218f203fc539219d00be4d190d6804f009c4d98027003a08cc03f80db005e0c1c18883d4805f0074013823300fe036c66481ed03e618540be8761121248c439795b7129600bc2d28217260e472c1ea9451068a24c449b890107ce068c486417d803a009c119807f07b6036e30a829727a256dc4a592310b4a0f6412b859680ff257403f8027199200740f6861501b62424918872f064a169410b862881b701fc1198027199200740f686150b12036c97d807124ba478447e8917122223ec7ba8fd32db605f47ec40db803a009c664858900fe08cc0f6861504ca190c13693070d0615d420780db016e1b54308426d99925144409925d122e23f447d8fd31da25b6c09e86ea84cb0074664858903da169498394511026497447e893b122e23ecb6d837906fa243410b890480ff009c664801d03da185414b93d12b8e2574adb82f3246201fc2d2872925f61d6c379922905ba2414d2c821304d908ce013801d0c0e24249e8823304ca0c1c18883d684cb08cc00e8607004e18542c493d1121207b4132872925f6680c03882e99296044a132c6070c2a18f2119c01d0c0e009c2c493d1121208cc18882650e6216ea132c2330612009c303890906aa00749e883110352332431082650d260d7c20783fc84cb16242dd4233803a181c8d9829b004e4f44484861503523324310823305d20c1c189817b1ae228d4132863d1c5e697432a84e702c908ce00e86072366009c66486150b124f4448481a903da0be4106868523aa195421184bd260e4bbc97d84850dae08cc20784df2c0e229232accc923961884a2889371222245c48683c306c224ec880956103150be600e8607004e33248e5858927a224240d486210b761cc420782f906aa0ff657d8b0316420f0c58f42f98d2e0c3417c848528aa0ff22ddc01d004e07b498386f30b7651422cbc1ed060e0ce498394510032165a314c2f3260e51441f390c68c0f00742d2802703da18842c4860734224c1a303c40f123651422c4c6152b6d14d65848b310f062cba046c08d0b1214d4c7590648b9317247dc905102de40022e4c22d1f1a05cc7be41a38bce068a2ddc931122e54f449b43b3876616ec3bf8783168916ee5868777161d16e68fd91d5043d166e3c3878116191636972987726a21e145a345358a8614d483145898aae41ec29f906e8a233d0c89585112265152e88b8535223115068fd9247043d14661d797b48467495c3428265231e08cc33644ad895a14d42a590e0895b439c29f90de891712b424544ff967e2d0c3b18b4089fb2d241ce44d396122cbc3b98b34895b124c5a187671681124e3c08771168d122e4a88b32804f0074042802689033264644836119210236046912088ef36ac6db441d9776044a1f3c911121a0db449d4383961623a45a0436b87060dac57b838715ad0e0e5538aa507062ae21dfc01b2f7100be92b8341005d062e0c583bf0f061dcc5a343d1a5be43d21dfcb3f0ede2d0a1dbcb49016e44021d9cb41167e1dec585439d89264482112c22522010d5e0d7871106ae69fc8f9426f84da09ba1b4cb1d34522c62013c02708d6103c9b98b1282ff05fc8c54363a19a0554790417f82fe054c7af432ba7be5822175c2eb19c232f41b98ccc85e72eecb6491ca85d730c460b836d181d0b9660f8c0b18260d9c60642c195a62b5456842bb876e0cba14ecb21163e1d8c59140db81b643d2136c26d06d257ca136caed06ea2be20eec1dd19a233920eec1dd06f20db466b41dd997e0d9c662418b96162c343b58b10823b0bcc17585e70bc6) (ReplayFast.packedGroup 6 0x1c24b6786e1056e0b241dc822704350886109818a842b672c0c541a580be007401382150c76487c86b81a503161b0c8fa87370e161c2410dc311218d085602f801d004e487c10a89650581085686b921f041e062a02fc02700be0a5c12c96a3003a04de90b82d505965d4206fc0391d55017e14b8027003a017c398821b01be150431f8617026e0f3489c8215230a103c1fe4137852e18fc30b87310a82007489c831b230a0bda06fc027026e086c00e80df12ca44e420782212e3e0ff2110c3cd052e637c1ef822081bf009c02f829d0436440414b801d01be44e4129830104dd094e14b801d05aa103c129421b804e0c7c4b2821b064a446c20783688437009c18f8965078e0a5c19290f5066a0bf410d4335a236103c5ab4325803a0174c1a431f804e0a5c00e921f01be062a17bc40f05ed0c6e16a82cb2e550a7639491e10636222a10ac21f0d9e5caa02fc05f003a448489f842d0a2106962b689650639017e013805f003a0692104cab7156a1dac55d41a592ca487c0d2405f804e007490f829700be037e8fa98cd14d902a688d8675223d017e8b1856d26a101763408679226d009e013969321ae007401385a10c7a1c3430c969300ba67a486390d500be19e4865405f96822d0c10a876327da2cfa02ec383219619e486a402d800a4322013c02d004e0074bea882121ae103c14e4027803a00b414b86450b4a572c01384052cee0ff406f4027852e00b4322859d078e0f34212801d081e698402e8027041100b6016805f21ad01e64aa9262805b00b41d9405f80be007414b86450ca619042d2807908120c7c88086f3064a02a489c43258c320d6cbe8831b86360d7218fc20f169101e602f82970c82191400e86532f0e083c5a49101081e01e416a8253227101e6b8f830107f6349c06a939102b25f4202fc07900be09a2160c56d063a435a134c5912191085657f8b4106da2bd202fc01d00be5f5403c82970c8a1694ae581a52242001488a41a58ada0c7202fc08500bd037e283910e80f3021400e805f104201e414b91db01be069408e40dfafaa435c06f817f187d069603c829700be476c4c0801d058e2084bea93b7034a103cc6f8ae7163a2c6c3279174834b0b0406f8c3f04d205fa03cc0790c8a167402f801d034a476c21283c7004d069600e805f10425f5410a90d7218e037c23b81a506d50856322859d003a017c1e683c700ba103c104c3ff2aee0b5a0f7c07302cd036e0f791cb00e6109a02fc05f052e036c016c1f3003a188401681138eba1d5c18486930de900b68fd840f0059036e1d990d680bf19142d2805f0de60eca02fd0d70c8a169400e805f248e0c041ce8b4927720354cf7856d34d9017e32285a50b3a007416a96cb2aee036c18486f51692017c89c40db803a191416a96cb0b4a036c27e40df83aa122a06dd64d0de901e62079a60804f082412b918504a2085406f9356803b009c03c80db003a044c28090c8863b0c742498b3f0eda2d0a18ecb3516621dac59742f9963a254c58f42f3af026022157d7d105e509b60ab82ae84a7174c19a423588661962119c2850d7d083e8e285b883470c4c0d1420d8986517a103c761189107f61e99a6e83ef1e0c90741a3863a0c7a0bec285336905d6d0182e8822709b4089801d01b65a4c90b96a28227009c0ba81f701b6044c00e8027080e1684304825b034601e430a8235041a43ca089c1750c2a036c089874b34fe5dc4adb801d034601e401392a30c420f9c37886ed046a48ac0be87250f32344c357417d804e01e4103411382ea036c03c802702264454107875102fa0ecc9018bbb03fa43ca107da7b0bea062a089c01d01b6009c2d08113317605f603c802704be2eec9f6817c840f35640be411380f2009c23f80db0c2a00740d185a102260c24b6c4175803a036c03c80270b4218540ba8233121218f488a818b2ac20c6418b8061003a036c951862100f2009c1f385a10c2a18f439887290dc61abc8d98357041e081c4849561063212249f18029142613a41aa423380f2009c87982f906fa083600e8027046608340fe4233803a036c1298079004e59040d182330c2a11ec2fb8adc85f30be419287250c2a06ba1bec17506af007406d85a1004e62ea192c2f900f2009c8798175222a062c41587052406576c2cd856d0a690be603c8027003a036c87981750b4258ac1d991150f462eec05b820d317505d600e80db034618540ba82530bea11ea0bac01d00f2009c06d81a30dc24a8c2d0862107ce05d4361832512121ca4983941927da1abc1868309098a1224ab0888b08c613a417c81fd22010c9603c802702ea097c192872521e618540d78d5903f90c968b191150ada134a17cc2f909a50c466ac84c52bb60adc094812b03962bf4170c7870ee22c4215bcd1502ce2aaa11ac41d05e60c641ab4213a7da266412d821e83d70764b9781de83470074a8b80db80f2009c15b81750e5e036c4b2879d080a068c1b48b17228615148a441a3804e0adc0ba80db0f22068a06dc079004e07ac18880db02ea0adc3958bca81b701e401381eb01b60c920f5c01d010a009c0f5807923be0df20f5c027080a01e40138175003a443c09b863b03d601e4013817501b6443c31d8213062e478c1198ca518b6177465142138c763564445848081b7007414b8175056e1cac06d8791079e))) (q (ReplayFast.packedGroup 6 0xef401887610ae6150c00e911f21961d0405e80df0532063444b82812141084e0bc96fd0fb6171a06fc01d222e1d842b98f37029612a488f84370e82150c3b086131d56037ca9993a90f921dfc4168a592faa28520d2c0a9006241320c6c653195d05ee2ba817a82831c343ab870f084d0366ab488d911fe0ad4661830d01ba45f416e96070bee098a054c03101521d842ba8140815303640548031003a19e47a0905721aa0a6475a94572a92401a06cc0310ec215cc06c814082f70f6c47d8cf8828314fc59740d980621d842b980a9003a19e4215853f0ec23d04894905721aa0a642548eb5010e194c09684d3124e552c1dd80e92609033602d8741085614fc0c640a9819a02a4215853f003a036486a8741000a1114864886b00b605ea06cc42b0a7e00c400e80d90e8200540d2844510da21ac97f88610426016c11181410cbd084e8798ea9034f05249a741a58e8210ac29f80cb00b611140c6c86b02f7088c32f886102830a942d9917b2b5a100206cd0571d6a00e406c40cd8cf214fc018801d20ae3ad401c90ff077a052403b80e9257502a601880a9019a1d0429f8761003a05047d19037165e05e455f41418e8210ac29f80310ec25a5c215801d207e111443692ff2bce40c414b82870425033629f801d019903660a1974c819b10ac82b8fbf088a05e40a19586815319e4018801d20ae3efc0bc90ff02924e5475a40318152446401880cd02824e3c06c414181520074066814121f2063433c817b1e4e3fc40ae894882f7007405480cd0282063433c803121f218840bd95291dea0d440d281a72eee3c74ba7946e834f3d2487c8ef506a23d9c20485b51a32337c13398b6834b01c43b08d212ad223641e696cb06b233b466c8cdf0eea1da43b78ce319d633a43e088250c720b720c6d0f12a523daa0a0c0a90062007487c9131200219e409e8eaf06a222e457f821b2219036605490ce819b02a488c8031019a02a400e97fd1e7644c4891867902a25ff479d96291d5e22e488640cd8152033488c40d183ce0a0c9d840cd803a02a487c965322621df489190010e3e12bc0a084d926ba21fa054c18d219603340548103031a06943a08031003a4e3c0d380d101b1069e3b0805b1a4255a4bbd83cd2d960882068c18d019a43d4018938f2a52069475580d11ffa12d40d38b55221103360c690cb044e040c0c681a5006244240668eab10b6446a113c0a9031a06943a0803100b6089c25690df0952184c9a3422780b61d043b0801d2ef6616a110ccff21ea472c1108ced0b1a0d8419f8cd481b354a49c78e551e8a65cc77840a9820606340d28031003a432c0548eab019a54a487a8f3701a2069c88480d916aa4ee425a977d1ff903668848eab0e82101c23c8b551a1612d406c97e91ff9069eb1486ad11b103367559777214200f488b81a722120f8c02890f52b5e3cdcbfe80cc834f3aacbbb90a1007a3484b1495692ef23ff4152829921ea5f3c79b418d834a00c43b0801d0cf2069c3ae97d5243e5b2c0c6917b2af6101c68e8d1f0ef633c20d3c1a70349088e02d86790a7e10dc3a0887310d6197c45d88610b664cdc2008419106d0886b2b956911b2313c0e78cff06fe0d946a493d719d9087eb1489a92ad1086e1ac88d88427194c65841a5803a447c018801d0a7e069410d8212824f0bd414084b50f5e0d4409c92b70fea049c3f8421b83e610ac86a90ff2a52088c75a8f41007a2482109c2130061069600e821303e644a486a90ff034a3d04bfe9421200e04b41a893592b2262f2109c01d21aa42ac87f8085052e5ddc7a09137050e1a0456f40318062432c01890cf00623e8c01887610c4205ec0138213218e19e4215853f088a21ac8ce821b247e3a2a10dc613055a238436c42138062007486a40bd9a6e5f5467c4031803a00c4a94942102ae084c2a591191f6a447c75580bd1ff9084e0189495006e1d8400e82990ca650840ab95290206009c109821b1f7243e489882151d5d086e0d38eb51f7e44a487f9007009612a414096670f5d084e09690932146429485584a92d1100c60188f37006200741098f411e5a3b5c72882158096175a109c0310ec2040c0138f148413507424640318ec2040c01380311f6a0074850911f27963aaa018c01d0ec2040c0138209003a1d8408180270a7e594c10986790e8200c410a8fad2b1a579a10ac0410cf214fcc8698e28427594c75a90ab21fe00f446142099f7243e489890a5051a6364af34031a1263e5c747803908865d34c718873070e0dec01841eb8c260ab49ff88bd0cb9069e33c9730834b44a485590ff2bce46fc28e40bdabd25acc25c4027810a009a02fc6170ba1009e02f90d7004e069402f801d243e069c90b980f2d9e0c7427681cf0412604486380bd067619e4d2e8f2a834f084c10a8027003a487c0c58d59003a009c90f805f03161b8431c85a1034a431c13482e706de4784aed82e109a613b44cc81a703d5084e10a85a1004e069402f801d243e088490b980f043e096c1eb83a93022084c18e84ed0176082210ac027034a017c00e921f043618e486b801d243e089c10a421ba1ae1cc410d85410316485c8ed821e84370a7410d822792ca103c17c421b831647ec13790c6834b009c0d285a100be007486b921f04360c740c581d504120d8c863421b858e487c36187370e16) (q (ReplayFast.packedGroup 6 0xa640b18086884b10b421f43c1a6b63892063c0c708e210b4ccf80cb20aa016cab48299010a184cbac82a5206241440f384a9207e0a044839374845f205cbe240c7887a0f0400a80c7084a1d1440b864b113e43ca063c43d002a19cc0639031019640fc9cd805b0e4204b4bac822f20a1031e339842d0a9a598443688751102200c06390f311b205acb504481a5da424a1e0c673085a64847c686b51f59095614283c083f30ea421e895d04aa120475a8e6b003a10bc75981f9049f39cc115c4291d4107e621e895d075209542408eb5091606a400e8eb31cd602c47478ea10e4212340fc84d11d5e1c8414281e700860bd40a9862b110e22c4405881d10864bb410097bf071e19fc11582a9049d123605885ff1d1d122e21e801d1d6639ac740842f11aa3a82240c43d12ba0ea412a848b075210f44ae8255003a12041d484c5087a257412a9983091913460ab81872b36690a246c4d10919134e30782f6891b12343078fb9095214cc21581571f5a1c84267846b08ce054c4ba951a89a3123421e801d099e4d847e0846b0e3619fc233995487fb0ff482b44c5887a25741d4825508e1130e1a899a6897303a4cb144ad881e03bcb194493b30612364b78f7c8917660c7df4481b3063ef223fc005213d11c6cc1999f1f1910a6144862685db04ec1764255887a095475a801d25324d34b428eb300923aa41f1842908fe3a3c2388eaf032e53bc7394471887a007475996851d520f8c21484711d02183cbd88ea088ff355c2794471affa39ccbde8ea084ab10f4238847f08ee001418884810916444c2469299057a0a14a74816b032e066c8878ffb04aa04d416d90f307761c8441d86268917153402d968511b25d640b590072d3e5a82240c477000a0c4421e8481222644342469299269a0af4215828529d2183c02b87b7221e4454a9f82db091606548bf448188ee15340f99685090244ec14c80e921fe0a044c24481a26212a40f39569054a594c267843d050a183c9ba856f124d11fe23897fd08fe5324b0f9513222601241f1849288ff5ff4238843d08fe120424683e300a2124c00e9299200a44bc0b584af0a6658f2249d00705be43fa246d113003a5a1a240c47f2ffa120415e848b07c610a44dd94e920065ef487d448ba21a3fec87982850856189a240d1132ca6401c1f1805129dd11febfe83ed2d0a55a446c9131200e0a940b5853308fe1a24b43447faffa5a1480388d90532508487f81152cae0a046494471800a225c2384477a0ae5a140654471a1565a1484f446385021924a2c836726c91116b14961f1dda3cec309976c888716fc49c866a884b21b4bba441d808234bcb354419885a4f2c14198f51f751016217842b1f8255647dc43ff854a55621fed6471f7d0e763e492ff233a21b41ce43fba07e414c33b83e7850e65821ebd11320ae43fc02d962923921c0c80343b9835250ca1d9c0391f7a0a2c33e926130f90eae3a093468753133c1d481a9096654d43f48e5087530014a9a8e511e6a3bfc1d4962933063b5a1d4c96f1dd90e769d9955b1f750e1e38a8426870752d499443818e3a1c7c875437d8a7244c21b7c00522150dae45892ec86d33bac7d4936286c71ba42c98d3c86bb11e4c804357b47a4352189c42f060a53320d8c4b503610b860a8814f21ed0b261708c2484d3001c869400d8fda5a82003d0cf05920c4c00390cb206e14e42158269219a003474d844110da21bc43a88170746200c1aa8fe9259a04cc8634355a622002c192816b2e120514863432580de1304213860b22f6586cbd3400da19e432c29c833a800f0c4c86790cb085640dc2548e9b2b3e21aca5a800700190c4e16490cb064a43340ae831286773a6c2158fa32c161102192ce9b064a0cd6bfe896f1fd10c9674d831fb3063e8a18ec28b30f90b2686790cb1e423a6c14582c886373fec09c90f286275e0c14f938a82e3056c260954102e213d2188d7811bd90c067d990f31ff60bf6b0987c925090be673281731cc50bde218939c82e31cb40b84061862a0c4c030879a85cf640c89342e18f520eac3d042c9b4c6498a160c0ed01d63a1a15bd47d33790a76b72885d0f8e4be2137c1512b25099e23897f084c70554b2d83ea84b71984200425381ea2a52113c4a90a621c8426a4223afe251dcac94221828a2d4210dc4a90a09084e01c9626837b44b42c990a4834b41447dc97a11d5d05ee062947709b5037e1248c8281b314ec59740bd807a049a054c1a3266902360549119011a00c43b080bd0aae036433c817a81b30234054801d21e102360548031011a063414c80d920ca43e41de954920ca43e40a28ebf01d200748b0901301be06f4832816b02de3f1c00a88d92281037e3ff87e10dee225c85840d9831a023414c80a90062007405e95490aae1d8487c83bd028a03642ab8005327621d440181c5038605ac0748e791d7605bc46c8e7081b30a6406f8897000a52548a8801701b106360549119015202f400e90f91e7644c40a4803f0701037e8128ec929ee3f2a046c0a9223200740548031226219e43b08573011a2cba05ec03120a202a605e80a9219502f605e81a50a8602a400e911f0e8210dc06f8299273255247fe40df8ec200c42ba80a9034a1d842a1801d223e1d0487a80df00e2050459a40df9e6e05247da82131d5502f60d280a921ea) (ReplayFast.packedGroup 6 0x3fea04bd129085a025cc6a904e812f0014885961f2c52236489181b11ffd00c679c8031012e3cf477f8f410cee10f4256409780623bfc21e8f41057e3cfc04b818d1e861cbcb498f15085a57ec79680ef007a21b443787e1074609349744097887a3bfc15f8f3f012e19e47a1872f0ab6530c494815e812f10f400a8f3524a23bfc15f8f3f089221b443a881710063cb4078872f0ab65a4cd438d351e2a04b423140319e8200c479e8677012e08d218ecd21118e581c186830b27ed025e03884bb1232025a11ac2351e750b861a88912846b3cf433b842d087a103c29c95c12fce21ac79a8861088a1054b4d4097ac3e32dc79a873f046900c604b97771e2a3d04216843d1e5a4e3c776946f1032215c1708f3b006214e47a181dd8e5e0772170d61f23fe1a3c79a41378ad204da04bcf2d1e823cfc3398d6f087a269cc538f430ad2025c7768351026e3cd420397e719be3cec5dd8cb6826f0f4c02d961f1a425dec37893bc804f02a4249802705c204dc18e8fbb2e863e3218ec0392c8e0b849e4905285c300e41fe41ffa79640c209bc42d092604dc7c68fad029223c209bc493026e012c216803900ba07fc16ad539207d07fe025842d007207fc33c93cb2a720a9e82c84c3206107fe21683e6826f10b401c81371f7a3eb433994d4826f10b42e98039009602ec3c684c4817754e482a405daa72413a013c0a909260b8409b80271f7e00e402e837d3301017689b8fbf009643fc0ff90ab017600e425d855d05aa44fc143805d307107fe124828d27c102ee89b8fbf085e0c7489d4027885a04dc21e80a905c2124c01c840f03fe009c7dd86772ab65334436827f25fe4d3c09699671f821ba420c8f97041e2c7a013c43d12ba07fc20c843d01760a9c1ce934f025a0a5ccb38026854f00e415390a6817715741ce934f025a02ecb8e89a13332565a16ac2970e5e0f4cc9e87a923ba0b542d282cb0df107fe01c842d03fe269ca6641ff8ce607fa09bc43d12ba02a41708493026e384c7df842f1c2e174c01c934522760e340f996930e5e0e94ad5913e871b42742bd413785c2124c26b8039087a04dc2748f97052e0964b5196930b423eb417887190e5e4fa41c680272b323df2274c42d007207cc2748fc10e5e15a44a09725025a3df49a78fad234a51ba274c551321a248209bc42d007213a414b82592d4604dcb4944e9b21a184cc1644d7892600e426b98851f79135e249803909a703b4b2a44c5885a00e4ba496f1052621ac4378de51bc2562a170cfb722520b849e4912485c3124c89485d31bee37ec7db93cb12aa0b849a744c38e5e5a4a249ced70a163d02154c677055112364bb88548227044c591448b88f230a2104d26301d20822199cbb9170e19445da42a9ad3a5532153c6773419039e14593e12c06183c46582a9054e0ccc07391a8836b14e40da4481ac8e032a238c039193614e4490827f10de0e8c435919d007262aa0eec3d30ad21e943d493b92d8207721d4da5d269d0c7e052813905ea4afa054c0a9063e3a6a19ac3ad01b507e609a84af051207e218fc0a9063e0ea419a999f206d000e00180092a7111569e490d0863f02a418f423d974208f45c043718a425684200423d86e22f7211bd4a100b65e0403882c5061608f42008fa9046d0fa6152816b07d109a621e826885f304fc25782f8870f065c46c436b86d6221a17cc613050e0d44b339882845b08b417c435b8e260e1a06dc35b0e26036a15ac05b2ad2236415a81930b5110966a28a4c84fb0bd413e43a7831e02640118199098e5ae4c798bbb0d4a0e9a1e0c6132a164e2213ec4551031098e1f184d284ab599c05e424f87c60b7a115c43d011a440210ac60f05164cbc46587c9054a4674a2783e884030a4c13141f9898623320e1c4d728ee50fa086c2890fed031e0a385b7297902a621e895d075207e421680c7021a070cbfe8e73042a02a41004215affa093a0e1c3a9087a25740fc80c7021a10b40e18e7304563acc04282019d1e11c475041c39cd602c40ab8e8f28423acc11987211d410436216843d1d02043400a8ea90c2623640b581c31ce604d41e041c3821a10f400a8ea92ad20a9446c805b0c263a042a68d57085a191c03784cf2eb25d6c75784a903863acc14c8085010e3a3c096811703ce3a8421382f5107e0a0430c881b26ea553c8de89cd137e13642b996c106721c643d141c38c2619cc9178ea0821b3a04735842d0c26070c257816f026a33bc3eb87ef2996004408641c39d0239ac15686130a9a39cc0a38ea104023abc25481792e4265c4ad28881102e1ff400996f903860d9c13e420184023acc14c80051d52355c26782150cf219dc75b8eb1315a11acb124215855a10b4b30886d10d61f848ce92b882530ab430984c7348604a40b5834f315233ba100c4251d41031e0fc83a9087a2574063821504aa02a41004471895e184ca378281103a599c4174201885a184c4b797fd200a3f7c7fa82992842525401e81e70502005c17a9513200214cc254847110d24dd440682a529720802238c3e3139a595c7fd40a9810a0a54708979b01520f34b0c42558ce60854bfe842d12de1a1c7fa4215892602c40ab942104aa3ef487e82152151095633980b108e2122c025825532f2239c240448b82a63eb2238c67324f9031e0fc83a9018e667c4b78fd2887f)))) (q (q (ReplayFast.packedGroup 6 0x66ca0b6d0551fb60a6456c4127912e00eca94969902ba262480290a9225e0d4409c8969024d041681894e920a5018e21e895d004e017405481b1020a016c96380db112e51ac46c816b2ad20a9404580f5036a09fc16680630ce6385c70990ff08ee401c2a9814502da1fcc2204063959e2a6c07780630c0106d60da80ef150a2a2c1429466836b40c4076828515090416a35806f2d32057469083cd00b64b1c06d843d031a04dc0a0810521fe401c89f8139155504163398aff156a2c2c49983651fea0414bd741b18362449ca4a803700360a6444b90a32f0206d482780e9087a11ac07a924d151e2a54207856f0aee077610698ac836b016c96397fd2c3e3ffc89180db21ee0d444898126836344a446c816b2ad20a94339964510da21d440b88032f7e428c9cd812d0362413c92691a683635ff47ff8f2521ed039e7ff946f21ed0176013806f015210f402e81b1036a3efc7de82992a5203b407a8f8d0aa6039c022939b2d5a3eb47be94571f7210341af8351173e2e6c2769693081d039ea948f8d1f2e039c260815b1f2e3eb443c822081cf54a47c68f7d014a3eb40739910836b06d401d842f03ba03bca9095d702d605bc15690072276056c8e68299011107762699056836b54a4932913b006e134a0d8cfb70a1644a20d2c16f2892521a02ec1a503623efc216803b01da06d47c696f10006154c43688750e8a1f8440181dd1f2e4e6c0968fad017e01740e241ddb2223eb20dac26d1f5a225c7be8f970272029417a93c728dd06c602581b12ed218020d8c04b085e09b40ae8897324243fc855900726fa04e447c41a59f6e648489441918dee039e3f3881d28dd025e124831e80bb0de41ba9830804f017404b8005007210f4013801d032244440739a692219039e15e94c901cd0646013968500b9039e065855301de4f4ca30993e81cb03bc2a9920680bb025c0028039087a009c00e819101ca01742408fb281cb3ef4b23905480bb06440548027012e017401c81a501ce3e347dd85530cfa03920d2c0390b7e06947c6855305164cbc49087d10f9a4bfc40e83a310da4ba4c0c800b302a10120d2c28b036210bc01c89210a7206920d8c03924c65e84c1c87c90cfe467482c83ff326506460548027012e017401c843d003a25740c88fbd03623eec1d9828b265e1c64c3e92ff085621b47dc981925ba3f020d8c43d003a3ef401c932f25fe21b4c0c8c9b065a3f020c8c0a9004e025c02e843d003a4d140c881b1036a44ba0d8c43d003a44d44d3843d003a10bc93199610f921a048ce80cd2279064621e8027003a383c705842f012e25742e980f1227a15a42098471225d03c621780390aa256ac078892082274a8c2df84bb0aba497c0c888ab085e64cc98b82a502d6496c4b5931f0c3a11f42d1405d80723edc217804b00ba10bc21e801d224e0a2cc228921225614e410a912281e30a0c1d240e780720e84078804b085e00e4b238dbb1b7a039a078c42f0072557414887c92f4260e4490919d0cfe14e498b90812a0a41da072d6ef08910336217993307d24c5a04bc43d004e257404b80cd057a3bfc0028f3522f6016c21e801d1e7e494407780e51e7a103c33e9607089211d4436886f0e8a0e8c431806d0946179430789a70c5d03960b580051e6a16fc33584010e7e11d42918f3b085648ccafb40cd887a007479f9685137a532479a8f3d01ca3cea04bced7012e5da477f40978152009c76b804b085e10f400e8f3f1e72025cb888f3c812f025c0f98d691ada174c0668f3b0a7213bcaf540cd812e174c21e801d1e7e07cc6b48d6d12ba15742098f430cfe13bc9344097887a007479f8d691ada257478a803d321e032479e867f1e8615a420983e51e7500c617a8b72804f02a421e895d004e00c404b80cd03620014889910f2ab621b497f934f025a00e421e842d0cee533413f840903ba4444450910f222603c4cb3910d222a1ba43a08113163d07760028bb3222506c60d8843d007200140ee90570622103c12688c72c0e44ec19882a683630c740028311087a103c463960703620cc421e840f118e01c41be838d0982109c07a80ef0c321984258833706650e3621695fb10da4bfcd42934e86fb10b41fd433180e212ec23e84270c2e19848bd81970a36057c3bc41b183620c760028039087a0776078818d881e0c72066c031012e0014066818d22266424065418d8062025c066818d20ae0774153d65331a907760ee88d8849b00e42a9824d03ba594cd33424d807245ec152860f05164cbc3e887cd045720741d196fa83bb03bc2a9816b032e621c803418d8062025c06681dd085a10f4115818d054e10b401c8553124209fcc8685a12a8a0932153c03920a21ecc153422b885a001418884bb046a08ac126c0390aa657ec490886d04fe643497f864504b24d3c9f4812d02620524a1a8ff4845708ac81f423580b601c43dc847d2fba581a115c0710976109c305842d00720a1c93189210fa2154440e82a7271251bc15299471fa507760188097019a06c62168bb331aa4152066c005007206a41eb8039000a03c421e80cd221a2ecc88897770a72063487981dd2229033601c800501e210f4b149569054a04dc066818d04565f3c80440cd80720014078843d036244bc89e8c9b138e03320d8d62906620ea2078d61f2e8e5d5c87982a52f9e) (q (ReplayFast.packedGroup 6 0x39cc1a880a5071209ea05dc02701523ab409b8e6b0202063421e801d1d6603147408eb1085e02ec739815b273624f474740bb887a007475980c51d0202ec758418d804e39ac0548ead026e3ad40c68e81020210f4094c40f287104060138e6b026e02a4756843d0252007475980c51d020404757817903623a3c02282952d5a3a841578e73033e0d441448c56836339ac0808eaf087a007475980c51d02001475485bf03ce0a140d8815b2bee5e5c4368049102e1004ac28fa92a4d06c67408eaf1ce605f47504101887a007475980c51d0203d407581011d1e011414a96ad1d420abc0fd8e72820310f400e8eb3018a3a040028ea90aa616fc21781e7050a06c40808e7302b657ac43688172f7e5614152834f2a4a5e940118442836310f400e8eb30ffe49fc40b88712f7e24740d840c5a4ca3a849c58897006e09b413f8e8f1ce6079c17a8351014a04e4ac2881910361f8c92980c5248a11943aa8eae8253009c73580a91d5a04dc6ab843d1d6a063474081291d5e05e40da8eb30532023475b872f280e64f4b49860b0b3e3a3c0f381f5055a33bc0ad82d3045e1f5a0dace6b031a3a0475781791a0d04a60138e6b01523ab409b8eb5031a3a0403784bb084e154c0da8eb305320ab40948e8f008a508cb5196932d5a3a84be886cf05fe13b47398351059632ca094c18d1d020a640f381f502b6022409441f59ce605bc750828128a506d60c68e810aa6592443a8803036a3a3c022829527365ab4096996d1ce506d60c68e810aa65924436881733350636a94815d1d663a849c5889704da09fc7478e73027202949b4823310361c6492989a1248a3aba09bc027026e00147544137804e02a4756843d12ba04dcb428027087a25740548ead026e3944735818d1d6200fc21e801d34be3aca0c6c0271ca239ac217843d12ba02a47568137031a635474041b1854a556475b418d887a0074759828b0c1e16fc735842f1aae00fc46582a50cce186c0c68eaf118a17ec7398eb702b215a464380ab04e1063621e801d1d660a2c2ae8413308a3ada09bce511aae10f475a81371d6219dc0d881b51d66063474081f52eaa3aba0fad74b081e0cc4b0341b59d6a0afc740818dac3e06320d8ce511cd63ad421681b0826f3ad472881b5026e3acc0fa8e8f2eee5a8cb498e8105e21c643978ea11d6e0a1c1de814932760e3c422887483eb06d472880410506087c74091d302861f443e7881d24fe63ecc3c917a826f3ad40da805b087a0afc339860d1d0204dcb14961f1d6e39cc75784b50a7e0eaa0dac42d1ca239ac0d8c03f0c260ab445788ca82db12d49d0412785ea2a22083cb91175a0d845d040bb885e05bc05d4105850a624a080c16f0cad032e14992c2817707d4b8c405d84a20b72013c0a9004e017405d836f000a032c7d9934d2532240c44b804906b23fec84f810121e5032e02597690196041444b847e820b057413690f306363fec47c82de82030b8416f40bb887a017400e802701520404893843d003a5a147de804b085e00ec05d806f02ba262413681b1112e40148548351027225a416f41018152009c02e968500de083408081051f7619f411a94e91f2e011414a96ad03623eb464a8f7c820b05b4037842f0096041402282952d5a06c401d81b5024e041a0dac43d207e3f6c144840f192104160b6803b2c8e0412083c10721f505b6b42806f02ba09b444b81b102da3eeca748f9682db05b4801990f1fbd05b610a990f036a43ea083c0632005040601380a900ba0834b428101020e3e340b6815b1f5a05141dc423b86061b4c301416dad0a3e3407480f502d908d61448fac82db3df4157960f1f59041e013805d01520834080810702b64e6c01d9647007636c46d69031019203b433f960520b214bc0b84107820e5da47e94107855e012c2178107052a03d401d928105aa3f6c144816c820f041c9409030820f00ec025842f01ea0b5494080a51fb6041c0768946820316fcb42926502ba225c01b826d055e04043d681b51f5904060808d9b1b3e3f7c064990b01da19fc152960520125564d35410182020856849946704750406025842f26fa03b447c891302025482106c20d209e5a14bb48fb6841b00ecb428fb7085e083426883e522450836b428fb70096083444b90a2841b3ffc9be90f7055e0b820fdc28906a22dd20d8c6832fa25822093c67d0971018e099816f29da3c943eb405d804e02a402e8063024e225c1b781b101960014879909f22220a0407482f5053264d20d8d5292ffa262488890a9227640141f1805111c5049e0d88897024e032c002911321e6427c074814505ea06447fd815b3261049e44b96992ffa499400b977b2396049c855909f1fbe424c85283e3014a2512093d65302ba00ec0fd90f3024e3fd20fdc1b51ff6401cd0e9000836b0d4411d41b1887a44a4885976507c60054bfe8fff0362428c9cd8295025a43dcb1f828906a212d48919747080e0ae48e58c90836310f400a97fd1ffe01441f182df21ed049e87c83e300a24dfa031c02700ba02a421e895d0362018c093416d81da2dd2093d46b00b64b1c06d812701ea225c0b6946701da2a2a0b6c8d902d651ac02d92c701b6049c07a9781087a05b481f8ff521fa03bc2a9812f28ae0a64547880121f22a1420781fb046a2a5a0b6c28102da03bc5428a8b0532) (ReplayFast.packedGroup 6 0xcd464463800667ca22fc00325b1115600191648893000c87a444580063d62221c0031ead1106001906a887b000c72a442f80063c0a216c0031de110ae0018f5a884b000c718441980063b0a209c0032165103600191448813000c8af4405800643921ffc00322b10ff6001915a87f7000c7aa43e9800641921f3c0031d7d0f960018dee87af000c6f943b9800644721d9c00322310eae00191208753000c7da43a5800637d21d0c003223d0e760019160871f000c762438d800643821c4c00320290e06001906c86fb000c7fe436f8006405a1b2c00320310d5e0018fe086ab000c809433b8006404219bc00320350cce0018e768663000c805432d80063fb2192c0031d810c7e001915c863b000c8a3431b80064502189c0031d710c1600190ae85ff000c8a142f380063d12178c0031d050b8600190a085ab000c85842d380064222165c0031ae509a60018fc8848f000c76d82a91ca9039e13482470596039c86642cb9dba0aa472b4269848e0b2c77f8269206d025e07680968553012c21d82a885974a34123c27b048e0aae001904c848f091c11b42a9acd24c42153c20f052319d4a0640e7a09e4a3c07391248467225ca1084510532075416e842505b1039e44b90a31f6e3ab48958043049203b402586750dd201ac11987bf224e205ca10815701cd09ee001911684d3225c13484510532021c27686450b163e348188137207d09a6987889720b23a048298f8d2062415433a86e9009600ec0768232848f000c1238fb484a7000c8654247800609b487a8247049b000c88d4247a4ca011411a804b01da000c85080971ff908de0018f36846b000c75542338492164c03587b50bd508be0019108845b0534449421f807e5f3a10ad0c70702435a0efc56903bd083623397d883f7054c853900300860bd425780a502f507e6348869d0b5e54620fac2a501c906d67cb82f51f5906ce23388c883631e7416e40c788ce0bd407580c6831b1cbc2b484f0826f1b64b8385f082271ba47c3410b8e420bd42578043014a119c0bd4101898e109a078c661084d03963a5929b0cd610841fb8524819b011c01a40a382b6130414c8089014503261a8816f12161f5ca76800b0012042c13d40c587925c0205dc22d1d0a39e40b78e70815301bc20681972d7251d404e40818bee0b7203fc2b92ae101b61a882893181001e0ae89a10eaa157425d806f24be209c003881e80c751c40df402d880e6532013c60f03f10016254885e8007009c74d80270006001421e801d04d100160028027087a000c00e90d30152433405d969911d640dc30580ef0aa6431c144802d0cfe03c2016c44910da21d43a288030c621c6438e90d724e65244a614005804e3e8c025842f005a10f400180bb015243340029087019a431c0228fa3003a434c6ec895d000e40dc03194971fd1001e03787970c3605743aa855d1342321c413847d093d0016025842f087a0074869806f1bb2375c6e9895d007a0324a9c82690cfe40dc25d879721ae05742ae85250c3611f46434003804e02a486680c50176001c0229267206e431c07785530006434c14d954901ea3fa41a89457219e23acbe88b9f0ab60f6c47d8b988007499c81b80ef000a432486a842d087a678cb78800310da21bc43a87ef102e0e8c401806d06aa01fc7f497d7219d01b6b7888751006154c86b806d314e09fc040407fade221d4401886f074621cc45d886d102e154c0778005219210b41aa8fe9026606fc0b5917b122a49d2003c027005a009c84380c50152433405d800721a6031401390d50152433405d806f087a257407290cf00fe040481b80ef05524344a2b8fe90982109c0ad82310aea03d4089917b2f4e47341d6801b046d044e0ad84c10e5e13dc03784270462186402d843d12ba0654aa7845f2c0e10042e185f3058a0bcc3d18339024e431a080d7fd218e59947f440e5804e031486a80a9219a02ecb4c903701de154c072867901e3435c2ad825281cb079c224886d102e03940cb832481cb3fa4a3790c680db04b447d81c4800f435421e99e30c42001cb78886f074621b440b874510d6421c01e842d1bae374cb4c90372a7203bc027804d2a1a01b4123849934965efcc18858f0b2a0a94155870122f61ec40cb887b096e3fa2062c0271f460f84c8540bb804e10f4078801d21a63c8401680a9219a02ec7d1830524c64bfc43698191936435c86792732fe605ac0cb90370366039205dc43d003a434c79080391bae374cb2390370176421c08082690cfe435c9b08fe9018a19f486840c5887a257408987d725fe03149a741019e4200e418940bb887a007405d826881e3009c01680f1087a040420798008203009c86380271bb202a4866802d01e2040486990d5085a3c8401c843d12ba0a1c93194cd12421f2433c852f0aa6435cab490370e5e543c1529725025a604c7f44101804e43545d98f2081e304040138fa321aa3c841ab90d308aa07cc0138fa31e4202a48668dd71ba6174c2d0895524c609fcc9e80f121ad04060138fa321aa3c849e59086819b433c03f833a818b04f486340bb8192542433f87c921ae467406640278152009c75681370176225c7478ea1018a3ad4b42934d12063aa4024824f1ce5031644b8e8f018a3abc750966528d639ca062cea105020bd40f3969911d63a04305946b028a))) (q (ReplayFast.packedGroup 6 0x29c0bd808905fa14c40e8815d06f73adc750851d245a51b20e8c4a90ad62cbc10081d085fb1834896924121f108c60bd8f3d0cde022479d85310952133c30680a70876267479682311e861ce43a086e90f1223b45388830846312a4306856b07a633e452796e1115221fc318837b09b105ee0d4808b01ce05ec145857b1d3505ee20a80a7011606a407386470a0a0bf40bd8231225616f487b42fd85fa46647504505a61e3ab428890f689ab00e499844738e8a4bfc149946d24c63ada20ac08b0352039c044815d1d5d061e149991e82f73fd42de9008814f094c0c382350772029c17085050891029e0538448808714c4254846702a6010c17a9a47002205ea0c3c3b9046e08d40aec03933d5022694e84490a66105411a804b011606a403a80e708ce13541be8187098e055c092942128460284044847304fe1f9c40e815c89ab08d4bf887e50f864c4411a447382a6155a20ad29d046a094c22485330a0a0ee417080a7807a18341f283d70096022c0d4807501ce10ec233815301da0bd426a80c3082a029a0fdc2f507c6029c06141eb8ac2061c26381572cbe076a04bc1eb012e43ec390846703f5025e2c9824908e6440404b900883d7424c8568fdf0e42151c23381ea8a0b022c0d4807501ce10ec058837d077212bc30684670076141229cc593007a092468445338a7214ca1d3c387074d0bde1f182f68aaf00eca7e41b38a9206ca1c9c6a50725154e27d808c86171084b1641a38616068a2a8c4c92c451536c48801c8a97112c00e454588a200722a0c44f003914fe0399a5d1da201bc0978ef500e205e4767426b886209aa1c9c69b072514e694e8535a79e08d2299d29d046d149638387328a47647c8a9451181da0a4cb0143438c1a00fc1a1450788ce141607684d48183564c43f8883018251e226ac72102a6136c43f8883105a03063f18011018107fe04781ff011e3bfa22dda1f1d3507ae25797f128ee1352047c41d011e116c0f5929d0a0e1412285c56b26d9141e23599031d5e34ac0a8846701da44345578a9103a6623a282d0a327963ab2280c6750dd21d0459f957b168507ae94e81eb2cea20421b1c71b06c6164cb668d3e83d74a3c851843b224a448c895867503d513fe3d393bb0f5113f659f96cd168113c607689a489a72d547a144738cde1ba4239862c88b7023c20e84d319fa11ac278845b2e4e3cf222dc4fd0952116c7a18e5116aa3cd227ed29d1e7513c667e8f1508a214bc2b58e51009600f412480ed00d61f0c43284a50dd23d0a245d6e508ce03b4298848a88b714c42b58b24882f183401e843b0b2619bc1248633082e4de220ec08f046e0b84b3a827a811f107494684cf011e07fe0ff8e80883b133c047841d05c10d0e21d834283d71d040f5423182b213042b398512a861b34237845b332a2e94acc93b907a663e4b5a87a68443056c224823104410b7e07384d30bd20b7c0d480f503524ad40cf84f101de172454044f181d62a040bc816f1cf10d9e07588f515010b7e09381a901ea056c22482e1034a08c618186cf0daa5eaa114cb8516ee0d9c5ba41a581d60882064c0c9034a225c7d141a5912e06940ad8647058e0f840d480f5218e3a6c0778145169d069644b81379d364a047f4412786fa4a0411a4113912e094a064c0c91f46032486880af0226421c21d806f1d3603bc01e94092a42433c0b785590f2e08c47f44113a10e03f41308e9b21a60924d0a40af84c202bc11440c98c8e032414c813707524ad42f48087261e194c22884ed0c8a502c8e28f97035203d40938fbb034a3e0c7c381130cea4d020d2c1911f5904de0d4829901ea191c21d82df256a17a404391c3261e04b401b865308a214bc27686450b164714278843b026e03bca048aa1153e2a740d28763204d13de07582f516c113c674780ef281206947f142df88760a641708235007a0b7c0ad80890c6a473216fc03d293205bc1be40c981923eec7cb80fd2bbe06a407a8e6b01de09245b5965d036a2e3a093c1271d4103262f481a901ea13c427b91350c1a13f413f80c9009603bc47990fb05be400a064c0c91d4d13de21d84ff1d6603bc01e84f689ff19bc2c98da3026f04dc75044fd9d6203bc542828f21f513deb3d952089e317a474792811fbd032621d80c91cf500c6075803089a7134c07342a78ca60a9a164c2970aca1cbcc9e86410b4a186416491df0df20d14c6644d389a63b5a277c5552ea513a672884d78096130c8ce96fd1e75134e728804b0876473c26144c5ab9e130cc238f3489871ef497a8e5089732a6454d864d154112de5a480d5220112b60bc816f1de9032609980c889271564d4342478cea13fa073c08f209e039c047827b1d5a5c9c94e86b92215023e073808f0926091a24fc55925e2209cd434493ae4e0aaa1e2c3c52095091e15592b5048d0f164d89050848f412c828994b1d0101a60348e4c811f091c946808e82bb4da4169408f875210ec11a804b02ba54a498887bd233a0f14047415d89260574bc1826d089212661d982e12cca0df2249c15d0c8e1d544d086cd08de1a94354806f0c3e1e5a123c0e70926091a034c0691e45124e95a8e51090220e479a448188064a7a23fc4b507c6183417b43d1814a04e48f8941b2489000e00183d0815f000c057447d80065d8a1e2c003078911de001871688e3) (q (ReplayFast.packedGroup 6 0x94c2ac988f015d01e6021807b016602d407b8079026d02be25d855924be03dc3cb861b1baa056c9788493190e207c5d2407982b602bc2ac8078815f5e0c05740b580f603ac74d8205219d02ce05a807b80860104059807b0bd2074675a9281200d01ee059807b024f01047a040b383a2010c05980f5024e03ac0ad939b04420b820e8c04301664ad49878897011603d42f485c9033e0d9c6ad8ea11d6e3acc38e83bd01d613dc5b496d316c5039623c81d0816701ec79f807b046e01ec07a8043016639449408eec816702cc79a80e509d201cc2ac844d113235ac7288f3d1e5a269c02580ef2d02130c3df87c3102a1f8443281f508ca5894a3292a91e8619ec54d41f581de265c277800f1e8607d4a5540e58806394422684d681670fb426288d6808702cc74d80ef008502d603d8f20804f009c1be40b38166449c05980f5058264ba059c07b01ca0a447568f39009603bc44b90a3007603d4235940926a62a4447991230f7e4a2441e912b050a25dc05980b530f643da0e2c0f52be906f633d836282e333f454841298fba1992072c23501de08ca044c2870b0901ee03d96151d6501ee044812902620394145807b0fa21f2440e919b129a3a82094c1291ce504069758e7881cb04c401c98b2811305c404481f32c2a06f40e292b51d5902260b8827d011201ccb0a81bd1d1e3ab48e984c70ab211343e887c90202080440e860b1d62102cbdf9195054a19ec0728eb6811303d4267846b01d6052c03a846701122d6213ec041041b585475a41fba7ea04aa0e8c3f110b2219425141c58296152407591d308ce67e43e7927f237a07140df820d294e137419385d902ee47da0b8d615046904a607593428113133c0b4407982e2127a020c2a900823a6a000c467028e03aca25800101d65132021c0f526e611ac5484041808603d413e85d302520a4c0e8804100f207ec21d808b01d60ab41a18eb3052e02242ac82a71d6e083c67b42a789760a5c0a1803f327a53842d291e50a4e05ac16f809081130a5c32382c90ca6083c044427d8252074403c81fb054e09f42018ea9294600fc0a182df8fae4bfc457807c854f0744758427d8526010403c93ef068609f20deceaf0286474c0bc884f0f9d04a60fd8043037a174c094429383a23ab402181fb052303d423595f484fb0744759425984b25a8cb498c4d30fe112a0dec1d100820c94bcc81bc808301e4020961503f5093e0778549339108ce13d80f5325d08c62aa854907f906f60de83b88403100c46d8ea8808301e40fd8e8f0082050c8eb41ff8556012c82593132622652c82787bd308e41420fdc079279e010c74041d1a79e01e20dec34300f105ee26484cb2cb255120aed1af06610366267846b01ea00ec39080ed08ce141c5e184a90e724a248284079855201e2065c0ed16b1029ecb7910080f3036403c408f86d6083203cc04300f2133c07a846b2bea3a0203cc08b05be3ab2021c0430116029c03c843b0c8e0f844bd80431d3502267588eb705223aba021c043014e687c03c40438c8e022402180a70352022c03a808f052e08d4d1d928f0ca63abc053807908763ac475b861308ce05443a0867514ea5222053c647014e022c03c84cf08d6032a053c0430112191c0ae80a7112e0a5cd1d928f041e194c79d8f3d05223d0a053c04302ba029c03c80890352022c32381ff28420a6411981572e4e5de4c7b84cf08d6012c0bd846705da3f7c7fa82f50502322a0bdd10d21f24294127900082bb010c0ae8085046d057602180890352022c20e94210892055c24c40a7814e036644b8e50814f010c04481a9011607fca108eaf1d1e3a840ab96651ce501e6323808b008606a40738075011e022403c80a701b20f8421d84f11d35036632382972f324a349479125054e44aa053c0790112025e946912280f306a4045853501cd010e04481a9011601e403a80e700863acc897846701da0bb48029223008a42a487e86d902a609f2021c08b035201e403a80e7099e029c323846b012e010c065c2c707c25a42021d727112e022c0d4807501ce1834044843b008600ec06584a918fa141c87940cb8096225c04581a900ea039c0448e031bfe43e4852910d08ce03b40a981fa812f01e404b808b035201d407380891d36433c25480d9218d025e03c80a7112e03f444b808b035201d407380890086032c254809702ae021c13f928f01b2424c87d91010e36105a06cc03b0c1a10ec28340978112022c0d4807501ce225c021804b251e025a065c4cf08d6429487c81bd08ce03b417a8bbf067a333a021c60d1d5e3a847478721008501e603c8089225e3cfc053928d05cd01e60e8815d02f606a4045808f014e022421d825903a201e426780cb007208c439c80d9095214c4100984b2201036687c88df2265032e0448eaf06f615ac1fa988f1d5101e60e880a70352022c047817b04b2174c30681f3011210ec03c80cb007208c406c90f7225624ac149924881b310ec2b3848105fa11cc880867101b10bf6045885509aa5b940ac830084630f4ca7c82db04fe234a065c0890352022c04781f30ba601e47568ea109023aa49a4885525fe032a03cce031d5e37fc87c829300f1074605381a9011605ec306808901ce3cec7288f2d099e31f43908f35080660a47a18739309105ee0bd8f2102bb057474d417b8462) (ReplayFast.packedGroup 6 0xa0c0f392630f921f348d083a3054a249433390530b7e501482540ad8086000400c90551dfe3a0481895090f9a0e8c49290532e4e07fa03dc05304d5010e0008daf008601ec82a86152b8e0a5c9e895b70e32007c7e980ad02de3bfc7409051009606b2056c4af00023bfc09f8e8120b200e42a393a8803f01cc0bd801e80f70084000904e8087000431080431dfd0086020800120ae01ec00080ad20a6006401085e92e4e3f4c81f8139078902b60009037015e0084000808b0bd2225c07080ad2841038607a819f0ba603f467d85c901da2d9a057c0011d010086020800120ae008403dc001256a0aaa010c02100f600cc30a804280f700047e98e8123324142021c0011d024d1482a403380e61304213402180023bfa00cc2ab0003010400c800103a100660218615003201bc2138001004212ec0b180430c2a00640378427004212ec235891f0002022ca1080f501c200cc07b807b0d861cda03dd4210c2a01bc4c78427011601eca609a7f0cca16fc17482c311f60c6424380ae81ef0074a1080f70067007430a96210abe1d2ca5680330be61e9a070c0f5284218540378427097611ac48f80e1348a040403d82e911f6480c5c441298d9615f42d6407b8a2a01ea080c01d284203dea1180f50c2a18f4a05803311f62e22070c01d28421854b10855f0e9600cc205866501ee1e9c2e2872b0df20c1c1ea40218086006400080210167058c056c61500de04a421340218032010c00e802101ea18540378427016611ac0568571061600ac2a585f305622f02056c08b0086006401080f5016611ac000819f0c2a01bc2138101015a2654266845d01c22d2c5f5849117d10386000808b0b9102b60218019004203d405981010c2a02b4070854b0f266492080c00133e9038604580430032008407a80b308d600040cf81ba8167185400e806f084e12f4070830b0056120c059882509ca1b7c2a540b38c2a18f4048c5ef0a810086000802102c60084235808b0002067c0218615003201bc21394232842140c07a82610c7a1c1c2668a2133ea04043cc96cf016500860218615003201bc21381290086006407a861500de0384d228021104a056c205854a80431854070942111f6022c0378427097e05d4a11830b0c7a15f42d680910da200842a0412989c6151203dc51f1781006600080191dce05840218615011601ec0b7817901ea05dc0fa89992d9e493c05985411e0e17cc09440b383562d2c0598be683eb185431e85f90a8105de021801900020584773817700f506de172910082f3010c000807b02de691400c8ee702c205de30a854502ee23dc213417788d6144c558416fa512007207bc6150cca18f43d287a10bde0d14420407b8032010c03d80f6823720cc2134101847e059463c407b811600040cf801908d63b9c0b0804300f603d42a28799037501ee03d80430c2a18f42a080f5000200647738161015b022c000819f08d607d203dc01908d602b40458001033e3b9c0b080f5020208fc5a58be90f325b3c24d807a820305bc0bc84ad02024072056c761011600040cf801908d63b9c0b080430c2a558c31e8177036e0864105811b084e1504205836908f60fe401a8461099a02b4387831933da530208dc08b0002067c7738161023505de30a863d0c425afca058503055e109c4b3898b12e625644b086bd02de05dc1b6883483eb17e40ddc5c9047d06de0458001033e00647738161008618542818427023717244ac40619a0a019cab040198086007495a8043003a1854000808b033e057c0708019005601841ed85410a8a3c1c2138825061618f42e095b480c3010c30a801d0002057c07080190056022c0cf93a5008e06dc394873100c2046c8d98f07026f680c16794c08237010c394800102be022c0cf863b026e18542fe85ef02365af2030d5b7084e0184ad9830a836f010c30a8019003a4e94023800102be0384015808b033e18f42cf81b72f0a11bc35281370bde3c1cd018664836f1854adb842700c222b2015c403270d0066021800102be0384045819f01ea007430a801907b623ec2a0854530ca3c1c213830b09be00861fb80ae8033010c00e9865008600040af80e1348a03d401087290e62056c00c802b0376680ca6082cf036e46ca0ddc00102be022c0cf8f06836f1854d019209298219941ee85c5043a16b20adc615084e209418584e5307a152a010c0010086057c30a95630c7a056c01097850da24794ae49a9882b7010c30a96bf0c7a4ebc000940b008e0abc0af80e1348a109c25e830b28fe056c17590f91d4256eca23415b87f200d4056830d06320f643ad83b68123024468240e1803a2424397856501c104de4b8853f1335038627a84f92b8a116423740918eb60c2c18b91e28003000402080f501d603842f480410002083409340018002010c30a8073084e130425387fb08d6071402191230a7a05e404887fd1139024621c919d10c223bc048400180861fec00090c721f20a64043812d29063a82000c0430ff604dc00090f8826f010c30a8073084e13043fd90f90966520c75240f78ae21512070c46b152202d62339128816703840dd807a80670f6c01997a30e96157cb10852b0a521174cf09370815f2a345838491160901ee5b28c59036e2fb203cc3510891010e03d804300824352021c043016601ec05a8079026e))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc24180731a2a25e2030c6150352018402180670c79010eab0839f0085019e30a85ef06162874213956113460892030c01d0c2a00ac235862100c2170433195b50bee0b6c31e93732ac230cc6118c37186a0e440fb406190560c2c50e84272ac2262c4b38987078625b2025c0070c2a022ca60804b2366018416782e880c3001c00e8615003e012c00c91b304fe023c015818b27ca148c7a8404b803e001c0489a7a803f001c30a8019099e023cd22801f009618f40309561062e287421185cc80c3001c00c808f348a007c30a84cf009618f421192ca809718542238d0500ce01840f9832f2ac6085c10880b0803f007c00c845b1e41010e18c830901f1007e003808f348a006426780010086007c382875b0d6e0a5c06c401f8002001c00c84cf011e6914021801d089e1854a60866507ee0fe400f91b327a20b34023947f0232133c235811d02fe2ac200fc01d089e0fdc0819a4508d61854adb863b0252007c90681671a2a25e43834043803a113c30a95630c7a571c02393af281603640d781370eb62d24d3f8665044a44042c083f902320b9200cc019219a012c0478019000e007430a8001089e010c31e96f7011e001c00e8615009600ac00c80430c7a46cc227807b29820b3c07e4043800e0074228852f089e185401585ef0bf269ec3338a1d065e5584039956302ce345402182cf2435012e00c90cd000e023cd22804b00321854000912501b2056cab094c10cca04a48d982cd023904660b38073084e046401a415b8c2a558c31e93af026e1d6c0d5408f8002023c003404b8032001c30a804b274a433207ed3e50316453203dc25f00f5012e00385410032022c0008007011e012cd22912501fa2884235861508160ddc0ad91b308f60fdc1fc817902ce01cc21381190e4e04720bcc1791a2a2ac20bcc073084e1c1c0ba811d00e6229c393811f03b1056e30a808b241a1694353870707261c140b38d1505d2486c89540fd8c2a56dc14b93d102061adc906801f2ac21c1c0b38d151322260c4c3876b2255012e0f986152ac618f4ae385a10b4a167410c8217041608448e280b10a82012c20540b180e6059c1578d151316260c4b3898712c2107c3bb98a28097109c02584cb0e2a1c3c0b38d1505d22d240db408fa51e007203dc5f334f5012eadb842706d211ec1fc80350f3607b200cc001000e4a3400e40078096000494e8019000e434a00cc08f00960064000928f000e01ec759912f05da401203dc4cf08d6119c03d913c811f012c0008007251a449a03dc45100de488c0ab818500361ce406d832f194e073c091404b800e0ee2021d16d203e09d48a6400782f2133c0038001251e1ce4047844f08064a7422884cf08d60004021804b01621c6c03d846701da03f40e98bc281fb119ccf2407ba1e601ec87c40b1a26601ec88a408f82f2133c003801900024a3c39c846b02b601bc07e81ad253a114406c852f065e119c04780b10e3606f465382a303aa30e2058d101227202c475b408fa14e424c04790ac835b03f439c846b26e6085484390d10b2634a2021cea900863aba0bcc0010032001c0ad928d00de05e40bb928f089e4a74228852f035a100c7ff912304ea442a0d6c73921ee03f4895871d34f2339c7ff417982b6001c00c8001251e01bc91181570036021c0f58271053e1ce4227845102f2061406d832f0f2a048c18581cf0be606ae5a4912a830b055c18c8309078e061407cc0f903b105e6138873901fa43dc06c80db065e048c0e7912b0e3a2d2485196c3336e0bd4669408f8cf6023a0adc019000e056c0004177afa21a0c213415b808a4994235928f0e72225c10a9373165100f60ad8356800f05dc11a803d0032000422480070e420b84076815305ea119c06184d10fc60df444198da800f040c003827a82ef044c00c416f88ce089a0adc33b071202c6390853880a7652c117403d803208d4129803d08920ecc029837c807b000413680b108920ecc170827b087212a4307803d0a0d04fe6d2833081ef05442338fd126bd038634b985681b33514996405386a212d41448439014a04e4922963f0fea004cb8d40198002006494e800100324a3407080d900a63abc8918d2b2219014e21c813f00a64d2423c8859112203dcca58eac827f3aa4d0f910a81c3036400c813f2e4e05bc0ad80e082df05dc0b7817903563abc2988eac82f305e40d5da1f0a0905e62358eaf1d5a10e42338151323e349451c8623291105de000856b02ee03867589135225a449489c804b01c105de000856b02b7056c0b7ceb3343e449a0adc15b0dd219ec27e871b1255056e8959a1f1d6d04fe00c8101a51a000207bc531095209ac284860b095503862339311110a509a06cc00100324a7400c8e511e7e3cec000928d1e72183c25484390076141c796407b8c1e09aa00cc235046e4d141dc40018082000400c90568087183c03d4021b3aa3f4a00cc0190002010c01080e1206d00860009037000241543078021209e010c00c889701ee414c7409727209610d406c903e81ef415481899af11a240fa070c06f0c2a109c2278451053202bc6d791b32ac6167c2cc85fd0bde0f5416e879d061502be0378615084e225c22784510532525420591b32ac6005c09484010cca28743c78c3c815b03b47444043800240dc0008043015a185477f8e812062) (q (ReplayFast.packedGroup 6 0x8ba021c0b10772094c03a816f057e0e841458235007201dc3e88843057a06141d5804306fa5e341a7838b0891010e11a825301620ee40c283ab051600e403b87d1108611241a88042830b01d40b782bf07420e944ae815a8163094c11a801d089206141d580b10766538403640b1850e16143e687e307461f248cd87d1103a05bc0d4801d07420054117805b0c260a5c1d2895d2ec20df400f81b502d6027c152827704f2002c00781e5069e04ac00d80b0836b0a1c4678584830b08d422482870b0a1f3c93f83bd0309000600081b4840300046c641ff80020aca0fbc0011f7907d60008e6683df00046ca41ed80023dea0f5c0011ef907760008f7883b700047c941d1800239a20e4c0011f2d071e0008f888387000476b41bd800209a20ddc0011f5906de0008fc0835f00047df41ad800239aa0d5c0011f7106760008fb2831700047dd4187800236420c2c5552f5101b6000806c830306045be8cad093a32a20c0c18116f6125c65541818922123c5c1417f960a2c342478b0682f705ec5938497152105ee248848f153905e6ceb949a82eb1d0421b85432731046e00084cf023505be00083a880d354cc3e7927f00d1056e04d82bd2ab25a14a9f809d2536160c16d947304ba17320a8c001003a01b209fca45028234ca09bc0011f1904be0008fa28253068cac791eb032615c412b9068824f016c96388d90346100cb0380dd090a5cfc1e486970d4a1bc4be5411b8c8e01b208cc0011f6d04360d480e68203149438398e481fb597417d833905b9023e306808e81f30b8404283b881ef2634c4a8962816300ec0749481101d024e38398e680530bbc01480ab27be0912039c0730655023e33893368117173c6a1406d8752000e001827a805b12d417b402786a205dc5a9400384a6000c016808b0352152407580f5004e0e1c2b780fc804f1124045806d0a92009c1dc408b8556016c03697fd2a26119c1dc846308fa112439084db074211dc1be88890c1a0432036c46b08ce01b4203808b01ea5f4c155408b85323274a4a8017010a5ff4bbd844923963374140835106ad01b6a4a846708d6006c14c895d2f02023c0d4854901d603d407e806d011607742b7408f846a525400b92c711b25e0414c808712ba0aac0e481c703125c04076806c80c710bc22182bf0889000e129800300c603e4049949d011d018e11b805b016203dc0a580eb00c60e3c233803f01825d641f3406381ee03ac0a5854900b654cc3e7927f00c503f623599a081ef016c058800308820bc401c846702a203b4060975907d102c600180b1011e024c07b80f9888a005417940f7807254cc3e6952f027d02c60018ee7016210bc21e80eb085a1524233803b038502c605882f10666119c075803f0a92070a058c0b101b31524a9980ef0f9e49fc1cb40b19b4a3f4a049c38f002a0c4a047c395088101a62a491a68007023c03496290122000c049843d07f6668c17940938892024c20c818707cd024e4238003089200e4143807d0fa21f243e688b1103a214c3f1991f08120e7418d84670b7a155c390860f25da003c319963508e252aa047c449000601a4b148091011e10f4179848b07f50246ba382b9074d023e143808f323e0f9a047c03900fa1f443e4881d10a6647c1ce96290636060c1e082d52ece5ddc18f4069800611240b3808f087a01a4216408f811e5d1c0c78199054a076c049852f0ac600e414397cf066e1c7c07b408f811e211c1438091323e0e72048c28705f2647c1aa408fac3e55a415280930072023c0484093843e0cca047c039011e119c07680c081235f3c1b2408faf9e0d52045c2310aee2ef203dd61d002251ea036c40f176101a605295d12fe1019e02d961f2ad22364810852133bd01860978173169500f601e8332809700741dc404382920e2a020c14d02c900be0368428805746cc9069562803f0a5c0bd4019803a1854037801f251e109c0258541061617ccd224007828a2142000c0430002687c0174001805e133c0038041011611ac05a80610082001c01784cf003200047a080b5008603b401590ff00764a74a10913102ae0f448034043800e010475a402f800e010402191288057001c0008041011600ac89d8043225211ac05a802f00c30b1c1f08ae8805f0e8475a80ed112e42ac87f872102a60bd406187e3110605bc26d9131095e07ac803402b805601040038043005e3ad2021c101003100bed0f91288057001c093401980820e84003c0070c2a0004045801900de109c2a2801f0c7a00bc025401f803a4a34947929d00de18543838a21241a06bc08d91b32446055c14c801b0056048c0218093003d012e00e861500de109c94e928f06164a342a28541010a56dcab1863d0532502c2be85ef0b5a4ebc22385030d2e1a640ba81af06ee488c0ab92fd0036048c04981cd03020d34191402f803a18542b0856b339617b4185402b8af20ba200fc19d29810066003801d00024a74003801f0032150430a85f30bf269ec50e970d0c7900660038541011e012c0008007003e0064030854503aa00040038019011e007c0258061025a007430a802b099e14bc033802f236609fc0b38073084e129c9b995a700d100be2f7830b143a109cab0802e80cf185403396f70c79019e30a85ef061607bc2134061803a185401584cf08d60184d01894b0d4a) (ReplayFast.packedGroup 6 0x21c00b863923920264a5088ff251e073c8808061990a329a015c0190c2a01b200cc15100de109c00c84c90056431a025d5b50c7900ae00a942108a2018421f965730c900660378427003200ac0258081a18e0a643204059887e431a025d04308a2012c266843f0abe144c1ed939f0e6e23ec361817e809700540258099002e5254863404b822e5084863401980de00542138019094e0214025972708a214bc03080810c7a1c6404f876125121e6405384cd21fe10dc02c8195022e020c00b91c901e64accc5740598132027402c802300925eec1628123335204b430185b32d6221541f990f2813f00542289727010a00ac2b887370846145c361809d00b2320416299a90c05020600c806f084e0204030844f08a218ec2fc809f220200ac1ed85710fba2d2204fd28f1bc608e4913408180c201bc00a8427010e470c31f8641002e483496391c901324a2494794a124ed0186228844f053218fc32085fd03624832025c06f002a109c00c810900960a64a4a844f0346619400b863f331a1fe446c404b802a43cc02d837111b100ae00a97fd253a133200cc0150a9a431a00ac09f00de18542138019099600cc00a804b025e0a6422784512ac600ac3c7879d015e02043324019813e01bc30a8015009600643cb929d02c650840dd81c7013e00540258019253a01bc30a879702c650840fa809f002a012c00c929d00de18543cb8163284207740a2809f002a012c00c929d00de18543cb8163084e508ca1081db094e1bdc3ef919b254d006600c81a901420184a1194212816076c0d4819f218e051417a8be501462e9c05d40a3835203d2030c019035202840cf809f0c2a46cccaf829900aa03d40ed81a503a207b487c80e900c10286059809e8033027c00c8136813f00540d740558c2a0a6cc4a940b0c79012e00e81bc802b00540979421112e012c94e8157037607240f596650355012e0d6812f112e0a6407e8001039204dc0dd80e9050203d45b940158c8e005402540118022046c008804b80ea0434007401183760154025809f035a03a40a3828f05ea00440d59289036e22ccc304011ac7621fc44180110fc6644204fc1c90123225c0974055826e0154025860d2446055c2688045035606ec000843709521c840a980f708ce616202ac12f112e072402581eb037604ec085404b823201d407385e901925c9c95a81bb033a07ac2d581aa80230044bf0404388ce046200dc1a9001d0056267806c801f0054170800f022608da007c00f050e1122007c2ab028608d401c80430742006c232816f0b0a1f443e6881d0fc64b24b7a80a1001e0df4025827b04360ecc2638197317e04aa025c23500720aac0a185850f9a03a400d84650fc64b2406196f506fa003c05087cf24fe1f4440e804307421304224972d069e07ea021c04302de25741d2801505c213cc129404380961124144823500360aac0b78237029258e43e887cf108649fc12982bd00860eac1de838b069e11dcbc683b301d21e2a021c16f057a11240258289046a58e43e4919b0fa220743e680390292191c23281850766086cbb0827b06fa1304021816b013e008c02a812a8087012c14482352c721f3c93f988a802b006c23282ab0892094c11a804304f6053417a80e901861f7c3f1919b110600540b5939706fa02c49d583b2808708d4224801b08ca0aac0218237051a0822021c253046a11240f9801b08ca0aac00a816b028a0bd407480c30fce1f7c40e919b00860ee4c82837d01ea0882021c2350892007405183a103220df200dc2530892010c11b80f90556010c11b844901220ecc05e8299052a0ee4170817d06fa03fc13d95412f56525c00d854e81ff14dc06340bd8556010c11b801502d605bc2248145046a03a404883b3074a257405e837d032a064caa4827b0a6e03fc08a810f05c2021412883b92c762224401949305b9043e22481f305ea043c5b9989505f60ce4114410f91ca0d1cc8940ff88924e6c5a682e1067a617205ec043046e00542248091076608d407f835106b2270c05e889705c1003629b949b02e60032048c253055608d407480b101ea05bc038809081f30a2414080f8802b05bc94c88d9002902c60b78197070e4a6400ac22f002a0e82048c17708ee2a2a03dc043046d009e07780268087010c1294065811a0eaa021c235007201d40b7806501220df408882ab02620afc1dc80b105c2010c1d981310c260a0c03e807b0f91010e032861302220aac048837d026201d4032816f057e0ee405882e1002a08bc11a803900860a0c152807d22f61f443e4816b103a466c23b810e822302440328235007205bc1be844908ee04f4143807d0fa21f2440e919b25aa5cb4152800f2e8e044425a83b2812308d40b78091076607940da82aa83cb08d403281e5077207a405882e102de5dac117805b01220ecc01c86130506079c03e87c90f9e205493f8277054a534c04f41e982921122048c06502de065c04882ab002a08bc8bd82a50c26050c021c2350072010c06882e083cb01d40b782bf0556079404883b283cb05bc0dad62900a501961d080650516012a032c3a1046a05bc03280e905564a64a64816b03060ecc992837c80cb08d449f83a130a605ba02ac0e90c1e1f8c1d1816f07420f5c1f2834f2b0a09e4005800f03d2019440780db06520e4428c81ff00aa))) (q (ReplayFast.packedGroup 6 0x669400f819d03d6332400882c707c22a1a005c0eb015206ac29e800b031606a400d80f5007602fc0e180f3009d02fe01d81ab02de050ccd28077033a1f3c201927f303a4a5407c81b68017002c0e180a9035606a429e80eb003603d405f80f3828a06ea05fc03b009f17a40d581a903d6067c2e480a529362d2c5b287f1233613b43f187fd03762da405f83790381002e0d4800b01e606ba005c0a90356191c01f8143030e07bc00d801f00ee07ac3e887cd006620741d1860b00150136a2d93a680170a2c01c92e9259e002c027804d0496561413b839b03fd03de5a489a3065d004609b80f70806607412c801b002206ac0db81c90506050c2c287cf24fe4a5407cc3bd037503de00d81af002204dc0d5818b01ee14040db40f783160b240e48249259e1efc97f81a70375035e14b820f0ca6351a054d2b502dd00460b78011256a0462008c0d703560184008813680f70a2c0544011835e0044030807b01e719bc460401181ae06ac0308137099e01b40c580d701e606ac00d8011038606dc2af8453080658c40ce40f380f600440e1828b035e01ec338871b0c1a006c0088cb90385039e0d58061026d036e0a5806880f701ec06bc01101ad01ee0fb801b00f606aa06bd903038500460d78011002a07da06ac3af02420682064c69331c902f622997812d0a2364b03812731de1a9404f409b8e8210dc038805b11b255a4b93816b054a026c45b808e81770d6c97040b9af3a113a059c071084d017e30a805e8163036c0ca83ad013902be17a81a901d608b407a87e7101618145c84031850200c2049c093104902b604384ed01a9001e00380ce814f11440d1807100b6236428d8517080212c4c64407b802a070c030949d026d018694e816f253a587c053806d015a47fc03d80a703324dac03040ad814e32dc036407ba51e02bc03d91e5015902be03d80ad2c3e035c0c785632fea1a641e5407b831e029c036927b00f502b62b1818f2a8e029c228806c814f4a7405340a98c1e6032053d4c904a5028e0a2814f1e1d028607780ac81171084ac781830046027409583ad31e500ae02d88d92c0e4b1c06e80b8803f05cc0bc401b80363ad40d68203046a06b4228801f251a3a0400d8eb5261e3adc2278ea101163abc0388ea900560adc23c8eb30e3a03d40a280eb179a13b45ad401f80363ad40d68ea11d5a028400f8eb2814308d4228852f0146028475440a38c1e022c75784a9035a10c4bd896eb08523a0443f8e732ffa0fac72840a180363ad410181ac81173a840508e7301163acc1448235035a4ad4756894310fe4a2c1f740a180363ad40d68197013a0af474d408b80363ad40d6801f8a9a3a6a00dce9b046a11440d682350036066432385610ab2157c74080a11d5a5ae41c384c7032e0ec429692390389006e0d682350346355c6aa8eaf003e3a04051809923924b1c0b582a50c26029c050801b03263aa4045856507923ab422784a92f92102c9d0888d22fe002c40b944305b9022e00f80a700363aa40d680a30132068c05081930c264724152816b1d5e191ccc48eb70e82122404584792d7604fc4468671102e3acc2d880a881173aa4323808b1d61029e2288234814708d422881ad0c2608d402d8ea900923abc051856504d63ab2051c1ad00b6015c244801f1d523a04757864733123adc3a080f508f203ac5e7401f9d5e10dc11a81ad0c8e007c759928f08a2662475b928d0e823ab430980591ca2028c024805b04d63aa2051c4a90a5e563c04c9a5d02d6072c4c99a8a80b35084a4a81cb26ed007e11a801f08a1010629d9346803f18347578437046a06b4297856b0ace3adc75687410ce212a49a3805b1d520f8c23c805880373a0400d81ad2e4e3ac430980a111b2068c0b59569054a016c75784370a5e191c03880a31d5a15c4254844f014e10042d9998d0cc2109c08b801f116a196c3378eb30c7e18f475082cd0f32010200fc881102e007c75988cd1d41007e6ab8d55003e02a6750883f1d1d029e757816b086e11d4b91888f10c606ca051ceb1054a06b402d84370a5e01c42b280331d6e19843a08675118e4cdc45b809a814339cc74080a11d5a39cc740813501ea11ac23380eb02c62d62050c01b0ab2159475781751d6d026e286850f094e11d412d98c881031d043388b4280df065cb5c8335013901863ac819b0b1101669fd8508803b0214007801d00b201b4a9482d280b3006402c801d002a0544b4c9529071a1014b32832c80b30544a35801480970ed4197401980de006430c8707010100662248019002a51ac98790c705321534a10952908a2113c0d19495256a13b400b8645013223fccc68cc301ba45f416e85fd30c900ae30a881301360c2c412804a803300ac00c90c7002a02a494e843e8033016400a802b010a006430b861521f2018487b90c721260a64750844f03465254b9c956d002e02640b590fb21fe03a421b835321e6100423a9a172d1e218c4474061802a0184863942108a2595c81f4061a1f2005415b840b08d643cc6428d0280b3005401580592ffa02a407a90f9207e5c9c042846b2bea028484b40598056018494e805880c3005401580190c2a027c03040a19d4a52ec881409faa9e16243af4061802a11ac228809f02c6072c0ea928f0132440400b91c30c72018204fc01508d6114430a94210106) (q (ReplayFast.packedGroup 6 0x404588970062060c023802f0eba00a439c8169096602242b88c151042329cc748555009d0256000979d08a5022e00081830116028c04a40a9815219d433d9082815341fc338907c814717a401482a0812b00bc050408b8002060c0c9802f03465ce404a808b014315c4228408b8002068c07a8047005e1d74014801b006617a422884b101520004008803301921bcc2bf80b101260c0c25b834118ee022c13280a1294a45ca045d0a705023c4a018c0010306064c01781a308ae00c2044c01b2202028c05094408063000401a85711a5a114c2e58031081500d6000803330ca12c4bbf4031af3a1002014c011000202ac0c18193005e011c01484510a9a068c01881410ae200cc25880891b5e022c01a829704a2083c16e9803077e153c8299057048e416201ac0110002038c2a68047005200bc0558183006205040d184510ae200cc2588089011603d42f48193003600d4830905d2082416c82f9033018a0bd433a8741331e335201ac00100b600040178047005215342008fa90069031682e80c52065038e0238029021103160768a828117022c6e34089800202ac0c18451005e00c42b880f5008e00a40d1854d006612c426085e90162064c0b5844f0a5e006cc32979d2f021004ca98fa90f2a153c0968035052e094416e83bb01de07043ff92ff011243ec87f90f90a024402044c645047a02247a18d790cea3d0201ac00100220ad40664031800202ac0c1816b008e00a422784510a5e15340d1930f08165e74ab480310166129c08b852128421004cc6863f0c7a09fc16687190f3200d406280e321ee052408e8f5e81c7052c0a68f2c818b059406240358036413c77f8035207d00c6000844f008e00a420597812f3a4c3c05880ab0306064c01784510a5e15340d1801b0842185c258840108ea654c7d4848507921e5434b812d01c616b40b48019053203d418182dd0c8a55e438c8031009e03cc83880ed01cd03ce26e888310c603b4250403181ea006c07780e70062429a073c10701ce17542f08bd881cf2dfc5c783751755038e00080ab005e114414b8128818b006c829912500d23cf2055c001008e00a402fc05f0131022e1008db91b8a350c6df405f81720002023c0010572065404e40298002022c04c81932b1e00a418780fb0dc61b940b591c9005e5c9c15b9a3b08a214bc2a6801b008e017c6d4909d01de12e202fc6e1005e017c019956703020b3431b951880bf006c07c8e04808f000404580990326563c014830f01f61b848e482a502d600bcb9382b734761144297854d0036011ca9b8dcf00be0a040c0829901e5017e00c8d66808f000404580990326563c014830f01f61b8c370802f2e4e0adc2a6801b0bd24c3c6b28d771b0a362cab380ef0e822f12014c0012e4e68ec045809901c6064c0d1832322fe031401480fe806b05540734029802200cc30b861900be011c0f88035015600a491386ee81ff0004062808b01325c9cd1d816b23920a94ac7802f08a214bc2a6801b01e603e482880db224503e607c904f334a442a07cc4a92c7a412c879814900d103ce0758f3b325a3cd2062c001011602640c981a32e4e68ec071958f005e1144a358299018a15c2071c02f01e6006a045c02f34765c9c00d808b01c603ce6e58daf1bd652ec700408b8002005ca4a802f2e4e0adc2278451061e1a4434d808b016203cc07f82cf35120f6404e9519261e18dca9b8d750166045c07c40ff8002114404586e1002e5254011802f2e4e0adc00d80ff0ae2153c07b91331b16371ccd28e2c81ff005ca4a930f2a6e35d40b480f98dc22ac2079c001004603cc2fe86450b4e153c39b80950f3a0b62079c00100460b7416b83d9012a1e74bc3812a8117000434d808b03064a3494786e10d22005ca4a8023005e11440588737024619040ea827f01ee44cc6c5991f1c6d038e0008057004611440d1832322fe038c05880f3251e060c1e6812b0246108426484cb03a6489c31e92030e6e1b0c1a640f38002015c0d1832322fe02c40718017292a008c0179a3b2e4e1144297854d003615c41e486f105b65c04152809504fe04ac0918421094e1324265812d244e180c31e85b30e3203cc075858525fe03e4839916b334a452a07cc8552cf2442a075cf5d1e8e3c6c79880eb1ec503ce0738f3b1e823cb479a8f1501d7184cc6b883e81cf00e452440e3800200440588023005e5c9c15b8451034600cc260952500be04ac27580950aa20b6c3dc97ea817f19c454d4091803603b401780bf01220184cfa40bf805e01840b140a98002068c8f9861f0d3a1aac99c409180c25102038c061005e058477380e3005e01c40308e8100c201c4827807100c23f5c7e98039283e5fc2038c02f00ea01847eb816100df03aca20404f88ce413a021c0ed003500ee030800e805f01bc000401582c6020a008c0710001002e412863c8003000400581188003000403080f5000213ec005846b2bea039a000c00b023200040a981ba800306ac00899590386002c23580432b26221c43f881d233600040b78621251e06dc38d81bb0e7230e40ab802f03d500060058043026e03ac0a393ab110622243f1928701864cac0e18091000100460d585310952002c02181f7002a56a40e1400b801605bc94681368017002c0fb8015038602a400d80e9028606ac0d4816f01ea) (ReplayFast.packedGroup 6 0x4ad40038017004a012402d80830dfa13b4008802302ee006c01480ed0046583c8009009176e3fea014d03f21f200bc25a8173274243ca003c0010022007495a802302ee4c3c142845101ea225c310801b23924d3404c82a5012605ac0208cc32f7e0bec40c881b102e202492988b5000e03a401490f9293600be0118ff480530bd42f881070c4a2e52003c60f00463f4c003904921f2023c880401d8002008c00a801723920264152816b2f7e206c929801d1fa64e5c827401d802a005c00e40158046005200ec001004602448e48099054a05acbdf881b24a646f400e8fff20024864ac9401da72e526c8914013a3920b6c04e80571ff1000e4ae802f001e000c1d2800103460a54bcd9335061a0f34014400380020074017800f12ba008c00992670892010c023803d137a000a023c001003a00bc007801324ce11240218061003609ec1d982e1051e0952021c0610046006c1b7840908260ffc14082548027003c0308001002e4d340118449008e000400b934d0086211c224810500be004c1d9405f80460df2009c351096a5f3430787f524a62074ac280130835011e22a836f081259942094043800255a415288d902d61124011860f020a010c1be860f06a212d413c881b24a64a0a021c3550272033a017c00f005e0bcc00d806107f65b9442a8431004610b425a83e3003a52bc2214041861a5172017c001003a110c011842d05962574b4288d92ad2068c222806302d646b4152860d00c20f341fd84b500da00bc019842b09fe0d2c1a481e329f21124096827f019d00ce000860d00b61d043388040805f000403083fb0c1a016c297856908561d043389346803b007411b4023804600bc0079a23000100be00080230066010cb148061005e006c12683a1045e0eac42d83b280870004011895d006626f403680012eae00ca01bc8d9000100be01780338046003a017c0010046060c1e99299000605640ef402980020a54bcd805c80470004011802f011600a4019805f00b60204201803732a61a8420040378002008c987803300be55a4014808b005e020402d80730802100c33088d92c5202cc08b8037112e12cc0219440806f000402f805b11b255a4014808b005e008c0198081080601cc20086612c52068cbc083c9008e0c8cab686a3261e02cc08f83df33fa00dc06a8117013e1a5439d801b0f460cfc05a80ab21f240fc87f90f701de32140a380c0816b006c05b90fd212614e487d40ab85ca0dfc1c28373197501ce000808b00465e04014802f010212141fb86970d5200c4039408180024c3c0d19607118e654c24280bd31e1017e011805f251e03d202fc01b01da008c040805e814358f4254912681130c8c71a8e3d0916389a040c0010306142a02fc001005e008c98780a10052017c20582b70066022c02381a30102225c04491f306461a740fc87350c3e0b44d4480b3013a045c04340a1803637ac6fc848b1c0102261e7825d12bd0206235817108d6006ccff8081009e412c8289403209d020601c8a9300ee05ec3e686e10de20e8c19191ab1bd5017e0218a8e80670004011930f005e022c02381a32d0a0af404e824302d600cc1e4934b30c900ce00d8daf1bd637e4700853d3259008e000802f0116011c00d80232d0a0af415b809d030600cc18386a71b5e37ac07d875b1c0238740778555014500ce000802f00460af404e81830066028400082bd0486626404e80290bd2113c22882a12dd217bc8f3403380025a14c3240318002016ca158400804700c4000802f008e114401985712b1e060c0e9802330da0492019c0012eae03d2018c0010062011c017875d011600a4019805f2eae17a4b93848901120204828801b01de02fc898408181121144297801b0102415c077911301470144218847901ca2f243b58bce811302c400d405f8066017c014802f008e1d74018801b015602240518571311e02c682a912f2222669479f40a380520f34235873922f2329a044c02f0066017c01480470eba00c40518089079a11ac39c80b5194d022600d857120ae03bc2aa808917aa1dac3b98bd3068a2ea2051c001005e19c40518571311e2cbc54d82b7092a2caa051c0010ce2183401780ab0052006c0c19779079a076413f846b025a1ce46538cfd0072081c90e4089835203bc2aa857117a100ce0178031226600a4044913d0146100c0558033222902ae00097fd014100ce00d96e510aa10c41f1803322564164b188f4280670004023958f0306008c01984a7295d028e000802f2266114c2b881832c5266f458a911481130004bab85e92e4e445400d9059334a3d0a02fc001005200bc023875d00be022c0d183231c42000404581a3005200bc023875d00be0c8c370869f0d2247cc04480a3251a563c0c1873308d2008c5a495dd03aa61aa051c6e71b8208046dc8dc50ce20d72044c0890117000402b8193013102260008029005e011c3ae805f034647cc19186e10dce011c017875d0052006c07785550112381400097810dce1d047158051086211e4d1380e481132f7c5e28be117aa1ddcaf18be280bf006c18a8307020636bc70a80fb1c1a380470e80ef325100ce008812b06b663ca018c00100be00040c98033006100d601a8bdb16de177c5eb4035806a2db42ed8b70806b17742f38bd880670004019802f0052068ca1580348063)))) (q (q (ReplayFast.packedGroup 6 0xc0178023003600147eb80070042007488a963120b1008601180031fae006c01c904f28c6442a00ec003003600e4990801b000600e401187c90f9a1f3c42983a3237a0074c0f92e3294e104498e8ffa803b000c0118020800f00040118003000a00bc7eb801b00725a1446c801d02d6001c8279059015201ea003c003003600e403b87cf24fe03bc03481bf0aaa44aa002c0010022000c011801b000a40247e980ef256a4004cd28ffb2d0a2364803814101a66522002c001005e00cc0b588d9013a0af495a800520a2001c82b40058006006c01c813100ee4c040024033805e00cc95a8003003600e4899988920a100ce003928b096a006c00180392c7a00b409880ef240900b6000904b2d0a415a003c4b5003618340168007209600cc82c40078036000c01c8006805f00040018023003600bc02d83b9269a23640b5913b200a010c82a801d026201a489a9127261e4ad489e8501225d010e0008043005e23640b5802300364014133912680874a341dc402f808600bc030912e805f006c0018039005e1f341d1905523564442017c02f0036000c01c96a720a9010e000802f096a13ec001801b0086011c20696e510aa1fbc9ea9298808f000c03a801b005602c2021d13b2222006cb728855005e12d49fc402f80464012009c00103460af40159685013a090ca398043008e004cd0c866a802f006c001803901a1005600d800300720a2c99087d10f9220748cd94a8801b000c00d87c5034d001e098804c800b000c00d803900463fec88691130c1a0132001c0070002000c002934d002e0af404e802b2d0a113c228801500524c3c0319864800f00040068003000a0af404e816b269a01242a6802b2d0a090c00381a300463be46be8f4d1e1651cc0b68f68801b00040018005269a005c15e809d0056008c02092b5002a01c2002c011000600140118007005e003402c805d079a00a494781410e7243f444b900500be45a48b79665216d017e2358467194e44f202ec0010006016402b8103001a0014014802f000e068c00d8d210642022202cc001001a000c0028029005e001c011801b002a005c8e4809911fe05ac06e84510a5e113c013840122220284897400d80060014014802f112e001c011801b261e4a3487e80ed00b200348159083037245da006c007000a000c9468897005e00a487e805901ea006c076930f00460034816908503224312006c011000205dc87e81412c221d045ea8ba3012634e45f183bd06da2ebc5cb9a372381001600280071e7d00160018005256a01c2002c0010006113c22881a3004600142b3800d081600f6000805b11b255a447f800b01ba45f2006c0032e4e3cd40019727000a4c3c22885670a5e008c00d8f3b007a3bb4b728859112211e425a981716aa3c3a002c003000a5c9c0068f351e76008c00d96e510b222441718efe801b000400d8003000a35bc6b59a3b2e4e068c9478057266a0f34bbc825d04fe0b6c79682a501d63cd4011801b001a3bd41cc8f6a801b12a42698f40800b00340028f40801b0004001844f08a2068c011805b2f022364ab492c7001635ac20080dd1f525cfc47f83cd001a0a5c02e400d8022000401181a30b0e0332002c0110006113c00d80051e923d2c006928f02823d443a080d70cea351c78b87c101bd00360028f4700463bbc7a4801b001a3c02002c00308a214bc011801b000a3d7477984b516aa58f47b28173251e3c12002c0230036017c77a80051ded017e25780510c26217c1358f6680b3008c00d902322e242f40c89078805f004400088970046114400c9421292a0a640148059002e058c0bb80fd01324c3c66180ac80170044cc684b10016009a003c007005e015e03f8000805f000c003928d0c4200ac08180610046113c017830d061e0f34018917f00ae0b6c44b802700be0cfc11d405f8022000c003928d08a215ac310802f00be44040118739079a02ec05b405f802200043108007000611442b5928d005e1ce4235802300c200ac1e680bb3312329c07b93ed016e3212018c00100560184011979d081647240338027006202ca02bc0010006001c946802f079a11442b5862100560184cc480231e8601cc02f86970d52038430f80b308da015a039c011251a4744383805680bf004400084510ad64a3403084cd01660324080846900af33f4653402f8002000c31080070056040c03081a300464cd434d869d0d3e1334017402b80024d3408189bd017100760008023080600acc474007800e017c00e400780ae001a031c0130bee5ba202fc05700064ad4003c0071e75004e00080230025015e00080070006008c27d805700b65a1446c88ff01ba581c02f930f08a214bc7a080010006026c7a1405f8002008c27d800300ae236402d88ff01ba581cb42917d004e55a202bc0071e6a015c25a82630035015e00380231dd9011e00080230d8e472201ecf0d0a7a00f2021c0010346008c15e934d013a015c4cf403d8046006c77d8f0d2f8e3d3a00ec071000f000c003801c805f187c059401d912e00a400e909280534ad40484027800255b42c1902101650096307802c803b000407a8897004600940b1801d261e5a148568fdf206242940ba90aa804b004444b802300363f7c8188133004d007644b80231fbe40c485285ab213d001e00880010006114407a801d261e) (q (ReplayFast.packedGroup 5 0x1534011801b1ffe44a4895912332e6442a007c0030046697403a801b01ea003c074815f14fd003e003800f261e4ad400080231fa6001c00297270a9a006c828904b20ae65cc82c400f81ea000c0119a5d00ea006c0b0846b009e032a006c001000e068c002844f08a2153401197270079002e0008011000e068c0028023251a161c22784510a9a000c03a805b2e4e55a400584011f520332003c03b000200142a6806d000e1cbc0324007800e01940024007800200340078005000e153403683d30ad206340fe98b9191a1bc423786a52a9e1d7c96081e0801b0004008800f000a001c2a6806d12ba108425e800d0c7a02343dc86e103fa1092006c001000a153403684490046003c25f835f0766000c39784e109ca139cc618553066e117c09e8c18800f001c2078012800f0ecc00384b5001a000c011801b002a0c14b72885534ba1fbc03c92b6802b0ecc003801b002a0bfc05283e300a21234b72401580020ecc002854d0036092400a829d0639005600383b32cca1122003c001001a00142a6802300360d941c4835702ba000401180050a9a0d943098003001a0d5cab482a5000d00361d9800d081e004c029801a802700040089607118e55a446c852101e100360008005052e0ecc2a6806d00465ddc2d0993d011a112419b800d070100160028013002a01841d94015800a003a009c02f002a004c002801b004a08ba00ac00111b205ac00980032b2a00ba009c023000a0df2003da5d002d0016000802f000600140158061003600e40118007226240040099569054a5f3c87c40138c1a01840119001221a0f8c2198097003612bca4697f0800f000400281030346015c01780610056000c0099335003600e401180152ef24a3413f9a5700fa1f2400e80071ff6088c88540078806001c556401d90a65b9400d4015800a4a34001802334ae01d40b38aad0002001408181a300ae00bc030802b00264cd4186803080270004011801b1c0a38646d0847f0621001e0009657311d00160008005261e000c017801b0072008c7eb8007209e0084b42956900ee44a415287d10f9a1834145822a800f00040118003000a4c3c7eb802f003600e40038fd3095e00541f18013013a0af400e9056802700040038db31b5e0014011802d20ae004c0ad8040805b001c00d802f0046000c002930f1fae3f4c257801507c600e400ec4330705005600080231fa6412c016956911b21834152816b0029001e0008023000600149878fd70036001c06c80010036000ca9987cf24fe068c0118deb1ff612bc9668069049e1524886816b0776084c0cc80990abe1c643a78094800f006cb188002800b) (ReplayFast.packedGroup 4 0x431a01ac00321ad00cebab80008063000c9b9402faffa0002016d569000100ae4a18000804f000c86940258006094a011c0031e4100860019036803b000c867401780064332008c011084d005600190d48027000c7f4400f80064342006c0032191002e001908680130264000400780b60002002c01100020aec025809c8007008c00584cf000601d40b380010016119c00d80ed000e003402b8103099e000c0119a5d0346114401c80130aae002400a83a300d609040028889250e4d7c13f82dd079a075c99a953716b100160088001000a001c0058467003603b4228852f002a218c252800d00c2153494781410006008cd2e9385001e137200ac00b08ce000c0119a5d000e0034947806108a214bc441938509ba44cc38f90f880270044000800b08ce006c076800d00c20014003854d251e0504001802334ba114429787e30fc2220c43b938509ba1294007cc1d2265003600584cf000e1144297800300ea008c00d816100263f4cbf884670fc6220ca8f400b800e1144005800f089e4ad42b3800d0815004e001802334ba01ba005c0070016003cc32400b8002003c0028007089e11442a680230036016cbc0956911b2029c006977b224a37e40138189039a4a3c00580ed052e09441078034801f00040038005001e4a3c94680612e4e))) (q (ReplayFast.packedGroup 3 0x466c017801326b20d4401c400b803a005442980250a6e0064011801b2dca003400780270056011400580c7007100ae00e801510a6006cb72800d0032008c01b8083022a04b40b580ef0a6e06a4267803108d603d4ac98b9d110622243f18803018607041b080388033527400d4015899e0054048801c802b0054011887f04dd005643f8011003a564c09d8147002600bc0104011899e0242007c02d054a5c9c0078037102a00f40118019010a002c41f82810c16184c0158011002a004c08b802f010e008402a80ae807b466c01b816b000e036c010803b272e004a000c2b70001000e00189c08077563c00040398006) (q (ReplayFast.packedGroup 2 0x84004801d006e05ac2f48023007222743ff92ff034d000e0038017004a4a340098009003a0084001801e801300a401240078022003c011801d095200548cd803f000e004c9ac80a5248605ac01b8009001a01241f1972904e61eaa003c00b0042007400a88530076006c00396e50019003e0058021002a) (ReplayFast.packedGroup 1 0x600340128007002e0024010930f006a4ad400d801d00020014077855501ea028a004c025000e4a3400b40038036001c00b80030066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38853 : (runProg 6 (evenMask 217) (s38853,get4 s38853 0) p38853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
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
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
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
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h34 h36 h38 h44 h68 h72 h74 h85 h94 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38853 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3472,(R (R Z7357 u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z904,Z4488,Z904,Z904⟩,⟨(R Z1817 u103 103),Z5091,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2694 u120 120),(R (R Z6550 u34 34) u98 98),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R Z294 u72 72),Z3743,Z7485,(R Z294 u72 72)⟩,⟨(R u21 Z1100 21),(R (R Z4734 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2214,(R Z5412 u120 120),Z2214,Z2214⟩,⟨Z2876,(R (R (R Z6783 u34 34) u68 68) u98 98),Z2876,Z2876⟩⟩,⟨⟨Z621,(R (R Z3986 u8 8) u72 72),(R (R (R Z7696 u34 34) u94 94) u98 98),Z621⟩,⟨(R Z1357 u74 74),(R (R Z4847 u8 8) u72 72),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2388,Z5750,Z2388,Z2388⟩,⟨(R u57 Z3111 57),Z6937,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z751,Z4172,Z751,Z751⟩,⟨Z1517,(R Z4962 u120 120),Z1517,Z1517⟩,⟨(R u121 Z2523 121),Z6093,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3281,Z7060,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3539,Z7388,(R u65 Z24 65)⟩,⟨Z932,Z4542,Z932,Z932⟩,⟨(R u101 Z1901 101),(R Z5138 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2753,(R (R Z6568 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨Z406,Z3787,(R (R Z7523 u34 34) u98 98),Z406⟩,⟨(R (R Z1146 u85 85) u94 94),(R (R Z4750 u8 8) u72 72),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z5466 u36 36),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2938 121),(R (R (R (R Z6829 u34 34) u68 68) u94 94) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z660,(R (R Z4018 u8 8) u72 72),(R (R Z7747 u34 34) u98 98),Z660⟩,⟨(R u91 Z1392 91),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2421,Z5789,Z2421,Z2421⟩,⟨Z3178,(R (R (R Z6972 u24 24) u34 34) u98 98),Z3178,Z3178⟩⟩,⟨⟨Z773,Z4242,Z773,Z773⟩,⟨(R u27 Z1571 27),(R Z4998 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2580,(R (R Z6256 u34 34) u98 98),Z2580,Z2580⟩,⟨(R Z3311 u120 120),Z7094,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3602,(R Z7435 u94 94),(R u1 Z41 1)⟩,⟨Z989,Z4616,Z989,Z989⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5177,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6696,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u10 Z481 10),Z3828,Z7560,(R u10 Z481 10)⟩,⟨Z1194,(R (R Z4786 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u101 Z2311 101),Z5596,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2955 57),(R Z6859 u68 68),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z681,(R (R Z4048 u8 8) u72 72),Z7771,Z681⟩,⟨(R u91 Z1425 91),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2444,(R Z5863 u120 120),Z2444,Z2444⟩,⟨Z3219,(R (R Z6999 u34 34) u98 98),Z3219,Z3219⟩⟩,⟨⟨Z800,Z4320,Z800,Z800⟩,⟨(R Z1628 u24 24),Z5026,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2627,Z6338,Z2627,Z2627⟩,⟨Z3353,(R (R Z7136 u34 34) u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3663,Z7460,(R Z139 u68 68)⟩,⟨(R Z1038 u68 68),Z4684,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u121 Z2109 121),(R Z5369 u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2845,(R Z6730 u68 68),Z2845,Z2845⟩⟩,⟨⟨Z565,Z3879,(R Z7662 u24 24),Z565⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4810 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2358,(R Z5670 u36 36),Z2358,Z2358⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6897,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4138,Z7810,(R Z719 u74 74)⟩,⟨Z1501,Z4924,Z1501,Z1501⟩,⟨Z2470,(R Z6022 u68 68),Z2470,Z2470⟩,⟨Z3264,Z7024,Z3264,Z3264⟩⟩,⟨⟨(R Z828 u72 72),Z4416,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1659,Z5055,Z1659,Z1659⟩,⟨Z2658,(R (R (R Z6493 u34 34) u94 94) u98 98),Z2658,Z2658⟩,⟨Z3413,Z7312,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R (R Z7361 u34 34) u98 98),(R u1 Z9 1)⟩,⟨Z913,Z4508,Z913,Z913⟩,⟨(R (R Z1867 u68 68) u98 98),Z5100,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R Z2699 u120 120),(R (R Z6556 u34 34) u98 98),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R Z298 u102 102),Z3749,(R Z7504 u24 24),(R Z298 u102 102)⟩,⟨(R u21 Z1104 21),(R (R Z4738 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z2221 u108 108),(R Z5433 u36 36),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z2885 u24 24),(R Z6792 u68 68),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z637,(R (R Z3992 u8 8) u72 72),(R (R Z7733 u34 34) u98 98),Z637⟩,⟨(R u91 Z1379 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2403,(R Z5758 u36 36),Z2403,Z2403⟩,⟨(R u121 Z3137 121),Z6942,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z755,Z4180,Z755,Z755⟩,⟨Z1521,Z4980,Z1521,Z1521⟩,⟨Z2537,Z6099,Z2537,Z2537⟩,⟨Z3285,(R Z7070 u24 24),Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3570,Z7394,(R u65 Z28 65)⟩,⟨Z936,Z4552,Z936,Z936⟩,⟨(R u37 Z1959 37),Z5146,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2768,Z6594,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z443 65),Z3810,(R (R Z7528 u34 34) u98 98),(R u65 Z443 65)⟩,⟨(R u21 Z1162 21),(R (R Z4756 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z2278 37),Z5473,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2942 121),(R (R (R Z6839 u34 34) u68 68) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z669,(R (R Z4024 u8 8) u72 72),(R (R Z7757 u34 34) u98 98),Z669⟩,⟨(R u27 Z1396 27),(R (R Z4874 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2432 u103 103),Z5805,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3192,(R Z6979 u24 24),Z3192,Z3192⟩⟩,⟨⟨Z777,Z4272,Z777,Z777⟩,⟨(R u91 Z1585 91),Z5005,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2589,Z6296,Z2589,Z2589⟩,⟨(R Z3316 u120 120),(R Z7113 u24 24),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R Z7442 u94 94),Z88⟩,⟨Z1005,Z4648,Z1005,Z1005⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z5184,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2807,(R Z6715 u68 68),Z2807,Z2807⟩⟩,⟨⟨(R u27 Z518 27),Z3840,(R (R (R Z7643 u24 24) u34 34) u98 98),(R u27 Z518 27)⟩,⟨(R Z1198 u85 85),(R (R Z4790 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2320 101),(R Z5608 u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2976 121),(R Z6876 u68 68),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z685,Z4080,Z7783,Z685⟩,⟨(R u91 Z1429 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2448 44),(R Z5871 u120 120),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3240,Z7004,Z3240,Z3240⟩⟩,⟨⟨Z806,(R Z4330 u36 36),Z806,Z806⟩,⟨Z1641,(R Z5032 u120 120),Z1641,Z1641⟩,⟨Z2641,(R (R Z6361 u34 34) u98 98),Z2641,Z2641⟩,⟨Z3372,Z7150,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3670,Z7465,(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 Z1043 21),Z4704,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5377 u36 36),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z6737 u68 68) u94 94),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u10 Z576 10),Z3883,(R Z7674 u24 24),(R u10 Z576 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4817 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2367,(R Z5702 u120 120),Z2367,Z2367⟩,⟨(R u44 Z3069 44),(R Z6920 u24 24),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4143,Z7834,(R (R Z723 u74 74) u94 94)⟩,⟨Z1505,Z4935,Z1505,Z1505⟩,⟨Z2477,(R (R Z6061 u34 34) u98 98),Z2477,Z2477⟩,⟨Z3268,Z7028,Z3268,Z3268⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4436,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5064,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2670 u36 36),(R Z6512 u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3420,(R (R (R Z7333 u24 24) u34 34) u98 98),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3510,Z7371,(R u1 Z16 1)⟩,⟨Z922,Z4524,Z922,Z922⟩,⟨(R u37 Z1879 37),(R Z5123 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2714 37),(R (R Z6560 u34 34) u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3754,(R Z7510 u24 24),(R (R Z324 u5 5) u8 8)⟩,⟨Z1114,(R (R Z4742 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u44 Z2227 44),(R Z5444 u36 36),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2930 121),(R Z6798 u68 68),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4002 u8 8) u72 72),(R (R Z7738 u34 34) u98 98),(R Z643 u5 5)⟩,⟨(R u91 Z1383 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2408,(R Z5772 u36 36),Z2408,Z2408⟩,⟨(R u121 Z3144 121),(R Z6947 u24 24),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z760,Z4186,Z760,Z760⟩,⟨Z1553,(R Z4987 u120 120),Z1553,Z1553⟩,⟨Z2552,(R (R Z6129 u34 34) u98 98),Z2552,Z2552⟩,⟨Z3294,Z7080,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R (R Z7401 u34 34) u98 98),(R u65 Z32 65)⟩,⟨(R u27 Z954 27),(R (R Z4576 u36 36) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1969 37),(R Z5155 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2777 u38 38),Z6628,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u10 Z463 10),Z3816,Z7541,(R u10 Z463 10)⟩,⟨Z1168,(R (R Z4760 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u37 Z2287 37),(R Z5505 u120 120),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2946,(R (R (R Z6844 u34 34) u68 68) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z673,(R (R (R Z4034 u8 8) u72 72) u120 120),(R (R Z7761 u34 34) u98 98),Z673⟩,⟨(R u27 Z1401 27),(R (R Z4886 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2436 44),Z5820,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3201,(R Z6986 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z783,Z4288,Z783,Z783⟩,⟨(R u91 Z1592 91),(R Z5012 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2593 u98 98),(R (R Z6311 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3323,(R Z7124 u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R (R Z7448 u34 34) u98 98),(R u1 Z92 1)⟩,⟨Z1016,(R Z4660 u120 120),Z1016,Z1016⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z5190,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2815,(R (R (R Z6721 u34 34) u68 68) u98 98),Z2815,Z2815⟩⟩,⟨⟨(R u91 Z541 91),Z3860,(R (R (R Z7648 u24 24) u34 34) u98 98),(R u91 Z541 91)⟩,⟨Z1232,(R (R Z4796 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2341,Z5636,Z2341,Z2341⟩,⟨(R u121 Z2980 121),Z6886,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4108 u120 120),Z7789,(R u10 Z689 10)⟩,⟨(R u21 Z1455 21),Z4908,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u44 Z2452 44),(R Z5955 u68 68),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3251,Z7008,Z3251,Z3251⟩⟩,⟨⟨Z815,Z4348,Z815,Z815⟩,⟨Z1651,(R Z5038 u120 120),Z1651,Z1651⟩,⟨Z2646,Z6396,Z2646,Z2646⟩,⟨Z3378,(R Z7296 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3692,Z7475,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1055 21),(R Z4715 u120 120),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z5381 u36 36),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨Z2861,(R Z6743 u68 68),Z2861,Z2861⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z3974 u8 8) u72 72),(R Z7680 u24 24),(R u44 Z585 44)⟩,⟨Z1307,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1307,Z1307⟩,⟨(R Z2376 u102 102),(R (R Z5713 u36 36) u120 120),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3096,Z6924,Z3096,Z3096⟩⟩,⟨⟨Z727,(R Z4150 u36 36),Z7846,Z727⟩,⟨Z1509,Z4949,Z1509,Z1509⟩,⟨(R Z2484 u108 108),Z6070,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3272,Z7034,Z3272,Z3272⟩⟩,⟨⟨(R Z878 u85 85),(R Z4456 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1787 u36 36),Z5075,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2677,(R (R Z6538 u34 34) u98 98),Z2677,Z2677⟩,⟨Z3445,(R Z7338 u24 24),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,Z7375,(R u65 Z20 65)⟩,⟨Z928,Z4532,Z928,Z928⟩,⟨(R u37 Z1885 37),Z5129,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2734 101),(R (R Z6564 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3776,(R Z7518 u94 94),(R (R Z348 u72 72) u103 103)⟩,⟨Z1137,(R (R Z4746 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u44 Z2235 44),(R Z5454 u36 36),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2934 121),(R Z6804 u68 68),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z651,(R (R Z4008 u8 8) u72 72),(R (R Z7743 u34 34) u98 98),Z651⟩,⟨(R u91 Z1388 91),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2414,(R (R Z5779 u36 36) u120 120),Z2414,Z2414⟩,⟨Z3158,Z6951,Z3158,Z3158⟩⟩,⟨⟨Z768,Z4210,Z768,Z768⟩,⟨(R u27 Z1560 27),Z4991,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2568,Z6166,Z2568,Z2568⟩,⟨Z3302,Z7087,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R Z7425 u24 24),(R u1 Z36 1)⟩,⟨(R u91 Z977 91),Z4595,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1973 37),Z5163,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2788,Z6673,Z2788,Z2788⟩⟩,⟨⟨(R u10 Z472 10),Z3823,Z7555,(R u10 Z472 10)⟩,⟨Z1182,(R (R Z4766 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2299,Z5580,Z2299,Z2299⟩,⟨(R u57 Z2950 57),(R Z6848 u68 68),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 Z677 10),(R (R Z4040 u8 8) u72 72),(R (R Z7765 u34 34) u98 98),(R u10 Z677 10)⟩,⟨(R u91 Z1421 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2440 44),(R Z5853 u120 120),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R Z3208 u94 94),(R (R Z6995 u34 34) u98 98),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z790,Z4304,Z790,Z790⟩,⟨Z1603,(R Z5020 u36 36),Z1603,Z1603⟩,⟨Z2619,Z6332,Z2619,Z2619⟩,⟨Z3339,(R (R Z7132 u34 34) u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3647,(R (R Z7452 u34 34) u98 98),(R u65 Z126 65)⟩,⟨Z1028,Z4671,Z1028,Z1028⟩,⟨(R u121 Z2096 121),Z5261,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2827,(R Z6726 u68 68),Z2827,Z2827⟩⟩,⟨⟨(R u91 Z554 91),Z3866,(R Z7652 u24 24),(R u91 Z554 91)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4801 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2353 u38 38),(R Z5659 u120 120),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6892,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z701,Z4122,Z7805,Z701⟩,⟨(R (R Z1494 u85 85) u94 94),Z4912,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2463,(R Z5994 u68 68),Z2463,Z2463⟩,⟨Z3259,Z7014,Z3259,Z3259⟩⟩,⟨⟨(R Z824 u72 72),Z4368,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1655 u94 94),Z5048,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2651,(R (R (R Z6456 u24 24) u34 34) u98 98),Z2651,Z2651⟩,⟨Z3385,Z7302,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3727,Z7480,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4724,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u44 Z2175 44),(R Z5404 u120 120),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2867,(R Z6774 u68 68),Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),(R (R Z3979 u8 8) u72 72),(R (R (R Z7692 u34 34) u94 94) u98 98),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨Z1348,(R (R Z4838 u8 8) u72 72),Z1348,Z1348⟩,⟨(R Z2381 u102 102),(R Z5734 u120 120),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3102 u108 108),Z6929,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z733,Z4158,Z733,Z733⟩,⟨Z1513,(R Z4956 u36 36),Z1513,Z1513⟩,⟨(R u57 Z2490 57),Z6086,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3276,(R Z7056 u24 24),Z3276,Z3276⟩⟩,⟨⟨Z894,Z4472,Z894,Z894⟩,⟨Z1801,(R Z5084 u120 120),Z1801,Z1801⟩,⟨Z2687,(R (R Z6546 u34 34) u98 98),Z2687,Z2687⟩,⟨Z3463,(R Z7350 u94 94),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3475,(R (R Z7358 u34 34) u98 98),(R u1 Z5 1)⟩,⟨Z906,Z4496,Z906,Z906⟩,⟨Z1850,(R Z5092 u36 36),Z1850,Z1850⟩,⟨(R Z2695 u120 120),(R (R Z6551 u34 34) u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3745,Z7486,(R (R Z295 u72 72) u102 102)⟩,⟨(R u21 Z1101 21),(R (R Z4735 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2217 u108 108),(R Z5414 u120 120),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2880,(R Z6785 u68 68),Z2880,Z2880⟩⟩,⟨⟨Z622,(R (R Z3988 u8 8) u72 72),(R Z7699 u94 94),Z622⟩,⟨(R (R Z1358 u74 74) u94 94),(R (R (R Z4849 u8 8) u36 36) u72 72),(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨Z2389,(R Z5753 u36 36),Z2389,Z2389⟩,⟨(R u57 Z3112 57),Z6938,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z752,(R Z4174 u120 120),Z752,Z752⟩,⟨Z1518,Z4963,Z1518,Z1518⟩,⟨(R u121 Z2525 121),Z6095,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3282,Z7063,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3564,Z7389,(R u65 Z25 65)⟩,⟨Z933,Z4544,Z933,Z933⟩,⟨(R u101 Z1902 101),Z5139,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2757,Z6570,Z2757,Z2757⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3792,(R (R Z7525 u34 34) u98 98),(R u10 (R u1 Z408 1) 10)⟩,⟨(R Z1147 u94 94),(R (R Z4752 u8 8) u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z5468 u36 36),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2939 121),(R (R Z6830 u68 68) u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z665,(R (R Z4020 u8 8) u72 72),(R (R Z7754 u34 34) u98 98),Z665⟩,⟨(R u91 Z1393 91),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2427,Z5793,Z2427,Z2427⟩,⟨Z3180,(R Z6973 u24 24),Z3180,Z3180⟩⟩,⟨⟨Z774,Z4246,Z774,Z774⟩,⟨(R u27 Z1572 27),Z5001,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2582,Z6258,Z2582,Z2582⟩,⟨(R Z3312 u120 120),(R (R (R Z7108 u24 24) u34 34) u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3603,(R Z7438 u94 94),(R u10 (R u1 Z43 1) 10)⟩,⟨Z992,Z4620,Z992,Z992⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z5179 u120 120),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R Z2804 u102 102),Z6702,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u10 Z482 10),Z3829,Z7564,(R u10 Z482 10)⟩,⟨(R Z1195 u85 85),(R (R Z4787 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2313 101),Z5599,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2973 121),(R Z6860 u68 68),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z682 10),Z4052,Z7772,(R u10 Z682 10)⟩,⟨(R u91 Z1426 91),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2445,(R Z5865 u120 120),Z2445,Z2445⟩,⟨Z3233,(R (R Z7000 u34 34) u98 98),Z3233,Z3233⟩⟩,⟨⟨(R Z801 u8 8),Z4323,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1629,Z5027,Z1629,Z1629⟩,⟨Z2630,Z6340,Z2630,Z2630⟩,⟨Z3355,Z7140,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z149,Z3665,Z7462,Z149⟩,⟨(R Z1039 u68 68),Z4688,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z2112,(R Z5373 u36 36),Z2112,Z2112⟩,⟨Z2850,(R Z6732 u68 68),Z2850,Z2850⟩⟩,⟨⟨(R u10 Z566 10),Z3880,(R Z7663 u24 24),(R u10 Z566 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4811 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2359,(R Z5689 u120 120),Z2359,Z2359⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6898,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4139,Z7811,(R (R Z720 u74 74) u94 94)⟩,⟨Z1502,Z4926,Z1502,Z1502⟩,⟨Z2471,(R Z6024 u68 68),Z2471,Z2471⟩,⟨Z3265,Z7025,Z3265,Z3265⟩⟩,⟨⟨(R Z829 u72 72),Z4420,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5056,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2660,(R (R (R Z6494 u34 34) u94 94) u98 98),Z2660,Z2660⟩,⟨Z3415,Z7315,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3495,Z7362,(R u1 Z10 1)⟩,⟨Z916,Z4512,Z916,Z916⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z5115,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2700,(R (R Z6557 u34 34) u98 98),Z2700,Z2700⟩⟩,⟨⟨Z300,Z3750,(R Z7506 u24 24),Z300⟩,⟨(R u21 Z1105 21),(R (R Z4739 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2222,Z5434,Z2222,Z2222⟩,⟨(R u57 Z2915 57),(R (R Z6794 u24 24) u68 68),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z3996 u8 8) u72 72),(R (R Z7735 u34 34) u98 98),(R Z639 u5 5)⟩,⟨(R u91 Z1380 91),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2404,(R Z5767 u36 36),Z2404,Z2404⟩,⟨(R u121 Z3138 121),Z6943,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z757,Z4182,Z757,Z757⟩,⟨Z1524,(R Z4981 u36 36),Z1524,Z1524⟩,⟨Z2541,Z6100,Z2541,Z2541⟩,⟨Z3288,(R Z7071 u94 94),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3572,Z7395,(R u65 Z29 65)⟩,⟨(R u27 Z941 27),(R Z4564 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1960 37),(R Z5148 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2771,Z6596,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z450 65),Z3811,(R (R Z7529 u34 34) u98 98),(R u65 Z450 65)⟩,⟨(R u21 Z1163 21),(R (R Z4757 u8 8) u72 72),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z2281 37),Z5478,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2943 121),(R (R (R Z6840 u34 34) u68 68) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z670,(R (R Z4028 u8 8) u72 72),(R (R Z7758 u34 34) u98 98),Z670⟩,⟨(R u27 Z1398 27),(R (R (R Z4879 u8 8) u72 72) u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2433 u103 103),(R Z5812 u120 120),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3195,(R Z6980 u24 24),Z3195,Z3195⟩⟩,⟨⟨Z778,(R Z4274 u36 36),Z778,Z778⟩,⟨(R u91 Z1586 91),Z5006,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2590 u98 98),(R Z6308 u94 94),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3317,(R Z7114 u24 24),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R (R Z7444 u34 34) u98 98),(R u1 Z89 1)⟩,⟨Z1009,Z4652,Z1009,Z1009⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R Z5187 u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨Z2808,(R Z6716 u68 68),Z2808,Z2808⟩⟩,⟨⟨(R u27 Z522 27),Z3854,(R (R (R Z7644 u24 24) u34 34) u98 98),(R u27 Z522 27)⟩,⟨(R Z1200 u85 85),(R (R Z4792 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2322 101),(R Z5610 u36 36),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2977 121),(R Z6881 u68 68),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z686,Z4088,Z7785,Z686⟩,⟨(R u91 Z1430 91),Z4904,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2449,(R (R Z5915 u34 34) u98 98),Z2449,Z2449⟩,⟨Z3245,Z7005,Z3245,Z3245⟩⟩,⟨⟨Z807,(R Z4332 u36 36),Z807,Z807⟩,⟨Z1642,Z5033,Z1642,Z1642⟩,⟨Z2642,(R (R Z6362 u34 34) u98 98),Z2642,Z2642⟩,⟨Z3373,Z7165,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3689,Z7466,(R Z165 u36 36)⟩,⟨(R u21 Z1044 21),Z4708,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z5378 u36 36) u120 120),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R (R Z6738 u34 34) u68 68) u98 98),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z3884,(R Z7675 u24 24),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2368,(R Z5703 u120 120),Z2368,Z2368⟩,⟨Z3074,(R Z6921 u94 94),Z3074,Z3074⟩⟩,⟨⟨Z724,Z4144,Z7835,Z724⟩,⟨Z1506,Z4946,Z1506,Z1506⟩,⟨Z2481,(R (R Z6062 u34 34) u98 98),Z2481,Z2481⟩,⟨Z3269,Z7029,Z3269,Z3269⟩⟩,⟨⟨(R u65 Z859 65),Z4444,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5065,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2673 u36 36),(R (R Z6534 u34 34) u98 98),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3425,(R Z7334 u24 24),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3512,Z7372,(R u1 Z17 1)⟩,⟨Z924,Z4526,Z924,Z924⟩,⟨(R u37 Z1880 37),Z5125,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6561 u34 34) u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z326 u5 5),Z3756,(R (R (R Z7512 u34 34) u94 94) u98 98),(R Z326 u5 5)⟩,⟨Z1115,(R (R Z4743 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u44 Z2229 44),Z5447,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2931 121),(R Z6800 u68 68),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4003 u8 8) u72 72),(R (R Z7739 u34 34) u98 98),(R Z644 u5 5)⟩,⟨(R u91 Z1384 91),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2409,(R Z5774 u36 36),Z2409,Z2409⟩,⟨(R u121 Z3149 121),(R Z6948 u94 94),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z761,Z4187,Z761,Z761⟩,⟨(R u27 Z1554 27),Z4988,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2554,(R (R Z6130 u34 34) u98 98),Z2554,Z2554⟩,⟨Z3296,(R Z7083 u24 24),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3579,Z7402,(R u65 Z33 65)⟩,⟨(R u91 Z967 91),(R Z4578 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1970 37),Z5159,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2778 u38 38),Z6658,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u10 Z466 10),Z3817,Z7543,(R u10 Z466 10)⟩,⟨(R Z1173 u24 24),(R (R Z4762 u8 8) u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u37 Z2290 37),Z5525,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2947 57),(R (R (R Z6845 u34 34) u68 68) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z674,(R (R (R Z4035 u8 8) u72 72) u120 120),(R (R Z7762 u34 34) u98 98),Z674⟩,⟨(R u27 Z1402 27),(R (R Z4887 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2437,(R Z5834 u120 120),Z2437,Z2437⟩,⟨Z3205,(R Z6988 u94 94),Z3205,Z3205⟩⟩,⟨⟨Z784,Z4292,Z784,Z784⟩,⟨(R u91 Z1596 91),(R Z5014 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2594,(R (R Z6312 u34 34) u98 98),Z2594,Z2594⟩,⟨Z3325,(R (R Z7128 u34 34) u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,(R (R Z7449 u34 34) u98 98),(R u1 Z101 1)⟩,⟨Z1019,Z4662,Z1019,Z1019⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z5192,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨Z2817,(R Z6722 u68 68),Z2817,Z2817⟩⟩,⟨⟨(R u91 Z544 91),Z3861,(R (R (R Z7649 u24 24) u34 34) u98 98),(R u91 Z544 91)⟩,⟨Z1238,(R (R Z4797 u8 8) u72 72),Z1238,Z1238⟩,⟨Z2348,Z5641,Z2348,Z2348⟩,⟨(R u121 Z2981 121),(R Z6889 u24 24),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4112,Z7790,(R u10 Z690 10)⟩,⟨(R u21 Z1456 21),Z4909,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u44 Z2453 44),(R (R Z5986 u68 68) u94 94),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3252,Z7010,Z3252,Z3252⟩⟩,⟨⟨Z816,(R Z4356 u120 120),Z816,Z816⟩,⟨Z1652,Z5039,Z1652,Z1652⟩,⟨Z2647,(R (R (R Z6453 u24 24) u34 34) u98 98),Z2647,Z2647⟩,⟨Z3380,(R (R Z7297 u34 34) u98 98),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3694,Z7477,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1060 21),(R Z4716 u120 120),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z5386 u120 120),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z2862,(R (R (R Z6769 u34 34) u68 68) u98 98),Z2862,Z2862⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R (R Z3975 u8 8) u72 72),(R (R (R Z7688 u34 34) u94 94) u98 98),(R (R Z612 u68 68) u74 74)⟩,⟨(R u10 Z1319 10),(R (R Z4831 u8 8) u72 72),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R Z2377 u102 102),(R Z5721 u120 120),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R Z3099 u108 108),Z6926,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z728,Z4154,Z7850,Z728⟩,⟨Z1510,Z4953,Z1510,Z1510⟩,⟨Z2485,Z6072,Z2485,Z2485⟩,⟨Z3273,Z7035,Z3273,Z3273⟩⟩,⟨⟨Z883,Z4460,Z883,Z883⟩,⟨(R Z1788 u36 36),(R Z5078 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2681,(R (R Z6539 u34 34) u98 98),Z2681,Z2681⟩,⟨Z3446,(R Z7339 u24 24),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,Z7376,(R u65 Z21 65)⟩,⟨Z929,Z4536,Z929,Z929⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5131,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2738 101),(R (R Z6565 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3780,(R Z7519 u94 94),(R (R Z349 u72 72) u103 103)⟩,⟨Z1140,(R (R (R Z4747 u8 8) u72 72) u120 120),Z1140,Z1140⟩,⟨(R u44 Z2236 44),Z5462,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2935 121),(R (R (R (R Z6819 u24 24) u34 34) u68 68) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z654,(R (R (R Z4010 u8 8) u36 36) u72 72),(R (R Z7744 u34 34) u98 98),Z654⟩,⟨(R u91 Z1389 91),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2415,(R Z5780 u36 36),Z2415,Z2415⟩,⟨Z3172,Z6953,Z3172,Z3172⟩⟩,⟨⟨Z770,(R Z4214 u36 36),Z770,Z770⟩,⟨(R u27 Z1564 27),(R Z4992 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2571,(R (R Z6253 u34 34) u98 98),Z2571,Z2571⟩,⟨Z3303,Z7090,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3598,(R Z7426 u24 24),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u91 Z979 91),Z4596,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1974 37),(R Z5174 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2797,Z6675,Z2797,Z2797⟩⟩,⟨⟨(R u10 Z475 10),Z3824,Z7556,(R u10 Z475 10)⟩,⟨Z1183,(R (R Z4767 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u101 Z2304 101),Z5587,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2951 57),(R Z6851 u68 68),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z678 10),(R (R Z4042 u8 8) u72 72),(R (R Z7766 u34 34) u98 98),(R u10 Z678 10)⟩,⟨(R u91 Z1422 91),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2441 44),Z5854,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3209 u94 94),(R (R Z6996 u34 34) u98 98),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z796,Z4308,Z796,Z796⟩,⟨Z1606,Z5021,Z1606,Z1606⟩,⟨Z2621,Z6333,Z2621,Z2621⟩,⟨Z3341,(R (R Z7133 u34 34) u98 98),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,Z7456,(R u65 Z127 65)⟩,⟨Z1030,Z4672,Z1030,Z1030⟩,⟨(R u121 Z2100 121),(R Z5317 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2829,(R Z6727 u68 68),Z2829,Z2829⟩⟩,⟨⟨(R u91 Z555 91),Z3868,(R Z7655 u24 24),(R u91 Z555 91)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4802 u8 8) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2354 u38 38),Z5661,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6893,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z706,Z4126,Z7807,Z706⟩,⟨(R (R Z1495 u85 85) u94 94),Z4913,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2464,(R Z6006 u68 68),Z2464,Z2464⟩,⟨Z3260,Z7015,Z3260,Z3260⟩⟩,⟨⟨(R Z825 u72 72),Z4376,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1656 u94 94),(R Z5051 u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2652,(R Z6469 u24 24),Z2652,Z2652⟩,⟨Z3386,Z7304,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3729,Z7482,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4728,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2188,Z5405,Z2188,Z2188⟩,⟨Z2870,(R Z6775 u68 68),Z2870,Z2870⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R Z3980 u8 8) u72 72),(R (R (R Z7693 u34 34) u94 94) u98 98),(R (R Z616 u68 68) u108 108)⟩,⟨(R (R Z1354 u74 74) u94 94),(R (R (R Z4839 u8 8) u36 36) u72 72),(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨Z2382,Z5736,Z2382,Z2382⟩,⟨(R Z3103 u108 108),Z6930,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z735,Z4160,Z735,Z735⟩,⟨Z1514,Z4957,Z1514,Z1514⟩,⟨(R u57 Z2499 57),Z6088,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3277,(R Z7057 u94 94),Z3277,Z3277⟩⟩,⟨⟨Z896,(R Z4474 u36 36),Z896,Z896⟩,⟨(R Z1812 u103 103),Z5085,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2688,(R (R Z6547 u34 34) u98 98),Z2688,Z2688⟩,⟨Z3465,(R (R Z7353 u34 34) u98 98),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3488,(R (R Z7359 u34 34) u98 98),(R u1 Z6 1)⟩,⟨Z908,(R Z4500 u120 120),Z908,Z908⟩,⟨(R (R Z1865 u98 98) u108 108),Z5095,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R Z2696 u120 120),(R (R Z6552 u34 34) u98 98),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3746,Z7487,(R (R Z296 u72 72) u102 102)⟩,⟨(R u21 Z1102 21),(R (R Z4736 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2219 u108 108),Z5431,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2881 u24 24),(R Z6788 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z628,(R (R Z3990 u8 8) u72 72),(R Z7701 u94 94),Z628⟩,⟨(R u27 Z1377 27),(R (R Z4850 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2392,(R Z5754 u36 36),Z2392,Z2392⟩,⟨(R u121 Z3132 121),Z6940,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z753,(R Z4176 u120 120),Z753,Z753⟩,⟨Z1519,Z4964,Z1519,Z1519⟩,⟨(R u121 Z2529 121),Z6096,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3283,Z7064,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3566,Z7390,(R u65 Z26 65)⟩,⟨Z934,Z4546,Z934,Z934⟩,⟨(R u101 Z1903 101),Z5141,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2764,Z6590,Z2764,Z2764⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3794,(R (R Z7526 u34 34) u98 98),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1148,(R (R Z4753 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z5469 u36 36) u120 120),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2940 121),(R (R Z6833 u68 68) u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z666,(R (R Z4022 u8 8) u72 72),(R (R Z7755 u34 34) u98 98),Z666⟩,⟨Z1394,(R (R Z4869 u8 8) u72 72),Z1394,Z1394⟩,⟨(R Z2429 u103 103),(R Z5798 u120 120),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3186,(R Z6976 u24 24),Z3186,Z3186⟩⟩,⟨⟨Z775,Z4250,Z775,Z775⟩,⟨(R u91 Z1580 91),(R Z5002 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2585,Z6286,Z2585,Z2585⟩,⟨(R Z3314 u120 120),(R Z7109 u24 24),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3604,(R Z7439 u94 94),(R u65 Z67 65)⟩,⟨Z999,(R Z4634 u120 120),Z999,Z999⟩,⟨(R (R Z2035 u8 8) u38 38),Z5180,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6704,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u10 Z484 10),Z3830,Z7565,(R u10 Z484 10)⟩,⟨(R Z1196 u85 85),(R (R Z4788 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2316 101),Z5601,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2974 121),(R Z6861 u68 68),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z683 10),Z4060,Z7773,(R u10 Z683 10)⟩,⟨(R u91 Z1427 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2446 44),(R Z5869 u120 120),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3234,Z7001,Z3234,Z3234⟩⟩,⟨⟨(R Z803 u8 8),Z4324,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1631 u24 24),Z5028,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2632,Z6344,Z2632,Z2632⟩,⟨Z3357,Z7146,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3666,Z7463,(R Z162 u8 8)⟩,⟨(R Z1040 u68 68),(R Z4696 u120 120),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2117,(R Z5375 u36 36),Z2117,Z2117⟩,⟨(R (R Z2853 u103 103) u120 120),(R Z6733 u68 68),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u10 Z567 10),Z3881,(R Z7665 u24 24),(R u10 Z567 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4812 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2361,Z5691,Z2361,Z2361⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6900,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z721 u94 94),Z4140,Z7815,(R Z721 u94 94)⟩,⟨Z1503,Z4930,Z1503,Z1503⟩,⟨Z2475,Z6044,Z2475,Z2475⟩,⟨Z3266,Z7026,Z3266,Z3266⟩⟩,⟨⟨Z830,Z4424,Z830,Z830⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5060,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2662,(R (R (R Z6495 u34 34) u94 94) u98 98),Z2662,Z2662⟩,⟨Z3417,Z7318,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3496,Z7365,(R u1 Z11 1)⟩,⟨Z920,(R Z4516 u36 36),Z920,Z920⟩,⟨(R (R Z1869 u68 68) u108 108),Z5116,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u37 Z2703 37),(R (R Z6558 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3752,(R Z7507 u24 24),(R (R Z322 u5 5) u8 8)⟩,⟨Z1112,(R (R Z4740 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u44 Z2224 44),Z5441,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2923 57),(R (R Z6795 u68 68) u94 94),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z3998 u8 8) u72 72),(R (R Z7736 u34 34) u98 98),(R Z640 u5 5)⟩,⟨(R u91 Z1381 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2406,(R (R Z5770 u36 36) u120 120),Z2406,Z2406⟩,⟨(R u121 Z3142 121),Z6944,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z758,Z4183,Z758,Z758⟩,⟨Z1525,Z4982,Z1525,Z1525⟩,⟨Z2542,Z6112,Z2542,Z2542⟩,⟨Z3291,(R (R Z7072 u34 34) u98 98),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3574,Z7396,(R u65 Z30 65)⟩,⟨(R u27 Z945 27),(R Z4570 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1961 37),(R (R Z5153 u36 36) u120 120),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2774 u38 38),Z6600,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z455 u74 74),Z3813,(R (R Z7530 u34 34) u98 98),(R Z455 u74 74)⟩,⟨(R u21 Z1164 21),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2284 37),Z5485,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2944 121),(R (R (R Z6842 u34 34) u68 68) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z671,(R (R Z4030 u8 8) u72 72),(R (R Z7759 u34 34) u98 98),Z671⟩,⟨(R u27 Z1399 27),(R (R Z4883 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2434 u103 103),(R Z5813 u120 120),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3196,(R (R (R Z6982 u34 34) u94 94) u98 98),Z3196,Z3196⟩⟩,⟨⟨Z780,(R Z4276 u36 36),Z780,Z780⟩,⟨(R u91 Z1590 91),(R Z5008 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2591 u98 98),(R (R Z6309 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3319,(R (R (R Z7118 u34 34) u94 94) u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R (R Z7445 u34 34) u98 98),(R u1 Z90 1)⟩,⟨(R Z1011 u24 24),(R Z4658 u120 120),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R Z5188 u120 120),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2811,(R (R Z6719 u24 24) u68 68),Z2811,Z2811⟩⟩,⟨⟨(R u27 Z531 27),Z3858,(R (R (R Z7646 u24 24) u34 34) u98 98),(R u27 Z531 27)⟩,⟨Z1228,(R (R Z4793 u8 8) u72 72),Z1228,Z1228⟩,⟨Z2325,(R Z5615 u36 36),Z2325,Z2325⟩,⟨(R u121 Z2978 121),(R Z6882 u68 68),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z687,Z4092,Z7786,Z687⟩,⟨Z1446,Z4906,Z1446,Z1446⟩,⟨Z2450,(R Z5953 u68 68),Z2450,Z2450⟩,⟨Z3246,Z7006,Z3246,Z3246⟩⟩,⟨⟨Z810,Z4343,Z810,Z810⟩,⟨Z1649,Z5034,Z1649,Z1649⟩,⟨Z2644,(R (R Z6363 u34 34) u98 98),Z2644,Z2644⟩,⟨Z3375,Z7166,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3690,Z7467,(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 Z1047 21),(R Z4710 u120 120),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z5379 u36 36),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R Z2858 u103 103),(R Z6739 u68 68),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z3888,(R Z7676 u24 24),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4826 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2371,(R Z5704 u120 120),Z2371,Z2371⟩,⟨Z3089,(R (R Z6922 u34 34) u98 98),Z3089,Z3089⟩⟩,⟨⟨Z725,Z4146,Z7836,Z725⟩,⟨Z1507,Z4947,Z1507,Z1507⟩,⟨(R Z2482 u108 108),(R (R Z6063 u34 34) u98 98),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3270,Z7032,Z3270,Z3270⟩⟩,⟨⟨(R u65 Z866 65),Z4448,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1765,Z5066,Z1765,Z1765⟩,⟨Z2675,(R (R Z6536 u34 34) u98 98),Z2675,Z2675⟩,⟨Z3441,(R Z7335 u24 24),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3517,Z7373,(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z4527,Z925,Z925⟩,⟨(R u37 Z1882 37),Z5127,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2729 101),(R (R Z6562 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z343,Z3757,(R Z7513 u94 94),Z343⟩,⟨Z1133,(R (R Z4744 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u44 Z2230 44),(R Z5450 u120 120),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2932 121),(R Z6801 u68 68),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z647,(R (R Z4004 u8 8) u72 72),(R (R Z7740 u34 34) u98 98),Z647⟩,⟨(R u91 Z1385 91),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2411,(R (R Z5775 u36 36) u120 120),Z2411,Z2411⟩,⟨(R u121 Z3150 121),(R (R Z6949 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z764,Z4188,Z764,Z764⟩,⟨(R u27 Z1558 27),Z4989,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2559,(R (R Z6131 u34 34) u98 98),Z2559,Z2559⟩,⟨Z3297,(R Z7084 u94 94),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z7403,(R u65 Z34 65)⟩,⟨(R u91 Z971 91),(R Z4580 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1971 37),(R Z5161 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2784,Z6664,Z2784,Z2784⟩⟩,⟨⟨(R u10 Z469 10),Z3820,Z7552,(R u10 Z469 10)⟩,⟨Z1180,(R (R (R Z4764 u8 8) u72 72) u120 120),Z1180,Z1180⟩,⟨(R u37 Z2291 37),Z5537,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2948 57),(R (R (R Z6846 u34 34) u68 68) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z675,(R (R (R Z4036 u8 8) u72 72) u120 120),(R (R Z7763 u34 34) u98 98),Z675⟩,⟨(R u27 Z1403 27),(R (R Z4888 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2438,(R Z5848 u120 120),Z2438,Z2438⟩,⟨(R Z3206 u94 94),(R (R Z6992 u34 34) u98 98),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z787,Z4296,Z787,Z787⟩,⟨(R u91 Z1597 91),(R (R Z5017 u36 36) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2600,Z6316,Z2600,Z2600⟩,⟨Z3326,(R (R Z7129 u34 34) u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3644,(R (R Z7450 u34 34) u98 98),(R u1 Z103 1)⟩,⟨Z1022,Z4664,Z1022,Z1022⟩,⟨(R u57 Z2083 57),Z5209,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2819,(R Z6723 u68 68),Z2819,Z2819⟩⟩,⟨⟨(R u91 Z546 91),Z3862,(R (R (R Z7650 u24 24) u34 34) u98 98),(R u91 Z546 91)⟩,⟨(R Z1249 u120 120),(R (R Z4798 u8 8) u72 72),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2350 u38 38),(R Z5649 u120 120),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2982 121),(R Z6890 u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z691,Z4116,Z7793,Z691⟩,⟨Z1470,Z4910,Z1470,Z1470⟩,⟨(R u44 Z2454 44),(R (R (R Z5990 u34 34) u68 68) u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3257,Z7011,Z3257,Z3257⟩⟩,⟨⟨Z819,Z4360,Z819,Z819⟩,⟨(R Z1653 u94 94),Z5041,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2648,(R (R (R Z6454 u24 24) u34 34) u98 98),Z2648,Z2648⟩,⟨Z3382,Z7299,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z247,Z3696,Z7478,Z247⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4719 u120 120),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2170,(R Z5399 u120 120),Z2170,Z2170⟩,⟨Z2864,(R Z6770 u68 68),Z2864,Z2864⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),(R (R Z3976 u8 8) u72 72),(R (R (R Z7689 u34 34) u94 94) u98 98),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨(R u10 Z1324 10),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2379 u102 102),Z5723,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3100,Z6927,Z3100,Z3100⟩⟩,⟨⟨Z731,Z4155,Z7851,Z731⟩,⟨Z1511,Z4954,Z1511,Z1511⟩,⟨(R Z2486 u108 108),Z6080,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3274,Z7053,Z3274,Z3274⟩⟩,⟨⟨Z884,Z4464,Z884,Z884⟩,⟨Z1791,Z5082,Z1791,Z1791⟩,⟨Z2682,(R (R Z6540 u34 34) u98 98),Z2682,Z2682⟩,⟨Z3447,(R (R (R Z7343 u34 34) u94 94) u98 98),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,Z7383,(R u65 Z22 65)⟩,⟨Z930,(R Z4538 u120 120),Z930,Z930⟩,⟨(R u101 Z1898 101),Z5135,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2740 101),(R (R Z6566 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3784,(R Z7520 u94 94),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1142 u85 85) u94 94),(R (R Z4748 u8 8) u72 72),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u44 Z2239 44),(R Z5464 u36 36),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2936 121),(R (R Z6823 u24 24) u68 68),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z656,(R (R (R Z4012 u8 8) u36 36) u72 72),(R (R Z7745 u34 34) u98 98),Z656⟩,⟨(R u91 Z1390 91),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2418,(R (R Z5783 u36 36) u120 120),Z2418,Z2418⟩,⟨Z3173,Z6954,Z3173,Z3173⟩⟩,⟨⟨Z771,Z4220,Z771,Z771⟩,⟨(R u27 Z1565 27),Z4993,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2574,(R (R Z6254 u34 34) u98 98),Z2574,Z2574⟩,⟨Z3306,Z7092,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3599,(R Z7429 u24 24),(R u1 Z38 1)⟩,⟨(R u91 Z980 91),(R Z4608 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2011,Z5175,Z2011,Z2011⟩,⟨(R (R Z2800 u102 102) u120 120),Z6680,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u10 Z478 10),Z3825,Z7558,(R u10 Z478 10)⟩,⟨Z1184,(R (R Z4768 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u101 Z2307 101),(R Z5588 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2952 57),(R Z6857 u68 68),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z679,(R (R Z4044 u8 8) u72 72),(R (R Z7767 u34 34) u98 98),Z679⟩,⟨(R u91 Z1423 91),(R (R Z4895 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2442 44),(R Z5857 u120 120),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3210 u94 94),(R (R Z6997 u34 34) u98 98),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z798 u8 8),Z4312,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1622,Z5022,Z1622,Z1622⟩,⟨Z2623,Z6335,Z2623,Z2623⟩,⟨Z3351,(R (R Z7134 u34 34) u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,Z7457,(R u65 Z129 65)⟩,⟨Z1033,Z4676,Z1033,Z1033⟩,⟨(R u121 Z2102 121),(R Z5348 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2830,(R Z6728 u68 68),Z2830,Z2830⟩⟩,⟨⟨(R u91 Z557 91),Z3873,(R Z7656 u24 24),(R u91 Z557 91)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R (R Z4803 u8 8) u36 36) u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2355 u38 38),(R Z5663 u36 36),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6895,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z712,Z4128,Z7808,Z712⟩,⟨(R Z1496 u94 94),Z4914,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2465,(R Z6012 u68 68),Z2465,Z2465⟩,⟨Z3262,Z7022,Z3262,Z3262⟩⟩,⟨⟨Z826,(R Z4408 u120 120),Z826,Z826⟩,⟨Z1657,(R Z5052 u120 120),Z1657,Z1657⟩,⟨Z2654,(R Z6471 u24 24),Z2654,Z2654⟩,⟨Z3390,(R Z7308 u24 24),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3739,Z7483,(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4732,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2207,(R Z5408 u120 120),Z2207,Z2207⟩,⟨Z2871,(R Z6776 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),(R (R Z3982 u8 8) u72 72),(R (R (R Z7694 u34 34) u94 94) u98 98),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,⟨(R Z1355 u94 94),(R (R Z4842 u8 8) u72 72),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2383,(R Z5747 u120 120),Z2383,Z2383⟩,⟨Z3105,(R Z6935 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z739,Z4164,Z739,Z739⟩,⟨Z1515,Z4958,Z1515,Z1515⟩,⟨(R u121 Z2516 121),Z6090,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3278,(R (R Z7058 u34 34) u98 98),Z3278,Z3278⟩⟩,⟨⟨Z898,(R Z4476 u36 36),Z898,Z898⟩,⟨(R Z1813 u103 103),Z5089,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2689,(R (R Z6548 u34 34) u98 98),Z2689,Z2689⟩,⟨Z3469,(R (R Z7354 u34 34) u98 98),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R (R Z7360 u34 34) u98 98),(R u1 Z7 1)⟩,⟨Z910,Z4504,Z910,Z910⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R Z5098 u120 120),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨(R Z2698 u120 120),(R (R Z6554 u34 34) u98 98),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3747,(R (R (R Z7502 u24 24) u34 34) u98 98),(R (R Z297 u72 72) u102 102)⟩,⟨(R u21 Z1103 21),(R (R Z4737 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z2220 u108 108),Z5432,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z2884 u24 24),(R Z6790 u68 68),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z634,(R (R Z3991 u8 8) u72 72),(R Z7719 u94 94),Z634⟩,⟨(R u91 Z1378 91),(R (R Z4851 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2395,(R (R Z5757 u36 36) u120 120),Z2395,Z2395⟩,⟨(R u121 Z3136 121),Z6941,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z754,Z4178,Z754,Z754⟩,⟨Z1520,(R Z4969 u36 36),Z1520,Z1520⟩,⟨(R u121 Z2532 121),Z6097,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3284,Z7067,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3568,Z7391,(R u65 Z27 65)⟩,⟨Z935,Z4548,Z935,Z935⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R Z5144 u120 120),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2766,Z6592,Z2766,Z2766⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3799,(R (R Z7527 u34 34) u98 98),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u21 Z1160 21),(R (R Z4755 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2276,(R Z5470 u36 36),Z2276,Z2276⟩,⟨(R u121 Z2941 121),(R (R Z6835 u68 68) u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z668,(R (R Z4023 u8 8) u72 72),(R (R Z7756 u34 34) u98 98),Z668⟩,⟨(R u27 Z1395 27),(R (R Z4873 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2430 u103 103),Z5799,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3187,(R Z6977 u24 24),Z3187,Z3187⟩⟩,⟨⟨Z776,Z4264,Z776,Z776⟩,⟨(R u91 Z1584 91),Z5003,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2588 u98 98),Z6288,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R Z3315 u120 120),(R Z7110 u24 24),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u98 98),Z3613,(R Z7441 u94 94),(R (R (R Z87 u68 68) u74 74) u98 98)⟩,⟨Z1003,(R Z4636 u120 120),Z1003,Z1003⟩,⟨(R (R Z2036 u8 8) u36 36),(R Z5183 u120 120),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2806,(R Z6713 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u10 Z485 10),Z3835,(R (R (R (R Z7633 u24 24) u34 34) u94 94) u98 98),(R u10 Z485 10)⟩,⟨(R Z1197 u85 85),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2317 101),Z5606,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2975 121),(R Z6875 u68 68),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z684 10),Z4075,Z7774,(R u10 Z684 10)⟩,⟨(R u91 Z1428 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2447 44),(R Z5870 u120 120),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3239,Z7003,Z3239,Z3239⟩⟩,⟨⟨Z804,Z4328,Z804,Z804⟩,⟨Z1640,Z5029,Z1640,Z1640⟩,⟨Z2639,Z6348,Z2639,Z2639⟩,⟨Z3359,Z7147,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3668,Z7464,(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1041 u68 68),Z4700,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z5376 u36 36),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z6736 u24 24) u68 68),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u44 Z574 44),Z3882,(R Z7673 u24 24),(R u44 Z574 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2365,Z5696,Z2365,Z2365⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6917,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4142,Z7833,(R (R Z722 u74 74) u94 94)⟩,⟨Z1504,Z4931,Z1504,Z1504⟩,⟨Z2476,(R Z6060 u94 94),Z2476,Z2476⟩,⟨Z3267,Z7027,Z3267,Z3267⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4428,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5062,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2665,(R (R (R Z6496 u34 34) u94 94) u98 98),Z2665,Z2665⟩,⟨Z3418,Z7319,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3508,Z7366,(R u1 Z15 1)⟩,⟨Z921,Z4520,Z921,Z921⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R Z5117 u36 36),(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6559 u34 34) u98 98),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3753,(R Z7509 u24 24),(R (R Z323 u5 5) u8 8)⟩,⟨Z1113,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1113,Z1113⟩,⟨(R u44 Z2226 44),Z5443,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2929 57),(R (R (R Z6796 u34 34) u68 68) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4000 u8 8) u72 72),(R (R Z7737 u34 34) u98 98),(R Z642 u5 5)⟩,⟨(R u91 Z1382 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2407,(R Z5771 u36 36),Z2407,Z2407⟩,⟨(R u121 Z3143 121),Z6945,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z759,Z4184,Z759,Z759⟩,⟨Z1526,Z4985,Z1526,Z1526⟩,⟨Z2548,(R Z6126 u94 94),Z2548,Z2548⟩,⟨Z3293,Z7078,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R Z7399 u24 24),(R u65 Z31 65)⟩,⟨(R u27 Z947 27),(R (R Z4574 u36 36) u120 120),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 Z1962 37),(R Z5154 u36 36),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2776 u38 38),Z6614,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u10 Z460 10),Z3814,Z7531,(R u10 Z460 10)⟩,⟨Z1167,(R (R Z4759 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u37 Z2285 37),Z5493,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2945 121),(R (R (R Z6843 u34 34) u68 68) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4032 u8 8) u72 72),(R (R Z7760 u34 34) u98 98),(R u10 Z672 10)⟩,⟨(R u27 Z1400 27),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2435,Z5816,Z2435,Z2435⟩,⟨Z3198,(R Z6983 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z781,Z4280,Z781,Z781⟩,⟨(R u91 Z1591 91),Z5011,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2592 u98 98),(R (R Z6310 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3321,(R Z7119 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R (R Z7447 u34 34) u98 98),(R u1 Z91 1)⟩,⟨(R Z1014 u24 24),(R Z4659 u120 120),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R Z5189 u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2813,(R (R Z6720 u68 68) u94 94),Z2813,Z2813⟩⟩,⟨⟨Z534,Z3859,(R (R (R Z7647 u24 24) u34 34) u98 98),Z534⟩,⟨Z1229,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1229,Z1229⟩,⟨Z2329,Z5619,Z2329,Z2329⟩,⟨(R u121 Z2979 121),Z6885,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z688 10),Z4096,Z7787,(R u10 Z688 10)⟩,⟨Z1447,Z4907,Z1447,Z1447⟩,⟨Z2451,(R Z5954 u68 68),Z2451,Z2451⟩,⟨Z3247,Z7007,Z3247,Z3247⟩⟩,⟨⟨Z813,Z4344,Z813,Z813⟩,⟨Z1650,Z5035,Z1650,Z1650⟩,⟨Z2645,(R (R Z6364 u34 34) u98 98),Z2645,Z2645⟩,⟨Z3376,Z7169,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3691,Z7474,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1051 21),(R Z4712 u120 120),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z5380 u36 36),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z2860,(R Z6740 u68 68),Z2860,Z2860⟩⟩,⟨⟨(R u44 Z583 44),Z3891,(R Z7678 u24 24),(R u44 Z583 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4827 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2374,(R Z5708 u36 36),Z2374,Z2374⟩,⟨Z3093,Z6923,Z3093,Z3093⟩⟩,⟨⟨Z726,Z4148,Z7840,Z726⟩,⟨Z1508,(R Z4948 u120 120),Z1508,Z1508⟩,⟨(R Z2483 u108 108),(R (R Z6064 u34 34) u98 98),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3271,Z7033,Z3271,Z3271⟩⟩,⟨⟨(R u65 Z872 65),Z4452,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1786 u36 36),Z5070,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2676,(R (R Z6537 u34 34) u98 98),Z2676,Z2676⟩,⟨Z3443,(R Z7337 u24 24),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,Z7374,(R u65 Z19 65)⟩,⟨Z927,Z4528,Z927,Z927⟩,⟨(R u37 Z1883 37),(R Z5128 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2732 101),(R (R Z6563 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z347 u72 72),Z3763,(R Z7516 u94 94),(R Z347 u72 72)⟩,⟨Z1134,(R (R Z4745 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u44 Z2233 44),Z5452,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2933 121),(R Z6803 u68 68),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z648,(R (R Z4006 u8 8) u72 72),(R (R Z7742 u34 34) u98 98),Z648⟩,⟨(R u91 Z1387 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2412,(R Z5776 u36 36),Z2412,Z2412⟩,⟨Z3155,Z6950,Z3155,Z3155⟩⟩,⟨⟨Z765,Z4204,Z765,Z765⟩,⟨(R u27 Z1559 27),Z4990,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2563,(R (R Z6132 u34 34) u98 98),Z2563,Z2563⟩,⟨Z3300,(R (R Z7085 u34 34) u98 98),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R (R (R Z7424 u24 24) u34 34) u98 98),Z35⟩,⟨(R u91 Z973 91),(R Z4584 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1972 37),Z5162,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2786,Z6672,Z2786,Z2786⟩⟩,⟨⟨(R u10 Z471 10),Z3822,Z7554,(R u10 Z471 10)⟩,⟨Z1181,(R (R Z4765 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u37 Z2294 37),Z5578,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2949 57),(R (R (R Z6847 u34 34) u68 68) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z4038 u8 8) u72 72),(R (R Z7764 u34 34) u98 98),(R u10 Z676 10)⟩,⟨(R u27 Z1404 27),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2439,(R Z5849 u120 120),Z2439,Z2439⟩,⟨(R Z3207 u94 94),(R (R Z6993 u34 34) u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z789,(R Z4300 u120 120),Z789,Z789⟩,⟨(R u91 Z1598 91),(R Z5019 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2616,Z6328,Z2616,Z2616⟩,⟨Z3327,(R (R Z7131 u34 34) u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3645,(R (R Z7451 u34 34) u98 98),(R u65 Z125 65)⟩,⟨Z1026,Z4668,Z1026,Z1026⟩,⟨(R u121 Z2093 121),Z5210,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2824,(R Z6725 u68 68),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z548 91),Z3864,(R (R (R Z7651 u24 24) u34 34) u98 98),(R u91 Z548 91)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z4800 u8 8) u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2351 u38 38),Z5656,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z2998,(R (R Z6891 u34 34) u98 98),Z2998,Z2998⟩⟩,⟨⟨Z699,Z4120,Z7803,Z699⟩,⟨Z1489,(R Z4911 u36 36),Z1489,Z1489⟩,⟨Z2455,(R (R (R Z5992 u34 34) u68 68) u98 98),Z2455,Z2455⟩,⟨Z3258,Z7013,Z3258,Z3258⟩⟩,⟨⟨Z822,Z4364,Z822,Z822⟩,⟨(R Z1654 u94 94),(R Z5047 u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2649,(R (R (R Z6455 u24 24) u34 34) u98 98),Z2649,Z2649⟩,⟨Z3384,Z7301,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3726,Z7479,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4720 u120 120),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u44 Z2172 44),Z5403,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2865,(R Z6771 u68 68),Z2865,Z2865⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z3978 u8 8) u72 72),(R (R (R Z7691 u34 34) u94 94) u98 98),(R (R Z614 u74 74) u108 108)⟩,⟨Z1329,(R (R Z4836 u8 8) u72 72),Z1329,Z1329⟩,⟨(R Z2380 u102 102),Z5724,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3101 u108 108),Z6928,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z732,Z4156,Z7852,Z732⟩,⟨Z1512,Z4955,Z1512,Z1512⟩,⟨(R Z2487 u108 108),Z6084,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3275,Z7054,Z3275,Z3275⟩⟩,⟨⟨Z887,Z4468,Z887,Z887⟩,⟨Z1799,Z5083,Z1799,Z1799⟩,⟨Z2683,(R (R Z6545 u34 34) u98 98),Z2683,Z2683⟩,⟨Z3449,(R Z7347 u94 94),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,Z7387,(R u65 Z23 65)⟩,⟨Z931,(R Z4540 u120 120),Z931,Z931⟩,⟨(R u101 Z1899 101),Z5136,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2748 u85 85),(R (R Z6567 u34 34) u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z352 u103 103),Z3786,(R (R Z7522 u34 34) u98 98),(R Z352 u103 103)⟩,⟨(R (R Z1143 u85 85) u94 94),(R (R Z4749 u8 8) u72 72),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u44 Z2242 44),(R Z5465 u36 36),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2937 121),(R (R Z6827 u24 24) u68 68),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z657,(R (R Z4016 u8 8) u72 72),(R (R Z7746 u34 34) u98 98),Z657⟩,⟨(R u91 Z1391 91),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2420,(R (R Z5784 u36 36) u120 120),Z2420,Z2420⟩,⟨Z3174,Z6957,Z3174,Z3174⟩⟩,⟨⟨Z772,Z4226,Z772,Z772⟩,⟨(R u27 Z1570 27),Z4995,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2578,(R (R Z6255 u34 34) u98 98),Z2578,Z2578⟩,⟨Z3309,Z7093,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3601,(R (R (R Z7434 u34 34) u94 94) u98 98),(R u10 (R u1 Z40 1) 10)⟩,⟨Z985,Z4612,Z985,Z985⟩,⟨(R (R Z2032 u36 36) u38 38),Z5176,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6684,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u10 Z480 10),Z3826,Z7559,(R u10 Z480 10)⟩,⟨Z1193,(R (R (R Z4780 u8 8) u72 72) u120 120),Z1193,Z1193⟩,⟨(R u101 Z2310 101),Z5591,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2953 57),(R Z6858 u68 68),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z680,(R (R Z4046 u8 8) u72 72),(R (R Z7768 u34 34) u98 98),Z680⟩,⟨(R u91 Z1424 91),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2443,(R Z5858 u120 120),Z2443,Z2443⟩,⟨Z3211,(R (R Z6998 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R Z799 u8 8),Z4319,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1627 u24 24),Z5023,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2626,Z6336,Z2626,Z2626⟩,⟨Z3352,(R (R Z7135 u34 34) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,Z7459,(R u65 Z130 65)⟩,⟨(R Z1036 u68 68),(R Z4680 u120 120),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u121 Z2106 121),(R Z5353 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2831,(R Z6729 u68 68),Z2831,Z2831⟩⟩,⟨⟨(R u91 Z558 91),Z3875,(R Z7661 u24 24),(R u91 Z558 91)⟩,⟨Z1254,(R (R (R Z4809 u8 8) u72 72) u120 120),Z1254,Z1254⟩,⟨Z2356,(R (R Z5668 u36 36) u120 120),Z2356,Z2356⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6896,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4132,Z7809,(R (R Z718 u74 74) u94 94)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z4917 u120 120),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2469,(R Z6020 u68 68),Z2469,Z2469⟩,⟨Z3263,Z7023,Z3263,Z3263⟩⟩,⟨⟨(R Z827 u72 72),Z4412,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1658 u94 94),(R Z5053 u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2656,(R Z6488 u24 24),Z2656,Z2656⟩,⟨Z3412,(R (R Z7310 u34 34) u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z290,Z3742,Z7484,Z290⟩,⟨Z1095,(R (R Z4733 u8 8) u72 72),Z1095,Z1095⟩,⟨Z2211,Z5409,Z2211,Z2211⟩,⟨Z2873,(R Z6777 u68 68),Z2873,Z2873⟩⟩,⟨⟨Z618,(R (R Z3984 u8 8) u72 72),(R (R (R Z7695 u34 34) u94 94) u98 98),Z618⟩,⟨(R (R Z1356 u74 74) u94 94),(R (R (R Z4845 u8 8) u72 72) u120 120),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2386,(R Z5749 u120 120),Z2386,Z2386⟩,⟨(R u57 Z3106 57),(R (R Z6936 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z747,Z4168,Z747,Z747⟩,⟨Z1516,Z4960,Z1516,Z1516⟩,⟨(R u121 Z2519 121),Z6092,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3279,Z7059,Z3279,Z3279⟩⟩,⟨⟨Z901,Z4480,Z901,Z901⟩,⟨(R Z1814 u103 103),Z5090,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2693,(R (R Z6549 u34 34) u98 98),Z2693,Z2693⟩,⟨Z3470,(R (R Z7356 u34 34) u98 98),Z3470,Z3470⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38853 ok38853)
