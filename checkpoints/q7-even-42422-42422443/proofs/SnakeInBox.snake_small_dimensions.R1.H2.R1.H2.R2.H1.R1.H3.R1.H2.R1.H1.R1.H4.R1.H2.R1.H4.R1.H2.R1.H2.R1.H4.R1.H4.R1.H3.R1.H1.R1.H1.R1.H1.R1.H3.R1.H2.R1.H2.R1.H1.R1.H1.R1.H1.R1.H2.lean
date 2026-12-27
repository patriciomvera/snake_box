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
private def s29121 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 10920940896786378424328) (lf 5829873772398985314328) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 134155184283858) (lf 13959299080) (lf 134155184283858) (lf 134155184283858)) (node (lf 70926084153425) (lf 9445732873716808532038) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1171471) (lf 15436177510) (lf 1171471) (lf 1171471)) (node (lf 864788446912544936) (lf 1026906484464451612) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1008927827197329564) (lf 130851279847436) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 16980598971)) (node (node (lf 102814874558611) (lf 878307492533633076) (lf 102814874558611) (lf 102814874558611)) (node (lf 16980074677) (lf 98415686025224) (lf 16980074677) (lf 16980074677)) (node (lf 1153045214430625952) (lf 122056126218266) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 116061638510497148659695712)) (node (node (lf 53330676293657) (lf 86871619387416) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630279) (lf 16577511494) (lf 1630279) (lf 1630279)) (node (lf 136904835670185) (lf 8707755005684329529380) (lf 136904835670185) (lf 136904835670185)) (lf 3457321))) (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 7181017123) (lf 9297933715856727310360) (lf 7181017123) (lf 7181017123)) (node (lf 8120885333) (lf 792711609138135052) (lf 8120885333) (lf 8120885333)) (lf 2056403)) (node (node (lf 945853788618670227) (lf 1135014318682636312) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12416622757) (lf 1116985074618597416) (lf 12416622757) (lf 12416622757)) (node (lf 140202833862871) (lf 8560280119092047478796) (lf 140202833862871) (lf 140202833862871)) (lf 16980599005)) (node (node (lf 6241394717) (lf 105562445316160) (lf 6241394717) (lf 6241394717)) (node (lf 1135012671697354908) (lf 16577036300) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 128108474425509) (lf 8707601881097975398432) (lf 128108474425509) (lf 128108474425509)) (lf 1157563659344150720)) (node (node (lf 1008894837821505688) (lf 117658213859356) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 127557309112518) (lf 16577822828) (lf 127557309112518) (lf 127557309112518)) (node (lf 1126030764565946594) (lf 15839133804) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3359035))) (node (node (node (lf 303109) (lf 3473791) (lf 303109) (lf 303109)) (node (lf 11879686285) (lf 9150539907251877609496) (lf 11879686285) (lf 11879686285)) (node (lf 6376087635) (lf 8559982881516640485388) (lf 6376087635) (lf 6376087635)) (lf 16712114389)) (node (node (lf 10268893331) (lf 1116978477548462108) (lf 10268893331) (lf 10268893331)) (node (lf 1368215) (lf 1117010368754810966) (lf 1368215) (lf 1368215)) (node (lf 53332690051105) (lf 792723703900438542) (lf 53332690051105) (lf 53332690051105)) (lf 115457138711704186634616894)) (node (node (lf 52229017165851) (lf 1135023667417153620) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114341567) (lf 12013748250) (lf 17114341567) (lf 17114341567)) (node (lf 128108608643271) (lf 8117459193125526880288) (lf 128108608643271) (lf 128108608643271)) (lf 3195149)) (node (node (lf 125905424130211) (lf 138550008840236) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436465167) (lf 693631310173929480) (lf 5436465167) (lf 5436465167)) (node (lf 138554371768492) (lf 129755660517446) (lf 138554371768492) (lf 138554371768492)) (lf 3195211))) (node (node (node (lf 1188972292462395396) (lf 13087703092) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 97318524477583) (lf 1134990677303492632) (lf 97318524477583) (lf 97318524477583)) (node (lf 68725987057749) (lf 7305649320498383061004) (lf 68725987057749) (lf 68725987057749)) (lf 8658034793)) (node (node (lf 101165808427158) (lf 107213658914856) (lf 101165808427158) (lf 101165808427158)) (node (lf 12953526441) (lf 1135023662652325972) (lf 12953526441) (lf 12953526441)) (node (lf 70925010214945) (lf 140747018862606) (lf 70925010214945) (lf 70925010214945)) (lf 70927023808625)) (node (node (lf 122608365592719) (lf 1135032463510175844) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953526449) (lf 1062947929088426016) (lf 12953526449) (lf 12953526449)) (node (lf 66527500754985) (lf 8781713116566119088160) (lf 66527500754985) (lf 66527500754985)) (lf 3195163)) (node (node (lf 6912598055) (lf 16913072252) (lf 6912598055) (lf 6912598055)) (node (lf 1712328) (lf 1062934181702746120) (lf 1712328) (lf 1712328)) (node (lf 140203773485231) (lf 130856782774366) (lf 140203773485231) (lf 140203773485231)) (lf 3244381)))) (node (node (node (node (lf 155655) (lf 3260783) (lf 155655) (lf 155655)) (node (lf 101716705222821) (lf 8264843990133075312664) (lf 101716705222821) (lf 101716705222821)) (node (lf 1761367) (lf 15838576648) (lf 1761367) (lf 1761367)) (node (lf 1007733) (lf 8707863116264642429008) (lf 1007733) (lf 1007733))) (node (node (lf 1216014783430770703) (lf 16644137080) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 105564995944616) (lf 8265006123018195828766) (lf 105564995944616) (lf 105564995944616)) (node (lf 1826911) (lf 8191246158425383026700) (lf 1826911) (lf 1826911)) (lf 16846250171)) (node (node (lf 8043492070650799079562) (lf 1135014320561684532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953493677) (lf 108863664209928) (lf 12953493677) (lf 12953493677)) (node (lf 15772459235) (lf 140747824168986) (lf 15772459235) (lf 15772459235)) (lf 141304359002305)) (node (node (lf 10625756967207516225560) (lf 105563317338136) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 98531217821735768159698950) (lf 16577593424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117020816129196200) (lf 9445669804630327558180) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3244331))) (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 1342130966160048162) (lf 8412526029114077249560) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 8120885273) (lf 8117206980551277395980) (lf 8120885273) (lf 8120885273)) (lf 1728691)) (node (node (lf 3557007385) (lf 878296495806578716) (lf 3557007385) (lf 3557007385)) (node (lf 93696104730989123072213014) (lf 1008916279774150708) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 122610245099679) (lf 8560289126291302236172) (lf 122610245099679) (lf 122610245099679)) (lf 141304224653533)) (node (node (lf 10805813403) (lf 1135012668542779456) (lf 10805813403) (lf 10805813403)) (node (lf 4362592315) (lf 1044933529236733964) (lf 4362592315) (lf 4362592315)) (node (lf 134705812644005) (lf 936845490254381088) (lf 134705812644005) (lf 134705812644005)) (lf 3260675)) (node (node (lf 1008911880453062808) (lf 138548935098396) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 745539) (lf 17181335680) (lf 745539) (lf 745539)) (node (lf 62129722662957) (lf 990906279042711632) (lf 62129722662957) (lf 62129722662957)) (lf 3375425))) (node (node (node (lf 1006706695) (lf 13087473688) (lf 1006706695) (lf 1006706695)) (node (lf 15906218149) (lf 9150548914451132366872) (lf 15906218149) (lf 15906218149)) (node (lf 104576584825608357357961242) (lf 6051252709085342334988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980549813)) (node (node (lf 14429642899) (lf 1144000075715338268) (lf 14429642899) (lf 14429642899)) (node (lf 4362543157) (lf 1117018065336205412) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329681) (lf 8707601871202370748430) (lf 70925010329681) (lf 70925010329681)) (lf 141304358756543)) (node (node (lf 86441664369572614550798358) (lf 1026943873429831776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819226783) (lf 990890334647713818) (lf 12819226783) (lf 12819226783)) (node (lf 131407143526599) (lf 8560226086891635212320) (lf 131407143526599) (lf 131407143526599)) (lf 3326221)) (node (node (lf 125906229469349) (lf 123158187999296) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449862223) (lf 891789696731021320) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574823) (lf 122059750096976) (lf 69826572574823) (lf 69826572574823)) (lf 3178833))) (node (node (node (lf 1171595) (lf 13087801408) (lf 1171595) (lf 1171595)) (node (lf 131403519221903) (lf 7084261378811794538524) (lf 131403519221903) (lf 131403519221903)) (node (lf 12839492374438441861148) (lf 9445471633052583362572) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1153058410315284712)) (node (node (lf 101165808427158) (lf 864785690951942188) (lf 101165808427158) (lf 101165808427158)) (node (lf 16711622825) (lf 1144031961552912470) (lf 16711622825) (lf 16711622825)) (node (lf 141302345490641) (lf 9445777878926756741134) (lf 141302345490641) (lf 141302345490641)) (lf 70927023743041)) (node (node (lf 8191210140627843104910) (lf 1135033563021803622) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17248559265) (lf 12013830180) (lf 17248559265) (lf 17248559265)) (node (lf 66528037642281) (lf 999895885306118180) (lf 66528037642281) (lf 66528037642281)) (lf 3326235)) (node (node (lf 15503515811) (lf 14362214486) (lf 15503515811) (lf 15503515811)) (node (lf 6107586579) (lf 1062937480237678600) (lf 6107586579) (lf 6107586579)) (node (lf 139654017663150) (lf 140753058660456) (lf 139654017663150) (lf 139654017663150)) (lf 3162463)))) (node (node (node (node (lf 548883) (lf 3441009) (lf 548883) (lf 548883)) (node (lf 828759099802173604) (lf 9150341748868272947224) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 122609976631447) (lf 999913472794427400) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007267) (lf 8781713142954398154832) (lf 2007267) (lf 2007267))) (node (node (lf 95667109314694) (lf 17046790270) (lf 95667109314694) (lf 95667109314694)) (node (lf 417811) (lf 1035937876733116456) (lf 417811) (lf 417811)) (node (lf 52232909938719) (lf 9445624755439914237964) (lf 52232909938719) (lf 52232909938719)) (lf 70926889492573)) (node (node (lf 1286173) (lf 109964250579008) (lf 1286173) (lf 1286173)) (node (lf 16980123821) (lf 135805524606984) (lf 16980123821) (lf 16980123821)) (node (lf 8634112179769926238370) (lf 8191291202118238208026) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224751841)) (node (node (lf 123705863954589) (lf 123155503644696) (lf 123705863954589) (lf 123705863954589)) (node (lf 963880284776317062) (lf 16577691740) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 893035) (lf 8781650068370359042084) (lf 893035) (lf 893035)) (lf 3440943))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 954873082366558232) (lf 1417261) (lf 1417261)) (node (lf 8120967193) (lf 9445372553860781031436) (lf 8120967193) (lf 8120967193)) (lf 8121131093)) (node (node (lf 10182836931263069306884) (lf 954848888547205148) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1515671) (lf 9371900858127027437632) (lf 1515671) (lf 1515671)) (node (lf 1008928926708973726) (lf 9445777877827245113356) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 16980549869)) (node (node (lf 14832345243) (lf 126457260105830) (lf 14832345243) (lf 14832345243)) (node (lf 4228341807) (lf 1071933684510515212) (lf 4228341807) (lf 4228341807)) (node (lf 1099005867797004452) (lf 108862389141536) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3383707)) (node (node (lf 1017911383462019235) (lf 123156577386536) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1925315) (lf 1112503470458011718) (lf 1925315) (lf 1925315)) (node (lf 13429788193594314407980) (lf 999920075367235676) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3547567))) (node (node (node (lf 4764852231) (lf 13087522846) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 9150593950447406153752) (lf 1433647) (lf 1433647)) (node (lf 14832853147) (lf 7674566187574735667212) (lf 14832853147) (lf 14832853147)) (lf 991351)) (node (node (lf 1253401) (lf 1116979578335592478) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 138551887888496) (lf 4362543129) (lf 4362543129)) (node (lf 8657838173) (lf 999895883829723150) (lf 8657838173) (lf 8657838173)) (lf 9445881521099733975230)) (node (node (lf 122606352326807) (lf 1117015862219309152) (lf 122606352326807) (lf 122606352326807)) (node (lf 1441222253865320504) (lf 12013797408) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 9076843046387410583718) (lf 8560280130087163756576) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260687)) (node (node (lf 8412526040113757855906) (lf 139650862661696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1513271053890756686) (lf 1044912086343319560) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 61030076833839) (lf 140751448047696) (lf 61030076833839) (lf 61030076833839)) (lf 3293521))) (node (node (node (lf 147337511018500) (lf 14228676692) (lf 147337511018500) (lf 147337511018500)) (node (lf 1071961176731410598) (lf 8412471988117571960860) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 139103322218715) (lf 1044931879969292300) (lf 139103322218715) (lf 139103322218715)) (lf 1153058410315186360)) (node (node (lf 50031738724379) (lf 1116999921515298860) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957909018) (lf 9150621013826612281444) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709890896033) (lf 7674584209669826576410) (lf 123709890896033) (lf 123709890896033)) (lf 70926889590849)) (node (node (lf 18144022470681) (lf 139646433361987) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197630113) (lf 1112519960850972708) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608659657) (lf 114360215797796) (lf 128108608659657) (lf 128108608659657)) (lf 3211553)) (node (node (lf 1384489) (lf 139653010145376) (lf 1384489) (lf 1384489)) (node (lf 14698602707) (lf 990882084149297160) (lf 14698602707) (lf 14698602707)) (node (lf 70926084202605) (lf 8191291226307494019142) (lf 70926084202605) (lf 70926084202605)) (lf 3293535)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 1044936280432255142) (lf 8264916047727113371672) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1108007568553951382) (lf 1062971565098647560) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023651) (lf 8781695136252470034526) (lf 2023651) (lf 2023651))) (node (node (lf 188435) (lf 878307490654584856) (lf 188435) (lf 188435)) (node (lf 1466515) (lf 1026913081534218280) (lf 1466515) (lf 1466515)) (node (lf 105785658228184424395685918) (lf 8707800028486463782924) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224768221)) (node (node (lf 1946378253) (lf 1008911876090257472) (lf 1946378253) (lf 1946378253)) (node (lf 16980025501) (lf 1112473779751305228) (lf 16980025501) (lf 16980025501)) (node (lf 64328745951333) (lf 8707863086577828479002) (lf 64328745951333) (lf 64328745951333)) (lf 1157564759124410592)) (node (node (lf 123705863938201) (lf 139648178307096) (lf 123705863938201) (lf 123705863938201)) (node (lf 127557309112518) (lf 16577790056) (lf 127557309112518) (lf 127557309112518)) (node (lf 15906726115) (lf 13960085584) (lf 15906726115) (lf 15906726115)) (lf 3359031))) (node (node (node (lf 73733) (lf 3359103) (lf 73733) (lf 73733)) (node (lf 59926403915789) (lf 1117002668952191000) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794139) (lf 7305604284502109274124) (lf 1794139) (lf 1794139)) (lf 8389566517)) (node (node (lf 10182981059645553180676) (lf 1008913529384468508) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1466519) (lf 1026937276695609428) (lf 1466519) (lf 1466519)) (node (lf 1843297) (lf 792718206342217742) (lf 1843297) (lf 1843297)) (lf 2089087)) (node (node (lf 14832345229) (lf 138551888470140) (lf 14832345229) (lf 14832345229)) (node (lf 8523341855) (lf 1112477078420455438) (lf 8523341855) (lf 8523341855)) (node (lf 61029942616135) (lf 127554087092256) (lf 61029942616135) (lf 61029942616135)) (lf 3260681)) (node (node (lf 55528894308389) (lf 105564659515436) (lf 55528894308389) (lf 55528894308389)) (node (lf 128657491771530) (lf 1044956071842349148) (lf 128657491771530) (lf 128657491771530)) (node (lf 138554371817700) (lf 114362497499206) (lf 138554371817700) (lf 138554371817700)) (lf 3260743))) (node (node (node (lf 13355901063) (lf 11543273516) (lf 13355901063) (lf 13355901063)) (node (lf 7449468943) (lf 9150611964845915668504) (lf 7449468943) (lf 7449468943)) (node (lf 14698569883) (lf 8781370831999322030092) (lf 14698569883) (lf 14698569883)) (lf 2040055)) (node (node (lf 270361) (lf 878307491728326696) (lf 270361) (lf 270361)) (node (lf 12953526453) (lf 8412724220483030745172) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313249) (lf 122055320911886) (lf 70925010313249) (lf 70925010313249)) (lf 70927023841401)) (node (node (lf 87421577519247) (lf 1144037463741677664) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575585) (lf 936847139521822752) (lf 12953575585) (lf 12953575585)) (node (lf 66527500755045) (lf 9445732852826087604256) (lf 66527500755045) (lf 66527500755045)) (lf 3227925)) (node (node (lf 8412526040113757855876) (lf 15302459492) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1513271053890756686) (lf 9529573384) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 110621361578709332299202606) (lf 130856648556636) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3277145))) (node (node (node (lf 85771370446980) (lf 15033172035) (lf 85771370446980) (lf 85771370446980)) (node (lf 97318524526761) (lf 7822194192156302082076) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709890928797) (lf 120955675049996) (lf 123709890928797) (lf 123709890928797)) (lf 8389615675)) (node (node (lf 10404368998033204142098) (lf 1035935128356700206) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953542837) (lf 1135043453861691504) (lf 12953542837) (lf 12953542837)) (node (lf 1013431976714698912) (lf 1062946279418331162) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 70926621089889)) (node (node (lf 53328528793625) (lf 1144050653250650179) (lf 53328528793625) (lf 53328528793625)) (node (lf 680003) (lf 2023600) (lf 680003) (lf 680003)) (node (lf 128108608430249) (lf 129753378816036) (lf 128108608430249) (lf 128108608430249)) (lf 3227941)) (node (node (lf 57727112224777) (lf 16912449648) (lf 57727112224777) (lf 57727112224777)) (node (lf 1744981) (lf 1441800) (lf 1744981) (lf 1744981)) (node (lf 70926084202577) (lf 9445669823322025230406) (lf 70926084202577) (lf 70926084202577)) (lf 3424615))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 155653) (lf 155653)) (node (lf 97318121824421) (lf 6420169582758764707864) (lf 97318121824421) (lf 97318121824421)) (node (lf 16376307922) (lf 14764703752) (lf 16376307922) (lf 16376307922)) (node (lf 13577380161132323242088) (lf 9445777909713082318918) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1215997190170861574) (lf 15436636262) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 97318457409704) (lf 9150611967044938924060) (lf 97318457409704) (lf 97318457409704)) (node (lf 1135030266232520860) (lf 140746884644876) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17114816747)) (node (node (lf 120407194820755) (lf 1026927929504596020) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550774941) (lf 76973799997448) (lf 12550774941) (lf 12550774941)) (node (lf 6913040483) (lf 127553684439066) (lf 6913040483) (lf 6913040483)) (lf 116061638510497148122693696)) (node (node (lf 10625612834976808796184) (lf 94568200896536) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12027736550504854511682) (lf 13959299123) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117020816129425608) (lf 8117504231320823922724) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3522857))) (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 7181033507) (lf 9371720692151699734552) (lf 7181033507) (lf 7181033507)) (node (lf 5839167513) (lf 78074720927756) (lf 5839167513) (lf 5839167513)) (lf 2056371)) (node (node (lf 1946361875) (lf 1144021517937393688) (lf 1946361875) (lf 1946361875)) (node (lf 1098979476296319140) (lf 1144006672785473576) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123710025162911) (lf 8707854071681992327180) (lf 123710025162911) (lf 123710025162911)) (lf 141304224719085)) (node (node (lf 51129505521677) (lf 107215269527616) (lf 51129505521677) (lf 51129505521677)) (node (lf 1135012671697289372) (lf 1112503466565697548) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 130307497681061) (lf 9445471644047699640352) (lf 130307497681061) (lf 130307497681061)) (lf 3162371)) (node (node (lf 8265006124671624773784) (lf 123155772080156) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15570960585) (lf 15973376110) (lf 15570960585) (lf 15570960585)) (node (lf 1941613) (lf 15973351534) (lf 1941613) (lf 1941613)) (lf 3391803))) (node (node (node (lf 11074117765) (lf 3211649) (lf 11074117765) (lf 11074117765)) (node (lf 15906250925) (lf 9371900836136794882072) (lf 15906250925) (lf 15906250925)) (node (lf 8255168603) (lf 8707556834106585333772) (lf 8255168603) (lf 8255168603)) (lf 16712114357)) (node (node (lf 10671562903) (lf 1116999920441557020) (lf 10671562903) (lf 10671562903)) (node (lf 2023591) (lf 123158725001312) (lf 2023591) (lf 2023591)) (node (lf 6510338129) (lf 90169483231246) (lf 6510338129) (lf 6510338129)) (lf 141304358985967)) (node (node (lf 34636831121423) (lf 1144030866671910996) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819325103) (lf 16577151002) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777095) (lf 8707755003485306273824) (lf 131407277777095) (lf 131407277777095)) (lf 3244301)) (node (node (lf 125906229436579) (lf 139649520484396) (lf 125906229436579) (lf 125906229436579)) (node (lf 6375989319) (lf 720652908340805640) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 130855172161606) (lf 1957999) (lf 1957999)) (lf 3244363))) (node (node (node (lf 9740061028098481635332) (lf 12483387450) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403519221927) (lf 1143997876692451352) (lf 131403519221927) (lf 131403519221927)) (node (lf 68725987057693) (lf 8117306059743079727116) (lf 68725987057693) (lf 68725987057693)) (lf 113643749955258445950943288)) (node (node (lf 10738671766) (lf 1116999921246863400) (lf 10738671766) (lf 10738671766)) (node (lf 12953526425) (lf 1144030862041284692) (lf 12953526425) (lf 12953526425)) (node (lf 123710025212113) (lf 8117459183229922230286) (lf 123710025212113) (lf 123710025212113)) (lf 70927023808609)) (node (node (lf 7010483411371519295630) (lf 1144039662764933220) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953526433) (lf 1112518861070893088) (lf 12953526433) (lf 12953526433)) (node (lf 66528037642341) (lf 11812503588) (lf 66528037642341) (lf 66528037642341)) (lf 3244315)) (node (node (lf 11745435815) (lf 17047289982) (lf 11745435815) (lf 11745435815)) (node (lf 1835217) (lf 1071941381091704840) (lf 1835217) (lf 1835217)) (node (lf 140203773452463) (lf 140752387571806) (lf 140203773452463) (lf 140203773452463)) (lf 3277149)))) (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (node (lf 128104984289445) (lf 8264852997332330070040) (lf 128104984289445) (lf 128104984289445)) (node (lf 5839151175) (lf 15972810760) (lf 5839151175) (lf 5839151175)) (node (lf 111830139851395718072385586) (lf 8781650092559614853200) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 96217938911367) (lf 16644595832) (lf 96217938911367) (lf 96217938911367)) (node (lf 434227) (lf 954873083440300072) (lf 434227) (lf 434227)) (node (lf 53332690034775) (lf 8560181039900245147660) (lf 53332690034775) (lf 53332690034775)) (lf 16846119099)) (node (node (lf 8043618172539944263818) (lf 1144021519816441908) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953493661) (lf 135803645329416) (lf 12953493661) (lf 12953493661)) (node (lf 15772475619) (lf 7674737332057157451802) (lf 15772475619) (lf 15772475619)) (lf 141304358969569)) (node (node (lf 10625756967207516209176) (lf 13423018008) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 127008023060679) (lf 14764703795) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020815994978472) (lf 8707854084876131860516) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3260715))) (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 1342130966965370924) (lf 8486313005409049673752) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8120967253) (lf 8190993956846249820172) (lf 8120967253) (lf 8120967253)) (lf 9224480056518695862450)) (node (node (lf 5704491033) (lf 878300893853155356) (lf 5704491033) (lf 5704491033)) (node (lf 1515699) (lf 109964048597056) (lf 1515699) (lf 1515699)) (node (lf 140202699612319) (lf 8707863078881247084556) (lf 140202699612319) (lf 140202699612319)) (lf 17249050861)) (node (node (lf 121506840682651) (lf 1135014321366990912) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362592303) (lf 1112516660705427468) (lf 4362592303) (lf 4362592303)) (node (lf 134706081079461) (lf 999895885037682720) (lf 134706081079461) (lf 134706081079461)) (lf 3318163)) (node (node (lf 303139) (lf 139648446742556) (lf 303139) (lf 303139)) (node (lf 876635) (lf 17180917879) (lf 876635) (lf 876635)) (node (lf 68727060930605) (lf 999913478297469008) (lf 68727060930605) (lf 68727060930605)) (lf 3408193))) (node (node (node (lf 1543577607) (lf 10470121500) (lf 1543577607) (lf 1543577607)) (node (lf 130303739076749) (lf 9371909843336049639448) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967087323) (lf 792721504742932492) (lf 14967087323) (lf 14967087323)) (lf 16443547861)) (node (node (lf 10671546503) (lf 864777999202385950) (lf 10671546503) (lf 10671546503)) (node (lf 3825639465) (lf 126457259884646) (lf 3825639465) (lf 3825639465)) (node (lf 53332689952801) (lf 8781388847497343172622) (lf 53332689952801) (lf 53332689952801)) (lf 140203773386943)) (node (node (lf 88521357615247) (lf 123154631360608) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325167) (lf 1071955127940530202) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 8707800039481580060704) (lf 131407143297191) (lf 131407143297191)) (lf 3162383)) (node (node (lf 125905424130181) (lf 12885819456) (lf 125905424130181) (lf 125905424130181)) (node (lf 6375989263) (lf 936825693675814920) (lf 6375989263) (lf 6375989263)) (node (lf 62129856897071) (lf 127557308317776) (lf 62129856897071) (lf 62129856897071)) (lf 3211601))) (node (node (node (lf 1269899) (lf 1638539) (lf 1269899) (lf 1269899)) (node (lf 131403384938639) (lf 7822131141761518780444) (lf 131403384938639) (lf 131403384938639)) (node (lf 12839492372788973043740) (lf 11812306956) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445854497302812360888)) (node (node (lf 12349341849) (lf 878307491996762156) (lf 12349341849) (lf 12349341849)) (node (lf 16711622809) (lf 1144037459111051360) (lf 16711622809) (lf 16711622809)) (node (lf 123710025113761) (lf 87971265249306) (lf 123710025113761) (lf 123710025113761)) (lf 70927023611969)) (node (node (lf 8191210140627843072142) (lf 136348770959472) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115288670369) (lf 11006828580) (lf 106115288670369) (lf 106115288670369)) (node (lf 13282160193960349040680) (lf 1062946280089419812) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440927)) (node (node (lf 11745419399) (lf 15033303136) (lf 11745419399) (lf 11745419399)) (node (lf 14430150867) (lf 1153009474127265800) (lf 14430150867) (lf 14430150867)) (node (lf 139654017630382) (lf 130857722298476) (lf 139654017630382) (lf 139654017630382)) (lf 3211615)))) (node (node (node (node (lf 9518817198302440767492) (lf 3457393) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118009301034123428) (lf 6641602569237720039448) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 118211661586583) (lf 1044949469739221000) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007251) (lf 8560289170271767347292) (lf 2007251) (lf 2007251))) (node (node (lf 95668115988618) (lf 17047249022) (lf 95668115988618) (lf 95668115988618)) (node (lf 1482931) (lf 109962437984296) (lf 1482931) (lf 1482931)) (node (lf 105785658228184424664186958) (lf 8117504218126684389388) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 14020102025499227619436)) (node (node (lf 2214830107) (lf 954870336271843392) (lf 2214830107) (lf 2214830107)) (node (lf 16980123805) (lf 130853897093128) (lf 16980123805) (lf 16980123805)) (node (lf 1876069) (lf 8560226083593100328986) (lf 1876069) (lf 1876069)) (lf 141304224751809)) (node (node (lf 123705863954585) (lf 10201464856) (lf 123705863954585) (lf 123705863954585)) (node (lf 1035937878814244998) (lf 14899634270) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8255299691) (lf 8781713118765142343716) (lf 8255299691) (lf 8255299691)) (lf 3375413))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020201997) (lf 963880281621315608) (lf 3020201997) (lf 3020201997)) (node (lf 1549291054145634328) (lf 5903651734897633214476) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8121131061)) (node (node (lf 10182981046451145162756) (lf 954870333855924252) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 2023609) (lf 1008911877164236864) (lf 2023609) (lf 2023609)) (node (lf 1144037465621479582) (lf 8781713105571002810380) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 16980549853)) (node (node (lf 10805813389) (lf 13422911600) (lf 10805813389) (lf 10805813389)) (node (lf 4228341791) (lf 1071933685114978316) (lf 4228341791) (lf 4228341791)) (node (lf 1099008066820260004) (lf 114359947362336) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178761)) (node (node (lf 1351717) (lf 125355600674856) (lf 1351717) (lf 1351717)) (node (lf 1925339) (lf 1062958375723958342) (lf 1925339) (lf 1925339)) (node (lf 13429788191944845590572) (lf 1071977669405294684) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3162439))) (node (node (node (lf 10134610055) (lf 11275427880) (lf 10134610055) (lf 10134610055)) (node (lf 3154436111) (lf 9371954879332323426328) (lf 3154436111) (lf 3154436111)) (node (lf 14967070931) (lf 8117288045344570212364) (lf 14967070931) (lf 14967070931)) (lf 1040503)) (node (node (lf 1677910025) (lf 1134993976845107230) (lf 1677910025) (lf 1677910025)) (node (lf 8120705081) (lf 139651399532656) (lf 8120705081) (lf 8120705081)) (node (lf 6510321697) (lf 108861181181966) (lf 6510321697) (lf 6510321697)) (lf 9445881518900173848766)) (node (node (lf 105014166282383) (lf 1117015865977405536) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441222253865320480) (lf 10738393120) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 9076870067985174806694) (lf 8707854082677108604960) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326223)) (node (node (lf 8412490009117514285188) (lf 14228717652) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 184724396580942) (lf 1062926485121237000) (lf 184724396580942) (lf 184724396580942)) (node (lf 110621361578709332567834702) (lf 122060555403356) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3342673))) (node (node (node (lf 147337511141389) (lf 14362435670) (lf 147337511141389) (lf 147337511141389)) (node (lf 1071953480082833550) (lf 756690506821730332) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 123709890977949) (lf 1062946278478807052) (lf 123709890977949) (lf 123709890977949)) (lf 2056315)) (node (node (lf 50031738740763) (lf 1135014320024813612) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325083) (lf 1117018059967430756) (lf 12819325083) (lf 12819325083)) (node (lf 141302345474209) (lf 11812421658) (lf 141302345474209) (lf 141302345474209)) (lf 70926889525345)) (node (node (lf 35736342749213) (lf 139651063988336) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933327044768) (lf 1441843) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608659625) (lf 120957285662756) (lf 128108608659625) (lf 128108608659625)) (lf 3277089)) (node (node (lf 22542605918217) (lf 15301738596) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134419) (lf 999889283538255880) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946257) (lf 8560226107782356140102) (lf 62129856946257) (lf 62129856946257)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 1044936280432255140) (lf 8412490000317058220056) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1108003719927611542) (lf 1071978764487606280) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023635) (lf 9445777922907221852254) (lf 2023635) (lf 2023635))) (node (node (lf 221203) (lf 954870333587488792) (lf 221203) (lf 221203)) (node (lf 1482805) (lf 9150611973642008690728) (lf 1482805) (lf 1482805)) (node (lf 123710025195735) (lf 8781587004781436207116) (lf 123710025195735) (lf 123710025195735)) (lf 17249050875)) (node (node (lf 6241361947) (lf 1008913531800387648) (lf 6241361947) (lf 6241361947)) (node (lf 16979959965) (lf 9395658764) (lf 16979959965) (lf 16979959965)) (node (lf 59930430971941) (lf 9445795899922336022554) (lf 59930430971941) (lf 59930430971941)) (lf 1157564759124410560)) (node (node (lf 123708011454621) (lf 94568469331996) (lf 123708011454621) (lf 123708011454621)) (node (lf 13960290502) (lf 15838576691) (lf 13960290502) (lf 13960290502)) (node (lf 16846266603) (lf 14765391964) (lf 16846266603) (lf 16846266603)) (lf 3408183))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 11879686309) (lf 7896161310237346398232) (lf 11879686309) (lf 11879686309)) (node (lf 6376104027) (lf 7674539165976971395084) (lf 6376104027) (lf 6376104027)) (lf 7852433461)) (node (node (lf 2080579607) (lf 1026927927893983260) (lf 2080579607) (lf 2080579607)) (node (lf 1564839) (lf 116561655234644) (lf 1564839) (lf 1564839)) (node (lf 6510338141) (lf 84671925010446) (lf 6510338141) (lf 6510338141)) (lf 70927023726687)) (node (node (lf 990879889489084556) (lf 1008922871206674499) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953575611) (lf 9529876494) (lf 12953575611) (lf 12953575611)) (node (lf 108203214782563847118798886) (lf 129753110380576) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293449)) (node (node (lf 55528894341157) (lf 13423181868) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465223) (lf 1071986465699643500) (lf 5436465223) (lf 5436465223)) (node (lf 130307833233580) (lf 120959567364166) (lf 130307833233580) (lf 130307833233580)) (lf 3293511))) (node (node (node (lf 13356032135) (lf 13087637548) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 1035911484695953432) (lf 61026049777679) (lf 61026049777679)) (node (lf 16846119067) (lf 9445453618654073847820) (lf 16846119067) (lf 16846119067)) (lf 2089207)) (node (node (lf 204809) (lf 109962438205480) (lf 204809) (lf 204809)) (node (lf 12416622761) (lf 1008922872280514644) (lf 12416622761) (lf 12416622761)) (node (lf 8657838161) (lf 127552879132686) (lf 8657838161) (lf 8657838161)) (lf 70927023841393)) (node (node (lf 105014032031887) (lf 1035953271707844708) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691323553) (lf 1112511164489383968) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273498665) (lf 8707908125872637149216) (lf 57731273498665) (lf 57731273498665)) (lf 3277077)) (node (node (lf 1368103) (lf 15436677222) (lf 1368103) (lf 1368103)) (node (lf 184725470445649) (lf 10334978056) (lf 184725470445649) (lf 184725470445649)) (node (lf 110621361574202983892762670) (lf 140752253354076) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3490139))) (node (node (node (lf 94567463469188) (lf 15033983072) (lf 94567463469188) (lf 94567463469188)) (node (lf 106114751783085) (lf 774704905331245084) (lf 106114751783085) (lf 106114751783085)) (node (lf 139103322218653) (lf 122055186694156) (lf 139103322218653) (lf 139103322218653)) (lf 17114833147)) (node (node (lf 10404369013426366930962) (lf 107214061568046) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953542829) (lf 1144050653250650224) (lf 12953542829) (lf 12953542829)) (node (lf 1153045214564941984) (lf 108861986488346) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70926621089857)) (node (node (lf 53330676293663) (lf 1144050657881211000) (lf 53330676293663) (lf 53330676293663)) (node (lf 1630403) (lf 120958090969139) (lf 1630403) (lf 1630403)) (node (lf 136904835899593) (lf 130852890460196) (lf 136904835899593) (lf 136904835899593)) (lf 3309861)) (node (node (lf 57728185999369) (lf 17046683760) (lf 57728185999369) (lf 57728185999369)) (node (lf 761941) (lf 108863462883336) (lf 761941) (lf 761941)) (node (lf 70926084186217) (lf 8560280150977884684358) (lf 70926084186217) (lf 70926084186217)) (lf 3539303))))) (node (node (node (node (node (lf 286725) (lf 3342701) (lf 286725) (lf 286725)) (node (lf 128104447402149) (lf 7084252369413516525592) (lf 128104447402149) (lf 128104447402149)) (node (lf 134155184283858) (lf 14898937864) (lf 134155184283858) (lf 134155184283858)) (node (lf 13577380161132323209296) (lf 8191345275000580702288) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1216014782356905990) (lf 1138800) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 105564995961004) (lf 1116978477548830748) (lf 105564995961004) (lf 105564995961004)) (node (lf 1135028616763703452) (lf 7674737324360576057356) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 17114816731)) (node (node (lf 120409073901723) (lf 107214464221236) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980074669) (lf 1466376) (lf 16980074669) (lf 16980074669)) (node (lf 7181492323) (lf 129752707727386) (lf 7181492323) (lf 7181492323)) (lf 141304359002361)) (node (node (lf 10625756950164884652056) (lf 95667712540696) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12027664488512300269574) (lf 13960110160) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117020816129425576) (lf 8191291207615796346916) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162411))) (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 7181131811) (lf 8264925054926368129048) (lf 7181131811) (lf 7181131811)) (node (lf 8120967255) (lf 7305550241306580729868) (lf 8120967255) (lf 8120967255)) (lf 1859795)) (node (node (lf 3556974611) (lf 711654512359882780) (lf 3556974611) (lf 3556974611)) (node (lf 516153) (lf 1008900882047959084) (lf 516153) (lf 516153)) (node (lf 140202833862815) (lf 8781641047976964751372) (lf 140202833862815) (lf 140202833862815)) (lf 141304224719069)) (node (node (lf 6241361933) (lf 1116998270033264704) (lf 6241361933) (lf 6241361933)) (node (lf 1135009372759752860) (lf 990890333708189708) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 134706081112293) (lf 11812470816) (lf 134706081112293) (lf 134706081112293)) (lf 3195139)) (node (node (lf 1008911880453079196) (lf 10469900316) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 745551) (lf 16577839214) (lf 745551) (lf 745551)) (node (lf 62129722712109) (lf 17181311104) (lf 62129722712109) (lf 62129722712109)) (lf 3506491))) (node (node (node (lf 11007000709) (lf 3309953) (lf 11007000709) (lf 11007000709)) (node (lf 130304007577741) (lf 8265105198911463276568) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376087579) (lf 8781343810401557757964) (lf 6376087579) (lf 6376087579)) (lf 16980549861)) (node (node (lf 14429659287) (lf 1134992877333479452) (lf 14429659287) (lf 14429659287)) (node (lf 2023575) (lf 1117015866312949856) (lf 2023575) (lf 2023575)) (node (lf 8657838175) (lf 8117306060842591354894) (lf 8657838175) (lf 8657838175)) (lf 141304358985951)) (node (node (lf 52229017165839) (lf 117657073221718) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325087) (lf 891811142845382682) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777063) (lf 8117504229121800667168) (lf 131407277777063) (lf 131407277777063)) (lf 3260685)) (node (node (lf 99517413531813) (lf 116559910174766) (lf 99517413531813) (lf 99517413531813)) (node (lf 7449731143) (lf 96766418583560) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929895) (lf 140750776959046) (lf 62129856929895) (lf 62129856929895)) (lf 3260747))) (node (node (node (lf 1188972293469052932) (lf 13087752250) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 105015240155279) (lf 9372062965723380514840) (lf 105015240155279) (lf 105015240155279)) (node (lf 12839492374438441861204) (lf 8191093036038052151308) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141303956283625)) (node (node (lf 101165808427158) (lf 1135014319756378152) (lf 101165808427158) (lf 101165808427158)) (node (lf 16711688377) (lf 9372081013107238862932) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490653) (lf 8117504219226196017166) (lf 141302345490653) (lf 141302345490653)) (lf 70927023808577)) (node (node (lf 8191075032088930599054) (lf 126456924340326) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953460897) (lf 1112519960582537248) (lf 12953460897) (lf 12953460897)) (node (lf 62129454227497) (lf 936845490522816548) (lf 62129454227497) (lf 62129454227497)) (lf 3277083)) (node (node (lf 15503532199) (lf 123159530176596) (lf 15503532199) (lf 15503532199)) (node (lf 15034097864) (lf 10737680392) (lf 15034097864) (lf 15034097864)) (node (lf 139654017663206) (lf 129757942218856) (lf 139654017663206) (lf 139654017663206)) (lf 3293533)))) (node (node (node (node (lf 548871) (lf 3309935) (lf 548871) (lf 548871)) (node (lf 128105521160357) (lf 8486258962213521129496) (lf 128105521160357) (lf 128105521160357)) (node (lf 6376054855) (lf 17180917768) (lf 6376054855) (lf 6376054855)) (node (lf 2023669) (lf 9445732879214366670928) (lf 2023669) (lf 2023669))) (node (node (lf 783713206178758790) (lf 16912572540) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 483379) (lf 1008916278968844328) (lf 483379) (lf 483379)) (node (lf 53332690034719) (lf 8707754992490189996044) (lf 53332690034719) (lf 53332690034719)) (lf 2072701)) (node (node (lf 8043618171440365453450) (lf 107214866874426) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980123829) (lf 120958292295688) (lf 16980123829) (lf 16980123829)) (node (lf 15504007331) (lf 8117459189826991996954) (lf 15504007331) (lf 15504007331)) (lf 141304358969537)) (node (node (lf 88521357631641) (lf 116558433779736) (lf 88521357631641) (lf 88521357631641)) (node (lf 127007083520135) (lf 14765416540) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925227) (lf 8781641061171104284708) (lf 1925227) (lf 1925227)) (lf 3309867))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 1342130966965354530) (lf 810731503327019032) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6510256153) (lf 8559928838321111941132) (lf 6510256153) (lf 6510256153)) (lf 8389599349)) (node (node (lf 5704687641) (lf 864776899690758172) (lf 5704687641) (lf 5704687641)) (node (lf 1564857) (lf 954868681635692608) (lf 1564857) (lf 1564857)) (node (lf 140202699579551) (lf 8781650055176219508748) (lf 140202699579551) (lf 140202699579551)) (lf 17249050845)) (node (node (lf 10537361549) (lf 1144021520621748288) (lf 10537361549) (lf 10537361549)) (node (lf 4362592287) (lf 1062947927746248716) (lf 4362592287) (lf 4362592287)) (node (lf 1099008067021611234) (lf 1044931881311469600) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3326211)) (node (node (lf 11208532131) (lf 10604118046) (lf 11208532131) (lf 11208532131)) (node (lf 1486246157188972610) (lf 17181892736) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 68726792429613) (lf 1044949474571255888) (lf 68726792429613) (lf 68726792429613)) (lf 3440961))) (node (node (node (lf 2617319431) (lf 13087506460) (lf 2617319431) (lf 2617319431)) (node (lf 15906218125) (lf 8412724187497681911832) (lf 15906218125) (lf 15906218125)) (node (lf 14832853203) (lf 87970325725196) (lf 14832853203) (lf 14832853203)) (lf 16443547829)) (node (node (lf 14429708439) (lf 1008893187278503966) (lf 14429708439) (lf 14429708439)) (node (lf 8120639541) (lf 1117019164847833190) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329633) (lf 11812323342) (lf 70925010329633) (lf 70925010329633)) (lf 9445881521099734106334)) (node (node (lf 122606352326811) (lf 123152819290179) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325151) (lf 1112519960179884058) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266394310) (lf 8781587015776552484896) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211535)) (node (node (lf 125906229436549) (lf 136352327729216) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731087) (lf 990868890009567240) (lf 7449731087) (lf 7449731087)) (node (lf 69826572574767) (lf 129756331606096) (lf 69826572574767) (lf 69826572574767)) (lf 3244369))) (node (node (node (lf 1155085) (lf 1638595) (lf 1155085) (lf 1155085)) (node (lf 131404458745999) (lf 8264852999531353325596) (lf 131404458745999) (lf 131404458745999)) (node (lf 12839492374438441811996) (lf 990888684440748044) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1153058410315284664)) (node (node (lf 1269787) (lf 1026927928967725100) (lf 1269787) (lf 1269787)) (node (lf 9150449853405299277976) (lf 9372063005305799114848) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345490593) (lf 8117288053041151606810) (lf 141302345490593) (lf 141302345490593)) (lf 70926889590897)) (node (node (lf 8191210140077751713934) (lf 136352529055856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197695665) (lf 16577232932) (lf 141300197695665) (lf 141300197695665)) (node (lf 13282196226605860028456) (lf 1071953479344177188) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3490079)) (node (node (lf 15503581351) (lf 136354475212896) (lf 15503581351) (lf 15503581351)) (node (lf 14698586323) (lf 11006148616) (lf 14698586323) (lf 14698586323)) (node (lf 1144045712696983726) (lf 140753327095916) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3244383)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 1044931881915957412) (lf 900814493674995736) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 122609976533143) (lf 1062963868517138440) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007219) (lf 8781650099156684619868) (lf 2007219) (lf 2007219))) (node (node (lf 783713206178758790) (lf 878287699444989976) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1532083) (lf 1117002670025932840) (lf 1532083) (lf 1532083)) (node (lf 105784551419033653416149022) (lf 8191291194421656813580) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 14020102025499227619420)) (node (node (lf 18143888236557) (lf 963877535526600768) (lf 18143888236557) (lf 18143888236557)) (node (lf 12148121757) (lf 135805658841096) (lf 12148121757) (lf 12148121757)) (node (lf 59930430972003) (lf 8707800036183045177370) (lf 59930430972003) (lf 59930430972003)) (lf 141304224555201)) (node (node (lf 123708011454623) (lf 136349643374616) (lf 123708011454623) (lf 123708011454623)) (node (lf 1035945575395639430) (lf 16577708126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 909419) (lf 9445795905419894161444) (lf 909419) (lf 909419)) (lf 3391797))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 7315234853) (lf 1008916277895102488) (lf 7315234853) (lf 7315234853)) (node (lf 1549304248956272664) (lf 792718206208000012) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 8389566565)) (node (node (lf 10182981059645553180690) (lf 963856091493089308) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1564851) (lf 1116998268758130752) (lf 1564851) (lf 1564851)) (node (lf 1144037465621446814) (lf 9445795892225754628108) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 16980484317)) (node (node (lf 121506840682637) (lf 13423370352) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228243487) (lf 1152998479011143692) (lf 4228243487) (lf 4228243487)) (node (lf 1099008067021611172) (lf 120957017227296) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3211529)) (node (node (lf 29140078370853) (lf 11275206696) (lf 29140078370853) (lf 29140078370853)) (node (lf 1794187) (lf 1071965574978715718) (lf 1794187) (lf 1794187)) (node (lf 139104127639781) (lf 1044957171152650334) (lf 139104127639781) (lf 139104127639781)) (lf 3211591))) (node (node (node (lf 11208351879) (lf 13087604776) (lf 11208351879) (lf 11208351879)) (node (lf 4228243471) (lf 8486529178191163850776) (lf 4228243471) (lf 4228243471)) (node (lf 16846151899) (lf 8560009903114404757516) (lf 16846151899) (lf 16846151899)) (lf 974951)) (node (node (lf 1677910025) (lf 1144001176099864606) (lf 1677910025) (lf 1677910025)) (node (lf 3825541145) (lf 8265105231896812109908) (lf 3825541145) (lf 3825541145)) (node (lf 70925010313297) (lf 114358739402766) (lf 70925010313297) (lf 70925010313297)) (lf 9408965512754617893054)) (node (node (lf 122606352326799) (lf 1135030264486920288) (lf 122606352326799) (lf 122606352326799)) (node (lf 11806492703664705568800) (lf 16577200160) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908841) (lf 9445723845626832846880) (lf 1908841) (lf 1908841)) (lf 3178773)) (node (node (lf 8412526037914533249156) (lf 14362935382) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 184725470322766) (lf 1071933684510195720) (lf 184725470322766) (lf 184725470322766)) (node (lf 110620845065368920025317422) (lf 127558113624156) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3211609))) (node (node (node (lf 1206988891270258692) (lf 14362894422) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1071961176731410574) (lf 9150341751067296202780) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 139103053766869) (lf 108861046964236) (lf 139103053766869) (lf 139103053766869)) (lf 8523849851)) (node (node (lf 50031738707987) (lf 1144008871808360492) (lf 50031738707987) (lf 50031738707987)) (node (lf 16845856923) (lf 1135032458745348196) (lf 16845856923) (lf 16845856923)) (node (lf 141302345375905) (lf 990888685380272154) (lf 141302345375905) (lf 141302345375905)) (lf 70926889525313)) (node (node (lf 53328528793629) (lf 1135043453861691459) (lf 53328528793629) (lf 53328528793629)) (node (lf 1597507) (lf 1466544) (lf 1597507) (lf 1597507)) (node (lf 136904835915977) (lf 122056797306916) (lf 136904835915977) (lf 136904835915977)) (lf 3326241)) (node (node (lf 57727112241161) (lf 136354743648356) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698569875) (lf 1062939679260966920) (lf 14698569875) (lf 14698569875)) (node (lf 70926084202601) (lf 8707800060372300988486) (lf 70926084202601) (lf 70926084202601)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (node (lf 3154485283) (lf 774702706307989528) (lf 3154485283) (lf 3154485283)) (node (lf 1108007568553853078) (lf 1071986461069115400) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2023603)) (node (node (lf 10403111059) (lf 107212585173016) (lf 10403111059) (lf 10403111059)) (node (lf 3825639461) (lf 1035920280788975656) (lf 3825639461) (lf 3825639461)) (node (lf 140202833862875) (lf 9445669791436188024844) (lf 140202833862875) (lf 140202833862875)) (lf 139105067180253)) (node (node (lf 51129237069837) (lf 1026927930309902400) (lf 51129237069837) (lf 51129237069837)) (node (lf 864793395117523100) (lf 12013633548) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 64328745918501) (lf 90170691190816) (lf 64328745918501) (lf 64328745918501)) (lf 1157564759124213952)) (node (node (lf 123708011454617) (lf 13423050780) (lf 123708011454617) (lf 123708011454617)) (node (lf 127557309112518) (lf 15839158380) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040943843) (lf 14899609694) (lf 16040943843) (lf 16040943843)) (lf 3424567))) (node (node (node (lf 106501) (lf 3408255) (lf 106501) (lf 106501)) (node (lf 97318390243469) (lf 8265096191712208519192) (lf 97318390243469) (lf 97318390243469)) (node (lf 8255152219) (lf 8117261023746805940236) (lf 8255152219) (lf 8255152219)) (lf 16980582645)) (node (node (lf 5838675991) (lf 107212853608476) (lf 5838675991) (lf 5838675991)) (node (lf 1564823) (lf 1117009269243183188) (lf 1564823) (lf 1564823)) (node (lf 53332690051153) (lf 8707556835206096961550) (lf 53332690051153) (lf 53332690051153)) (lf 70927023726655)) (node (node (lf 1302559) (lf 116561319690324) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 12013649934) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118569510) (lf 130852622024736) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3326217)) (node (node (lf 88253503491431971867082756) (lf 125355869110316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6376005711) (lf 1112519965682810988) (lf 6376005711) (lf 6376005711)) (node (lf 138554371817644) (lf 122059079008326) (lf 138554371817644) (lf 138554371817644)) (lf 3342663))) (node (node (node (lf 9740061028098481635332) (lf 13087653934) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61027123585039) (lf 9150620972045170425880) (lf 61027123585039) (lf 61027123585039)) (node (lf 9224371956933029675162) (lf 792723703766220812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023655)) (node (node (lf 2214797321) (lf 1008913530189774888) (lf 2214797321) (lf 2214797321)) (node (lf 12416622745) (lf 9150593983432754987092) (lf 12416622745) (lf 12416622745)) (node (lf 6510223393) (lf 129751902421006) (lf 6510223393) (lf 6510223393)) (lf 70927023841377)) (node (node (lf 122606218076303) (lf 125357412712548) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197744817) (lf 1044923081459916832) (lf 141300197744817) (lf 141300197744817)) (node (lf 66528037642343) (lf 8781695102167609573408) (lf 66528037642343) (lf 66528037642343)) (lf 3326229)) (node (node (lf 3154452519) (lf 1638512) (lf 3154452519) (lf 3154452519)) (node (lf 15034097864) (lf 936833390257324040) (lf 15034097864) (lf 15034097864)) (node (lf 140203773485287) (lf 127558247841886) (lf 140203773485287) (lf 140203773485287)) (lf 3178845))) (node (node (node (lf 94568470126730) (lf 15301959780) (lf 94568470126730) (lf 94568470126730)) (node (lf 106114751783081) (lf 8265006121918684200988) (lf 106114751783081) (lf 106114751783081)) (node (lf 139103053717661) (lf 127552744914956) (lf 139103053717661) (lf 139103053717661)) (lf 16980599019)) (node (node (lf 87421711769747) (lf 1135014320159031342) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953542813) (lf 1144052852273938544) (lf 12953542813) (lf 12953542813)) (node (lf 9445746397716005126304) (lf 114359544709146) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 70926620958785)) (node (node (lf 35736342732825) (lf 1144052856904466556) (lf 35736342732825) (lf 35736342732825)) (node (lf 1728707) (lf 120958091190364) (lf 1728707) (lf 1728707)) (node (lf 136904835899561) (lf 140748495257636) (lf 136904835899561) (lf 136904835899561)) (lf 3326245)) (node (node (lf 10920940896786378440740) (lf 139654620758136) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 134155184283858) (lf 122057602613256) (lf 134155184283858) (lf 134155184283858)) (node (lf 62129722695761) (lf 9445723866517553774662) (lf 62129722695761) (lf 62129722695761)) (lf 3309929))))) (node (node (node (node (node (lf 548869) (lf 3211631) (lf 548869) (lf 548869)) (node (lf 128104984289447) (lf 7822122132363240767512) (lf 128104984289447) (lf 128104984289447)) (node (lf 16376365269) (lf 15570108424) (lf 16376365269) (lf 16376365269)) (node (lf 13577380161132188991568) (lf 9445723872015111913552) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1216014783430647814) (lf 1597552) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 105564995961000) (lf 1144000075715706908) (lf 105564995961000) (lf 105564995961000)) (node (lf 1135030266232471708) (lf 8117459182130410602508) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17114816699)) (node (node (lf 6862900449933387776138) (lf 1116999922052169780) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16980074653) (lf 2023432) (lf 16980074653) (lf 16980074653)) (node (lf 15504023779) (lf 130852219371546) (lf 15504023779) (lf 15504023779)) (lf 141304359002337)) (node (node (lf 10625756967207516225564) (lf 102264782405656) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12027736546106338197510) (lf 13959618640) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1049465172316979368) (lf 8781587017975575740452) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3195179))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 1342104577880981538) (lf 8264952076524132401176) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6510272537) (lf 7674485122781442850828) (lf 6510272537) (lf 6510272537)) (lf 1859763)) (node (node (lf 5704458259) (lf 774704902311346204) (lf 5704458259) (lf 5704458259)) (node (lf 466983) (lf 1026915280557473836) (lf 466983) (lf 466983)) (node (lf 140202699612375) (lf 9445723834631716569100) (lf 140202699612375) (lf 140202699612375)) (lf 17249050869)) (node (node (lf 88521223397517) (lf 1116999922857476160) (lf 88521223397517) (lf 88521223397517)) (node (lf 1135012671294636188) (lf 1112511163147206668) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 130307766132901) (lf 891809493980594208) (lf 130307766132901) (lf 130307766132901)) (lf 3227907)) (node (node (lf 1008911880453079192) (lf 136349911810076) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 876623) (lf 17180917811) (lf 876623) (lf 876623)) (node (lf 68727060930661) (lf 1044943977013116998) (lf 68727060930661) (lf 68727060930661)) (lf 3350935))) (node (node (node (lf 1105927) (lf 10201686040) (lf 1105927) (lf 1105927)) (node (lf 11611185293) (lf 963853890657894424) (lf 11611185293) (lf 11611185293)) (node (lf 6107586587) (lf 9445426597056309575692) (lf 6107586587) (lf 6107586587)) (lf 16980549845)) (node (node (lf 10671546515) (lf 1135014318951071772) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361316282518) (lf 125357748256868) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510338081) (lf 8191093037137563779086) (lf 6510338081) (lf 6510338081)) (lf 141304358887647)) (node (node (lf 52228882915343) (lf 117660831318102) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 1112503467505221658) (lf 17114325179) (lf 17114325179)) (node (lf 128108608413863) (lf 8191291205416773091360) (lf 128108608413863) (lf 128108608413863)) (lf 3293453)) (node (node (lf 125905692598437) (lf 13423345728) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302181903) (lf 9395339272) (lf 5302181903) (lf 5302181903)) (node (lf 69826572574827) (lf 120960238452816) (lf 69826572574827) (lf 69826572574827)) (lf 3342667))) (node (node (node (lf 1155211) (lf 12886040640) (lf 1155211) (lf 1155211)) (node (lf 131404458762415) (lf 9372080980121890029592) (lf 131404458762415) (lf 131404458762415)) (node (lf 12839366271999406669852) (lf 8781388846397831544844) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141303956185273)) (node (node (lf 12349284502) (lf 878300894926897196) (lf 12349284502) (lf 12349284502)) (node (lf 12416524441) (lf 9150593984532266614870) (lf 12416524441) (lf 12416524441)) (node (lf 123710025212065) (lf 9445732842930482954254) (lf 123710025212065) (lf 123710025212065)) (lf 70927023743073)) (node (node (lf 8191210140627843104918) (lf 1117019164512288870) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17248559281) (lf 11006271524) (lf 17248559281) (lf 17248559281)) (node (lf 66527500738601) (lf 990888686051360804) (lf 66527500738601) (lf 66527500738601)) (lf 3293467)) (node (node (lf 11745419427) (lf 136353669906516) (lf 11745419427) (lf 11745419427)) (node (lf 5839167571) (lf 936836688792256520) (lf 5839167571) (lf 5839167571)) (node (lf 131407344877742) (lf 130857453863016) (lf 131407344877742) (lf 131407344877742)) (lf 3342685)))) (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (node (lf 128105521225897) (lf 756688307798474776) (lf 128105521225897) (lf 128105521225897)) (node (lf 122609976631495) (lf 936857579513495560) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 9445777915210640457808) (lf 2056437) (lf 2056437))) (node (node (lf 86871016292486) (lf 16913031292) (lf 86871016292486) (lf 86871016292486)) (node (lf 417827) (lf 1026930677478359080) (lf 417827) (lf 417827)) (node (lf 53332690001951) (lf 8781541968785162420236) (lf 53332690001951) (lf 53332690001951)) (lf 70926889607277)) (node (node (lf 8043618172539877081226) (lf 1144021520219095098) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953428125) (lf 135804584968200) (lf 12953428125) (lf 12953428125)) (node (lf 15772442787) (lf 8117504225823265783834) (lf 15772442787) (lf 15772442787)) (lf 141304358772929)) (node (node (lf 106113677910173) (lf 117657945423896) (lf 106113677910173) (lf 106113677910173)) (node (lf 1035945575462789314) (lf 14764925020) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449976939) (lf 8707863092075386617892) (lf 7449976939) (lf 7449976939)) (lf 3326251))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 1342130966965370914) (lf 8265006119719660945432) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8120868889) (lf 8707502790911056789516) (lf 8120868889) (lf 8120868889)) (lf 8121131109)) (node (node (lf 5704687645) (lf 954848892238331932) (lf 5704687645) (lf 5704687645)) (node (lf 1515687) (lf 9298113881832055013440) (lf 1515687) (lf 1515687)) (node (lf 1144037465621479638) (lf 8781695091172493295628) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 139104664527069)) (node (node (lf 121506572230797) (lf 123158725681248) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523358271) (lf 1112518859728715788) (lf 8523358271) (lf 8523358271)) (node (lf 1062977070778040484) (lf 1062946279820984352) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3547567)) (node (node (lf 15235063971) (lf 13423149096) (lf 15235063971) (lf 15235063971)) (node (lf 1794243) (lf 936857586157355078) (lf 1794243) (lf 1794243)) (node (lf 13429734148749317144620) (lf 1071971072335528016) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 10604339230) (lf 4764803079) (lf 4764803079)) (node (lf 1062946280693858444) (lf 1008889886931681304) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16846135515) (lf 7305631306099873546252) (lf 16846135515) (lf 16846135515)) (lf 16443416757)) (node (node (lf 14429642887) (lf 107212987826206) (lf 14429642887) (lf 14429642887)) (node (lf 4362543145) (lf 136352864600176) (lf 4362543145) (lf 4362543145)) (node (lf 6510321745) (lf 936845489046421518) (lf 6510321745) (lf 6510321745)) (lf 9445881521099734106302)) (node (node (lf 88521357582479) (lf 123158389456992) (lf 88521357582479) (lf 88521357582479)) (node (lf 1581121) (lf 10737836064) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394278) (lf 8191345248612301635616) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244303)) (node (node (lf 6641602578041397330052) (lf 138551351017536) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1712209) (lf 999876089398525960) (lf 1712209) (lf 1712209)) (node (lf 69826438324327) (lf 130855843250256) (lf 69826438324327) (lf 69826438324327)) (lf 3260753))) (node (node (node (lf 147336437276676) (lf 14228217940) (lf 147336437276676) (lf 147336437276676)) (node (lf 855780697969049742) (lf 9150296715071022415900) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 123709890978005) (lf 999895883695505420) (lf 123709890978005) (lf 123709890978005)) (lf 1121531563521933496)) (node (node (lf 32437673631771) (lf 107213927350316) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 1035953266137808996) (lf 1531963) (lf 1531963)) (node (lf 141302345474257) (lf 90170288537626) (lf 141302345474257) (lf 141302345474257)) (lf 70926889590881)) (node (node (lf 1318945) (lf 138551552344176) (lf 1318945) (lf 1318945)) (node (lf 141300197695649) (lf 1112503468176310308) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835916005) (lf 108862657576996) (lf 136904835916005) (lf 136904835916005)) (lf 3178785)) (node (node (lf 8486285992611741450374) (lf 138553498501216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295916691) (lf 936838887815544840) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 140753461313646) (lf 62129856946281) (lf 62129856946281)) (lf 3277151)))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 1138821) (lf 1138821)) (node (lf 1044936279962468516) (lf 7822194189957278826520) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1108007568553951430) (lf 1071971067906097160) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056439) (lf 9445732885811436437596) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 783709902542848024) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 8486529186987256873000) (lf 1466531) (lf 1466531)) (node (lf 105785658228184424664121374) (lf 8560226075896518934540) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224768237)) (node (node (lf 51129505521691) (lf 1008911878976176192) (lf 51129505521691) (lf 51129505521691)) (node (lf 16980025517) (lf 806229005090111500) (lf 16980025517) (lf 16980025517)) (node (lf 59930162520101) (lf 8781587012478017601562) (lf 59930162520101) (lf 59930162520101)) (lf 141303956119745)) (node (node (lf 106113677893785) (lf 138548666662936) (lf 106113677893785) (lf 106113677893785)) (node (lf 128107132035271) (lf 15570722920) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 13288996934) (lf 16040960235) (lf 16040960235)) (lf 3473717))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 7315234829) (lf 109961364242456) (lf 7315234829) (lf 7315234829)) (node (lf 1549304248956256280) (lf 84671790792716) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 8389566549)) (node (node (lf 10182981059645284696068) (lf 1008892084880957468) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1466535) (lf 9298276011418640646208) (lf 1466535) (lf 1466535)) (node (lf 1144036915530088606) (lf 9445804899425009385484) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 9445872513900345131228)) (node (node (lf 14832378013) (lf 136352864755832) (lf 14832378013) (lf 14832378013)) (node (lf 8523341871) (lf 1152998479011700748) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 122056528871456) (lf 1892455) (lf 1892455)) (lf 3227913)) (node (node (lf 55528357437477) (lf 136350717116456) (lf 55528357437477) (lf 55528357437477)) (node (lf 1925259) (lf 1112519963132674118) (lf 1925259) (lf 1925259)) (node (lf 139104127590573) (lf 1071978768916922462) (lf 139104127590573) (lf 139104127590573)) (lf 3227975))) (node (node (node (lf 13355835527) (lf 11543863340) (lf 13355835527) (lf 13355835527)) (node (lf 7449600047) (lf 1026904285441196056) (lf 7449600047) (lf 7449600047)) (node (lf 14967070875) (lf 8707583855704349605900) (lf 14967070875) (lf 14967070875)) (lf 974935)) (node (node (lf 2214797321) (lf 878296496611885096) (lf 2214797321) (lf 2214797321)) (node (lf 8120639529) (lf 9150548947436481200212) (lf 8120639529) (lf 8120639529)) (node (lf 53332555735073) (lf 120955809267726) (lf 53332555735073) (lf 53332555735073)) (lf 2105473)) (node (node (lf 122608365609119) (lf 1144037459110920259) (lf 122608365609119) (lf 122608365609119)) (node (lf 1441222253865271328) (lf 1112497970349654048) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 62129454243941) (lf 8560289137286418513952) (lf 62129454243941) (lf 62129454243941)) (lf 3195157)) (node (node (lf 8412526040113556504708) (lf 15034024032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1513271053890756686) (lf 1152998479010824200) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 110621361578709332567638062) (lf 129757136912476) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3227993))) (node (node (node (lf 774704907278172292) (lf 15033524320) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 900814493943431196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 139103322218709) (lf 114358605185036) (lf 139103322218709) (lf 139103322218709)) (lf 8389615707)) (node (node (lf 10404224882845128286226) (lf 1144021519279570988) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126004372998078618) (lf 1117019159479058534) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214564942032) (lf 999895884635029530) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70926889394241)) (node (node (lf 35736342749209) (lf 1135043458626453624) (lf 35736342749209) (lf 35736342749209)) (node (lf 581699) (lf 1441911) (lf 581699) (lf 581699)) (node (lf 136904835915945) (lf 127554355527716) (lf 136904835915945) (lf 136904835915945)) (lf 3195173)) (node (node (lf 31338833158153) (lf 16643981424) (lf 31338833158153) (lf 31338833158153)) (node (lf 8043744303020015894674) (lf 1071946878649925640) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856913489) (lf 8781587036667273412678) (lf 62129856913489) (lf 62129856913489)) (lf 3359079)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 3959791651) (lf 9150359763266782461976) (lf 3959791651) (lf 3959791651)) (node (lf 6510272597) (lf 1153051255569743880) (lf 6510272597) (lf 6510272597)) (lf 2056419)) (node (node (lf 14161207443) (lf 1116999920173121560) (lf 14161207443) (lf 14161207443)) (node (lf 11363716797751741530148) (lf 9150620980841263448104) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123710025195679) (lf 8191345237617185357836) (lf 123710025195679) (lf 123710025195679)) (lf 16980599021)) (node (node (lf 2214830093) (lf 1035935129564659776) (lf 2214830093) (lf 2214830093)) (node (lf 1135012671697354924) (lf 9396215820) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 130307766132963) (lf 8117306070738196004896) (lf 130307766132963) (lf 130307766132963)) (lf 1157564758855778496)) (node (node (lf 864779649745649816) (lf 116558702215196) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 15570903238) (lf 15838666860) (lf 15570903238) (lf 15570903238)) (node (lf 16846282987) (lf 15570698344) (lf 16846282987) (lf 16846282987)) (lf 3522871))) (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 954846691403137048) (lf 130304007577765) (lf 130304007577765)) (node (lf 6241869851) (lf 8191048000041778364428) (lf 6241869851) (lf 6241869851)) (lf 16712114405)) (node (node (lf 5838725143) (lf 1116978478823964700) (lf 5838725143) (lf 5838725143)) (node (lf 2023615) (lf 1008923977697722454) (lf 2023615) (lf 2023615)) (node (lf 70925010329693) (lf 87970459942926) (lf 70925010329693) (lf 70925010329693)) (lf 115457138711704186634747966)) (node (node (lf 18144022454287) (lf 1117009268907638868) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575583) (lf 9530433550) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777123) (lf 140748226822176) (lf 131407277777123) (lf 131407277777123)) (lf 3178765)) (node (node (lf 88255274378863047984037892) (lf 11543642156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449747535) (lf 639588113840177160) (lf 7449747535) (lf 7449747535)) (node (lf 1135037413930598572) (lf 127556637229126) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3162443))) (node (node (node (lf 1188963496369373188) (lf 12080734260) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11142328850567594819598) (lf 1116976278525575192) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1810525) (lf 90169349013516) (lf 1810525) (lf 1810525)) (lf 2023639)) (node (node (lf 3825410057) (lf 1035935127954047016) (lf 3825410057) (lf 3825410057)) (node (lf 16711622837) (lf 1117009263874408532) (lf 16711622837) (lf 16711622837)) (node (lf 8657838113) (lf 130851414065166) (lf 8657838113) (lf 8657838113)) (lf 70927023841345)) (node (node (lf 122606218043535) (lf 1117018065000661092) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197744801) (lf 1044923082466983968) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129454243881) (lf 9445777888822361391136) (lf 62129454243881) (lf 62129454243881)) (lf 3162395)) (node (node (lf 6912548903) (lf 16644636792) (lf 6912548903) (lf 6912548903)) (node (lf 15034097864) (lf 999883785980035080) (lf 15034097864) (lf 15034097864)) (node (lf 131407411994799) (lf 129757271130206) (lf 131407411994799) (lf 131407411994799)) (lf 3195229))) (node (node (node (lf 774704907278172292) (lf 15302418532) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 864788446912544936) (lf 9371954881531346681884) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1135030266232520916) (lf 129751768203276) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 16980599003)) (node (node (lf 120407194837147) (lf 1144021519413788718) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980123835) (lf 76969236594696) (lf 16980123835) (lf 16980123835)) (node (lf 1153045214564843680) (lf 120956614574106) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 70926084087873)) (node (node (lf 53328528777241) (lf 85772107743256) (lf 53328528777241) (lf 53328528777241)) (node (lf 1859779) (lf 13289021510) (lf 1859779) (lf 1859779)) (node (lf 128108474212521) (lf 7674737337554715590692) (lf 128108474212521) (lf 128108474212521)) (lf 3375401)) (node (node (lf 10920940888539839889416) (lf 139654889193596) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14765695186) (lf 13288128520) (lf 14765695186) (lf 14765695186)) (node (lf 70926084186193) (lf 8781650087062056714310) (lf 70926084186193) (lf 70926084186193)) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p29121 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e8e060888d10ae1b04035816f00d205942518ec9032e21bc6d2871111121e8c423486f8dae3a6442fc6591c81215e76386c1832e03040b7806b00ce1b0442b885f125221bc465485f9b4a03041da885f19a212dc44886e50cbe3a8c444883d1119217e46a88d30dca234432c883d1d45215e3608da5032e0ed42598cd1119a232c37588d48d83065c1da86c102de01ac03388391d1a139409d419790be03040b781971d0e21cc446870710ad21ce0b781971d0e0304439870709d233444694873818222346d2865b107a3a44444486f99a2215c2718695027622b242fc19702de3a1c751886690af05bc74e8500907b0bac72046c1896620e2168c06b00d20cfc0668162832f3a9c43340c1832e21dc16880c10d82211a060c83905a2065c0b780c0907305bc035806902ca33da360c06902de01ac0bc884f067e058c066842710e5030617180c101c90ce62418694818300ac0148017003e031406042d1832e05bc43b88671d4a06047648847018603920cbc19705a2219a0cbc6c106720b440b78839107a065c738884a832f065c425830b08f2217c056886e907b05c44234839867205bc41c883b86e60af40724197832e212a41cc3391b4a0b9417186c119a2222442386d9112212843d1c42910e51b06765884e86730b4419c88668d2b01ac0338ec3186a048c67a43398e2e1c3c36b8ecb109e224444288891972194c19c86750c5a1b0441c883d107620d441887a30d2a1a4c2d58857061e0bec4258863022e0bc614682f09d970b440b7806b00d205942518ecb10e6219c19f871702c622240618429108d3b2e0b782d11d66219a764c06b00d23afe15882ad02c53ace03580691d650b460b782d11b4a1b7c75f8e8711213afe75f884e85a31b5c75f816f00d601a44278e8702ca122444886530cea3b1c19786c1108e20e4168883b0f520d42763c06b02de01a406181631d8b0ab40724ec3822a045c6364ec1907620e275fcebf069e05bc0358067027a04ec74647ab8f560d4275fcebf09ca369437a88849d7f3afc67bc84f19a301ac0348cb919ee04fc6684cb980d601a40a0814519713afe0b7806b00d23a1c0b284e51b4a1b7c4484ebd8cb20ba43354ebb888a051c07c4197826e219c42382e3032e3ae615e83729d6f1cfc416875f1d6b026c07c4eb3867e0dcc15881629d6303e4757ce2f0e7d101e2c084069d5b0334755c3eb08353aa63db881f0e9d20de3f4882d0f911ebe3d787b1106d3a9e0b7806b005600a400b801f00d23a940b284ad069a058c06088770302211a752c84f02f621da751c84f02ee211a3d0c83b0f413a860f1826f055a084a74fc34904dd3a7623d8e8c9d37072418e4e8d90963a344274e9990ce222437288909d2f07942a84e958a3e18aa73bc65905d239da4b5c6590afa19aa4a5c6591ced249619f837292430d2c2f34917922e252c4b586fd1241245e4928e950df2245a74ac6fb0dfa252a71ec1fd055238f43bf4e938c920a8a72fc1490552397c3b54e85868e3a12748c8670df62212747c65b0cf61b32746c17310cd3a2e08d8cea9d1315a44994815911a1bc44334781902a1e02743c06b00d212940b24e8580d60a5434382f6904b1eb43cac827104905a63ca882282cb059415e81689867046c6194e83830a3a063a0882f0ee105b61a6816c8e5f1cbc3d74e7f8232327a0b6c06b00d203340b64e7d8cb218fc73d82af0cd5206632c864305be19aa398c7311032182a73dc5070aa11eae3d58795906a1e5273cc6870da11e663988799055139de31e866a902720544094e758c460b1a739c64d054539c60358067027539be32d834b0da21b4c3118263058d39b633d82430d6d249649286ff12a105b6256816c9cd70a5432d86870c550a8e14982a29cd336843488d9a9ccf08cc11a8c729ccb35ac11b8c5c8fef1fdc41d877e9cc708dc2c885b084eb19ec367427384e60aec13a4e619432293c2d48a4c83df06b40f7475b90161d6a72dc3eb08052be62288108956b196431f8a448a6b196472d452f8cba07a4286854e81d714bc308853481c703ac15880e28ffb0ab415d82168f232ad457c86df15f50db6325852c86bb0db41ae82c68e571cac3fe407b80ce092c021807a84bf097c15487911cbf209c3ce439386f60e4a72ec659080f0ba433843ff87fe184c2034a498c1e18841fe421b847a01ea10ac215055e086a522c2e90cdd030606180c109620ed40194a41948a2904524841f14a1396e175866e948b28ec5228421147928ee212842b1475290e5328a4b0842290a72cc0690121395e31f86689cab019c03d4785905a1e12729c7451ca3202c3f14e4f807607e4030478d8e561e32726c59707711dee3f9877a9c97114c3154e498d5e18aa723c5970b751e1e41787869c5738ac3c34e4588ae0ee23bcc03f0ef201c2721c04f00c1390631e866c9c7f20d440d47b3905a1eca71ec83b0f3138ee06b81849c731e14416873e9c6f01440434e25869a19ec7124e35874e08a2719c73f1c6320b43a54e2f905a1d7a716c7611c5720bc3a64e2990061fcc3a34779837e1d0c40f87789c4f146c2d74e258cb6129438386d09c4719740f282c695ef07040e58032832f0b8c0cb80e4954307b42a94a9f95422bdc2b28a9e9543155c2ad8aa09c4307942a74e1f841e081c1634e1d80b20e52281c5030a75) (q (ReplayFast.packedGroup 6 0xe221c1c37707050e1e1bb8386853f0a2c14f438586ee0e123d3cee9077637fa3c1c7b10f050aa641382a88e5b1e9c396478f8f4e1e3a3bec7a70ef91da63d387688ebb1e9c3ae47538f4e1d4a3cec82f0f391c9641787248eef20bc3bb44498fea11223edc83510351f6641a88328faf1fcc42247c590161f62393c81f0e4d1f0e40f87d68f6f207c3db479b905a1e6a391c82d0e451f0641687e88c17207430544498fb611221d6c7c507591efe3e183ac8f3b1f041d6479b8f7e0eb2154c79d05511ca63cd82a880271ca400947258e4a004a396c72d00251c9e39380128e471c8c0094e7d824e01e271bc3c71c6d20f632c883c90af0cdc42b4e7b8cba3a5a437c3f310dd09d632d827492d70ba44b5456f8ade39f273cc65d1cf52be60358af89caf196472b4a458cb22912085c06b0215041e0358106821b01ac086410f80d6043a1cac37b07290e3e1bd838e812b01a404a4e1d86f63872366c65b0d990bde14a82f68dab196c36a46cf8cb61b3a084c06b02110fde1be83f680fb019c03e407780ce01da337c6590cdd19ae32c866a8cd3196433446d38cb61b4a050c2990141154632e85509543197455045538cba154a2a6c65d0a99388632e8e208a9f19742a7439186f60e42288c37f0a2106c614b81b0811f01a4047407980ce01e220bc65f082d106632f8418883b197c20e461d8c3a39e255ac57d15693da61fc84809ecf175c24b880990121fbe40587ee9d63046404d8eb100e93d9606d8f63806e012402f87410e693d8635d8afa9e0f113c7834f5f8cc227da7aec40d075a0e143e0882f0f6907be13081ee811b01a40a58af9034a008404e835b06d602347adc261058d20363f9880c9eb3144c2c8823711093d5e35d85d69197112c27388ca9eab09a42f34741905e1d0205ec05106ee1cd43a687b500be01840428087070a02f419a81dd1e951d063a08f5283431cd43a6805f010a034409e81a09ea708dc0384f5186b6099c1434ea380ce3a8a7a7c23700e53d3639f8f469e97383402f8f4985aa38f27a3c23700e93d1622584e709613ce601c8f388fef1fdc0fe4f438846017a79fc0371e7d3d0606d87d300be1cf63d3873c9e7f01bc3a4c7490f4e1f4c1ea4f3d8f963ca40374f3b80de1d0441787351e73036c02f4f3789de0f8a79ac04f1c1938fe0278f1883b30aa43058e3f0f35074610682c68037076400d81d0812301a402a826b01213cce0ac82c69e0f11343154ee99dd20f0c1e28e0a845708ac3b3c78d0ecd1e7e15487b10f3d1d8641787608fc73c1c3f14f318ee2062a797c6650e413cb61cd85869e3f01a422b815d1e3d3cae39a8f29905e1d02793c37d07713c960278f2380723c62790c44b09013c7e0848021011d3c7634286d09e371d0441787351e33037402f4f1793a2272437189cc9e2b136423447f9904e1fe2789c4ed0d8e1c72788c3eb0c553c3e33382c69e1b0fec50b481b9036182a785c2510a6e17aa3b6c7f50ed93c2628985ae9e0f202c39c4f0587f6119a781c0dd00c93c060a08eff898e38ea77ec0d9007202ca400c801105e1f2a77dc2bd01cd1d5e41787569df31d143b9818a9d5b197c7564ef781b202ca20dc65f019a106a3acc81f0eb13bd604d80fa9de7138c1f14ef183c609c2777c0db00cb00e4032475f8ebe20b43b74839889620e23bac7a70ee93bb677583b89d57197c7554eeb8b3e1674315409380d2024a774cdff1bee0f246f84dff877e0ef46ff4ee789e20f7a772c4eb07c53b8e01783b88d4f13b43534ee18d9612ca76fc6c70bd13b761bf862a9db712fc2344ed98f0a1ffa76bc4f507c53b5627883e29da712e41f14ed184a208a2767c4e907c53b363d387489d970e9475a477390161dca3efc82f0fbd3b2632f841a9d4b01a47528015011d3b1e22584b29d87112c36384e509653ade26a83da9d6713841ed4ea789b60f6a752c0691d4704d403c4e9d806e01c274cc3a719713a4632f865b096d3a1e32f865b095d39e615b86270a9d39c62a185e69c8304dc0d44e0d806e018267bc1151d6e22b23b2c80b0ec933d626e8c4c99a3133c26e8d348d4f1b1c259469b8d361a9c3154cb991a601c2494c23b04fd0dbe2d888030fc90d7e1af836f058d235614c82970065234e71485b091a3133c64f48cd89b6376a465c155096123163e987e707a60e94233407f80fe231426184cf1c2d231603f8e070976383203fc4c509b613447024027804e006403f48ad807a047c0374891829e054c163488d83be140a444c4d707b5221601e80751c5216ba401c7f3100521ce1d984b090df032420c48678cb60d1c73c46d18cb61b4242bc6750ca61b6c2e686be908f06ac3bc483b80be1d2e3a5882d0e65205640a88889073139c24147c780921e8e0388741105e1cd402f47378f8e0eb2360c0710d2b0f4c338c7490f4e1f4a336c6590cd9101e32c840686730124038874300c20b4640f873681cb196433840c181822234168831301c90b4634a80e502de0ce436087a301ca05bc38482d110710ce63d180c1076a0ce446247a38182223434a80e502de1c54360ceb3109d1a56072816f19a21b04425817502e21a5443b884709ca0b8c41d46c181ca0304189888c85a30ed425982d1095d065e417880081cb065c36087a302de01ac03483b502ca12bc0668ec910ee219c0c080e5108d) (ReplayFast.packedGroup 6 0x1d0c3d98759070a41cc21380b2a1ab055404743ad9f2e10ec1d650d382aa0692868c6a909e6120c1d985b8a19f18942d050cd86e205340d250cb827a3b0a864c07121873ca486187cb07a5430e027873f0e861ecc16890c2a18f06ac3924f4180723d02862c0db0165430e02f8427070943061b882888ea71d4c3e950bf8f361f2285ec7c91c623ac285dc09b087e3e52402c235100942e626b83d2900b17f42c8851b0b5e06fc3bec77d100942ce2fe90b2a16f1fdc2c787bea16b1f241e850b38076409c3d890af8e7a1f4a2adc5910bfa013c1dd87b10f961f243e681970f660b442d7855b070d42b61dd90af0fd1211e1198846a08f00dc82350ab8d5211fa0dfc1ab037d40461dd80372156404485650b18f6e1f327fdc59704d202447fd85baa15b013c39a87b5215942be027806f0e7e1d0c3d982d1215b0e1c2af8f349c5316bc7148070a15700dc854c7b1214f19c403850a5887e1e727e0c09b1f81428e0aa8dfea04300e481050a18072156e2ad8e429ddb0dec776416b88ae05aa84fc5970bd1427601d8f90a1370cc412f509983e20a0a7ffc3c51ffd425e7ad815f82be023a845d08b01f142562c8879aa12701441e380848f7f1edc3df50918ea640ba837c0dd20dd423e2c8879ca11b1644114508b801e08a2844c69109b211b2843c2cd0ca1421612c8e36a1070b04138507fa0fe02ca840c4830902191c33e862aa0ff002402f507d8136412283dc687068e1b3a3ecc7d90d2541e61228e548ea305142608750a0ef1d7439b5075809e00e43fb8fb11e310eb672883ac9d9700e40248f190e6a1ccc3b08e311d9541ce20f8384a0e3025c177810ca0df012481c506d83d214340d8506b819a1072834c43f209213047178f8ca0cf1114832c3c90f353d6e0478f5b1cb1418e3ae87e684d709ac13682c6a0c3108c0c2505f82be05841634f5b86923d6a82ec3f31d91416e09e808e9f7b13047de5059827a207282bc03720ab414471f4f919c7e013c1e1840d1f21414e225847ea0a31cd47948f6c882310441fb504f827a0252826c40f07ed409601b90251c7d070e0e18032a0970ab40b350498282111407c5047823e3f867f08f189ee716541144f3380a6015416347f7878a3dca35fc15b1e65077e0ef87f70d7d41163af81849e37012478d4fa3887e04fc7d180f8a087008c0ea50419e5638fa77bc3fb1ded40fe7158088a07b0dec726503b827a021281cc145098e1d4681781850ee61d42816c0d9205940de02d82c6a06b08c4114502f879640ba819c0e312fd3b2e09f8ecb010940c604d80b2a05f0514042502d81c6262a815c051078e04fc08a8e33810a38cc03750298b2e39160358e44a04f07e472150258e6a408e79488aca0430b4478c4465897e119280fc24b008601da80ec24500f9406e03790198eb61d1280bc7590ec53fde3218ff68fe7051c3f95013881a404a80ac4f30905404e1e28539070540467948070a01f166c806c5990c553d863308f609d77026c08c8ebaa0170e1c12885370bcd40263db87e0a00f10341c2500584663e0e2ca81ab1f0539261dc84830b363922801cf070c56166c1dc50018f3a1faa7ffc5950f393ff62a7862508313fee73c85e69ff3165c7384fdb87963f6a7fbc2df0cd93fd610a89ae9fe700b40e94ff1870e3aa471b4fef9d3a3fb67958e0c9fd7002c3bc4eef9dde3a727f4c4590c553f760248037079a3f727f3cdff04d202440a9814f1122387c7f2c36b050d3c9e2dc86af0d3a3c1c793862a9fc704f475ac1191d693cee01b81251e753f86795806e9fbf165c11f85ba9fbb096442280db10753f6e0a380849fb308cc74e873f1faf38c451d49d5881a27527eac6a30c553f4e35485b890371d1c39f878d1c62206a7e8c74d1e5201ca7e7c7210e3e3f3633d86d49f970d1c34386d49d2b149474a4fc98a0e153a71ace35108928ee1e68a3a9f8f01d471c82289f8b023c02982c69ddf1d0c1688eee9f870fac20c421f8eca0eb207dc21f01f53f0622287370ed203e27dfcf770fb93ef621d84669f2f10ec7cb4fbb9d9a01ba7dcc73f00dd3ede29385ba9f6b12547d9c7ef0f713ec63d987329f5f010c11e80769f5b0fbc0504fab8f1a08a27d4c6c7095d3e9e04d811b01f13e9671880849f471d943a880849f43100c2424f9f835608a27cec6250a653e6e2a1838e9f33146c2b54f978976119a353c3b30d4d3e562c881ab1f271cb439b4f918e661ecc1c24f8f802a023a7c5cf8b04513e363ee84669f171e3c39b4f898daa1c6a290c1af0a413e1e1b881a69f0b18847644f8384b208a27c0c40907113dfe02b8251012906b60d680329efb0dc41434f7b88ae1a9a7bbce2f087e3ddc07c4f79824a01ca7bbc0110f353dd621f8ef49ee714e41c34f71870e175440687ba9edf012402f4f6d806e01ba7b5c2691cb13d2e70f82869e7f103440f4ee9888a1fca758c04901093a5e11b8e9c8a43148429f85109bff09a40494a3b8092223612c8086908b0124043483580ae0252419c03d00e120be0a38ebb105b002404248278a860e4a40fc0510709207602b808e9037021c0058228901710241c247f5806e3d2a3f9c03d1d611fa61dd8f3e8f630eec1ea46bf8caa223210dc0670435198e2188a3a8a071954281453d8caa14f229dc6550a75194632886628ca7194c35f438986ee))) (q (q (ReplayFast.packedGroup 6 0x1e660258798a473015c01945358a6a06a291bc2a1041a073a8c8c3cb232148c602192309dd718ac775837f223d48d626b83d6a467010c1238e54a463091c03b522f824238ea916c75f1f4d48ae85783daa40b013c902522980ae20741c8813d08121252902d2050f61489e0aa8ea4a44b0b44781522381b20612910c1b10065487e2ca81ab046617543c782288bb3015c3e885d9101a0eac2e9521d87f6271290dc3b1006548666e08deb242f09a48945215a0460f527d2cfa500bd484e024803707aa1f2c3e487cd1e5238c41688f6d010a017c088813d01a2068a908c21d01461c92907c0230a5e0e4a813c03b204d203e1e291d68f1f1e3c407520d8a0e1532905c233200a38e47bc4fb19f62018a904c7cb1e5247ea903c3c100920f54902d0af00c1480e3e583d69e6b1ec48578f34a403005472c51ff8f62408681087cca3fb00fc8fdc23300e147e6195825ea3ef1ccc446ce311119390e0278e431f621fda89ed13d0e9939061b28e40a3eb04cc1208076a3e704fc0c387710ede1d84718808901060e9400480f8a3e304cc03b51b38b2a46ca8f7c52b0a4618aa7b3c08f1cb204f41288f668bb31f443e4880d0f82125c249813d081202541ca82510a6e17628f6c191103947ae12c9180a3d30efc1de8de0a3cf0a34199879ea3cb05148c44ee3877e17cc1eb42f580d6116c17a8ee2903f0f1c40f51e389ba03748d151e1872e0f742508f9aa3bf0efc1ea51dd8b2e447c78e83b88497149c1258e46a017014471887b32016021a8edc24d00f9424679f805121221ef27dac04f081a3ed41c251d9887e045c07c516d89b60f4a40fc7b31c62014440f8085081245b28ebc04f070d0f7e27183dea3ab038c51b51d3806e048c82a435f811e069c029805506bd47460668418a39f184420251cd8a4e17028e5c14b1039472609191c788d23eee7dd87e6a38b055440e51c39d5e01ba8e0c2ef04a208ba8dfc361050146f635585c0a3770d841048288a157112c27290aaa2cf459c039509ba13608b28dcc037234540de02c9036a36f00f403786710f6146d60ae810ea3671aec2e951b18092411a1ecc4db07b11e660268798a35f1dcc8d6c7cf07a51a5634a806ea357012479c51a986f60ee28d3c057072146960628ec89d8b0af47624ee39dc604324d0c9a7133e10844d051a380920f04872d0e500bd410e00a9042a34301243d1c0370f45467e1c390b107a946761dd919b89ba0f4a8ccc4cb07a5465e06c898ca32b0f1c40f519387820f4a8c8c1471d61463e23b86470d6d4636252834d0da52b3609c807695232b3454a855d1521462e11f9122a31301247d28060a30f0ef426183d2a2f70a54149917a9e5f1a947975185826e0c8a8c1c3c1010d46061e0883b809220ec043517f80762da28bec1370d5a121a8bdc13706d21ab419051798f920f528bbc51b18f920be7178e31079620ba8bac51f1e0d421e024805117912b160289124958303240194abf8e8a01d251cc6a50c96121a519ca33157e28d42128a38957f10a42138ac494672afc519843115812fee1e0808895cf130c1de83d894430f041ea4a1b944228742d38a1a95bb18cc84348318f2a20423d0c7a110612b362b4855f15992b5e1d98ad58cba196c2f24ac980a201245fd4a4180920182331c059072510b65208663085a109c2118adc885b2b5c2168ae68cc710bc331842915a92b1e2b88e78951f2a3c5648ac70ace2b3a564c5650ad22b22547ca93152a158c547517387f645a28b8c58f077e1e6a8b7c13d0812126285fd0bf07ad45b609e84b0a2d7047421f80f8a2d3049489d91679ca6119a8b2c43b077a1e728b1c051070d45861a48270a2bf133c1e94ecb82263b2a8a1cf291c62450c037515d8d76125a8adc13922b3090403e5157803201e28aac2e7042d234e4698074a2a70d94142515182562be28a7c2371dd13e9e21f8fa6a29b0fec7cb514b8ed21f9a8a4c14b011d451e33883d683bb00dc0248845010a383402f8335017607743fa51458f920f4a8a1c001010945062c8822ca27f0f4c3e5913d9e5244ee01e812500dd44e60278384a26f00540108451025e043403b8305090544d636986cd055a183c336513383da153a898c4570215079e01988d503ce0b1a33ec67d0cfe0ee219bc3370ca544be136912d82a6024a895c71f0e3a18f45224e29807e146c714512980ae3962893c60d0c36100a892c3c107aa1d4c04351238b2e16f2890c67b0da13b6e21d8edaa23f112c1dc511d807e08e4038511b877e17dc1ea50b786ee42da88cc6c70bd5445e02791158fee17dc889456b8ad61cac3dd5113a1621ec2888c1231e7a42e2887c34d0da9443626a85f907a1442e1fb900ca213163434685bca20f04bc03e421b8086086a882c29f03fa1e043cb408d82560232881c44b096144061d985baa1ff094471b50fd80a60d7287dc651104a0d4287cc4e51f5143de04b8af8a047408c3e550f58e963ac2879c4dd21ca3c62878d0ed0ce242e2877cecd118943b601b90eb824601ba874c2d11c7d432601b90c8a1cf137471f90e5a15e0f4a871c1352039438617790df88a2043286ec04f1e713e967d28732a1b7047421f846681e31e1c7948591046e1e74039807101e2001411650d98cb21612806c5c10b7619f480650d7841608fc1445073807a046404d806f0e7e) (ReplayFast.packedGroup 6 0x138c829536d823201ba9b5c5ff1d4d1d262f98748a6d315fc1d1480b8f66202c465533587921252830c4c72669107e20f9060a6cf0944846528b89824a2a98ec45726394d960f8829b00354cae095932a83b30cc40ec48d38d22234a053c0a700bd470e1e192f29a9337cc6a490251825164e08a91c326c9110e2c984430f352a062b38a80a6cb045482453638c8a14ca9b0c5570e661ecc954535d95ae3a42123c043048d458602b8393225207b48b04e7da6ba39f29afc0db023602ca770c4e708963b822f1c5e30b094d7600a9148a16b133c99f85f3077e42d28f8d0b1200d091e12391f0896b197c32d84b4a6b7055476153598f9a2b9a9abc6ad0e414d563d9927aa6a70e449a8c57107294d3e20484b909614d362c783c50f354d2e1a086d28c17102489c44498892182a775c6990d4a3baa9a4c0d914614d1e0a08445092d413e023904ea68b163c2d840a7814e1c8a99cd33922514d0e21d929ca6830c540ea533f887e45c2841c2bd210508ae36384e50e3d03de11580f6a67b000c8ec42cd80060b3299dc293052e1854313852d03a94ce61288f9ea66f0bbc1175335881a1252999c0c3058d3e7e2c882351f3d4cc61a18270805b00b40e7532f82c209b441a524b82ba492c087477d90de00ca233c43f08cd16ce2c881bf0efa16ca233c11708cd081615081ce83a308140e844958282111424a421f888a087c83e532d825e4cae228810aa2c320748b09128a65304f441a52cb8b2e4b2a993c057073d4c961328093067e0a12676c119023e049467641c3839a070a991c01b061a0a227f9c0191fe54c8655083970a9d394e729807482bf014c0af531f887e0474234531d82ba0254010810ea6370dec98cc39d10d94c5e1b28326a62b0ecc2de531380aa3d6a988c26501254c3e02b881d029e3d6a986c65d0cbe4c2e02b8394a60b08fc293820b21b2006c149930487b30efc2fc83d8a61309940a98094a60b4c1413082651eaa4c1e1b5820f05114c1672c80930506014c0a98e1e819709a496e912f0b2e17a406582850c460dc4368530384864c0635a85c0a14f429c1ea4d59897a13546ac52ff824a354297ec243249d3dce0d58f72a5f70efc2fb83d0a5f309a497bc5971dbd4bd61de92f3888a1e6a832c43b0b2a4192978c0d71e46002405852ef809e1fda96cc20925b14bb621f843b1a214bae14c82950219385e26584e11c2d4ba604781591eb54b9e0ae808ea5cb04ac0a5924b15f13fa622d8fe8a5c7132c1de9146a5c3451c03752df87460e4a3a4c071077e1d2296ec15501254b6e00e8031039d4b66150801aa5af408c88d52d5863e04a417b4fc58c1e187c2984f5591223f12065c2690b2e3d547b585e905060a1404980cb069a0b8471152d3872a0e7a968c4ff09054b3e32f80cd058d4b363559120a1b3197486c52cb8a863d52964c283050a0b8410b52c78d6a04dc41c4f5787923d5a962c6450a614b0e1b08288a4ff1aec4fd5273a4fe1f227d1c1171f4547967479272a07f096481f4fb587863ed2848c3c7212146ce1e591e4a21b0f248d947f3888a1fca856c037215938a611c8e28a0d30efc88642cd822e41a20b4c2cd02d1497e72b925ea4db1bb49364f3f878e3cfa7dbc23f1f6d140e2ab8502a2c70f1c8b1517d89e645f27bdc14d1ef53dd608d8f74907b1c4441e40c5818a3aaa290c59d0a4121be32f886e92d718fc4b552c18b2a08b24ffc9fd13a21bc44ff52bf86ca0a2295ec39707c14aee35a92a6a57310ec24a52b7827a043a95ac5cd092d4ace3da87f6a56308cc7c5515d897e4572490c9210bc94abe28385731c414ab62fe83d480271d6c00952ab89ae119a954c3bb23ad4a9e228813109094a960a68457254704a408452a1849a395294fc0090ee21d5c059529d898e10341e184949f0314dc7c084b0a5370bac33652998782457a94bc4dd24453d0e7a18384a52b423c3e541a180920682238c47107714a4e70f8288a5230ef425e83d2a3330ef48cc528f809240ba946c00b1e314a2e21d84689dbb0df476e5225a44a1d0a83ec11320f92316462873d0eba41fa944c0d72063044c818480580762012943c6410cd14a161df85f307a943261dd90c8a5071d043e5528184a2426293fc37708760f0c3cd480583f2201293ec3bb05a21f348af527b809e401a8d6c467077a39448d650ef899e44ec09283fb21dd49e60fc803b240d42f61e090bd217149de1e090b8a1eb43d4791506f823e41ba93ac43b20c949ae2fe87b082d349ac0b48adc835b3e3c03c405b86f6016c0d650078786401a939c6d310ce0d0419152718bc20ee2937c6350cf2169c349450383c2172c28150fb859e15a431986fb21f549b631685690ca149ae319829ea4d31c4c172885e902f1cbc40b5267846a315a932c63d0cd1498e1a586d2a4c30d0c17b525f8052005c7fb8e5d03a942ee02090baa07f0f3481f8f82a4bb20343e883d6a4b71ab42415051806e012482880608c9f193c72d525985b619340e482a2a4af190c92b5255a4aa03e271ac73f1c621d1c3c68e34a4af0b7c337500b878e402a92ac3a50109494e35585bca4a320042d8524f8d6a16f2926c37b06fa469243dc87b10ee00ca925c021011d492608f8072a48f04f47d352458b2a1752921c139246149060978076a47f1acc315523d822a01ba91dc1550129)) (q (ReplayFast.packedGroup 6 0x21bc57c5403a8062fb468e902518bd500ea0183c5284a013c3b19429189a035c02f82d10f9a42e463c942b1906313406b838101c60e6c26e8f91146a139463d542b89c217e41ed5429a806509e86191fa8ec72e243b15425878a30045f29401178d508e1e2840d24f61aec3dc87ef0925287622b815d02111d8e50e83771b9a3004027803b2846091403e8e550356044400a915b1b8e04b467e809b087e1c9c3b1905b01f1508e63b9419a83234ca721c03b1c8550861198f72a8370e0407193c18736262a78ac43f022e3c5285bc04f078a42da721c1f91c8549261bb843b135b1efc93d480f93f646344d6456b8a7217bc0fc851b0ad6203a7d8c2411f1b04b403e4e39809e07e47d887f6943b38e450e8d1d189a010411a9249002a3c361208e54943b38e407183812782038c78680dd0b1e0f1450e8c5f283608c403e8e55022200548ad812d011e35cc677813d09a60fec21f8f771f19506e071915b1ae60ffc1fd93bd8482285a50ec23501c63c3406e941b07c6456c1ff93bd0482287450b85f107f6374c2748ddaa77b12e401c804f0912103493d84fb0f6a1ee43de87870f8a1cf47b9843300c609441fd81f11cb22e349de541b81ba038ca0d8c79283f0ffc1fd898ca83b10ec7da541b87023cdc779941b190631ec04785f1081a014c20e8a46a837170c79b8ef307c6320c8c68c7b281b17c435d8a629e1b2fb45e380d9046a09048ad83ff1e1a300a9e0c39b18ee0364a068241142938e671c8d1d007a34cc11c924900a600845f280db009e506c5de80930356507439f87331ef23d1c0318d35022207c49e0541d86ee1ecc3919007013634dc0ae8ceaa8371e243c687b70e8e401c7bc8d371de634d2924cbe5009e0ddc72c825103563dcc3c487b70e4e401c04d8d3725ce33aa71cd4191c723964049804706ee40945f6823924921cfc3d9934d200e3014779815d180610fc5ed4e39807a094408f902517da08e47b98e391e8d50668128c00a047408c9565417a01e4f5a99dd3cd047e4cea8ddc23b2375482601f9209230d46764568f290f964672a0ac1251ef22c6658c8744a8270f1435d84c5081a1262958c59503564ac22e2c3830b8a2b9a809c5f726b2404a9f0d3e100e14b8e97188aca6b31edc9ac5411846a08dc62f540f98f622b469b48e791ce06e4476523f9b9631dc6998d710a36047c91f540d846a35c241bc8370931502e0d592c0a81313fc5755407877e50029f0cf2927c1501612192c2a80700f40208c5ea803408c8cd4b199ca2453258bcb19162e0b1a9ffc6bb15d14b161bf83b10b7a4b142dd53fd8ec21fac24b53a58f924bea5dec2511ee52eee5dd8bbd058d3e6e3008f9a96c7052c9d24b6196c22d8c16353fb84864f3a2e9c80d0ba5030e0618166a36f17dc8db53f98bee429a9fbc6250a9d4fd635a9370a47f08e42c785ef11091a86350923ea28f043c08482fd06060a226c0c2371b01385e26b8e169c0b13647024e758c2e39d2565c6110b412a4e8a3807095232a445678acb0ac22a4a1b6c36d0c4a100a9c7c01b1fe64e3a8ecc20904060b1a416c13f105a4762991c13706ca090c35a83272606496495f41eb847e4c8a0f3c1e703d60b1a991c20b0a4e4c8c8e653f385024fae15793eaa7e3006c7f99101271d4fbe8d4839ea7db17042dd8e4705120a0c2cc9269154216129c6c4e327194fae1568276a01b090c2e086b120194fa617792c0a7cf1aa4279871ca1870eec86153e5848646f29f1c3b309094f863e5919aa7bf3c6c03753dd87824a029edc3cb1f493c862718f20a21744048854d81846636029ecc2331a4105fe0ba817f1f491a5e34b862aa7af1ad42df528194824a0442253d58c360ff2224c4d50e8a394498f440b881611229e9cff70cda18fc0ea53d1868217a29e4c26327914f3e1b38288a79b0a4c14b81cea79711e41ff53c984ce0b1a8b1ce370b96458a9e3ce1f05054f061f184e327814f161bf850b07714f0e42f866d0c8212129e0c283050e0cfc0b3845105f604329dfc361050d4ef602a805306ba0a1a9ddc39707b94d9606b936483df015c101854b03dd4a369468228a77301c479487cb0e7e38c41e087c71d6205e48c9536580ca4d9497853b7847604c47f98af8a76b1ecc39f53b381ba137c9d8c1151d030614740806e9e5b14dc79653af846e1d229d6c7111fed4eae1b38280a753408c94253a787821f2c3e487cd1e5238c41688f6d1d6205c47b74f178d723c5c37286eb13d94e96094819ea257419c3e44a459f9e44ac522860f0da94e8e22e83b8a7430dc4142539f873e0f8296cc23b25b13e6e26483d08cc7150c7cd86630bca248420c86210da12d365a58b4d058d4d163489344a73b38d474e539b8da627ea9ccc6210d6d4e5e0108390a72b40dc20a83949f4b01247d253938cb617aa9c8ce3105a207729c7c30102194e36225881ea71717fc9c15389a24217a29a2c5f126894dde1b29376a70f0e2c21653858cb2196c38f53838782429a3fac3cd00921cfc3a18e3105a2021404387f500bd4e060d480c303494dfe2c785f30b614df62c785f30b5d4dee12c881b903601c29bcc2af04ed4dde11d82888a5314a4324801aa6eb162c2c485070a651fd605d833504b61fd22edc5370bb54dce0918f158d223c529b8c4510262120a7a1c04f1e854dbe27783dca0a7) (ReplayFast.packedGroup 6 0xa5414982431695450e1b2831ca20b090c8a950f5852a0a4c35a81370649439e36a871894fb1e5456e4a05823e2d420b5c12d02d505e63b28fa682e328140bc817114f92816517817514093f8601b85fd214d2eee3e591430f912c261e08037274e2c241e9817f1ed92ed609e9296976700dc9dc4b4d969a1f2493b4b4d9c6238bc416416b856a0ae414a8299020e05ac9754b4b8d560c7a070c0e116a22cf458283c1009243d414a8299027a04fc0a28b41220a2e4a5a2ce3116271f248af4b09806e0f0439f87431c620b4494040e181c22d424c3c3bb21cd03860708b75130e2c1458e902516fd2c068778b8c930f2c1458e84dd115a047c06b86950e8a0efc3b98ba3030a09a499440e196ea2c0415c82ab01c2261c1349129160a035c1e793c0930f0a544c391751725261e4c3813d16822e8c1df811309ba03648d78184930f0f3c15b82b505560ae414a881d16122d145a68bb506ee0eec027808f002a41e45dd859101c22c4c06b8f23130e1cd4079879c968b20741e7821f011e005483c8bb30be6207458482ab0572038406b899296032dd41e782b50572122458081671bfe207458981411696087c5a24b13903a2c2415582b901c2035c4c04b0d806e164c08a80091fc12c26589821f16112c065808b0d25221f2c3ef81212299492e134923f8b2e179a580c29505321144811810f022204bc09e84cb077a1a5458080d7030a1dcc3e791988d2b00f434a4b0d961a132c24483cf05560ae406b80e109f22642910c141088a3ed2810c3bb009e408485c51978072478a8bac457249545c61fd9196a20b115c08750cf8262408a83ac24d00ed3e8e04d8fa2a04711449754f698486082c29391cd0632006a2a3c05706f601a48d3839310de151c9104f5984761ad48e648d58a4a400a3bec05706f601a43be488581ba1e660fc80648eff04543bf477da34e483c3be4783801a45c23bfce2f20ce004482446c98e421c7433386c9058d1af6225840909463da4219463b8832188486744439f861212220c50b0a9d07f6326862a83b341640c240b181620efc0ec81fd178e408c60341fd81ae076407183a31315076605885f3077e076490a8bc683b302c42f983bf043e076490a8c7483b317cc1df858f01ae00e49d483d50f961f443e487cd0fa63ca40cb87570f0e203416887c30eea3c8c032800b001a0134025879d03fa317c0fb82cb25e2044408981d9186d0cb60908c7883b310e42f983bf03b2503c0ae810b046a4fa2165c1b9036a4df20eccb1b163e163c2218441046a16bc2d892c1211a18d428b81d883fb012c0268b1b163e035c2aa81b303fa31e409084d7059507f60d9804b009a2c7458d8b1f01ae4c342aa83bf09ba0b2c0898c370c76102421a84330c620b5c0fe877f0f061e6441582570ca21af42eb42cb83160614167832d1c7902c6058923f180231dc0588dcb115a17bc3a182d10eb208ec08f80371eb24d92058c21f1b72300463b82cb008a015c058811f1ae2371c06b823901c60ffc1fd9415140e3724973813a816300dc1bd806900ae2354986858f1ae2035c08f88ad04721cfc3a18e2f05a21d64071907519fa026c83e80b11b923c0c0dc88850be2374427290690cce425a83ac13112fd3e4e09e8efe859730041658c768c77015c11d91a7072a15c483a42cb846e31dc01b80710e861d6416881b30aaa035c08f904725e2019483f804d0c760b2c8824bc3806e1d22400c52522e91d8e11c87488ba71aec2b5c5d30f750f46105852727d9087e10f8be517864d1410f83d11a3a00ec02783c506ee15ac2ca81ab00fa456c0968d3519d6026c21f8f928ad7091469d43d1843e2f943b1821f268a2f0c1e888010ad634e2400d345043e34721e8cd1d009e0f141bb824116aa2d4411a915b1a6a42ec4008ceb1a7e04b41b380770512005410792e8843f1d8c5e1821f07a24cfc1e28377180e30242ca82451caa00548ad8c0309ae4bec3e591650f3a301421f92e717b547fe3e59284843f4d143b18bc328360f448ff83c506ee4edc6048b07160a1654a018e55002a50c4602821f025a2f6aa18c15f212e4c94a17ce1f280947fe02783c506ee00e4791873505a21f3485c8d7303561c9404d8cff1bae04b48ed4a7b8b360bda1e8cbc30ec64d14a0d85f323fe2fb41e88c03024208d41208a7a87a317cc8ff83c506ee04b41e851ff809e47faa0dd15b1785500e03e93b7848a302299fc0d728350f4660184d707a21f24601933f17b51d8e9a287631ae14d1610d8bc29a9305740494bc39786352463b507588a2082c7f9801b02624d14086826105f20a026a5c30d050135265e18c011a962f0c1c08d3320ea35226a5cbc3180240945e1940303d6352c11b804f01b61e8a9a2d2d90d7e4eda5e1d345178650bc5e3907518f950be9a28bc717864d14a0181eb01c6013c06b8f230e660b443d987cd28612f0e9a29403178650bc88b8c54a8731f343d8542f9786013c0f5943518ad4d16a179344a86f1a3423650e7806e439a9a2d34517c94d5e01e93aea68b4d1401b93af1a754d1688b940303d634e2834c36726ad2006834880126894d669ac927aa86b3ce48579284a8671aa42e05431a50a50ac1e290b9194632d426e9007195613944c84f738b963dca9fec14120fa11149fe542f878a5002a16c1411dd150a6406910ca84b)))) (q (q (q (ReplayFast.packedGroup 6 0x2a7e02d854e953306740744a97952e2a7c5798a9915e1015602a808ea92b01541308094a927368c2f98d98a6bf00e41fd935ea92344cc1ca548f824a42b2a46c81f0e65522e3d890b123294e9e01b93a6a76300dc9d854899c5e1dbc58c4f1b806e3c6a57dc5f50cc22bea2f0c3b3096e21cc2f0834b09d21b3a95ac14508760f0426b874d0f961fac04492b524694c7e2688691263d521e3488edaa7b7457c956c04f1e814a7e7a092aca073051481c929f16314a76839929c9d7705149ed47f780a21fdc2fb8ebaa90b24848904ac78b2e0244134924b158e024c2f48e250b713fc602883c71fe1520e3348e570c7a16e277cd0ed02463be2a40d093232a123c1e9547f88be0ffaa3ec47707fd18be31785630ca1393634186cc904701a472647d9903a023c029841c8d470b949e146338c662b743ec88228d2f1a5c80786a30a4a170234bc5bb0b7a149428f8696a8f700ec02e54798a363752924c37b073d2bbe312861f08b92a761e1924895371c5c27d450f806206c4312861f0a1e4e8a54cc55f15352a5e54b8aef1532156454e4aef8ace158457747af8f5e194254bc5690aba158c54b54778aee39ea420c5c9108151d62e18aa09083194c302881310813b160a39188969b0f045a6400d801a43ca061cec501853e4601b8f909d7742c45104e2d9d7638b48c85473a4f640248a6546d813610fc01c946ca0ff43b43a1875905a2035c08f83fb20fd50a61fd8a3ca4df048446250e5809e43927e6c81f0766402a136c26d01293f261f783ed0219399e3fc88108f5f20c430247a18dea0d443d7926e8d2719e434987a105e10b6e14982db058d0d5e1a58fcc86a715c47e442a586ae0a941a9482586a2209456e4e659cce3992822c14120894c860b7821ea3870ddc8e14d5989ae3562987c1ed2641450e986930e9fff0ddc7ff40fd8a4603f2770c13322852d2e1b38b4a82af055c770526d847e473282ec2d724d92ab60668aac8193032482e4b5981c22d6205ec3c701793d9e1e48f668bb30f242ec507f807241fa840c3b321011efe2ca87bf25dd1eee977853928521eeaa38c683077146368c69263012551be06b87508e771cac39d516789a6459a71cc03b1c713c6e78d90eca8db0fec782906326bd3c162678f049d073a0c7b6546b8072133ca34c0db2345519e3998f38a8cb00dc8618f6ca8c7012412c9182a8c301443638ff18bd2179412885371fe150f61e0943ca8bf0f0c02791f1898647c2a2ec4c5088a508aa2dc3cb1c621e6c006902ea08b41f4265811301ae41129a6c377269920b63e5882d0f91235628f88d4835f00dc86140fd835e152407e54598d524c5480a54578ed60522a2ac3d5215e3dba9e3cf6b00a609a499293c6a8a700dc8534fd7a2363f5c3e44ffb9ed6015c7fd50fd9ed6024487e50e587764392462c039099e036c4625451924209baa27c5e512423c729bdc06f239f1d1c3c690049cbf18948e74ae580a23cea571c66113292ac611b937a813b08cc9e0405980b202741c880cd15f12abe19a8e5e955b128c7e149c193822ab455886f515c92ab636d86e9155d27065708aad0dbe2b8a4dec9bf1382169c4de544d9b42367c2fd8da4a89708dca0a5449807e01c2a23cea923294d061fd8d9aa2ef4d040e94afda2ee317a55bd2ff04e127fe1fd8c78939f0cf41a481a68f2327fc55b879115fa273a55bc6e10dd21b6c55b4afd8df61b943788afca88b0ae43148418a88731d40288c229633131c911475182421d424e9c3fb07fe274a3ded13b024a2c6239ec04f24f61ef439e8f38a8831aec4cc45df8bbe07b4220536d8876130c8b9529d82321a528f8d1f107a53abe01e8eb51d5e4db27d9d0071f664a728d5c7cd05a246aaa1fc11f1d0622b2a1ec4c307a642c479f50158d524052053c039014d50ee98a84829efb09a47be543188ae01ac8d4541b9c5608ba462c3fb118920b63b08e3110594cc6973815d22ea01549988092a2a305348a8540f808e3daa9fcc8590f354fb612693d58d56448a9e0c03700e91436096923083d307a42868550a77304fc8494fad85ca18fc38b866c9e2f18349ea49cf8db2273a288cf1713e103f62cc8510818f031c07e8fac9d5b112c7d48ead1d854bfe72c8349011d31569dc92ff18a94ee6090811f19414ede24e83b8a7531aa4891537d823a01ba584c037161208c49dc5365877643c299fc6410cd94ba60708b84a227444c9544bc3846e2f0a078cf291ea6001c0784f738bfa00fc11c8e29074e429a1c9c05707252e5e3b080f8852f2e740708297163a2c062248b74906704cc80f44498266407214bcb9d01c20a54149829704622dd487a836525f62c145c6831f1696044409480370d1a2ea4037844916810a5e5828b9d007a0a5c59e883316022da43a182d10e7e38c43a3878d148207e45cb8b75200a2e8c2cb933f20162dfa14bcb0116d220cc39f87b30e8e1e3401e806d160a011414b8b7f21524aa429b8b7524963dcc5d14b0181c24ba45805345806e4fe299fc597259639c459e825126530f0442252fb852a0a4c1b28243063943d612190f4a5e308fc105852700354ba612490f4a47304cc8ed429780d20a5c14c837b2471408e0959022a583165c88f5297881a21d2940c23b0639450e14a82930482450a5a2cb45010d46be01c80db2301454e39f91fa9697) (ReplayFast.packedGroup 6 0x1a52a18c65d003a005c2da8b85877219f422991ee957b19fc1c84abb88aa47ba545cabb15152a361ff8dc7151a0fec55dcabb0ad22af213ac9af04ea2772561c601158509d62b489de84db007400b85b504da09d454a845107712a5602180350d1a2c1458e8b8d024a2d4487590250e8a2dfc728943125162e4a13ac6ab0b460a5c15a867b0086007401a80170d1a1b4413a92c1077210e45d48b1d170a2e343e38b5109b2471a136c67b0cb6007400b80150a4616d432291ef152a526c1dc84590d563c7487a834d069609b40e585b70502537c5fc8ccd19e638b46ce54df808631aaa4dc6ab1d1d3dc615d855112412a5632d949b077119fe32f867f29bd2a3654a8a8b08562a32636c3c51ee10d261738348986b53e461a8c6c96a32c045a8436d8c960db28c8c27d2321543e37a8350aa1b400424b4e678b96140c7338604aa1725ac2e055098896120aa83d0370729541613f8c3c9e673ccc04a550384fe31340898c36a3cf02ec8f355018bca07b42f441e983d215441bf8032905b0f0441683d6a9ff165c2f254799bae51e46b954f3a9e6208a1a4c1e3069153f612485c0a82f0924a0b54f7889e19f42424a9387822a4a92dc4f30e4109fe13f811917b54056279925a9f433e8480a45358c8214d28c2c9ef13da1bc44e447498bfa1d22868c3bd098642a611b86c09f4320048684d1b9e521f2c8c34d19846642a22b5c5390ad64bba65ec65f0cba0e3a3e3d4f9023e046476a8cea84ff53e413f811f023233ac76a8cfc8ba7013c80383c30a72174a13fc11904fe53da3a4c237270509fe08c87c71a0e1d2408c811f19d60444679823104fe00f49d78d0484ff1ad498b827f24b24c0a13fc6b506ca461465e82f7068609fa65ec6210c1e1a2c7d0474982321f1c06d803d00e21d0c79482d10f9601940f88cf31a0e1d241ec8d0527f634223e3c0db023200f465e87c70f46011c6798f6b197532f606d811f023233ac01e82311a3653ec68c84c3077a0f4c3e682d11e72011c11b8cbd1ed633e268cc2371a3232f48518cf89a3708c41e091b91ede3e9426d84c30e6a04f479494fb1a363b0c7a98d189a3708dc68d54fb8b2e493aa7cc11929ef049467f54f58b6a0ee2a4fc6b5293d53ce22683b511a953c622584e51d5a11faa77c76d0b7953b62c882350b5d474600e8e548f4b191c1fe476d8d3e1ac476e446588761a4423244a985760ab410c433389524742178c33305e205243b687a4a9d70bdc19054e98b2e520a884c7df0f3a442423450bf897a10ec85f54e788ae04229ecc04f00c2157c95440f3808203ca8d6c4bd087646b2715c58f078208dc12c881b000a0004715908c87a34af41e8519185c2078c1084c49a7b231225cbd191028e111404d8b970e9953961f9839496af103c1ca4b3996724c345ab54e388a60ee2a70c525266616f2a6fc3f123dd537697f8166a01349ec8048f9688030fb420054db899e1b02a6cc0492869535e2fe9278a9ab165c97e54d384723a72a68c167069a17ac2f4850b0aa1533e2899302958f0f8c1f0826922522b1aa11c3a3234d4cce34f862aa5f7165c27c8edf0a010f4611f83d08e0b1c14890529b85ca19aa8bdc2e50e2e4cfa87ac3411e390d261a49332853f18e414f4ac18c824a6a321c64305be0a8a067c0cf158142c67268e8f0b793b8612681390b9f1ad4a1d45c78272476a2e2c40d07560e9c26185c50fde124c2e385cf15ce1f3e85883828b8b10341d387b90f9e171259ec4c5284528165028b01a1ea408c5a08b3d170a2c045ce8ee1163a04648bd8137175217fc4d24ee1967a3b845ba50f5967a2e145ba8b8d21de3b8458e4f1386e23c4a59eced516793b6e2c78a9c967b2e345828615055618a415c840501ce0fec06d898c96032c145ba82950526168c14b8b851dca2e4c5808b1d1696090c87a92fb06ca2ea45c6811102520c7c5a0868d1c5a3b6c1f18b3d0fba47b43d9927b16fd533623b83fc964b16541e287368f7717d43dd4b17856e0ad415582b9162e045c5924b49824604545a454cb8ac6277aa64c6e1148d531e12c94c5807e08cc40d54c3a0161cfa8dac14b1bfd0a6614a829908ae46d2a60c03726fa52fe3a194bd8eb24d7e04d935ea95f012479d539d835608cc9ce52959c621f249484f95a52210ec94a40f3813608d40d58f95295e1c9c3a68789010a03cc8a054bb8af20f8296fc05725bd32e601b8cb89d8f139c0aa8ec68f7f0ddc1e287be9c5738ac8c154b98b4652de14b8b849dc33b8497454b581b64c4aa59c251230552c601e90a8a95f1e1c0d5908f01eb1c9407a9140a95b135426c8d32a957129c78e54a993da27bc36c89f0a94f31fc08f8d3aa94b08dc63554a386fe0ec4a50c5bd0a65527e9f1924ea93b0d04368432da8aa0cb46264c3399da30cc61e811318a5526e3428e4aa93330dc08d8c789d1704847454c33824230ca61ac11b18695156092811f1a6926ae01e89aaa7b308dc9ec53138782515290dc3b72435499e1da83af006531269338c4898e30b0c9894c5d978a31c40fc8c5ca033046c08c8ca69357049489d9019017122ee215888a8b9b22ec43e8032866f173419b49a9935226ac36c89a6a4af15ec92b4a87811e09ba45fc33f02cd22d637686d9150d22be45788bf084222d2a4bc3cd0b1e2ac2578c6590cb61c622c5c5270b15)) (q (ReplayFast.packedGroup 6 0x384c45e8935125e3eb4a6f48bd8ef21bbc6cf837d0a4a0dd41d883af06fe00bc2bd85bd29be25b44b786d912e639ac126830f18d622f4086827e9c2724442bd895492cf1bbc3bc8375069e384c6cf8fed12cd46962bd893892cf384c4b34fed92aa15ec49c86f512693dc6a8b89549c273dc435a86b106fa0ff47094f718d6a2e345c8876c9e0b24f432394cc9cf72dd43b64c559b4609646664b9985d2217a4b3c3b10b71247e1bf837b123e39ec46c495b8942105a377c5550762520c3bc837516ea15545cc86ef0eda255246fc9670ac6256a377c5550ef20dd444385f51b4631543008d9917323c141bf837b0dde0abc170855111be259a62ac3b106fe0dec7b846ef8ef22dd41ba83af003a00bc1b98c550eda469463586ef05f60c3ca1884f128913c169d18f052a420dd42aa8b9927463c1447185370ef20ec47f6855d16ea4cec493895f0bce0b840f191a5038e084a7f6c37527463c14330896c97330ec45cc48e391c63fb44b64f058aaa3c14a8a82e51246157c46c53a38aaa0ec4a4193a32a4315642ab896ca7470d3c3bc83752a424e8aa8ac2e91e094e8e2aa837d12da25544af95150b6e2dd45bc93a2aa4319841ba551b8cb619ec76e429f85920a7a99dc37b1b4614e46cb52c58c7e14c28bfc031003a20644b581ce9fdb15844704f058762252c335863f0b713b4615586150cd51de63bc837507623b445cccb991e0a2b545d24f0586f62e0432e85390bea2592768c77904860ec400e837b258a4bf47828b5126762c145bf8b8d03e2013c83c8b1d1fda43b23bcc375076200747db92fd048616ec2de85130d1a546c7828b51160a45fc5b48b8d09b241e40d58b1d0466048c87688a90e8e1de48e383130f1a07c41d58ed10501546e1d882430b7a196432d8b6d2a365484a8a897312da1b94491552184860074189807704662c82a8fc57b10d9544e33d9514a95b00dc74e8f29017925dea568dc709c234d24aad51312de25b437889228ddf1bbc4a989550dda253a461c8c7117a1bb446146ef8dde25bc37c89768ddf1bcc377896c925f24bc49c86f31269547633d951512e61b944b652e996024ba2a8dc8f711de1b8447855198aea0f82a8ad5150dd21bec4bd497daa321ba437a897caa3325cc36f896eaa2f15ec49a5515925a1b844935513aa2224ac3768926aa231bec37a8976a9df1bec4a954df86ea526e44586ed111d512608694f8a86350c437686f51186066c4935431918e25dc0cd86fb1255394e8908f510af22482234ce5308d14e8e962867b23dd46961d894ee886339ec441442586fa0dec4458431084a21248d28874a63300c400e8025005e140443d52d3887e4d328b1ce310f66458a92ad24907c120ee01b883a91c715742af88e291bf15a446f514b83ca154a7cdc8830b92224a1bacc0d06ea34fc06b80e31091226e1fd889a9773249c44c842912292eae00e8078974f007472a830f00f120b626b882c8e83402c3e4437597720ec40128da51ba230341ba8c83006e4c6c7cd8d7d1f6e37b43a08ce11ed64ebc6f7474187622ee4606837519064c6c6d28f9b1afa3edc6f68555006e0dec6e28bab174e1d0405e4f9b975a2c046d28f9b1e0a37b27cdcbb91ba230341ba8c83006e0dec6e28da5076200943b18239289237bc39f8f6b201633821bac37b1b8a30340278bb91ba20eec6d28375003a3a8c03c821b20f2376c0938d7d1bda42ec6844f058762090ca774eb98aaa4c62709c3fb10e137ee1bd839b10d93156099807897f719142964bb99daa376c1fd8ed507fe21c245dc8bb10f51a56007800b1c5e38c434a45b3846a16ca5c2c2b11d712cae12c8bfa957b30ec08d8c92955301ac228903c952b10fc08d8f04951b04a478f47c787fe0fda34ac13f24a9005e35580168cff452c75a4017802e0f8c5544629877a3e6a136c6011b49005e34a8527074616dc2da86b5151a18a455e865d0396007400b83b90cfa47bc22c84fb257e09b43e394de84db072c35a85b7151a13ec95f94df0d6a007400b867d151a16d4293852304da18a455e8a9509f6395c1dc865d23de11641f6867f087212e401a868d1342471c8f68dd319fe300c7168cd6952b2ca42a64629803a005c3148623152a4e8a55ec695003a005c00a85270b6a0ee433f92d295531a5429383a2951b1a5435a801d002e005429385b5151a50c41dc839f09360e52546c4b9006a1a34a5c8a95170a13aca2a8b8d168210fc8e346958396007400b80150a4e16d434a8a8d15521aac55e82ab056e252c5488e790772126c1c84abd83962a3455486ab0a4e16d4a188b2a9553072c546869515521c4413a4aa995522af45c2c04316392aa634a84b90d6a00d43468abd17262aa45c64abd83962a3413685230a4e16d455e8b290a9a2caea418a909653540473c85e4951b2a3434a86b50086007401a80170a4e16d43468bb91bf631545948b2b170931566e584b909d60ee462a8439238d37ee35a85271ba92ee634a86b5008600d4293868d180e526c5dc8e13157a1cf46fd4abd802e00542da8abd2351526e25c8c7d1bba2aa621d8125238d1a56293869515520f946e54aa98d2a2a3635a80430a4e31f48778dd495171c4c94d46958a4e16d434a86ab29051a5635a83ff039a072c02185a315220f74546829715160fec63c94311ba6130c1de8aa9015e) (ReplayFast.packedGroup 6 0xa2c03c832c851702b408883af005e0a2c08692a510cd0a2e088801d03ff01e43bc40ef815a0ebc088848106fe0df401786b3036a196c7128e6b0d4204245a088cf01de24320dac943015e242a055c0ad05f60dd4493828b03fe11dc49f81b506ea02b417d8927051611dc49f8111075e00bc180810d023202ac44f41198c920a4c088837f06fa0b7415186a124622d0c08c8b2083ff0df43d280ad02220ec400e83e705ea07fc18b80770ef10f9e49f82a7015a1adc32481b483ff24fc0dac0af120d02b60da81b7015a213417d837503fe255437d86fd08f6253a0ffc1b5036e02b4426837503fe11ec145c28b12a507fe0da82fb12aa0dd20dac3e7036e0dd442681ff036a22a437a82fb054e0dfc018801d22ee18fc7b8852c87cf06dc1ba81ff036a22a437a85cc836b06d432181b5036e21341ba888b0de20c6444741b585f60dd40da8955036a06dc056884d06ea11ec14594ef129d0a2e37f86fd12d9077e0ef89590dca254a0efc6fd0dd625ea0dac1df036a2134056847b036e0dd45cc88e10dfe23720ffc659015a075e1bf837d0d420aac42f41b583be213405681d70a2607fc5b4831b036907fe32c837f06fa1a820efc1d703fe242449c81df080e23920efc1b705920a9c1ba81b91af20a2c6bb857512de25a42f881de85170dd42fd896e83ff075c0db80ad109a0a9c1ba86f30c6a1bdc37a837b12fa24144a7856f051606e423c89471af22dac6b7829f127a0f9c347813702721e4c3cb87311a3a317c3c08515204a07fa379c1b706ea1bd445941d7836e02b442682a706ea075c1bf847b0de64d8c4a486fd12bd1bce44a89490dfe25720ebc1b706ea075c4b086f512b9075e1ba82a701d60bec0db88952a223dc20dbc2fb10d102b642682fb054e0dd4018801d015a06dc495831906361bcc0e781d70c8a25ac35b951312451bce17d81b712560a9c18d86f311d506de17d82a706ea22e40db80eb123a51e43488de51246155c2b2891e836f0dd415388b911560bec4638895123a23c446c81b9036e22f2478c5811221231e1ba868d11870bec4aa48bd91d60c5448048b986ea1a3417d89550d1a3fdc17d8923054e00c400e88b9289a08ec8bf81d691730dd4018801d1c2624442c081d4815b0dd405686f5110d22ce2e688e0915735e43488d728b9b101c49a456f86fa0dec4ad40ad909a0bec153837500620074056888f06320c6c2b781d70c8a547435b456f854e0c6c2b788bd10b515be18d91d083a708d46b140ad909a15bc0e983151152173448482a7112a258447281b91ae602b456083fb128102b61be80ad0c820ff2056c8a1015a250244ac37f112922a6153837f115218fc8d2852c915300c400e8ff703aa1736203893883a715bc1538031003a23cc2e688a912c2075c0e98819041625bc2d48da0915300c400e896b1fee073a44ac63f0a6517362b788f3054e1bca2b7c84d054e0dd42b786e906320c6c018801d0c7a17340eb88ef0de7007472a88bc8adf21341538319063600c400e863d0b9a075c35b867b11ee242c2b789630b5222ca2e6c37f0a5a14cc2be92da8adf18f415386b70cf625ca187c64108050bee2b78375075e00bc44388a906120c3c17d8311021a2e9c1d786f3033a1734242917b293517363798779118622ac2e688948de70ebc2418779118e1bcc45c48a98ade47441b282a710b6226ea528da08adf221c2b788f112060a9c1d7802f174e0c4417f8313061a226c08688bd2a0622a22b7c56f1fee537a45ed411125d226e10592da8b5b0cf49e8456f86ea526c2d6811111e20d3c1538375113623e4476830f11fa373469d84e10ade09441348cdd026247cc682456f92060a9c1d8801d06f6179c2bb856f159a22f247ec3750bfe007472a8c77046e216a47cc89b01c60b942d688f112060a9c1ba8031003a19b499f860f0c7e414ca4e88f907c216049e988fd04f6395445e94110be2286c69e80dd181523f6478830f050523e61d895190bc9226e2d688f1120623e444d82e507620ebc017866d0c1e0f842c085750bca52745d383e3027612948a3489b81c60b941538375267e23f469d8dd701b2226a47ec5f11bb234f434880d9114123e61ba8977263123b647685ff0be2373a476cdcd0bf237aa459c1bb1af11a8e2d388ec8b5b038c5d5837529be16b4a8188c71156225437988b90b9b45ec05688b28b5b19645d582a707620ebc018801d004a00bc975810d05ea0bec76e863f0d460cb446388a90b5a1732478c375075e00bc478830f05f60c4408688f906e60b9447d88c2913b2274054890491f734940898cf291f30ec4012833d06820cfc2f4809518aa23ec47f86db11f923c61d8837f004a0dec478837305760cf41a0833f0bd2025462a855311f623fc47c85c91b4523c648182a706ea00c400e82b305560b9491b8967174e23c24b3c01d062601dc732896691e3399447988f10dda23ba4b3c37f06fa0c4c350832d115121264268861015221222d6c031003a075c2d6892f98fe08cc6bc490386ea0a9c443925511cf239c2fd85ff1b95239e6f286011b99235e4ae85ad12dd22f696d8c7f1af206d411988d68ef353e4a4c46ef8c8e100a153c3b10dde1de42dc4201822a33ca0ffc201054e07fa3bcc77916f239ea0dac8e7036a06dc48146ef8ef22de45ba876d06ea259c37787791b3e))) (q (q (ReplayFast.packedGroup 6 0xf8c23b8b5883fb0d9c03b41e986fa3c120eac0ad038a0df4438864708fa1012015c37f06f600ac2a641c580ee02b4018801d004a00bc38a8713117506e638a8713084902b66fd80ad07c601dc2748ed70372160c00e8d25062a01e41bd8d9717f236747c88c6a815b075403b83e10372160c1d885bd015a1c6c92b86031b4102b603b83e3015a1c2c0e241d5876206e418485bd05f200bc1d7830b021a2e9c2c181c7111e0a544268d2f18e6045467c41c786d201da0dcc1b9015a071642a82d7111d06e60dc81c507c215ec92441c5aa3e4c6a0dcc0ad006200740ea83b10b72160c0dc81c51ad506e6056885510c206e443f41c58996223a015c3b1003a00ac012802f06f654040f485e4815b223c0fe80ad038a07f414a888e838b071c26540ad838a464405641c583fa223c0e284610995071610882b105ce071418f80ad00ee1c6c1a5872103fa168c0f18583004a09bc04784a5049d0b9e44781fd0b46160c2be8295852a221a108c0ad03c6160c10842958b56216a0e2c1fd052a0c542d181c50b0600742b7429587620dfc30181c90c9a52820fec0ad111e01dc29683b10a0616e4230871b06961c842de85530862078c2c18025150e3bc420d86c305ce07f41908295094221220fec37f06fa0a4c0fe42e7894a0c0c10883150c72064403b86d705620b9c0b380ed177221942d3c3290d25093e2c1857d049e0c84096813302cd15f600e83030adf01e4127452d815a4644218c0770dae0dfc1bd81b30a5a11840e48887111621840b485550aba10c22a9c6590cb61c6a296c3b10b72140e2c18da08943078c1d88025150e3bc456a834886570cac250896c899721fc2d3888689430cac4b2855912b90cae46f85570aba257a056c3b1015a17a4195888f11262174443888300ee1b6c42b883f0ff21e54281887f08c21c6c445855d15ba21840e4864d0612528a230c57d0a5902b603b80ad0e1e1c34317435584b2333a195c37f06f6452a056c88f00ee160c1d88031003a0094017886910ba221c1aa8461065602b438585e711060f8c43d85cb1b5e132c6db432b90ba221c19580770dae0ec41bf837b111618b416984a10bce07942a885550af215cc32888310aa51286169862d00ee1b5c7e588650f420d4443f87ad255e1e54441855d0ca111862c1886916ea01dc32d837f06fa1b1c362862b08c21c2c25284a11116214443a8173109a4f2c210887086ab223c03b83550c8621b2230c88700ee160c1d78031003a0094017872110f602b4320888308fe21c42e584611b650d5642e8869110e0cac03b80251cb2160c1d883af00620074017856f1dae0d54390887b015a179c44185cb1b5e36dc25e84811b650d5603b86d706f61c2c445862d05a60d543d687951d7219422b7c58306f632fc6938d2b0d2a0f8c2b792968d2b160c6958d2906f650f469346439d9e0dec1cd463f85620b0410c46398c7218b4483462f80620074012802f084b109443d441b86fa0dec20d452d87620dfc321863f038e16f429646038c0623cc35188ee8c07235c2d585a912c1160e34a888f0d9218bc6fd45538aaa221c03b86d706fe0dec43f85830b4e154c2e186028c5f155403b88870dae0f3c1f0857f0b0215e443f888b1106169c733860710ba204413e879510d20b4c317469590aa223c34a82d79116221c1bd8dfb07c20e7c82e882b0e5e20a440985690c5a0b5c03b86d7079e0f8c1f087af0c0e13a42e185a710fe15c47cd870f1f9621a435988648d2b01dc36b86c90aaa221c6fd83cf07c60f8438b870b0aea21a4449869511051b2692a931a8d670b3c194950e8d2b19d419788408d1f0d2c36a464386fe4b120dbc2b9036d173608a8694890304dc80a447986fa538a23bcb49162d0f9e121925286eb0ddc59242e385c62a62199c11b28d90c3e1e1906085f71b5c0da42f58c7a2a2a153c3f1066502f601b80bc851700dc3fa41ffa70a1b220efc3c728c1075e22692d0836f0ac49ca41b5879e01fa08cc1211ded03be2728eac816300fc3b140af82de02c2046d023011902b61bf837b28ed02ae0a38cea8153128c0b34077815a044403b80ef015604640ef80a907fe06d2054c375023206dc05680ab0dbe242405780a9114102be03b8119015624240568ac1015d046608c80770cb2075a08cc0770c7a02b408882a70762007435b82f503fd03be05582fb023203bc4808077015a04441bf837d064239ac32083e6823301dc0568111054e0ebc31e867b2a361adc15593c281df01dc0568111075e03bc5608485023202b4055807701de2b0448480af815e2502077c0ab015a03bc05680ab06ea1bd444e41df875e0df4187848482330dd405680ab02220bec153828b064e0cb41208e6881df2284054890881573fdc03bc375118602b40888375075e00bc05580ef05261924180810d2a3601dc37281df08f21de408c8477114610bc4a1447982222eaa03bc0ad0222007423c831700ed11e617d837505261924a8d892d0dc6246c01780ad02220ebc180810d06fa0dec3bc9503023211dc27388991226105c211891481df0bec077890108f20ffc489842f08422264926891488f30dd417d80ad090211e449686e3123611dc1f3448182220ebc9758b4102262d4223cc67b0cb63b7432383e7815e244a077c37506fa1b9437d86ef015a044400e80ef036a) (ReplayFast.packedGroup 6 0x340c3ca946b19751e565a183cf25d23f9ca1a8d068f272fb428d8c088f0348e4148453f877614fc679476d826641d23b3c3bb0a7f14fc8af47638082431a3a9c3bb23e11cc63548af11f411cbe1c092390dd51c5e6708f7b19b11c4e93992908e1f11541dc470d85220eec85c87cd05a23c945fc459f88aa167c1dc470b887a376237fc24923791bf639e8db0857f0b1415f81631d211a062cb864315aa1a02379c0690c691a0640086808ddf165c7e946eb81c60a441e7839b01b2262a36fc7350eae000a364d0451a0d1b168488c7a8d6717fc3489251246903d60d582350b221e1c07a879c8707195432b83828d47038c06c89928d37408460441df8d8e077c1d98fa90966102409e91391d52424a34ccad71d0d1a56301869288fb091423e469395aa392c1dc468fa0422fb2340c6b50b7119f611d93ce8ae701442b9467984764eaa339c2430d3e448a32ec5fd0cb708dca58465389861b02328c3bb00e21b0439f84b91f99192e1b3836106f6219a00ec01d29e9192600e94f688e3007423841e7803a079a067c01d019d190e00e88228c8300748144639803a4eda31ac01d258118c600e88d4838700740e1462f803a400a316c01d24e1182600e91dc8c07007433e45d1803a447a2e5c01d1c9116ae00e8e448b07007457b43b9803a0ee2019c01d0065156e2c88f9f1db2156a2becd591aa915e612491cc8ae709642ca8c6c8adf165c80545678126014c1a681668ab717f4713454d9f063b649bf443da10a1d4c94242f18b220eec1bb83d30f961f243c3908f22ca38c43d9822d087a424c8ca80bf05e114fe3e587df152914b62cb81de8a0b3e9c3b38f9e85230a445f244cb841e4efa218d48529fd0a46148843088ef013c2258ec309ca14b47d4429185220cae8ad8d24852311dc148832b1a62132c282453b8076013c1bb87c903ca1f2419a87b30caa4aa2296c13d0812021475491388a0b170c85983bb197e34d45a98b4f0835140e32e93928997349423b84a1848211f67b580151ca911de1488d31009e50d469e446184822b3217fc59724962b5429f82fe85230a44218c32b1a623134212c03b284d1016119901085230a442e38d3a84bb123c89c425b80760eec1bb87cb0f9238c43d991631c6e424c9549139240a096c2e8825d017e07dc3ce927508090a4669d8291065606cc6928d310776091421891231c8e165c32285310a0e492c69a8425197d10c61958d311a7a390c69c441ba2be0cd601d804f07760ddc3e587c90f9a38c43d982d11c6e424c954913900c2078419a80bf03ee0aa43cf876b0ff614ec282879d22ca10fc0a442919a6234941488d3b0776038412285971a6a106c212c74107a64a4426a8d3703be34fa20dcb55278e32fa148cd351a620eec148915f0f9238c48428d3c8523349465f82911a791016154843f28ad0fa63e487cd0f660b449ec43b186821c2489043af8072156a1bfc4bd227d0df612c91ae86a3013c71887b323063c2c954432b9a4a34c40278351065634e462690ad2022445469e82371a76165c97e832c86570d441958d31189a0df469d90c31ea50df669281eb1a390dee82f8f3286f308fc978926d041609a46a5437380720b5a1a8cd250436347219bc44b21f10cbe0d582350b22426c7cf4329899e0ca2195c03718990ca606d90e4862b42bc94843098bfe3ada17fc01d0b2e01a4a798f2685cf036c26191a2817701241e0803b240e4c4c1ea912503e607dc3e587c9032e1e1c718808501760cd439481ab046a16448a085b10b5e19e431a85170fb60de439283e9211d08168ec820485af01241e087c90f9a38c41688087010a29047b7825504a602ec7a442b58bfa52d2148c3cf051f087c69841e5851e0a44391417b83ca15cc73c4177a24616f4140859b0d1d05ce3008eb2828f051c1e5811d1c6505c60b8817b02ee05cc50442b387e20fcc81e8a9e852b192c78840b9887e33da05ad0df06024dc2001c0b9000602d2149cf3d2855093e00e8f1d28e21b42108c3bb233d07f64f9856713ed07a65478e791521075601e827f00e9071e1bb843b1eb9071608a8fd1277106e66da81f91ad102b62fb8de480ef0da43904031a5524ed474e402f8776207c8bc402b83c6179a012c12d20e9007603b802f015a1b5c3888707003a009401582d3006219240e28893065e06e41a841c58a6e0dfc2aa88e30656072429841b98f523b043d68795003a0cbc01582d3004a02b401786d70ca2182431886530b9207a2018c02f015a1c1c4498861003a0cbc01582d3004a1b5c443855d104900ae01780ad0e22222a012c02f015a1c444458887006200ac44180250372007401780ad0e0e224c4308855065e43ea0dcc65d015a0dfc1be857907c24ba434d4025805e02b4383801d0cba19241bf837d052618ac34080250ce61b5c1bd81b910423b0444983370ca651d442e41b9815a1974324837f06fa0a4c3158699003a0b4c36b86510c622924438402b805e02b4383802a806300bc05687070aaa00ae0158882805f0f8c6fd4025865e0ca4487401d90d2071c05681c510e2191c0ea884d03fa007403c837f06fa0c4442d8211004a00bc1b982bf0c561a84524402f86220c3415982e10eda4b6c7324025815a00740188025005e06e2108c1d5005e0ebc05682ff021a07f400e807905560ad41b987150d5a)) (q (ReplayFast.packedGroup 6 0x204c3d6853f009e13b441288299f9a519a412c06107762cc4599841b1949208e27388218896013ca468f388a7f01841dd8b1f163631fc64080bb08ee14fa409c7a10b12013c79c87f98e660b448b194388f431c2c1c0808d0dd601843fc87a118451fe63d68381011a1bac03087f9079e0e6c63c84cf13ba275c2fc84ed19051fe63d68381011a1bac03092c7079e31fc1cd85f313b914ee29d8ca28feb00ec027806106ee444c3d886550f9214ec0f280bb19450d4602780611c620d448498fdb10ce04f49958c3684bb38c43d9825d21251ebea2f85888f432c043d047ad811a162403087a98e7a31ea3d0cb211fce3202392cb01164e3f9c656469b8dfa2f32328c5f913d5162604680d28a7f17fc641408da33a0232178c03700a20ddc39f8f290f6607948eb8655017900c601b805106ee3a74018873f1e5219540f280bc811b023417890ef1ae50bc6385808d1aee14fc1c0829105e235e42c492c71ae916260468d770e1650f429f42f185e20184a0842f1811a2dac5b394ad007a0bc229fcb6d16a20e041488bed19863f9c6bd853f1ae64324118859506ca1c4c14282891aea161e132815f1c3d14fe1c0829117da013c03090c9282235e496387531ae9123e7c085e6884b0eec1ea92050f9207c471890ff05010c26103820f06f502360468425007e08cc34d408d811a0e0418442ff8bf23862046c2ff011a1c2c11983cf07020e7412189ba85ff0234385803f07760f3c6f28239223a02c4853873f1bce239c71887b31bd20bfc66d8f6b1efa301c023853e85ff0eec36090930ca246542478ddc811b0234212803f04660bc61dd86c100e21cfc71890930f66465424790a722c60bc4605408d8e162c04046872505fe0eec1e783810f42013c1cd89dd219208c43d692c70f520f4c4eb87c90f9a1ecc16891d71c1a14dc0f885870b123eb414447a98f52517c6f147ad86e21aa4279943321822ad439047a98bf213246f047a196020bfc1e78c0b160e0e6c4ee85f9181a04dc7d0472597b2517c9638cd8811b1c2c3d084250119171639280a300bd02365808797011a428c7b58fe7008e1d4c587408d87761ea45888c1d0bf2307c279808d17c2171460c8155011e011c94e45c587760ddc26185c522560f4a3d4c03f077608e405886c1162a12e4261808d18362f8c0aa808f008e41ca3d2c2690a063f9a3d0c42517b11e5e01f8d188e5f023413f4717a87a2f3a386c3bb27c11c2e0308c6b1ac610945fc46fd8b8a0eec26783d30f920ddc93a46a780c23994864469b8776536c601468f8776194a305c60b1195195e2c683b88a7f07c47f743afa8020a42184d19d05210bc63288c048447401c65541e183c2366a108c5ff09922a4a0f0d0ef01d903d63538ede81db018463540d380c22f1a042d46b18c50186042915b00c102165fc83810dd61e5c0308067010a1cf46ce4085a2a21744273814d019221ca030c38100c203d404286eb014f049c7d740859b36021403083810dd63ebc0938796810b01841c08085014e0a4403d869a814f029c04280610a7e39f4093901f19b9029e030853f024e407c042946b181102161c0870d02de14fc05380ed1cfa333493587cd05a21f2c2fe837700a24494a45865717f22dcc01c83af00be484404240a780c214fc73e8ccd03664a645fc8b7716e60dca042c03900a20eec1bb83d5158a084490293130f921f3412a81e103f6034c71882d1055202143b58149235a42fc11180a68343046c11a899a80c31e5c1c086eb1cfa01840d08cd680c31a3c17881a107021bac3cb8127203a39f466e87971cfa2f64030928506124a4438b8cde80c300ec02787cd05a201840f88241257d1a3e0d0879707021bf434782908dfb39f466142f18f2e0e043758e7d0342333212dc0391d7506861c086eb00a21e5c09386fd203a068412d870b0aaa03ac1e78381073a2764178946b1b150bc6028927926c2393a12dc797024e40742aa80eb0bfa084412d926b0f96065c2fe87a517d9096e93587cd05a215541e78381073a42844ec41a18f2e049c37e901d03420bc46eb8797024e4074604816f07762e7c6bc8deb1736096c1ec83d3252237b425c90cd1bbd0bc60d08797024e1bf480e8dd703421e5c09386fd203a0bc43cb870b824e500a178c5c302de0eec6bc853b07a64a4426a8ddf1ef637b20d0c2f103421c2a178c1a128d61e820d0c797024e1cbc0d08c0302de1e5c0768235099e0bc20d0c1a1171e2e2c05d85ff1bb63dec116c73d1ba5068601d85c302de01441dd83770a760f4c25c81a10f0e164411a81ab211e1d8c116843920e11cbe3cb8bed1ae600e45b58b6705ae0c249488d7d1ef635d237ecbf90e5e1bf4a3594d91b651bf63cb8bf90e5e51ac5be8b7b1ace02ec2ff8da51ef61bf2178c1ab05e11cbe3978da08f2f1e5c8ad80f48f4b146ca76479799e61e7c07a915b0f2d1e8621e8c0a8f2f1e5c07a838105221e846ce922719991e8639e8bf88f2f03d492180510f2e0eec1bb80f31ac51e5e3cb879f82de0e04375479787020a4407a915b247236823b3d2c7180903d61c086eb0a7e33fc60187970ece03d41238d7281eb00e40278b91171a0eec1bb90b301e603d46ea8cd70f963f9c9428dd88f2f14fc3cad2391bad1d9e6cd853f87021bac397853f0ece34145ed87952166091c6774795809e) (ReplayFast.packedGroup 6 0x49ac3d883d30bfe12e41a890a3185a30c40a8c15706e24e1419b8ec30456054433393c9259e151488c435198561c946544329a55a00ba169cf4107a62344851915f185102fe1698334805f01841c08291017e0aa45e784e700c20e0414880df01da02fc15480d3179e102c225828d080a00ba154d43d05510b4e84781f583ea464c3e48e310f66424c24891948553037c0768753008e3dac1c341f5891a122c0fa414980c24a6464f40bf887a0d4406980df07020a4403083bb06ee2c0c57f8bcd07d2164426792990f961f443e4879d214a1f5c71887b3065210e45e08e37212646545eb814d04a6095420480bf0bfe1a4425b81490d721dac380870305a60aa221ec35101da037c1c0829100c2102e5df90a3179d10162ff8bd686a3034c03083bb06ee3e545e640d3887a01441c0829100c21014069835108161cf4069435181da2d4406f83810522001403083cf0b2e08fc9d48fb71fbe462c6418c7d073a14ac291869d0c0224cc3498c7b06a21f243144405887a0184069840528d6328a202c0df00c20eec2cb8c790a2a101426a900b228914562cb8741252110f607680df07020a440028061087a03b45a8800501be0e041488061185e2cbc1348f6b1bfe02448978053112247647f2443d847e032c611440b99563ce422584e729190fa6030871681bf018464083e907020a4420580df087a0e1a205c0610a5a102c94287c9178e4d5428a440b881614b629692850f9a0b4486e806106ee2f3485a86fd17822a345e7452d80c20eec65193db17a5102e03083bb17a6013c39e8f391956202c39943e988160fa4002852d0a4e14ec076823f041650cc1c380050a4e01841e78381190617e479685728a770014296852707020a4406980ed047e440429d806107760ddc63c90850b2a1d343a78e310e2642943db87c918f630dc89c9193029a4d3a29dc3e9070d14b61f480610a5a445c63e452d80c22f4403087f7177d0fa6002838105220fa498280ec8a2b01841dd87c90f66182c63d441b8b361c3a1f4c3e900c231f4030911719010fa61c0829107d200140308bd1260a2f121f4c38105220fa420d806107762f545e785391196446c20487ce883701848098bd487d30e0414883e900c20eec5ea8bcf0a7217dc88d91150fa2011c406923b04a249121f4c0610d362f52042c5fd26b100160028061010a317a111c3f1082d0216002808500c20eec1c083e92166390c813873305a238c43d987cd227210241119093027a14b429d841b196632ac651828d1e8a145220dc08507d2409c3998e31044638dc12883bb0f66475c29b923f083514ee04283e924fa409a296c08507d2409c399822307760b443e6825d07a5088e1f480850776409c39987b3227210248eb853705a21f34859804f000a018420d927b22be1464296853b2496088c6518337196914ee6158c29066e30c2296c08507d20e041e78555074207e47fa45198c023a9a28ac29102e632d220dc08507d2390c002840b80c23202202cc7b0a5a320a1f4c00501a50c3e1878c36870f0184611432989da3f32146cec3066e04f420481f5a88e424a06fc06118fd0016042828d070e0014856811d26ca00dc02783bb06ee517c267915f21ca1f241f480df01aa38c40f28f3522262b1484981f50caa2aba002c387051a013c00283290b2e402ca33432987020a340428329222e00144c3829128be36349638d90800b0e1c1c08085051a00dc1948405130e517c148840b083600146c5441b870e0a341948085077611dc22584e7005e17f43008d9488170ad46c74405810a0a3488b83291b26517c0024387810a0a34a47828d010a42b450281110702445c1948387130e0a44202840b0b2e106c85192fd1989106e66086f31acd102e14686a7080a0e041468085065242b4502911702220e1c4c3829128be428c0028cc8880b0e041468085065240448568a05222e04441c389870522517c1188d69198e032c11b8d8e870f0e046c68d6d19962dc44c3945f05223644273815521a652541ad836b1ea90a36877828c866b0eec3a687b50f965202146c329010a2fc42028bf3000a0cd45fa400587760ddc2fe926b046e16443e587c9214e1e740cb878701e21ecc00280011cc616bc8a08387070a19dc28c8515051a19542054405865202148c3875320261f2c0008bf71e521a3c7a9823129f62fd219ac3bb07024b1c1d74329810a1014877838106520cd408f829108364c8c601441b87020cd408f829104fe02143cb8601065236946cd84f327e90cd604287970c0217dc194803f070201bc79487cb066a302ca6a8c02866b366c6d28da3230e1aa4a788d9c865302147b98c08811b53ec605408580c202342c480851aee00ec19a832919410cd63d680851aee16241c0808d0dd61c2c03083bb0896139c19a8caf214630b440f84770f9245b465843358076013c03083bb1e72036c39987b32272102446591eb1859021619a8589011a01843d080850f42018419a808d0836162402783810dd6139c409882918cd106e030808d066a1ebc63243358f5a16241c0808d0dd605bc3d088130836208c03083bb163e2c6c63c8c81066a14b41e984d51905106e40987a10f5a16241c0808d0dd605bc03083bb0a7e1fd4412841b22da17fc29d441b80c20eec59a8b370836329a412c08d07021bac0b785890f42))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bda0b9c0490782165c18a8c7d1ce2094494a80868197032c0128dba8197109421e83bb019605cc2cb82690bd2140c92585a3052e009422785451b7a1b2c184837b048646fa227c0251b7d05ce065844f004a36f485192f904660a446e28e9d0ce205ca065c03f077a12f488886c1052208c4065444f804a2ffa21ec02518e910960128dbb004a43bc21244338092393a212cbc9184a51ac6434315862a393a205d4dd011d101606c843287d300a428743d9a7f62ad438d43c7804a36e21ddc0251b2d0ed63de8d74871308cc329435b9cf217aa19ac07f10ed0a3612183610509028e133835b050900c696a9316804b08742cb803125fa0092018c031043a11f40028cd500620874122912300ce391c32292e90b2e147c34a800500a24bf422480a31b8d00c610e8031000a165c97e8025051a0874018859725fa0094105823f239a4bc418682810a4e4f947fb85e31fe10a361bc8cd4844301440028cfd180209746e44031800a31dc10e859725fa009412192e9000a00c414683890e7e38c43d9833519aa09a49258503213e1514110931d0d960ed219ac21d0b2e4bf41e38051212638dc09e825125f60cd422b848e866b01440028334876b192c1848280871347f46b8428d843a165c97e802525d200141dd8cd51ae200fc8059152806308742cb92fd004a090c974800507b200c466a82692496140c84f854507d208860028d331ae2300484e8dc88063009497480050b2e0f1c028828d1ae200fc110873f1c621ecc8498e37006204f4128935d25f6179c29b8389081212c41da8453070d0fa63658309237e0dea018d093015600140188d46851b00146a28d83051a343a1ecc21d0b2e4bf401292e9000a0eec66a8dc70ade1cfc600803726fa33f21ddcad51fcd0e1e2cf8e951c8d0e0e3b98b1886a3093492740ab828a02aa1a4c5130ddd0cd6699902f1b910bc62ba842c85a7167c34942a9897e3272146c03f2055009601280051b8d097601b814684434df48758cea80630144002902f27723442012c0250062165ca61913a804b08740188005004a372a051cc011a6651bc6e440258146112402883c7000a00946008d331ae201047d181f919fa46cc3208dc8804b01441e3800518ee010c01240318b4600c410e8243000a33540659418843b00146cc40258eda34cc0128fa319f907d6091916683cb3f14577845d0c2614c20f0c7072241052635c8ff0817f51442f34031817e0e049cf8030817f052405f80051b99055e80b8fa6829305240ab82451ff5055e56380a282930e040a4939f02ad077e5948fc5005e1b420d7ca7314e2158c53a417f936a26cc2b189b682af00141c0807b073a3fd4030c0611801052605180bf87024e7a05ec3ff13fe267a051c00518ed023636384e9096501866d681f91ac9017e15582b704324f32018c00519a900be15d8e7912410016002802f035e0232002c02f011a3a5c017808d006e00141dd838100c2028c7b68e9d00be02fc11883d302fe0a446d080311bca082c1b2828104a246ba018c08d00c2028c05f802f1d3a0eec02f83d5006e3db41e9804f00620ddc88b86011bd637b423b8ddf066a07d412e879d0e6608842e240a3805e00dc027800503660eec1bb873f0e863ca43d981e505a21f2c1c191d71c1a0f542af80bc80bf00bc74e8f6d006e013c1bb87c90f9a38c41688e3700be0874051872280c300bc046803721860524046802f1eda00c403083bb017e33740ab82d10f9a0f4c25c8ba10e5e529a0abc08d009e00bc00280611c1a07c49bb94a6817f02340178e9d04623db4088803107761ad405f82d10f9a0f4c25c943a829302340178e9d04623db40888031077602fc16887cd07a612e42e78da0817f4374046c02f029202346048351011a30240ab85ff181a052401883bb06ee0a3405f8c0482af0234604865b005d02365fc81490062001411f8f59011a1fdc6034149805e0524604815726ae302a0eecf2923fd055e0a48c0917b22c1c582802f07022fe411b8157180e3f9c154829082af05240ef8c0882932f640188005079e05246058bf9047e087c9828c072236055c2fb85390fa204443b3880d28b24434606414997b22c1c5828643089e11348f78fdf17f100c6017800503660d240a482d303ba00c46eb41dd85a60d240a48b8f171600bc00281b3077607841788dd90fee1fe46ea81dd24da38c43e483d90d56376a178c00503c208fc1698349029200bc0d983bb070e3754178820b24da149c7b6910102224e3ca7c438786920524169800503c2165c1c0802f16120a4411f803706ca109430083e71bb500c611b901100610d467158c0a869300bc0f08149006e0b4c66b834906a2375c1c383e9275e37621f4cdff029653e21c3cb91079e4ba485687e91baa17cc7f38dd886a30d241698cd702920784002823f260a032c6ea91171bb10d2601781490702261c14842d3805e052409282d2829305246014329834a06a41a4828485a7519401742a9807a1c32115ccd909e605420efc65d005d055e8db802e829343bc01740ed956e396206fc6b529f9034e12493d6805f1e7c1dd802f01da034c19483d309722084154806118f5034e07682a9005e034c06f806107760ca43d883d3029217fc25c81df2532329a076c2a9005e013c06980ed16a2037c2e18381052201841dd82d30652) (ReplayFast.packedGroup 6 0x4f5407e85970a56086434f8017061a527456a802b039e1794315802300520acc0d141e385c2078a133cc33134508660dc801f04924f540da852b25360cd481e90f500fe52a46d241b9836a007c12493d501fa165c7ef918b06ca4ba456a852b06260bd427e81b9203e30cc4d28387134e1be44d141b5803e09249ea84f7003e01ec00f8249036a4f541c341b5803e09242cb85bb036a007c12493d50b2e099c34f801700be2b5410c91ef207a0fc4a1182a88693133425f8d448553165c154894b055a4b341e342a983fa44842548d9f0956123a133c3a313c2275c37b89c68433497c48b41b5803e09249ea84f7003e01ec0da41db89c235642648d4e836b007c07e859715aa4ba47ef852b037209249ea852d036a08642cb801f04924f547ef918b0222076c07e8ad525d214ac0dc85150a21076e124912110ce3a6c13341b5803e09249ea8387003e4ba42cb8ad51fbe19cc8f7852d122e40f41fa824927aa513c07e852b0372462c0ed81b5180237241a482a9097e343c7168ce486930d2428841b5836a245c288912104ce07c42c18519071a2b0a296c01f1fbe14ac12493d50cd1146663e8cdb20a2301a1bfcc831bb60dfc6f143498692448228ac51504fe2af228ac21909aa132473f95048433406413f8c4683c712a431f82191c46078c2f644ab895612fc26a8daa895736c42648da8889f12ac227450f93ee27ec36c89f8899f1e441c344b3939227ac37489f0868f0d9418f83470d0e00c2255c49113f61b744fc44918df21b9c4fe448f93d627b42b489b080630d94018444f889e27ba136c26d1ba100b600c802c805712a4170802a891b1e446d241fd83fa123437d86e913f912364fb86e513f50e1e1c38dd088fb540474f85e888ef06bc6cf443d93ba532c4ec442f9fd246a21a6c34d049d07f64e589cd0dc227420bfc17f03fa15a42b289f4878f540413785e8871f1c843618fd4805718fc10c8e23005506e603581b8819700dc06542a999260aa464a41af835e0e3c2b48a80871f2a142b28a8287132804535842f14dd0e1e6418de326da376a133c267213e0d04140434984ce427c1a0828484db385c2be401f84da009400f8db886770b64156833b067339cc19342d9864a0c8c16c8e72803f09b400f8c00819701241e58a410e96021a00fc26d1b32007c23e826d01961124320833919fa3b2c699433984da335218ac59706a109b600f85c7004a09b419c8d6e84db009419c8bff0672007c2d18297049a0c541a493ed004a0e1c6dd87811b7e09b444487cd05a222121c3c339003e168c14b824d062a0d242cb80670c820094224847d1c8e2ca4148839d0c720e1c6868ecb19c50e1e26b89d68673168c14b8315003e093419c83498b2e019c1dc845315aa0e1a19cc01f0b2e019c18a83b90b3e09342d1829722461ac434985490bca129c1d1838e862b009419c831517fd0ce601283151b760c5400f80251b2e112423e82911b7a334c0a290bc862b007c065c067207a4fb412685971c8e448ca2786b10a861524298401f803e032c6b841db84d2123441a909f037b0d3489040a5809200ec0d582331d3a1d1c39f87431c6a1dec39182d104a2426411981ab007606f4052947a8197007c1e3801f18ee076c065801f1ff20944600939d19a9076e065801f259636620dccfe92079032e065801f00c208540b6c3a3135d032e00f8c77003e3004119801f242e372c0fc803f0672335200fc01f019653546b1401f803e0e245fc40bf827a3aba00fc1b9087a06e406585a3052e165c18a85551ff21a042a194ff12420d2400f8e85072a05b4a6a8251007600942cb85c3017e2204427886303b6078c32a853d10a61fec0fb91e72302308218ac477077a032c55481b900760c541c48c5d18463b1461b431583720c5223bc1b90196535410a8c5d10a618d4637439181b646820dcc1b901960094a6a8d968713535406541b98712032ca6a84770b460a5c01285970b8606e42aa8ff90a8653fc4908349003e2204742886304de0e5432a81db03c605b429e8853109e1fec0fb8ccd23ce08cc8d043498b2e2b541dc860910021bba0dcc0cb29aa11dc10a81b903f2214c31a823303f23a741a483911e520f0428987cb0dde146467341b9891e214c0dc80c1258e34b2247c6351bb911de06594d508ee0ef42478233069307e401d90a707220d24136448f8b460a5c3408d9e88ef08cc06594d50b460a5c34080690c6a06e47774389877a00ec1c443919fd63fba0d1c3a3072105ce06d91b88197032c6b980cb21de317a065c477180605cc904817308ee00fc0658597091e0f0402484910aaa07e493c8e4f20a246247f786010e660b44088813d046238c43e693292326094425c81750bce152c6e992f704da35541b281a28923374c6cd84911baa150ca7f86c7119912461e0803f23261b043e487cd274e08c471882d12652290412881f11ff20a041b28d50891f11dc065848f08ee366a184c2510611123e90b8cd6891b09a432188350956427a0d1c1a322aa0a02245d13d108911de8778172889f27ac37689ec884b12b41ca4309807e06ac1198e9d0d820c243a3417382e631e21d3c409092505ce0b980cb062b485c6354309874e3eaa0b9c0cb178e165c61183c1009205cc63d830918fa39c41288b448613012493c8e4f0c021ccc6418e312966)) (q (ReplayFast.packedGroup 6 0x176440687c10a6e3d5c1ca83ab074d065601886d7003e0d9488281c9260a498c32c930d073a06520a3c01f028e373a0e4d10504ca09848dd8f54828f007c0a392390dae368c640824306ca441493182331372270c37489be828f00c4580801f1b4635ec8dd93052286379c1ce860113b900c60188d99247200c40a38d9c836f2bac9a58ab2828f00c46358147003e00c46d186bb077a33342fc80a4828f00c436b85a3052e00946b140318892007c067803081a7180417f40cf8dae1ad497e813704860d9498b8e4d1fee1e42052c59504b240143c785d680ff17e493f403180621b5c5808025003e01fa018c365003e47a417d80a507ae1f247188031178e308ca318c808063007c36b8b01004a0bec8f480a507ae1f2c79487c91c6247f401840a58486007c36b8b01004a17e46f08dd919be302c6408d7b007601240a38d0702524794052823311d21ba447a407f98ee30046b88cd51fb2373a018cd7b198628ec5f6402580f6009435a824900fe00c40128527003e3a3c27b81cf019d01fe1248031003e0094747807f05ea034a03fcda51d1e00ac0fe4031804a1ad4012823f0062149c978830d00fe082c7f990d90a52440434f8f69271e06dc6e281cf0b0a162c2a0838b0f8e18aa0dbc005036e32720e1c037180101fe018823f0a4e007c0128e8f039e01fa0dbccd50442371a018c0250d6a00c20cacaab159e1b9456940318062007c6e88def077e0dfa018c025032a007c17a8e8f00610656012801f1d1e08fc03f8e7727e6252a085cdcb0bea373a03fc07f09ee1442012c579004903f60028d9681a713dc067c27d1b49016e10e8d96806313dc13e40298da61b34156860f0cd500960128249003e00a4927813727c642c4943805b06ca00c202dc2490b820e6400f920d064e1e440e48a911c06386c707943d19d100a60128249005200c62e0852b073a27844ee802d138e4a6c0db402d8dea3692014c2490b82007c90688330a560d941ce80290da600b475e84ce805b1b4c1b2802d0f222a446f4402d86ca24a49bc866a804b20cc01283a31979009612485c10a564c5400f8025249e04dc9f190b1076e403c2cd848307de4a1c991848d06c60d640ca92a3206e0bdc0e18324804b09242e0852b0a46007c06783b7201e009402d836306b240dc018802c80b7009400f80cf1c9a09242e0852b0cd21232018ce2129ca160a012c0cf0b3609242e0852b201e0edc291801f06ca00a4012803112520734150913304ee40dc1ca83f300b500b600f934b04921704295929b262a36942278195033626a461a810902160be401640cf849216f2014c3650b820ab43358029050249641a384ce80530ab415e83651cde133a012c1c1041238848ec81cb019e541a00fc029004a03f400f80d306f2365a13ec27d092227dc37189fa84fb27c44f686e113d502d609880b484eb0f142b54267846a1532015ce570055092e32f8294841b08d42ad41b5856e06d20f4c4532099078628f94e083a30dc492d41b5858231c20bdd49d03c5034e0f080d3003e03f4936830d25e1034e00f80fd004a00a429085270b460cd42cb82490af2034c37f910115aa06d40bd81cf01fa00a41cd801f0b16092c2d18025066a0ffc0f481d10d9607f46fc8dfd21de32420f4c09f0821073e7fb885f041a006a0bdc01f01fa149c37f859701a605ec012802903d2371427b81ce83d303f400f85790a4e1bfc133857703d1099e2cb843083d303f400f85270492440437f859701a615e4125801b1fe60c64180810d04ea07a427e81b904cd09d60de847c83d3067c41e81a482f7007c86b80fd81fa1aac13a85a3004a00a419a80fd03d20bd400f839d1b7e10f42cb85230a560b4c49b89331d12157446d817b126109d601280291b2e007c11f81e9004a00a407e8597073a36fc13a835b0b5a09f49c4427583d200a407e82e1224209d40bd827d0bd509d6014802501fa07a417a827483d30e1c0f48025005203f41ce89c7055239dc4ef89dd087a0cf21c3c029003e07a411f839d004a36fc1ad80fd1cee10f21adc01b10322a3a0e7c07f039d0d261a5809283d3009401481e91b2d0cf637d8e0283d307a4014802501fa39dc6df839d005205ec4ee89df0aba276a0f4c02500520e7407e85b703d10cd614b8bae84c7165c03382d283d30a041318e5703d236fa170c2bb06820cf41ad42b3a4ce0fda154c39d13b226bc4ee85651b4d09d61ce82751b7d03f607e81e180520eea0dbc9e113be27743768da481fb462c00f4029803e168c01482a9296e150ca7f867b0b2e248456a852701fa07840db86c703a216147fb863d20862d5c31541e18b2e150c49094ff15aa149c7fc80fd2242078438287090bc60e3c10681d10826541a154c0290b2e007c29385b884db130c6ce42198c9e11fa0edc8151b4900a6014801f0b2e076c06941e38b5a0f1a0edc01f0a5600a407e85a303b6078ca5b8f0683c70e8c435903c83b7165c56a41cf939227b437d89ea837309b40ed83491c0a351a055c0ab19b234dc09f8d00815702ac65f8141197500a600f82490b2e00a42dd41b58b2e2b542e086b1266500a601494b9003e0e8c65e886b207a068e2298aba8057206472e801a8053007c12493d509ee06e40da801f04924f542cb94b9005216fc34f830d293a078c00d4029803e06e4a5c81b50492) (ReplayFast.packedGroup 6 0x539a1f8c59105b10f1e1e383d7824e45621b4c3691a790eee1e792e9065a0eac1dd43d3874603748ea43c7866632ea1ddd46b24de32fa1dbc11b172d0eae1d584a118150eae1e783ab078e0eec00282e1076e0f4c6e183f11bfe09a4048880520be132c6df43d389ae015c90b881d25ce04f4683922d245d0ede00282e1079e0edc6e183f1100a36fc12093c6876f0eec26b92171bc20f4c6f58245076e01f21e9cde1087606ac894825123d2117c1e782350b223e2c27c8878878f0f1c1eb90d4878f39f41d583cf078e0f4c1f883f3003e37fc6828ddf027a10fc25e8fb487e711246f543f19b86007c90c43d3878e39f41e98f6b07af00548fa43d39b8647a46838377009e42ea1e3ce7d0702485c894881d1a0e094409e84490a0a48621d5c00504360eaa1ddcd3d242e0a421dbc12d0d910eae6bd92171add0e9e8e591c5186e31ec2ca92f48733150c21285ea871f00fc8e791fa870f0efc7ec8233268a336a1bfc3c1077a338488c8cd886f3094488c4369a3c6337a1b1c03719ba08dc2fe8e991fc10d6e35d8f66865b117c1ad816f065a43bc4628bc686833da41a0435b800a43bc5e38c75189a0d6c8e5946b18450d6e1998c3686b32f647158c08868f472c0a58dff1b850d0611d926d0a4e082c9f8433d8d160ee219dc137089620e42738e870d410cd6969873e865f10ec7ff4325a12a3d3218cc4c31bc10c360028dba86031a7c2de42cf8cc2146c57942cb881a4ffa160ce2b1b450aa61e0889b214d02fe22280be839300946be418986420c8c12482a2816f0b04873405b800e3682006c75f245d001e6ce82a90392001c6d28d991a4a130c1de805b1b36003402b8bf901ba0f4c3e587c90f9a1f4c0cb87570f0e1f041688775016e33cc0a08495268e062420486b9069e469c1ca83a30aea1ab438d40b781ba01940408b7316ee00e479c800b0012012c0268301027a062416786ad24864a9c6b183f9065e0b2c05b430180ce11441dc858d106a4704996400d9b3a3664261830c800f07246ce8d99077a349421d8bf922be1f2484a8007001907266d282a91b320c040e48d9a861b2fe41de8ccd23560f4a180cbf906020c2673e833319e50c065fc82ffa8d6333217dc67f22990be611b8fe085eb405c75a42a99b3a36646358bf9046e0aa2170d30d17010b661e189ac85a71ef46eb42c18e420d0438c42a99a363a7214bc0db01b22fa214ad06b0fb101de279813706d201dc29a917c84fb04948a6415782ae4d7a03bc4f30d5a01da110c3b90413177c1ca41f5a6be418c8a641d7887607d20e4c4f3026e0da4356938103521c8417580e6838700dc8e441b99a6e33645d98c04836f418c235419583f22a8a070c1b51ea900c601886d7032a038403f410b848a1ad497e9303248604e416c833b14f501fe03f8dc9032a06dc36b8031021506de00f807f006234dc63d8de11a02045401e8292832b01fc6e4801f00fe00c46f085f90dae13f40dc89ea80ff01fc0ca86d7006213340db801f1b9e1aec00f8dcf07924ff40858cfc836f01fc6cc80310dae13f40ca84cd00fe007c12181c3036e1aec6e741b78dae06dc575834f1d1e498c8c2950b0501070e12180310dae13f40ca84cd00fe007c6e78dc70d760f240e190b102424ff453f812d19f9070e00f8dc70dae13f463b81230876373c1e486bb099a1b5c2ca8c01038643b48e3873f0dea1e6c4ab934b1231065603f80311a65051e72686cd0d0a0ee2070c4ff1dc101fe018807f0dae13fc0a3407f81c201fc018801f0bf2320469e8da3048a302c82291071a0d038601886d709fa03840a3c4c913d5038601886d709fa01fc00f85f9077a132436b8c811bb234f46d182450876302c03e90b1022212cc43c9109069e035c79840cf80ae1aec1de84c9032901fe03f80cf077a132400f80e11b461aec00283d71b2e1f2402b814681c30ef426480310dae007c07086bb041106563e48147839217643e082510a6e20d48b7839481c334f46058037032901fe2fc8601019e01a403f803101c21b5c00f8d3d1b462e946f38c0b161a341c35a93030262075c31840cf8062033c0a386bb09921b5c00f8221199a34944f58145101d088635d84c900621b5c104c01f048642c4a0441cba4ba3d5a0a3c4c9003e051a0cac11f25c1051e1de8d3d19be0f5c0a2811f1775042e27f93f4819f17e4300807f0062038436b801f19be368c6f3801f174a1ad42bc92fd260635ec2cd8e950466075c3f981311a0d01fe01886d709fa01fc264865080ff00c400f83bd1a7a37648788c0a806300c400f80cf00fe3672018c07f00623722069c1ab04663f1a018c07f247231ec018807f01a636746ba8243046626fa069c0310b460a5c03f81951b3900c603f8031003e17e40698db71c2a4c1488284d51b220c2460d407f80fe3664085801f019d042e03f8d9902162c0403f8147006236e40e58c010f76372a085c10b00fe051c35d803100ae08242558da9087616547b3421d80ae3d9a104c0570d761b5c00f93092735073e121930682172c0403f81470062007c6cc810b019e072e9828d710792371c21d81531b720ddc91c910518ee09449584153a286083ca02407f828e00c436b801f0bf201fc369934b1d1e498c0a98835226a0e6c5678ad10de22aaa03fc07f028d072602b85f909920f2435d87d10f92))) (q (q (ReplayFast.packedGroup 6 0xe8c17c40f180fe02fc00280f103ba370ca03829083bb01fc05f80f103ba34f41298281a3d25002129c253103909d601b84dd04ea094c8f490a884eb00dc41a82510b2208dc7a987470e8609863c682d12519094e06e84dd027a05749d88d0683bb01fc05f80f103ba015c1e7825304864c0c7ac86b525fa4c5428f859b008a151c9b48571072a21bc125921b08fe06c427f82612755094e00282e1260607b602b80690c62103c9a891a683bb01fc05f80f102ef0efc5e194011a7503c600283cf04aa47a40bb83471b8637846838153016237ac6f780f111da13249014177800a05dc5e182811b8105de058815304aa0f3c0bb8ddf1bda461c47680ce82ef472c0ee81ec817f37641df80bf280234d205fc0051b7647148e5881d1ba602fc67f407f98f2094c03f8c7d189a32042fb83cf07a501fe1e78c8104a631340578c7f04ea01fc64186a924da087c63a824326060d9c28f80450a8e4da42bd81770e3509d61e78c4d015e31fc67a80dd04ea17e464184e501c628d4981857b20d109d61e7821f18ea31340578c7f00ae2c8403493030c62038c2079351146d094e640825318fa17dc13a829285f3450c1c991a705620abc7fe427580d2112c32b8274852731ec63e85f7077e0f3c1d184c315ce4d643e48c750f820e9c1d4922884eb47147638c750d7209d2129c25305034c141b28243026e4c0c35a93070671094e63f825518f632042f9935904a631d212ac13706ca139c8694253990217cc8e28c7b15ce033c64180b189e60dc402b91c522864c243338fce804b029c19e802504a602c412a8cdb25ae32fa12ac03723c6094c7eb8d3884a700dc1b440b1867a00dc0588cd7197e2f0c66e93031eb2144c6618847023e07c414993fb19c102c619e80370162478c69a8f5903933f6468e40b180920efc2aa8037039202c42f983bf250a094c3e487cd16a62d3c9c841c9a1e634ea056d0f31a690096053833d0682072401280ad19be00dc963831928d102b66f38cdf07820be46f54025877e07241e780a706820cf401b83a3015a009466d85f72236429c3e582311e523db4088945919c219841c38cc30056277a012c3cf25d202b41c38243258e04dca2c8025006e09546bb40ad806e0f1c05691df0f9238c401b83bf214e08c490381f1265209441b28280815b17cc05641c9879e4ba40538341067a072466f83cf25d23d946f583f307e237ba0e4c341067a0eec0e483f307e233821f9c3cf258e01fa0e4c3cf1fb24b1c03f81c907e313cc09b873087770cf401b83bb078f4ebc66e43bb867a00dc1d5c0db23d50d0666b8dd906823f5c6ea434199ae0cf46ec83ab0aaa2e2c5c78cd71fb235cc1458f6d06821de21d5cdd91c56375a19ecc2306fa3202199c03923d50b562fb82d4865b1d8c3da40298052278a191c44b081e128c31786af08fd0b56915879884ab17dca5a4253a74e288206ac2371fde46842c8881b04aa094c16a80d51c7905ce26181728613478c14842ff806e461c26186c104621f3416887c91c6200dc9ee42f39f964794355832283db09fc7b640a7814e07b45fc418780761f2c3e687d30f0e0b443ba8f9f04a2061a0f6c0a703da0cb4184926f1a4909c67eb8d9e83db029c17f41e7a106015c986806904e20abc0f6839510de079a07ac251027a03d202dc3cf0bfe016a133cf290ec24cf4875422f82ba2072106c595298d081e344833c8343165454e418781ba3c648278184824f0ddc1f841178b2208dc7a9881b0e7e0944718903b01e904360fc8f9881c3119c8319030814f0cb40d083bf01c204340538595024e39f45ed811704a248048fa40a7865a0684070810d17b20efc2ca8259014e2f6c08b81278892302208bc43f0482091c0998bed035608d408d8424814f2f6412c85c3014e049c5f6901d1812099c106868d180e0d941208323050a0a24179820704ed04361df83cf17ca043410f8bff0b2a207409e818717b6045c1dd4187821a0f3c10f8bff2252094402b8be525ce30140c383ab1811061e21d8595077e09040968faf17da048421e410d97ca2f641df8595021a10fc09f811716561d343b090a5002203e2086cbe517b20ccc604824502422f6c19982590b2a135c096850d004e2fb40d5810d180a10ec0a292b528b61f7c3c3876f0f924a2c955822f030e50ac31b85a6821b09642ca845729ce043409e82ef28362caa199c2590b2a135c1df85f31dc620b43e587c917b61e1c71883f3025a021c5958c05001604f499b913081c3068419683cf25d20fd41e38e7d089247d4120824702660054047813d21aa4c241b283bf0b2a0ccc6828ba11bbe0a24070811b097a083c7bb93a51bc90cce2ca8e5904a217cc1998411046a3e7c3c687850fa21ffc2d884631dc50cce2ca8e5904a243541df8333086110f60d58235084910c66778d01035608d421d8425914e3e2a208c11b19dd0fd61968fb124de0ccc67543bb9eee2c4a1d5c2451f19068619683cf25d20eac1dd8c0b003e30241fa841117b60904123813303422fb2208c3cf25d20cb41d583bb18160f5c1facbd917ca2d345ed850d17da00145ff83cf003e30241e082410b2208d43598c0d07ea150c93b87cb0f921e1c1f98f9f06f230121facc09180e03ac3c985fd154d0fce21d945a87770cb41dd83cf25d20eac1e3d46b078d0536093814d22ae) (ReplayFast.packedGroup 6 0x2c400f8da118d603f40538d9b00b2333444d8e9d1e521f2c9b591871b4a3674761935b027a05746928201010901661e7801f1b4231ac01b8b7716e6478c69280591ac602fc02d85ff1b4a031c2fe8d9e818f139c2258fa9081e0f3c9748521067502fe6358037055101661e7801f0176016402d40b1803603f405883cf017e0e8c8b040bf818e006c05f8da1014e366c29380de818f006c6b1801b0162368c63580fd04663a743a3878d177a44a205fc01b1b462f0c63540b18162006c6668da318d60b046d082710366006c6668c6b014e366c5bb8b730aaa149c1458e9d046250cc05f8da48163006c6668da318d63f646b140598176534c2ff873f1b4a38c402c4025874640b200dc025014e300c8ad8025003600145ff401b804a029c60183cf25d2006c90b8025079e4ba40538c0300362f1c5ec80b1180e00f41e7801f0e923022058c025178e2f641e083cf25d2029c601801b016250045f240b1879e007c60482370b22150c5ec83c1007a206c12885e7076602c4602821109023032058c3cf003e302411b84e702a24e2c606401b978e2c1c1e78c0b0162301c2fb80c701e630240788be500364b8c602401ba5be0e8c297801b234d03ce60580af17ca03c68e281dc818f302c0588c070bee0efc5e380c701e248545f240f197b2302c60385f7077e03c45f6823f0b2a09643b3813728b2303426481ca81e32f641df820c818f2f1c1ac8c0a8163302c0588c0901e2031c5e3823302a62f94456811f0e8e1d143c68773177a2ed441a40b19816031c02b83cf015e17cc2c78be50162472c8e28c0d17b6301422284c906b5031e1df8bc717b2031c2ca8259298a03c67ac8bec818f0d645e34029888a3eca013d1d905110096053802500520f3c013801f004a029c063915b1bad035687b8762818f009401380a722b6031c69a9217232e335a063c039242e335c1e080c7029a0b9c6e940c7a42e335c02480c7043635ca063ccff046a03cc1208858815b17741ca4027804a029c0138029a2b60c32013c3cf25d2009401380a722b600a46eb90790032091498692391a6a035c1e783ff01c633444c58991074613e4280807f83d21a5a014cdd9103a04f489482510be6477c3e587d30f0e1dd47cf8d7300863ebc08891f51a6a334471d4027804a029c0138029000a334a014c30d000a370c03f8dc121c600a41484027804a029c03f80ad018e337c66e90e301b632fc26e9243048a330c16a8cdb021604bc9208027002a2be498193f525762ab49a940c7818e00e41e080d501ba3e948c0813d027e09646838deb025e2be4122802681ab0eac69e40c7a1c63a8c6f58035075502b666b837d1bb101fe8ad8cd729b23762014c0dd0665009603f8029000a00dc1e78025003e031c6e080ad21a236f2056c269214602b2063c025242e01fa056c29109ba0374823904f287d021606e84dd1d0501fe0148005006e0f3c012801f018e021403f830919a5021666e91e31a7501fe06380a7004a00a4056803701aa021465f8cdb09ba17f403f40d5806e150c06a8cbf09ba08dc7a986c10e8e1d0c794878d05a21f2c78c936b00164d9c1bf40d5846e03541e080370d82130c0dc40d5806e3a745d993830e7e17fc7188d3f06f24ca2063c0a7004a00a40568037079e007c97480c719ba035466d8363046e3d4c3468fe11e520ef43e58cd926d63c4c67040d5879e007c66e80371ea63ca43e5936b230e08ac67040c7814e009401480ad079e007c7b280c701aa05cc6ef40d5879e007c6f283c109ce0d9490986011bda1ab478940c7879e009400f8b9f17360f0401492e90aaa02fc6f684f302a20bfc6ef40bf878200dc26d916d017e1b02056c03719ae0f0402480ad07820f3c00f8dd7046e4e2c3608ddb0986045c6e940bf84660b5a042c037056a021402483c1006e478c5ae8b5f01a902161e08037223a08e439f8bb327061b0471885ff09863ac46af90cb1aad01fe94183da80b30f0499480f51d6100a61e7802525d200a402c8269189a001463a883500ae0f3c00f8c7f19ea037403f8c7d074617f41c991a707b614dc20487d10f9a1cac16887c3021a019421a8c5f03e2198433c8c8280ff04f40028c750a8617ac1ca86b9081212b463d83bd106e466202cc3cf003e31fc90b87a5214631d463e808518f500a66118029232e3132014c0a7004a308c02483c1079e007c63f8c7900524a7c63e4029805206cc58d8b1f0aaa016463d84c306e6464a02cc0290aaa0f3c00f8c7f03662c6c58f92e909ce054464185ff06e63a9a014c3cf003e31fc58d8b1f25d2317c01d94d7017631f42ff8c8309e605441738c7a804b029c1e792e9004a01fc05f80f100b200146e18dbf22361f2c7948f6d022200dc1e783bf0bee429c118839d018e37041d78dbf1b860954a2c8dbd1b8a198435d802913bd031e0028bc31b85016602c83cf000a094c69e82e1074609d41c991a7241e37ac00d828080b30a4c00282e1079e0e8c1c991a7241e05dc00d877d0d6a073406384510262016422141cd8d6a090c1df80371a7234dc2fb83d528a6033c261823325c234fc68e811128660d9c0e68326818f0efc8cd87cb1e52540c7b6401b80ae01a4225840f08360ee42cc85df201e388441a86af09460c8c10c85cb018e092c90d80450486006a0bbc17705270f3c129c25503bb)) (q (ReplayFast.packedGroup 6 0x134c07a44118766513a0dac2af0369103e563801e880b0f7400f43f587c6007a1f9c3e1003d071e1e181c683c307842dd43f19dca080e7ee816281634e8433e820301610f6e772817287b3180c35b43d3a82a3802058d3eb01610f3ea25832a81ab163c01e80d4826b13d409a4355a29a1f743f090650eb2004405941c9814a07240528c4c82eb52bc5fc40a5840205d41aa80a51dca0f4c1e743d589ea3e1a1e9c3ff0f7a3014572812507f6036c6de899f131a06649dd43cf9ae63f6460143b58bea198435d89f7226a27ea052cee5014a482c1da42cf8d220b3c28d926515e9029676b8d73079a37546e98ddb0bea02921abc71f06ae1c821e0c9f724ca27e21d7c0db10750d560ba8201075e27fc1ff83c106aa4af463e4355878e10ec1aa8c83178e2cf463a43c79dca31ea1e0c9ff18be0f8c25c84f5178e012401d81f901b60ef603187390f8a10dc3308c82871f1b7c0314355897613d44f2420182ea05cc10c920b032d074e01b8fa482eb05d476a845f03a607260e48be482eb117c0e9838f043103561e68ab0814b1aec052408782a60ebc1aa915b02de038c6b18175009203742e18273025e0f3462a83c1010e225c09e80d50e9905d6100915b02de038c6b1812f0b86036412c827314060f040a28175077a2ff21e0c12f207e0f0411882ef2482006486f43bd89c628921aac20102de038c0b78ef302ca0d5406e80ab13010d5606c8981028a04fc5ef4201877a05bc2e180e301b2080413983548403036409783cd08c2006401a8af921be04f4177820107830f342ca82590356506c04442019f4a08021aac35513090efe5fc8ecb19e50ef616a8ecb02c5085610d818682db138c9fa4005842a00140b643af875e054a0e5d0b1039502de11f84ef0d5250cc2de852b0b3602dc55a866f05ca4fca1d7c3af18450eee5e383a780920e9c718928f18f50ebe5e38049079a22341d343aba10e0e9c9c68c74874f1ccc7918bc6845b138ca84415383a634d40a981d3032e300c95e8ee5045a36ea0e9c15303a60e9c95e81dc874f07747798d311a6e1cf45f241d383a63b540c441d382a6074c7798bc7074e1ea463a43a7872e3b9a030c44506ee163c16c4005800a01821cec00525d90d5600283548733001455e4387800a38421bfc00516150df60028b4686f3001464d4373800a32621b4c0051a990d8e0028bca86b700146284359800a30ea1a3c00519390d0e002860486830014303433f800a305219ec0051be90cee0028e08867300147034337800a3252199c0051a8d0cae0028c10865300145c14327800a2e1a191c0051b990c660028dc8861b00146e84309800a335217fc00517110be60028dce85e7001470542e7800a305a16bc0051a250b560028cfc8583001468a42bf800a345a15ac00519e10aa60028d10852700145ee4291800a342a145c00518250a060028df684ef00146f84275800a303a138c0051afd09b60028df284af00146424253800a2ec2115c00517cd08660028d70842300146c2420d800a3622100c00517dd07de0028d8683db00145b741e9800a325a0f3c0051645074e0028c27039a2f2a0a9c1e703a607a40a98d9a83d330a40e68bcc83cf079c1958c4c839b01241e681cc83cf3b540e9c1d3032d07760028d3283a706240b941cda3ee3ce20e5c02b037317d47b041b195da25440a341539a6a3b5c6ea821b1ae6335c6018ddb0082036c02485f50cc2054c3ca4197800a371a0c4d15b030f00146cc4177800a372a0b9c00518ed058e0028c0082a707e428d80630e7615b20a8c0051b7105360d88032826b0dc486093850651045e12093ce821b0ffc56c410b89e6069207ec60d0c3214cc86c40f587f61012079c6a909e611fa05fc0bf09ed03c622b83b881bf177c1dc40cf855e0622063c6c71dbe17ac1d9838b1f5102fe12182f30d560f649f240bb808a00ca053c44b057e139419b8ec30d8e105420781631dd6029a058c277057a039c4e740a7867e1c72042c2652259019682d818480b70e6c4e9405987460ffc55c401b84d2015c1cc8834800f10ec3df400580362fe400d8059014e366c921801b000e02140328d63000a365c6ce83cf003e368402d8ae70f961e1c99c408580ca006c00380a71b36016403392271a4a02140028d9700ae112c1e7801f1b422de497488051b3e150c1ca840f1dda02c49b58da50d8e139435286650e3102c626e80dd0f961f340c387870f8604447cf86bd1efd019600d8ccd01fa001c02c80a71b360194042d2431ac5019602483c1079e007c6d0806716f22ddc5b992e9007602ec879805b0bfe349422585d11b4a04d42738fa90b3a103c84040078036029c6cd80592486006c07e801b1ac602140538d9b00b2001c6d080850036368c0538d9b00b20f3c97480651b3a09b491c8d2501ba0b546cf904519e604bc9fa84ff016220d49968af9068600640f340b1825e1144354848527ea015c55691a7072a15c4126943280cb006c0428da3014e366c02c92271a4a037426e83cf25d22de416a8d9f03da093498040079b460f3ca49928500ca3674067800680cb4a143e682d10f961e1c0cb87c91ac600ec1df8b7716e6489c69290f301ba0134025878300ca07dc0e994ed1f3e4dfc28b851d04a2095c33b88350e5205743ed844719e5021600d8ccd18aa46ba02cc01b079e) (ReplayFast.packedGroup 6 0x114432080e3000a007c2cb83ff1b3602e61f3824309f6104472383dd0ae20e7ca749386800300046ce40b589f60fd2056c3ff131a021e1fd8dd8807f03440c08a0b151205f45364005807e00140128da2800b021c05c803f027e00141df80e301b2061c27193bb01590016043803f017204fc0608005077d02b622584e31d0e03042e8859d16ea04bc9218f21045a420432380ef07de3f242998da5016a0c1426f8a271432293473081bb1ad500162e8812f01c6112c921800509c63c8411691370d5a191c3348e5b146612bc056839e827f00fc06c8bf904b6367205cc0b9007f021c8ad803e8233302c7658d068163009417c403f816200fc078c025190102c6043915b0161035633083cb018f10340c540b1807e31fc01f8173007e038c04380b1178e3b2c61b40b1816231d406383bb0262433c0358451077216742718f212a121a648408bc706da1ab47e480dd060a320c26f8e60818f0e5c5e383df074d02c61c083ab0d89021e0588bf901ba021a05cc03f18d5029662f80eb18fa029464140b18162375c05880e3052e507a058c03f0722300c63c80dd043635cc07182350482260a053c0e322e102962fd82ce810727fc4c640738c72179201fc03f2362302201fc0a5016200fc0788bf8807f035405281190162045401f808301e208dc03981c50e8e1cfc5ff878d0b9a20bc8468c0504a20f7c271823b018e0e5c6068c0709be17ec5524083817202c201fc11901aa02940588115010202e40788b0517da00fc88e902b0e8e1cfc5ff8803105e020c60280eb180e1e4c43e80a729da17ec60640b9827e03c405c8c0281070e5c09f811500da150c4139411008e01cc39f8e31105e020c12885eb01e2478460240b181622f6a08cc0a5004a341c60580f1822a00dc9ef40a581aa02940d991b1028a050c7798c02814b03540f580a500d646c40a28bed180622b422b84e307be1d1c39f80f108861e342c68c07073e3e7c71482510bf6031c60640a5807a038c22f83ff01b243ac3a287730e861d6409184d302860fec8b981190472285c5038439014907ae01291b11815073610b8a9683170e143dc87c50869050e09184d301b222b41fd89ab0e8a1dcc728818b030a422423682c9053e050c3d540d5a362058a052c097014902c606c8f62814b134c0c28303256d0226a698f2b086500960e6802517f100061fd812101b21d4400080d92071021e071934107fe2632012c0a501c607ac2aa802508a60ebc218808707b60f3404080d904b20354604823f0162138c0448c0d00562b8a044c44b047e00f4a1990ab0a560fe472d84b1027a02243a6875720624fd45ed40b1847e170c05b90b1005602c20f5c453075e10c404381eb01aa3d6460441eb875e301a0a2cc05023e22b40a283830e8900961ed80a503d615540124453875e300c05283db0723038c1ff91708417082c978926d0b164eb41ee41eb875e10c414581eb072110c6043843123620f6a227c0dd09a63be2223c19701c6507a19cc4df09a60ce21c8c3910645110e1cb881f17fd10c604383db08622fb2180c243060110c601f811f26f510960ee80491a623cec79c873d1a6a1ccc9c68d3687b7021c7ee80a517c90ebe7ee80868723035404342d388b2116c8f7910083a7390c1484087839a021a0e5c0db140d072674a900c810f074c052808708be038c1ff917117c906c63ef9437063d021e04080871805029605280810362072c1e685c318aa122c0528bf883733eec7cb40b1980e30340dc8c04814b02940d894af039502962e183db016206c40b7808100da029411f816307a23b5c8588c050362072c1e68c07181a16541fd81250d7617d44b883ac8363170c0e480810396117c1ff81b084034d7c15441c981620f6c2e182010392086c11f83d11dae00ac8588c7b18fa06e464142018162080403d8172840302c40b78081089208020e9c21b178d0726058816f010211240e441cb8b860204058816f02a601b405283db03a60b4c0e58c55079a0ebc5fc41cb8b8608fc0f58ed51dae37540e58dda85a7074c1ed82039daa374a0e9c16f0102080c0a940b1810205bc058806d02a6117c2e183ff087a06c61398c55243902c605883db1bbe31fc2188ed505a502c60e980b10361074e63580b1816205bc04080a504164dda058c0b118d606c62128bf8816306c40b78081014a10c41ed85c303a602c43de8ddd1bc617bc3488661078102c611d84f50161074e0d8858f02de0204052843107b60f342e18c7b18fa10ec25d85ef0476074c641802b0d221aec330870110861e744ba8e8f12f1074e25d8b0108be13d409a894d022227fc1d641b182de02040a981b1046e0e445fc41b1888602040b78153014a10c411d80cb005606c46ea8ddb0bde3d7a0d8c36507b60f342e184f1026e39040d280d1027a074c60381b11819032e79b93a12182300c12881f1019506c635d84c50cc206c2221c08102de054c1ed8425180910c60c38431087b04cc8ac4431864605cc0b18425806e525a1edcee507b5106e1fd935f20c611b21edc41b07b611240c3441b9dca058c0c383db026602040b7806d02a6117c1e691f5064600642c783ff254a0fec16a843f26be046c3aa88b10f35016622f832301d608640bb851b07f601621f8c51b007607e42d943db87e20f6a16cc37705b1105601c90c481eb)))) (q (q (q (ReplayFast.packedGroup 6 0x5c2cb8ad50ce6027a060c243224500160778d9b005e007400280c1021b090c72340c1803a007c1f085970ae253fc49083010da100160778d9b003a00bca74800501de165c0008dd500a20304890909f0bca02b4723827902fd03062cb91230b723f1406086d1027d00be000810d00390016077801d0b2e00147db8d9a800b007407783ff00020434002869f0b2e0924723802f002e2b543588523013e366a09ac5970bca2484966409fa6ee2c048dd80a3038247643159037013e104c159410d9dae007a077c001003a3b5400f401d821a0004772801d01de368200ec135003a03bc7d88c091bbe0edc6824135821a00040778ed51bad043619180ef803a0434000813300fa09040a181351dae3694348814507c20e5c7728ac91b2e03bc6ce41459ac62fe41f88d9e828700740868001026601f41208ed51b3504fe3c88dda81cf039c0cf4135a466007208cc43f07f606dc9af410d82320074000813303120ffc0cb8219030e0fec12083d7021a0b5208cc2150039043608d823514f1032e39e815080b3091c02c8196814b530414840898c264e62028c7fd1ea101268709140803b000400e8ee50002007476a8049014a01446028dd315ca36f2028c3cb0112014479f840d0f721fbc08c873d180502265ff94af1b750126052801d026a4af402481751b350126044813f00910226086800102de009436b8371011237746ea84bb13d6272415288170685022608681430196022460284bb1805032e0a28089811252bc0008d731ba608ec065414587fe301460183cb07f60494a0a8adb127616941d6410d800213d40a28049980e37946ee8dd51bd201240864145800213d409fc13f02873024a578dd6827f04fc33085fb028602244fb83c11cae039434892d91ae5050e1ff8c030d220fec570926515bd04fe6ed94af181904d600e812f9daa000208cc4bb0876071c249858d029104361fd8f390fc61192052cc6b18fe00740008ed518f22f1c02480a518ea03bc1e340a5800200747728001003a4af45e38ed518f231fc63d84bb0232029457e80eb09ea0fec086411998f6000495e8c7d1daa31e425d804900022c7406d803907f60edc61b823b26ee04a40f88135077903be2c881c680bf184c7ce401d82c605cc7b2832280030094000801d1a79010e98f8cea803b010c000801d00be03bc692405f800234940008d3b00be34d400e821b07fe0fec68e823517ca036c07193bc81df019c2cb83b907c20f8c12280ef16a2391c89185250a3e15fc2b8826305121c5420840ef80ce165c1dc821b07c20f8c1229079073e391c8918015015a0e542f289210e0e52aa058c0db17d500760008d25000200740588597189a2f9468e823303563a7439f87431c6a0b4412884330bce34e42a1900b1a6102c600e8001008634ec6268be51a3a534c3a182d1086634e495e8424803b00045a880b1023234ec2cb918b047e3f7c56a868d003a33ac09780ef189a2f9469b804904b904be21f8001189a04745f28d3f006e13448e3401d80d60b4c00e411980be000469a40b18002168c0588c4c80bf0004692915b004a000469e805f00023bcc0ee405f80be04640398597016104660008ceb17ca38b469b40b180022f947b28d3a80e701ac22883b880bf000462640438002077201fc5971c8e0c6c2dc40338b2e00bc0ef80058492448a000c025000a000408c4005800a165c00f803300ce0ee456a8073089611e41ff824d27da391c891864501c6010c0f082ab0cda00fc2f2857107c1010e8918e470b2e019c1dc8ad529d200fc2f280ad0436010c02f81a2815b19142838530807f127401f4073800a165c0198067077202c40568073049a4fb472384fb082215c420240738b2e019c03983b8815b00cc002801f0162038c2cb8067077202b41ff812f09f6104405c84050aea088c216412f800a4fb401940ad8b2e007c03383b9089a02b420880b9082e04bc238847505e21012097c5970b7202d62b883f2816300142cb803300ce0ee405a83ff049a4fb4723912309f653a4208802f01c602c205ac005062a00ca039c47307e900fe253842c806700040198c33027600142cb8081016a03bc09f80e3025e050c42f92691d7e00fc1f98e8d0aea01ca01fc171140200fc53441438b2e16e42bd83f2825f00140198001027630cc09780b4827f001400080b501de53a40198c33027604be2cb83f5025e212c1dc412f87fe126c4d040ef9d9e007a05ac033000a02d4040800102ca00cc1ff8c33027600142cb93d50d5609242dc80ef01c60fcc2bd80ab071103be040800102ca00cc619813b000a165c0f283b901562292017cb29005e4482019c005003e3bcc002800100650306a4e827b213d02e61cb866281634e1c2024033803e165ca6a86b5249e16e412483f307ea3cdc02280330ae217942f38411018218b2019cf37010205949cf8fc502f600cc23980c1077100ce7468fc5077211342088549071a41b429880330c9a028415e8b8529d502b600f86ef0d5213bc241848714720fb420140018002009407180d9015a000400280b102da000405c80d922b600946058039004a3aec6db40b98002009405c8dd919023c6c60540b980020014058816d004a03c46f0906f1815000607780050b2e01ac1dc84510c82038c002801f0b2e0ffc05c800081df00142cb806b0772) (ReplayFast.packedGroup 6 0x428c09e814b06323ba416a418982c61e8c17c940f01cd006e00f832302c6061c0c4830d006e01b403780e7015e0be411b87471006006c0c5815080370c8c2c880e704d20bfc97481ef00364cbc1bd88e71e124b620c5d05702c5062603680e7015e0be417f92e901a9007e073818702de007c17c821f02a20bfc9748181019e028c96f81b50a9d060600f817f9eb20142000c00123f105f60008b3882f7000412f4175800233720b8c001167d05b60008cba82cb000466141538002308a0a4c00119c105160008cde828700045ec413f80023362097c00119a504a60008cda824b000459d405180020142086c4b9244503c607889e708522632078c42308422652070d48920f9010626980d900820fec07040ef8d760f2426693fc81cf00041844033a1da1d143b9803281ab02441349119242e43f40498edf0a160a1c82f820f0aa1033e000801f00a103064a2814715d102fe0008cbe8173000466640b580ae4bfc40e81b5072e469c0668419259e0d7470f86130cce0a2411d9374815b000466b40a582de054a051c6250c22148ca0b408787b2180c565408188aa1a0c1dc405b8b1e016a03fc43b22b901f6035842e80b717c47ab40598b1e17bc2e940518612007600e8196805f111416c401d830e007402d805902de038c06c84d300ae4bfc98692e907fe0fec0568051005e13e40af8e1f022d01660ee807d25d2450c02c8241260d01f61ff83fb00fa0e6c91c80e32692077203ed07907f60ffc00c824525d24c3403e816f09a6036407180ad005e014403f84f880fb058c83c801525fe2074986824500fa4ba40ee818f031a053c94980db005d01961ad8373015e0de200ec187003a0194052808120fe0152032c17300ae021c051812301b2019417383fb007a0d54973832a80cb028c06c812309a6015c87687450ee60192056c3ff2851028e02b8087003a0da4115803707f6049406d835525ce0cca043c01d010e015404080a3014b0de410f8256814700dc876874321d20292043c01d1866021c1ad836301b20d6426983fb00720382043c08704560a4c1fd80d9007a134c0704087810e027e26990ed01ba1d143b981d8810f5304675408185ce087c13a4055851e0da2019c4d31c750076019836500aa472c0a5812916c63c7c068801d06e60de41b183371db6095a00ec0870f4e00741c3944b05e5007609283fb006e028c1aa80ad1e8e10e43a1801d254501561b292e901024b740aa91c500aa0944132809f06f20d8c1ac8257087e03049af409f824a027c19f82e7052609d401e83351e8d027e0928037013e0e1c15f94bf1e8d027e1fd8037013e0b0411b8f470e8e1d0c3c68759211a003c20a409f806e4d7c05a875b04622afa040c08106c60d641cc81f5066d02060408087879e0cfa040c125073a0204043833b04ee08043aa934d05e5021e1fd914d20121f84a5e8290810300dc092881d027a02e41fd80db282a0d5411b838680670d94019814b02522a3404f403384860d94019837906c60d641cc8039087e026c9af87551c5e1ecc07c813d103a095c1bb804f24f61c8c04081ab010d00ce121836525d200cc96e91c521aa057c1328047017e0b9c1bf829304ea1654949843f06ee0f143ce92b3051502fe86a8023002a4b74132815500aa057c8e282f9024a090c1b292e901b602d41be82911eaa4a4c16b8e39040a0ad205ac3fb087e4d7c3aa875b0eb21d7471787450fc20dd477a81d508d6094c17782330d1a3d5418f82a104e100ce09280bf027a20743d380b505ce0cac13a83fb0b2a00ca05ac0b505e651cc14040b5873a02d4100827701831d741ba40bf817e0b9c149832b229a16541e48fbe817f0e7405c80b505f60afa05cc39d04020bd415440b5806e0fec06d8354815b09dc1bb832481470cec0d0833c813f02fc0d24087a5d24c14142828903da161c108408183d20cdc97791c504ad014619c8501147900fe2c9801120cd00ce1bb83ac805f0e8c5184025a0b2054200ec759012e105200bc057238a44a440e8aef054e5242002c01f064500060028001004a020400e801707fe021c21e827318aa271200ec01d004a001400b802f1815005e0978016805f52bc6ec401d800a03c200bc02505f2001600e80012472007400f80011dca007400b800507e6165c2ba857b29fe248438285b8800b00741f9802f0066000400e8017000a020402883f503360204000801d000a00bc00b803300a2165c04f803f0ae2104449083b92242076a04fc597013e394c2dc4051803e165c05c845f07fe0144a4e85ad0c42093c20b806b0ef222ba028c8670b2e01442dc85250ae2027c2f38921019e09ba028d121037a014204fc57f04860a22019c01d0b2e020484f80331c8e027c13d81e2813f007400f8597002e00cc0028e47046200bc05c81fd1fe20f4c6484033802e007405a94fe802f00742cb800508be00bca748017006616e40519121055a0aec72389210aa218447368249042600fc1d881bd013d028e00e8005005e53a400b8597006616e472382430622427ca8080811d3e0924750803f013f00041fa819f0972034423b8125010231d463e8c832886035463d4017802e00140ba8c6a80a30af415680e6802f007401780010182005c33d86d1014608fc028401780020074002845f0182165c2f2810d0a920ffc2db8645015a)) (q (ReplayFast.packedGroup 6 0x1f0c07a409d980e09440a18057079212e403484ef00e630342ef86bb0bea0e4c7ab8809012d026625c8be5001e050c5ed809d178e045404c8c0309c613bc6028c0d07921aec9a387eb0fe21fb43b0880d0f6e4124004900717fe015c894881d081609440668e1d0b2a176a04cc09d178e2f9404c8bf9001e2f6c08a84b90b86050c03480a30fca1f743c680ab078a2ffc02b9129103a128c24f8395234e4f1498740ab82862f6c21f80ab1812163c9a68f7720b22ffa055c143015e057c0da80aa815f058498840ab960e2c1416380a5851a46ec128942117d9028e5ed83fb21b502665ed809d178e2f9404c8c04813b2f6c5f2809d0083300c5ed8be5246601045f6409d801e138c2778c0501de303204cc11509720f240a082670ee21fac24a841f059a06e204bc497093210e4204820927dd025635d85f113f5023622b815d011901ee3678161069101c6800849280cf00e406d838e80bb0d2c127401980321a7c2cd824d0b7900662e380188093443c1a486d48033001402e80490b32165c1d9923923b64a840968019002a3964047806708160ae416280cd21060f849878395073e1f1c0e440678092001402e92a1002a023c72c85990b2e019c95e9133072a128c1f140678092001402e92a1002a023c8ed812d1cb2498400c8597076601c403383e307c22e8c25183ff073e0fdc5d281c880e3017400292a1002a396402485990b2e2a8404791db025a498400c9239049a0ecc03883e307c2129425180e307fe0e7c1fb807b16a22d540e4407b8972044404a820f0afe1704346807b012e2e345c89096812f025c806841b1681025e20d8b42812b15541ff85a3280a0a24189830b0b8215ec03d80dd1486025404b8a61145a297c33a8632812f0d042e4881114ba29f451540958a1e290c2e486e114b901ee5828b07212d01c600292a1002a165c033c0ed05860adc0338005254200540478019049a0f8c2e084a30d6251f48854067800a165c950801501da0abc0479239049a01ec2da8e731d9e249418f405d8092165c0284049819e019c0248479247209341f185bd0d5613ea024c067077200148ed92a1025a005422e808f093e0f8a002d239017e0124002824d22461ac4723923900ce165c1dc8ad50b5605ac7f4850702690126002859706a202b4002812102860934891868d27da05240b684d9083500160a28143000a02e47d8915b08924074088816d015a02fc06b80490972003409f8ecf02920ffc071935f07f6106c51f87570dda1f5421b404987c600162e1800500da029400040318172017402480311f6201040b6405d82ca086c05c4049817e00fe21e80b8806300c405c403b827a50940554031a2b602b200dc3fb0159003e0b78000800b117c028400180020864002821502e5001600282f90002086400d80e700d20bfc974800f046e061c191821f02a2060406780a3006218bc295930280630faca11400f83ba047c0b18037000a0be400d83f901ce4f043a387430f1a1d6477e9289012e003c16a8031032e075c18c845702ba4fa4087403182c600dc0ee811f27821d0c00d83f90eb23bf494482d5001e025c3a3878d000a0be409893e921bd001600280010432006c1fc81dd02c600c49218173046e00dc03887470e861e343ac803b007e4a2416a403f87f204c477e8097001e012201dd243023e05ca018c3ff003500060c3803105aa00043c6874702c6077401f81730466047c9e0403182c600ec00d83f903ba035c08990310eaa1d6c7178745006202740b94031a2b600c492381968003058c01d81ab00360fe40ee83270652035c01f81730466047c03a87430e8a0b443ac87731dfa000c04b800901320a7402e81f328fe065c0988af921be04f4177818328160004113403f83ba058c01f80af0631006e0ee8163012a0c6400d8173030e02be8ad81970242090400682d5025a3ebc8ed899b043208d4191400d898241f40a0800c812b061c0ee816301ae006c0b9803f05aa044c071897f0272111a018c0e71bfe2074018403f81ce05741178dff0063054410f82f8804b05cc00dc01b030d007e018830c8037058c01b806d01ce062404a82d5004a07740578323003e086400d8319022a16541198075007e1cfa00dc1890b2a00940ee809505aa0454036818901ce02bc191801f0432087c0a88163006e006c119825100ea20d439f87451c5e1dcc04d80e7027a01b40c4802503ba02bc191809505aa04548b580f9032e10e435a810d08fd004600883a901f100960c4818b0646163c073809505aa170c0b18037031e0c642228025032e45f418688ed0d7600bc262821d02a1009622283c90b1e039c08e937d0e7e4d340128f768317039c0c485c3031e062c18c418f84aa01420c5c163006e062404a82d5031e065c9be818b0e7d063e1218137293d062e22283c90b2a090c07392e90f664fe41198219260a05dc97781512376450a04ac16301ce067c18c80950316077204ac1630312063c19181a1003e0864073932102a2015c0cf8319006e165411981ab00ea1cfc3a287850ee608a41288f930129068609192bb032d067e0c480e702ba2a340ee821f02a220d41288595023e006e0b180370036034c10c418f80da039c05781dd031e2a3418c418f81ce062e8e580ca83130be40c482370009062617c816301ce062406b81dd1bfe) (ReplayFast.packedGroup 6 0x34849af83770356004a056c025015a347c08c86911d9e348a056c09b007206ac7cf87890eb21c9c9af83771a81020600780db07c60ffc01280e3131a0014034849f014e128c00c816102be02049a082411caa00547b592c3011b00140da8e750b4218643138f5a810313a401280e30102265420383e0810300940718421131d01a60128023027630cc05e802300d200945f2802500d234d4034802519da33ac01b901b26bd01a6011806d004a33b409d802d81b240ca011c023007600b202fc3fb1a6900b699880048047001401f80ad00be008c046803b08ae057401280a70102032450e810f060e0bf40718069132e2624016899280d30374007405f845e0012011c005004a00ec32080af00da02b405c80c9143a01a40ae8457021e0c0c07183071d220a6405f839f02be4b9c1358ec9002a008c91b805f130626f414b40bf81c6003c06d8a148173006c00280ad08ae057405c40af800a006c056845702ba02bc05cc62d096d02be0028025019228740968c4c815b352400240a581b6003a034cd3b046e312a01fc025000100ee002803f007600740ae8dfe8077001401d80530042115c0ae8e91053202bc0348e1f228d01a600280a9007501366488cb118d238e465b403f800a45d478f8101000a04c450e403ba5ce001200dc0690009002e23885b8800b001400580ac800b001401280e3000a122400583ff22e203b2002c00b015a04fc002944b02a600fc00583ff003602fc06c81211f7a1f743f38e2f1d9a41f40b68f4f02a600c609680e3140d001609f84bb0876002c00d8175000a45a40a9400b8016039c76a80be8017002c0ba800502a6029400780d7023e04fc0b780e701c63e44020812f02da2aa4018827318aa2612005c0a5001604a4007804d007204fc0b780e7023e3e44020806f025e05b43a2839708a21dcc58c813d0262042401d93968017002c026c15322b602e2005c16f001603d40a2400b814a04fc2e1803d023e04940b8800f008201bc0b687470e8601cc3c682d10b1a002a025c77f1f71002e11b80371e323c0c005804d009607ec8a08229066205ea05bca550aba2962035c791102a093a018c0bf016e0e5c9b7820b001e00c409f814501ba05240b286bb0466038c077816d00d6051c1218a22816f003c0a28031017e04fc09480b7076a052205bc129006e02dc0b2823303f23c0c39a8777299e06fa070c23f005642c457d40a59de6039a018c0e700623bcc056403181c204fc0128031017d01ee11b80a480630514018802500f603d62f786a28063038409f8025017e117c028812901c203d409f800f0062054c0a484e907ca0e5c8e9812e81eb01ec0188153046e051403d85f10d22163c00780311972054a076c13f004a02fa03dc07b01c300c4070407b82ea003c03d813e81c31ef40a940cf868a04140b340c58c1e2b2a05ad30d0169025e35d83c900d2015c40e9129257a04f412880971012016a060c20705ed02c62cd80a6815706d4355824307ce0d9c9fd93250b36085c1748f8881534c9c1f040a780d20ee2051c3e3036a01a402b881d0946127c1ca844127dd01ee0028153004a41fc05f40259dca039c77291c50146014405388cb004a028c0af8f8500f5029e0518ec700a1009676b80a9004a396c05340a9804a029c8e280c502aa13b425a861506bd00960aa80a300a23a9401240a789da055488180a307c60142051cee5014502962c888d28147428c0c3409988de2ab4110409181ba02c2040c0690766178404084b680e3015c40e91a725fe0334054404182820382007c143001e302c03880910082456c5fc40418122028c0208091087a2fe2048cc09012230140b18bc7046e02646048bc7046e2f1c0488c05014650b45ed40a381462fe204ccbe51daa0262051c00f1816058c0a18b07160a09a40da921701261afc265939e81335054601409182c602447678c0c812302646048b05160e050c0b1800f18163bcc601815f01221a445fc8269214602bc0498be5058e05741b084cb0b222f6c1428c071e2a08c42fd836e8133003c605814300e3103c5fc400f97f2058c1f1814302c6003c0af85c309d6138c2748be50132300c8ba822f08ae057483d84b71d56029a007c14302c606d45838b05180a01c45f280a3011e396497f813d04a216540558099001e05645ff80a509de0d7460183e108764d0c1cf8fb30fd6387c0058787206a0a22052c0710156003c5ff8b0702862c14051808f036a026435f8159027a30142e18c0d0d76107427d915b081a504c5e380c10fd617c43c380a5181102ae1f181628147058c1f181430b2a058c02b8bff008e301405184ef038e300a051c14300ae014c20e807117fe2f9460285c3231a303435d80e3081a03645254071980a0f240b181430b8601c46048ed707c646346068ed50d76300c2ca80a3178e02ac0238057038e2ffa055c43b09724524047827f027a0644464950c8147407483c81911f1d01c60b1807107c502762628f6680e3163c60283c902c6050c25c84f509e2303460186bb0be210ec7b3805717fe0ddc2068070801f2f940078143257a301c2ca8099103a2c1c58281b50d7e04f4894825100ae30141e484b90b86027460184fb07c2028c1ca853706a602ac40385d50bde4f9460440ab8f0e4f946048f9f23762fb2051cc05027a0f2420492b90fda))) (q (q (ReplayFast.packedGroup 6 0x8403c80812396009400e800f02ee0be40a8830d0f760c62040c00500424ba403c87a500a20014972807880fb2074002401d803a01e60108000803b0014010814b06e237fc00e812b02150166002823d264a009a01dc00f1bb600ec6dd404d9b76375401dcdd300b2376201ac00f1bc610ec6e290b71bdd00860028021007602bc03c804d0106015c0468397006a511430e8394806b00140418079015e00ec010804d011a0e5c894881d261a015c8e58081036a0d7403e83950bbe00d416d8279017e029a01ac0210cfa00140418057103a44a403c80af00760084026808d072e01f41ca85df239604f40da930d06ba02041638353261e187c79b828907c6029c081852f24ce00d406780ff0462012429b8251001e02b434687111f6202946f28d3b18fe375c09181ae814b02940588dd91ba631e46ea8d73079217bc90f40b181620fc468e812318bd02c669c812318f9029605281af18f902b638d82df0641029603a87450ee6029469b80331ba502960528eff1a69029625d843b007101f600280af00424c3403c803b011a10641c586130c4a008c03e408d800a06d48d38393288a106405a93f6810700840418ed701c5020e00780db0042023404140959f6a10ec6eb409186ae4e14787408d800a052c1ea4083800a00ec0108f37011a0e7c14a80af010206d47d883ff01060ffc00794550122017c6988d37201234d2048c037131e01bc07887430cb2199c16882c71c7e2dfa046c0a51315013600280211e6e00ec0578081036a485c13480930a0604f4026835d1e964e7a026c00f16a22dfc5c68b93098e5072010c005007602bc040800f0042485c13482950126052c02682ab0c462d445bf80e90da22e4c5d480dd09be02e2026c021009a001413480af036a140c04084cb058d01360029217273d008e00280570c760e52010c0050076013404086d300f2023401180211bc6003c0488ed52396371493d87b51bb60cbc6f7409181c6008a010c005003600ec057807901020f841f182e3012213ec8a4814b0332008408380951c3e101c30683d900d5025600281b505124ddc18280fd0f220bac7aa4091800a4b940714023800a0134040803b0da602bc03c80b101224b948ad92bd083a02b404a8d37001e03740118de0812b02b41f184b9001e025469e80dd1b8602e602783c3081a031c52386e1149502b6064800e812302b403c803b009a003c04880b901da13ec9dd80c99a76377c6e08f9118fd02e6002803b016202b404086d3009a03bc064800f09f634f406e84df0172294c37086e914a20b9451740ef800a00ec2f880ed09f64eec4f58993052a109c4f440ed800a03261b58b62817305bc06e84df09f6293a058c03b009a378c03c80b11bda02e41cb809101923712048c0051cfa0242064c00f24f61ed41e183770192376c69f91d3190503260029149029600849518439211d02e6002803b1bc60f9427d814b23961f644ea8dc481630014972915b257a37140078d3f1f22320a056c00500f200ec04086d3011a02bc0da82c7175a001405781b500f200ec04086d3011a0b1c32c860d1cea02b40588ed50d6e0d943c840b18cbe2d840be8b5b16ca17c416540ad815a02be002805302b2023a056c00500f200ec04086d3011a06d473a82c70cb2197c040803b0da601e400780dd09be02b45ca8005261a197c35d8bb7009e0f0c20694c9018d02b65318a4314ca294c376918f14cd023600782b905562c045a88ba301d22e745c98ba901ba5032026c005010200ec36981b5001e013415c82ab288a2c045a88ed101d22e4c5d480b1015e2e8a026c005015a00140ac808d009902ae0558a5f141e158452d40ab815628342ae8a108157157c2b48a5c811b0014039803b00f206d431d80aa809b0014026814b02b2020401d81b509f60f941cf930d23760b1a045c005264e0f92026c0050172052c0ac80e3009a022c1f080c90119039e07385f50bf63582073cd5d0be2356a046c07300f20234062866881934c9c002408d800a01cc03c80811cb2023413c827b05da0c5c953408b80760242026c005029602e40ac803b036a4b24045804d012313ec1f1404d800a006c0da808100761b4c03c807322b6110404680c50cd204c41b086490b42189420c839503fa038c0078de3012201344c18c491f22360205cc0050296056401d81b51f8602c600280ab09f6397c1f2854f01920e7a055c00500e64e7c220930a80f3001404081b5081e0f8c1f08079007602e40ac814b016202ac27d807326064aec86785990882092c9cf80c9a64e0e5205fc0ff019e0c72058c00508b602c205ec5570ac6297205cc005010201e4056c08f01520012055c005081e02ac5a593fb0d560d9c2a991d881030014132815b012501e6002803b07c20f8c040914900f202b42bf93fb09f6449c95d40af81ba1aec5214079800a02040478159036a4af41e880790076003c5b48b5116fe42745c9408187c20f8c0408005004200ec12180ad0afe4fec27d828308a2022c8a340ad84864c0c8de84fa8103001401083e102964a8c12192bf0afe440203cd42f058d00e601b8468804717c44c94013800a01a401280e30102023c00a8e550482004c1ff91711b35004e0028025004601a40078081103a024c128808f002a395403c9233049a04440238ceb0072026c0568d531a86) (ReplayFast.packedGroup 6 0x33b400780371a6a41546dd4043800e003c01b8f47001e001c01b801d0e7e1d0c3a287b305a2394402193731e2a42241d28f4319f5010e003801d00850066002801d000e00540298ced001e00dc90b881d012e04f400c8d351a7e039c03d4019800e003c01b806f0e8a1dcc06e8033030a137c6ed4015800a006c003801d001e00546848ceb01ba3bcc6808f9119f6485c40e8d07028e030ca204015800a014c032813d103a024c1348ef3002a34dc00c8d3c802b001c0078037022a01bc820801480cb014c0328ef3000e003c01b8de3276634da032c0191da611140078007006e3ed4017811501ba3a02017c0051a62485c69e4019888a003c2c7802f003234c40408d3e8033003c00380370031014e0028007003a003c029805706463dac40e813d1bd634140328d3b012e04540198de51bae3cdc7798ded076a377a032c00500ca014c40e813d003a003c68281571bad019676a832280b3003c003823303f248949e0405380b2014c0128dde80a7003c003803700a61d0c1688d3b1c7e3702029c053001e001c01b923d1a7501660028053088a1224003800f00b2019419e927b0f6a1d847f18dfe80cb001c036800f013a032202ccdeb1b82003c93d87b500a611147ff4053803a3412025c005036a09a404e92170126140c82f805301620164a5d85ea802338bc00892f28053003c003803701a5008e0078007006e08dc7a387470e7e1e34717908a8043026c003801d04fe1114007804f06ee00dc8e187370e7e1da439680fb03a9006608a804a802b001c0078037003a33ec6de8dc30b1e012a006cddd1bca37a4a438dd4800f003400284a1000d0036002800d0042001c1348093027a3dac023840f013a485c2818023036a00746218b2d191a315c82f8029195500360028021000e3dac00a82690126027400e80791de63c340344007800e10f4002800d0042001c0528019004600740078f0d002a3964047840b027a03341f184b907c202441ca8dc1012a377a006d15b000f001c0118c7e800f00840038ef300d1001e002802107c20f8c0da801d000e13c4006839f004f001402b881d2252102c00580cd1c39003601092bd18ea008495e80071e6e0f8c27884b9003a003c63d80af186e49ec3dc87ef081a111499a8b3d18b5001e0108007257a003463a8c7b003a003c93d87b90fde0c3c626400d800a001c5908b1d036a02140e78f54800f00340038c80801b001401083e107c606d400e8057261a207489492ff00162c741ca80cd10de4b3c205836b001a08fc013400d8036001400e81b507d202ea003c01b00420f8400780071912322c0068ed7028e324435d80e10bea2bec6308407032900360038c87003a30e4644800f001a313a003c02107c612e400e800f000e327c61e8445167a3ed465381411dae314a003c01d001e019461f80071881019621f804f0b2a1efc0e38ca88017006c1a9844100160242011c0650046021604280048047019421e8086802f001404e8025003a4c9c1cf8e59002e024401180a6810f001401080651daa02a41b583e309ea168c04e8025231a007464180b5010e184c31280890b42029c20080ac816b006c76a8a490c0602b2043c01b000a0f8c27a8ed5004a117405380c5010e0ff4056c9ff138102a600280210b46019404e8b01004a06d400e8f550c2e186430d845d0159028600d86210c3e02840a6409d800a3dac58087a50151025e002801d072e01c49dd406580ca02d404e4065812e019205ac09700423bcc032c06518f50166002801d00b1025e00280650042007424480b500ae485c40e840b019a469c05f8f3707c612e464080050042025c64140bf800a00742448021016a207402b840b019a469c90b8e1d012244a205ac06518ea02d42228127001d02d6032801d186d02c6002801d0ace3962057cc59098e02ba029c005036a00741348f6b0126014ca6840af803a003c6228c592442323a04ec06900cb0084032809c815b1684053409d800a086c2d181b5003a0f841f180a522b6090478680151cb23dac047840b012201e40668e1d015a02746bb80eb0399027600283e107c60074052821b22b6090478680150816023c0668e591ed6024470e80ad00f2038c007855509f61b5c1b381170afe027406d80b102d202ba04ec00505463a4c307809c8163296450f85a914bd02be5098a290b5228b2056ca9b073e160414440a59de6004a04ec0490e350246002930f0a162bbc053408d8b2200ba032c02122b6001400e8f0d002a39640478251027a3e7c3c5876500ca33ac7d38d3480cb3c3400a8005003a004c72c808f04a204f47cf878b0eca39440328cff1a023a2c8a640659f4e41f46e940599cb20a1c0498053117d008697480650002008417f8005036a08f49928f5505620dac02c40218042019400091f5000a000400e801522b60d941208285011e04f419182d504a208647cf878b02f2065a041c00503ee087c13840658002019412b800f004a0cdc93d87b5078600741ac844506ee0084847837280f30ac48254065800a015c0108373003a0d640f392e9242e207489481b525fe0de4032814f112200941b58337088a014403c8081068e024403b4081800a163c02b86bb0be2027203cc005004a0cdc2c78057097213cc1a386bb0be23d9a010c01902e50076010801d000246d4002401d800a)) (q (ReplayFast.packedGroup 6 0x367200cc0011b35005e0008cf2802b00046cf40118002365a006c08f0009002e0ac80048013015c0024007803600141a6805d0125000e0018a5b14be156452b4003817a02da000c01b000a000400e800d00220214060800b000e09fc1f184b9001e00dc06d83fb000606440cd8243011e4afc02381f100c6019c39a829b0361000e002800b07f6003c06d800100220214580845f000e007413f81b507c600dc00b84150012000c168806303e200543f38ecd1ef208c4144836b033a3d5478b8a06802b006c002800d0002002c1fd800f01b60f8c25c80030f8610dc0088025081e3b5c0a38007003a09fc7cb801508d9000e00780db00160fec003801d04fe005c001829b000200441f184b90e861f847bc846d04621a3498b40178036001400583fb001e036c0088025001a00042078ed7028e001c00e827f07c612e43ac87570fc21f547cb846d086e005645a8de28023002c22f800107c612e4003806d003a003c09d801719d64d7c1fd87590fc2436a005c00107c6002c00a83e11de613c4008839e802f001c00e827f0059002e000800b002a4e7a005c005002a003400083e107c6103c00e800f00ae4c34894881d014600449848dd5171a02440a781931dae002c06d823f23b200ac0554015800a000400680151dae3b5401292bd081e00740078cff1bb2376c6e9945d1b750056002801b001a00041e88007003a09fc1f1840f00da003c071801501ae25fc4c9813b08f63cdc77989970486051c4c1899904661b6c6be40158002005479b8ef3000a00746758001001a4af4207800f1a6e34c469e945d1a7d00560718007003a09fc036800f02760ffc02f81ca8023001400081b5001a0f841f1840f003a4af4013400b800a006c00081b5001a007476a83e907c20f8c207800700da015c95e912900160e5443780ba800300fc002800d081e014400086a9003d0006000801f00190006002801500020034008840f00a20dc427980f303a24f9c79786670806188488786d51df6069a00ac005001a103c02883b325f9004600883a3002d004600283190022111400a800d081e0144007801903ee020c1388b3d00ee083200cc3190022003c00c826d01360ddc027832d24f500661d08005000e007413f800d081e0144119805900aa04dc1218a768023001400a800d081e007400782bf05ae0ad40e98005003a003420782bf0b2a001c00a82b5225209440084015863200541d180170196003a00bc0050036469c1c99129103a0a9c06f4015800a0034207817e801b003400a8017004a0c6200bc00d000100560298017002a0034007808d02a1005e002881d027a0054003914f00a5005600e800d05a9004613f8028801b014c00e8015013a003400c8011002e10ec76a8cfe802f001400e8d070b1e006458081b5010a00940198f5505d60dac00782d919f6207404081931f9e3422008c00500a6005404e800d00321114003801d04fe0044894881d04a204f42c880228023014c00a809d000e003400c801d04fe003c01b8f4700221cfc00b8dc2802300140298015001a2c040da8085004a027400380331eaa0bac00c80110792163c00e827f001e00840fa8ed51b75004600283c90b1e026c003801d04fe03440078037103a04f40c681931f82004445b88c10eaa10ac0594019800a2c040da8085004a001c0198f5505ba0dac00e8de11a02163c13f809b003244a440e8251027a063411b802901ee35d41779280801b00140298015013a0094007801d001a37846808019103a04f40ab8dd309e2390200cc58f004a00746808dbd06ee0f14101800f087e41dc9af400d800a005458081b5010a014c012809d000e00cc7aa800f006e007400693071daa08c4a7c80750e7e005c00c8cfb03ea36ea00cc397005e267200bc7b324f6003a006c0151daa001400a8b01036a02140298025013a001c0198f5506d60ac4036801d002e06a40d3813d001a291486091bb01160c6c022871d01420122006c053000e005400e94f9013a003c0068019006a07d468440358876001c00784bf0d2208dc01c4019803a376c6ec8cff088a0202006c053002a0274012801d001e00343ee87b30032163c01a804d1bb500d61e487c100fe3ddc6844019801e49ec6e1400d80a6005404e8025001a00eca438034802f00140298007002a0074a7c809d001e00dc27a801723da064404982511e8e003c3a3873f101a1ecc00c4017802e001c00e94f91339005e0028015160206d40428053004a02740198f550562005a019c005003a003c5ca8ba5168601841704019a4f60062017c00523da4eea00ccdc500b6370a00ac005002a3cdc0038053001e00dc00e8ced003234d40329217225201bc6ec82510e8e1d0c2c7823704c10066002801d000e005479b8ced00a6003c01b801919d610fc01783770086024c13480331a79010e002801916aa2d4400a801d008634f402580d500f1010e00c800f00a6007400380151e6e33b4675843f005e0ddc01b8033878a0c92017c005003a33ac698802f225220742c78251027a008a00cc005003a001c00a8f3719da003c00c809f000a003c00390ed0e8a1dcc0da801d16fe33ec21f8f010066113c2698dbd027a0d3c0e1815f011e13a434681ff0115006600791d3000d00560038053003a003c00a8ced003201940218dc523a634fa032c01d000e) (ReplayFast.packedGroup 4 0x20044011800d0032000c00f8f37006a3bcc007801d0076001c06e84df01c602e2001c023001a3b5400c40018046003400c80011daa005a000c02307c2008c00680190066007c06c802500e6000435a86ad072e038c00a803f0bbe4994001400180260024011800d003201f400092a726e2002c7e1802b072e006c012400180fa004c0048023001a0064016802109e213bc0028079006a00041cb80e500d500861f18022802f005c009801d003e00e40204013814a008a006c0230086009c010801d0876004c717803d0052005c7ba809b1d6a04f403e800d0022011c1bb91c3044a1c8a014c02f003e007400987b3006e003c004927b0021009e017801f002638bc01380171f4e04f40998028805f007400987b308be05bc0228021001e037493d801100fa04f401783ff02ae04840188016808b41fc007401388be008c02280130039011602280210fba09f2022c7dd008a00748a6811b0242005c013801e808b008c021c45f002500fe2848bfa800b01c4002401b8036026201dc2950009000600089248073000447d4037a292001201ac0011b4900ce9728004805f00049a0402da5fe0012015d1a7000900a60d68004804f39f40024025a2520012011c001030d00860008c6a803f0004692401d8002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29121 : (runProg 6 (evenMask 217) (s29121,get4 s29121 0) p29121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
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
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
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
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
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
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s29121 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1015 u24 24),Z4904,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R (R Z6840 u34 34) u68 68) u98 98),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2876,Z7790,Z2876,Z2876⟩⟩,⟨⟨Z300,(R (R Z4030 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1249 u120 120),(R Z5179 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2377 u102 102),(R (R Z6999 u34 34) u98 98),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u121 Z3138 121)⟩,⟨⟨Z650,Z4428,Z650,Z650⟩,⟨(R u94 Z1533 94),(R Z5954 u68 68),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2487 u108 108),(R (R Z7357 u34 34) u98 98),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3285⟩,⟨⟨Z796,(R (R Z4734 u8 8) u72 72),Z796,Z796⟩,⟨Z1765,(R (R Z6536 u34 34) u98 98),Z1765,Z1765⟩,⟨Z2693,Z7536,Z2693,Z2693⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1049 21),Z4964,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u44 Z2226 44),(R Z6889 u24 24),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z455 u74 74),Z4116,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u94 Z1344 94),(R Z5412 u120 120),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2414,Z7023,Z2414,Z2414⟩,(R u94 Z3194 94)⟩,⟨⟨(R u10 Z684 10),(R Z4538 u120 120),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u94 Z1549 94),(R (R Z6064 u34 34) u98 98),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2571,Z7408,Z2571,Z2571⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z825 u72 72),(R (R Z4760 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z6560 u34 34) u98 98),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2748 u85 85),(R (R (R Z7649 u24 24) u34 34) u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3589⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3884,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u94 Z1135 94),Z5026,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z2287 37),Z6928,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z541 91),Z4179,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1390 91),(R Z5765 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2439,(R Z7083 u24 24),Z2439,Z2439⟩,Z3234⟩,⟨⟨Z728,Z4616,Z728,Z728⟩,⟨(R u91 Z1586 91),(R (R Z6254 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2623,Z7455,Z2623,Z2623⟩,Z3373⟩,⟨⟨Z913,(R (R Z4811 u8 8) u72 72),Z913,Z913⟩,⟨(R u37 Z1962 37),(R Z6715 u68 68),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7738 u34 34) u98 98),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4000 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1180,(R Z5052 u120 120),Z1180,Z1180⟩,⟨Z2341,Z6950,Z2341,Z2341⟩,(R u44 Z3069 44)⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R Z4300 u120 120),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u91 Z1425 91),(R Z5812 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2455,(R (R Z7136 u34 34) u98 98),Z2455,Z2455⟩,Z3269⟩,⟨⟨Z770,Z4688,Z770,Z770⟩,⟨(R u94 Z1643 94),Z6338,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2656,Z7486,Z2656,Z2656⟩,Z3443⟩,⟨⟨(R u27 Z954 27),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R Z6776 u68 68),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2847,(R (R Z7761 u34 34) u98 98),Z2847,Z2847⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3822,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1026,Z4914,Z1026,Z1026⟩,⟨Z2170,(R (R (R Z6845 u34 34) u68 68) u98 98),Z2170,Z2170⟩,⟨(R u57 Z2915 57),Z7809,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4038 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5261,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2382,Z7004,Z2382,Z2382⟩,(R u121 Z3149 121)⟩,⟨⟨Z666,Z4464,Z666,Z666⟩,⟨(R u94 Z1537 94),(R Z5994 u68 68),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u121 Z2519 121),(R (R Z7361 u34 34) u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3294⟩,⟨⟨(R Z802 u8 8),(R (R Z4740 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1791,(R (R Z6540 u34 34) u98 98),Z1791,Z1791⟩,⟨(R Z2698 u120 120),Z7545,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4985,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u44 Z2233 44),Z6895,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u10 Z471 10),Z4132,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u27 Z1377 27),(R Z5610 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2421,Z7027,Z2421,Z2421⟩,Z3198⟩,⟨⟨(R u94 Z700 94),Z4546,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u27 Z1554 27),Z6086,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2582,(R Z7426 u24 24),Z2582,Z2582⟩,Z3323⟩,⟨⟨(R Z829 u72 72),(R (R Z4766 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1882 37),(R (R Z6566 u34 34) u98 98),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2766,(R Z7661 u24 24),Z2766,Z2766⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3976 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u94 Z1139 94),Z5033,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2299,Z6932,Z2299,Z2299⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z554 91),Z4187,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1395 27),(R Z5776 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2443,Z7092,Z2443,Z2443⟩,Z3247⟩,⟨⟨Z747,Z4652,Z747,Z747⟩,⟨(R u91 Z1596 91),Z6270,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2632,Z7464,Z2632,Z2632⟩,Z3380⟩,⟨⟨Z924,(R (R Z4852 u8 8) u72 72),Z924,Z924⟩,⟨(R u37 Z1972 37),(R Z6722 u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2811,(R (R Z7743 u34 34) u98 98),Z2811,Z2811⟩,Z3689⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4008 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1184,Z5062,Z1184,Z1184⟩,⟨(R Z2353 u38 38),Z6958,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3099 u108 108)⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4327,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1429 91),(R Z5834 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2469,Z7169,Z2469,Z2469⟩,Z3273⟩,⟨⟨Z774,Z4704,Z774,Z774⟩,⟨(R u94 Z1648 94),(R (R Z6362 u34 34) u98 98),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2665,(R Z7507 u24 24),Z2665,Z2665⟩,Z3449⟩,⟨⟨(R u91 Z977 91),(R (R (R Z4879 u8 8) u72 72) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u57 Z2083 57),(R Z6790 u68 68),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7765 u34 34) u98 98),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3828,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1036 u68 68),Z4949,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z2209,(R Z6858 u68 68),Z2209,Z2209⟩,⟨(R u121 Z2932 121),Z7815,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4046 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5377 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2395,Z7008,Z2395,Z2395⟩,Z3172⟩,⟨⟨Z671,(R Z4516 u36 36),Z671,Z671⟩,⟨(R u94 Z1541 94),(R Z6020 u68 68),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2537,Z7372,Z2537,Z2537⟩,Z3302⟩,⟨⟨Z807,(R (R Z4744 u8 8) u72 72),Z807,Z807⟩,⟨(R Z1813 u103 103),(R (R Z6548 u34 34) u98 98),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7559,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1095,(R Z5012 u36 36),Z1095,Z1095⟩,⟨(R u44 Z2242 44),Z6900,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u10 Z480 10),Z4155,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1381 91),Z5724,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2430 u103 103),Z7033,(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R u94 Z3202 94)⟩,⟨⟨(R u94 Z707 94),(R Z4570 u36 36),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1564 27),Z6093,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2591 u98 98),(R (R Z7444 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3341⟩,⟨⟨(R Z878 u85 85),(R (R Z4792 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1899 101),Z6572,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2777 u38 38),(R Z7673 u24 24),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3984 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,Z5039,Z1148,Z1148⟩,⟨(R u101 Z2311 101),Z6938,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z565,Z4242,Z565,Z565⟩,⟨(R u27 Z1400 27),(R (R Z5784 u36 36) u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2447 44),(R Z7113 u24 24),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3260⟩,⟨⟨Z757,Z4662,Z757,Z757⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z6310 u34 34) u98 98),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2644,Z7475,Z2644,Z2644⟩,Z3386⟩,⟨⟨Z931,(R (R Z4858 u8 8) u72 72),Z931,Z931⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z6727 u68 68),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2819,(R (R Z7747 u34 34) u98 98),Z2819,Z2819⟩,Z3694⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4016 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1196 u85 85),Z5082,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2358,(R Z6978 u24 24),Z2358,Z2358⟩,(R Z3103 u108 108)⟩,⟨⟨Z628,Z4360,Z628,Z628⟩,⟨(R Z1470 u30 30),Z5854,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2476,Z7312,Z2476,Z2476⟩,Z3277⟩,⟨⟨Z778,(R Z4719 u120 120),Z778,Z778⟩,⟨Z1652,Z6396,Z1652,Z1652⟩,⟨Z2676,(R (R Z7523 u34 34) u98 98),Z2676,Z2676⟩,Z3470⟩,⟨⟨Z989,(R (R Z4888 u8 8) u72 72),Z989,Z989⟩,⟨(R u121 Z2102 121),(R Z6800 u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2861,Z7771,Z2861,Z2861⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1040 u68 68),Z4959,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z2219 u108 108),(R Z6875 u68 68),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2936 121),Z7844,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4080,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5404 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2407,Z7013,Z2407,Z2407⟩,Z3187⟩,⟨⟨(R u10 Z676 10),Z4527,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u94 Z1545 94),Z6040,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2552,Z7389,Z2552,Z2552⟩,(R Z3311 u120 120)⟩,⟨⟨Z816,(R (R Z4750 u8 8) u72 72),Z816,Z816⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z6556 u34 34) u98 98),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u101 Z2732 101),(R (R (R Z7644 u24 24) u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3572⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3880,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1114,(R Z5018 u36 36),Z1114,Z1114⟩,⟨Z2276,Z6923,Z2276,Z2276⟩,(R u57 Z2953 57)⟩,⟨⟨(R u10 Z485 10),Z4164,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1385 91),(R Z5755 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2435,(R Z7056 u24 24),Z2435,Z2435⟩,Z3211⟩,⟨⟨(R u94 Z717 94),(R Z4584 u36 36),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u27 Z1572 27),Z6112,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2600,(R (R Z7449 u34 34) u98 98),Z2600,Z2600⟩,Z3355⟩,⟨⟨Z898,(R (R Z4802 u8 8) u72 72),Z898,Z898⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z6658,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7733 u34 34) u98 98),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3991 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1164 21),Z5044,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z2320 101),Z6944,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4272,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1421 91),Z5796,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2451,(R (R Z7132 u34 34) u98 98),Z2451,Z2451⟩,Z3265⟩,⟨⟨Z761,Z4672,Z761,Z761⟩,⟨(R u94 Z1635 94),Z6318,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2649,Z7482,Z2649,Z2649⟩,Z3415⟩,⟨⟨Z935,(R (R (R Z4862 u8 8) u36 36) u72 72),Z935,Z935⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R (R Z6738 u34 34) u68 68) u98 98),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2831,(R (R Z7757 u34 34) u98 98),Z2831,Z2831⟩,Z3729⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4023 u8 8) u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1228,Z5093,Z1228,Z1228⟩,⟨Z2368,(R (R Z6995 u34 34) u98 98),Z2368,Z2368⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z640 u5 5),Z4404,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u94 Z1527 94),(R Z5869 u120 120),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R Z2483 u108 108),(R Z7340 u24 24),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3281⟩,⟨⟨Z784,Z4727,Z784,Z784⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R (R Z6456 u24 24) u34 34) u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2683,(R (R Z7528 u34 34) u98 98),Z2683,Z2683⟩,Z3491⟩,⟨⟨Z1005,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1005,Z1005⟩,⟨Z2117,(R (R (R (R Z6819 u24 24) u34 34) u68 68) u98 98),Z2117,Z2117⟩,⟨Z2867,Z7775,Z2867,Z2867⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1016,Z4907,Z1016,Z1016⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z6842 u34 34) u68 68) u98 98),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R Z2881 u24 24),Z7793,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4032 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5180,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2379 u102 102),(R (R Z7000 u34 34) u98 98),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u121 Z3142 121)⟩,⟨⟨Z657,Z4448,Z657,Z657⟩,⟨(R u94 Z1534 94),(R Z5955 u68 68),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u57 Z2490 57),(R (R Z7358 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3288⟩,⟨⟨(R Z798 u8 8),(R (R Z4736 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1786 u36 36),(R (R Z6537 u34 34) u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2694 u120 120),Z7540,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1055 21),Z4965,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u44 Z2227 44),(R (R Z6891 u34 34) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u10 Z460 10),Z4120,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R Z1357 u74 74),(R Z5414 u120 120),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2415,Z7024,Z2415,Z2415⟩,Z3195⟩,⟨⟨Z686,(R Z4540 u120 120),Z686,Z686⟩,⟨(R u94 Z1550 94),Z6072,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2574,Z7410,Z2574,Z2574⟩,Z3317⟩,⟨⟨Z826,(R (R Z4761 u8 8) u72 72),Z826,Z826⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R Z6562 u34 34) u98 98),(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,⟨Z2753,(R (R (R Z7650 u24 24) u34 34) u98 98),Z2753,Z2753⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3888,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 Z1136 94),Z5028,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z2290 37),Z6929,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z544 91),Z4180,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1391 91),(R (R Z5770 u36 36) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2440 44),(R (R Z7085 u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3239⟩,⟨⟨Z732,Z4620,Z732,Z732⟩,⟨(R u91 Z1590 91),(R (R Z6256 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2626,Z7458,Z2626,Z2626⟩,Z3375⟩,⟨⟨Z918,(R (R Z4812 u8 8) u72 72),Z918,Z918⟩,⟨(R u37 Z1969 37),(R Z6716 u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,(R (R Z7739 u34 34) u98 98),Z2806,Z2806⟩,Z3665⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4002 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1181,(R Z5053 u120 120),Z1181,Z1181⟩,⟨Z2345,Z6953,Z2345,Z2345⟩,Z3074⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),Z4304,(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨(R u91 Z1426 91),(R Z5813 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2463,Z7139,Z2463,Z2463⟩,Z3270⟩,⟨⟨Z771,Z4692,Z771,Z771⟩,⟨(R u94 Z1644 94),Z6340,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2658,(R (R (R Z7502 u24 24) u34 34) u98 98),Z2658,Z2658⟩,Z3445⟩,⟨⟨(R u91 Z967 91),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R Z6777 u68 68),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2850,(R (R Z7762 u34 34) u98 98),Z2850,Z2850⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1028,Z4930,Z1028,Z1028⟩,⟨(R u44 Z2172 44),(R (R (R Z6846 u34 34) u68 68) u98 98),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2929 57),Z7810,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z343,(R (R Z4040 u8 8) u72 72),Z343,Z343⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5373 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2383,Z7005,Z2383,Z2383⟩,(R u121 Z3150 121)⟩,⟨⟨Z668,Z4468,Z668,Z668⟩,⟨(R u94 Z1538 94),(R Z6000 u68 68),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u121 Z2525 121),Z7362,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3296⟩,⟨⟨(R Z803 u8 8),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1799,(R (R Z6545 u34 34) u98 98),Z1799,Z1799⟩,⟨(R Z2699 u120 120),Z7554,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4986,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u44 Z2235 44),Z6896,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u10 Z472 10),Z4140,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1378 91),(R (R Z5713 u36 36) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2424,Z7028,Z2424,Z2424⟩,(R u94 Z3199 94)⟩,⟨⟨Z701,Z4548,Z701,Z701⟩,⟨(R u27 Z1558 27),Z6088,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2585,(R Z7429 u24 24),Z2585,Z2585⟩,Z3326⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4767 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1885 37),(R (R Z6567 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2768,(R Z7662 u24 24),Z2768,Z2768⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3978 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1140,Z5035,Z1140,Z1140⟩,⟨(R u101 Z2304 101),(R Z6934 u24 24),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z555 91),Z4210,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1396 27),(R (R Z5779 u36 36) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2444,Z7093,Z2444,Z2444⟩,Z3257⟩,⟨⟨Z752,(R Z4658 u120 120),Z752,Z752⟩,⟨(R u91 Z1597 91),Z6286,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2639,Z7465,Z2639,Z2639⟩,Z3382⟩,⟨⟨Z925,(R (R (R Z4855 u8 8) u72 72) u120 120),Z925,Z925⟩,⟨(R u37 Z1973 37),(R Z6723 u68 68),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2813,(R (R Z7744 u34 34) u98 98),Z2813,Z2813⟩,Z3690⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1193,Z5064,Z1193,Z1193⟩,⟨(R Z2354 u38 38),(R (R (R Z6972 u24 24) u34 34) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3100⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),Z4328,(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,⟨(R u91 Z1430 91),(R Z5849 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2470,(R (R Z7297 u34 34) u98 98),Z2470,Z2470⟩,Z3274⟩,⟨⟨Z775,(R Z4710 u120 120),Z775,Z775⟩,⟨Z1649,(R (R Z6363 u34 34) u98 98),Z1649,Z1649⟩,⟨(R Z2670 u36 36),(R Z7509 u24 24),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3463⟩,⟨⟨(R u91 Z979 91),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2093 121),(R Z6792 u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7766 u34 34) u98 98),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3829,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1037,Z4953,Z1037,Z1037⟩,⟨Z2211,(R Z6859 u68 68),Z2211,Z2211⟩,⟨(R u121 Z2933 121),Z7833,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4048 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5378 u36 36) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2403,Z7010,Z2403,Z2403⟩,(R Z3180 u30 30)⟩,⟨⟨(R u10 Z672 10),Z4520,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u94 Z1542 94),(R Z6022 u68 68),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2541,Z7373,Z2541,Z2541⟩,Z3303⟩,⟨⟨Z810,(R (R (R Z4747 u8 8) u72 72) u120 120),Z810,Z810⟩,⟨(R Z1814 u103 103),(R (R Z6550 u34 34) u98 98),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u37 Z2714 37),Z7564,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1101 21),(R Z5013 u36 36),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6917,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u10 Z481 10),Z4156,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1382 91),(R Z5734 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2432 u103 103),Z7034,(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R u94 Z3203 94)⟩,⟨⟨(R u94 Z711 94),(R (R Z4574 u36 36) u120 120),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1565 27),Z6095,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2592 u98 98),(R (R Z7445 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3351⟩,⟨⟨Z883,(R (R Z4793 u8 8) u72 72),Z883,Z883⟩,⟨(R u101 Z1901 101),Z6590,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2778 u38 38),(R Z7676 u24 24),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3986 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1160 21),Z5041,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z2313 101),Z6940,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u10 Z567 10),Z4246,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u27 Z1401 27),(R (R Z5785 u36 36) u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2448 44),(R (R Z7128 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3262⟩,⟨⟨Z758,Z4664,Z758,Z758⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z6311 u34 34) u98 98),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2646,Z7476,Z2646,Z2646⟩,Z3390⟩,⟨⟨Z932,(R (R (R Z4859 u8 8) u36 36) u72 72),Z932,Z932⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6728 u68 68),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2827,(R (R Z7754 u34 34) u98 98),Z2827,Z2827⟩,Z3696⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4018 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1197 u85 85),(R Z5084 u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2359,(R Z6979 u24 24),Z2359,Z2359⟩,Z3105⟩,⟨⟨Z634,Z4364,Z634,Z634⟩,⟨(R u94 Z1476 94),(R Z5857 u120 120),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2477,(R (R (R Z7333 u24 24) u34 34) u98 98),Z2477,Z2477⟩,Z3278⟩,⟨⟨Z780,(R Z4720 u120 120),Z780,Z780⟩,⟨Z1657,(R (R (R Z6453 u24 24) u34 34) u98 98),Z1657,Z1657⟩,⟨Z2677,(R (R Z7525 u34 34) u98 98),Z2677,Z2677⟩,Z3472⟩,⟨⟨Z992,(R (R (R Z4890 u8 8) u72 72) u120 120),Z992,Z992⟩,⟨(R u121 Z2106 121),(R Z6801 u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2862,Z7772,Z2862,Z2862⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1041 u68 68),Z4960,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z2220 u108 108),(R Z6876 u68 68),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2937 121),Z7845,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4088,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1307,Z5405,Z1307,Z1307⟩,⟨Z2409,Z7014,Z2409,Z2409⟩,(R u94 Z3188 94)⟩,⟨⟨(R u10 Z678 10),Z4528,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u94 Z1546 94),(R (R Z6061 u34 34) u98 98),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2554,Z7396,Z2554,Z2554⟩,(R Z3312 u120 120)⟩,⟨⟨Z819,(R (R Z4753 u8 8) u72 72),Z819,Z819⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R Z6557 u34 34) u98 98),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨(R u101 Z2734 101),(R (R (R Z7646 u24 24) u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u94 Z1132 94),Z5021,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z2278 37),Z6924,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u27 Z518 27),Z4168,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1387 91),(R (R Z5757 u36 36) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2436 44),(R (R Z7058 u34 34) u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3219⟩,⟨⟨(R Z719 u74 74),Z4595,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1580 91),(R (R Z6129 u34 34) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2616,(R (R Z7450 u34 34) u98 98),Z2616,Z2616⟩,Z3357⟩,⟨⟨Z901,(R (R (R Z4803 u8 8) u36 36) u72 72),Z901,Z901⟩,⟨(R u37 Z1959 37),Z6702,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7735 u34 34) u98 98),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3992 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R Z5047 u120 120),Z1167,Z1167⟩,⟨(R u101 Z2322 101),Z6945,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z4274 u36 36),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1422 91),(R Z5798 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2452 44),(R (R Z7133 u34 34) u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3266⟩,⟨⟨Z764,Z4676,Z764,Z764⟩,⟨Z1640,Z6332,Z1640,Z1640⟩,⟨Z2651,Z7483,Z2651,Z2651⟩,Z3417⟩,⟨⟨Z936,(R (R (R Z4863 u8 8) u36 36) u72 72),Z936,Z936⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z6769 u34 34) u68 68) u98 98),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2832,(R (R Z7758 u34 34) u98 98),Z2832,Z2832⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4024 u8 8) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1229,(R Z5098 u120 120),Z1229,Z1229⟩,⟨Z2371,(R (R Z6996 u34 34) u98 98),Z2371,Z2371⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z643 u5 5),(R Z4408 u120 120),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u94 Z1528 94),(R Z5870 u120 120),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R Z2484 u108 108),(R (R Z7353 u34 34) u98 98),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3282⟩,⟨⟨Z787,Z4728,Z787,Z787⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6469 u24 24),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2687,(R (R Z7529 u34 34) u98 98),Z2687,Z2687⟩,Z3495⟩,⟨⟨Z1009,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1009,Z1009⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z6820 u24 24) u68 68),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2870,Z7783,Z2870,Z2870⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3817,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1019,Z4910,Z1019,Z1019⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R (R Z6843 u34 34) u68 68) u98 98),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R Z2884 u24 24),Z7803,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R (R Z4034 u8 8) u72 72) u120 120),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5187 u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2380 u102 102),Z7001,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u121 Z3143 121)⟩,⟨⟨Z660,(R Z4456 u120 120),Z660,Z660⟩,⟨(R u94 Z1535 94),(R (R (R Z5990 u34 34) u68 68) u98 98),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u57 Z2499 57),(R (R Z7359 u34 34) u98 98),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3291⟩,⟨⟨(R Z799 u8 8),(R (R Z4737 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1787 u36 36),(R (R Z6538 u34 34) u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2695 u120 120),Z7541,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1060 21),Z4972,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u44 Z2229 44),Z6892,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u10 Z462 10),Z4122,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u27 Z1363 27),(R Z5490 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2418,Z7025,Z2418,Z2418⟩,Z3196⟩,⟨⟨(R u10 Z689 10),Z4542,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u94 Z1551 94),Z6078,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2578,(R (R (R Z7424 u24 24) u34 34) u98 98),Z2578,Z2578⟩,Z3319⟩,⟨⟨(R Z827 u72 72),(R (R (R Z4764 u8 8) u72 72) u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 Z1879 37),(R (R Z6564 u34 34) u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2757,(R (R (R Z7651 u24 24) u34 34) u98 98),Z2757,Z2757⟩,Z3595⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u98 98),Z3891,(R (R (R Z87 u68 68) u74 74) u98 98),(R (R (R Z87 u68 68) u74 74) u98 98)⟩,⟨Z1137,Z5029,Z1137,Z1137⟩,⟨(R u37 Z2291 37),Z6930,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z548 91),Z4182,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1392 91),(R Z5771 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2441 44),Z7089,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3240⟩,⟨⟨Z733,(R Z4634 u120 120),Z733,Z733⟩,⟨(R u91 Z1591 91),Z6258,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2627,Z7462,Z2627,Z2627⟩,Z3376⟩,⟨⟨Z920,(R (R Z4817 u8 8) u72 72),Z920,Z920⟩,⟨(R u37 Z1970 37),(R (R Z6719 u24 24) u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2807,(R (R Z7740 u34 34) u98 98),Z2807,Z2807⟩,Z3666⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4004 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1182,Z5055,Z1182,Z1182⟩,⟨(R Z2350 u38 38),Z6954,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3089⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4308,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1427 91),Z5816,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2464,Z7146,Z2464,Z2464⟩,Z3271⟩,⟨⟨Z772,(R Z4696 u120 120),Z772,Z772⟩,⟨(R u94 Z1646 94),Z6344,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2660,(R Z7504 u24 24),Z2660,Z2660⟩,Z3446⟩,⟨⟨(R u91 Z971 91),(R (R Z4869 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z6783 u34 34) u68 68) u98 98),(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7763 u34 34) u98 98),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3824,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1030,Z4947,Z1030,Z1030⟩,⟨(R u44 Z2175 44),(R (R (R Z6847 u34 34) u68 68) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2930 121),Z7811,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4042 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5375 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2386,Z7006,Z2386,Z2386⟩,Z3158⟩,⟨⟨Z669,(R Z4500 u120 120),Z669,Z669⟩,⟨(R u94 Z1539 94),(R Z6006 u68 68),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u121 Z2529 121),Z7364,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3297⟩,⟨⟨Z804,(R (R Z4742 u8 8) u72 72),Z804,Z804⟩,⟨Z1801,(R (R Z6546 u34 34) u98 98),Z1801,Z1801⟩,⟨Z2700,Z7555,Z2700,Z2700⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4987 u120 120),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u44 Z2236 44),Z6897,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u10 Z475 10),Z4146,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1379 91),(R Z5721 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2427,Z7029,Z2427,Z2427⟩,(R u94 Z3200 94)⟩,⟨⟨(R u94 Z705 94),Z4552,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1559 27),Z6090,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2588 u98 98),(R Z7430 u24 24),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3327⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6568 u34 34) u98 98),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2771,(R Z7663 u24 24),Z2771,Z2771⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3980 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 Z1141 94),Z5036,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u101 Z2307 101),(R (R Z6936 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z557 91),Z4226,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1398 27),(R Z5780 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2445,(R (R (R Z7108 u24 24) u34 34) u98 98),Z2445,Z2445⟩,Z3258⟩,⟨⟨Z754,(R Z4659 u120 120),Z754,Z754⟩,⟨(R u91 Z1598 91),Z6288,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2641,Z7466,Z2641,Z2641⟩,Z3384⟩,⟨⟨Z929,(R (R Z4856 u8 8) u72 72),Z929,Z929⟩,⟨(R u37 Z1974 37),(R Z6725 u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2815,(R (R Z7745 u34 34) u98 98),Z2815,Z2815⟩,Z3691⟩⟩,⟨⟨⟨Z247,(R (R (R Z4012 u8 8) u36 36) u72 72),Z247,Z247⟩,⟨Z1194,Z5066,Z1194,Z1194⟩,⟨(R Z2355 u38 38),(R Z6976 u24 24),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3101 u108 108)⟩,⟨⟨Z618,Z4348,Z618,Z618⟩,⟨Z1446,Z5851,Z1446,Z1446⟩,⟨Z2471,Z7301,Z2471,Z2471⟩,Z3275⟩,⟨⟨Z776,(R Z4712 u120 120),Z776,Z776⟩,⟨Z1650,(R (R Z6364 u34 34) u98 98),Z1650,Z1650⟩,⟨(R Z2673 u36 36),(R Z7510 u24 24),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3465⟩,⟨⟨(R u91 Z980 91),(R (R Z4886 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2096 121),(R (R (R Z6796 u34 34) u68 68) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2858 u103 103),(R (R Z7767 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1038 u68 68),(R Z4956 u36 36),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z2214,(R Z6860 u68 68),Z2214,Z2214⟩,⟨(R u121 Z2934 121),Z7835,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z352 u103 103),Z4052,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5379 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2404,Z7011,Z2404,Z2404⟩,(R Z3181 u30 30)⟩,⟨⟨Z673,Z4524,Z673,Z673⟩,⟨(R u94 Z1543 94),(R Z6024 u68 68),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2542,Z7374,Z2542,Z2542⟩,Z3306⟩,⟨⟨Z813,(R (R Z4748 u8 8) u72 72),Z813,Z813⟩,⟨(R Z1817 u103 103),(R (R Z6552 u34 34) u98 98),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7565,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3564⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R u21 Z1102 21),(R Z5014 u36 36),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6920 u24 24),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u10 Z482 10),Z4158,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1383 91),(R Z5747 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2433 u103 103),Z7035,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R u94 Z3204 94)⟩,⟨⟨Z712,(R (R Z4576 u36 36) u120 120),Z712,Z712⟩,⟨(R u27 Z1570 27),Z6097,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2593 u98 98),(R (R Z7447 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3352⟩,⟨⟨Z894,(R (R (R Z4795 u8 8) u72 72) u120 120),Z894,Z894⟩,⟨(R u101 Z1902 101),Z6594,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2784,(R Z7678 u24 24),Z2784,Z2784⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3988 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1162 21),Z5042,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z2316 101),Z6942,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u44 Z574 44),Z4250,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1402 27),Z5789,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2449,(R (R Z7129 u34 34) u98 98),Z2449,Z2449⟩,Z3263⟩,⟨⟨Z759,Z4668,Z759,Z759⟩,⟨(R Z1631 u24 24),(R (R Z6312 u34 34) u98 98),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2647,Z7478,Z2647,Z2647⟩,Z3412⟩,⟨⟨Z933,(R (R (R Z4860 u8 8) u36 36) u72 72),Z933,Z933⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z6729 u68 68),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2829,(R (R Z7755 u34 34) u98 98),Z2829,Z2829⟩,Z3726⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4020 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1198 u85 85),Z5085,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2361,(R (R Z6992 u34 34) u98 98),Z2361,Z2361⟩,(R u57 Z3106 57)⟩,⟨⟨Z637,Z4367,Z637,Z637⟩,⟨(R u94 Z1483 94),(R Z5858 u120 120),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2481,(R Z7337 u24 24),Z2481,Z2481⟩,Z3279⟩,⟨⟨Z781,Z4723,Z781,Z781⟩,⟨Z1659,(R (R (R Z6454 u24 24) u34 34) u98 98),Z1659,Z1659⟩,⟨Z2681,(R (R Z7526 u34 34) u98 98),Z2681,Z2681⟩,Z3475⟩,⟨⟨Z999,(R (R Z4891 u8 8) u72 72),Z999,Z999⟩,⟨(R u121 Z2109 121),(R Z6803 u68 68),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2864,Z7773,Z2864,Z2864⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1043 21),(R Z4962 u120 120),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R Z2221 u108 108),(R Z6881 u68 68),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z443 65),(R Z4108 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u10 Z1321 10),(R Z5408 u120 120),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2411,Z7015,Z2411,Z2411⟩,Z3192⟩,⟨⟨Z680,Z4532,Z680,Z680⟩,⟨(R u94 Z1547 94),(R (R Z6062 u34 34) u98 98),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2559,(R (R Z7401 u34 34) u98 98),Z2559,Z2559⟩,(R Z3314 u120 120)⟩,⟨⟨Z822,(R (R (R Z4758 u8 8) u36 36) u72 72),Z822,Z822⟩,⟨(R (R Z1867 u68 68) u98 98),(R (R Z6558 u34 34) u98 98),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u101 Z2738 101),(R (R (R Z7647 u24 24) u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3575⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3882,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1133,Z5022,Z1133,Z1133⟩,⟨(R u37 Z2284 37),Z6926,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u27 Z522 27),(R Z4176 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1388 91),(R Z5758 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2437,Z7065,Z2437,Z2437⟩,Z3220⟩,⟨⟨Z724,(R Z4608 u120 120),Z724,Z724⟩,⟨(R u91 Z1584 91),(R (R Z6130 u34 34) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2619,(R (R Z7451 u34 34) u98 98),Z2619,Z2619⟩,Z3359⟩,⟨⟨Z904,(R (R Z4807 u8 8) u72 72),Z904,Z904⟩,⟨(R u37 Z1960 37),Z6704,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z7736 u34 34) u98 98),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3651⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z3996 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1168,Z5048,Z1168,Z1168⟩,⟨Z2325,(R Z6947 u24 24),Z2325,Z2325⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u44 Z583 44),Z4288,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1423 91),Z5799,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2453 44),(R (R Z7134 u34 34) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3267⟩,⟨⟨Z765,(R Z4680 u120 120),Z765,Z765⟩,⟨Z1641,Z6333,Z1641,Z1641⟩,⟨Z2652,Z7484,Z2652,Z2652⟩,Z3420⟩,⟨⟨(R u27 Z941 27),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R Z6771 u68 68),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨Z2843,(R (R Z7759 u34 34) u98 98),Z2843,Z2843⟩,Z3742⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4026 u8 8) u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1232,Z5141,Z1232,Z1232⟩,⟨Z2374,(R (R Z6997 u34 34) u98 98),Z2374,Z2374⟩,(R u121 Z3136 121)⟩,⟨⟨Z645,Z4416,Z645,Z645⟩,⟨(R u94 Z1529 94),(R Z5871 u120 120),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2485,(R (R Z7354 u34 34) u98 98),Z2485,Z2485⟩,Z3283⟩,⟨⟨Z789,Z4732,Z789,Z789⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6471 u24 24),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2688,(R (R Z7530 u34 34) u98 98),Z2688,Z2688⟩,Z3496⟩,⟨⟨(R Z1011 u24 24),(R (R Z4902 u8 8) u72 72),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6824 u24 24) u68 68),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2871,Z7786,Z2871,Z2871⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3820,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1022,Z4912,Z1022,Z1022⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z6844 u34 34) u68 68) u98 98),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R Z2885 u24 24),Z7807,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R (R Z4036 u8 8) u72 72) u120 120),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5189 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2381 u102 102),Z7003,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u121 Z3144 121)⟩,⟨⟨Z665,Z4460,Z665,Z665⟩,⟨(R u94 Z1536 94),(R (R (R Z5992 u34 34) u68 68) u98 98),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u121 Z2516 121),(R (R Z7360 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3293⟩,⟨⟨(R Z801 u8 8),(R (R Z4739 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1788 u36 36),(R (R Z6539 u34 34) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2696 u120 120),Z7544,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4984,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u44 Z2230 44),Z6893,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u10 Z463 10),Z4131,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u27 Z1364 27),(R Z5495 u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2420,Z7026,Z2420,Z2420⟩,(R u94 Z3197 94)⟩,⟨⟨Z699,Z4544,Z699,Z699⟩,⟨(R u94 Z1552 94),Z6084,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2580,(R Z7425 u24 24),Z2580,Z2580⟩,Z3321⟩,⟨⟨(R Z828 u72 72),(R (R Z4765 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 Z1880 37),(R (R Z6565 u34 34) u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2764,(R Z7656 u24 24),Z2764,Z2764⟩,Z3613⟩⟩,⟨⟨⟨Z88,(R (R Z3974 u8 8) u72 72),Z88,Z88⟩,⟨(R u94 Z1138 94),(R Z5032 u120 120),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u37 Z2294 37),Z6931,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z550 91),Z4184,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1393 91),(R (R Z5775 u36 36) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2442 44),Z7090,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3245⟩,⟨⟨Z739,(R Z4636 u120 120),Z739,Z739⟩,⟨(R u91 Z1592 91),Z6264,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2630,Z7463,Z2630,Z2630⟩,Z3378⟩,⟨⟨Z922,(R (R (R Z4849 u8 8) u36 36) u72 72),Z922,Z922⟩,⟨(R u37 Z1971 37),(R (R (R Z6721 u34 34) u68 68) u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2808,(R (R Z7742 u34 34) u98 98),Z2808,Z2808⟩,Z3670⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4006 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1183,Z5056,Z1183,Z1183⟩,⟨(R Z2351 u38 38),Z6957,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3096⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),Z4320,(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨(R u91 Z1428 91),Z5820,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2465,Z7166,Z2465,Z2465⟩,Z3272⟩,⟨⟨Z773,Z4700,Z773,Z773⟩,⟨(R u94 Z1647 94),(R (R Z6361 u34 34) u98 98),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2662,(R Z7506 u24 24),Z2662,Z2662⟩,Z3447⟩,⟨⟨(R u91 Z973 91),(R (R Z4873 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u57 Z2067 57),(R Z6785 u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7764 u34 34) u98 98),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1033,(R Z4948 u120 120),Z1033,Z1033⟩,⟨Z2207,(R Z6848 u68 68),Z2207,Z2207⟩,⟨(R u121 Z2931 121),Z7814,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4044 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5376 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2389,Z7007,Z2389,Z2389⟩,Z3160⟩,⟨⟨Z670,Z4512,Z670,Z670⟩,⟨(R u94 Z1540 94),(R Z6012 u68 68),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u121 Z2532 121),Z7371,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3300⟩,⟨⟨Z806,(R (R Z4743 u8 8) u72 72),Z806,Z806⟩,⟨(R Z1812 u103 103),(R (R Z6547 u34 34) u98 98),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u37 Z2703 37),Z7558,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5005,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u44 Z2239 44),Z6898,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u10 Z478 10),Z4154,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1380 91),Z5723,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2429 u103 103),Z7032,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3201⟩,⟨⟨Z706,(R Z4564 u36 36),Z706,Z706⟩,⟨(R u27 Z1560 27),Z6092,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2590 u98 98),(R Z7431 u24 24),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3339⟩,⟨⟨(R u65 Z866 65),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1898 101),Z6570,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2776 u38 38),(R Z7665 u24 24),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3982 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1144 u85 85),(R Z5038 u120 120),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z2310 101),Z6937,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z558 91),(R Z4240 u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1399 27),(R (R Z5783 u36 36) u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2446 44),(R Z7110 u24 24),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3259⟩,⟨⟨Z755,(R Z4660 u120 120),Z755,Z755⟩,⟨Z1606,(R (R Z6309 u34 34) u98 98),Z1606,Z1606⟩,⟨Z2642,Z7474,Z2642,Z2642⟩,Z3385⟩,⟨⟨Z930,(R (R Z4857 u8 8) u72 72),Z930,Z930⟩,⟨Z2011,(R Z6726 u68 68),Z2011,Z2011⟩,⟨Z2817,(R (R Z7746 u34 34) u98 98),Z2817,Z2817⟩,Z3692⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4014 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1195 u85 85),Z5070,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2356,(R Z6977 u24 24),Z2356,Z2356⟩,(R Z3102 u108 108)⟩,⟨⟨Z621,(R Z4356 u120 120),Z621,Z621⟩,⟨Z1447,(R Z5853 u120 120),Z1447,Z1447⟩,⟨Z2475,(R (R Z7310 u34 34) u98 98),Z2475,Z2475⟩,Z3276⟩,⟨⟨Z777,(R Z4716 u120 120),Z777,Z777⟩,⟨Z1651,Z6372,Z1651,Z1651⟩,⟨Z2675,(R (R Z7522 u34 34) u98 98),Z2675,Z2675⟩,Z3469⟩,⟨⟨Z985,(R (R Z4887 u8 8) u72 72),Z985,Z985⟩,⟨(R u121 Z2100 121),(R Z6798 u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2860,(R (R Z7768 u34 34) u98 98),Z2860,Z2860⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1039 u68 68),Z4957,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z2217 u108 108),(R Z6861 u68 68),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2935 121),Z7836,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z406,Z4067,Z406,Z406⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5403,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2406,Z7012,Z2406,Z2406⟩,Z3186⟩,⟨⟨Z675,Z4526,Z675,Z675⟩,⟨(R u94 Z1544 94),Z6038,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2548,Z7375,Z2548,Z2548⟩,Z3309⟩,⟨⟨Z815,(R (R Z4749 u8 8) u72 72),Z815,Z815⟩,⟨Z1850,(R (R Z6554 u34 34) u98 98),Z1850,Z1850⟩,⟨(R u101 Z2729 101),(R (R (R Z7643 u24 24) u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1105 21),(R (R Z5017 u36 36) u120 120),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6922 u34 34) u98 98),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u10 Z483 10),Z4163,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1384 91),Z5750,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2434 u103 103),Z7036,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3205⟩,⟨⟨(R u94 Z713 94),(R Z4578 u36 36),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u27 Z1571 27),Z6099,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,(R (R Z7448 u34 34) u98 98),Z2594,Z2594⟩,Z3353⟩,⟨⟨Z896,(R (R Z4796 u8 8) u72 72),Z896,Z896⟩,⟨(R u101 Z1903 101),Z6596,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2797,(R Z7680 u24 24),Z2797,Z2797⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3990 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1163 21),(R Z5043 u120 120),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z2317 101),Z6943,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u10 Z576 10),Z4256,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1403 27),Z5793,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2450,(R (R Z7131 u34 34) u98 98),Z2450,Z2450⟩,Z3264⟩,⟨⟨Z760,Z4671,Z760,Z760⟩,⟨(R (R Z1632 u24 24) u30 30),Z6316,(R (R Z1632 u24 24) u30 30),(R (R Z1632 u24 24) u30 30)⟩,⟨Z2648,Z7479,Z2648,Z2648⟩,Z3413⟩,⟨⟨Z934,(R (R (R Z4861 u8 8) u36 36) u72 72),Z934,Z934⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6730 u68 68),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2830,(R (R Z7756 u34 34) u98 98),Z2830,Z2830⟩,Z3727⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z4022 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1200 u85 85),(R Z5092 u36 36),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2367,(R (R Z6993 u34 34) u98 98),Z2367,Z2367⟩,(R u57 Z3111 57)⟩,⟨⟨(R Z639 u5 5),Z4368,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1499 u85 85),(R Z5863 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2482 u108 108),(R Z7338 u24 24),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3280⟩,⟨⟨Z783,Z4724,Z783,Z783⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z6455 u24 24) u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2682,(R (R Z7527 u34 34) u98 98),Z2682,Z2682⟩,Z3489⟩,⟨⟨Z1003,(R (R (R Z4898 u8 8) u72 72) u120 120),Z1003,Z1003⟩,⟨Z2112,(R Z6804 u68 68),Z2112,Z2112⟩,⟨Z2865,Z7774,Z2865,Z2865⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1047 21),Z4963,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u44 Z2224 44),(R Z6882 u68 68),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z447 65),Z4112,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1329 u30 30),Z5409,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2412,Z7022,Z2412,Z2412⟩,(R u94 Z3193 94)⟩,⟨⟨(R u10 Z682 10),Z4536,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u94 Z1548 94),(R (R Z6063 u34 34) u98 98),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2568,Z7405,Z2568,Z2568⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z824 u72 72),(R (R Z4759 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R Z6559 u34 34) u98 98),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨(R u101 Z2740 101),(R (R (R Z7648 u24 24) u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1134,(R Z5025 u120 120),Z1134,Z1134⟩,⟨(R u37 Z2285 37),Z6927,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u27 Z531 27),Z4178,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1389 91),(R Z5761 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2438,(R (R Z7072 u34 34) u98 98),Z2438,Z2438⟩,Z3233⟩,⟨⟨Z726,Z4612,Z726,Z726⟩,⟨(R u91 Z1585 91),(R (R Z6131 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2621,(R (R Z7452 u34 34) u98 98),Z2621,Z2621⟩,Z3372⟩,⟨⟨Z906,(R (R (R Z4809 u8 8) u72 72) u120 120),Z906,Z906⟩,⟨(R u37 Z1961 37),(R Z6713 u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2804 u102 102),(R (R Z7737 u34 34) u98 98),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z3998 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1173 u24 24),(R Z5051 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2329,(R (R Z6949 u34 34) u98 98),Z2329,Z2329⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u44 Z585 44),Z4296,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1424 91),(R Z5811 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2454 44),(R (R Z7135 u34 34) u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3268⟩,⟨⟨Z768,Z4684,Z768,Z768⟩,⟨Z1642,Z6335,Z1642,Z1642⟩,⟨Z2654,Z7485,Z2654,Z2654⟩,Z3441⟩,⟨⟨(R u27 Z945 27),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R Z6774 u68 68),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2845,(R (R Z7760 u34 34) u98 98),Z2845,Z2845⟩,Z3743⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R Z4028 u8 8) u72 72),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1248 u72 72),Z5177,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2376 u102 102),(R (R Z6998 u34 34) u98 98),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u121 Z3137 121)⟩,⟨⟨Z648,Z4420,Z648,Z648⟩,⟨(R u94 Z1530 94),(R Z5953 u68 68),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2486 u108 108),(R (R Z7356 u34 34) u98 98),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3284⟩,⟨⟨Z790,(R (R Z4733 u8 8) u72 72),Z790,Z790⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6534 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2689,Z7531,Z2689,Z2689⟩,Z3508⟩,⟨⟨(R Z1012 u24 24),(R (R Z4903 u8 8) u72 72),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z6839 u34 34) u68 68) u98 98),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2873,Z7789,Z2873,Z2873⟩,Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29121 ok29121)
