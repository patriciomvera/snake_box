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
private def s26328 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774704902311346204) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 1135030259722092640) (lf 57728185999369) (lf 57728185999369)) (node (lf 129757137731724) (lf 8117504225823265783834) (lf 129757137731724) (lf 129757137731724)) (lf 7852564533)) (node (node (lf 188435) (lf 123157785346106) (lf 188435) (lf 188435)) (node (lf 1071961176664227982) (lf 1441843) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376087579) (lf 13288996934) (lf 6376087579) (lf 6376087579)) (lf 140204578824415)) (node (node (lf 51129505521691) (lf 9372080980121890029592) (lf 51129505521691) (lf 51129505521691)) (node (lf 8254890043) (lf 127555160834056) (lf 8254890043) (lf 8254890043)) (node (lf 141302345474209) (lf 8707854109065387671632) (lf 141302345474209) (lf 141302345474209)) (lf 3244303)) (node (node (lf 53330676293663) (lf 8264979113515059462196) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819226783) (lf 130851279847436) (lf 12819226783) (lf 12819226783)) (lf 8255283307) (lf 3260747))) (node (node (node (lf 1335443) (lf 86871619387416) (lf 1335443) (lf 1335443)) (node (lf 7181017123) (lf 2023432) (lf 7181017123) (lf 7181017123)) (node (lf 1513271053890756686) (lf 114359947362336) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2023655)) (node (node (lf 5838675991) (lf 16913072252) (lf 5838675991) (lf 5838675991)) (node (lf 1482805) (lf 14899634270) (lf 1482805) (lf 1482805)) (node (lf 1135030266232471708) (lf 114361826410556) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023743073)) (node (node (lf 51131384569869) (lf 900818891990007836) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504349) (lf 1153042459476590600) (lf 33539064504349) (lf 33539064504349)) (lf 59930430971941) (lf 3178785)) (node (node (lf 1008894837821505688) (lf 954868681635692608) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197744801) (lf 8560289126291302236172) (lf 141300197744801) (lf 141300197744801)) (lf 62129856929895) (lf 3293533))) (node (node (node (lf 1543626759) (lf 116558702215196) (lf 1543626759) (lf 1543626759)) (node (lf 59927477723173) (lf 1112477078420455438) (lf 59927477723173) (lf 59927477723173)) (node (lf 134155184283858) (lf 9445732852826087604256) (lf 134155184283858) (lf 134155184283858)) (lf 17114816699)) (node (node (lf 270361) (lf 17046683760) (lf 270361) (lf 270361)) (node (lf 1515671) (lf 999920075568562268) (lf 1515671) (lf 1515671)) (node (lf 139653010940062) (lf 122059750096976) (lf 139653010940062) (lf 139653010940062)) (lf 141304359002337)) (node (node (lf 18144022454287) (lf 1008892085954936860) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187765) (lf 84671790792716) (lf 106115557187765) (lf 106115557187765)) (lf 131407277777095) (lf 3309867)) (node (node (lf 95119098552483) (lf 1135024767264325718) (lf 95119098552483) (lf 95119098552483)) (node (lf 680003) (lf 8707601871202370748430) (lf 680003) (lf 680003)) (lf 139654017630382) (lf 3260781))) (node (node (node (lf 147337511018500) (lf 13423181868) (lf 147337511018500) (lf 147337511018500)) (node (lf 7449600047) (lf 12013797408) (lf 7449600047) (lf 7449600047)) (node (lf 8120967255) (lf 122056797306916) (lf 8120967255) (lf 8120967255)) (lf 141304224522429)) (node (node (lf 10404224882845128286226) (lf 1026930676404617240) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120705081) (lf 1062926485121237000) (lf 8120705081) (lf 8120705081)) (node (lf 6510321697) (lf 140753058660456) (lf 6510321697) (lf 6510321697)) (lf 3326211)) (node (node (lf 87421577519247) (lf 109962437984296) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808193998979228) (lf 8117306059743079727116) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 66528037642341) (lf 3326269)) (node (node (lf 3154452519) (lf 8412679184486756958292) (lf 3154452519) (lf 3154452519)) (node (lf 127557309112518) (lf 8117288053041151606810) (lf 127557309112518) (lf 127557309112518)) (lf 2007267) (lf 3539321)))) (node (node (node (node (lf 155655) (lf 864785690951942188) (lf 155655) (lf 155655)) (node (lf 128104447402149) (lf 1135032458745348196) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465167) (lf 8781587012478017601562) (lf 5436465167) (lf 5436465167)) (lf 16712114389)) (node (node (lf 14161207443) (lf 123158187999296) (lf 14161207443) (lf 14161207443)) (node (lf 97318457409704) (lf 120958091190364) (lf 97318457409704) (lf 97318457409704)) (node (lf 53332555767837) (lf 15570698344) (lf 53332555767837) (lf 53332555767837)) (lf 9445881521099734106302)) (node (node (lf 33537051025421) (lf 756690506821730332) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001528610971) (lf 13959299080) (lf 138001528610971) (lf 138001528610971)) (node (lf 1153045214564941984) (lf 8781650092559614853200) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3227925)) (node (node (lf 10625756967207516225564) (lf 954873084245606452) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1581121) (lf 8707754992490189996044) (lf 1581121) (lf 1581121)) (lf 1941613) (lf 3211601))) (node (node (node (lf 73733) (lf 116558433779736) (lf 73733) (lf 73733)) (node (lf 1342130966160048162) (lf 135804584968200) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 15034097864) (lf 129753110380576) (lf 15034097864) (lf 15034097864)) (lf 141303956283625)) (node (node (lf 10268893319) (lf 138552693194836) (lf 10268893319) (lf 10268893319)) (node (lf 103916265447589) (lf 15839158380) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332690001951) (lf 129754989428796) (lf 53332690001951) (lf 53332690001951)) (lf 70926889590881)) (node (node (lf 103914386186381) (lf 900822190524940316) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860061) (lf 1071986461069115400) (lf 68723570860061) (lf 68723570860061)) (lf 130307766132901) (lf 3195173)) (node (node (lf 1008911880453062808) (lf 9150593972437638709312) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557105825) (lf 8781695091172493295628) (lf 106115557105825) (lf 106115557105825)) (lf 69826438324327) (lf 3244383))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (node (lf 97318390243469) (lf 12013649934) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376054855) (lf 8781713116566119088160) (lf 6376054855) (lf 6376054855)) (lf 70926889492541)) (node (node (lf 101165808427158) (lf 7822122132363240767512) (lf 101165808427158) (lf 101165808427158)) (node (lf 1466519) (lf 1112519965682810988) (lf 1466519) (lf 1466519)) (node (lf 6510338141) (lf 140751448047696) (lf 6510338141) (lf 6510338141)) (lf 141304224751809)) (node (node (lf 52229017165839) (lf 1026906484464451612) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021037) (lf 9445426597056309575692) (lf 139100906021037) (lf 139100906021037)) (lf 9076870068535266394310) (lf 3391797)) (node (node (lf 99517413531813) (lf 1144037464077221984) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736546106338197510) (lf 108861181181966) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129856946257) (lf 3260783))) (node (node (node (lf 1171471) (lf 138550008840236) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594819598) (lf 1112511164489383968) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510256153) (lf 140748495257636) (lf 6510256153) (lf 6510256153)) (lf 9445872513900345000124)) (node (node (lf 102815008792731) (lf 8265096191712208519192) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622761) (lf 10334978056) (lf 12416622761) (lf 12416622761)) (node (lf 8657838161) (lf 8191291226307494019142) (lf 8657838161) (lf 8657838161)) (lf 3211529)) (node (node (lf 122608365592731) (lf 9297969755648862617644) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523358271) (lf 891809492638416908) (lf 8523358271) (lf 8523358271)) (lf 13282160193960349040680) (lf 3440961)) (node (node (lf 15503532199) (lf 9150593983432754987092) (lf 15503532199) (lf 15503532199)) (node (lf 745551) (lf 1062946279418331162) (lf 745551) (lf 745551)) (lf 2023603) (lf 3539325)))) (node (node (node (node (lf 548883) (lf 116555749425219) (lf 548883) (lf 548883)) (node (lf 128105521160357) (lf 76969236594696) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449862223) (lf 90170691190816) (lf 7449862223) (lf 7449862223)) (lf 16443547861)) (node (node (lf 3556974611) (lf 139650862661696) (lf 3556974611) (lf 3556974611)) (node (lf 434227) (lf 13959299123) (lf 434227) (lf 434227)) (node (lf 12839366271999406669852) (lf 1044943977013116998) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2105473)) (node (node (lf 4093911069) (lf 7084324429206577840156) (lf 4093911069) (lf 4093911069)) (node (lf 1126003273486450842) (lf 15838576648) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7181492323) (lf 8707863122861712195676) (lf 7181492323) (lf 7181492323)) (lf 3162395)) (node (node (lf 123705863954589) (lf 8265006138411358617658) (lf 123705863954589) (lf 123705863954589)) (node (lf 11806492703664705601592) (lf 8560226075896518934540) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 13429788193594314408036) (lf 3342673))) (node (node (node (lf 303109) (lf 136349643374616) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 140749501890568) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 8191291205416773091360) (lf 14430134419) (lf 14430134419)) (lf 1153058410315284664)) (node (node (lf 10671546503) (lf 138553498501216) (lf 10671546503) (lf 10671546503)) (node (lf 1098981675520925874) (lf 16577839214) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 105785658228184424664121374) (lf 114362497499206) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889394241)) (node (node (lf 121506840682637) (lf 8265006121918684200988) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221912093) (lf 7674485122781442850828) (lf 35738221912093) (lf 35738221912093)) (lf 1062977070778040484) (lf 3375401)) (node (node (lf 1017911383462019235) (lf 1135012667536048192) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197695665) (lf 84671925010446) (lf 141300197695665) (lf 141300197695665)) (lf 110620845065368920025317422) (lf 3514795))) (node (node (node (lf 22541666164743) (lf 125355600674856) (lf 22541666164743) (lf 22541666164743)) (node (lf 130304007577741) (lf 12013748250) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976533143) (lf 999895885306118180) (lf 122609976533143) (lf 122609976533143)) (lf 114852675792889672121417788)) (node (node (lf 101165808427158) (lf 900818891721572376) (lf 101165808427158) (lf 101165808427158)) (node (lf 2023591) (lf 96766418583560) (lf 2023591) (lf 2023591)) (node (lf 6510338129) (lf 130856648556636) (lf 6510338129) (lf 6510338129)) (lf 1157564759124213952)) (node (node (lf 88521357615247) (lf 1116978477548830748) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472885) (lf 7674566187574735667212) (lf 139101174472885) (lf 139101174472885)) (lf 9076870067985174806694) (lf 3408183)) (node (node (lf 99517413499013) (lf 126457259884646) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 127552879132686) (lf 127008023044231) (lf 127008023044231)) (lf 70926084186217) (lf 3441009))) (node (node (node (lf 9961593105864873598982) (lf 102266661453876) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131404458762415) (lf 1112518861070893088) (lf 131404458762415) (lf 131404458762415)) (node (lf 1549304248956272664) (lf 8707800041680603316260) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 2089087)) (node (node (lf 86871888846994) (lf 963853890657894424) (lf 86871888846994) (lf 86871888846994)) (node (lf 12953526425) (lf 10737680392) (lf 12953526425) (lf 12953526425)) (node (lf 123710025212113) (lf 9445669823322025230406) (lf 123710025212113) (lf 123710025212113)) (lf 3178765)) (node (node (lf 8191210140627843104918) (lf 9298023798844391161900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341871) (lf 8117414146134136815628) (lf 8523341871) (lf 8523341871)) (lf 136904835915945) (lf 3211591)) (node (node (lf 15503581351) (lf 1117009263874408532) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 114359544709146) (lf 876635) (lf 876635)) (lf 1859795) (lf 3309953)))) (node (node (node (node (lf 1204357) (lf 138546787516483) (lf 1204357) (lf 1204357)) (node (lf 1044936280432255142) (lf 103366105989128) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 62128917192783) (lf 103364830920736) (lf 62128917192783) (lf 62128917192783)) (lf 974951)) (node (node (lf 10182981046451145162756) (lf 15302459492) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1482931) (lf 14764703795) (lf 1482931) (lf 1482931)) (node (lf 15101305045) (lf 999920075367235676) (lf 15101305045) (lf 15101305045)) (lf 70927023841345)) (node (node (lf 51131384602653) (lf 774704905331245084) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026797) (lf 999913472794427400) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 9445777921807710224476) (lf 1876069) (lf 1876069)) (lf 3293467)) (node (node (lf 123705863938201) (lf 9298167921729048674362) (lf 123705863938201) (lf 123705863938201)) (node (lf 11806492703664571351072) (lf 8191345237617185357836) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 16980484325) (lf 3178845))) (node (node (node (lf 1006706695) (lf 98966515908636) (lf 1006706695) (lf 1006706695)) (node (lf 4094009357) (lf 16577036300) (lf 4094009357) (lf 4094009357)) (node (lf 7852499029) (lf 8191345248612301635616) (lf 7852499029) (lf 7852499029)) (lf 8389615707)) (node (node (lf 1253401) (lf 15435956326) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 1112503470458011718) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862815) (lf 129755660517446) (lf 140202833862815) (lf 140202833862815)) (lf 70926084087873)) (node (node (lf 8117414157133615939724) (lf 109961632677916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810909) (lf 8707502790911056789516) (lf 68723570810909) (lf 68723570810909)) (lf 61029942616135) (lf 3162411)) (node (node (lf 55528894341157) (lf 1008922878186094676) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933595545776) (lf 87970459942926) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 140203773452463) (lf 3309929))) (node (node (node (lf 9740061028098481635332) (lf 139649252048936) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062952877763625100) (lf 990890334647713818) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108007568553853078) (lf 8781496945983028166692) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304224719085)) (node (node (lf 50029859676187) (lf 900825488791437336) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362543157) (lf 936825693675814920) (lf 4362543157) (lf 4362543157)) (node (lf 53332689952801) (lf 130856782774366) (lf 53332689952801) (lf 53332689952801)) (lf 3195139)) (node (node (lf 122606352326807) (lf 9372080982320913285148) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808194401697964) (lf 9445453618654073847820) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 57731273498665) (lf 3178813)) (node (node (lf 8412490009117514285188) (lf 139651399532656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 126458200121478) (lf 8117504219226196017166) (lf 126458200121478) (lf 126458200121478)) (lf 13577380161132323209296) (lf 3506547))) (node (node (node (lf 11678113926) (lf 12080513076) (lf 11678113926) (lf 11678113926)) (node (lf 855780697969049742) (lf 11006828580) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8255152219) (lf 8781650068370359042084) (lf 8255152219) (lf 8255152219)) (lf 141304358985967)) (node (node (lf 1286173) (lf 9150593950447406153752) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 11006148616) (lf 16711622809) (lf 16711622809)) (node (lf 123710025113761) (lf 8707863110767084290118) (lf 123710025113761) (lf 123710025113761)) (lf 3293453)) (node (node (lf 18144022470681) (lf 1008900882047959084) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114341567) (lf 120955675049996) (lf 17114341567) (lf 17114341567)) (lf 1049465172316979368) (lf 3342663)) (node (node (lf 22542605918217) (lf 1008923971792142422) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712269) (lf 129752707727386) (lf 1712269) (lf 1712269)) (lf 8121131093) (lf 1638467))))) (node (node (node (node (node (lf 155653) (lf 954848888547205148) (lf 155653) (lf 155653)) (node (lf 10920940896786378440740) (lf 1144037459111051360) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5436465223) (lf 8191291202118238208026) (lf 5436465223) (lf 5436465223)) (lf 7852433461)) (node (node (lf 221203) (lf 12483166266) (lf 221203) (lf 221203)) (node (lf 106114751783081) (lf 1466544) (lf 106114751783081) (lf 106114751783081)) (node (lf 104576584825608357357961242) (lf 13960085584) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 140204578824383)) (node (node (lf 1946378253) (lf 900812294920142876) (lf 1946378253) (lf 1946378253)) (node (lf 94905178124558541550665754) (lf 12616957960) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345375905) (lf 9445723872015111913552) (lf 141302345375905) (lf 141302345375905)) (lf 3326223)) (node (node (lf 53328528777241) (lf 9297996781644673400884) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325167) (lf 140746884644876) (lf 17114325167) (lf 17114325167)) (lf 893035) (lf 3293515))) (node (node (node (lf 89070240841860) (lf 94568200896536) (lf 89070240841860) (lf 89070240841860)) (node (lf 7181033507) (lf 108863664209928) (lf 7181033507) (lf 7181033507)) (node (lf 1513271053890756686) (lf 120957017227296) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2023639)) (node (node (lf 5838725143) (lf 17047289982) (lf 5838725143) (lf 5838725143)) (node (lf 3825639461) (lf 16577708126) (lf 3825639461) (lf 3825639461)) (node (lf 1826911) (lf 120958896275516) (lf 1826911) (lf 1826911)) (lf 70927023743041)) (node (node (lf 88521223397517) (lf 810733702350274588) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570860085) (lf 1062971565098647560) (lf 68723570860085) (lf 68723570860085)) (lf 64328745918501) (lf 3211553)) (node (node (lf 8265006124671624773784) (lf 9298113881832055013440) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557171377) (lf 8707863078881247084556) (lf 106115557171377) (lf 106115557171377)) (lf 69826572574827) (lf 3342685))) (node (node (node (lf 2617368583) (lf 123155772080156) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 806234502782550030) (lf 59926403915789) (lf 59926403915789)) (node (lf 16376365269) (lf 8707908125872637149216) (lf 16376365269) (lf 16376365269)) (lf 139654890217658)) (node (node (lf 204809) (lf 138555109113976) (lf 204809) (lf 204809)) (node (lf 2023609) (lf 1112518865097424988) (lf 2023609) (lf 2023609)) (node (lf 1144037465621446814) (lf 127557308317776) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304359002305)) (node (node (lf 52229017165851) (lf 9150593952646429409308) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187741) (lf 7305604284502109274124) (lf 106115557187741) (lf 106115557187741)) (lf 131407277777063) (lf 3326251)) (node (node (lf 125905424130211) (lf 123158725001312) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 8781388847497343172622) (lf 1630279) (lf 1630279)) (lf 139654017630382) (lf 3309933))) (node (node (node (lf 147337511141389) (lf 123156845821996) (lf 147337511141389) (lf 147337511141389)) (node (lf 7449468943) (lf 10738393120) (lf 7449468943) (lf 7449468943)) (node (lf 6510272537) (lf 127554355527716) (lf 6510272537) (lf 6510272537)) (lf 139104664527037)) (node (node (lf 10404368998033204142098) (lf 109961364242456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825541145) (lf 1071933684510195720) (lf 3825541145) (lf 3825541145)) (node (lf 70925010313297) (lf 130857722298476) (lf 70925010313297) (lf 70925010313297)) (lf 3547567)) (node (node (lf 122606218076311) (lf 1117002670025932840) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564735) (lf 8191093036038052151308) (lf 1564735) (lf 1564735)) (lf 62129454227497) (lf 3350935)) (node (node (lf 6912548903) (lf 9150548947436481200212) (lf 6912548903) (lf 6912548903)) (node (lf 15570903238) (lf 90170288537626) (lf 15570903238) (lf 15570903238)) (lf 2007251) (lf 3187075)))) (node (node (node (node (lf 286727) (lf 1144008871808360492) (lf 286727) (lf 286727)) (node (lf 128104984289447) (lf 1135043453861691504) (lf 128104984289447) (lf 128104984289447)) (node (lf 6375989319) (lf 9445669799132769419290) (lf 6375989319) (lf 6375989319)) (lf 16712114357)) (node (node (lf 14161240211) (lf 12885819456) (lf 14161240211) (lf 14161240211)) (node (lf 105564995961004) (lf 12617932860) (lf 105564995961004) (lf 105564995961004)) (node (lf 68725987057693) (lf 15839133804) (lf 68725987057693) (lf 68725987057693)) (lf 9445881521099733975230)) (node (node (lf 51129237069837) (lf 9150341751067296202780) (lf 51129237069837) (lf 51129237069837)) (node (lf 855787295844221082) (lf 14764703752) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9445746397716005126304) (lf 9445732879214366670928) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3277077)) (node (node (lf 10625756967207516209176) (lf 1008916279774150708) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222010401) (lf 9445624755439914237964) (lf 35738222010401) (lf 35738222010401)) (lf 62129722712109) (lf 3244369))) (node (node (node (lf 2483101701) (lf 117657945423896) (lf 2483101701) (lf 2483101701)) (node (lf 1342130966965370924) (lf 135805524606984) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6107586579) (lf 130852622024736) (lf 6107586579) (lf 6107586579)) (lf 141303956185273)) (node (node (lf 14429659287) (lf 14362214486) (lf 14429659287) (lf 14429659287)) (node (lf 134702591025317) (lf 15838666860) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232909938719) (lf 130854501072956) (lf 52232909938719) (lf 52232909938719)) (lf 70926889590849)) (node (node (lf 121506572230797) (lf 8264979100320919928860) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221977645) (lf 1153051255569743880) (lf 35738221977645) (lf 35738221977645)) (lf 134705812644005) (lf 3227941)) (node (node (lf 303139) (lf 9298167925027583557696) (lf 303139) (lf 303139)) (node (lf 141300197728433) (lf 9445777877827245113356) (lf 141300197728433) (lf 141300197728433)) (lf 61030076833839) (lf 3277151))) (node (node (node (lf 13355835527) (lf 139648446742556) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577765) (lf 9530433550) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609976631495) (lf 11812503588) (lf 122609976631495) (lf 122609976631495)) (lf 70926889361469)) (node (node (lf 10738671766) (lf 702645112269930520) (lf 10738671766) (lf 10738671766)) (node (lf 1564839) (lf 639588113840177160) (lf 1564839) (lf 1564839)) (node (lf 53332690051153) (lf 122060555403356) (lf 53332690051153) (lf 53332690051153)) (lf 1157564759124410592)) (node (node (lf 52228882915343) (lf 9150611967044938924060) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021021) (lf 792721504742932492) (lf 139100906021021) (lf 139100906021021)) (lf 9076870068535266394278) (lf 3473717)) (node (node (lf 95119098552453) (lf 1035953272043389028) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736550504384708614) (lf 114358739402766) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 70926084202601) (lf 3285391))) (node (node (node (lf 1216014782356905990) (lf 139649520484396) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 97318524477583) (lf 1044923081459916832) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120868889) (lf 7674737337554715590692) (lf 8120868889) (lf 8120868889)) (lf 9445872513899808129212)) (node (node (lf 102814874558611) (lf 9150539907251877609496) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416622745) (lf 936833390257324040) (lf 12416622745) (lf 12416622745)) (node (lf 6510223393) (lf 8560226107782356140102) (lf 6510223393) (lf 6510223393)) (lf 3227913)) (node (node (lf 122606218043535) (lf 7084387488397454164012) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341807) (lf 1062946278478807052) (lf 4228341807) (lf 4228341807)) (lf 128108608659657) (lf 3522881)) (node (node (lf 11745419427) (lf 9298167936022699835476) (lf 11745419427) (lf 11745419427)) (node (lf 876623) (lf 103364428267546) (lf 876623) (lf 876623)) (lf 2056419) (lf 3383707)))) (node (node (node (node (lf 548899) (lf 123152819290179) (lf 548899) (lf 548899)) (node (lf 128105521225897) (lf 98415686025224) (lf 128105521225897) (lf 128105521225897)) (node (lf 6375989263) (lf 7674584212968361459744) (lf 6375989263) (lf 6375989263)) (lf 16443547829)) (node (node (lf 5704458259) (lf 14228717652) (lf 5704458259) (lf 5704458259)) (node (lf 483379) (lf 13960110160) (lf 483379) (lf 483379)) (node (lf 12839492374438441861148) (lf 990906279042711632) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023841401)) (node (node (lf 6241394717) (lf 900814493943431196) (lf 6241394717) (lf 6241394717)) (node (lf 1126004372998078618) (lf 15972810760) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504023779) (lf 8781650099156684619868) (lf 15504023779) (lf 15504023779)) (lf 3195163)) (node (node (lf 123705863954585) (lf 9298023806540972556346) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268288241696) (lf 8707800028486463782924) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 13429734148749317144620) (lf 3227993))) (node (node (node (lf 11074117765) (lf 86871887822876) (lf 11074117765) (lf 11074117765)) (node (lf 4094009381) (lf 9395658764) (lf 4094009381) (lf 4094009381)) (node (lf 117661972979858) (lf 8560226086891635212320) (lf 117661972979858) (lf 117661972979858)) (lf 1121531563521933496)) (node (node (lf 14429708439) (lf 139653010145376) (lf 14429708439) (lf 14429708439)) (node (lf 1098979476296319140) (lf 17181335680) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 105785658228184424395685918) (lf 120959567364166) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70926621089889)) (node (node (lf 121508719763613) (lf 864776897878818844) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311917) (lf 8117206980551277395980) (lf 68723839311917) (lf 68723839311917)) (lf 1099008066820260004) (lf 3424553)) (node (node (lf 1351717) (lf 1144019866925006912) (lf 1351717) (lf 1351717)) (node (lf 141300197695649) (lf 8117261024846317568014) (lf 141300197695649) (lf 141300197695649)) (lf 110621361578709332567638062) (lf 3408231))) (node (node (node (lf 9740061028098481635332) (lf 11275206696) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915460010125) (lf 16577151002) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108007568553951430) (lf 1062946280089419812) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 114852675792886373586534460)) (node (node (lf 12349341849) (lf 7822230218754297856024) (lf 12349341849) (lf 12349341849)) (node (lf 2023575) (lf 846753699786227720) (lf 2023575) (lf 2023575)) (node (lf 8657838175) (lf 140752253354076) (lf 8657838175) (lf 8657838175)) (lf 1157564758855778496)) (node (node (lf 105014166282395) (lf 1134992876326748188) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100905971869) (lf 8117288045344570212364) (lf 139100905971869) (lf 139100905971869)) (lf 1908841) (lf 3424567)) (node (node (lf 125906229436549) (lf 1117019164847833190) (lf 125906229436549) (lf 125906229436549)) (node (lf 126458200129735) (lf 129751902421006) (lf 126458200129735) (lf 126458200129735)) (lf 62129722695761) (lf 3482023))) (node (node (node (lf 96217938911367) (lf 105565196386356) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221903) (lf 1112519960582537248) (lf 131403519221903) (lf 131403519221903)) (node (lf 1549304248956256280) (lf 8707854084876131860516) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 70927023726687)) (node (node (lf 102265185861787) (lf 9150548914451132366872) (lf 102265185861787) (lf 102265185861787)) (node (lf 16711688377) (lf 936836688792256520) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490653) (lf 8707854103567829532742) (lf 141302345490653) (lf 141302345490653)) (lf 3195149)) (node (node (lf 8191210140627843104910) (lf 1008916279237279788) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575611) (lf 8560136003903971360780) (lf 12953575611) (lf 12953575611)) (lf 128108608430249) (lf 3227975)) (node (node (lf 15503515783) (lf 1135023662652325972) (lf 15503515783) (lf 15503515783)) (node (lf 1486246157188972610) (lf 120956614574106) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1859763) (lf 10469531676)))) (node (node (node (node (lf 1335429) (lf 1135043453861691459) (lf 1335429) (lf 1335429)) (node (lf 1044936280432255140) (lf 417800) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1513271053890756686) (lf 8117414157129253093408) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 974935)) (node (node (lf 10182981059645553180690) (lf 15436677222) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1532083) (lf 14765416540) (lf 1532083) (lf 1532083)) (node (lf 139103322218709) (lf 1071977669405294684) (lf 139103322218709) (lf 139103322218709)) (lf 70927023808625)) (node (node (lf 4093878285) (lf 9297933718055750565916) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026781) (lf 1044949469739221000) (lf 35738222026781) (lf 35738222026781)) (node (lf 59930430972003) (lf 9445795936206219739228) (lf 59930430972003) (lf 59930430972003)) (lf 3326235)) (node (node (lf 123708011454621) (lf 109964048597056) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691421857) (lf 8560280119092047478796) (lf 106115691421857) (lf 106115691421857)) (lf 139104127590573) (lf 3195229))) (node (node (node (lf 1543577607) (lf 102265050841116) (lf 1543577607) (lf 1543577607)) (node (lf 7315365933) (lf 1112503466565697548) (lf 7315365933) (lf 7315365933)) (node (lf 134155184283858) (lf 8560280130087163756576) (lf 134155184283858) (lf 134155184283858)) (lf 8389615675)) (node (node (lf 1677910025) (lf 136354877866086) (lf 1677910025) (lf 1677910025)) (node (lf 1515699) (lf 1062958375723958342) (lf 1515699) (lf 1515699)) (node (lf 140202699579551) (lf 130855172161606) (lf 140202699579551) (lf 140202699579551)) (lf 116061638510497148659695712)) (node (node (lf 990895282651873420) (lf 1117002669220626460) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570745373) (lf 9445372553860781031436) (lf 68723570745373) (lf 68723570745373)) (lf 108203214782563847118798886) (lf 3195179)) (node (node (lf 88253503491431971867082756) (lf 1026937276695609428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9445602264933595545760) (lf 90169483231246) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 17047609574) (lf 3178861))) (node (node (node (lf 1188972293469052932) (lf 98967589650476) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1433647) (lf 1071955127940530202) (lf 1433647) (lf 1433647)) (node (lf 6510272597) (lf 108862657576996) (lf 6510272597) (lf 6510272597)) (lf 141304224719037)) (node (node (lf 50031738724379) (lf 8265006119719660945432) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825639465) (lf 990868890009567240) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329633) (lf 140752387571806) (lf 70925010329633) (lf 70925010329633)) (lf 3227907)) (node (node (lf 105014166282383) (lf 1008916278968844328) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298023808194401697948) (lf 792723703766220812) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66528037642343) (lf 3195197)) (node (node (lf 8412526037914533249156) (lf 1135043458961997944) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035271) (lf 8191291195521168441358) (lf 128107132035271) (lf 128107132035271)) (lf 1007733) (lf 3252619))) (node (node (node (lf 11678236815) (lf 138550545711156) (lf 11678236815) (lf 11678236815)) (node (lf 1071961176731410598) (lf 16577232932) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241869851) (lf 8781713118765142343716) (lf 6241869851) (lf 6241869851)) (lf 141304358887647)) (node (node (lf 2214830107) (lf 9371954879332323426328) (lf 2214830107) (lf 2214830107)) (node (lf 9150449853405299277976) (lf 990882084149297160) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345490593) (lf 8781650087062056714310) (lf 141302345490593) (lf 141302345490593)) (lf 3326221)) (node (node (lf 53328528793629) (lf 1026915280557473836) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325103) (lf 122055186694156) (lf 12819325103) (lf 12819325103)) (lf 1117020816129196200) (lf 3162443)) (node (node (lf 57727112241161) (lf 9150593984532266614870) (lf 57727112241161) (lf 57727112241161)) (node (lf 1941725) (lf 130852219371546) (lf 1941725) (lf 1941725)) (lf 8121131061) (lf 14362001475))))) (node (node (node (node (node (lf 286725) (lf 1008892084880957468) (lf 286725) (lf 286725)) (node (lf 10920940896786378440712) (lf 9372063005305799114848) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 6376005711) (lf 8560226083593100328986) (lf 6376005711) (lf 6376005711)) (lf 16980582645)) (node (node (lf 679955) (lf 138550948364346) (lf 679955) (lf 679955)) (node (lf 864788446912544936) (lf 1441911) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1810525) (lf 14765391964) (lf 1810525) (lf 1810525)) (lf 140203773386943)) (node (node (lf 4093878299) (lf 8412471988117571960860) (lf 4093878299) (lf 4093878299)) (node (lf 105016045559963) (lf 990895278289027080) (lf 105016045559963) (lf 105016045559963)) (node (lf 1153045214564942032) (lf 8560289163674697580624) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178773)) (node (node (lf 10625612834976808796184) (lf 8265006135112823734324) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325151) (lf 7674737324360576057356) (lf 17114325151) (lf 17114325151)) (lf 8255299691) (lf 3342667))) (node (node (node (lf 1089541) (lf 102264782405656) (lf 1089541) (lf 1089541)) (node (lf 7181131811) (lf 135803645329416) (lf 7181131811) (lf 7181131811)) (node (lf 184725470445649) (lf 122056528871456) (lf 184725470445649) (lf 184725470445649)) (lf 8658034793)) (node (node (lf 10268893331) (lf 123159530176596) (lf 10268893331) (lf 10268893331)) (node (lf 4094074917) (lf 16577790056) (lf 4094074917) (lf 4094074917)) (node (lf 53332690034775) (lf 122058407919676) (lf 53332690034775) (lf 53332690034775)) (lf 70927023611969)) (node (node (lf 103914654638235) (lf 9297969746852769595420) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064438813) (lf 1071978764487606280) (lf 33539064438813) (lf 33539064438813)) (lf 128108474425509) (lf 3277089)) (node (node (lf 1008911880453079196) (lf 9371900858127027437632) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557171361) (lf 8781650055176219508748) (lf 106115557171361) (lf 106115557171361)) (lf 69826572574823) (lf 3162463))) (node (node (node (lf 4764852231) (lf 10469900316) (lf 4764852231) (lf 4764852231)) (node (lf 59927477723149) (lf 846775145766289422) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761367) (lf 8781695102167609573408) (lf 1761367) (lf 1761367)) (lf 2072701)) (node (node (lf 2214797321) (lf 139654620758136) (lf 2214797321) (lf 2214797321)) (node (lf 1564851) (lf 1153042462899437660) (lf 1564851) (lf 1564851)) (node (lf 139652943757470) (lf 129756331606096) (lf 139652943757470) (lf 139652943757470)) (lf 141304358969537)) (node (node (lf 18144022421519) (lf 9298167905236374257692) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021045) (lf 7674539165976971395084) (lf 139100906021045) (lf 139100906021045)) (lf 131407143526599) (lf 3440943)) (node (node (lf 99517413499043) (lf 1117015866312949856) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736550504854511682) (lf 11812323342) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 62129856946281) (lf 3342701))) (node (node (node (lf 1206988891270258692) (lf 125355869110316) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 61026049777679) (lf 16577200160) (lf 61026049777679) (lf 61026049777679)) (node (lf 8120885273) (lf 129753378816036) (lf 8120885273) (lf 8120885273)) (lf 139104127525053)) (node (node (lf 10404369013426501156891) (lf 1135017067461705752) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120639529) (lf 1152998479010824200) (lf 8120639529) (lf 8120639529)) (node (lf 53332555735073) (lf 140753327095916) (lf 53332555735073) (lf 53332555735073)) (lf 3383707)) (node (node (lf 105014032031887) (lf 6862999537914772619308) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592303) (lf 8781388846397831544844) (lf 4362592303) (lf 4362592303)) (lf 66527500738601) (lf 3375425)) (node (node (lf 6912598055) (lf 8412724220483030745172) (lf 6912598055) (lf 6912598055)) (node (lf 127557309112518) (lf 7674584209669826576410) (lf 127557309112518) (lf 127557309112518)) (lf 2007219) (lf 3219847)))) (node (node (node (node (lf 548871) (lf 1008911876090257472) (lf 548871) (lf 548871)) (node (lf 101716705222821) (lf 1144050653250650224) (lf 101716705222821) (lf 101716705222821)) (node (lf 7449731143) (lf 8707863086577828479002) (lf 7449731143) (lf 7449731143)) (lf 16980549845)) (node (node (lf 945853788618670227) (lf 136352327729216) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105564995961000) (lf 13289021510) (lf 105564995961000) (lf 105564995961000)) (node (lf 68725718556701) (lf 15973351534) (lf 68725718556701) (lf 68725718556701)) (lf 9445881518900173848766)) (node (node (lf 51131384569883) (lf 6641602571436743295004) (lf 51131384569883) (lf 51131384569883)) (node (lf 1126004373065261234) (lf 14898937864) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1153045214430625952) (lf 9445777915210640457808) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3293461)) (node (node (lf 88521357631641) (lf 1135017069340753972) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862567457) (lf 8117504218126684389388) (lf 70922862567457) (lf 70922862567457)) (lf 68727060930661) (lf 3260753))) (node (node (node (lf 106501) (lf 123155503644696) (lf 106501) (lf 106501)) (node (lf 1342130966965354530) (lf 130853897093128) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14430150867) (lf 140748226822176) (lf 14430150867) (lf 14430150867)) (lf 1153058410315284712)) (node (node (lf 10671546515) (lf 15033303136) (lf 10671546515) (lf 10671546515)) (node (lf 846777897163571364) (lf 16577822828) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 105785658228184424664186958) (lf 140750105870396) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926889525345)) (node (node (lf 121508719730843) (lf 9297996768450533867548) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221977629) (lf 78074720927756) (lf 35738221977629) (lf 35738221977629)) (lf 134706081079461) (lf 3309861)) (node (node (lf 11208532131) (lf 9371954901322555981888) (lf 11208532131) (lf 11208532131)) (node (lf 141300197728417) (lf 9445795892225754628108) (lf 141300197728417) (lf 141300197728417)) (lf 69826438291503) (lf 3293535))) (node (node (node (lf 13355901063) (lf 13423067166) (lf 13355901063) (lf 13355901063)) (node (lf 103915728511117) (lf 16577052686) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609976631447) (lf 936845490522816548) (lf 122609976631447) (lf 122609976631447)) (lf 68726792364093)) (node (node (lf 101165808427158) (lf 900814493674995736) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564823) (lf 693631310173929480) (lf 1564823) (lf 1564823)) (node (lf 70925010329693) (lf 127558113624156) (lf 70925010329693) (lf 70925010329693)) (lf 1157564759124410560)) (node (node (lf 86441664369572614550798358) (lf 1035913683719208988) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557138605) (lf 6936696424625011425292) (lf 106115557138605) (lf 106115557138605)) (lf 9076843046387410583718) (lf 3522869)) (node (node (lf 125906229469349) (lf 125357748256868) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768159698950) (lf 120955809267726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856913489) (lf 3309935))) (node (node (node (lf 1216014783430647814) (lf 13423198254) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 131403519221927) (lf 1044923082466983968) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120967193) (lf 8117504231320823922724) (lf 8120967193) (lf 8120967193)) (lf 9335178535360133824700)) (node (node (lf 102815008776339) (lf 9371900836136794882072) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622837) (lf 1062934181702746120) (lf 16711622837) (lf 16711622837)) (node (lf 8657838113) (lf 8707800060372300988486) (lf 8657838113) (lf 8657838113)) (lf 3260681)) (node (node (lf 122608365592719) (lf 900822191598682156) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341791) (lf 103363488743436) (lf 4228341791) (lf 4228341791)) (lf 128108608659625) (lf 3547567)) (node (node (lf 15503515811) (lf 1026937270790029396) (lf 15503515811) (lf 15503515811)) (node (lf 745539) (lf 8117414153830718210074) (lf 745539) (lf 745539)) (lf 2056403) (lf 3441023)))) (node (node (node (node (lf 9518817198302440767492) (lf 1117015860944044099) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1044931881915957412) (lf 76973799997448) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449731087) (lf 11812470816) (lf 7449731087) (lf 7449731087)) (lf 991351)) (node (node (lf 5704687641) (lf 14362935382) (lf 5704687641) (lf 5704687641)) (node (lf 417827) (lf 13959618640) (lf 417827) (lf 417827)) (node (lf 12839492372788973043740) (lf 999913478297469008) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023841393)) (node (node (lf 33537319477261) (lf 7822194192156302082076) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548349) (lf 17180917768) (lf 1548349) (lf 1548349)) (node (lf 15504007331) (lf 9445732885811436437596) (lf 15504007331) (lf 15504007331)) (lf 3244315)) (node (node (lf 123708011454623) (lf 109963645943866) (lf 123708011454623) (lf 123708011454623)) (node (lf 11806492703664705601568) (lf 8781587004781436207116) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 13429788193594314407980) (lf 3277145))) (node (node (node (lf 11007000709) (lf 92369446043676) (lf 11007000709) (lf 11007000709)) (node (lf 3020201997) (lf 12013633548) (lf 3020201997) (lf 3020201997)) (node (lf 1744981) (lf 8707800039481580060704) (lf 1744981) (lf 1744981)) (lf 1153058410315186360)) (node (node (lf 14429642887) (lf 15301738596) (lf 14429642887) (lf 14429642887)) (node (lf 1098981675319574692) (lf 17181892736) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 140202833862871) (lf 122059079008326) (lf 140202833862871) (lf 140202833862871)) (lf 70926621089857)) (node (node (lf 990879889489084556) (lf 954873082634993692) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 33538661785629) (lf 8190993956846249820172) (lf 33538661785629) (lf 33538661785629)) (lf 1099008067021611172) (lf 3457321)) (node (node (lf 29140078370853) (lf 9298276011418640646208) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197630113) (lf 8707556835206096961550) (lf 141300197630113) (lf 141300197630113)) (lf 110621361578709332299202606) (lf 3424615))) (node (node (node (lf 1188963496369373188) (lf 136350717116456) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304812884133) (lf 891811142845382682) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108007568553951382) (lf 1071953479344177188) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224768237)) (node (node (lf 1269787) (lf 900822190256504856) (lf 1269787) (lf 1269787)) (node (lf 9076653869361316282518) (lf 9395339272) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510338081) (lf 127558247841886) (lf 6510338081) (lf 6510338081)) (lf 1157563659344150720)) (node (node (lf 122606352326811) (lf 1144000075715706908) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100905906333) (lf 8560009903114404757516) (lf 139100905906333) (lf 139100905906333)) (lf 62129454243941) (lf 3522871)) (node (node (lf 6641602578041397330052) (lf 136352864600176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117661167575174) (lf 130851414065166) (lf 117661167575174) (lf 117661167575174)) (lf 70926084186193) (lf 3539313))) (node (node (node (lf 95668115988614) (lf 13423247412) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403384938639) (lf 11006271524) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376104027) (lf 8781641061171104284708) (lf 6376104027) (lf 6376104027)) (lf 70927023726655)) (node (node (lf 102265051635858) (lf 9371909843336049639448) (lf 102265051635858) (lf 102265051635858)) (node (lf 12416524441) (lf 1062937480237678600) (lf 12416524441) (lf 12416524441)) (node (lf 123710025212065) (lf 8781641079862801956934) (lf 123710025212065) (lf 123710025212065)) (lf 3244301)) (node (node (lf 8191210140077751713934) (lf 1135017068803883052) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 108861046964236) (lf 12953575599) (lf 12953575599)) (lf 136904835899561) (lf 3260743)) (node (node (lf 8486285992611741450374) (lf 1144030862041284692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1810641) (lf 122056126218266) (lf 1810641) (lf 1810641)) (lf 1728691) (lf 11543273516)))) (node (node (node (node (lf 1204359) (lf 1144050653250650179) (lf 1204359) (lf 1204359)) (node (lf 3154485283) (lf 1466376) (lf 3154485283) (lf 3154485283)) (node (lf 184724396580942) (lf 8191201133424225517600) (lf 184724396580942) (lf 184724396580942)) (lf 2040055)) (node (node (lf 10182981059645553180676) (lf 1638512) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1466531) (lf 14764925020) (lf 1466531) (lf 1466531)) (node (lf 15101304989) (lf 1071978768916922462) (lf 15101304989) (lf 15101304989)) (lf 70927023808609)) (node (node (lf 6241361933) (lf 6862999529118679597084) (lf 6241361933) (lf 6241361933)) (node (lf 68723839311931) (lf 1062963868517138440) (lf 68723839311931) (lf 68723839311931)) (node (lf 59930162520101) (lf 8781695136252470034526) (lf 59930162520101) (lf 59930162520101)) (lf 3440927)) (node (node (lf 123708011454617) (lf 1117002671636545600) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691323553) (lf 8707854071681992327180) (lf 106115691323553) (lf 106115691323553)) (lf 138554371768492) (lf 3244381))) (node (node (node (lf 2617319431) (lf 105563585773596) (lf 2617319431) (lf 2617319431)) (node (lf 7315234829) (lf 1112511163147206668) (lf 7315234829) (lf 7315234829)) (node (lf 14765695186) (lf 9445723845626832846880) (lf 14765695186) (lf 14765695186)) (lf 17114833147)) (node (node (lf 1677910025) (lf 16643981424) (lf 1677910025) (lf 1677910025)) (node (lf 1564857) (lf 1071965574978715718) (lf 1564857) (lf 1564857)) (node (lf 139653010940118) (lf 140750776959046) (lf 139653010940118) (lf 139653010940118)) (lf 116061638510497148122693696)) (node (node (lf 990895282853224588) (lf 1135017067730141212) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 95509714830349899919622172) (lf 5903651734897633214476) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 131407277777123) (lf 3244331)) (node (node (lf 88255274378863047984037892) (lf 1008923977697722454) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9445602264933327044768) (lf 8117306060842591354894) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16040902830) (lf 3195245))) (node (node (node (lf 1155085) (lf 102266124582956) (lf 1155085) (lf 1155085)) (node (lf 3154436111) (lf 1112519960179884058) (lf 3154436111) (lf 3154436111)) (node (lf 8120885333) (lf 114360215797796) (lf 8120885333) (lf 8120885333)) (lf 141304224653533)) (node (node (lf 50031738740763) (lf 954873082366558232) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120639541) (lf 999876089398525960) (lf 8120639541) (lf 8120639541)) (node (lf 6510321745) (lf 129757942218856) (lf 6510321745) (lf 6510321745)) (lf 3293443)) (node (node (lf 122606352326799) (lf 1026930677478359080) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808194401632412) (lf 90169349013516) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 62129454243881) (lf 3277117)) (node (node (lf 8412526040113556504708) (lf 1144050658216755320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127557309112518) (lf 6936696432321592819738) (lf 127557309112518) (lf 127557309112518)) (lf 111830139851395718072385586) (lf 3408249))) (node (node (node (lf 95668115988614) (lf 105565599039546) (lf 95668115988614) (lf 95668115988614)) (node (lf 1071953480082833550) (lf 1112503468176310308) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6376087635) (lf 9445795905419894161444) (lf 6376087635) (lf 6376087635)) (lf 141304358887615)) (node (node (lf 18143888236557) (lf 1143997876692451352) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 1062939679260966920) (lf 1531963) (lf 1531963)) (node (lf 141302345474257) (lf 9445777909713082318918) (lf 141302345474257) (lf 141302345474257)) (lf 3162383)) (node (node (lf 35736342749209) (lf 7084387492795500675124) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325087) (lf 127552744914956) (lf 12819325087) (lf 12819325087)) (lf 1117020815994978472) (lf 3195211)) (node (node (lf 31338833158153) (lf 9150611998930776129622) (lf 31338833158153) (lf 31338833158153)) (node (lf 1810573) (lf 140747824168986) (lf 1810573) (lf 1810573)) (lf 8389566565) (lf 15033172035))))) (node (node (node (node (node (lf 548869) (lf 1116978477548462108) (lf 548869) (lf 548869)) (node (lf 97318121824421) (lf 1117018059967430756) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449747535) (lf 8707800036183045177370) (lf 7449747535) (lf 7449747535)) (lf 16712114405)) (node (node (lf 10403111059) (lf 13423345728) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544936) (lf 120958090969139) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 68725987057749) (lf 14899609694) (lf 68725987057749) (lf 68725987057749)) (lf 9445881521099734106334)) (node (node (lf 6241361947) (lf 8486258964412544385052) (lf 6241361947) (lf 6241361947)) (node (lf 138001394393243) (lf 13288128520) (lf 138001394393243) (lf 138001394393243)) (node (lf 1013431976714698912) (lf 8707863116264642429008) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195157)) (node (node (lf 10625756950164884652056) (lf 9298023803242437673012) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9371810785588751483038) (lf 8117459182130410602508) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 909419) (lf 3178833))) (node (node (node (lf 872488965) (lf 13423018008) (lf 872488965) (lf 872488965)) (node (lf 1342104577880981538) (lf 120958292295688) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 15101206729) (lf 127554087092256) (lf 15101206729) (lf 15101206729)) (lf 113643749955258445950943288)) (node (node (lf 10671562903) (lf 136353669906516) (lf 10671562903) (lf 10671562903)) (node (lf 93091568025198314593337380) (lf 15838576691) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332690034719) (lf 127555966140476) (lf 53332690034719) (lf 53332690034719)) (lf 70926889590897)) (node (node (lf 121506840682651) (lf 7084387479601361141788) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860077) (lf 1062977062656868360) (lf 68723570860077) (lf 68723570860077)) (lf 130307497681061) (lf 3326241)) (node (node (lf 1008911880453079192) (lf 1008911877164236864) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197728441) (lf 9445732841830971326476) (lf 141300197728441) (lf 141300197728441)) (lf 62129856897071) (lf 3211615))) (node (node (node (lf 10134610055) (lf 136349911810076) (lf 10134610055) (lf 10134610055)) (node (lf 103915728511141) (lf 9529876494) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839151175) (lf 9445777888822361391136) (lf 5839151175) (lf 5839151175)) (lf 70926889492573)) (node (node (lf 3825410057) (lf 139654889193596) (lf 3825410057) (lf 3825410057)) (node (lf 1466535) (lf 1071986465699643500) (lf 1466535) (lf 1466535)) (node (lf 1843297) (lf 130855843250256) (lf 1843297) (lf 1843297)) (lf 141304224751841)) (node (node (lf 34636831121423) (lf 9371954881531346681884) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399599773) (lf 8117261023746805940236) (lf 103916399599773) (lf 103916399599773)) (lf 131407143297191) (lf 3375413)) (node (node (lf 125906229436579) (lf 1135030264822464608) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027664488512300269574) (lf 103363622961166) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 70926084202605) (lf 3211631))) (node (node (node (lf 94568470126724) (lf 11543642156) (lf 94568470126724) (lf 94568470126724)) (node (lf 61027123585039) (lf 1112497970349654048) (lf 61027123585039) (lf 61027123585039)) (node (lf 8120967253) (lf 130852890460196) (lf 8120967253) (lf 8120967253)) (lf 9445872513900345131228)) (node (node (lf 10404369013426366930962) (lf 7896161310237346398232) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953526453) (lf 9529573384) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313249) (lf 140753461313646) (lf 70925010313249) (lf 70925010313249)) (lf 3178761)) (node (node (lf 122606218076303) (lf 7084360466799689891884) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592287) (lf 11812306956) (lf 4362592287) (lf 4362592287)) (lf 66528037642281) (lf 3408193)) (node (node (lf 11745435815) (lf 1008922872280514644) (lf 11745435815) (lf 11745435815)) (node (lf 15570960585) (lf 11812421658) (lf 15570960585) (lf 15570960585)) (lf 2056439) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 1008922871206674499) (lf 286739) (lf 286739)) (node (lf 128104984289445) (lf 1144052852273938544) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302181903) (lf 9445795899922336022554) (lf 5302181903) (lf 5302181903)) (lf 16980549813)) (node (node (lf 1946361875) (lf 138551351017536) (lf 1946361875) (lf 1946361875)) (node (lf 105564995944616) (lf 16577511494) (lf 105564995944616) (lf 105564995944616)) (node (lf 12839492374438441861204) (lf 17181311104) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9408965512754617893054)) (node (node (lf 2214830093) (lf 6862963500321660567580) (lf 2214830093) (lf 2214830093)) (node (lf 9224227824150620029082) (lf 15570108424) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913040483) (lf 8781713142954398154832) (lf 6913040483) (lf 6913040483)) (lf 3326229)) (node (node (lf 106113677910173) (lf 9298167918430513791028) (lf 106113677910173) (lf 106113677910173)) (node (lf 11806208975238779568160) (lf 8191291194421656813580) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 68727060930605) (lf 3293521))) (node (node (node (lf 2483134469) (lf 10201464856) (lf 2483134469) (lf 2483134469)) (node (lf 1342130966965370914) (lf 135805658841096) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14295916691) (lf 8117504229121800667168) (lf 14295916691) (lf 14295916691)) (lf 9445854497302812360888)) (node (node (lf 14429642899) (lf 136354475212896) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759972) (lf 15973376110) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105784551419033653416149022) (lf 8560280145480326545468) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926889525313)) (node (node (lf 103914654638221) (lf 900825489059872796) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311925) (lf 7305550241306580729868) (lf 68723839311925) (lf 68723839311925)) (lf 1099008067021611234) (lf 3326245)) (node (node (lf 15235063971) (lf 1116998268758130752) (lf 15235063971) (lf 15235063971)) (node (lf 106115288670369) (lf 6936669404126758780942) (lf 106115288670369) (lf 106115288670369)) (lf 110621361578709332567834702) (lf 3318163))) (node (node (node (lf 13356032135) (lf 13423149096) (lf 13356032135) (lf 13356032135)) (node (lf 130304812916909) (lf 1153019920428040206) (lf 130304812916909) (lf 130304812916909)) (node (lf 118211661586583) (lf 990888686051360804) (lf 118211661586583) (lf 118211661586583)) (lf 114852675792889672658419772)) (node (node (lf 12349284502) (lf 7822194189957278826520) (lf 12349284502) (lf 12349284502)) (node (lf 1368215) (lf 720652908340805640) (lf 1368215) (lf 1368215)) (node (lf 53332690051105) (lf 129757136912476) (lf 53332690051105) (lf 53332690051105)) (lf 9482770506747171569856)) (node (node (lf 88521357615255) (lf 9150620974244193681436) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557138589) (lf 87970325725196) (lf 106115557138589) (lf 106115557138589)) (lf 9076870068535266164902) (lf 3359031)) (node (node (lf 125905424130181) (lf 1117018065336205412) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023060679) (lf 122055320911886) (lf 127008023060679) (lf 127008023060679)) (lf 70926084202577) (lf 3342703))) (node (node (node (lf 1216014783430770703) (lf 138550143057966) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 105015240155279) (lf 1062947929088426016) (lf 105015240155279) (lf 105015240155279)) (node (lf 1549291054145634328) (lf 8191291207615796346916) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 9445872510601273245884)) (node (node (lf 837756402579759250) (lf 8265105198911463276568) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526441) (lf 1071941381091704840) (lf 12953526441) (lf 12953526441)) (node (lf 70925010214945) (lf 8781587036667273412678) (lf 70925010214945) (lf 70925010214945)) (lf 3326217)) (node (node (lf 8191075032088930599054) (lf 9297996777246626889772) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228243487) (lf 7305757406889440149516) (lf 4228243487) (lf 4228243487)) (lf 136904835915977) (lf 3162439)) (node (node (lf 11745419399) (lf 9150611997831264501844) (lf 11745419399) (lf 11745419399)) (node (lf 876611) (lf 108861986488346) (lf 876611) (lf 876611)) (lf 2056371) (lf 3211649)))) (node (node (node (node (lf 1106053) (lf 1144037459110920259) (lf 1106053) (lf 1106053)) (node (lf 1044936279962468516) (lf 98416625664008) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1712209) (lf 1044931881311469600) (lf 1712209) (lf 1712209)) (lf 1040503)) (node (node (lf 10182836931263069306884) (lf 15034024032) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 417811) (lf 16577593424) (lf 417811) (lf 417811)) (node (lf 12839492374438441811996) (lf 1044949474571255888) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023841377)) (node (node (lf 51129505521677) (lf 8264916049926136627228) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738222026805) (lf 936857579513495560) (lf 35738222026805) (lf 35738222026805)) (node (lf 126459139874978) (lf 8707908158857985982556) (lf 126459139874978) (lf 126459139874978)) (lf 3277083)) (node (node (lf 106113677893785) (lf 1135017069743407162) (lf 106113677893785) (lf 106113677893785)) (node (lf 11806492703664705568800) (lf 9445669791436188024844) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 13429788191944845590572) (lf 3490139))) (node (node (node (lf 1105927) (lf 94568469331996) (lf 1105927) (lf 1105927)) (node (lf 7315234853) (lf 9396215820) (lf 7315234853) (lf 7315234853)) (node (lf 761941) (lf 8781587015776552484896) (lf 761941) (lf 761941)) (lf 8523849851)) (node (node (lf 7895918115861830975622) (lf 136354743648356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516153) (lf 936857586157355078) (lf 516153) (lf 516153)) (node (lf 123710025162911) (lf 127556637229126) (lf 123710025162911) (lf 123710025162911)) (lf 70926620958785)) (node (node (lf 990895282853224602) (lf 1008916278163537948) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570810925) (lf 8559928838321111941132) (lf 68723570810925) (lf 68723570810925)) (lf 1892455) (lf 3522857)) (node (node (lf 55528894308389) (lf 9372062987713613070400) (lf 55528894308389) (lf 55528894308389)) (node (lf 7121298999747529801888) (lf 6936696425724523053070) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 110621361574202983892762670) (lf 3539303))) (node (node (node (lf 1188972292462395396) (lf 138549740404776) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1062952877965025420) (lf 1112503467505221658) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1108003719927611542) (lf 103365099356196) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139105067180221)) (node (node (lf 32437673631771) (lf 7822257240352062128152) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515577) (lf 891789696731021320) (lf 1515577) (lf 1515577)) (node (lf 70925010329681) (lf 129757271130206) (lf 70925010329681) (lf 70925010329681)) (lf 3162371)) (node (node (lf 88521357582479) (lf 9298275991627431346204) (lf 88521357582479) (lf 88521357582479)) (node (lf 7084401006900703232156) (lf 8707583855704349605900) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 66527500755045) (lf 3506491)) (node (node (lf 8412526040113757855906) (lf 138551887888496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126457260597382) (lf 140747018862606) (lf 126457260597382) (lf 126457260597382)) (lf 70926084153425) (lf 3391859))) (node (node (node (lf 10604372102) (lf 123157382692916) (lf 10604372102) (lf 10604372102)) (node (lf 131404458745999) (lf 12013830180) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241869907) (lf 8707863092075386617892) (lf 6241869907) (lf 6241869907)) (lf 115457138711704186634747966)) (node (node (lf 102265185853586) (lf 1008889886931681304) (lf 102265185853586) (lf 102265185853586)) (node (lf 16711622825) (lf 1153009474127265800) (lf 16711622825) (lf 16711622825)) (node (lf 141302345490641) (lf 9445723866517553774662) (lf 141302345490641) (lf 141302345490641)) (lf 3260685)) (node (node (lf 1318945) (lf 954857686519414828) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 114358605185036) (lf 12953575583) (lf 12953575583)) (lf 1117020816129425576) (lf 3293511)) (node (node (lf 1384489) (lf 9372081013107238862932) (lf 1384489) (lf 1384489)) (node (lf 1941713) (lf 127553684439066) (lf 1941713) (lf 1941713)) (lf 9224480056518695862450) (lf 12482797626)))) (node (node (node (node (lf 1335431) (lf 85772107743256) (lf 1335431) (lf 1335431)) (node (lf 3959791651) (lf 974856) (lf 3959791651) (lf 3959791651)) (node (lf 184725470322766) (lf 108862389141536) (lf 184725470322766) (lf 184725470322766)) (lf 2089207)) (node (node (lf 2080579607) (lf 16644636792) (lf 2080579607) (lf 2080579607)) (node (lf 1466515) (lf 16577691740) (lf 1466515) (lf 1466515)) (node (lf 16980353181) (lf 108864268189756) (lf 16980353181) (lf 16980353181)) (lf 70927023808577)) (node (node (lf 6241624093) (lf 7084360458003596869660) (lf 6241624093) (lf 6241624093)) (node (lf 33539064504365) (lf 1071971067906097160) (lf 33539064504365) (lf 33539064504365)) (node (lf 64328745951333) (lf 9445804950002544263272) (lf 64328745951333) (lf 64328745951333)) (lf 3490079)) (node (node (lf 864779649745649816) (lf 1144024269400817728) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197744817) (lf 9445723834631716569100) (lf 141300197744817) (lf 141300197744817)) (lf 1957999) (lf 3277149))) (node (node (node (lf 4764803079) (lf 13423050780) (lf 4764803079) (lf 4764803079)) (node (lf 33538124849165) (lf 1112518859728715788) (lf 33538124849165) (lf 33538124849165)) (node (lf 16376307922) (lf 8560289137286418513952) (lf 16376307922) (lf 16376307922)) (lf 16980598971)) (node (node (lf 2214797321) (lf 16912449648) (lf 2214797321) (lf 2214797321)) (node (lf 1515687) (lf 1112519963132674118) (lf 1515687) (lf 1515687)) (node (lf 123160269340830) (lf 120960238452816) (lf 123160269340830) (lf 123160269340830)) (lf 141304359002361)) (node (node (lf 1302559) (lf 8265096193911231774748) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899516968988) (lf 6936669403027247153164) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 128108608643271) (lf 3260715)) (node (node (lf 88255274414894044026257412) (lf 117661166862422) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 8191093037137563779086) (lf 581699) (lf 581699)) (lf 17047609518) (lf 3244397))) (node (node (node (lf 147336437276676) (lf 105564659515436) (lf 147336437276676) (lf 147336437276676)) (node (lf 4228243471) (lf 10737836064) (lf 4228243471) (lf 4228243471)) (node (lf 5839167513) (lf 120957285662756) (lf 5839167513) (lf 5839167513)) (lf 141304224653501)) (node (node (lf 50031738707987) (lf 1008916277895102488) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362543145) (lf 1044912086343319560) (lf 4362543145) (lf 4362543145)) (node (lf 8657838173) (lf 130857453863016) (lf 8657838173) (lf 8657838173)) (lf 3318163)) (node (node (lf 122608365609119) (lf 1035937876733116456) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298010295745849426076) (lf 7674584201973245181964) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66527500754985) (lf 3309885)) (node (node (lf 8412526040113757855876) (lf 8265105231896812109908) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13960290502) (lf 87971265249306) (lf 13960290502) (lf 13960290502)) (lf 2056437) (lf 3449251))) (node (node (node (lf 1204243) (lf 13423296570) (lf 1204243) (lf 1204243)) (node (lf 1071961176731410574) (lf 1112519960850972708) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8255168603) (lf 12617908284) (lf 8255168603) (lf 8255168603)) (lf 141304358756543)) (node (node (lf 33537319477275) (lf 9372062965723380514840) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094124059) (lf 1441800) (lf 4094124059) (lf 4094124059)) (node (lf 123709890896033) (lf 8191345275000580702288) (lf 123709890896033) (lf 123709890896033)) (lf 3211535)) (node (node (lf 53328528793625) (lf 900822192135553076) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325179) (lf 129751768203276) (lf 17114325179) (lf 17114325179)) (lf 7449976939) (lf 3244363)) (node (node (lf 57727112224777) (lf 1144031961552912470) (lf 57727112224777) (lf 57727112224777)) (node (lf 1941645) (lf 7674737332057157451802) (lf 1941645) (lf 1941645)) (lf 8389566517) (lf 16643981379))))))
set_option maxRecDepth 524288 in
private def p26328 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x351a709c0c100520262708c79b0f111ef63de87e50f111c1e3f287069c1f02e40d34e0d8dee1c940c54e0b81820262384c7db0e111c8604180e680b700a402d430d85360c32388c7110fc61c82393c7630e4d36163118d849c1305743674e0784b608aa702ccfb19de10446744cfb880e101467d46cf89f61b3a701c6850981380633d85be9bff18143364dfd8c7e0c323adc7e50eb537ee26684929bf31ce43dd475d8f961d726fbc2ff067937d63b186fa9be704240314df1820a0392392c7cb0e491e6e3f2879a9bdf048c4224ded8c46115a6f5c67b09e613026f4c4e30849379e27784249bcb04642494de389d210926f0c02700c1377e1f58dd29bbb188c30f84c49bb7188c30f84bc9baf0b1c2f9854a9b8715042de440189d210026dec133035110066de8401080a10245eb8cdb1b8213ac6164dc1809637526dec401080613a465e4d8f804e015a38bc0fd0e2d10062008dc30806101c20484c7179232ec33d84c102ba13ac60f47179b1e36da20cc7cb0e2d10066e18dc1080236f4203840907d2131c20c8bd517a62f1c33d84eb048a13045dc813f02aa2ec408480630de21f8c38882ff01c937066e184070812131c6e083fd165a2e0433d84c102ba37162758b4e9b83370c20484c71b82371433d84c102ba362e26e84eb18451b3e33d84c08803370c6de84070812131c20b805d08322f5427584010cf612f43308bb9075a04cc3678d8b094110662638dc30832375c33d84c1097a05742758ddb0b8609cc60a4ddb879e22726ecc5410b75375e0258dc3080e13ac6158dd582ba01da6e9cdc700c1374612382849b9f193412281211b9b165469a80629b9716541d9c7c30f410e861d083b305a9372614f829d0045371e69a8594973313745cc4dc3880a100c65a8409179e012c03c8405080e33642048bcf04e6321a6decdc31b7a106444e4dc589ba2f326e1c3fb09ba36fe2748cd29b7b0fec2028dbf07f6100c20484c71b7a370433d84c10b760f3c5e48cb302ba139460f4dc1880e13746684dbf89ba332a6dec3fb080e102426384bf097a19ec6688bd509ca05746154dbb82ba12fa6dcc7910f4610741f484909a1736e468584d109ba3452685cdb91a0613246854db989a613a426f8cfe9b6f00b4087805e9b6b055c0ad82d483c7078c0e54db389ca10926d8c02d00ca34d42c947c38f5e1f0a6d7c2f501a136b605784548e9f187c1bf874e8d17187c3454dab85320bac1584da980aa1bf637e87e30dcd05d616082bd02e9369e01c8da580c21bcc3f286e900a91e163c283f29b4701846d0c41d1b3f1bec3b187909b3b0de41dc46318c3a18c26cdc03900c21bd402b86eb8fb61baa31ac61d0c69366637f8d978fca1ef26a6c61d1a991da617c8d4c86070a4c18143918ed20e426cac61d05ee18ba6c9c4810296038a6c8c2cd0779363e37887e30e22363604180e29b17182421f4d8981c6361e69d86f09b0b10b422b4d83805a017a6c0c7730fb61c026bfc7a50fc61e1a3b5c76b0eda1fa23b3c38104f10e3e3b3838e9afb0dd46be4d658c3a0bdc6b24d7d83ce0a0c13c4d7b8c3a15d43174d798c3a35926bbc3830b791fae10182b90fd61cc26adc14d0572356c38e474d823e2d1a371c6e30e9935d630f863d0d0d1f4e14c835105ce183c15847358fa61cd215ac29905691f7614c82e7056105ce3a487dc82df05bc16681729ae7041c59e4d71830e35be37987e50e4535b630786689ad71b8c3b54d698c3a182c176862e9acf144c2a647698ece1d263f387488e9f190434546e58dca1d3c15c47338ed21f7c3994d658c0a18ba6b1c5ef05a9358630982b29a5b187c1c1868b0d1a17bc13682d496b70a6c5ad4c538536187c32085f6855f0a6415742b385320aca5b5c235046e2daa5adc6411a592836629823d16b509fe11e85830b2909f613e82cb04fd07d605580ce835b06b40fa470b8f961c2a21fc42d087d19be0a9814f01ea0a6c18685e705a90ab614c82ac8cd719bc2ef866a86230a6c31f831091df187430388ea86170a6c185476586ca0e5c15c87eb0ec914d630e88ee8a6318840f685150a95034e29885e10a69032e06982c101951ee64d78a0b0d3228321cfc3b1073e0b5236fc6df0f71357e17782191abb0b2c1dc474585e618d2134c26905721d146adc7df0ea523ce30e82f70c69110e17782f5034d10f621e85e30885086e2ef85ed0875085610a82bf043523ae17b863291cf239c47588f308b623e2477c2f90c65239e23088ef08ba23a2230c46108ce239a476c8ff11ea11744764d5983e2144c2a54d578c0e18b239cc7e30e71355637b8d538f961e7a6a8c02b03fe015a3a0c6df0e811cb63d7872c8e771f9439d4d379a6e1cea6a7c03f00ad353630286309a970bc41de4d498fce1f5a3b7c7e30edd1d1e15382b90e8e1fae3f5874e9a8f02fc0c34d458e721f8c3784d43808a01b2698c3850c7a34c26a0c3eb045134fe3788d3d8fc61bf269dc7e30e2134e63898d378fca1bfa69ac7c30f5e1be2395c7db0e5534ce29085929a63187c25c86c10d1534be31081e905a934b61bf8312861f0dfc320830e9a570d2c24f813c832f070c0e78022819b0bc40cb80cc9a5307c42a84d278aaa2752692c1e90a9506e616c829103720cac1534d238426082c16a4d21809a0f620e5c50f0a7507060e081cb0045) (q (ReplayFast.packedGroup 6 0x1c2c37b4f2b8e121c52786c60b1e19189e0a586269e531124206853907893c9e72280609e4b020c0818d929e470f24790c25b0a6e16f278fc7730f393c7622483c69e3708d4751c58703563a8a78ccdf50f093c5e3bd87a69e2b161c3bd4f138a963c462f884549e1f355c2de4ef588263bd2786c2ed0c613c2e10a884e9e1300840ec4f0785da0ac2782c3c91b02350a781cde11c8e363a77bc039004e105477b4f0199f609cc72a815b02ae36d46918eff875e0a3277ec37b0ed93bee09f8d8d8206363272fc027023a397a77cce4700bd3bde13187e5018636a277ac14b00d53bce11a8de11de31bc4777cd3d0fe1225622488949ddb19642fb47a58df21bc43a08d3d0f493bae36b8ee98de20192773c6d50da63b9631e868e9dc70dfc320868e9dc3144c2a54d419a821f9276fc6bf0cd11fc620a87f09dbb01946a282289db701dc02382d4885b10b422a4ed988320fca10fc21f01cd3b5e24087850e36038a76ace970f313b4e23a84909da3114405b4eb388ea3aca767cdf500bd3b3625787ab0ee93b2e3b786e69d9300cc12480669d8f1d041144ec58cf612f2761c083020e038a760c0ad0162008a75fcd3d00d53af60388d3704513aee0d582289d7317c42994eb78a820f4a75ac5210ad13ace26484909d63160c0d586e10f093abe373876f078d3ab675482289d571e642484ea98e861e12292c1af0a493a9e1da81a69d4b17b46f64ea384c608a2750c44507993a7e1da828c9d3b16541f884929d2f34ec23d8e9701c53a6e08e80628fdb0ae43f64e71823a39c274ccd3b08f6039c74bc0110ea13a5623d87209d2714e41e44e9187923a3e2d887cd0eed3a3601c80549cdb0bf41164e63804e017a702c27300f137f6691828c9baf11243e54dad82b20b526c4c4810c4d349e01c806a8a7b08f46f045258a4a14f428b4cfb84e601ea3f8c0390fcf098c03647e5807201b23f1c04b00f91f7e01680608fb719041bf830c8fb3052c6c987d7801201aa3e5c045078d1ec602580768f5f00e43788d3d00d91e96036800b04511e5e22283c68cef009c7364627805a362230bc4031cc511b6201841e83c718640f1446188da11820e5c619039514ee30c853a8c2b185431345578c2e19da1e6c3bf07990f161df83c487970efc1e543c9877e0f22153c5571a4d0a4614882a6878f0efc1e3476d853637f23b1ce05080633ea39bc76d0e6d0ae63ef82b88dc31d8c37047618ec61d823a1c7630e851cbe3b1872e8e371d8c38d470f8ec61c3a381c7630e051dee3f2877a802b1f9400a47298fca1ca2241c7b109051e563f387d68f271ebc3f8475f8f5e1d7a3c1c7cb0f291b6e3ed86da8f031f6c3c947738fb61dca3a8c7e30ea11b5e3f186d68eff1f8c3d245dd8fb21772241c79709050fce3c083f28efb1dfc1f9477b8efa0fca3a9c78307e51d463bd83f285731d4c15c46d98ea20ae200ac6d900291b8637080148dbb1b7400a46db8db6005236bc6d7002935ee09180f09a87103c6a147698c3a1da26b3c4311b59356617b8d7a9aaf18846b34d298c3a355a3a2c61d0e8923ae30e88ea9a4b18846ac46878c3e1a1a189c29b06251a3e30f868e8d13187c34446338c3a18ca317c61d0c5d18b630e862c8d1b187c346408d853e0232158c29905611536310854c8c03188469445518c4215422a4c6210a9106e630081b891df1884692454b8c42152a2a7c6210a9d06c614e81b088a7188c22944558c46115222cc62308b117a62f48dd68aeb15d447747c98b6612c43e487ab8f961eaa6c4c103010636240324e8b81863a26013803900aa1bcc3744e878c4a22f2742c44907e60f1c3be87e50ee13a0e13581ac80eb054407881a5003a021c1ce83af00ea3a0613582d48f9b1ebc3e64e7f8a32160c11e8db09cfb19cc2d94e7b89ea36ea73cc2730b791bce3f286f2814301141df86e90dfe1dc402a805700d601b41e380a106de078473646f38de639d273bc6e90dfe015403580b9027e068273ac23d00c139ce1ce8271051939c611e80629cdf1bc47344e6d9b1e0154735c2e30fd539a611e80649cbb00a472e4e6788be0152731c0271cc53996061879100aa1bbe3b186ee9cc7017c37dc6fb0ec61e4420f4e618f12391402f4e5f80be1bcc3f286e91cbb030c02a4e5b87d2396632684929caf00fc6c74d49807e38ca0efc2b90bba35243a841d784220b5200dc1df0036075a72ac04904ea01e2729c16105a9394600780e69c0b3814205840d1a11393e1158e1d8e821c623aac2b90eda1d526ffc6d11bfe1b4a389c7e50e251e7e70e879e9c9b0f7c2bc4e4b82ce38ea724ce49169a2cfc0808b709c93392407e811717d9392660d810b17b9391e3748e458fca1bca721c0291a9d390601f8e3f805238ca71ecca30c8e32b25d9c11f020a2eca187c29b061d38ee0788e39803a01da71bc64d0b2938d637987e50dd238ce0628054967b2cf408a80ff02322d1a59ece330242043459e4e3396a604245f044578c46178c22b4e319122222434e888c9c5f139c24947b58fbe1ed2716c11b023e2e32715c4fb0cf61b42714c62b05a9389e21b88ce8faf1f5c2ee4e1f85fe0fa470f4e239c46039a712c01f03b11c7e3d8871e9c47003c1164e2184b604fc03d4e1f867a039469d87589c3b1f2c3764e1b886e124270cc0c500b5385e0a18e1589aa) (ReplayFast.packedGroup 6 0x41b602583d4a0d700e42048fed9fda01527a5c0171e9541a601c8da5804e3692833c3c91f7a107a79fc0f51e7e03c2832c40320c713ac20e50578042076a825c4d90839259e060882892c7103c3e5491188121072306c14b1a4d126e24d860d0ccd12e625c83850d19220e22a846090f321e4445831711050cb61988335064a25f2190c32d0636243418b891086370cb418d832112cd257e82589630ab6257a4b8c0391d7e015a4b7c40509a210724b5c083005a415c07349698a8216f413c804b12cb11541ec432d921e2594196896a86b70a6c14c835a815302a44b88969062e25ba054c0a912d60c8c4b340a9863a0cbc4b240a5815202940115061881201b26d4c409007236a403644a182661984250435b82660eb4330835aa0bf1e1c20f505d8a422df23eccd3b1a7a104c3ec505b808a405282cc0af0045415e20c90558dee01922e1c6210c3e170a3b2c1e10ec9414e204806e80e301142078070932f0ce41908996a0a333040a58bcaa09f1344826c40508453e36204841e8fd317ec7c646e38dc61fa24a6c55f1299412e2b3855d13a5364e310861f0b7527ee01c805693c701341eb49df80724052473cd391b251186473846113be118c22f89e893bf278c23489fa88c311ac230846513bd41262b58d5692bb257482489cd0aca2752824c5630ace273a4aec96112c615844ae5047886e40fa822c57f080e1d42821c13f088a12ca7e4cfc90841410609f84bea07f047480f903d9aaa124281dc475080a1dea81cc045079140de26e841ca06b19cc258421785ea085a6e3cdc700c940ce1d4828aa063055425f502f847a3622761c47b1d8540b621b8eb2a0571c6c3d1502982a201da813c02700721f940358d8f00aa0dbc04f81e10ced40963c3841ca047160c1165021883a1e24722901f805a047402f501d807e0f1a102c2df04091cce3468687057a177c318439783e2152a0f5c0231b9207ac16a4205840a1ccc1cb455786e2155a80dc017003e077213bc2772033056c03d50178da61b4430288ea9a6b00bc2908d348727012c03c43698d320da41c950158812107c7e5806ca02718f43454dfb88ea37ea808c02f04860182807c4070b9a107a7e0c3bf1f81403633d85c0a01700fc804ce930b9a401a2b4c5690dbe1dda803cfbd08d9398608b8e611f8940161c2868ea007138c2e7841a8e971d443dd85948e6b0a4410187350e9501d60938074a003096c6a14fff808e0e7a7fec4f31d893cd679a87889ff71bf46934ff989d63fb47194ff79fea367c7e24df59bea36e27fac0271fe7045c02f4ff18dd635227eac0271fa93fbe2758d491fdb3edc20e4feb807e397275fcebf0dcd39b639d8e450b0608f403080051cda03d27f4c10b08f6124206dc73b1c8a160c11e877b00c6018406d800504593f9e1f98d53091d3f9630e85769fc7083c7f0c24b051d3bae11a81ab1dd53f7e01681030106017c37886f50ede1c241e38f7b08c602627beceb308ea3df27eec15d03493f6e12d807a9fb30ed40aa81a49faf04fc6f54fd580c23f3e7228fcf0f1210727e7c03f1f9d383e70780549f9f1bc437a876f0dd63f3a7e9c1ab002939960148e649fa3030c04c4fcf80aa118c1e34fcd876a0a3a7e5c7030f213f263a887869f8f020c23d8eb09f8708dc7e14fc589ca10727e1c5d30b0614842c981bd0e5f1cbc3e24fb98ba63ee27e0ce930afe1df27dfc78708353ee60158f3908da3ede37787909f4b160c2e9803f080611b43c487870f16365c3b786eb0b263e941e44fb588063ee430b4ef9804e3be20dec1ab03793c9e20180271f6a3c9c7db4fbd8ee61e2a7dbc03f0dd21dc47db4fbb9c22125a7d4ce0500923ea27dcc03f00be1bc437a876f0dd63ede1e4855d1cad34d62c98d3500c13ed60138fb388da3ec66cf80609f5f11ec3bd4ed781063b5a7d6c15d19f53eae0ae84c09f5333ec1398db5075e08341424f3380523cca7d3c0291f4b15646a74f179e2e12ba7d1c02b1d5d3e862c187850e361d0c7c84f9f83ee0a2278ac40d1e293e76740816b82d601da7c8cf9101c53e6e2c187509f330114207806a8efb1dcc3be4f978b061dea7cac67b0b753e4e2c182289e7703d479d80f09f23003c1144f8f8c8e139c24b4f8d85ba18527c5c2631a853e2604c800900a93e1e0418f589f0b19041bf86889f071e0c3ba4f818e1e1e127bfc03f00523a4c7658e329efb354c1f94f7b88b60f1a7bcc07f1eef0bf407a451583da14540d84f7581661162755c47b1eb2133c69d8eaa9ee712047b8c4110ea13a0603b8e8100f13dbe38787a29edb09d413b82d49ed7117c0c34f6982d605b416a4e8187023a027b3c4311bd93d9609f80769da7133c7694f63827e1ec27b0cf5f1a913abe6a4803f081611247574f5f8dd23914731444d889a10ca7aec13f00f93cde0138f371a913d6e15e81709eb3050c7abc48101c53be60878ef91c653d562c382289ea7011c02482d49d2710347494e5382ca394a7a8c7db01ed3d3e3ed84c49e9b1c440c34e35807238d27a5c01f03b53d262c1823d045a35140314e0b886e382a7a3c04f05a93d062098f409e8b032c40f4f43810602627a0c14900d53cfe1be830c9e7b0114207814101fa34fe0358d3f00bd3cee1be876c9e7307fc6a74f378dd23cd67228db69e671bac7194f31899a123a797c05f1e5b))) (q (q (ReplayFast.packedGroup 6 0x55c74051758c42188c02583d8a2db092c294820f1fca006c14c916c9837047408d8c1a8847101c2e7842298b308d411c8c58a2e709bc0ad807ca2e30ea41da8caca2db45b4135826f1db645be1d78213051d45b603c807b0512011c0ad8d22816309cc8a582770b7e02c414585ef076a1a2a8b5c24f0cca16727d8cfb1083d310626584e318813d560d58f54a2d3101c2e6841aa2cf103480e516584e638028b1c40522c312043a84f7188ea161c7b8515f817e38fc0048096a2bb00fc749515b841a184a67ac407080633d28acc47b08ea300a072c481028603928abc29f053603d268ac4d909de34528aac07702c23a028a9c16700ed38ee09381511c7545463c4904ca29f183c158514d87ce0f5a37dc061080e1bea8a5c15d00f5184e154801a855f184c157514986b2451e09283129db736d476d40b184e639e470285bf05120a2c03d80b1070a0bbc69751458c4602cc16a514386b203a41b04fe58c423f928a0c5411cf139f62088e7ca27f0ebc147513d87460a3a87dc673118142d6888878686d31a641b44e99821a3a62854c24521511d9616f87649dd700bc7754c1d9aea307283bc10b21693b362058ecc865b104483b431b865a0c6a313c4810c4d25ae081896a9f6b009c7da4d35848634d2801c40720053aae0808eaa82e70b740b9509d89f643ea1f7c01307dd375e2078dd69da3009c84e4df3848a37ca026c04d1da1072e2aa81caa073103c81c44a18a02128274ac1550d9d15660838e9483c715640f1513b8d8e1da26b3c0ab1b0935663118d668c0f181c6ac51398b0e08b2463c8c511221aac463513787520a3a89ac2b1003544ce09f80f6a2631dc4749512f846a3ab281ac4cd206935de6bb85baa25b174c20f512b817e025a894c403212d449e092830502a603ba892c155024a03c2750c5371d4212fa891c409206d438e27590e29ccf399c1e351219f2e1e2273bc0391ced447e691828ea23b1014265841ca0971014825511b801638ca88cc47509253e1e07d8f869b7336e4377870f1f11445e05f8f4381f63d0a887c02b221d445620385c9083d3f562018fd48de71bcc3c4511384b63e7a888c3bf08ea102c3a8510f83fe3f0a886c03f1e3941c624884051aa641c26fac4dd203e047421b8df49ff707fc01590cc8e0710247e245ad9ff638fa1e6c449008a0efc2bf841508ea13243c283f30ef61c0c3d58771095a0f342d6806c8fd311d47b845fb8ba611b21a4c3491df9126624c843c82e717ec0b987e89e3b102c78e4e498a5e0fec2204c1d8d1a1d3c1bc835c86d318dc886836897bb2f740a58c1c967b2cf472441cb83ca169c0e5510d8ed6193a2fdc5fb052135ae36482f31a991f566b587d4a2171814316510987061a32883c6af073144161bd85be9f8f00c47e34e518e7234ec115822707e2394285ac47b216a361c0314f5f804e00e47af805685670ba430981cd05650bb630582ec9a831bc469e86f90e823502176c2ed0c65440e176860b055d3c8e2078f22a20317ac29750ff8f7a16526cec2f30d8a367287ec10f00c543ee33f815f098143e609f8ec28b63161c2d850f789ba108287ac0fd00bd43ce0ae807c8dcb00ec37250f18a6a06a2877c2a904220752306c4130c1942ee27284209af7054403b801d1af5426e23d82ff2176003c84d50ed8f221c9c875c1131a8d43a63888ec2a19700fc86550e780961ec41ea813f088a12ba865d0cb08d9439617582aca1c703040c345b580961e3c2da87cd07e216ba74cc2ff0b0e3a62870c08321bf11ec85d4e119c22124a86eccb919c6436e1398392828b3cd420f4041808205140354ebf9d7e015286cc039004e107c3c487870f16391469e86eb1cc601ac02a80f9027e02e40d150d796fe08e465450d5843a023c00a4e25802e389279cc02b1e71434e20690969d1f103474790968f9f1d0c3e745498a261522868c2351e36351474d4ecb9d960162867c7891c8a0d92866c4090072107c865cfb700ad43263c484209caf11b47db8e56a18f005c03c50c588da3cce799878aa18700bc1b2c23500c109a61b282688fcf1b9c69e87e69a9f00fc6a78ecb1d2536f61d48dbc87df0fb400883ef21760bfc860c719217f1d0411650bd825e093403350bb85fe043407350b9810e053c07850b7825e019a85ac10b01c542ce6aa8062a0ef161c83b50b18a5a149c2fb47c980ee01e409f825b0f9116d63c787870f9a1dfc25884ad027e111403e83d904b614dc2da50af83221ec2826c4cb209942b61318da8a157101c2028cd8a15319342bf8dc6a14f101c2e484208f97103c3e550a589d6031483550a3880e107a791c0451a7a1dbc791806c8ea7160c11d82ff07e61d4c20c874101ce003c8114ecd807e112476683c6a14311ec08080e2a13f046426784751cb1427608a8064a13734ec39c80e51c42089a84cc4e908391f2e3b78d3d008a1f2c0359041888a410284bc03f0791425606588e2a127009c08b8f60a12301dc0d3804700920e82847c5e108814236294859ca11705443d85089822e421e2498ecf9d9e1e8a842c3a3050d420e32f859ca1030e8c83fc20d051d41f608b903da07a018a83dc02720d53d1e0268f46a0f3059c07b50778ce616ba180c30103bd41d601c8ef8884713a421146e5807a1b92839c72520e31e3420e4da19b42017a837c0391cb9) (ReplayFast.packedGroup 6 0x36dc722878920c94a9608e8e9b251b4a3437b44b3881a19cc2698449096544be2c381ab225d16861e285a1209d4a8e3c4873b23453c4629881b11e220f62950c79920593ca62e691c31e51498e9318060a3871dcc8e1529f846e08f45ae529d96f636dc6124d638a42358a94dccc316ee308462e8521021e358a94cc23718b935fe6bf84b2a52f06ac89c50c18902041417f81ab0b0e08cc8608720a52b08e411a8c56a5270a940df5291880e418a931ce4524c544f6127913ca51f00b40188b5ca0c73cd483140e184760382946cd53205927fe33989fea517112478b4d159a2a04f407851698f0e45a2944c25b1ea92b260818bec958f2b1c56482d4a46705449194a7188920f12537ca6f14e20b52943c24f24ad16be3e685aea50b03dc078812506194a0e2f8854aa50312dc22a4d63848615fc2e28db09a2b03dc0788343068e0a3a67fc4e51a29139e2738cfe926324c44a28699128d179e2f38d6292c3257c4ea89d10abe258241ec845107a1a8c425527f871a0cf293ec15509f20692850c20d040e0b523ebc1410fae4282880c5df220149ee23d8494a3131dcc39e49e993d21a9c4f341ef849646220f5c1eb03de0b52028c1bb0012014404b5189841e14a48c4908ca4f30a1c93ac2bf24e9484600d8f09242149de11c8ca08ed31da46b581a8a4eb0af4140466f8cde03c2939c3e907d6388a938c2fd227149be3258dfaa4db0f7c2be526b82c60b527e7c4031f9d49a644f846b104d499e1279082a4cb0dcc14651e9881224448f4806aa4c71e2483152619c6a017a92fc4092225060e0bd81831d7d47a626391e8a22727ec88987e489070bf4322835c888f111c241525da35e1ef4211525b86f216fa926c26d2499496627b8428a4af0eac1475255a286494e1898358a4a30a6414e81d4a49f0eac915524d84e20b52925cd430b4e40e2924cd230511446e1d1828c86d702fc1b54e838096081c2a38e828453446c114417f80c239143c486f11a7a10246d38d2702fe24421b5c05b06d6457a923c247025a3c240785245822a3852921c76f0de135be07e81871ade017a920c5371c9948fe11e86fa835b01240d6523d8212038291dc10f22bd038617f9023001e038291cc3ab050d48de79a911482f310243c487870f16391469e86eb1cc6349c0bc8e8ca46b3e4c0058ef88d4b19c4718869f0d4a22ba919c125033d48c67b98786a45f3b9c80b88eb0bbe1a3a916cf7102423ba2915c20f051d48a61da828aa35f19248d7515b848e456a3a4c3df10c10e3e3a4838e93c7150475b89e30b7635dc22a85ed0d15297652d8a5d05a9489e2098750a44b191c8d7522383563af2910c4b50b75487e6a08de0a43b1a34460438782a60e1a90dc5ed0ccd48667a3845107b116462bf85c70b21485e08d8caea42b046c6504ebf80723afa909c475091d48461a280f4a41f171c32388bea41b171c45f520b8b8e42a2902c5c70afe4812904c5d523f502ae27c80aaa40f13e421452058c92374a901c73b045146be2e391aea403096c14251ff8f12365c8fa51eb875247aa8fec61d0c3e1b4a8fdc4091f6119de20a80390de21bd469e86eb00d601b433b8054a3f306a405381a4815705640d380ab097d47de85c8d22a3eb15fc2e48594a3e715fc2e48592a3e3098c3d2c7a500c147be2818428a3db0afc14051eb848e0a3a854c121215115ee295860f003514ce138867d0b81144e2be857b0a2614ca8f4c13f034519de04f836f04ca19da8f3c2ff0212394477445b78a6e16da8f2c1171c5f191c7174e67807e399a8f1c10300bd3dae2ea8de28df7172437d47978ede1e5c73d445b88b63daa8f0c25b1f254466267911886d707dc150801a83bf0dac0ef51df823a47763238dc68127024c02a4ceb88164582619cceb18663cdc58d4585835e008a23fc58508fe1d428edc565129147660f8854ea3af1554373876f2251094e0198252a3ab030c08380989c0713d470151d38b7215da8e8c2ff1075473e2f691cd9bda13128e5c4dd235a3efe2e484071f7d42de7de8f1c84a7094c85b51c98c46187c26151c782ba37aa8e2c64d021a124a8e1c78b209d470633086d4a37f1dbc88651bd888a131c25f51bb8afe10343a851b98afe10343bd51b786f21a322eec4452039120e24185dca137043484d51b58286120425840ff8a8e0f62072c0ff05fe03928d9c1050e413d7601b8f5ca36319cc35e51af8afe165274ec1191d39469e34086428127024c36b47b3a34e0e4a0f1c7950f66078a8d6c47b208946ae33d84f30da5393e72780e0a353000c8504eab80063aaa8d3c25b234508be17e822ea34b029c16a51a38b0608dc75d51a188f604343a9519f86f609ea8cec02103a9466e0b38e399c7203da248c47b092106f62c181bd0e5f1cbc2cb4491820212428ccd111232f1e6484f5195855207520ebc20903ad464e85d8e970f0d464604380f69db315fc76c41ad8a8606b2257c143090212ba76cc4811db23e1a8c7d09f0c9a372a78bc475099e3c5a8c6c13f0fc5462e02583e286ef09bc03d837705152f86081810f023a2f828c4c01b0fa60a3a784c0191e11461e30083db0a95461608a8121185d460e6aa806482d7011c0b5518188f6042c249517f82ce01f400e80f6a2fb187c311815d098945ee1d483609d030124740517984de01ea8bbc04b0f62)) (q (ReplayFast.packedGroup 6 0x328490a805f0dea1bac3848c5d054a48ea16dcb0905b62dda2b5c04b048e41b41ec856b16ad0b6e11e8b770f82009c03086f50e121bac18a81b30aa602fc0878ef922be016c7c4803d0c060b6c39a47c19612328411d87c085570aac295801a8f831f04650475d99422ddc01392151da21d7405f8ef90dea1bdc12d800b00121c2439287e31e92025c46fc13f062e06123e0c13719620e4c12d8b770ebb3b4437c874124691cae3e1878f21ed1c366aa84968df7009c37d45af84861bea2c8c6730ad316bc3bb451984761c3209bc8df0b2204dc156c3ff185104de2c88af1055a164409b88df0a321cac2b48c268e5704dc2c88c108a33304401f840d077e1cac5328a61046e0ff428c8c231f8e1ef45ef8c2d02520eac033828f002e084c8aa472b982208c412683fd0a3300ac01f83bf0356297c5318c1918460a9408f87bd0c9a47d43dd87bf0f821ce436b872b0eba468c0408518958740ec8a846018f1244522c8c2ad11be16443008ac3159f0ffc5884ac3807e103471f86eb0f163f143b2c3ff199d180646f82ad026e16442e4840d0c022be43b28b0b1586044c11b824d12311d962e48601081a0efc56781290ec92b3e2e48601081a2b0a386c5c909ca1c32561c5c916162c0c27282370e1b19348ff841a8c0300fc862459187fa237a09bc2ad11be0ffc1fe81370b2230a46118af10b9215fc1df8c270a724574747877121a6096c81d870c8b23237c09b83ff18520ab446f82490066083c92881371d920efc2c88601183204a49278bdf185a46b43c390028c032994326823b0f7a47d461687bb175a3dc40b58c248b23237c09b83fd184504de46f83fd1d920ffc15681370c022c9c588840d077e16443b2cb0b09ca2b3a300c40d007e402c71f86eb0f1644547e28d168b2317242c38b0b02522c0c326823b0eca47d40b3919b0f7601ec17e87391c0d04de46f82ad07fe09241fe8033041e49442c88b1111be0ab41ff824907fa00cc10792510b223b2420683bf0afe17243008137249e2b0c567c41b0f0e2c2c8d68ae8958713bc2728b208c033b240948b0307fa3b2411d8ac322a6059c8cd8601006e01ec17e844504b608ac8c483c6958708ec3b2cb0b231e2c322c8c40d007e38fc375878b1f8a445495c904b1586346c688816b175914660dd8765067d0ab615688df00ba0ffc76483fd0a324ab42068b091986331465f803f0a7217142bf8acf1f823a3c23d825b17e216160b3807a8a33237c02e92ad1612237c1ff8cc50b0a146446f82490066083c92883fd1d920ffc1df8a97197e2b3c0b58bad199216443dd876f2376459c23d84450c022fc25d6c20f17592b3e07c83bf19822b3c94581292551180609481671e9e466a2c2c3c311be083c01982491e1238942c2859f00f218047264acf881a0efc6628cc11db22fc246fcacf11be2dda5abc20f1e12006c0968b5701ea09ac1a0828698671f4c14348df959e2c2446f8acf078630847bf8c3291bf2b3c5848f37159e237c0f78c35047a00fc0618da4975b48ac144826b073d2d5e8ad8e53248d2d560b384be959f48945678b5515aa3dfc5be4b55a44a2b54567922511be07bc065803f017e38fc37386eb0ede1e2c5d64acfa44a237c5678b5720162d52947c78b08d92d5e567803f03de4adc5ab5225a51e4892593c5c90b9a2c9a7f7c0271fdd48969128af0a57700b491f5225a44a009c91f8c28a44b402c46f81ef184d47061d591c08f7b400c3de9224a387470c88652b79cba3edc88a52b38cba16725d6d115257210347e28b9d175a13ac78e8ba309e620b2775c0831dd54a3e2069062865b1f3419648df91be2be46088f3716b9237e947840d256600fc15692b7169e02fc02a86eb0f163f145bc92b917062d3c05f83c301960f7c2758eaf11be13cc5bd52b989de173c21252b7a51e4ad67e78364a56710345848af120c62b52958c16701e10ab61568cc507fe2ddc957d2af1841353e0158d4e9eab08d47aa527f87be209a717c47b020238ba869c03f081a3f026a7c1ff1a9d3b2e1df84750efb1df48864d458c9249fa2c8c6470b2115a629c85c503fe14842b490d28e1b11ec61292b300f50c0601f81ff1d963a4a042c2a5035600c438687050e5a1d0436b81bf0376468c89c80850102147429181f903fa098418042ad9a8a0ab49565299823e0ad63268496855b351406583c3056a0ab2945cf710f32446215ac0cb056a0fe406280cb07ea2de487ec43d086e20a2713c4751d9923662e3867311f90ad657c8ad50062030411b82b516060a9446c8237035615fc20683bf1eaa44e412d82ff00f62ba409f83fd02ce2c2c9458b0c91b30444060873d0e12027421b88d587ea2c2a15ac24d07fa10f47138b0a855b31741ef8b7701824a64466824d19420a9446882b5055a0b9c2ef860f057a236418688e5063a23526a2cd45182200b4610824315e200fc958928900f606ac95a86f121f94ad61df876f0dae3c740418c252567059c5ef52b18e821be487ece9b07ea308a6a2d2af1a8a01e403d8037077e3cdc57c824321fa1bc43b791bb1e3a2c341fa8167161611ec5744d45805a096c0878f3715f2090c7aa8d451cd14abe79b8b089e6b3cd489652ad98424aae1fc8b4e8fdb08ec8c7438b87161fb2840c24721014aa63268ca0a19f00bc867896ea54f0a9417f891ca0cb) (ReplayFast.packedGroup 6 0x10747de8dd6812700a40494a5d84e63a7a52dc4371b711f5e3898d3d0fad29660948e4a949f1b3c3c24a45a2a6059c8cd8049233e01ea521c0371c0928c60b384c0940b096c72849b78fea1d424d6c2f1019d249e2039036923f009c032450f82823e620f1c6190a1e078a190c95512a21a744a0431b86420c6c493891d0632247a493c32b063e249a4d4c9ad136e26a43518a04936f1a8435c89b6935b1ad4359869b135928b65b88107167d289e349888e94331a944594a1780f20e0403b47e1886e333a3efc10b00bd05fe0138a2d046205fa3a1c4031fed1bee21880af01191b3e38d87431c45189e0648a9281df401c89440d781ae292206cc23d0df5035e06b80d90e6e172455740d98e6e08f4204829f1f1a29743c482630c4e036c52d40d781de035c06c86cf0e6e175455946cf8fbe3e3206cc7370b06293c52185d501b22914324811b0e6e08f46e640d98e6e162406485ef0bca0a6c14c83a9175a091c099866706b1035e52480c901ae03643c48a51186a2aec54d911d1541036639b829f0c4e294206bc737019208f420480db0dfe035c37c86f10e8234ec06c806b247a002401c9077144e0d6c50c40d9827e052c3678aa081af102406d86ff0b0608f473a8063000a0004003806b01ae036475490228fbf1e247228737047a1f7a313ce45047a018c07c8e6c81b7391473a800701b503be39b8dc90baa17245248aaf0e6e090c01780611c8a1e2448886f90e8206cc02e85890192285c07783a904b21f82077c737005e090c03086f90e8239143c4891108121bc469e91a304b603242c4805d0366285c6d3803900d604fc37a86eb13f607dc05c91e9050e096409980ef06aa189c26e8ac48c4f244426386d10cf6137452c86271581285e39b80c90b0606ac1168a3109ba289c61a835b142e0bfc50c4dc9805e1cdc12191fb149136a62e9802f048634d41f58fb09b43012c1eb4d558e26038a68dc08303561b6c38a90de8e6f2aa439b83ff14691cde55483fb0e6d1f9620487e495770a6c14f8aba9a2f092c1078529003534463188576986b049c8ab4bad85360a641d48357848e0d5a563c29b05320934563482d905a01b25abc029018636a2593c6f106c903be14d829f01dd2c8643f8875062e221a563c3a906ad2af612790329577055407b405180160142077c12501dd297680a800123f521f60878a6090e71064761482190e621f4191888e8be70c8c811429d8be6179414e8299049200cc410852f03b9208612480331041295601385d31f6128b6204802702f21f8420e81831cc5288e09f90e29427009c0bf4967835600c494945ad8b5a1e1c38145ad9a7a34ec3eb40c9819229845248a1d081200e42d6829b053e04fc0a080f714a120b669e88258f0e40da410c20f24a11f8601384090de21bd469e86eb222503260648a608257100c7f740c981922a0c0958a1d146a3cdc54647379bea2a6a095ca1d146a13ac6db810f017e1d7437b84070e4a2abc0c3827323190326541812b01910b1617f887081930b2415d80c9058a09cc1c98a1d017e105c93f42c585360b148cd8aa0858b0b1409f8a51155e101c07d84eb018241cc0c342c5882e0b1c16282bb05920a6c3d887371042297455e83bf080600fc1ff8ac70b0603243f080bf1c7e209437480dd0ef520863d88417026e0ffc55d85c90f621cdc15d82c9019202fc417412b9506105c16282c9094604ac0b88cfb0f621f840a18a5b026e29523f0c7b10e6e0aec16480c9017e208239bca2d026e288a095c12b0e6e44743c4879b0f83044c816412b85360a7c8ab80f701f204ac09f84d9080a1d7450980bf030e1c943c6904a8ebb00b46d04737944e1364251841705760b2405f80c90a0e20b239ac403007e3ccc7e2473180524292372c43712cd19d64408877062e222230acd3b21bd180e11c922c8bf3093c1078529211a0d4c00d456b848e1994846447f8202464a23ec00d20890dae11b929685cb001c03242df809645d4103820d05bd0ad608c82b485bf3da403b42db8b8a373a101c6d50da218ac33f82d483bf09148d741b78132003c7c941459ec6061a04bc097080e05140db8ad51e6a2c3a0dbc0bf028a032c1f38826828b025c2e48407036e051456a41b7812e17242038137036e05145ba41b78b92101c2bf80bf005248dc20f87890f1e1e1c3c587911c8a365c383873b0f9a1bac3c087271c7e016c005800d007a00ec3bd820316ba07f40db915f01f203ec0ef8b4084c3044c5bc41df8b92101c0ef929d02ce03cc11b9270836f06dc0da91f283bf28cc51b857f08fe11f411b85930b2a44e47c985fd0a3a077a101c03b007a28cc51b80bf0aa606cc1018b790226139416d4203836600ec01e8a35146628dc05f91750aa6101c27582db022203ec5b68b410ad61114238846f0bf20b9410187310e6e1b943f082610c2a19d42d942db8316061c16f83670fd5025e09b809719624a6c5848b77012e330c6db85c50dea1bac38482db048e043c0138e7f06d50b6e65082450eb9025e09b8cb116122ddc16d80350096025c0878c5d197e02fc12180cb087a10dc95288c91982454c09a4097804e012c6e491750afe180c62e80bf021e36dc12186f10dea34ec375870901961cd45f880831f0e025c6608e19036e36c42e38cc909e647043158f9c8e6b04b440f4603804e)))) (q (q (ReplayFast.packedGroup 6 0x96c240914b15410a6e21d8c3514a20a6c14c82c4826310ec61a8a510882461c541829b05322d1c14e8131020a4a9c53b443b88822a4c8c38a1d1506179415d85f505920a6c14c8a9b087629240678df5086e030c51a88d311ae2d1c14e8ac71af60a944d54a4988822a4c54d8a1d1ffe29228c6c3b51c5511061fa8440a31315fc5ee4441953628742f282bb0bea0b2422080cf086e030c41451878b121cdc1fb8a92a2ef161c2068784865b172c19649ef8ac2227a4f0c9e108ca27ba8b3c69b11e10a7614e8a82a2bf00bc11a87a4a2af3c8c378515582a233ea83cc29b053e41e28a8c4750996421a8a6c0270fbe44b637a91218e1242de04190b69cbf00e472f5113835608d490f49419a7a1e1c88e473da23a11d489040dd810608dc0d58eb112821b6c37f873d00d603748114ac980722b226e9c5c71ba543de025914ca1c713d47d54f3584b61ebe3d78de09d030d540d44d379a6e418271ec5891ae71cdc5494b7389963f225a3c627158e2a2a328c3bf081e1942564cd3d20c1255e06188a89287096c8304885805a3eca18bc87b062e22124a0c73b03563e5c06fc01501be408a2afc55f1179240e49d89030ace24e2495cb7f021e30a2483c23d16cd216642c8943120e250242cc92b12ae1ab44a846938d262162516c3790d15274e1bc86c5077909864e68261169d273e5f089cf168e03ec5a949d19682041c5bc49cf822635ca4e6c11d021e308a452c02d114922a62048f3485a30b447404489891222a24a2c10702062e7a495c6a91091229608e901f1e5a0272246c84910961a4c423432792560c9c4a242a7854e2292244c0f9091a12224acc11f194125566568ca509ae328248bc23923cd0c9e193891681ff013c07f4947928e1a9c3498954920f1a9c483474d8e9a256408e8ac892b31d345164953882a15fc4fa494f96e60474657485d906e20ec1938848864b2174442832510d1217619d832910b92536294857c8c93192471e8ca88c93192c3248cce928f254c4ab869b12b10c8619089070d5a1a544a3490792ae1acc4a248b991722534483855b121125362b3894c9173242c4a8855d129d157e2af88b89177157445d42a7854e274c2b089d0939708ec5b6474d823604143a648a5939e272c2ad89cc891b123424588a4a1bf012403b50c5809209ac03e48a98912210c2438840891321244548489116142de014843723a9423e08e8fb4a0e71f2c373506f88da3ef44b14179804e05e26b7c0271add38d60138e34a0bb137c32391809bf7191c6fd5045a06e400e01f8e649d273994896475d9fbe1d72506c0451d2617345064ff99aee404a782c045081e3c12706cff5022e38327dfcf9912c612a420e4fbb890a10f27c6c4e51f763f1233fc67f0702130222cc7b100ee011c22c4f258056014a772c52119993b2e17f8bf69357315c17f8be2931f263c18b89aa97bb102c7654bb797ba2eda757c30b06f649923e2c6cf0f893a3e36787a28b5b10242d64d39801a3fe25b5d0451f7d289e23a87d7232d283e0138eae941b3ef47c649b39e4a34e43064983a21a3c7c816492d810611ec01490028c2b185438249259fea1bd438486eb017e043c21b87768fa310dc47447b58226296a329c03f1d1d19460228fc68bb71ed43e843998ca2176c329439587063b9215bc399056e0e5248ec91d063e0cdc19a892c923b249448e833b130524961938325124925f619b832712f926a65b58a0c86570c64199832b13051ee64d48a270f72283c4d95047a0963f2c7a044d982861362513c671144d410601691e2835b08240d64ceb877e33aa620c4e5188140f60f89186a06745d48bb49df8ba6277a78ac3bf1e2906be29381ae958f04bc56342ab84220aaa701c15f1c053e26125908c9ecf02bc7b340a1881e02823e4c4110f9116d620885b48eef00a47c4432da2ba14e41968776897312e4884807aa00f138481e430180560c0271ace351fe9400e21b8e1b1ede475270dc4dd1c3535c66b88e629fff00a426e80c320d53fbe3738e5c9fdb009c7e78e629f8300e413190609f3b04fc0784f7f808a19ec782c5bf0b76096c29b8f049577102455d4f4f881600fc5d6c4d117593d361ed84289e93104c69e8751001a3d0226ccf8709b203ec05f8f4c8faf0efc8dd45458f121f5c3c34517804e3f3a0d7c1af0a8a145a79bc71d02993cd620f8fb71d193cce702804704e60ddc9244eef804e3ec276cd00f1dde1e1a754ce051caa3ffa747c4031fd9296e01484dd0186296a6adcd7704f133e637c87411e3533ce2f8908e93ef011472f49f5847a47c24d6c235123d06860d089ad034926961b78d5a934733e49528cf2934326844d189a50d5e27da4d1c6950d46268a4d0c9f313421a644fa486590ce21a42c688649cff08f49524e6d9b02258a726c7cb0de1388e33589f280e301c482089629c3310dc6424e07a0ba2d726e7c11d1ac5373621b8b7893bb17d46f6499f86ea0e040d3499d933e27744ea86a31339267e4cf869f0d6a27624cfc99f0d36266a463c8c7144f37343dc8a0f144d373634d86a30d2a26d2507c6b50d3e1aac5074dc9859217d422a4db9886e10f44494779a03e047494646ef807e44343bc86ef1cb9361e23a84d1208d1d76081875c975b42dc20e4b3f805a36346c391e2958b1bac8374ac1821e35c46db4abb89a2) (q (ReplayFast.packedGroup 6 0x1bac6a18f992252407402b81e506de028c0fe82b90eaa1c743db853b0a221dec81d847b029934fe15c847b1e6d34d63c3878b0ede1bac69a4d3780523e923cac4cb204118ee1318b5683df307c3ca81ef184e2d3c7da8f27047a30a41fd826083df1e5431d8c1f169e07bc6148fcf1ce907be60a81ef182130ce7b48f5294cb092c68b8f89041e09cc619479587fa0ffc60a8c1f019230443ca8c2914ca298c52f85c90ba630ac2d48bb90db2308c20190368b53092413985a88f2b304420183bf08da1e246cb8c23185229247cb8c1908f62f7c0948ec88db300a436545fd89ba17f231dc027169d17f606186528be73edc88e451d82423962215c5d51bd106fe2c181ab1b2e1ca439d85970be606fa1e0c0c309a241aa04fc039081200ac86688a9083e40540fc81fd0f121e1c6cb873b1a7a01ac04f836f0db206ac11b8583204616542c9863b0bfa14743ca83c1002a10ac7cb49578b9a3fea434c2631a6e3a8a38bd0a123291b2e01c84090f0e1e2c69e86eb00da01ac4fd8e8d04be097404f8e6a8adb174c4ab4297826e307a14ac295052e1b5a0f4c1e90ada355a19cc6330da90cd631986ca85d3175c6f3414b8296104c0858d3e856b11ec38b409d886e0ad204dc09d0006026a157c339066a21a20f9c2e9039a0aba0f6c1ed03e6008a8efc38303d5419e2019066916b22d42b288bca3ab25746ab8960a38300b408180649d0b0efc23a8e849b67174c6d9464f865e193a82fc5c5194d3b7e1d686d49a9744a49218de08dc7100c3e5905e87770de417986c50775079e0f385bc8c9f17fc14886e30c9d0e3e6be85be83730e3c0dc4c598c7a181476f4b6598b208cc5b2419d833a352a8ddc2c1059e08628dccb6d0c9a2de28d6c2c9235945de1df917692fb0ccc4be492d820e24b261ac6912255274e0168c3484eb0bcc4e941ad84ea06b2364c6050d91021611b80848143009c0504677804e19da101d1fd04053dfe2078f7e80a30004028509b9a76426a8d7c02d23bd46b61609218a257105c6854e0b8226382a724c029225516be01785ae812f05dc04b4c35848a4812308c3bf23710ee63088e4880eb30d403a437382962f7a173c37305ce0d041dc51a5896e05c28cfc3470fb5241e4838c8a86eb0dd492d5197a32e17542e38cc6a32f33142e78ce2a1af435c2e885d51985435e66e85d71989272e86b823d1395274678f89d0a327328417f8bf0a31f03f45f35187991a098c5e24d5d857e3572148c2d90521460e15d85e50c5d441e0138de11c8a0282313c0d70c4d43c68c1849281c31c4c39d80e0a0e311ec3eb50539a7a1dbc925454589ca15120e8cf230f0d06f611b81bc838b07140e880229b230b046c84f8384c6414a237cf8308dd41665a281071719386e23d81071c3541060928e4aa05710f42194fc9824a05540794f3f853e3cfa341c6830b7d0a7e14f808b2161053e0a791909f7b14a45be4e91a05636322c7c5d7191d15562c781110aa9306e7988d570b751b2636485a096a7213c44e8567113d2d36934889294c309c4700476b881a3a42374c2f50dd1176e06b8a608b1f306c2aa811f16a515562aa810f02262dc22aacc1b16990ede0599280839715540e543998b1e441c3b58398836b0bd405280ce82e7159c0da8172869b0b9c1a683b68397169c0e585db0bb1181e303859c9f673d1c1ec4f539ea601f2798c5bb03e216fa783c99b13ae0c744ca454588121514210490d86462432374c1e70881040e374810315d1182630490f09d7f22c445786ab11112ed62e98bb49b4f0eb47154c0f880a1344606c23d1b452fa6722878912dd188611a8fb28ad314e42b4915c87a7188c31083d28dd33c7c374810307ea2fc22c8c03f1e3a102c29c85908dd3040c3748f06976b08f48fd46e982061ba45fd810307f600b491f8bf88dd3030c081802d0dd2369c6d2803717ce38145d846e98186043c0818bdf005a1ba41fd8c0d09a2101420e878b0dd6397401b823d176a38145f44c0d847a30345da8fad17d11ba6204907b1d1a3afc27484d10dd204fc72283fb181e37ac73a8c0c981f08f46074f1f82063c1e08e8bf283b70b9c17781da8eaf160c11b85928e3f11d43238f3086db0b2c15e821886070db4181814d0e3e1d5a71bc47508223f9a6aac4cb08ea3f2269ac03f00ae157489440dd806203725a3c4cb08ea41c2563c57f081208f413187a5000a000469b8f9291974284146487d8afe21f204ac923012a232a306c8e70c192a4e306814b0902020c6aa86fe94cf112c1ec4a41948245d45334a8b942e05c2541d10d1e3e3aca53bc04f0a8e0f5a528c4dd1b4529262c1823b1c6d26ae01c92b691af174c7fd48d38486378243ec5c51a691e360b883850b7d1afe1f3906c8c17195c2fb45f58a0e380428645a980f2011c14483772141168e35f90128b430bcc317444187024692148c5ff065e0a4221dc60b1e0d02d605a905886b719348fa42c5800a019214dc44907e20fac268829b0f5612b42d185a9209e0a767de83c4853711241f587750f1a1682098c87d01af11048c38a8301ae28d45a3829d05360a9453b40d78262110454980d7150504c621d8c3514a211045499187155204c451a8103058a2a2c1ad81331566175442242c5943a04c451a843b186a294482086f11a76040c01491871552091417f91e70e42) (ReplayFast.packedGroup 6 0x258c254842a8c430a9408d809a85370fec4d48a850b560a6a00ac015011e015214dc0d70c420a6c7d68e051e0200dc5d68a288537100c5178a2b1652173c595850100ea2bb414d8b2302ba01dc01b875c8537100c1df84d1053648c420e4a2f805e100c12185af1b4628bc26384d100ea2c94577815d00ee00dc7ef4a8984e62a1e2e18f00950b16ac5734621805e1882540c0750205298e55d8adc94a3100c93149a980ae2d9c62585ab15fd22a614d840309ba10743c383bf0fd11d5e02b89a91fa91d262018a51161517762ee8e7a8e6b07dc781461ba0ca0322215ce8d1619088e1118c848607048493742239bea079602b8b6681ab015c56a40939ffe2d8202bc3fd0786015c3a480931f9602ee0918ec881273214049805707863f2c76481232251024e1e18093017603241ff8734817702ec0498de91af60ffc5e940bb87fe024c7ff8b1081270f0c72081771bd202ec06a8d7b178a17ec3c586eb0f12174c1df8045202a41bc30d8aff150200a469b805521aa024a05dc0571bd235ec5e281b322462bfc5428a810db1024e014804508060efc20f905b20ce432c45487870f16097c0f28201017634f437582b900d61c740a68b471aaa088c049422d820e08dc41b41fd88ea132c708904c837f1f6c0794057a2520f0c7e58d7b00ae06fc5e64057845a07f40df83c31f9644a41ff8d7b17a644a46bd8ae700ae4454215911d21fe2f5202bc02b007e44a46bd878b0dd6015c0fb8303178e093489b43038f12365c523835b1a7d08b60df9129078608b47a980c8845b35ec5dd41fda2520f0c7e58d7b178a06fe1e18fcb008a0ffc0df81fd159e154c069841707860f8444c822d1ffe31ca116c0451ff6475c6a841fd87fe154c06985d320ce07f42fd87891b2e174c3ab8af883fb17ec3c586eb0aa6105c1e183e11f4e22620dfc30307fe06fc1168ccf2252048c1ff8b1102ee100c5558c6519c62a9c0fe8423083a447467284c71fb2335a116c1bf07fe333c0df912907fe2b3c2cf817708063194531841d223a138c66b8e9519c906fe11681bf20d508b60df8fff23d106fe8948123150e08b4585859f02ee011489480d5077e00c42c18237216a2a243c3829509ba06fa544d12908562c3474a8b14845b08b454e8a99013e17546698e950dde332a116c02b0b3e05dc0228403077e298c20e84c71cee1cec2c1823703563f4c7bc822c950f44a457c8c5f005229e453a86cb085644746348e9518c10c0e57f90bf06063ffc4d58c9a860744a457f90bf1ffe2a245438c4f013e17546478e951ff106fe0d581bf06051d5e2908756a3e30ffc5fc51e99c362c4a8f3c17707863f2a894c3fd0e9142fe1ff8c8a9f7301147dc4a0585fe28148a54fb98db61b7636e83f1217d1d261e18fcb1bd22fcc20b83c31616479c8948fb918be09241298ca304761d227dcc029007e2a7c54d8403077e3ee406e80df199a2f343c48f01222a33428f3cde90ec944a66428de987863f2c1ff8de922522fe4574840323ce078c7dc8beb04a62f8a8f3c03f17ee479c7ff8bb0a3cf294c20b86271e024adc5fd51e380621b6a8cacaf90a422c426f4c4031bd22f9a894c4031bd337a481b4fd380623f4a6c0cd8122391b6e082808303560bfc36d87150e4111de0228476975b100c5d6511b8d0a057c26250ff97ae3a545e750b5a16a4472841ccab23422fea7e2c64919a5390606484031f8a1e2c3758e4115fd41ae70d8cd0a0770954841502187fe338a7fcc6ef19313f2e06580c9082e0f7c060882689b313645fd4fb78baa191c87f90ba81bf06ac11b85830e76037c3bd4e9d8c9a139485d87890f36365c74e4de79bce42ea0dfc403037e24427c6c1190c9a10dc7c6435b84820d6a6f2c64d1bc93e9630c861b07891cd639a8b109ea71cd457c4f37848e495a397c0450e5d3bd612392389d47174c442c23d11093a3620180611b461bc426387ca9cd70eac1d18c330e9d37e62c191a31bf21ca270ecc41187934ce12a908c91cf0224858476b84b6245a397c2630b0e1daa394c5d31a65148e2c182330e5d11e67518df923e911de4738ef483c7174c39541bf854a00c40d5823b077e1e243c387291f2e06fc3b781bb08f211dc29181e32071386e7c58fcb22290c0e2c18403077e10743c487870e763e5c81d8d3d0ede08b423c8f9912c6028c1814de98f121e6c70d4de78f12365c5244d818fb21e1a52fc2ff14bd309e7618e1d23451cae3958a4894bf020c72740c981922bc24b3c4750996124a3dbc3ef23411d56109911a8e5f1cbc4b341ef9ff216ea064cc1f03de1edc7dc8c2701921d52288c03f1bd613cc52f8ec481930ff46f487b703de307c064851094c700ac01f83bf0f0e0a543c3836f0ede18648944a5f827e11140358d81203914462cf8fb908062ee46118a6314be1442064cc15183e07bc3db8de9019239641268de69cb3364c7994de78b3e100c6118a5f1bce30626f4c7b7183e00fc95b8c2a9bcf40dc69fc237005600fc20183bf0f121e1c3c58f97037e1dbc375847708f2148c89481e300ad1ede156875583de307c5a785ab80564ad229dc2351e4d099e119886884cb12a480e41fd8056100c1df87890f0e34f43b790531a863e64894901d219609942d58267014607f43bd87e91a7d144681b836f805600fc20183bf0f121e1c3c58d3d0ede))) (q (q (ReplayFast.packedGroup 6 0x24443c38d3d0ede3e642558962829b031c0f28bad006e381413f40ef894e129407740a38a76074406a83c30192015c20183bf142a284456d851f0b06137489187890f1e1e1c7d787931a7a1dbc0fd8acd1a863e644b18ae502aa097412f84450146175432384c5029a19c438e86bb0d7a0b8415c453b83a2079406383c30192015c29ccacb1f5a2b721e4c5d515c9074606a805708060efc39e8ada81ab14ec02283c30192015c0e880d507f614e437780d483a314ec063805708062de40e883c909c63c8c81241d183a2447229dc1e5018e0f0c064800500ae14ec0f285db000a031c1e180c900ae2ce451f82731c0a33ec72a8277008e36d48508efe8a77092c0588b2c8a732a945d1451f80ae298a28dc4cb24250a6e23d91c4818f015c5c0829b0786032428d80c71c3609fa28dc0570a72147c88a878715aa46fc28d451f8a3e14e629c91150f161bac7f585c900ae100c1df8adb239622a43958acd15ba4104569453980ae100c5ce904515c1147e02b840315c200fc3778e5d17461e5c3734447824a0c1c079429b888e0a6c002851f0a5214e40f2824b041e4acc13f80050a52015c20b83c31706173c920872e8a730f0c06480d50a72015c20183bf16f23e2c2c386ff0e0234f485a8faf0ee61e1c5bd8b41203a24440aa91bc8a730a6c13f451f8536015c28f900b16f9147e02b8adf00ae2834565429b800a0f0c064829b22da079228dc05708061e1c3b785dd16f50a7600c905685370a6c02b8b7d00ae402c5c0429b8786032414d800500ae2b7c8b68ad085370f0c064829b0a36015c2018ae315ba14e473d900f088a0a7228dc0571e522b8a14dc3c301920a6c02b840315c62b7429c85cd201e40243c780370f9a43cc12d85b08537015c5178ae28127174c8e14005800a015c5ae809305363ce43738d3d0a3e350c12d84030ede425c29b85bd0a35147e14d809308063ce4373876f203a111484b85370dd61e2c00280570a36443481b851f0a7639e459a8b331ffa2cea29dc09305360f0c20b855307ca07fc785451f8bae378a28dc0930536353c002844780ae2e021e4cb7b1efe2e0a14dc00501a909fe02b8b2c83f713ec3e541319bd63ff409f844501df39b47cc40c780ae2dfa002c09304fe04c40028fb502161d0c013803f08060efc7a784dd206e194c3c38d35018e02f469e82951cae03bc82d8f9903f618644d24005826209fc01f80051e463fba002c27f01260a6c80583c902620f0c049827f004e0a6c223812b1e9e032428d851f000a31ca28fc13104fe0a6c04984030a2213d437185d30bae31f228dc56d18ed111e049827f20160a6c63d8f4f000904c6049827f211e09fc0498fb5026203e41e1900b0536111c09580c90a36147c29d8fad07f62ef229dc3fb189d147e13f87570a360f0c13f809305363ed4098900b01f2111c09580c91e9e3eb40028bc08a370f0c13f809305363c9c7da8131201603e4223812b01923d3c1188c5101622efa223c3c318ea31545e18a7f02563d3c0648c7909ea05747ee90c5073a0ebc76d427f9bea09fa1e4c3fb18e90a4e20186ff0ee21e247df427f8536024c57d85fd0a76001620183bf0ba617ec11e85830f121e1c7d8877b1b2e1cec06d876f000a000413f859320460f241e386390a3e146c1498619088d17f614d896f175a1e240008e451cea14ee1fd8afc8537024c29d8df505350dbe80b8fcc85370a6c1fd8b0a8537024c6d48b108127015c14d8a290126318c015836f0bfa2e6a1b7ca750126318c51483c305363f2c4d48057080613d41b78ba91f5a2cdc3e585110f0e42645d5436f805600fc02b84031cba030c373876f203a111473d90ad166d024e1b78a290536015c52e809314ba29e4514803f07863f2c552c4f515d929e602b829b06de29e45b1436f94ea28a41e1829b1f9605dc52e8aa51646015c2018a3714662de45c0836f1efe10742718b82964713d4577c03f15db41cc72e4aa594ba28a401f8e5d150b1b9c3759053251d29764d483c305363f2c02b8a8514ba2cb2542ca7507860a6c7e58057150a105c1ef8b7909ba227444b85cf09f62e0a542c3c30536015c1fd841716fe0f7c2e4889c84cb34f43b782651f3129e67a78a2894bb035c52e4a75853628a402b86ef16f5297651c8f01170128f606b8a3d1e022e92517c8a915b528ae2e788ac94530a6c06a4749887a3734449429ba0ca0a6a39ac027008a0efc3788e450ede0a5484b8619014110ae0138045077e37846a586f11c8a186414a80a085370a6c2158df518bd10ae4d4829b18c61d2439a842b00ae4a7a215c29b14f229d4883802d08551d2653d85db0786032457c8bbb1e02319c3a48c5f1faa08c494a8587075242d4145828f18c21d76137816b1a451d2657c80571faa4a7c39ac3fb18c9186e75085bc8b5f100c20f90cb0f0e07dc69e9001050d16ae105821318650a6e14d85ab005e08d43a4429b85360f0c30d44a98b9e347214dc5af053600bc4d48235080601846d186f1098e34f43b784a9154a105c1e18bd100ea0f845878861007e3c0c12781f7194e3abc765887e8b5f0a6c4d4802f0806105c66e8243202216bc7d886f119be435c69e876f19c212a45e88e0514ba2c3c01b87348953100c6d18f991d1a258c2548cd485370a6c2d5802f046a10ae2018da300c21bc469e8f990ede) (ReplayFast.packedGroup 6 0xd6433c9146879345248bd42cb9d820b5213fc65f1b4d088e12a8612837f00c40d582ff04661b6c04186dc814732fc62e8d1b17e1000e1ff8265000600141fd80a304fe099400181bf07f6028c107824b211a345c1a882870a52499c78691d31e0906fe1328003000a06fc111827f94ca2f2a0dfc003037e088e1fd80a2837f099412583c30a52423410783fb07be3c1462c857c811f0a5407b4063808a00145f88b0907923302001c00516ee099400183fb0146093c313800500c6023c11186f11a7a1dbc1658bcb04e639e42e185bf0a8606fc8bf868504fd0b2e1fd840f008a3e646a1813f04b617d430d8045000a108a13fce6b0b560a1a111d0c318b9023e13283fb0146189c0028a89179631740178f23164d018e132800307f6028c1278627000a018c0478bcb04e639e42e185bf0a86088c0dfc005184231745848fa31981023e002840f008a023c62e802f05961bc469e876f1f32350c0df813f04b617d430d42238d0a16ac8428c32837f3e641b9800504fe30c2047c005185e31b420e8c0080c709941fd80a30c4e00145448bcb197e3c8c3788b09004e1f7c5f84003811e0fec0028ca1037e4614031800304ca2f2c73c82930a6e49dc23b86f10ede088c660429384e6059c0c141bf80c60fec051800504ca189c5448bca80c70fec0314183837e16fa031c0051942018c79186f11b05018e0908cbe800712941fd800519420efc0018b5f171a00c423d818315b1000e1fd82650e9a000c215813b000a328493b80630de234f469d8293094e09cc2df830f23a10a4e00283bf008a143c1498c128857001465082651f5a10ac93b80630de234ec79184a7a1c22f62001c3fb0e9a04ec132800304e616fc187800523a2328223bc065005e3172215c3bf16be2cc4018808305fe06ac1198fb880070014650842b000a32841df8045094e01140028ca1077e042493b80031dd631ba001c4770fb2000c774442b966249dc5988bdb090210aa253cb5f171e12048f144a5800a2fc21b9c14906e511b626d818a88570bfc4b5442398423d04660441d805e3cf2051c0a3000a32fa1e4c02702950b2e3ef8ff317bd0a4e7758bde837f04f40df427f808a00147a0850f1805028e13f829301450a563ed85be8527455c80f427f87fe023a051c00519861624051800505263284090827f005a017c37a86eb18ba3ce4584427f8b12028c132824b04fd0a4e2c480a304ca093c13fc005179602c49574265800a320a111c40b14e1088608b9006843b1b0480941fb8ce23c120e8cd5b0b79060e01f86da8147028c0c183f916fd060e0028cc482633cac761412b8abe159c45d40a387fe028a077c909120a158448540d590a621442b0885480ab015458440a387ee023a050c43d1b9a2102047c00516ed015e33d84f70981015664b81ff189900561658d571aed001600280a30a2e04c2002c0a3026214f40518131004e001402b8403078607440478e631bc201540958231083a060c0648c8b002a33744e5820f07520a1c12d8b56802b04c40e8808f0256028c6f0840300aa107c0138e63083a00fc06a83bf2016175c6718ce50a22335c14980ef04ca1dec37382210029023e0518027007e00140d98403077e1bc437a8e450ede0a5437587891f4a425c6c7841f0aba028202ac0a31bc2398c013803f077e1e1c3c58d3d0dd6350c02a821d011e1b5a0e8c0a30262009c7e781310146015c6f081d10256272a0e8c1d10262028c73180d500ae100c0958bd303f61bac3c5841d098e2ab4540892a83f704c401f80a3000a015c6c781f723d624aa0e8c0d502ff0fec6454131814605fc0958b11079204ac58881fb0baa2c540bf80d508060efc09881d1161907ee0958b11110a028a0bfc0a302562c440bf92bb16250796722860082ff04ac5888ae71442287405183c315fe08f40bf8b0f1e0207ec064417f82560794588412b87f603560518005036604ac06a827f02fe10ac667417f84fe04ac06a8a9d1532028c00281b30806088c0bf8cd1141a2a146669107204e3e2469e87870472108c651865f19a505fe0028223049609fc09580d5153a2a6405181b3080605fc6668735220e083c7c485291cc608e407c8ca324223c7a0bfc12b01aa09fc00282230786028c0bf80c904962a7c54d80271f6a3c9c07c823919460ea42d785d719a6499c32f8f1f22f642e415481cd249a0a1a215c23d1e4e10aa1e4cac7162504ae051822301aa009c13f8bcd02560f24667846d094a48fc66844a599f6054478f446d953e105c3138fb50c2e33342e48f0119a10f26095827f179a03541118005049645b40588ccd20163342095c0a301aa0f0c09580c884ff028c06a811d04fd035606a8b0a857306940d486e9051509fe7f680a283f700b452841ed979e140417041e59d46028a0a6c1ed0aa103566fa80a2818f047490b40a3a3ce100c05180c704fe10742638aef029a015c5bd40c7829a028c01f80d503ca176c063859f0786032402b840303f609fc2fd846d083a175426382b91f5a2cdc59d82e19c060ed48fe8ffd1bd646ac0ac862b249a45142a1900c85732cd451e8ba084ff400c05141fb9cca10745cc8fad206e2cca0e8c1d10525028e02b83c30192028c0a68add09ea015c1e180c9018e0794051814d01aa2b7429c813107921b8a0a6cabb029907467cb80ef81de)) (q (ReplayFast.packedGroup 6 0x25442dc8946812b1d34313831b194a32b430781c3039e42840528bc7194e16c42eb8095168d186e0478055061604e412583b50636329409c83b50372015404781711b26189c125860f041a070c0e790a11e8e184e05a82928c1f1d34143825b178e17f426585b1960a2dc44d98bec8373023c09d8055049616740dc83738c1e1f7483f914e862319ec27d86d2837306e404780550496167418881391b26189c80d801b041a1d3416e8d7906560e741b1d0a106671144149432b863632b41f3833285bb298427d83b523f242820dcc08f00aa092c2ce8311027205dc0b8813b0e9a0dcc195836304e20e742df831b0cfa316465681b90bae329a0dcc91912a2248c4a4893305ba06e21b9c74d027610ec30787dd229e0834077828704b62df43098b0e866724e449786b512750cae047874d02760154125859d0622364c31381af2036006c850832b202616fc141831b107a32b2195c6270cb2195418fc5f7089e0a4a077c0ef063e159c8ed431f92a2158c4a54139811e04e459e855c82df05bc09c8b3d00aa16f441985af194a2edc1b98143175d05a602a824b0a21023e6c9862700aa092c04781691d2a0554043852d0b320774010829f08761f7434088c70b76190c2628cad01d60f3c199811b023e2e7a0eec1551b2603c407b87db094e1304184819b030717d414740879b2607742fd808682d3023c6c9862700aa04f40c1852d0b323cfc340864302d20084076843b0fba1304366850c82d30154313813d030616f402a808f02d2364c09e862703063cfc3408f3101e2058c16a85f50b321554125828f073e0bcc2d788451092211c3538cac8307092c2d885dd004102a619580a912fa261c18f899282d309c40b48182811f189c02a855f011e17ce2fd85f28c332c3c7de86139cc62f4456486f08c032e0c66d8d8719a517f65e3800112210cce49e8913066624ba2fdc24b057a0de48a781cd0b3917ce6c985bd010f092c2ce87d3010e0a3a047c55f0c4e0154010808f00aa189c2af81dd0042364c2f985f5841a3d1c0cb45f380aa189c2af81dd0a5a166401085f3049617d47e6828f03360f9c685898b12e60cdc4e345f5994a3f341478cad0b42066c26b83e71386271c35389c480031e243c38e451a7a4184000803900be2b4a0eec0211b26092c2ce801b010e023e1388153011d021e850876d029d00866c9824b00320084043808b03aa0774858820d2142493434145f38abe01546c98627049616c479f90b901ea1f6c1848f310bce428489f45dd849616742d8914f041a3c222dec24b0a5a07343ee828e8b633cec2ce45af80aa092c41b851110720cdc18f88490eda20ea1bcc27106f10cae1c4832b0151163e43b8863066e0c7c458876d110115d64308875066e0c7c450876d10fd0de62df8379050d157e2aa813d0abb0f9c41f451184e216fc1bc828a87774514193cf4707a905c602a824b016209cc3f185bf070a0c9c0b882730b7e14443f1432780aa09cc2df87db0fc60e14741824b0162364c31381671ca6083414383b10776142c809855f0aaa04f42ae83270ac333fc70e455f84e61f8c2df838502ce404c12580b1195a15762aa813d10b115466b083608a8f00e420989fb0dfa01b22a1c039208d130e1ef8b20894f1f6c882830c82bf057c34284c280a31cb4384805082f30744167845501fd01561ff817900aa317210ac3852025024601c802b035608d46f086f90de21bd46a0872d0dae1bac12d8f9f046a06ac01581bb01223c9202ac179094e05e45bb821500aa05e46e1825b1612444c5e5421580aa05e48a08c8280ab150c0bc8055042a0f9c427454382f22ddc0bc8b09046a05e486d8cc303fe00bc6cd8bca8a7704fc59f4539818641a20bcc3fb02f10ba62fb844b05270f9c1ea417182e202cc35f417b818641ea0bcc17918be05e46fa8b5c82f314e458582e9219e0ba429c802f0526150c204803902f2154c0ff8ffb1aa23d7c4b88f030bae1b9c37580f9027e08c411f8d3d0f161f94488825b098e05ec2de8547199638042c78c3d195a0ea429d4179999632140bc8ccd0a8216ec33d8dbe82f3102401789111b461e1c3c58179046208fc69e86eb0fca27ec12d81f71b860a1c61d83a9195d150e29c82930a8614e464243eb84b60faa2a1d0db179914f6574825b122e2c0a29dc1a3042e0a1a29ccdf505d1147e45686a7115d0fae01781ab046a37846d183eb0df10ba61748b788a2312ec35f450f888a12b2174c2e90526436c5b343eb87d63b1a174c29315aa2cb4204803905d22dec2878b7d1b86096c416450f80723fec6a885d70dce2e0c69e89431c010ba601c84090a1e2df46e1825b128201b2149c293000632ca149c5110a3e1294017853b05d209cc2df85c31cf2162439b80030a722a242a180c909ca3fcc37b8d53196a45943428cbd0b5630cc29e8c9f0526192c8c08bee8a7b093c8424539800632da174c53b0a72000c65a8fad22ca08d40648cbd1bc2367c174453b805e10142658e611b46032411880b08a73000c583451f80062dd2288c0031966000c6fa85108a2f00e46a8451195ae2cbc7ff8b868a1f17cc6a844dd951601da255d2870aea1b32253c003196112960018c8088ef03fc16a442b8ef23182211c24f07460a2a207c3a924ce0734207441d84e20e74145440f84aa40ec32f8c1b06c2) (ReplayFast.packedGroup 6 0x197c0748351145a006c79885bf05de0a0c10c40e980aa000412a804d0cc6166432f817301d2404c0ce836d06c507d65c18cd30f2a336a0cec05500020954026865f01d2144480940e9809a000432f850501d106067848499086505ce6b48d95003503a6000804d01d2197c0b98d791a16286464741738002013402a83ff0cbe16641118d651a16286419740e9809a16fc7988d930002166432b866300aa06bc8ad82710c4e3d1c18f82d4816f25140818b48815f060426684e31929013602a800104aa06bc6c9859d0a5a013414c82a9038e074c05b8341069e0dd47a3802301d202bc0b98a2d0b4217b41dc85050912323c1dd81819932135c64940af9b260dd47a383ab145a17b414980af08a903a66c98f310c86239c16a40b780aa000412a859d009a074c0e382a90532364c1ff80b701d205ce33c867d21623d1c0118089086211da074c3ff009a35a4282832f1a163afa05bc0b705da1b3205bcd69016d01361bc8e3d009a0db404382f705ea0f9c21e8b4c816f1b341e4404d80aa0de471e800104aa16746c981af070a0134074837502e606041d3867921620f9c05b4195903e211c41a88450ace0c8a05bcf4714ee0c7416a80cb016d060613a850b077a364451682f10bda0ee4441417381d20ffc0268055000209542ce852d02e6141c1d382550b3a14b419a41738a1616840f3832e81d30ffc1bc804d00aa000412a83851c7a16742968d93062a0d841ac8135060a03a418387b1216205d43a781730a0e0ce20b9c7b1057e074428382d70d2210f421983cf112e213444e88a1110e224c4308181090e0e62026c055000209541c283ff06f238f42ce852d062a09e41cd83a5075a18bc026874f06be066c19783bb2256320a026cd931e620b540b98195033a01320b9c3e702e5079e2a383ba82e73d1c1ea843d1a1607d40f3895b139225cc4e289c3138e1a540b9427987ce000402a825506c204941ac859d0a5a0c542c4827916b605dc366863305ae2284451888710ea17fc1b4427994ee000402a825506b20ffc1bc874f04f216fa1e4c8c7065d09e612a835906f60d841e490af04f10f2612a84690b390e3e44488ad0d4622ca1bcc055000209542ce8d9307fe189c1bc820d079205a42fa90a11e8e008404480ad026a42c403b835f06c219041c743c980aa0de4106800104aa16740e181cf0c4e364c1bf85bf07ce15821bfc3a906b20dfc32083c88ac309c49268f47016a0f522a3c51f11821a5c45f451f8d661a8446243c987520f221bcc3e700aa000412a838506f2189c6c983ff0a3e0a3c28383a307560c74685854701e2273c49b4547826a0d0c07b451fa3d60152234cd0b1a523afc19743bb8a3e22c2000c3ff00010cee2b08cc8864b0c9442e40b7889e02da19bc7db02e90abe19b82af10f60cec42d4337907220dc19b8848870b00648ce438186da0bbc043436381aa32220d1c1a306c61ad435188c486e738b46504363917a1a7c4604333917e22f4355888a865f18046644309894e19041848f310bcd0cae79887670b7d0ca644e89ef11310006000843d07ce38644494323960202fc60b431d94ee0eea18dc17118fd031e063894e863332140908b66818f031c08f8b9a83bb07744cb897f0652263218bc6b30d7226d216ec7db220a0c2a158cbab1a3237d468641e79316262423488d083bb24f449483231241071642b869310a901360268504837306e44c78998837306e41978323132106e64c0831d1309068e445888d0d3622420c7c1c50b39035606a88b50ace158c45b41759e6209e42df417190420c5c18e832f10e103be36a86791dd903b616a83e714ed021e8dd8087043102561c283810b7d021e69781e68003021c02a80950c4e00042f9813a81630f9c4b040018002328471680870876015405881cd02ea330a058c43b049616742ee914f0e9a08340778cc2811f063c1474087812a0004650862700aa092c0438271073a16fc1c287db063604ec01080f6810f015404a824b000232846c98627010e023c09d80210bea07741478fcd0336342c2c7408f80aa3284313808f0b3202c2047c599049603b431c808f0e9903b66c987db061603b479885f5227e19ba058c17101621d320b8c24b0c720c2c058c02101e1021e02a8095049602c40008ca11b26189c2ce80872036006c3b6813b21420c6c1da8d7d0b7e0ccc8094139804e151a04ac13d012a015412583730b7a167204ac555000216bc650408f804203d2000c08f027604e402a809504e20e742fd85bf0fb6000204ac08f0e9a01540dc852d02e2092c04a81cd08761f74143825b0c3205d61f38902812b023c02a830b012a1d340dc852d0272364c3138001076a0ebc2d08f4706c6183a000c095011e1d3402a81b90a5a04e40b88d930c4e092c18d8ca70002083416e862f0655000602a8d930c4e092c143825b178e00042fe8409098e107c2eb8cad231a3b1432a844b21610256047874d00aa06e4296813902e2092c04a81cd0fba36ac158828702ea096c0d184c707ce17f44948913063224ba04ac0550272023c0b8824b0e9a0254138839d0b7e1f6c18d8ca5178e16c46c08bea812b023c09c81b90e9a015429681711b26189c125830b0c3602541d785a11e8e183c0e181cf0c264282307c24b0b32183c31cc91d12362434487460f995a329c2eb88b90512))))) (q (q (q (ReplayFast.packedGroup 6 0x540b786c907c232dc2cc832882df06b40b7858900060004076801507c2221c0528d65113e2274194817c835b000402a816f04960f840018cb7035a162407680151aca0ca20d6c01b1ad225720cbcd0b010d06561c1807a831f3f8402a416f800600040b78c808307068c65e417d8d6a33f20b7c16f0002162400180ed002a359465b83e1000207a444e889f0ab6226a0b7c00300020f842c480ed002a166c0be40ed8e6e2ada00ac00100aa0054076816f0cf60dd460d8f310b760ffc1fd903b030616742a685eb02ea0c34704834d027a0f940ee8c7e8307092c2ce416f80aa000407681830e8a000c0b741838702092c14182071e1e1672076c01500020154076867b1c561b4460d84f307fe40ec2af417d850e09b469491d5196d03b600083e501d903fe0ae91cc81db00040018cbd113a221c35788a0814f10ec0b8401580aa000400a824b094902961f08899109e22742b18c90802b000425280ed1b2616740008c1b002a0ffc1fd800307c2029c05287db01fe0a3c362816f87c22d4c65b40ff800201540e781c3214207a476091911cf205ba052cd930b3a0154000800307560a3c0e781c321423b040528887104e21340be8c1e814f015400080ed0b3a306c0c187db000632dc1da83e101fe327c17680a68307000c000805501da32dc1da83e10b3a306c00a840f06fe374413682ed23a903b60768181800212920bccc7f04722da20b9c171193d058e45088751146221c31b86990c9d03fe1ac80a9193d03be450889f113a1a9c64740ed80aa092c000859d1836005434585ed07f60f842828d290436342c22989b9138a11744de40e98aea327a053c0a91e0e07344af828703e24752000c0550b1200040538d730a8216ec31e8d771b2614a40d780e9235a19ec0eb85771e1a18147a58a670bed03a62a08d770b76364c2948dc3035e404c10e85a30d86474c077821103ae113c7d940a78b1235cc00080550a5215042dd8d330fb63e246bb8d93014e46b433d81d70aee3c346ce831a814f000402a8529211a15042dd8d330fb63e246bb8d93035e029c33c80e903a2082402780ff0aee35646ce818f063503a62a0804b035a0f646ac81c10aee18ac31482d5089e17da053c5411aee1a2c2f685df02f215046bb804b035a0f644b48d5905820704688400187f60002043c889115e1ad4456404d867605cc0c184e7186100861d68c8f087a38644f489ea800303a402a81af0002095405380211c7a013404380ed02b3364c2ce86630c1503b612a844b01fe08640c040e9814e015400082550552406c1618e3d009a06bc2ce86630cae0ba2053c087009a166471e8d93014e0dd40ac80ed01d105660008087074a0e9c28640a79b2638f42cc8087009a029c07680e9012b025434284c481db364c02a84b5089603b42df90b106f6469a053c5990042013402a800104aa0af415481590cf6029c8a187b102e9029e02a800104aa0aa42cc80a706c20ffc09a4159814e143404340ad866602b435786b5118502b644686a7111d029e000859900aa0954154836106b214b4043804d035e09fc0928199032234a41f382fb087a029c26283d518a6007421940a7896a1bec2dd83d1032d021e1ff802102b201540008255015a40ec0af8e3d009a376c0d7859d0cc6195c2fb844b01fe12fc04a8275010e0b540b180a7032909d60268ddb00aa000471e80ad04aa167433181af0cae17dc225827481db1144076415f9ad223cc00d415980aa00040568e3d009a376c12a81af0b3a198c32b85f7089603fc25f815f02b20b5413ac2a920360a4a0e9c6b90d662232056c055000200841ff8e3d009a376c12a8599015a074c1ba838104ea03fc25f84bd038e1a041c2902b216106564e78135032909d602a8001004238f41c08375009a114422583e7216229dc8d385e706860c1c17882f3139e06520e9c0210b3201540008e3d009a376c12a827501fe12fc25e80950d0249540e3c2a9038e074c165427580aa112c85891a70c821b4469487b9191d02b602a8001004238f40268ddb015a1a1434090b1089603fc25f815905aa0e940008055009a008471e80ad0d0a376c34090b1089603fc25f815905aa0aa4818859904aa494a0b4c6ad062d02b679884c10b7e3eac3b3402180aa013431383ff015a364c0008255035e008481d859d22b6198c32b85f70896143488d80e987ce0c9a010c3ff015a00042cc816900420eac28640218c4e015412a828f01d207341b08021026905a6313805504aa0f9c0b485bf051207341bf41698752364c12a828f2102073c0e18560815b0154000804d0c4e05a46c98255035e02b42ce915b0cc6195c7a382e8815b0154000804d0c4e05a46c98255035e14b405683a304ea09e434085f7053e112c2fa8fb30b720a2213ccd931e6249ac260427580aa0134000862704ea273c09a855c815b015431381691b26095414780e9039e070c85080ad016a12fa13acd9304aa06bc13a859d22b6198c32b85f7089603fc25f815f1b5909d66c98255035e14b42cc82751f924494183829e84eb364c13a8f31098212f404a9081228909d61d486850d020dfc18985f7039a0d74225808f097d088e4e78842833b38c43528a190d6e23120c1c4db099a30ba0b9c4ef1882135c61c40e99b26189c02a825502d2060a026c0550002095402686570b32) (q (ReplayFast.packedGroup 6 0x10843c38d3d00362b545968fc11701006e000869101ae000c61a90ab010e10843c48e450f0e34f4861801a810f093c000869101ae000c2e78cd919a22f545898b8118ce00ac01c814b17f6049460e8091046a2024351880a80c7315c6308c5f06062d72010cb77161231745e58ef3198d006e6338bbb0fe22be2001c3ff07f6000c00d825500c614a40108001191e35d404381750346066c063831918fd021e13e8d750c0a19a431f8d6b0c3a05640a7838703ae02b200dc0630042000c29480011aea141400d808680c70084000800300c609542cd8d75191e02d40d186051aca19a431f80ad82de31fa031c0210002000c6ba80630d9202b2031cc8f1aea03b40d14055824a03ca010c0030002008468b80550fa6092c2948665041e15ec077405580060084125820f1a2e00043e9828724ea453c001824b004214a468b87d300aa083c7848fe50af6195c2fc921100c632f400d8577129a14fc1e7902b0bed018e0028063172d04ae0138b0880ab008412585290002000c6ba801b00a9018e5e58063197d00861fd802081df0a1c93a913481ab266c4ea869f13b1008601080011992339c20381f4816b141436481748043000c05a80010041031e42388450d36212a010c6c91aea008205ac003000235d412580551aca49e46bc40b19986172c66340559a16141450c400387f6000c0008f891a66323c63f827d230e3214325886e802b0014640400387f6000c00a8054815b1414043c175191d01561328c80802b000400a91b70006092c2ce852d0b4200846648005197900862828174802b0ffc010400387fe000400a80210e8a000c1258d5f010e015406a4087a36e323c07780c709190156001824b004200546af8d5d000209f43a291b71dc201541f3896110da227444d85a71a3d01560e280ef091a04ac063400380aa16742938021002a00040438d5f073a000a043c001002a00843a291b7010e323c63f80ef064a0b9c15740878b3a149c0008021075e0e747a383e707ae0e5c14440218042092c04381b300021624056868d0d0e0af42ef862e815b35a41f38162810f02b464740218b3a14b4010862d01590086647859d0a5a005400080211b2a07cc19788c71dc602a44aa85051d7d00862ce852d0a4e00041439109072e008415e862f118e02c467040218002167414391090a5a021c1e4401587f6008412a8015016903be0cd81e6816b167429683e11142227405a88870b4203ba05ac6af191d005612a859d000215241ff852d07520f8400a868d016a36541e440b58d1a0ea405a88c712c2338205ac3a91ba2021e8f6862e80430ffc010805587ce0f4a010c3fb04aa16742968055010e168468585050041021e02a82550b3a14b43168d0b0a0a3afc647405584aa1674296852700020ea400a868d0006374431683e7072e231c4b082b0802b0ea42ce82bd0c5e005414382b306fe0f2200ac2bd059a0ea469683c88007070c10688ef2142073c05a8fb280030004001801500aa021c5328c8082eb05d428f88bd0d3a23020bac8b3115e1a6c4564173881a15a20b8c23708f1057e18a8b6481db34a40af40e9846e37e204ac2c70129029e1fe8764814b1a443244095859e0b42043c181010e015400a8f890fa6345a043c3fb002a021c02a800107be14a42be821101d2029400180ed02e2327a043c087002a025433d8f311c0203a4052862b01da1d9c05386c70981029e0008003014d02560748087002a000c0008095197a05d43408173015a35b43ed84c3193d05d62dd8571034502560748055002a0004294809524da05ce001800118b21f6c7868172814f10ec0b94095800600040c18087014a00040ba82bd059a025422b8630810f0fec07480030002327c04380a702e3015400081710392130a0b8c055002a0824001800101d20ffc052817903a215cc430408782e2021c0748655094d029e0538055002a14a4000926c810f05c4001800101d2327c0538cbd03461d3c31e8d6d10f2074c282808682e3000c0008055002a03a464f80a70a5242340568cbd0d9a1f6c0b881c924d9029e1fd80030002029c0748c5902fa195464f84a70876130a0becd0b197a14141c740a7802a000400180a501d20fec64f817d0c5603b4053417d9e1a342c65e850502e21d3c1c7416f88760a7443c815901ea03dc0c886750d721a8444841598e9a04ec41e40ed866e0b74166830881d3015400a800300021494294858901da095469983fb2076364c0ac80e90036005400083df00aa25341ff8589000603b421e808903ae1a140d18cf119ee37d45c540898112113200dcf0d1a9a084400d40e980aa0054294903b07f60294001800101d232f4282819681d3005402a8d330a5240ec0f78571002a0154294825520760fec69983ff00363c241a9834501ea05bc074850b009a088a0b7c215065503a60cf913b0349029602a8fe3002b000c000818f02fa02942c48003000203b400a816f0cb223aa052c0030002063c052805504961624001800101da00540b786590cbe03a436183b1031e16fc1419134831f1624001800101da166400a40e982de015412580e90b12000c00080ed002a196432f83e1196e063c4758328831f006c21d895c81d305bc000818f03d214cc02a81cd07c2162400180ed002a092c32f80e882fb0f741948cb682df1624001800101da) (ReplayFast.packedGroup 6 0x59c65e878917de1e6c71741d9a1b60e4c16f90f70a6234940ec42159856436c06441e39d920ffc124800521ba078c72c8cd9185642ac2c18475042a32ac84f823b136e1e6210ac12909b1078e002841703c632d465b83e10b06174c3fc8ac283c7436c3d88cdf185642ac09f85830ba6078c23f8cab02522fea106c4171af608341df8403042a29ec6338be300023c047d6847b18ca318c63085830ba62dca10acd7b07fe094c12482152106338a10acfa904e6170a106c20d0423319c86d8c5a841b05d46bd83ff04a6092486e8fa9197632ac5fd8dc1047642ac3db4209a11637045a08b7b0b0e458a100c789124d07d60178cf906c907ce5e98c6512ae33720f8c409080a2f5c8068bce83df096c80641e9997630ac655804b211601e43b58bfa83cf009c5e9823d0ba6377c52a41dd8ce61f2201ec48503ba05dc1308df514b62b5201dc0bf09ca403c3c4878b0f221c1c37587270eee38fc02d90eb031610e4004803d007608041b387471c9107462fc81d083bb00146fa8ad516ea2d3c0ee908b1ffe2cb20eec92d1681075e5738ac71621074e845815119f632ea0e8c2471f1214a41079210839f41c437841cd88ea3c520e4cf9b1cdd07160028cb2838718942908a06838319ac50041af889227fa0d6c409120e3ec20d1c3a507360b52028c64d077e11ec7d787510ee21e64028418f82aa04940d24189878a16942564153890214ea0a4c11d0236328a037c11914b5001e0038c8a80871c44875400782a6068c0c78c871906101460a847515fe40dc3c38f9b000e34e2020c413099e11d484f80410f3215fc7a44041829211d484f81190f321e8c69e877f1e921c9c7a0804100de12c42c081890086155c1b8838a831f054c641818f03470ff4642418f95fe063c0cbcd7b125a2f9a0c7caff03073ffc5e241819d2240b20becf2b1b19054e6438c8316ce2bfc11e815282f317148544175a2ea2a3a0b7c40b0ef9058e1508e4882bf1de4667415b886203d20a9cbe91bc1053e06180c115e904c67ba8458825711944df40b58a0204cc1d680b50c121282090c11d205903be09890b6818f0484859851c816b14043308ede80ab054c1828054816342dc7b7902c815f11d411040a3804e4222031cc25179e284c586405185363dec24a404d8056014200dc0951db5000e1fd801b1982000400d800319b2173c348850b009a22b200dc3fb0146006c0588ca1071a000c348850b09b600046638673015e018a058c01b1906000c348850b0146136c00d8001049e02c405a8673198d02d6348806314060e246ba91091d7e181c14340b18006028c00d80af87fe000465f86910a162ddc08b8475198e104433984db0d22161c584812b1fea421c37886af0ea2205c8db880c8147006c0018c2080370fec00186910a16006c26b88ac8037006c00085cf018d00860258673080a135c3c380ef0b6a1dfc12d85370fc6410c1ec401b87f6000c348850b0036135c515401b800600042028c2b19a23fdc589400387f6006c66080030042006c0008d7b16f6336466585cf023a35ec5bd908b161a185c65a4021803600846604087835608d476e40218002006c0108ca52156336461a8ccb17ea192c23d810d09263a643cc402180360ffc5bd80210036021c6438c61049e08d443340878042162439b801b016a321a010c01b000600042e78087193a344c8b68abd09c631e41f58b2480370fec0108c83015e035c010801b000632c40518b09065a330a057c0b10042006c33980030096053c0578c9308ea161c3e4415980961f220a7c04b0ce61a4400091732439052e819824f22dd02c606b80210036000c0008c8301620fec051cb0922da31740158411197e11d40a58cb1077e00fc0a78ca10c062ddc6bd80a2829f0ffc55e8b7704b644ba0a5cb0922da3174015903321160e4c109916f17e2096c89e82511942245c5bb40218036000c34880010b9e008434691b71aea44240ad87e30e660f7c4ea89d70d56266a010c021003503be02585cf09ae1044339878f0f0e16d43e6877f0a6e39f41ec83f10a1d0356845853d072502d6001869100020ea455e80b522da442430e917507c2035200dc0010036331a05acabd04de09ac8408eda8037000426b801b01de02d2028c2a50466120436d82ff020a1c8438c80510e2903be0d9840519560ffc0af8b13170200ac6d140b58006006c05a40c787fe2e0205ac001191a319c65583ff049645b45c08cdf0472175c433401b8002006c1ff8691191a2e0412783a9157a442411a885f10d61a8c433401b8006035c0008c8d18ce42048b6903319be0f842eb889c8007006c64183ff0036000c6434063940646dc4d3400380362d9c0018001003632343398405178a173c031400380361a442c487370006312a00dc3ff003502b601c826681233cb4310401b87f6006a043c5d70951018e2c382631e361f3c2d940218b9e43ea00dc01b0d22035c00180010041006e34880d70006000400d8389075230d485580870b9e10843c4878f0f361e4c031809116da2de45bd864b2361006e34880d70006000461a90ab0036021c2e784210f121e3c3c3879b0f261dfc031809116da2de45bd864b08ea19cc28d86bb08ba12b2048c4210f123914017929500c1021e66c8cab19a22c4c5c08c670c9604840159150803700048558c35010e))) (q (q (ReplayFast.packedGroup 6 0x35ec203892d0e562faa00dcd7b07fe42f41268253025e005c03b813f1baa45cc1d484070b0e013c5fc8aad19ae0a3c00d81070996084c74b916919b9013e2c3807904b61724035804f046e468c3a087390f1e1eec2ca848b214d01ae2c3807904b63754203892d00d502760d5823700cd01ae5f18bf5035608dc23a806790023ab2020c0410445013e0838be2808302ec1ff804f00822f4c65480ad18c901062e480bb00d6027401c80411f823664033409d823e2f1a035c5c91bdd013e09183ff01760ea485e824d0032449c89290b901e203d409f82fd009e2ab488f81f2809f1724203804f08ea41343c487870e7634f423e806b06d62eea027cbcf009e3182018c025007a00c43da892d17bd01be203851880773a5c412403180621ed41564031882e00c409b803b00de08046cb873b06b61ecc64f406f8076105c09b85c900de30440648c191d92012c32680f922a607f4612406f8b92101c27290bb0f121e443cd8727013a327c3d8813f21d5019e5248c56807717242bf8407049a29640948ec900ce0064078813f007601bc61282370fea2b0a037c4e521da42ea01dcc611822132c23a81130fe62daa018c0310b92101c4d58bb91bce2f1a018c24d025200c401d804f8072010611b8868807717242038bb9217608dc3c487bd1b2e1cec5eb91f5252e0eac24140319ffe04a412685c9080e2eec5dc84e521761e243c887070e4e00c4107811321d604fc078807f02c60e12018ca4714960c545e881130075009601e84170c4e07640378b1315ce00042048b1100820094574803104322c0a018c24d04a604bc1168af8804b105c313803d03b201bc589804102ee00045888ae701762be40128b030c9a013c8ca8b0f041a2c343268237035600c4152811f12ce1e843e1872d0e821d7c52481bb23460cfc2ea81e104be0812027c0bb0a462be2012c0bb15f2105c0008b1114420ea485e824d04a200945878fc301d207dc9004041882e00045888ae70812286c50f8af1000a2c1c2d68ae9009e2be40e38b0304823a742e985d5161e2c54020854104422c320e3caf9000a2c1c20b8001162210241268583046e3edc58a81c70a821c0c3c487870e7607548d181ef1619071e5888b0f01a646542e9897a809f105c0008b1115ce2bc4204804f1f1a2c0a027c41700022c442c1824900662b9c5788005160e04a40e3804f161a07543cc87c083ab11d47a441c795e2121420b83e7087a032c060843711b901be20b8627007a07640e3803d082e189c0ec8001042a00f410e806f082e189c0ec8fff03a9083609181551bba03c407982510fb613142dd85411ecd0756106824b03a909562c1816e83ab07542c18bcf08ea132c2028a4d024609445e3864d090a10f421b811f10063f9a128c12307520934147841d23ed092e0ea8417000212140918e9502aa2f5c078843d0c8e175400c8437217a388a10ec4170c4e00f40ec821c8443403412d92a30e05084617f8e8e841b443c5e8406f882e189c01e81d900de071c20b822080df105c313803d03b2084410681c704463ffc037404f841e15042928dc31b26013a037cbbb1772092c0378bc684970924019800517922934094824b041e15042928dc3009f013c6bb85bb07b246b4340844b249a0aac2fb424b882e2f442e98bb907ce031484a42239ffe07564968bb0838f3ffc5ea404f803a007c0278e2501e203d40ea837d038d08460ec841704224084110c001042b3ffc5e9421183b208547ff82108437083c2a0916f1b8639cc6c991ad249908462428bbb1762094c23d8583178e086c5d982ff047610047478e5a841b076420b8211041a40840008bd319ae150c614420d882e40840008c6501762f4c66b820d17f232a40868a9284230764108821d9ffe1ed45dc421b84322f1a108c1d90422085605d8fff17750846106821117d62f8c5d88bf50c9a08ec1248ec908ea160c3fa80f9244e1e644b342118422101410a821984761eda10acc57178e3b2407c8d80842332945e7823b08121eda106c253177631845f181e3820e2a4a0ecc41703b22c4c0008cfb1c0a436c5888037160e0efc201820d15f2078c58681671f8e2ba20f1c41700022c441068af9046e381400b90db160e0efc20181e315e2160c8cc911116061eec12687291cb22c3a106ca210b51078e6bd90bd15d2468458141d9882e07640f18215000a05d410682111976086467d82731caa08dc887813f02ce05b47b48cb717de16ac0808755051a327c1c4864d1c3e1eda108c4e50096436c3d89153027e2fec87490ea841b08540028175082e083465d8cb5043233ec7028273080a08dc8878583008e3edc65b8cbd1e663aa4126828d04220594691420d842a139486d902119b211d40d5839304b642ac2428417046e160c75685070ff9078e6bd81e31f5a37046ea8cbb002e0efc20190bd210640820f1cd7b03b2105c0f1820d043240840008cfb17f2335c09f847b09963b3210cccbb00024372106c1e31af608347028273002e42f410883bf08062a1c8878bf72342329a108ccb517de327c11b84050f6d083665d90ab17f60efc01f8fc683c735ec1e190db07261ec45fd825b027e0ffc61390dc83b308340028211042a001412481e303b2396465d804b22a624b45fd41d987fe001486e82490066105c0ec8cbb196e33ec1398e011b66) (ReplayFast.packedGroup 6 0x13ac2e980668017009c2a08063177213ac11e8e751b461be437a8e450e821bac3c48e331ed6002c8f081f080c708f40498409004e368c26880628127009c6f08a1323f61bc42ea8d3d185a07bc3f240418036000c010806b004e105c000862700822f4c0498bd103ce08f473a864514aa39142028789179e3dac8c68bd68127105c0008bd3004e39d472287891ed625bc0f68bd68083006c001802100d6105c0008e8b012601040bd8cd68083105c0008cdd081213d402089cb075243642eb8ce50cc24632020c417000210246f08eef0de2175c69e804119c9024e20b800300022aac55384090042189c2a9809319ca140417081b919ad024e204802709d242640498da2813f096c6e1406b804e2f3420484170002333c11e92091b46334c268806b1995024e11a86ca80db009c2b6806d0072102401390a514d629b405e406d8812009c80882430de2284c8fd8da31a7a17542688d27188e3f5c61f40678de6109202dc1e12021010603387e48043105c0018627004201b41398b4f000a2dd43f1804b082e00045bf8dc5018a024c5be83e70ba6368483684250a6e11143c4878f0f16365c36f86eb0f02010402d847116ba07dc2b2862517063bd42c189cb0b25024e09f800516ea15042e083d90ce2111425d8b7b080a35fc825406d882e00045bf90db15123eb45ba8b7d01262dea010cb2d00421cc45a740218036000c59680390812105c0008b7f16f200847498b7c804300840d98a33146e154c0368b7b09a21b64488406d8042154c20b800116fe06cc5198a370c4e13d41708b830baa1b646f14021882e00045bf8a33146e189c5ae802b11ae027c5be85d51706140417083c116f5000e00d84170c4e07440b9815300060084002806d07f632e2036c00501b232ea010c021082e009c002806d185604cc102402187f600840028027082e01b6105803d87ce0822001c17302a60014001803d19764a44064403d82e6054c001803d185601b4855906280db01b43d84133804e13ac099806d21563032099c0270fc6096c2c1823d1cea1be437a80db8e821bac114406d818a13ac09f81671ade2fea01ec17302a60fec0b981530006008620380d920c630a2001c005004e105c0bb820b2156000c0e981e9197633645fd814b0402338c67380db232e135c8644003804e00141058417004232d406c8cb922da04cc2688003193e065c65e4021804e0014105841721160e4c12d82010042052c001806d122e2ff2010c027000a082c20b803d19ae33944b79197004100f684581e50079082e6e08215229638ec64f825b122e2fba0a9ccd1080e054c8318c2282a700146598dc121161ec4665815317e505ce5bc8417170205cc5a78097043905ce5c0820b02e608761fd8b7e841340cc6d0906d05820afc789417396fa17342bf817304122dea108c2ff0fed08265be85cd080e105c1f384d1209e470c3c38b750efe08241f690e682e737048718b750ce205ca105c3fb041504ce1d4824f026645ac332916f0aa1065e32e819684172dfc105821516f62e042e491c304222dd210ac133075213d47ee4211970217246e08b7b209e00845c182018a020802105cb6d17022dfc2e48a39082e272c92e8b830a0201d45a082ff04022dd41ef91c3132a2dec3ed90e284030ed40258dc1206645cc3158ee683fb3bcc60841d1803607440fe820117aa3a2c102c3fb19c508060e883fb03fa009c100923f17a508060fe8027018642b20e8cbcd19a2074476c8ccc83a32f340fe8cd10402154c54c8a9d179a3bcc62f86771cc627440e88148840333445638cce83fb2cb431d8b8083e7112423740919bc202fc04841e1958a1bd205ec23d1e0641a42c187a504be097417180bd0fd505ee268817a83b3429406441b9804e25bc2688da304621e2c37587871a7a009c92f4197876a140436886d51dc6440c0dc41839dc6307432f835c807b040c731401b803600f457f41019f363ab437882c4815b4494056403b820211ec11d803a807b006c0c1803d032e1ed460a41838036060a003c417000d03fe085847b01fd07561d4818e838f391438991a91fe506ee11e8e971f421bc417241718c8a080a0b1c1670f6103fe2c3823905fe0fbc527400d8afe098c11b81ab1d5a003475e40f380960e4c3d8826b02c23c42074d15d1f5e1dc2063c58717b902b60ae8077003a05ac8cd92850fb617b407f409d8b0e3f6c75d406f877e0952026c3ef009901b620b8003195901ae2c1823d0f4a019e12d8e00809f0914063404183fe3ad201dc2111bc900c62488f6f1e85009611d86ce803700f40128407003600c401d8587159e35ec574821900822c0c12d90c7217900ee01e8025003600c457384070b0e098c01d8ae9159e010623d821916060934129812f15f206ac11b810700cd00ee57382630b3e02ec0918af907fe2c440b880e90c8a191c3268b0f160645c4126835d05160a3c182820b050100c6203841715e200c409b8b070b0e1ec409f804115d2040401d40418062105c09b8b070726096c0258af122a62c3456784750b0e101c2e480410fda2c0a020c24d02523b2457c8113013900c65788ae7159e098c2c384e5080e1724853806f0a8a1e243c38b0315d21cec69e812900da3e0c005813f045e03ca00dc025007a105c31380310082006c4968d7b23e1006e2e480410036)) (q (ReplayFast.packedGroup 6 0x32e402d8b0685d30fdc17a89f716220ba458a42f589f2376c7a683f7082a0ed484e80ab1a46027c146823104b60bd43d7807115d22c4423d8610860f2be44fb8c5a860b317c5858cb3199e3934469414982920c14868842a8387191c0e1852122162822182c3f718be333c43e8ccc82930c140a442e98b8e0ba2182c3f7060a397c5878dcf16210c1672f8af882930fdc1828cd318be333c2e3857f1dca090c6d880f9020605241d4927c860b0fdc1da8c5f199a333c6b180f924fa040a17dc6d3072a1b52176c8bd221622fa174c57f048646ba038c6ff0ee201c2173c2e507ee0b9a02cc0590dda1e0c2398625170507ce8868437018613240f942e783ea0b940e282e716fa0ba41ed8f4d23de481c5bf84c7087a37342bf8b7b1706171c32388111c6d0ba65bf843d1b9a2d742bf82ed15aa0bec17485c709be191c4088e3716f50bee27c8b830b8e137c4f342ed8afe2b541768b7517ba2dea176c3b50a060bd41768b7485eb05540c782efa06213047b38f5085db19445a042e997162f745d342e796ba373421e8b7f0aa6034c29085c513d90b960fa817b03ba43440cb41f587ea07d20fec1fd15e107d624281c503ea0772171c41513e90b86122806485bf0fdc00042d789020efc2bf816e8007000c1b942d180064562167c00320b10b3600191928397000c0e542cb80062562163c00320a10b160018d0e8587000c51242bd8006295a15cc00319410ace0018b948563000c5c942af800630da156c00315b10aae0018b508543000c5a2429f80062e5a14ec0030bb10a660018b1c8527000c6384287800633b2142c0031a0d0a0e0018d008503000c681427f80062e3a13ec003186109e60018b1884eb000c548426d80062a52135c0031989099e0018cc084cb000c664425f80062f2a12ec003152d09560018cc684a3000c684424b80062c7a117c003180908b60018bf08453000c603422380063022110c00317c908760018c028437000c60042118006302a105c00315d508260018bfe840b000c58d4201800634120f8c00319dd07be0018ce883db000c58b41e9800631aa0f3c003170907960018ab883c3000c57941dd800631720ecc00318dd075e0018a7c83a7000c5c841d1800628ea0e2c1d1038a0fe45998adb035b00e420a81ac83a30fd40e2c1b9032d06fe0018c2083730ff40bd41ad8fce39720cbc003197d060e0018c8282ff000c661417b80062dda0b9c0031611054e0018cb0829706c40114133876a3f348fe82b8825700b448b40e1849a495a06fc43d13c9037639c8f9281b314040d240d5886e4a62064c3a9231a0c44064865b0a69032605e83a9231a13ec74040bd876a19ec27d836e8127024c28240a7879e3b1204fcd231f99024e12781830cbe12ac933406d806a008a035c281059a033c4cf406784de4062020c2ff047649ca01ec61f23bd00ee7b2818680370f7c6dc40158b0600ea003c3e7087a26ea001c00315fe000c00d8c8507fa000c20b803d0002322c5b38015003632140038bc5120e378472287891ed625bc6478c871bd6471c09f8167182a463c0204007882e00046458067000e1754647806b0ba63222035c67b1bb1019e5b38027035900f6001801b190a05fc0018c8d01b22d9a002c0cb1045000e00d800316160ff4001803d000a2c1a01ec00300362c2c20b8627007a436c00184170c4e006c585803d15aa2b9c0338b0f005a105c0008bb51621019e0018ad5082e189c00d8b0b007a105c0008b11047a160c5738409005a027c3d2403d882e019c035803d07f62c4201ecb13012e2bc46e0803c80d70fec56a81d71625019e5898ad500ce01ac588806d15f245b468b8f890ad62bc415086450cba2c0c58a8239071a045495c833f0ec21e42036c06715aa00bc11a806d15e236dc08786f90dee1d04392928914461f8a036c14b01a901ae58980670096105c04b85c90afe2bc4100908b1b822c545748b0d0902135c0ee4067880e2b54573802d00ce161c131915f0f4a2be411c856b1605019e0eb8ad480c708dc11d8c568043428414740038036000c01083fd03890086001801b014e006c0018021082e189c1fe80631846436c3988bcc80c7436c5e68409082e00040148063199a174c46b89df083e433462f825b0f1207dc1248ec90176094c3ad82851d3e03e45f98ca307123f1411d8df680c700a486d8bcd0812018c10683c11995018e86d8bcd00722fcc041806318be0924764821b01f21834665406397e608dc06e87f5049a328c16e82108043000c00d802100c6029c1fe841719a232cc67a83bf026e35ec5f9806718be3b24124825301f2328c3a9823b05fe1204665914b07be09bc185896c80cf105c09b8d7b17e600fc1df85c90056037c3c4841b098e06fc0418ca31d6204bc1d484811fba332a031c0030042006c1fe876519a21ec409f839304b6172485187890f221cec39391a318be00cc76480f900c6308c6c58d4680c735ec85e8bf301c2328a010c0030036029c1fe8bcd13563342005c9d50256238a001c00b004200140138417000600040338cb900c6303c65a406384e63eb403140678006436c0054063819213ac0628ef91eba2b02020c0c509d635c2005c021000a009c20b800300020104031800b03b22f22031cbd3214a30a2005c0410036000c010806b004e002c0368bb917a2) (ReplayFast.packedGroup 6 0x5cc0bd8e8b04d5035600680d504c630aa138d05d17bd098e13883f904c50a460618af684e3035413882df185109c606a858904e22d3a140c5d1235d09c606a8af11d1630a2131c0d5037d090e145828f04e2428206ac0d507fe090c006826319a22e0471a8b1284c70fec06a424385be0352103c43719a107fe1fa867b09ee3b142608dff01663a92053c4f7085219ec27b80a70b7507d61ed85411d6e48842144141801a2e0206ac14107fa03520a3c449028d035606a817b07ea050200ac015045906b65ae80d316fa06b45c1414181aa05040ff83f916f1070e06586e4835b17440e1415f9b9a20a20a0c173018a071206ac0d520ea2c4206ac1f501aa06b41fa814102be0ad458541ad835a2ba20afc0fd004e498206ac1f501aa41d446a40d5805a032c242843d01823fcc37b87250dea1c2408b805d01aa10dc7058243119e057c464418b91be03da0a3c3c70eea1e0c23840d5822e13840608db7086e229437b87251aa6062c0c380d51f1e125c16c8291028e0e420fad07502e5057e03f815e835b0304744415f890a138409e8187068e44ca035c8d31c8e145a006c00d00d60fec17181f4801b06b4585800d02be07fe065843d0dc907d60d68b1083bf03142708e0c838b065c06590fc836f13b4270828082bf01ac77b800d15e101ae0d6800d00d61214065843d0dca2bc2035c069038901167678eb2801b00340358e5f0089003600680ed87ee05ca042d0b7043901ae00683f7001a016e1ff817a808b01141fb800c808b01a410381c4801b00341fc805b008a335c5bf800d07ea057a02dc06b00b60212035cb6700b701ac0bb806900b600340228415041e47ac07681f5090a077c01381b70cd607fc23a84c9009e483c65641ff994a482c66d41df808a2c340ef8503079a3d3458341f581da00340bb806900b601ac10791eb0afe105446a8027036e0fd46518cd31f8a09146e941b7876a3f3414682311e6903b6006817700d2016c035820f23d615fc02281c516f62b545b6848517ba19345ba83db23de2e0c335920c80d701ac5b38085836e2bfa035c08502ee01a402d800d008a167c07681f500d61de466a8cdb0b8a191c31282ec80d7091c281806a83eb03b40068085008a07d426481ff036e077e58a8b0306060ecc0ef41ff88ea140c456804f20bd07d62bf8cd505b63292076c0850afe05dc034805b001a011420a859f16f62df423a84c90b8a07d412381ff170603b432386730c4a1aec3f7877b103635d440e41ff8992035c24285030266204c07c8dcd1ef907d62e2804516f6132423a84850afe003420a91b916da07d45c1866b0ce6189435d87ef10321dea0fac4750afe140c1da89a710261fa43dd87990b2a0cc4249408580d20714042823d037b14e457f4085810a01a40bb81c500b600340de8247027203b41fa8ccd19a61714743413987ea48a47e68b0b04b607dc09c41bd801a01a40e2815587ea2c2c18c8ca2810b01a40e28045036e2c3200cc245254900360c181bd02e609ac00681dd02aa094c15c400d80d201740e2804504ce11d404281e3057208b409790bd00323e7400641bd84d605ec0b981b7804e254a0d9c437216e3dbc24b4045808a0ffc02283f902e606cc0c18045025e01a402e81c5090a105485e826b003215fc21e9125086e08b423d90b7020e1c144018750836705cc0c182b9008a055413581dd010b00ac2bf827504da00e4034805d038a105421b811f01860a94172809b07da0212003c48504d6034c0ee817f0a4210dc003415580d201740e28415017608b4135847b0afe10dc01482f480a3148401581ff0379011602883f702ee01a40fa815500a206dc0d982e702ee01a40aa805109f207d420a820f23d63d3408e89cb05de011413187ae808b10545888b0716062ba42bf80448367154c0d983f51616333c54c8a9d061501460bb806902aa05cc02883fb062e065a028c17700d205540b9802704d63bc473a4045808a0142006c415001902b60b180ac82df0efc0b742bf80523f4204ac2bf01290ba62058e84836f06dc17482e70636397c587431b87ee397c242843d162217140168437047a42a4581824712ed0ba672f8172836f081c0db83f51d162c2a103cef702e506de1fb83f5199d05560fa82e902aa05ec27c8f4c82ab0ba45b381c502f613e41fb820702aa40c422881a1024a12146e68b7d16fe2b545b685c504c600a406181b6840f10541fb84f9038a167c5bf8b410afe11ec10c8b6d048e12146e6831b00d748a479b820700d50c6e5be8b8301da137c3238625102a3f9a174c31b16ce071420a820f02f613e41fb91eb05de0ba45bf83bf038a10545b691a116810bbe0aa82ee863705ec27c83e308510ba61748b8880d749d403543198186091483443179de2407a189ce7f04f10c2e01386771ce90b8e2bf802d05c504ce2818132861310dc17ac0c305c90ba65b78219168507f681687990f3a07f47b841b79492047c11d87bb0f7e1ce438481b685cb193408f84950f321e743a881fd8e12004404c41f580b607f45a7805b80b607d417242e79cbe2bfa172cb6718964344642414988f642dc7b7848e80b70b940fa85db05ce052402d82f505d10c1e2818ea685eb10f43bc8b0d13ee047421b80c3196a210441481991e990ba662f8ef31615016e0a483f709f23d34182830705d2)))) (q (q (q (ReplayFast.packedGroup 6 0x39a2042c11d004e02141628223012744b47344085886e009c0428229047a39a437c86f50e821c247c9800f057d021601390b702561c2c11890548033006415682a1059e02c413f4019803201c6189829880330474168801900e20a140f780850e0a1f5c1284071886e40b4541879d2242082200cc027023a1ec409f8139086e030c95281fd047a0b12001c08900e2422c04e800300320ab413f898303cd006615c80930532006413c40938ec6000c15c80270472019437c86f10dea1f0c3a0876f0e124a94142825103de10dc4e982bf0c9a160c524800f0b2e425c0e58f92811302241d480d502a2049404e809281ab022412783a901aa0acc15682a1059e00a423d8083216e1c1469d876f01c604fc3d881e7077e00fc88686d7023e06ac09140d5849e0ea431380d5229637046ea816b04de00dc0a0824b0586082c0f68587223e11ec1df840d0ef644c410241419baa007c00b914b04de057486f816b1b82095408e824f0752189c061812b057a082476d911f045e0c0438b8220825710dc23d90b70e0a1c2c384870f1a761bdc3ce91770e42470424a81e505fa08d43228edb06b20aa40f440d5823a050409f87b10ec604ac125827903da10dc2c380d4825704ac128898303e104ae168812b010a07bc0a4c70f22ed05060a0824b041609e4816858708223b520a0c2d1027204ac0c0822282730b44042817d043904ae013814881130ae400180712116027404482ad03ce07cc13f409da2963754137801d0159022611c8089254a09e2044c02700ca1be437887410ede4a94128908b03de054404e81d922ba45b4100407180060ae409d8071055a022415040718272452c0ae816b04b6068409584c709f6009c11c89170422192c038413982721d8c11c8141254a09420a0c23901fe4a9410e41399b820e4c12d812b004e04e40a0412b8256082a09cc0270272052621b80c303f9031e14280c7050d050648b82228273245c10e409381260692091c62722da0a2c14781d70eba076208fc1d304fe45746e081e681bf06dc28688e881ab0efc7be40c9868e466c09a40bd87ce237205dcf6302a5023e384807f057d02260418615216d00e601c820a80a3160c3a5404f800209aa020c041043100ce2c1823d05010036019800d009e0fe412a404f80a20034019804f01122c4a027c3f5009d022672f8cd080a300cc0a0404f801a0954019c2df009e00cc135404f87f2013a019c04f07f200ca01cc051044100ce01981730072013c06a80890572035c1fe808f0c9a07740c180c3023e0a9421b80df01360834384822d0f3a49ea047c3fd032d0226019804f01aa04bc1fe843d032e07740c18437049a001c09180c9045900ce01c804f01aa035c1fe80330572065c326818307fa10f412480bb1d9202f4292820f1b260b748b7808f051e0a247e6819b249a19ac26084bf0112469c2dc84510bee0f7c2958578817b0ae41f380bd0cd608ec4ba4033806642f40c140df832e0ae432681dd02fe04e429140c9820e08dc48a4051843608bc326805080d31bbc0a94039809e037c0b98183029200e415c83fd019100e606a803900d209341d482530516096c13381dd045a0b1c2098583046e488a0a4c0d507fa02ec09182b904ce07740cb841308ea160c01583088247048c06b824d0752107414790b91b26348a06fc1ad0292013c06a80df000f094c00341ad8292013c06a81830176001e003819682930ff402741398a42077206fc2b90193065c133822d08260862055d14d041101c608e84370e1a3a6a035c5e3243501667bb9022809f016402789070379013e131805907ea075406a8263009e13e41fa8059019207d40558e7100d61bc43b78e4500e23c8481c40ab89f2035c1fa8b0b19660c1479180ab0de2272c6f040c981aa098c02780c909f20fd402c81391cbe2c3c06f8b148273070466640c989f210a41da8243019204ce05381fe81bf137c099404f84c60fd4027805901be2c3466589f71969037e209806b1bae11243ba87ab02921bbc585406b960e397c659404f80b2098c06a81ad03ea013c1738c84809f013c0e080de809f078c06a8177001a1a441da806b19ba335466684750992013c4568889056e1f5414e406b83c6075409c806b02ab2c342648b0a827307ec035c06b1cbe035462f8ccb0272091c0aa41fb887a2c345858413086e047495289e7101e162c7be41e381aa140c0f180df961e337466a8ccd19c200e406f41e381aa140c0e0c1c103ab2c4472f8cce8383070431285d103aa01ac45e82ed1a5218d43238fc522b6317a0eac43d1616191c21b89f3221627c20e0ccd31cbe2c520d6c3f504c50526264847503f612b2099c6470c4a22c488588ae81bf10dc72e879f0e3d01665b38b7f04c603541fa8b7915aa00e402c8b7505b22dec27c920707c6090c5bc8b7f1706191c26f8437029210f44f58b4103aa19aa02cc0d504c60fd45bc8a3516fe07d45be805909f2029c5c181ad0ba2137c32380ab0381016606a826303ea2b541fa8b7916fe2dec2648059035a381c0698503086e037a02ccb7b01aa07d45be83f516f2160c23a84c9082600e406a8a35018600a421b81e306122d045b6824723d604940fb813300b10b662c182e884870ed47ca856f062102ae27c8ddb0752091c0558242856b178c75c41f587b607d48f789e284c7) (ReplayFast.packedGroup 6 0x2c1c02583930f62137412d80b31a42161c2db404580c22b54578804515fe003c57480fd098e038403487a10f321d0403e840d160e1ec425b842720d901f60708ae908f601f4588857f0fae3a5c7b18b0680fb038403f816b012a01f203fc16d22f101f65748a21143a0b5403e80ff160501f6211908104b63d5457c406995d210dc7f4404595d2018456a8af1008a2c32030caf107f2003a022c0fd098e10440a181c70e461e9c257845b1d56011202bc16700ad0166344816d0329014e17f8068809f40140ca868e808710dc038400f82ee003600680150372003c11e8180801f06fc0878173004e003412a80e7086a02f448f86f90dea1d043848e13222e01fc007822d0086065c057826702ce49c407b404382e6009c0df810f123e1bd405f80e7086a1c24709809b222e08b4007807f0dee1c9437c8741001a095402182b922720bf40c54043825a49c407a400d809e039c21a81bf02e6003402183fd02f608f401380610df21bd43a0870900a6016488b822c80b310d40968e1300fe003c02c405387fa043c0bd4043887a039a006c043017a189c12e800d03ba16a40c14043809e0ae411d8173037e02f40bd81151da21be437b875f0e4a060c139804304ca0e346a282fd059a45fc13380bf08d9010e05e82730572013c11d81731da21bc469d859f028a099c072822d008604fc03e801d029203da021c04f047605cc76886f70e4a4912015c2731c0a01ec754804702ca232a006c183005608b400687410df205cc04881bf008605ec11a810f123d00ae0b9802b01ce10d40df80bf01f63d0c382870b1a761bdc02989ad02f5014e1fe80bb21f2065a006c173005606ac04880e7086a06fc1368275017e010c0bd8235021e019437a86f70dd61c243928e13013601fc00480810546014c0fc8fbb032e04b407880f5027e0bf40c29297001a089a021c1bf02e6038c02182668123039c21a81bf0572060c0b98091032e046415280bf01361c143848d3b0f3a02ec09f8ec3045a038c7698266812305cc15c80e7086a06fc1fe817b047e0242021c3fd032e044c1268043045a04a476483ff106e077411b826a8087133c7c381430085039e0df8173017e01540bd83fd038902ee05e8cfb0f6202ea071c0bd02ce058c67d80bb82a604dc12a409780aa05ea034c583149211ec3e24055830601540df805d02fa02f404b8180802300441f680e280ab01a4116817d017a039c135857f01760ae4122810900aa1bc40ac8a0504cd056669d80bd1ee633ac00881531ec63d5a05dc17d01ce09ac2bf80bd00d208b42cf8173004e06dc13384810176065c2508265232e19cc00384d302b2054a05dc481082215fc05e810b0fbe1bc43eb80bb1d2d039e05e806902fa167c0b9802701ce06dc0d68266836f085400a41ad82e6009c0be806901ce08b41fd81970fbe1bc424084110b0e093c05e86270ede26dc11a81dd22da05fc8ae8153210240ca073c0bd045a0ae416681090472019437c86f10e8234ec728913904b6003c8a580e70902099a034c17302fa01a40c0c00104d501a602e80bd012e06fc034809d04cd01a605e908b00d105f612a817d047a013a0bec25502e602f40be80bf037e33ec7d6813f02a2099c6c4822c82fb05cc6d28255148602f20a4c0bd04aa060c1398294828b017405e809722ca0952000c3fb000100360068268828300345204139801a2f4a097c00d176104ae0068b2c824b00345e34123801a2f5a08fc00d17a903860068ae681bf00345e740dd801a2f2206ac00d17a100560068014818f031c45384651051031e22f845d106102f6006825e80333fd437b8725003100060068001002902ae0068bb8813f00345e2408f8096285c3d8809507b641b40598455228a0e7c69185e30bda18ac14786cd0a26091c33640858f4e1f1c2598e21004901c60068bcc804b15fc01240518c9a08ec52480510f76004c06e40559be609aa01dc475206900962e38e7c803715fc2e28590802b097c001c003032d001e240816e8007060c001801b000e05dc27080c1019600540b1850701550056003817701960304270804b142e45d43138015087a10dc05582b901be02f4283816b1a46038200ac00707fe138400a826a800f06fc3d8804b142e45d41ff8d7b1baa055c21e843704d6009431390330596001c126916e804b0b4431380250572001c126812f013e342c282893e804b0c54326849504aa0b3411687a30afe0092018c2ab0562025c15940038306000c018808f00e2249402a403182f6012c0188085022e030401d824b086e00b40fe915304f100ee04280c1022e13840258ff50dee1c9401d40ab887a1f42042c04b0062000c15781e1004e10dc08e80c303fa454c13e4031800600c402a8071010a023e159813703cd02160138ff50dea3fc405540318006273c04282ab055a030415084e1086e00a40184085810a07841058437018200b42708030810b0214044c4e11fea031437b8725028902168a68bde80e3092c09b81ec80ab0a5c157401989c2351a001c089000600648458151024a392c02a82b105660ab413f918903cd01560388055058a39fc1284055823a10dc0138447018e39a437a8055011e4a1200cc3a90c4e00648a5815d1b82437c12d826f010a0acc15682a103ce11ec0a490b6810b047404282990496082c0f6802d039e)) (q (ReplayFast.packedGroup 6 0xbc5a74061886e308a02cca450079001602182df00b20fe4483803d00b20fe41fa82df0086002400282570192392a002c00900e2018400280c5001d01c60b1803c80c300f4004804305be01d402e807100fa3d9c958805907ea04f4030816701ee0d1c06580551bba41e403f83e302d6454c7b68ded002e007c87782b5104621940a7407f8196003c06188cc80fb00f402e805905be010c0b3800916aa1314213919b1c96467c030886080eb016400492aa80e3161401e40698186003a030cc29047a2d2a02cc009001901561a58efc808700f402a80430006059c67d4043807a01540218047003a059c6ee9079001201fc1fc80591a46345202cc03d02ce01ec1398043003a03dc023804b231649647c291cf007a010c023804b02ce01ec13980591bda17c48c583f70bc614bc00e92b101ee01fc186834306964764344862d054e231c6704059807a059c5aa84c509ee016202ac03d2336392c075803d256204b40b380f70fb612742604043a2a600f601e805500e100f602180090196010c2518055087a1b9401e404380aa01c406f80bd008639fc030404381be132423a8055008604e41ff903f025501561fa80bc80932784235845f13f9010611e8068807b037c00480aa806710a48ba90db0f6241b404783b70bda013a017c48509c203046e688e8801300bc004809e805f00cc01e83f7005d00ce01e83f709f20124004805500663d341fc812b004e04e406e8125023a193417086f10dee1dbc6a98075008204ba03ac03d09f201248188445086e40741f48494806700f4004803300c30fe40954033801200f41fb80270092015406a8125023a04e40bc811f008204bc74a80330245010601e83f7001204e417086f11a761be43a0804100910156004803d07f204ac02484f90752063c097810b07ee04e401380928093002403883f5007b02f4004c04902d613e46e0803d001205742608055097d01266e08009002a012473d803d001205ac02acea500b1012600490e3002900f606b803d213a018201ec4fb02ba0024024801509820ff401e91c9076a085403a8fdd21220ae418790e507f6096424f80a8809313ec8a5867f09f605740b591c92122452c6ea8017003a07ac17c80491baa007c00e8017036a05ac6e0803d001237b42f8814d07ee47bc1f182b50aed00f60ae84fb2392012402a8dc107ea375486f816b2296007400b89dd074206947d5909d007a018422183f923d6027409d4061a296057486f800904f501560308055087e0122030c055009237046b3815d09f647242f2909080ab002400a83fd012d012627d8dba801301848a584f91baa007413b80ad02ba0fe412d917d1c120b7c02a8047009200dc7d68009120e2d9c013807d15662ff46f089170dea32b437581a31c1d01f66458c8517ce191c08584df036501a62c191dc80c33eb40c140559baa011c02583f507fa39ec0bd8d8500a9015e088811b16b1014e0628290808b012c3d8906d142e02cc8d2400f801e2c4c16f802f82e60fe45888009161a05cc56a823d07ea4a94585400981da003c589817301c20fd4585802f162a38248b280570cf60fe427b8af115d2130456a8907014e3b142dd813f20ee2c1c2228537038e00243b883ca805f03b45888a1d144203840b9800f162600bc58183f5161605ac72a864715fe09cc7d6807f00f62bc416a816707461d542c18ae905162c3c71782310ba2372a017c02f15d20bfc0768b1104760c540078b1302e603841fa8b0b0c9a426c08680530eb21e6419e829b07121ae40998b14805f003c58980e102ce01ec1398afe801f2bfc0b980e1008a0184214809514422874007816b073e0fe40178ae9013a466c8a98e4b231634ac101402f81c205cc03083f5161611ec00783f915aa042c022842907ee2c4404a8a21143a05ac1cf857f00fe08f401785c5161e0f6c6918b07051a0efc206825b020100be0b9800f00c20fe456a80e1008a0fdc588823d07ea2c2c0858095144228740b5839f0afe01fc16a80531606420457c802f1ac6371c0b88b0e80c305cc070800f008a0fdc588859f162a018457485c70afe05cc1fc83f515aa2c2c82e823d0c8e372a030d19b1f0a28c2022c0e102e6003c0b5859f09f213c427b8af1008a2c2c8cd816302ce3e142628d850385014626987c8801f2c34208817301c20fe41fb83f515aa2c44585857f08ea003c0288b070c2201842818085162901860b983f716222c341fa8b0b08ea0fe456a84110afe003c0288b070c221e9c3b88b07161a2c2c23a841101c204c42248155031227e2028c0e107261ec4845825b027e2ba408181ba801f2c340b983f5161611d41fb8b1107f22b5420880e115e2045c267800f00c22c1c1c98f4d04b62c3c11e85c51ac6014457c8b03048e25e2030c00f02e60fd45858b0d15e2133c1fc8ad5022e11d41fb8b11082203842cf8611144e1f5c3d38b030f32479488c8b150c8a0eac36886711dc646d42588ae9027e38e2007c17307ea2c2c1fc8ad515e2045c586847507ee2c440078b070fae4a82007cb0d08222bc400780e1098e0e4c3d8825b027e161c1fc83f707ea109c56a8b11161641b411e8475088a439c78b87a70026480a022c4c715e2003c0708ae900c22b5407e8045161613c427e8b0d162a104433991b50f4e1eb43d487130f9a1dcc7ac80091e3a) (ReplayFast.packedGroup 6 0xebc13f8481002a00ac017829f05f6012417c82f7016a06a47e682b901f208c452f402f807a15fc02586730b8e0142015c03d001209fc2bf804b098e140414f86730b8e1f22005c00b005600348aa803c805700f4005802f00a6422c004802b001e05fc12a815304ca0cb41334053807a002c313802f1512005401e8e3b005d010e75f816900861ac435489ae808705a44d886b7141500ce3d8803c805700ac017c00b001900ae01e800b02a20ed467d8003024e0362010c03d04920ddc010401b801e334c00d8cb2805332cc666801b9996006c668401f801e336c23a8cbd21a6339a00ec503011d002e01e801d008601b41fb800b003e012c01583db005237242f483d8805300f400f83f700da010c00e800b00560f6c8ba8081012a0e7c0148427245d00a601e801d07ea002c00f839307ee01b4021802b009600cc1ec903d19e617ac04a9175073e1ec409f908b051e109c01e8231009e0fd400783f90da21914014800f04c200bc03286f70e4a014c61280191995014e0298e151845014e264847500f900ce01e806d003a02548ba839f07ee010c01583db07260fd404084550bda013c213922f1bfe1b4414783550692056a015c03d07ea02548368da11b9211540199282803f0fe400583f50086003c00f8b7516f62e048868771039a2de200fc03d003a002c021806d003e00ac0bb80d10762020417c8ee7098e36bc147823102620fd41fb800f00ae32d402a81771966014c23a907d0ff611743ff405780560fd4021800f141e424c665402b807a002c00e83f5008601b41fb8081012a176c015902902a2140c1da807b0092023a02ac00f141e32ea029ca0f08220244659857f08ea3c647fa402b9856309460f800f007e0244611857f05d1007e00780c3003a00ac00f404985f647f4714402b807a0544183401f807a010c00e83f5003e0f8c098806d010202541fc843d02be10f400789cd0056018460f8c251506308a015c0271056017c06386f50c3a18ac37582d51a922a3200fc069104d002e01e801d07ea010c03683f7010202540078e0521b609cc01b813100f6170c09f801f073e00ac16a8dfd00ea0a2c069808f07c607dc10b82f704620fe4005843d00e216fc29b8d3100a60154024858d13462e22024c04911c1015621e8e430dce1dbc06383ca803f003c2ed8a8d15362a8426a8e26803b00f4021806d0102003c00e90db04e604c403d8151003e0aec2f785db151a03443458aa1156603142768054803f00f4021801d04e601ec0a880570b86436c03683f70102025416a8f331a461d541fa83f90a12007c12c4057807a38141fa8509011d014e47289db08ca270200ec03d008602043468053003a336c007805707ea422c65e910d0ee2334c0e68ce680af032c029401d808601b41fa801d0a12034417c82f10339007601e902902a2007407880cf019a066417c819c80a70fd40294055807e102c224814711e21a6c47a405380ae01541fb804301021a34029800f07f201fc04285091e9a02466148cd71972283c5bf4085807a0fdc1d79233087a19ac3f089a080ff00f4021805700aa0fdc040868d00a6021403f83af246610f43358207134101fe007850918560314276807f11f61a6c35188f905e6236a042c03d0086171c04285091e9a22b4417813108c622aa042c03d0b8e15fc1fc83f7001e05448b783af033e08c4919843d01f219ac4d08dcd004e02946e3407f82ee0314276850911ed015e029805507ea015c1ed83f9197a003c03f8cd3185a424c5c1407f807a05441d78427034d015e01e804319b610a428481512116116444a8cbc80ab00f41fb804301021a3402a806d012a0b5455a803d00da02541fb804301021a3402a82d50bce015c03f902902a20074942407f8c4629bc0a08a6914e6171c0d7405780ae01b601e804702c201da02bc03d07ee010c040868d00aa02542f382d50c3a188c04080430d1a0fdc00780c509da015c551803d22ea188c3398abf007e102c2249167028d015e47e88ed11fe23ec353849b1201015600782c90576035c2ed8aaf01a22aa45508ab3018a2362029c03d0102010c3468095001e014c16482bb1b92035c2ed918301a22a84559808500fe2aba029c3f5007a01b402980950f62153c04080430d1a00f40218077011e142403d801d0f62020421380f701e24a1402a819b0bbe18b415388c700ad01b601e805300ee023c00e804307ee02041fa850922024a1202bc04319b6003c68c81f319f9014e1fa803d00da0fe402b815102c20204021868d07ee0254284842907c645d416a90810cd604f42aa80530a120c843a289a1126213b4030408f807a462c214406d807a015c0a8816107ea01b2045c08b0b961744624408b988a171c621406d807a032c021850907f210a48c583e300f201b40458d5907b240f42f0862d1105015e01e815102c2010c04a842d0109014e0078cad00ae014c7a24085807a0fd42848cf30852152c1f1918b07b101b601e80f300d9020601e826f02ca01ea03fc0c50ce623b203ec02721e101d601e82730519007e01e809504e63814038828d002e007c214904903b501c673c803c80b30fe4002c009000a04d44e780a1000a01640048af100120164611805900122f845ef80271e5e42da02cc00500ba00245f0813501823d12002c00500860162017cb790196))) (q (q (ReplayFast.packedGroup 6 0x7400180251db6003c013800b000a45bc1fa82311e3e0194378801700322fbc0588cb280330f6c00c883e802f1dbc886800e800b0fd401e801501ae025401180390012007400180251db60ebc160805d001600ac00b81a9034e04fc002922f1f9a42040478355006a1b44021804e800b00e4001801500163c7c00e800f000a006c00f80b117f9007e23a8003001e1334323823d00f9006e0058cd319a22fcc240802e800b00e400a801d0012002c00780050f321dbc00d857f003e00a4669401f88221dfc01d8e9717f9006e007910d1975001601c8015003a0024002801b1bf6007a00bc03d0072000c00a800b1e3e007400780270a0600fc857819100f6096c734800f0df21bc43e6876f002d00fe213800300163c7c41f402b807a00e4001801500163c7c06b80950046002400e80251db60ebc02e813b0352109c41f4025807a002c0078aa31562294c16b8174802f443400b4019807a42bc7a64017997a009465d4015807a0fd40018039001e009c0058be1002a308c02290db0726017c668825b0df21bd42bf823d01b5005601e800b00060fd45f08039001e009c00c8bdf08f600fc1df801500f609cc0208c2a802b00f400c85db002e002c0238c2b002a459401540478032003c01c800b00060fd45f08bdf08f600fc1df8027008310340e4403f807a002c5ef8c1f007e0e4c3d8857f04b604fc0104019807a002c001801707ea2f840078041011200f400780031fea1bdc392809500162a345f7847b1c2e00640ef84e1196a04fc1c480a302d601dc27b86450406023a020c00f2126000a00bc0030072002c00783f517c2005c0228041197a424c61640458016000c5f0800f004e308c7b08cb28083000c00780271cd2003c001802700161bc437a86f70ede1bac6a9804123ca38bc7c783e91cce2fba020c003001609c200bc03d0016000c1fa803917c2003c01390db0f62005c09f8045184630b40458040808b000c007802700be1bdc39280c50032061c2768cd2807f00f460f90db185500e601e803f00721ec409f800b001e2fe40778cce807f0fd41354039807e00e40048cd68073003c001802700721bd43758c291a9232e201cc039001e000c01390f5185100fe01e80390902128c001800f007e0114143910d0ee21c4c77d8cfa808b000c02e800f003a024201fcce31972003c88687710072120478a403980162fe200ac03d012a09cc00e807b0b863da400a40119a7600448b04031801e000c01380868043003c0018027047a39a437c86f10e8234ec7c840138106000c00581030902003c01f83bf004e33ac3c286f10e361b8410f91c0800b335466e8ce11bf63332001c013000600145bf400387ee000a002c0050042008e033803c804300f4001800501ae02541fc80211db60b4c01840218042000c1fc800307ea002c3a6813b0141008601e8005075e0b0400183f907ea007400480950016420401a80390086013c02280230a2a06c42f885e119e6011c4b28020808f0fe41fa85890a0637343338046808b00f401c8003001602541609081000a16241fa83f9006a010c00e8009009e0ebc046842f008a140c6e6806b008f26845c14045807a0b040028003001602342f886fb007201e400e8429004240f41ec40438bda17ac046814a804300141d7800307f200740048043051e0bdc7738020808700f400183f9007201e401e80030852001404a83f501ae0ebc160801d001210f46e683e3009244245c1819d13420d543b44039807a001400183f5075e0b041fc801d0012002c2c18039226e0a34022807305f210f46e6804703423b9c1aa80431705011e01e83f907ea002428181990972109c49a899d016d011601e800307f20fd41468073034e109c3a44039807a012c002800307ea0fe400e821300710086346819d1705007601e8e0501ae09dc54490db0012025403880210a9a17ac00e868a8073002c0078b8116ea2d045be8b79077e10340744031807a28d404a8a3905a90086010803c802f00f400583db008a3d32002c0170072001200bc017006100e61fa80028063004c5bd401780060fd401e800b0946000c00b87b10056012c26e80b320da0f6c04a90db1a42152c2f08633002628d41c99175088233cc2138460804309cc2df401780262dd400b848100de003a00bc01300162d0200ac03d001609cc702807b008e1e32002c0130009001e2c1800680270fe4001c627002a0034001825d007a025412483771db60b041d78020800700f402d8015001a189c005801307fa42f415c8017006200e454480028063016c00a800d00260ff485e82b9002e0024007819704ce0774120804c802f0024005800f04520a14149828304660132009c03d001a0024005801700260ff41d4824d051601dc09f826b045a096c0ee91a30e7e21cc0cb4013807a005c702800b0572014401e80171c0a00c43b182b900c6014c009826680a7002c116401385fe12048d985830e3210643a0902300260fca028c2c504520a148608292806300f41c9825b0f6204fc15c800b0b06018c018822d0b060bfc240822b0e7e10646f84031843a041452f4015801a00540f3800f001209fc88687710816002c1508481077e016c7cb82b080570b047ad4015807a012c02d82b100160a840e8862721b61ec41c98095142e0acc018813f02ae36d412d857f0012) (ReplayFast.packedGroup 4 0x40c1401380022d9a008c001182900360008c8680170004642400980022f9a003c0011901001603b803c8007012c01e400180020fdc00140018002000e0028003000e00241334007800a0032001c0390006002c002800f000e054a001c03d0f6204fc0058003205e00e2005c00b045a001601c800b002a007400280190022004c23a83f517e5004e01e800b17f615fc00c80d7012a008c00480251db60be41d7800f02de2fbc3d8802f03263b9c5fe4011807a00e400a801d000a006424080030016040c00883930f62096c09f85830041004601c8015003a000c00280190016040c00780271cd2004437880171975004601e8039002a001406b80950046002400e8003004a3b6c17c8019002210442bf800b0206003c00980b107ea32ca008c03d082215fc04180030016040c05c800f004e1ec409f818d03263b5c0088805100e1c142338098803300f406b80950046002400180251db60bac1d7800f004e002c66c8bf50afe040c041801907261ec412d813f031a08f40188e4f122e318417e83571949001601e80390006005400e8009001e009c005800519b22fd400c83930f62096c09f891701de329466584ff1b7900662bf800900162fd465a83bf081a00641fa8cca8033003c23d8f81216d001601e801501ae025401180390012)) (q (ReplayFast.packedGroup 2 0x4fc0198005000e00dc1df8ceb044a1b5a001c01b0022003400a876f002e003c001910d000d00761fc80008037000400d83f90025006e492800e802b1214000801500b2003200ac01500261e6409040158f32006c006902d020e044c00480150021006e0008019890a016200bd029007900566bd803c8003) (ReplayFast.packedGroup 1 0x800307ea002a001c00100320074009800d08ea005469d802d000600242ac80831b1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26328 : (runProg 6 (evenMask 217) (s26328,get4 s26328 0) p26328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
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
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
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
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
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
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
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
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h34 h36 h38 h44 h68 h72 h74 h85 h98 h102 h103 h108 h120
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
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s26328 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4131,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1009,(R Z5848 u120 120),Z1009,Z1009⟩,⟨(R u102 (R Z1957 u98 98) 102),Z7371,(R u102 (R Z1957 u98 98) 102),(R u102 (R Z1957 u98 98) 102)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4842 u8 8) u72 72),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R Z1200 u85 85),(R (R (R Z6453 u24 24) u34 34) u98 98),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2291 37),(R (R (R Z7643 u24 24) u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3251⟩,⟨⟨Z675,Z5056,Z675,Z675⟩,⟨(R u21 Z1456 21),(R (R Z6825 u24 24) u68 68),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2477,Z7805,Z2477,Z2477⟩,Z3385⟩,⟨⟨Z787,Z5591,Z787,Z787⟩,⟨(R u91 Z1596 91),(R (R Z6999 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u37 Z2708 37),Z3666⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4734 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1049 21),(R (R (R Z5992 u34 34) u68 68) u98 98),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7445 u34 34) u98 98),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u27 Z522 27),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1307,(R (R Z6550 u34 34) u98 98),Z1307,Z1307⟩,⟨(R Z2378 u109 109),(R (R Z7689 u34 34) u98 98),(R Z2378 u109 109),(R Z2378 u109 109)⟩,Z3272⟩,⟨⟨Z691,(R Z5117 u36 36),Z691,Z691⟩,⟨Z1506,(R Z6873 u68 68),Z1506,Z1506⟩,Z2554,Z3469⟩,⟨⟨(R Z825 u72 72),(R Z5721 u120 120),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1642,Z7027,Z1642,Z1642⟩,Z2807,Z3747⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4759 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1113,Z6112,Z1113,Z1113⟩,⟨(R (R Z2168 u74 74) u98 98),Z7482,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1381 91),Z6654,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2432 u103 103) u109 109),(R (R Z7743 u34 34) u98 98),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3293⟩,⟨⟨Z726,(R Z5174 u120 120),Z726,Z726⟩,⟨Z1527,(R (R Z6922 u34 34) u98 98),Z1527,Z1527⟩,Z2626,Z3524⟩,⟨⟨Z910,(R Z5766 u36 36),Z910,Z910⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7092,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R (R Z2857 u103 103) u120 120),Z3814⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z4803 u8 8) u36 36) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1163 21),(R (R Z6310 u34 34) u98 98),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u44 Z2229 44),(R (R Z7526 u34 34) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3200⟩,⟨⟨(R Z639 u5 5),(R Z5015 u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1401 27),(R Z6728 u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2448 44),(R (R Z7765 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3327⟩,⟨⟨Z761,(R (R Z5378 u36 36) u120 120),Z761,Z761⟩,⟨Z1552,Z6953,Z1552,Z1552⟩,Z2658,Z3604⟩,⟨⟨(R u27 Z941 27),Z5790,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1867 u68 68) u98 98),Z7301,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,(R u121 Z2932 121),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4327,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1019,(R Z5858 u120 120),Z1019,Z1019⟩,⟨(R u37 Z1962 37),Z7375,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u65 Z447 65),(R (R Z4852 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z6471 u24 24),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2342,(R (R (R Z7648 u24 24) u34 34) u98 98),Z2342,Z2342⟩,Z3259⟩,⟨⟨Z679,(R Z5084 u120 120),Z679,Z679⟩,⟨Z1489,(R (R (R Z6840 u34 34) u68 68) u98 98),Z1489,Z1489⟩,⟨(R Z2484 u108 108),Z7810,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3415⟩,⟨⟨(R Z801 u8 8),(R Z5608 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1606,Z7006,Z1606,Z1606⟩,Z2753,Z3690⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4742 u8 8) u72 72),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z6012 u68 68),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R Z7450 u34 34) u98 98),(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,Z3089⟩,⟨⟨(R u91 Z546 91),(R (R Z4874 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1344,(R (R Z6558 u34 34) u98 98),Z1344,Z1344⟩,⟨Z2389,(R (R Z7694 u34 34) u98 98),Z2389,Z2389⟩,Z3276⟩,⟨⟨Z705,(R Z5128 u36 36),Z705,Z705⟩,⟨Z1510,(R Z6881 u68 68),Z1510,Z1510⟩,Z2580,Z3489⟩,⟨⟨(R Z829 u72 72),Z5735,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1646,Z7032,Z1646,Z1646⟩,Z2817,Z3753⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4766 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1133,(R (R Z6130 u34 34) u98 98),Z1133,Z1133⟩,⟨(R u44 Z2175 44),Z7486,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3173⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4912,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u91 Z1385 91),Z6704,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2436 44),(R (R Z7747 u34 34) u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3303⟩,⟨⟨Z733,(R Z5179 u120 120),Z733,Z733⟩,⟨Z1535,Z6931,Z1535,Z1535⟩,Z2641,Z3564⟩,⟨⟨Z920,(R Z5773 u36 36),Z920,Z920⟩,⟨(R Z1788 u36 36),(R (R Z7128 u34 34) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2862,Z3822⟩⟩,⟨⟨⟨Z300,(R (R Z4811 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1173 u24 24),Z6332,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 Z2236 44),(R (R Z7530 u34 34) u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3207⟩,⟨⟨Z647,Z5022,Z647,Z647⟩,⟨(R u91 Z1422 91),(R (R (R Z6769 u34 34) u68 68) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2452 44),Z7771,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3352⟩,⟨⟨Z766,Z5441,Z766,Z766⟩,⟨(R u27 Z1560 27),(R Z6973 u24 24),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2670 u36 36),Z3616⟩,⟨⟨(R u91 Z971 91),Z5799,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1879 37),(R Z7340 u24 24),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2938 121),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4607 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1030,(R Z5953 u68 68),Z1030,Z1030⟩,⟨(R u37 Z1972 37),(R (R Z7401 u34 34) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u10 Z462 10),(R (R Z4858 u8 8) u72 72),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6537 u34 34) u98 98),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2351 u38 38),(R Z7656 u24 24),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3264⟩,⟨⟨(R u10 Z683 10),Z5091,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1498 u85 85),(R (R (R Z6845 u34 34) u68 68) u98 98),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 Z2499 57),Z7834,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3441⟩,⟨⟨Z807,Z5656,Z807,Z807⟩,⟨(R Z1628 u24 24),Z7012,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R Z2774 u38 38),Z3696⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4748 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1095,(R Z6026 u68 68),Z1095,Z1095⟩,⟨(R u121 Z2106 121),Z7463,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u91 Z555 91),(R (R Z4887 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1356 u74 74),(R (R Z6564 u34 34) u98 98),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2406,(R (R Z7733 u34 34) u98 98),Z2406,Z2406⟩,Z3280⟩,⟨⟨Z712,Z5141,Z712,Z712⟩,⟨Z1514,Z6893,Z1514,Z1514⟩,(R Z2590 u98 98),Z3508⟩,⟨⟨(R Z878 u85 85),(R Z5748 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1650,(R (R Z7058 u34 34) u98 98),Z1650,Z1650⟩,Z2829,Z3763⟩⟩,⟨⟨⟨Z149,(R (R Z4793 u8 8) u72 72),Z149,Z149⟩,⟨Z1137,(R (R Z6254 u34 34) u98 98),Z1137,Z1137⟩,⟨Z2214,(R Z7507 u24 24),Z2214,Z2214⟩,Z3182⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z4981 u36 36),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1391 91),(R (R Z6719 u24 24) u68 68),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2440 44),(R (R Z7757 u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,(R Z3314 u120 120)⟩,⟨⟨Z752,(R Z5187 u120 120),Z752,Z752⟩,⟨Z1539,Z6938,Z1539,Z1539⟩,Z2646,Z3574⟩,⟨⟨Z926,(R (R Z5779 u36 36) u120 120),Z926,Z926⟩,⟨Z1811,(R (R Z7133 u34 34) u98 98),Z1811,Z1811⟩,Z2870,Z3828⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R Z4826 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1183,Z6340,Z1183,Z1183⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7543,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3211⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z5032 u120 120),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1426 91),(R (R (R Z6783 u34 34) u68 68) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2463,Z7775,Z2463,Z2463⟩,Z3372⟩,⟨⟨Z773,Z5462,Z773,Z773⟩,⟨(R u27 Z1571 27),Z6986,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2682,Z3644⟩,⟨⟨(R u91 Z980 91),(R Z5811 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),(R (R Z7354 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2942 121),Z3891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4715 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1040 u68 68),(R Z5986 u68 68),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2019,(R (R Z7434 u34 34) u98 98),Z2019,Z2019⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u10 Z481 10),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6545 u34 34) u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u102 Z2366 102),(R Z7673 u24 24),(R u102 Z2366 102),(R u102 Z2366 102)⟩,Z3268⟩,⟨⟨Z687,(R Z5098 u120 120),Z687,Z687⟩,⟨Z1502,(R Z6858 u68 68),Z1502,Z1502⟩,⟨Z2541,Z7839,Z2541,Z2541⟩,Z3447⟩,⟨⟨Z816,Z5691,Z816,Z816⟩,⟨(R Z1632 u24 24),Z7022,(R Z1632 u24 24),(R Z1632 u24 24)⟩,(R u102 Z2796 102),Z3742⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4755 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1103 21),(R (R Z6064 u34 34) u98 98),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u10 Z2136 10),Z7474,(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u57 Z3111 57)⟩,⟨⟨Z565,(R (R (R Z4894 u8 8) u72 72) u120 120),Z565,Z565⟩,⟨(R u27 Z1377 27),Z6572,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2418,(R (R Z7738 u34 34) u98 98),Z2418,Z2418⟩,Z3284⟩,⟨⟨Z721,(R (R Z5153 u36 36) u120 120),Z721,Z721⟩,⟨Z1519,Z6898,Z1519,Z1519⟩,Z2600,Z3517⟩,⟨⟨Z901,(R Z5754 u36 36),Z901,Z901⟩,⟨Z1654,(R (R Z7072 u34 34) u98 98),Z1654,Z1654⟩,Z2850,Z3799⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4798 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1146 u85 85),Z6270,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2221 u108 108),Z7520,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3195⟩,⟨⟨Z622,(R Z5002 u36 36),Z622,Z622⟩,⟨(R u27 Z1395 27),(R Z6723 u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2444,(R (R Z7761 u34 34) u98 98),Z2444,Z2444⟩,Z3319⟩,⟨⟨Z757,Z5192,Z757,Z757⟩,⟨Z1548,Z6945,Z1548,Z1548⟩,Z2651,Z3598⟩,⟨⟨Z932,(R (R Z5785 u36 36) u120 120),Z932,Z932⟩,⟨(R (R Z1817 u97 97) u103 103),Z7146,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R Z2884 u24 24),Z3840⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z4834 u8 8) u72 72) u120 120),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R Z1195 u85 85),(R (R Z6363 u34 34) u98 98),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z2284 37),Z7559,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3239⟩,⟨⟨Z671,Z5039,Z671,Z671⟩,⟨(R u91 Z1430 91),(R (R (R Z6796 u34 34) u68 68) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2470,Z7788,Z2470,Z2470⟩,Z3378⟩,⟨⟨Z778,(R Z5490 u120 120),Z778,Z778⟩,⟨(R u91 Z1586 91),(R (R Z6995 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2696 u120 120),Z3651⟩,⟨⟨Z992,(R Z5819 u120 120),Z992,Z992⟩,⟨(R u102 (R u101 Z1935 101) 102),(R (R Z7359 u34 34) u98 98),(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,(R u57 Z2949 57),(R (R (R Z4011 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4155,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1011 u24 24),(R Z5849 u120 120),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1959 37),Z7372,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1232,(R (R (R Z6454 u24 24) u34 34) u98 98),Z1232,Z1232⟩,⟨Z2299,(R (R (R Z7644 u24 24) u34 34) u98 98),Z2299,Z2299⟩,Z3252⟩,⟨⟨(R u10 Z676 10),(R Z5078 u36 36),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1470,(R (R (R Z6829 u34 34) u68 68) u98 98),Z1470,Z1470⟩,⟨Z2481,Z7807,Z2481,Z2481⟩,Z3390⟩,⟨⟨Z790,Z5596,Z790,Z790⟩,⟨(R u91 Z1597 91),(R (R Z7000 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3668⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4736 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u21 Z1055 21),(R Z5994 u68 68),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z7447 u34 34) u98 98),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u27 Z531 27),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u10 Z1321 10),(R (R Z6552 u34 34) u98 98),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2382,(R (R Z7691 u34 34) u98 98),Z2382,Z2382⟩,Z3273⟩,⟨⟨Z699,(R Z5123 u120 120),Z699,Z699⟩,⟨Z1507,(R Z6875 u68 68),Z1507,Z1507⟩,Z2559,Z3470⟩,⟨⟨Z826,Z5723,Z826,Z826⟩,⟨Z1643,Z7028,Z1643,Z1643⟩,Z2808,Z3749⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4761 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,Z6114,Z1114,Z1114⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z7483,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4901 u8 8) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1382 91),Z6664,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2433 u103 103),(R (R Z7744 u34 34) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3294⟩,⟨⟨Z728,Z5175,Z728,Z728⟩,⟨Z1529,Z6923,Z1529,Z1529⟩,Z2627,Z3525⟩,⟨⟨Z913,(R (R Z5770 u36 36) u120 120),Z913,Z913⟩,⟨Z1765,Z7093,Z1765,Z1765⟩,(R (R Z2858 u103 103) u117 117),Z3816⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4806 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1164 21),(R (R Z6311 u34 34) u98 98),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2230 44),(R (R Z7527 u34 34) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3202⟩,⟨⟨(R Z640 u5 5),(R (R Z5017 u36 36) u120 120),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1402 27),(R Z6729 u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2449,(R (R Z7766 u34 34) u98 98),Z2449,Z2449⟩,Z3339⟩,⟨⟨Z763,(R Z5379 u36 36),Z763,Z763⟩,⟨Z1553,Z6954,Z1553,Z1553⟩,Z2660,Z3613⟩,⟨⟨(R u27 Z945 27),Z5793,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R Z7310 u34 34) u98 98),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,(R u121 Z2933 121),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4367,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1022,(R Z5869 u120 120),Z1022,Z1022⟩,⟨(R u37 Z1969 37),Z7376,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z6494 u34 34) u98 98),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2345,(R (R (R Z7649 u24 24) u34 34) u98 98),Z2345,Z2345⟩,Z3260⟩,⟨⟨Z680,Z5085,Z680,Z680⟩,⟨(R Z1494 u85 85),(R (R (R Z6842 u34 34) u68 68) u98 98),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2485,Z7811,Z2485,Z2485⟩,Z3417⟩,⟨⟨(R Z803 u8 8),(R Z5610 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1618,Z7008,Z1618,Z1618⟩,Z2757,Z3691⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4743 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z6020 u68 68),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u57 Z2083 57),(R (R Z7451 u34 34) u98 98),(R u57 Z2083 57),(R u57 Z2083 57)⟩,Z3096⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4879 u8 8) u72 72) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1348,(R (R Z6559 u34 34) u98 98),Z1348,Z1348⟩,⟨Z2395,(R (R Z7695 u34 34) u98 98),Z2395,Z2395⟩,Z3277⟩,⟨⟨Z706,Z5131,Z706,Z706⟩,⟨Z1511,(R Z6882 u68 68),Z1511,Z1511⟩,Z2582,Z3491⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5736,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1647,Z7033,Z1647,Z1647⟩,Z2819,Z3754⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4767 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1134,(R (R Z6131 u34 34) u98 98),Z1134,Z1134⟩,⟨Z2207,(R (R (R Z7502 u24 24) u34 34) u98 98),Z2207,Z2207⟩,Z3174⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),(R Z4917 u120 120),(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨(R u91 Z1387 91),(R Z6713 u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2437,(R (R Z7754 u34 34) u98 98),Z2437,Z2437⟩,(R Z3311 u120 120)⟩,⟨⟨Z739,Z5180,Z739,Z739⟩,⟨Z1536,(R Z6934 u24 24),Z1536,Z1536⟩,Z2642,Z3568⟩,⟨⟨Z921,(R Z5774 u36 36),Z921,Z921⟩,⟨(R Z1789 u36 36),(R (R Z7129 u34 34) u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2864,Z3823⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4812 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1180,Z6333,Z1180,Z1180⟩,⟨(R u44 Z2239 44),Z7531,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3208⟩,⟨⟨Z650,Z5026,Z650,Z650⟩,⟨(R u91 Z1423 91),(R Z6771 u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2453 44),Z7772,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3353⟩,⟨⟨Z768,Z5443,Z768,Z768⟩,⟨(R u27 Z1564 27),(R Z6979 u24 24),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2676,Z3619⟩,⟨⟨(R u91 Z973 91),Z5800,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1880 37),(R (R Z7343 u34 34) u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2939 121),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4659 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1033,(R Z5954 u68 68),Z1033,Z1033⟩,⟨(R u37 Z1973 37),Z7403,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u10 Z463 10),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6538 u34 34) u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2353 u38 38),(R Z7661 u24 24),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3265⟩,⟨⟨(R u10 Z684 10),(R Z5092 u36 36),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R Z1499 u85 85),(R (R (R Z6846 u34 34) u68 68) u98 98),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2516 121),Z7835,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3443⟩,⟨⟨Z810,Z5661,Z810,Z810⟩,⟨Z1629,Z7013,Z1629,Z1629⟩,(R Z2776 u38 38),Z3727⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4751 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1100 21),(R (R Z6061 u34 34) u98 98),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z2112 u97 97) u109 109),Z7464,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u91 Z557 91),(R (R Z4888 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1357 u74 74),(R (R Z6566 u34 34) u98 98),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2407,(R (R Z7735 u34 34) u98 98),Z2407,Z2407⟩,Z3281⟩,⟨⟨Z713,(R Z5144 u120 120),Z713,Z713⟩,⟨Z1515,Z6895,Z1515,Z1515⟩,(R Z2592 u98 98),Z3510⟩,⟨⟨Z883,(R Z5749 u120 120),Z883,Z883⟩,⟨Z1651,Z7062,Z1651,Z1651⟩,Z2830,Z3786⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4795 u8 8) u72 72) u120 120),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1138,(R (R Z6256 u34 34) u98 98),Z1138,Z1138⟩,⟨(R Z2217 u108 108),(R Z7509 u24 24),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3184⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),Z4982,(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,⟨(R u91 Z1392 91),(R Z6720 u68 68),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2441 44),(R (R Z7758 u34 34) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R Z3315 u120 120)⟩,⟨⟨Z753,(R Z5188 u120 120),Z753,Z753⟩,⟨Z1545,Z6940,Z1545,Z1545⟩,Z2647,Z3575⟩,⟨⟨Z929,(R Z5780 u36 36),Z929,Z929⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7134 u34 34) u98 98),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2871,Z3830⟩⟩,⟨⟨⟨Z343,(R (R Z4827 u8 8) u72 72),Z343,Z343⟩,⟨Z1184,Z6344,Z1184,Z1184⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7554,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3219⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5033,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1427 91),(R Z6785 u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2464,Z7784,Z2464,Z2464⟩,Z3373⟩,⟨⟨Z774,(R Z5466 u36 36),Z774,Z774⟩,⟨(R u91 Z1580 91),Z6988,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2683,Z3645⟩,⟨⟨(R u91 Z982 91),(R Z5812 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7356 u34 34) u98 98),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2943 121),(R (R Z3979 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4723,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1041 u68 68),(R (R (R Z5989 u34 34) u68 68) u98 98),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z2032 u36 36) u38 38),Z7438,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u10 Z482 10),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6546 u34 34) u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2367,(R Z7676 u24 24),Z2367,Z2367⟩,Z3269⟩,⟨⟨(R u10 Z688 10),Z5100,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1503,(R Z6859 u68 68),Z1503,Z1503⟩,⟨Z2542,Z7841,Z2542,Z2542⟩,Z3449⟩,⟨⟨Z819,(R (R Z5713 u36 36) u120 120),Z819,Z819⟩,⟨Z1635,Z7023,Z1635,Z1635⟩,Z2797,Z3743⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4756 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1104 21),Z6072,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z2164 u98 98) u108 108),Z7475,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z567 10),(R (R Z4895 u8 8) u72 72),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1378 91),Z6590,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2427,(R (R Z7739 u34 34) u98 98),Z2427,Z2427⟩,Z3285⟩,⟨⟨(R Z722 u74 74),(R Z5154 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1520,Z6900,Z1520,Z1520⟩,Z2616,Z3519⟩,⟨⟨Z904,(R Z5755 u36 36),Z904,Z904⟩,⟨Z1655,(R (R Z7085 u34 34) u98 98),Z1655,Z1655⟩,(R (R (R Z2853 u103 103) u117 117) u120 120),Z3810⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4800 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1148,Z6286,Z1148,Z1148⟩,⟨(R u44 Z2224 44),(R (R Z7522 u34 34) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3197⟩,⟨⟨Z628,Z5005,Z628,Z628⟩,⟨(R u27 Z1396 27),(R Z6725 u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2445,(R (R Z7762 u34 34) u98 98),Z2445,Z2445⟩,Z3321⟩,⟨⟨Z758,(R Z5375 u36 36),Z758,Z758⟩,⟨Z1549,(R Z6947 u24 24),Z1549,Z1549⟩,Z2652,Z3599⟩,⟨⟨Z933,(R Z5786 u36 36),Z933,Z933⟩,⟨Z1850,Z7147,Z1850,Z1850⟩,(R u57 Z2915 57),Z3854⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z4836 u8 8) u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R Z1196 u85 85),(R (R Z6364 u34 34) u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2285 37),Z7564,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3245⟩,⟨⟨(R u10 Z672 10),Z5041,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1446,(R Z6800 u68 68),Z1446,Z1446⟩,⟨Z2471,Z7789,Z2471,Z2471⟩,Z3380⟩,⟨⟨Z781,(R Z5495 u120 120),Z781,Z781⟩,⟨(R u91 Z1590 91),(R (R Z6996 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2698 u120 120),Z3661⟩,⟨⟨Z999,Z5820,Z999,Z999⟩,⟨(R u102 (R u101 Z1939 101) 102),(R (R Z7360 u34 34) u98 98),(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,(R u57 Z2950 57),(R (R Z4019 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4163,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1014 u24 24),Z5851,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u37 Z1960 37),Z7373,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4847 u8 8) u72 72),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1248 u72 72),(R (R (R Z6455 u24 24) u34 34) u98 98),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2329,(R (R (R Z7646 u24 24) u34 34) u98 98),Z2329,Z2329⟩,Z3257⟩,⟨⟨(R u10 Z677 10),Z5082,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1476,(R Z6833 u68 68),Z1476,Z1476⟩,⟨(R Z2482 u108 108),Z7808,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3412⟩,⟨⟨(R Z798 u8 8),Z5601,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1598 91),Z7001,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u37 Z2714 37),Z3670⟩⟩,⟨⟨⟨Z35,(R (R Z4739 u8 8) u72 72),Z35,Z35⟩,⟨(R u21 Z1060 21),(R Z6000 u68 68),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z7448 u34 34) u98 98),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u91 Z541 91),(R (R Z4869 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u10 Z1324 10),(R (R Z6556 u34 34) u98 98),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2383,(R (R Z7692 u34 34) u98 98),Z2383,Z2383⟩,Z3274⟩,⟨⟨Z700,Z5125,Z700,Z700⟩,⟨Z1508,(R Z6876 u68 68),Z1508,Z1508⟩,Z2571,Z3472⟩,⟨⟨(R Z827 u72 72),Z5724,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1644,Z7029,Z1644,Z1644⟩,Z2811,Z3750⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1115,Z6126,Z1115,Z1115⟩,⟨Z2170,Z7484,Z2170,Z2170⟩,Z3158⟩,⟨⟨(R u44 Z583 44),(R (R Z4902 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1383 91),Z6670,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2434 u103 103) u109 109),(R (R Z7745 u34 34) u98 98),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3297⟩,⟨⟨Z729,Z5176,Z729,Z729⟩,⟨Z1533,Z6924,Z1533,Z1533⟩,Z2632,Z3539⟩,⟨⟨Z914,(R Z5771 u36 36),Z914,Z914⟩,⟨(R Z1786 u36 36),(R (R (R Z7108 u24 24) u34 34) u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2860,Z3817⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4807 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1167,(R (R Z6312 u34 34) u98 98),Z1167,Z1167⟩,⟨(R u44 Z2233 44),(R (R Z7528 u34 34) u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3204⟩,⟨⟨(R Z642 u5 5),(R Z5019 u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1403 27),(R Z6730 u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2450,(R (R Z7767 u34 34) u98 98),Z2450,Z2450⟩,Z3341⟩,⟨⟨Z764,Z5431,Z764,Z764⟩,⟨(R u27 Z1558 27),Z6957,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2662,Z3614⟩,⟨⟨(R u27 Z954 27),Z5796,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1869 u68 68) u108 108),Z7312,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,(R u121 Z2934 121),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4527,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1026,(R Z5870 u120 120),Z1026,Z1026⟩,⟨(R u37 Z1970 37),Z7389,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z455 u74 74),(R (R Z4856 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z6534 u34 34) u98 98),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2348,(R (R (R Z7650 u24 24) u34 34) u98 98),Z2348,Z2348⟩,Z3262⟩,⟨⟨Z681,Z5089,Z681,Z681⟩,⟨(R Z1495 u85 85),(R (R (R Z6843 u34 34) u68 68) u98 98),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2487 u108 108),Z7814,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3418⟩,⟨⟨Z804,(R Z5615 u36 36),Z804,Z804⟩,⟨Z1622,Z7010,Z1622,Z1622⟩,Z2764,Z3692⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4744 u8 8) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z6022 u68 68),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2093 121),(R (R Z7452 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1354 u74 74),(R (R Z6560 u34 34) u98 98),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2403,(R (R Z7696 u34 34) u98 98),Z2403,Z2403⟩,Z3278⟩,⟨⟨Z707,Z5136,Z707,Z707⟩,⟨Z1512,(R (R Z6891 u34 34) u98 98),Z1512,Z1512⟩,Z2585,Z3495⟩,⟨⟨(R u65 Z859 65),Z5737,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1648,Z7035,Z1648,Z1648⟩,Z2824,Z3755⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1135,(R (R Z6132 u34 34) u98 98),Z1135,Z1135⟩,⟨Z2209,(R Z7504 u24 24),Z2209,Z2209⟩,Z3178⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4956 u36 36),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1388 91),(R Z6715 u68 68),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2438,(R (R Z7755 u34 34) u98 98),Z2438,Z2438⟩,(R Z3312 u120 120)⟩,⟨⟨Z747,(R Z5183 u120 120),Z747,Z747⟩,⟨Z1537,Z6935,Z1537,Z1537⟩,Z2644,Z3570⟩,⟨⟨Z924,(R (R Z5775 u36 36) u120 120),Z924,Z924⟩,⟨Z1791,(R (R Z7131 u34 34) u98 98),Z1791,Z1791⟩,Z2865,Z3824⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R (R (R Z4816 u8 8) u36 36) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1181,Z6335,Z1181,Z1181⟩,⟨(R u44 Z2242 44),Z7540,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3209⟩,⟨⟨Z656,Z5028,Z656,Z656⟩,⟨(R u91 Z1424 91),(R Z6776 u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2454 44),Z7773,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3355⟩,⟨⟨Z770,(R Z5444 u36 36),Z770,Z770⟩,⟨(R u27 Z1565 27),(R (R Z6982 u34 34) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2677,Z3620⟩,⟨⟨(R u91 Z977 91),(R Z5803 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1882 37),Z7347,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2940 121),Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1038 u68 68),(R Z5955 u68 68),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1974 37),(R (R (R Z7424 u24 24) u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u10 Z475 10),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6539 u34 34) u98 98),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2354 u38 38),(R Z7662 u24 24),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3266⟩,⟨⟨Z685,Z5093,Z685,Z685⟩,⟨Z1500,(R (R (R Z6847 u34 34) u68 68) u98 98),Z1500,Z1500⟩,⟨(R u121 Z2529 121),Z7836,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3445⟩,⟨⟨Z813,(R (R Z5668 u36 36) u120 120),Z813,Z813⟩,⟨(R Z1630 u24 24),Z7014,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R Z2777 u38 38),Z3729⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u98 98),(R (R Z4752 u8 8) u72 72),(R (R (R Z87 u68 68) u74 74) u98 98),(R (R (R Z87 u68 68) u74 74) u98 98)⟩,⟨(R u21 Z1101 21),(R (R Z6062 u34 34) u98 98),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2117,Z7465,Z2117,Z2117⟩,(R Z3103 u108 108)⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1358 u74 74),(R (R Z6568 u34 34) u98 98),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2414,(R (R Z7736 u34 34) u98 98),Z2414,Z2414⟩,Z3282⟩,⟨⟨(R Z719 u74 74),(R Z5148 u36 36),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1517,Z6896,Z1517,Z1517⟩,(R Z2593 u98 98),Z3512⟩,⟨⟨Z894,Z5750,Z894,Z894⟩,⟨Z1652,Z7065,Z1652,Z1652⟩,Z2831,Z3787⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4796 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1139,Z6258,Z1139,Z1139⟩,⟨(R Z2219 u108 108),(R Z7510 u24 24),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3186⟩,⟨⟨Z618,(R Z4992 u36 36),Z618,Z618⟩,⟨(R u91 Z1393 91),(R (R (R Z6721 u34 34) u68 68) u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2442 44),(R (R Z7759 u34 34) u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R Z3316 u120 120)⟩,⟨⟨Z754,(R Z5189 u120 120),Z754,Z754⟩,⟨Z1546,Z6942,Z1546,Z1546⟩,Z2648,Z3579⟩,⟨⟨Z930,(R (R Z5783 u36 36) u120 120),Z930,Z930⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7135 u34 34) u98 98),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2873,Z3832⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R (R Z4828 u8 8) u36 36) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1193,(R (R Z6361 u34 34) u98 98),Z1193,Z1193⟩,⟨(R u37 Z2278 37),Z7555,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3220⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5035,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1428 91),(R Z6790 u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2465,Z7785,Z2465,Z2465⟩,Z3375⟩,⟨⟨Z776,(R Z5471 u36 36),Z776,Z776⟩,⟨(R u91 Z1584 91),(R (R Z6992 u34 34) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2688,Z3647⟩,⟨⟨Z985,(R Z5813 u120 120),Z985,Z985⟩,⟨(R u102 (R u101 Z1933 101) 102),(R (R Z7357 u34 34) u98 98),(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,(R u121 Z2944 121),(R (R Z3991 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4727,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1043 21),(R (R (R Z5990 u34 34) u68 68) u98 98),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7439,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u10 Z485 10),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6547 u34 34) u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u102 Z2370 102),(R Z7680 u24 24),(R u102 Z2370 102),(R u102 Z2370 102)⟩,Z3270⟩,⟨⟨(R u10 Z689 10),Z5115,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1504,(R Z6860 u68 68),Z1504,Z1504⟩,⟨Z2548,Z7844,Z2548,Z2548⟩,Z3463⟩,⟨⟨Z822,(R Z5714 u36 36),Z822,Z822⟩,⟨Z1640,Z7024,Z1640,Z1640⟩,(R (R Z2801 u117 117) u120 120),Z3745⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4757 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1105 21),Z6084,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z7478,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1379 91),Z6594,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2429 u103 103) u109 109),(R (R Z7740 u34 34) u98 98),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3288⟩,⟨⟨(R Z723 u74 74),(R Z5155 u36 36),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1524,Z6917,Z1524,Z1524⟩,Z2621,Z3521⟩,⟨⟨Z906,(R Z5761 u36 36),Z906,Z906⟩,⟨Z1657,Z7089,Z1657,Z1657⟩,(R (R (R Z2855 u103 103) u117 117) u120 120),Z3811⟩⟩,⟨⟨⟨Z247,(R (R Z4801 u8 8) u72 72),Z247,Z247⟩,⟨(R u21 Z1160 21),Z6288,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u44 Z2226 44),(R (R Z7523 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3198⟩,⟨⟨Z634,(R Z5012 u36 36),Z634,Z634⟩,⟨(R u27 Z1398 27),(R Z6726 u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2446 44),(R (R Z7763 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3325⟩,⟨⟨Z759,(R Z5376 u36 36),Z759,Z759⟩,⟨Z1550,(R (R Z6949 u34 34) u98 98),Z1550,Z1550⟩,Z2654,Z3602⟩,⟨⟨Z934,(R Z5787 u36 36),Z934,Z934⟩,⟨(R (R Z1865 u98 98) u108 108),Z7296,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R u57 Z2929 57),Z3859⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z4838 u8 8) u72 72),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1197 u85 85),Z6372,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z2287 37),Z7565,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3246⟩,⟨⟨Z673,(R Z5053 u120 120),Z673,Z673⟩,⟨Z1447,(R Z6803 u68 68),Z1447,Z1447⟩,⟨Z2475,Z7793,Z2475,Z2475⟩,Z3382⟩,⟨⟨Z783,Z5587,Z783,Z783⟩,⟨(R u91 Z1591 91),(R (R Z6997 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2699 u120 120),Z3663⟩,⟨⟨Z1003,Z5825,Z1003,Z1003⟩,⟨(R u102 (R u101 Z1940 101) 102),(R (R Z7361 u34 34) u98 98),(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,(R u57 Z2951 57),(R (R Z4023 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4179,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1016,(R Z5857 u120 120),Z1016,Z1016⟩,⟨(R u37 Z1961 37),Z7374,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1249 u120 120),(R Z6469 u24 24),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2341,(R (R (R Z7647 u24 24) u34 34) u98 98),Z2341,Z2341⟩,Z3258⟩,⟨⟨(R u10 Z678 10),Z5083,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1483,(R (R (R Z6839 u34 34) u68 68) u98 98),Z1483,Z1483⟩,⟨(R Z2483 u108 108),Z7809,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3413⟩,⟨⟨(R Z799 u8 8),Z5606,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1603,Z7003,Z1603,Z1603⟩,(R u37 (R u21 Z2716 21) 37),Z3689⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z6006 u68 68),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u102 Z2048 102),(R (R Z7449 u34 34) u98 98),(R u102 Z2048 102),(R u102 Z2048 102)⟩,Z3074⟩,⟨⟨(R u91 Z544 91),(R (R Z4873 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1329,(R (R Z6557 u34 34) u98 98),Z1329,Z1329⟩,⟨Z2386,(R (R Z7693 u34 34) u98 98),Z2386,Z2386⟩,Z3275⟩,⟨⟨Z701,Z5127,Z701,Z701⟩,⟨Z1509,(R Z6878 u68 68),Z1509,Z1509⟩,Z2574,Z3475⟩,⟨⟨(R Z828 u72 72),(R Z5734 u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1645,Z7030,Z1645,Z1645⟩,Z2813,Z3752⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4765 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1132,(R (R Z6129 u34 34) u98 98),Z1132,Z1132⟩,⟨(R u44 Z2172 44),Z7485,(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z3172⟩,⟨⟨(R u44 Z585 44),(R (R Z4903 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1384 91),Z6702,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2435,(R (R Z7746 u34 34) u98 98),Z2435,Z2435⟩,Z3302⟩,⟨⟨Z732,Z5177,Z732,Z732⟩,⟨Z1534,Z6926,Z1534,Z1534⟩,Z2639,Z3563⟩,⟨⟨Z918,(R Z5772 u36 36),Z918,Z918⟩,⟨(R Z1787 u36 36),(R (R Z7118 u34 34) u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2861,Z3820⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z4809 u8 8) u72 72) u120 120),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1168,Z6316,Z1168,Z1168⟩,⟨(R u44 Z2235 44),(R (R Z7529 u34 34) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3205⟩,⟨⟨(R Z643 u5 5),Z5021,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1421 91),(R (R (R Z6738 u34 34) u68 68) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2451,(R (R Z7768 u34 34) u98 98),Z2451,Z2451⟩,Z3351⟩,⟨⟨Z765,Z5432,Z765,Z765⟩,⟨(R u27 Z1559 27),(R (R (R Z6972 u24 24) u34 34) u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2665,Z3615⟩,⟨⟨(R u91 Z967 91),(R Z5798 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z7333 u24 24) u34 34) u98 98),(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,(R u121 Z2935 121),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4595,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1028,(R Z5871 u120 120),Z1028,Z1028⟩,⟨(R u37 Z1971 37),Z7396,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u10 Z460 10),(R (R Z4857 u8 8) u72 72),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z6536 u34 34) u98 98),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2350 u38 38),(R (R (R Z7651 u24 24) u34 34) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3263⟩,⟨⟨(R u10 Z682 10),Z5090,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1496,(R (R (R Z6844 u34 34) u68 68) u98 98),Z1496,Z1496⟩,⟨(R u57 Z2490 57),Z7815,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3420⟩,⟨⟨Z806,Z5636,Z806,Z806⟩,⟨(R Z1627 u24 24),Z7011,(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2768,Z3694⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z6024 u68 68),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2100 121),Z7462,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3100⟩,⟨⟨(R u91 Z554 91),(R (R Z4886 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1355,(R (R Z6562 u34 34) u98 98),Z1355,Z1355⟩,⟨Z2404,Z7719,Z2404,Z2404⟩,Z3279⟩,⟨⟨Z711,(R Z5138 u36 36),Z711,Z711⟩,⟨Z1513,Z6892,Z1513,Z1513⟩,(R Z2588 u98 98),Z3496⟩,⟨⟨(R u65 Z866 65),(R Z5747 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1649,Z7057,Z1649,Z1649⟩,Z2827,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1136,Z6166,Z1136,Z1136⟩,⟨Z2211,(R Z7506 u24 24),Z2211,Z2211⟩,Z3180⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),Z4957,(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨(R u91 Z1390 91),(R Z6716 u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2439,(R (R Z7756 u34 34) u98 98),Z2439,Z2439⟩,Z3313⟩,⟨⟨Z751,Z5184,Z751,Z751⟩,⟨Z1538,(R (R Z6936 u34 34) u98 98),Z1538,Z1538⟩,Z2645,Z3572⟩,⟨⟨Z925,(R Z5776 u36 36),Z925,Z925⟩,⟨Z1799,(R (R Z7132 u34 34) u98 98),Z1799,Z1799⟩,Z2867,Z3825⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4824 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1182,Z6338,Z1182,Z1182⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7541,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3210⟩,⟨⟨(R Z665 u69 69),Z5029,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1425 91),(R Z6777 u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2455,Z7774,Z2455,Z2455⟩,Z3359⟩,⟨⟨Z772,Z5452,Z772,Z772⟩,⟨(R u27 Z1570 27),Z6983,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2681,Z3642⟩,⟨⟨(R u91 Z979 91),Z5804,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1883 37),(R (R Z7353 u34 34) u98 98),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2941 121),Z3888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4671,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1039 u68 68),(R Z5966 u68 68),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z2011,(R Z7430 u24 24),Z2011,Z2011⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u10 Z480 10),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6540 u34 34) u98 98),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2355 u38 38),(R Z7663 u24 24),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3267⟩,⟨⟨Z686,Z5095,Z686,Z686⟩,⟨Z1501,(R Z6848 u68 68),Z1501,Z1501⟩,⟨(R (R Z2537 u97 97) u117 117),Z7837,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3446⟩,⟨⟨Z815,(R Z5670 u36 36),Z815,Z815⟩,⟨(R Z1631 u24 24),Z7015,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R Z2778 u38 38),Z3739⟩⟩,⟨⟨⟨Z88,(R (R Z4753 u8 8) u72 72),Z88,Z88⟩,⟨(R u21 Z1102 21),(R (R Z6063 u34 34) u98 98),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z7466,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z560,(R (R Z4891 u8 8) u72 72),Z560,Z560⟩,⟨(R u27 Z1363 27),Z6570,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2415,(R (R Z7737 u34 34) u98 98),Z2415,Z2415⟩,Z3283⟩,⟨⟨(R Z720 u74 74),(R Z5150 u36 36),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1518,Z6897,Z1518,Z1518⟩,Z2594,Z3515⟩,⟨⟨Z898,Z5751,Z898,Z898⟩,⟨Z1653,Z7071,Z1653,Z1653⟩,Z2832,Z3792⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4797 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1145 u85 85),Z6264,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2220 u108 108),(R (R Z7512 u34 34) u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3193⟩,⟨⟨Z621,Z4993,Z621,Z621⟩,⟨Z1394,(R Z6722 u68 68),Z1394,Z1394⟩,⟨Z2443,(R (R Z7760 u34 34) u98 98),Z2443,Z2443⟩,Z3317⟩,⟨⟨Z755,Z5190,Z755,Z755⟩,⟨Z1547,Z6943,Z1547,Z1547⟩,Z2649,Z3595⟩,⟨⟨Z931,(R (R Z5784 u36 36) u120 120),Z931,Z931⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7136 u34 34) u98 98),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2876,Z3835⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z4831 u8 8) u72 72),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1194,(R (R Z6362 u34 34) u98 98),Z1194,Z1194⟩,⟨(R u37 Z2281 37),Z7558,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3233⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z5038 u120 120),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1429 91),(R Z6792 u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2469,Z7786,Z2469,Z2469⟩,Z3376⟩,⟨⟨Z777,(R Z5477 u120 120),Z777,Z777⟩,⟨(R u91 Z1585 91),(R (R Z6993 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2695 u120 120),Z3649⟩,⟨⟨Z989,Z5816,Z989,Z989⟩,⟨(R u102 (R u101 Z1934 101) 102),(R (R Z7358 u34 34) u98 98),(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,(R u121 Z2945 121),(R (R Z4003 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4733 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1047 21),(R (R (R Z5991 u34 34) u68 68) u98 98),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7444 u34 34) u98 98),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u27 Z518 27),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6548 u34 34) u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u102 Z2375 102),(R (R Z7688 u34 34) u98 98),(R u102 Z2375 102),(R u102 Z2375 102)⟩,Z3271⟩,⟨⟨(R u10 Z690 10),Z5116,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1505,(R Z6861 u68 68),Z1505,Z1505⟩,⟨Z2552,Z7851,Z2552,Z2552⟩,Z3465⟩,⟨⟨(R Z824 u72 72),(R Z5716 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1641,Z7026,Z1641,Z1641⟩,Z2806,Z3746⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1112,Z6092,Z1112,Z1112⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z7479,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u10 Z576 10),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1380 91),Z6596,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2430 u103 103) u109 109),(R (R Z7742 u34 34) u98 98),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3291⟩,⟨⟨Z724,Z5158,Z724,Z724⟩,⟨Z1526,Z6921,Z1526,Z1526⟩,Z2623,Z3522⟩,⟨⟨Z908,(R (R Z5764 u36 36) u120 120),Z908,Z908⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7090,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R (R Z2856 u103 103) u117 117) u120 120),Z3813⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4802 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1162 21),(R (R Z6309 u34 34) u98 98),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u44 Z2227 44),(R (R Z7525 u34 34) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3199⟩,⟨⟨Z637,(R Z5014 u36 36),Z637,Z637⟩,⟨(R u27 Z1399 27),(R Z6727 u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2447 44),(R (R Z7764 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3326⟩,⟨⟨Z760,(R Z5377 u36 36),Z760,Z760⟩,⟨Z1551,Z6951,Z1551,Z1551⟩,Z2656,Z3603⟩,⟨⟨Z935,Z5789,Z935,Z935⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R Z7297 u34 34) u98 98),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,(R u121 Z2931 121),Z3861⟩⟩,⟨⟨⟨Z406,(R (R (R Z4839 u8 8) u36 36) u72 72),Z406,Z406⟩,⟨(R Z1198 u85 85),Z6396,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z2290 37),(R (R (R Z7633 u24 24) u34 34) u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3247⟩,⟨⟨Z674,Z5055,Z674,Z674⟩,⟨(R u21 Z1455 21),(R (R (R (R Z6819 u24 24) u34 34) u68 68) u98 98),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2476,Z7803,Z2476,Z2476⟩,Z3384⟩,⟨⟨Z784,(R Z5588 u36 36),Z784,Z784⟩,⟨(R u91 Z1592 91),(R (R Z6998 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 Z2703 37),Z3665⟩,⟨⟨Z1005,(R Z5834 u120 120),Z1005,Z1005⟩,⟨(R u102 (R u101 Z1941 101) 102),Z7362,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,(R u57 Z2953 57),(R (R Z4039 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26328 ok26328)
