import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s36566 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 57349) (lf 57349)) (node (lf 88255274414894044227608580) (lf 131951999451166) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362592287) (lf 1117002670428586030) (lf 4362592287) (lf 4362592287)) (node (lf 7449976939) (lf 8707556831907562078216) (lf 7449976939) (lf 7449976939))) (node (node (lf 900803497552822404) (lf 3449251) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7315267629) (lf 131955623329876) (lf 7315267629) (lf 7315267629)) (node (lf 745551) (lf 135804450734131) (lf 745551) (lf 745551)) (node (lf 16175194349) (lf 8117360104038119899150) (lf 16175194349) (lf 16175194349))) (node (node (lf 3825410057) (lf 878304192388087836) (lf 3825410057) (lf 3825410057)) (node (lf 11216124826914795126824) (lf 9150341751067296202780) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1549304248956272664) (lf 1112477079225761818) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980598971) (lf 8191147090228696973344) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606352326811) (lf 126457260564582) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953526425) (lf 8855247895680004816936) (lf 12953526425) (lf 12953526425)) (node (lf 6510338081) (lf 882803945067020336) (lf 6510338081) (lf 6510338081)) (node (lf 1135043461647171776) (lf 8707854102468317904964) (lf 1135043461647171776) (lf 1135043461647171776)))) (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 8412490009117514285188) (lf 136350717116456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 1080980472224153684) (lf 17114325151) (lf 17114325151)) (node (lf 68726792478821) (lf 8781388844198808289288) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 9961593105864873598982) (lf 10604339230) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 130304007577765) (lf 131956831289446) (lf 130304007577765) (lf 130304007577765)) (node (lf 16175079625) (lf 806241099449761800) (lf 16175079625) (lf 16175079625)) (node (lf 2007219) (lf 8707863079980758712334) (lf 2007219) (lf 2007219))) (node (node (lf 10404369013426501148690) (lf 837756401438113822) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1080969475564880040) (lf 9150368772665060474908) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1810525) (lf 1071955127940530202) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 8781650066171335786528) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8191210140627843072142) (lf 1080987065200279648) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1126003273486450842) (lf 9150539916047970631720) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15369789603) (lf 990895284127760444) (lf 15369789603) (lf 15369789603)) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3277145) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 139649520484396) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575585) (lf 1144050658216755320) (lf 12953575585) (lf 12953575585)) (node (lf 139104127639725) (lf 8191345235418162102280) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295441555) (lf 14362435670) (lf 14295441555) (lf 14295441555)) (node (lf 61027123601455) (lf 8855193843688383250456) (lf 61027123601455) (lf 61027123601455)) (node (lf 5704933445) (lf 1112519958971924488) (lf 5704933445) (lf 5704933445)) (node (lf 8389566517) (lf 8781388854094412939290) (lf 8389566517) (lf 8389566517))) (node (node (lf 4093878299) (lf 1008898684836642856) (lf 4093878299) (lf 4093878299)) (node (lf 12685058213) (lf 8412670146501176623132) (lf 12685058213) (lf 12685058213)) (node (lf 139103053717661) (lf 990890335050367008) (lf 139103053717661) (lf 139103053717661)) (node (lf 14093884496544902398014) (lf 8191345250811324891172) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88521357631641) (lf 86871619387416) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738221912093) (lf 900815594528817196) (lf 35738221912093) (lf 35738221912093)) (node (lf 134706081079461) (lf 999920075568562268) (lf 134706081079461) (lf 134706081079461)) (lf 3326235))) (node (node (node (lf 11208351879) (lf 3195245) (lf 11208351879) (lf 11208351879)) (node (lf 792726454291169416) (lf 136351925076026) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 178127595274309) (lf 8855464099248444571744) (lf 178127595274309) (lf 178127595274309)) (node (lf 110621361578709332567638062) (lf 6493974567954688507918) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 954862087519273092) (lf 774702708119928856) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1071961176731410598) (lf 8855473066865280729112) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 135254830145746) (lf 882783600276701198) (lf 135254830145746) (lf 135254830145746)) (node (lf 974951) (lf 8191345245313766752282) (lf 974951) (lf 974951))) (node (node (lf 121508719763613) (lf 1135014320024813612) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564839) (lf 7895981169550786134046) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664186910) (lf 1112492473059868708) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 17114603713) (lf 8707854091473201627184) (lf 17114603713) (lf 17114603713))) (node (node (lf 1335331) (lf 116558702215196) (lf 1335331) (lf 1335331)) (node (lf 139100906021037) (lf 9150539918246993887276) (lf 139100906021037) (lf 139100906021037)) (node (lf 7584145509) (lf 5903597689503081414664) (lf 7584145509) (lf 7584145509)) (lf 3260715)))) (node (node (node (node (lf 286727) (lf 3277117) (lf 286727) (lf 286727)) (node (lf 99517413499043) (lf 94569274638376) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341883) (lf 9298276001523035996206) (lf 8523341883) (lf 8523341883)) (node (lf 909419) (lf 6936696422425988169736) (lf 909419) (lf 909419))) (node (node (lf 900812294652502148) (lf 3391869) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 499757) (lf 126458199326806) (lf 499757) (lf 499757)) (node (lf 1794243) (lf 806222407751811080) (lf 1794243) (lf 1794243)) (node (lf 16175194289) (lf 7231970431693979353102) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805780617) (lf 954870333855924252) (lf 10805780617) (lf 10805780617)) (node (lf 106114751783085) (lf 6862963500321660567580) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241869851) (lf 792718200235491354) (lf 6241869851) (lf 6241869851)) (node (lf 16846250171) (lf 8117414157129253093408) (lf 16846250171) (lf 16846250171))) (node (node (lf 122608365609119) (lf 1080980471888609364) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711622809) (lf 954873083440300072) (lf 16711622809) (lf 16711622809)) (node (lf 15101321437) (lf 990888683031461936) (lf 15101321437) (lf 15101321437)) (node (lf 3252619) (lf 8781713136357328388164) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 6912598055) (lf 98967589650476) (lf 6912598055) (lf 6912598055)) (node (lf 35738221944865) (lf 1080981571735781462) (lf 35738221944865) (lf 35738221944865)) (node (lf 68727060930605) (lf 8191147077034557440008) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95667109314694) (lf 13087637548) (lf 95667109314694) (lf 95667109314694)) (node (lf 1062952877965025444) (lf 138554572243056) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1966304) (lf 1112492471180820488) (lf 1966304) (lf 1966304)) (node (lf 2023603) (lf 6493974574551758274586) (lf 2023603) (lf 2023603))) (node (node (lf 120409073885339) (lf 1008893187278503966) (lf 120409073885339) (lf 120409073885339)) (node (lf 483379) (lf 900822190524940316) (lf 483379) (lf 483379)) (node (lf 68725987057693) (lf 806241101060374560) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549853) (lf 8117360116132747804708) (lf 16980549853) (lf 16980549853))) (node (node (lf 35736342749209) (lf 1035953271707844708) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222026797) (lf 8486466136592473571368) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 1062952878165819452) (lf 1876069) (lf 1876069)) (lf 3162383))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (node (lf 3825606697) (lf 123156980039726) (lf 3825606697) (lf 3825606697)) (node (lf 106115557105825) (lf 9150593983432754987092) (lf 106115557105825) (lf 106115557105825)) (node (lf 1135039063399416036) (lf 8781650052977196253192) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12147990681) (lf 15301959780) (lf 12147990681) (lf 12147990681)) (node (lf 4228243471) (lf 8855211858086892765208) (lf 4228243471) (lf 4228243471)) (node (lf 14832804051) (lf 806232303759261710) (lf 14832804051) (lf 14832804051)) (node (lf 16712114405) (lf 8191147086930162090010) (lf 16712114405) (lf 16712114405))) (node (node (lf 6241394717) (lf 1080971124227833896) (lf 6241394717) (lf 6241394717)) (node (lf 9002857885867424759972) (lf 9371909845535072895004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1135028616763703452) (lf 1062937480237834272) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17114587327) (lf 8781650068370359042084) (lf 17114587327) (lf 17114587327))) (node (node (lf 123705863954585) (lf 105563317338136) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570810925) (lf 9150368781461153497132) (lf 68723570810925) (lf 68723570810925)) (node (lf 1099008066820260004) (lf 1071977664975962163) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490079))) (node (node (node (lf 1188972292462395396) (lf 3342701) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3959808045) (lf 117660629778496) (lf 3959808045) (lf 3959808045)) (node (lf 125908377215173) (lf 8855473108646722584676) (lf 125908377215173) (lf 125908377215173)) (node (lf 140203773452463) (lf 8191075022739054264334) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671562903) (lf 963877532842246168) (lf 10671562903) (lf 10671562903)) (node (lf 1071961176664227982) (lf 7895918118056491204636) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510272597) (lf 990869991333789710) (lf 6510272597) (lf 6510272597)) (node (lf 2023655) (lf 8781650062872800903194) (lf 2023655) (lf 2023655))) (node (node (lf 18144022454287) (lf 1026927929504596020) (lf 18144022454287) (lf 18144022454287)) (node (lf 2023591) (lf 9150539910550412492830) (lf 2023591) (lf 2023591)) (node (lf 140202833862871) (lf 990890335318802468) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980517089) (lf 8781713125362212110384) (lf 16980517089) (lf 16980517089))) (node (node (lf 11208532131) (lf 126454307012636) (lf 11208532131) (lf 11208532131)) (node (lf 106115557073053) (lf 9371954890327439704108) (lf 106115557073053) (lf 106115557073053)) (node (lf 7584145449) (lf 7231763262812585050120) (lf 7584145449) (lf 7584145449)) (lf 3178801)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 95119098552453) (lf 105564391079976) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 9298023803242437673012) (lf 12953575599) (lf 12953575599)) (node (lf 15906726115) (lf 8707583853505326350344) (lf 15906726115) (lf 15906726115))) (node (node (lf 17985536004) (lf 3383707) (lf 17985536004) (lf 17985536004)) (node (lf 59926672416805) (lf 125359358771296) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925259) (lf 693629117391912968) (lf 1925259) (lf 1925259)) (node (lf 1974449) (lf 8781496933888400261134) (lf 1974449) (lf 1974449))) (node (node (lf 828750302635278472) (lf 1035913685531148316) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751766697) (lf 8264916049926136627228) (lf 106114751766697) (lf 106114751766697)) (node (lf 16846135515) (lf 1112492472388780058) (lf 16846135515) (lf 16846135515)) (node (lf 68727732019293) (lf 8117450185926272122912) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122606218076303) (lf 1008923973604081750) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341787) (lf 1080973873006903336) (lf 4228341787) (lf 4228341787)) (node (lf 15101321377) (lf 1112511165563125808) (lf 15101321377) (lf 15101321377)) (node (lf 3383707) (lf 8781713150650979549278) (lf 3383707) (lf 3383707)))) (node (node (node (lf 73733) (lf 3162443) (lf 73733) (lf 73733)) (node (lf 15503532199) (lf 116559775957036) (lf 15503532199) (lf 15503532199)) (node (lf 11806208975238779502624) (lf 1035953272043389028) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 13429788193594314407980) (lf 8117414143935113560072) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10109185075051814371347) (lf 12483387450) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1062952877965025444) (lf 8486204919017992585240) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14430150867) (lf 1112510063367127048) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 8191075029336124031002) (lf 1859795) (lf 1859795))) (node (node (lf 8043492070650799079562) (lf 1134993976845107230) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1532083) (lf 8855274910680699322396) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441861148) (lf 846775146974248992) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980353213) (lf 7231970443788607258660) (lf 16980353213) (lf 16980353213))) (node (node (lf 53330676293661) (lf 1080990367493259366) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064504349) (lf 8486529186987256873000) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693605) (lf 1112510067393658948) (lf 7315693605) (lf 7315693605)) (lf 3293455))) (node (node (node (lf 73735) (lf 3244383) (lf 73735) (lf 73735)) (node (lf 92919941079177) (lf 138550143057966) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953526449) (lf 9298276022413756923988) (lf 12953526449) (lf 12953526449)) (node (lf 1135039063399366828) (lf 6493947546356924235790) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 14295670937) (lf 16107266160) (lf 14295670937) (lf 14295670937)) (node (lf 97318524477583) (lf 1117002668952191000) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443482325) (lf 806234502782550030) (lf 16443482325) (lf 16443482325)) (node (lf 16980549845) (lf 8117414153830718210074) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805813403) (lf 878300894926897196) (lf 10805813403) (lf 10805813403)) (node (lf 1515699) (lf 8855464061865049227292) (lf 1515699) (lf 1515699)) (node (lf 53332690034719) (lf 1071955128343183392) (lf 53332690034719) (lf 53332690034719)) (node (lf 17114833137) (lf 8191201142220318539824) (lf 17114833137) (lf 17114833137))) (node (node (lf 123708011454621) (lf 126454038577176) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714830349899919622172) (lf 7084387488397454164012) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1099008066820014244) (lf 1112518865231642718) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3277089))) (node (node (node (lf 92919001325703) (lf 3285391) (lf 92919001325703) (lf 92919001325703)) (node (lf 1342130966160048162) (lf 15302459492) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1026930679425286276) (lf 9298240003512342544486) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1144046262788341934) (lf 6936714440123032567822) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14429642899) (lf 1080971123154092056) (lf 14429642899) (lf 14429642899)) (node (lf 35737416622121) (lf 6420223628153316507676) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510272537) (lf 1062947927880466446) (lf 6510272537) (lf 6510272537)) (node (lf 991289) (lf 7231862355198526914592) (lf 991289) (lf 991289))) (node (node (lf 34636696870927) (lf 1116994971498381370) (lf 34636696870927) (lf 34636696870927)) (node (lf 4362543129) (lf 8412490009113151242280) (lf 4362543129) (lf 4362543129)) (node (lf 1144037465621479638) (lf 1062947929356861476) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16712081601) (lf 8781532987974186729532) (lf 16712081601) (lf 16712081601))) (node (node (lf 1351717) (lf 92369580261406) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697964) (lf 9150666019036560490540) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8120999977) (lf 8781289765007005958152) (lf 8120999977) (lf 8120999977)) (lf 3391797)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 123156577386536) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325087) (lf 8486457139288823463994) (lf 12819325087) (lf 12819325087)) (node (lf 1126030764565946594) (lf 7231862342004387381256) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1215997190170861574) (lf 10201686040) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4094009381) (lf 139653010145376) (lf 4094009381) (lf 4094009381)) (node (lf 647183) (lf 720650715156185096) (lf 647183) (lf 647183)) (node (lf 2023669) (lf 8781532962685419290638) (lf 2023669) (lf 2023669))) (node (node (lf 10404224882845128286226) (lf 756691608145297438) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 864788446912544936) (lf 9297933718055750565916) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14967070875) (lf 1112510064575086618) (lf 14967070875) (lf 14967070875)) (node (lf 14020088513050675347516) (lf 8191345248612301635616) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7010483411371519295630) (lf 1117010364661170262) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 138001394393243) (lf 7896161319033439420456) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843361) (lf 1071955129416925232) (lf 1843361) (lf 1843361)) (lf 3260681))) (node (node (node (lf 565253) (lf 3293515) (lf 565253) (lf 565253)) (node (lf 15503581351) (lf 126455380754476) (lf 15503581351) (lf 15503581351)) (node (lf 106115691421857) (lf 1117019164847833190) (lf 106115691421857) (lf 106115691421857)) (node (lf 139104396091627) (lf 8117450172732132589576) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403111059) (lf 1638539) (lf 10403111059) (lf 10403111059)) (node (lf 3288719375) (lf 7822176175558769311768) (lf 3288719375) (lf 3288719375)) (node (lf 14698569875) (lf 1112518859460280328) (lf 14698569875) (lf 14698569875)) (node (lf 8389599349) (lf 7231862351899992031258) (lf 8389599349) (lf 8389599349))) (node (node (lf 1286173) (lf 783718703467708456) (lf 1286173) (lf 1286173)) (node (lf 93091568025198314593337380) (lf 1080973872201596956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103322218715) (lf 882803943993278496) (lf 139103322218715) (lf 139103322218715)) (node (lf 9335178535360133824700) (lf 8117450188125295378468) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 87046201075363972919820312) (lf 1135043458626453624) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 68723570860061) (lf 9150620980841263448104) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307497681093) (lf 1112518863486812228) (lf 130307497681093) (lf 130307497681093)) (lf 3195163))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (node (lf 101716168319113) (lf 131953475846196) (lf 101716168319113) (lf 101716168319113)) (node (lf 1614019) (lf 9150593984532266614870) (lf 1614019) (lf 1614019)) (node (lf 69826572574767) (lf 8191048001141289992206) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954848893111255172) (lf 16912572540) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 131403519221903) (lf 8265105198911463276568) (lf 131403519221903) (lf 131403519221903)) (node (lf 6376054867) (lf 792711607729127438) (lf 6376054867) (lf 6376054867)) (node (lf 16443416757) (lf 8117450182627737239578) (lf 16443416757) (lf 16443416757))) (node (node (lf 14832345243) (lf 954870334929666092) (lf 14832345243) (lf 14832345243)) (node (lf 2023609) (lf 9150666010240467468316) (lf 2023609) (lf 2023609)) (node (lf 69825498701855) (lf 806241101328810020) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114800353) (lf 8191237171017337569328) (lf 17114800353) (lf 17114800353))) (node (node (lf 8265006124671624773784) (lf 94568469331996) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557187757) (lf 9298023798844391161900) (lf 106115557187757) (lf 106115557187757)) (node (lf 135255904018658) (lf 1071986461069115443) (lf 135255904018658) (lf 135255904018658)) (lf 3326245))) (node (node (node (lf 110511187370117) (lf 3391859) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 17047289982) (lf 1417261) (lf 1417261)) (node (lf 179227241070598) (lf 135799215906830) (lf 179227241070598) (lf 179227241070598)) (node (lf 7584210993) (lf 8707601871202370748430) (lf 7584210993) (lf 7584210993))) (node (node (lf 7895918115861830975622) (lf 711654512359882780) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62125695672361) (lf 7822176177757792567324) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120868889) (lf 1112519959374577678) (lf 8120868889) (lf 8120868889)) (node (lf 8523833403) (lf 8781388857392947822624) (lf 8523833403) (lf 8523833403))) (node (node (lf 86441664369572614550765582) (lf 1135012668542779456) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12416622761) (lf 8412499016312405999656) (lf 12416622761) (lf 12416622761)) (node (lf 1144036915530088606) (lf 1112519960850972708) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 1144052860462170304) (lf 8707863105269526151228) (lf 1144052860462170304) (lf 1144052860462170304))) (node (node (lf 55528894341157) (lf 13423067166) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808193998979228) (lf 900825490267832366) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1621361843396968488) (lf 6936669400828223897608) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3408183))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 155653) (lf 155653)) (node (lf 95119098552483) (lf 136350046027806) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523358271) (lf 1135017068938100782) (lf 8523358271) (lf 8523358271)) (node (lf 7315742819) (lf 8781343808202534502408) (lf 7315742819) (lf 7315742819))) (node (node (lf 900812293645844612) (lf 3187075) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4094009381) (lf 138552693194836) (lf 4094009381) (lf 4094009381)) (node (lf 876623) (lf 135805524607027) (lf 876623) (lf 876623)) (node (lf 132507192107185) (lf 8191147080333092323342) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805780631) (lf 109961632899100) (lf 10805780631) (lf 10805780631)) (node (lf 11216124835161333678124) (lf 9297915703657241051164) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1794139) (lf 738675004706947098) (lf 1794139) (lf 1794139)) (node (lf 17114816747) (lf 8707655924293503942688) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357582479) (lf 136352865214584) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711688377) (lf 900822191330246696) (lf 16711688377) (lf 16711688377)) (node (lf 6510321697) (lf 1112496871911751728) (lf 6510321697) (lf 6510321697)) (node (lf 3162371) (lf 8781641078763290329156) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 8412526037914533249156) (lf 138549740404776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 1117009269243183188) (lf 1581121) (lf 1581121)) (node (lf 68726792478765) (lf 6936768480020026228744) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96217938911367) (lf 11275427880) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304812916909) (lf 136354877866086) (lf 130304812916909) (lf 130304812916909)) (node (lf 16107962568) (lf 792708309194244104) (lf 16107962568) (lf 16107962568)) (node (lf 2056439) (lf 8781650056275731136526) (lf 2056439) (lf 2056439))) (node (node (lf 87421711769747) (lf 864777999202385950) (lf 87421711769747) (lf 87421711769747)) (node (lf 1080969475564863656) (lf 6862999529118679597084) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 68725718605853) (lf 1112519960179884058) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 8781713116566119088160) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8191210140077751713934) (lf 1117015862219309152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126004372998078618) (lf 9298113868637915480104) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15772475619) (lf 1112510066856788028) (lf 15772475619) (lf 15772475619)) (lf 3260685))) (node (node (node (lf 1351813) (lf 3178845) (lf 1351813) (lf 1351813)) (node (lf 3288670245) (lf 102266258800686) (lf 3288670245) (lf 3288670245)) (node (lf 106115557171377) (lf 8265105231896812109908) (lf 106115557171377) (lf 106115557171377)) (node (lf 132507057823917) (lf 8707854069482969071624) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12147990675) (lf 14362894422) (lf 12147990675) (lf 12147990675)) (node (lf 61026184060943) (lf 9150341748868272947224) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241820741) (lf 693632411363393550) (lf 6241820741) (lf 6241820741)) (node (lf 7852564565) (lf 6936768489915630878746) (lf 7852564565) (lf 7852564565))) (node (node (lf 6241361947) (lf 1008913530189774888) (lf 6241361947) (lf 6241361947)) (node (lf 134702859460773) (lf 8486457122796149047324) (lf 134702859460773) (lf 134702859460773)) (node (lf 1135030266232520916) (lf 1112510064977739808) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17114816751) (lf 8707854084876131860516) (lf 17114816751) (lf 17114816751))) (node (node (lf 106113677910173) (lf 92369177608216) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311917) (lf 7895990184446622285868) (lf 68723839311917) (lf 68723839311917)) (node (lf 130307497435301) (lf 1112511168515915868) (lf 130307497435301) (lf 130307497435301)) (lf 3522845))) (node (node (node (lf 747680011046158471) (lf 3244397) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 828755251310133384) (lf 138550948364346) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 178126521409540) (lf 8855473106447699329120) (lf 178126521409540) (lf 178126521409540)) (node (lf 132507192090799) (lf 6936696425724523053070) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 864774700667502616) (lf 1237015) (lf 1237015)) (node (lf 1071953480082833550) (lf 9150620972045170425880) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1108007568553951382) (lf 1112496869630050318) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974935) (lf 8707854079378573721626) (lf 974935) (lf 974935))) (node (node (lf 14832607389) (lf 1035923581135798318) (lf 14832607389) (lf 14832607389)) (node (lf 1564823) (lf 8264916051025648255006) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664121374) (lf 882803944261713956) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980582641) (lf 8781641067768174051376) (lf 16980582641) (lf 16980582641))) (node (node (lf 303139) (lf 117658213859356) (lf 303139) (lf 303139)) (node (lf 106115557138605) (lf 8265105209906579554348) (lf 106115557138605) (lf 106115557138605)) (node (lf 8121016421) (lf 6051171642093026263048) (lf 8121016421) (lf 8121016421)) (lf 3309867)))) (node (node (node (node (lf 286739) (lf 3309885) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 95668786282536) (lf 125905692565667) (lf 125905692565667)) (node (lf 8523341871) (lf 9372080992216517935150) (lf 8523341871) (lf 8523341871)) (node (lf 876643) (lf 7231844327605877866504) (lf 876643) (lf 876643))) (node (node (lf 1171595) (lf 3416479) (lf 1171595) (lf 1171595)) (node (lf 7315365933) (lf 131955757547606) (lf 7315365933) (lf 7315365933)) (node (lf 1925315) (lf 1112467182413004808) (lf 1925315) (lf 1925315)) (node (lf 1974509) (lf 8117414147233648443406) (lf 1974509) (lf 1974509))) (node (node (lf 12416458905) (lf 963856091493089308) (lf 12416458905) (lf 12416458905)) (node (lf 106114751783081) (lf 7084324429206577840156) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376087579) (lf 806241100657721370) (lf 6376087579) (lf 6376087579)) (node (lf 16846119099) (lf 8191201133424225517600) (lf 16846119099) (lf 16846119099))) (node (node (lf 87421577519247) (lf 1117009265149542484) (lf 87421577519247) (lf 87421577519247)) (node (lf 9150449853405299277976) (lf 1008916278968844328) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025212065) (lf 1112510066051481648) (lf 123710025212065) (lf 123710025212065)) (node (lf 3318163) (lf 8707863122861712195676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 3260743) (lf 1597603) (lf 1597603)) (node (lf 11342766243) (lf 102266124582956) (lf 11342766243) (lf 11342766243)) (node (lf 35737953509409) (lf 1117010368754810966) (lf 35737953509409) (lf 35737953509409)) (node (lf 68726792429613) (lf 8707655911099364409352) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 95668115988618) (lf 11678081070) (lf 95668115988618) (lf 95668115988618)) (node (lf 129754184655012) (lf 139654083887216) (lf 129754184655012) (lf 129754184655012)) (node (lf 16107962568) (lf 882803942382665736) (lf 16107962568) (lf 16107962568)) (node (lf 2056419) (lf 6936696432321592819738) (lf 2056419) (lf 2056419))) (node (node (lf 120407194820755) (lf 1026907585788018718) (lf 120407194820755) (lf 120407194820755)) (node (lf 417827) (lf 7822257242551085383708) (lf 417827) (lf 417827)) (node (lf 68725718556701) (lf 792721503333777440) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549821) (lf 8191147092427720228900) (lf 16980549821) (lf 16980549821))) (node (node (lf 53328528793625) (lf 1080989267981631588) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026781) (lf 9150548923247225389096) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693667) (lf 1112518862949941308) (lf 7315693667) (lf 7315693667)) (lf 3211535))) (node (node (node (lf 1006706695) (lf 3342685) (lf 1006706695) (lf 1006706695)) (node (lf 3288670217) (lf 126455514972206) (lf 3288670217) (lf 3288670217)) (node (lf 12953559217) (lf 8855473099850629562452) (lf 12953559217) (lf 12953559217)) (node (lf 1080994218402152620) (lf 8781713103371979554824) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14295474329) (lf 15302418532) (lf 14295474329) (lf 14295474329)) (node (lf 7449600047) (lf 9297933715856727310360) (lf 7449600047) (lf 7449600047)) (node (lf 14295916741) (lf 720654013691068430) (lf 14295916741) (lf 14295916741)) (node (lf 16712114389) (lf 8707655920994969059354) (lf 16712114389) (lf 16712114389))) (node (node (lf 51131384602653) (lf 1116985075893731368) (lf 51131384602653) (lf 51131384602653)) (node (lf 516147) (lf 8412724189696705167388) (lf 516147) (lf 516147)) (node (lf 1135030266232471708) (lf 1062947929088426016) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 140204578824415) (lf 8781713118765142343716) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 123708011454623) (lf 13423018008) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570810909) (lf 6862999537914772619308) (lf 68723570810909) (lf 68723570810909)) (node (lf 1062975421309026468) (lf 1071977669606621276) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3178785))) (node (node (node (lf 9740061028098481635332) (lf 3162479) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7181033517) (lf 131954281152576) (lf 7181033517) (lf 7181033517)) (node (lf 117111478853765) (lf 9150621013826612281444) (lf 117111478853765) (lf 117111478853765)) (node (lf 1144046262788374758) (lf 8707583856803861233678) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10268893319) (lf 1008889888743620632) (lf 10268893319) (lf 10268893319)) (node (lf 1450033) (lf 8264852999531353325596) (lf 1450033) (lf 1450033)) (node (lf 8120885333) (lf 1112510063769780238) (lf 8120885333) (lf 8120885333)) (node (lf 2023639) (lf 8781713113267584204826) (lf 2023639) (lf 2023639))) (node (node (lf 52229017165851) (lf 864793392365174842) (lf 52229017165851) (lf 52229017165851)) (node (lf 2023575) (lf 900814494748737576) (lf 2023575) (lf 2023575)) (node (lf 123710025162911) (lf 1112510065246175268) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980517057) (lf 8117450201319434911804) (lf 16980517057) (lf 16980517057))) (node (node (lf 15235063971) (lf 131951865233436) (lf 15235063971) (lf 15235063971)) (node (lf 103915996946589) (lf 8486529189186280128556) (lf 103915996946589) (lf 103915996946589)) (node (lf 8121016361) (lf 8117206978352254140424) (lf 8121016361) (lf 8121016361)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 13423149096) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575583) (lf 9298023806540972556346) (lf 12953575583) (lf 12953575583)) (node (lf 16846266603) (lf 8781370829800298774536) (lf 16846266603) (lf 16846266603))) (node (node (lf 17985536028) (lf 3408255) (lf 17985536028) (lf 17985536028)) (node (lf 4094042157) (lf 126458870415456) (lf 4094042157) (lf 4094042157)) (node (lf 128657491771530) (lf 1112473779482869768) (lf 128657491771530) (lf 128657491771530)) (node (lf 958515) (lf 8117450176030667472910) (lf 958515) (lf 958515))) (node (node (lf 1269787) (lf 1080971123422527516) (lf 1269787) (lf 1269787)) (node (lf 132503030833321) (lf 8486276978811053899804) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832853147) (lf 1112496870435356698) (lf 14832853147) (lf 14832853147)) (node (lf 68727329366109) (lf 8191237162221244547104) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122608365592731) (lf 1008923977362178134) (lf 122608365592731) (lf 122608365592731)) (node (lf 8254873627) (lf 1117002670025932840) (lf 8254873627) (lf 8254873627)) (node (lf 1843421) (lf 1062947930162167856) (lf 1843421) (lf 1843421)) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3195211) (lf 2483101701) (lf 2483101701)) (node (lf 11745419427) (lf 117659287601196) (lf 11745419427) (lf 11745419427)) (node (lf 11806208975238511067168) (lf 1080989268317175908) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 13429788191944845590572) (lf 8191201120230085984264) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1237139) (lf 13087752250) (lf 1237139) (lf 1237139)) (node (lf 1433647) (lf 8855139800492854706200) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 999897532694511624) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 8707583863400931000346) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539944263818) (lf 1144001176099864606) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1466531) (lf 9150422815860589019164) (lf 1466531) (lf 1466531)) (node (lf 12839492372788973043740) (lf 846764698862321696) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664527069) (lf 8117414159328276348964) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 53330676293657) (lf 1117019164512288870) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860085) (lf 8855464068462118993960) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564549) (lf 999906881429028932) (lf 7852564549) (lf 7852564549)) (lf 3326223))) (node (node (node (lf 122887) (lf 3277151) (lf 122887) (lf 122887)) (node (lf 97318121824393) (lf 102266661453876) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953526433) (lf 9372062998708729348180) (lf 12953526433) (lf 12953526433)) (node (lf 1957999) (lf 6936669404126758780942) (lf 1957999) (lf 1957999))) (node (node (lf 12147990661) (lf 16107724912) (lf 12147990661) (lf 12147990661)) (node (lf 131403519221927) (lf 7896161310237346398232) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443416773) (lf 738668412200583182) (lf 16443416773) (lf 16443416773)) (node (lf 16980549813) (lf 8191201130125690634266) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914654638235) (lf 878304193461829676) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564857) (lf 8855473069064303984668) (lf 1564857) (lf 1564857)) (node (lf 69825498701911) (lf 1071944680231256096) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114833121) (lf 8707709976285125509168) (lf 17114833121) (lf 17114833121))) (node (node (lf 123708011454617) (lf 131951596797976) (lf 123708011454617) (lf 123708011454617)) (node (lf 95509714816837451367415836) (lf 9150422824656682041388) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892455) (lf 1071978764487606323) (lf 1892455) (lf 1892455)) (lf 3195173))) (node (node (node (lf 110511187370119) (lf 3309935) (lf 110511187370119) (lf 110511187370119)) (node (lf 1342130966965370924) (lf 15436677222) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1026937276495052932) (lf 9298276032309361573990) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1974385) (lf 7231862345302922264590) (lf 1974385) (lf 1974385))) (node (node (lf 10671546503) (lf 1116976279800709144) (lf 10671546503) (lf 10671546503)) (node (lf 62125695688745) (lf 6862945485923151052828) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120885273) (lf 1112518859862933518) (lf 8120885273) (lf 8120885273)) (node (lf 136905708437688) (lf 8117306070738196004896) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 52228882915343) (lf 1135009370007896122) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120705081) (lf 8486276985408123666472) (lf 8120705081) (lf 8120705081)) (node (lf 1008928926708973726) (lf 1112518861339328548) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 16711950529) (lf 8191345264005464424508) (lf 16711950529) (lf 16711950529))) (node (node (lf 29140078370853) (lf 94568603549726) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401697948) (lf 9298276000423524368428) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8121098281) (lf 5903651732698609958920) (lf 8121098281) (lf 8121098281)) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 125906229436549) (lf 125355600674856) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325179) (lf 9150539925943575281722) (lf 17114325179) (lf 17114325179)) (node (lf 1941613) (lf 8117306057544056471560) (lf 1941613) (lf 1941613))) (node (node (lf 1216014782356905990) (lf 13087473688) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7315234853) (lf 126459138850916) (lf 7315234853) (lf 7315234853)) (node (lf 7449862223) (lf 1112477078017802248) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 8191345238716696985614) (lf 2056437) (lf 2056437))) (node (node (lf 10404368998033204142098) (lf 774706006654812190) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8855301943827497320616) (lf 9371720694350722990108) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14698569883) (lf 999897533902471194) (lf 14698569883) (lf 14698569883)) (node (lf 14020088513050675216444) (lf 8707854082677108604960) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8191075032088930599054) (lf 1117010368419266646) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 855787295844221082) (lf 8265096200508301541416) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7181492323) (lf 1112519961656279088) (lf 7181492323) (lf 7181492323)) (lf 3326217))) (node (node (node (lf 4630814725) (lf 3342667) (lf 4630814725) (lf 4630814725)) (node (lf 15503515783) (lf 131952938975276) (lf 15503515783) (lf 15503515783)) (node (lf 12953575613) (lf 1117024662405972080) (lf 12953575613) (lf 12953575613)) (node (lf 132507057873069) (lf 8191237149027105013768) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161240211) (lf 1638595) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 7895963151853741735960) (lf 7449485359) (lf 7449485359)) (node (lf 8043744303020015894674) (lf 1071931485487259656) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131093) (lf 8117306067439661121562) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214830107) (lf 878300894658461736) (lf 2214830107) (lf 2214830107)) (node (lf 11363716799950966136882) (lf 1117002669220626460) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 139103053766869) (lf 882793495881351200) (lf 139103053766869) (lf 139103053766869)) (node (lf 2089087) (lf 8191237164420267802660) (lf 2089087) (lf 2089087))) (node (node (lf 10625756967207516225564) (lf 1144052853146370172) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738221977645) (lf 9298194933431208296488) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307497681061) (lf 1071964470836232243) (lf 130307497681061) (lf 130307497681061)) (lf 3244315))) (node (node (node (lf 10134560903) (lf 3539297) (lf 10134560903) (lf 10134560903)) (node (lf 101716705222793) (lf 105565599039546) (lf 101716705222793) (lf 101716705222793)) (node (lf 1728707) (lf 8855473100950141190230) (lf 1728707) (lf 1728707)) (node (lf 69826438291503) (lf 8707556835206096961550) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087519273106) (lf 16913031292) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 131403384938639) (lf 8486466127796380549144) (lf 131403384938639) (lf 131403384938639)) (node (lf 712787) (lf 846754799298174990) (lf 712787) (lf 712787)) (node (lf 2023543) (lf 8191237158922709663770) (lf 2023543) (lf 2023543))) (node (node (lf 121508719730843) (lf 1026927928967725100) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564851) (lf 9298275991627431346204) (lf 1564851) (lf 1564851)) (node (lf 69825364418591) (lf 1112485875990003748) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114800321) (lf 8707746005082144538672) (lf 17114800321) (lf 17114800321))) (node (node (lf 1008911880453079196) (lf 95667980976156) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 103916399665325) (lf 963880282963492908) (lf 103916399665325) (lf 103916399665325)) (node (lf 1108016365720846502) (lf 1071986465699643500) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3162411))) (node (node (node (lf 110512261111941) (lf 3424627) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288703013) (lf 123159530176596) (lf 3288703013) (lf 3288703013)) (node (lf 1468229559387799558) (lf 135800021213210) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 7584194609) (lf 8781388847497343172622) (lf 7584194609) (lf 7584194609))) (node (node (lf 1253401) (lf 756690508633669660) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 8412471988117571960860) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120967193) (lf 720660606197432346) (lf 8120967193) (lf 8120967193)) (node (lf 17114833147) (lf 6936768493214165762080) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357615255) (lf 116561655914580) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416622745) (lf 8486285992607378423848) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 846773490995847216) (lf 1843297) (lf 1843297)) (node (lf 1144052860462039232) (lf 8781650081564498575420) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 88253503491431971867082756) (lf 116558836432926) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 1008916279371497518) (lf 1564735) (lf 1564735)) (node (lf 1621361844068073512) (lf 7231817306008113594376) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3424567))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 286725) (lf 286725)) (node (lf 99517145063587) (lf 138549069316126) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228341807) (lf 1144024268192858158) (lf 4228341807) (lf 4228341807)) (node (lf 8255283307) (lf 6051252706886319079432) (lf 8255283307) (lf 8255283307))) (node (node (lf 7379454317793297612932) (lf 3219847) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 368677) (lf 139652204838996) (lf 368677) (lf 368677)) (node (lf 876635) (lf 135805658841139) (lf 876635) (lf 876635)) (node (lf 1974511) (lf 8707655914397899292686) (lf 1974511) (lf 1974511))) (node (node (lf 10268893321) (lf 109964250284060) (lf 10268893321) (lf 10268893321)) (node (lf 11216124835161333661736) (lf 9371702679952213475356) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6376104027) (lf 806234503587856410) (lf 6376104027) (lf 6376104027)) (node (lf 17114816731) (lf 8781442900588476366880) (lf 17114816731) (lf 17114816731))) (node (node (lf 105014166282383) (lf 963886881576763476) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416524441) (lf 7822257249148155150376) (lf 12416524441) (lf 12416524441)) (node (lf 1585320401457348640) (lf 990888681219186736) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195139) (lf 8707863109667572662340) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 139649252048936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356260913) (lf 1008923977697722454) (lf 35738356260913) (lf 35738356260913)) (node (lf 68727060930661) (lf 7231916385199915925512) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 783713206178758790) (lf 13087604776) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130304812884133) (lf 138553901154406) (lf 130304812884133) (lf 130304812884133)) (node (lf 1835208) (lf 1112485874110955528) (lf 1835208) (lf 1835208)) (node (lf 2023651) (lf 8781713106670514438158) (lf 2023651) (lf 2023651))) (node (node (lf 102815008792731) (lf 954849991749959710) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466419) (lf 7084360458003596869660) (lf 1466419) (lf 1466419)) (node (lf 68725987057749) (lf 806234503990509600) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067049149) (lf 6936768495413189017636) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1318945) (lf 1117015865977405536) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 9371900844932887904296) (lf 1548349) (lf 1548349)) (node (lf 15504007331) (lf 999902483382517820) (lf 15504007331) (lf 15504007331)) (lf 3293453))) (node (node (node (lf 1613957) (lf 3195229) (lf 1613957) (lf 1613957)) (node (lf 3825541157) (lf 105564793733166) (lf 3825541157) (lf 3825541157)) (node (lf 106115557171361) (lf 8486466160781729382484) (lf 106115557171361) (lf 106115557171361)) (node (lf 139104396091565) (lf 8781641045777941495816) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295670931) (lf 15033524320) (lf 14295670931) (lf 14295670931)) (node (lf 3154436111) (lf 6420241640352802766872) (lf 3154436111) (lf 3154436111)) (node (lf 7852499029) (lf 693632415926796302) (lf 7852499029) (lf 7852499029)) (node (lf 7852564533) (lf 7231916395095520575514) (lf 7852564533) (lf 7852564533))) (node (node (lf 51131384569883) (lf 1026927928699289640) (lf 51131384569883) (lf 51131384569883)) (node (lf 16443220149) (lf 9150539909450900865052) (lf 16443220149) (lf 16443220149)) (node (lf 1008927827197329564) (lf 999897534305124384) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17114718431) (lf 8781641061171104284708) (lf 17114718431) (lf 17114718431))) (node (node (lf 123705863954589) (lf 94568200896536) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311901) (lf 8486285994806401679404) (lf 68723839311901) (lf 68723839311901)) (node (lf 134705543946405) (lf 1062970470351863900) (lf 134705543946405) (lf 134705543946405)) (lf 3408159))) (node (node (node (lf 1122313) (lf 3260781) (lf 1122313) (lf 1122313)) (node (lf 828759099802173576) (lf 139650460008506) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 178127595151364) (lf 9150666047623862812768) (lf 178127595151364) (lf 178127595151364)) (node (lf 132507192058031) (lf 7231844330904412749838) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2080579607) (lf 954870333587488792) (lf 2080579607) (lf 2080579607)) (node (lf 1071961176731410574) (lf 9150666008041444212760) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 135254360342678) (lf 990869989521514510) (lf 135254360342678) (lf 135254360342678)) (node (lf 2040055) (lf 8781641055673546145818) (lf 2040055) (lf 2040055))) (node (node (lf 990895282853224602) (lf 1035935128356700206) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2023615) (lf 9371720695450234617886) (lf 2023615) (lf 2023615)) (node (lf 140202833862875) (lf 1112496871106445348) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980582625) (lf 8707863098672456384560) (lf 16980582625) (lf 16980582625))) (node (node (lf 319523) (lf 123155772080156) (lf 319523) (lf 319523)) (node (lf 106115557138589) (lf 8855401020266358947884) (lf 106115557138589) (lf 106115557138589)) (node (lf 6913040425) (lf 6493893499862860808200) (lf 6913040425) (lf 6913040425)) (lf 3326251)))) (node (node (node (node (lf 1161947396767268868) (lf 3350935) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 125906229436579) (lf 98967321215016) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341855) (lf 7084387492795500675124) (lf 8523341855) (lf 8523341855)) (node (lf 1007723) (lf 8117288043145546956808) (lf 1007723) (lf 1007723))) (node (node (lf 1269899) (lf 3539325) (lf 1269899) (lf 1269899)) (node (lf 892973) (lf 136353804124246) (lf 892973) (lf 892973)) (node (lf 1925339) (lf 693629112828510216) (lf 1925339) (lf 1925339)) (node (lf 16175177905) (lf 8191201123528620867598) (lf 16175177905) (lf 16175177905))) (node (node (lf 12416393353) (lf 963877533110681628) (lf 12416393353) (lf 12416393353)) (node (lf 132503030849705) (lf 900814493943431196) (lf 132503030849705) (lf 132503030849705)) (node (lf 14967087323) (lf 1112485875318915098) (lf 14967087323) (lf 14967087323)) (node (lf 9372081034554964132026) (lf 8707709967489032486944) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606218076311) (lf 1135023663659057236) (lf 122606218076311) (lf 122606218076311)) (node (lf 1531963) (lf 1026930677478359080) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 999895880608145456) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 8781650099156684619868) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745435815) (lf 105564659515436) (lf 11745435815) (lf 11745435815)) (node (lf 11806208975238779568176) (lf 1035951073020133472) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13429788193594314408036) (lf 8781442887394336833544) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 783713206178758790) (lf 13087653934) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 129754989985965) (lf 138555109113976) (lf 129754989985965) (lf 129754989985965)) (node (lf 1728595) (lf 1112496869227397128) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 7231844337501482516506) (lf 2056403) (lf 2056403))) (node (node (lf 120409073901723) (lf 1080950781316562974) (lf 120409073901723) (lf 120409073901723)) (node (lf 417811) (lf 7896044218846057807900) (lf 417811) (lf 417811)) (node (lf 12839492374438441861204) (lf 1112485875721568288) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980484317) (lf 8707655926492527198244) (lf 16980484317) (lf 16980484317))) (node (node (lf 53330676293663) (lf 1117018065000661092) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311931) (lf 8855446054063609479208) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 1071960072789655603) (lf 7852630117) (lf 7852630117)) (lf 3244303))) (node (node (node (lf 1543577607) (lf 3162463) (lf 1543577607) (lf 1543577607)) (node (lf 3825541129) (lf 131953073193006) (lf 3825541129) (lf 3825541129)) (node (lf 12953559201) (lf 9150621005030519259220) (lf 12953559201) (lf 12953559201)) (node (lf 1135039063399415980) (lf 5903651735997144842254) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 12147957893) (lf 15436177510) (lf 12147957893) (lf 12147957893)) (node (lf 7449468943) (lf 963880281621315608) (lf 7449468943) (lf 7449468943)) (node (lf 134705007206597) (lf 1112477078420455438) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114357) (lf 8781442897289941483546) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241624093) (lf 1116999921246863400) (lf 6241624093) (lf 6241624093)) (node (lf 417815) (lf 8855446047466539712540) (lf 417815) (lf 417815)) (node (lf 1826911) (lf 1112518861070893088) (lf 1826911) (lf 1826911)) (node (lf 140203773386943) (lf 7231970450385677025328) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 106113677893785) (lf 116558433779736) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570745373) (lf 7084360466799689891884) (lf 68723570745373) (lf 68723570745373)) (node (lf 1099004218327990436) (lf 1071977665580089436) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3211553))) (node (node (node (lf 1188972293469052934) (lf 3211631) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 7181131821) (lf 136352327729216) (lf 7181131821) (lf 7181131821)) (node (lf 125907571875973) (lf 9150666049822886068324) (lf 125907571875973) (lf 125907571875973)) (node (lf 1080995317913796782) (lf 8781370833098833657870) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14429659287) (lf 1008913529116033048) (lf 14429659287) (lf 14429659287)) (node (lf 26941189365801) (lf 9371657643955939688476) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167513) (lf 999897533097164814) (lf 5839167513) (lf 5839167513)) (node (lf 2039929) (lf 6493992592248802672672) (lf 2039929) (lf 2039929))) (node (node (lf 52229017165839) (lf 954865384912748602) (lf 52229017165839) (lf 52229017165839)) (node (lf 9076653869361316282518) (lf 7822194198753371848744) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862815) (lf 999897534573559844) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980385985) (lf 8191237177614407335996) (lf 16980385985) (lf 16980385985))) (node (node (lf 15235080355) (lf 136349911810076) (lf 15235080355) (lf 15235080355)) (node (lf 139100905906333) (lf 9150611975841031946284) (lf 139100905906333) (lf 139100905906333)) (node (lf 8121098341) (lf 8190993954647226564616) (lf 8121098341) (lf 8121098341)) (lf 3309873)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 116559507521576) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114341567) (lf 954873084648259642) (lf 17114341567) (lf 17114341567)) (node (lf 16040943843) (lf 6493992579054663139336) (lf 16040943843) (lf 16040943843))) (node (node (lf 147337511141380) (lf 3441023) (lf 147337511141380) (lf 147337511141380)) (node (lf 59927477755949) (lf 131956428636256) (lf 59927477755949) (lf 59927477755949)) (node (lf 778319) (lf 720650710592782344) (lf 778319) (lf 778319)) (node (lf 1007667) (lf 8191237152325639897102) (lf 1007667) (lf 1007667))) (node (node (lf 32437673631771) (lf 1116978478823964700) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607917) (lf 8855211860285916020764) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070931) (lf 990876586591281178) (lf 14967070931) (lf 14967070931)) (node (lf 68726792364093) (lf 8707745996286051516448) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122606218043535) (lf 1035945575126450262) (lf 122606218043535) (lf 122606218043535)) (node (lf 94905178124558541550665754) (lf 1135017068535447592) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304993) (lf 1112518862144634928) (lf 15101304993) (lf 15101304993)) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3244363) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 123156845821996) (lf 15503515811) (lf 15503515811)) (node (lf 11806208974138999439392) (lf 1117018065336205412) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 13429788193594314358828) (lf 8707709954294892953608) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1269907) (lf 12886040640) (lf 1269907) (lf 1269907)) (node (lf 3288719399) (lf 9150287705672744402968) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 1112511162878771208) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 8781370839695903424538) (lf 1728691) (lf 1728691))) (node (node (lf 8043618171440365453450) (lf 774711504212951080) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1466515) (lf 8855301932278463594524) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441811996) (lf 1112492472791433248) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664527037) (lf 8191201135623248773156) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10625612834976808796184) (lf 1117024662070427760) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 33539064438813) (lf 9150611973642008690728) (lf 33539064438813) (lf 33539064438813)) (node (lf 6778560549) (lf 1112511166905303108) (lf 6778560549) (lf 6778560549)) (lf 3391763))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (node (lf 101716705222821) (lf 105565196386356) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953460897) (lf 8486511197877514797142) (lf 12953460897) (lf 12953460897)) (node (lf 69826572574827) (lf 7231817309306648477710) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14295670941) (lf 16644137080) (lf 14295670941) (lf 14295670941)) (node (lf 105015240155279) (lf 8265096191712208519192) (lf 105015240155279) (lf 105015240155279)) (node (lf 1098999269653364932) (lf 792711603165724686) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547861) (lf 8707709964190497603610) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506840682651) (lf 864785695783780396) (lf 121506840682651) (lf 121506840682651)) (node (lf 1515687) (lf 9150620974244193681436) (lf 1515687) (lf 1515687)) (node (lf 53332690001951) (lf 1112519960582537248) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114833089) (lf 8781496952580097933360) (lf 17114833089) (lf 17114833089))) (node (node (lf 864779649745649816) (lf 86871887822876) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 95509714830349899516968988) (lf 9297996777246626889772) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 909415) (lf 1071978769118249054) (lf 909415) (lf 909415)) (lf 3227941))) (node (node (node (lf 110512261111943) (lf 3342703) (lf 110512261111943) (lf 110512261111943)) (node (lf 1342130966965354530) (lf 16644636792) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 179227241136206) (lf 9298276037806919712880) (lf 179227241136206) (lf 179227241136206)) (node (lf 7584211053) (lf 8117306060842591354894) (lf 7584211053) (lf 7584211053))) (node (node (lf 14429708439) (lf 1116999920173121560) (lf 14429708439) (lf 14429708439)) (node (lf 62126769446959) (lf 7084306414808068325404) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120967253) (lf 1071934784022142990) (lf 8120967253) (lf 8120967253)) (node (lf 8523849851) (lf 8191093047033168429088) (lf 8523849851) (lf 8523849851))) (node (node (lf 86440483642843358226989070) (lf 963875882702389312) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8120639513) (lf 8855211866882985787432) (lf 8120639513) (lf 8120639513)) (node (lf 1144037465621479582) (lf 1071946878650048548) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 16175079617) (lf 8707854098070271393852) (lf 16175079617) (lf 16175079617))) (node (node (lf 55528357437477) (lf 95668115193886) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401632412) (lf 9372080991117006307372) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1621361844068073572) (lf 6051225685288554807304) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3522869)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 126455112319016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 9298194943326812946490) (lf 12819226783) (lf 12819226783)) (node (lf 62129722712165) (lf 8191093033839028895752) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1216014783430647814) (lf 10470121500) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 7315365933) (lf 131956697071716) (lf 7315365933) (lf 7315365933)) (node (lf 6375989263) (lf 806234502379896840) (lf 6375989263) (lf 6375989263)) (node (lf 2007267) (lf 8707854072781503954958) (lf 2007267) (lf 2007267))) (node (node (lf 10404369013426501156891) (lf 783713205909569566) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1080961229026328744) (lf 7084333436405832597532) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16846119067) (lf 1112511164086730778) (lf 16846119067) (lf 16846119067)) (node (lf 14020088509751603462204) (lf 8781641058972081029152) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 8191210140627843104918) (lf 1135024766928781398) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1126004373065261234) (lf 8486457129393218813992) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15504023779) (lf 1112496872717058108) (lf 15504023779) (lf 15504023779)) (lf 3178765))) (node (node (node (lf 1122437) (lf 3162451) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 136350985551916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691323553) (lf 1135039060915486832) (lf 106115691323553) (lf 106115691323553)) (node (lf 139104127639781) (lf 8707745983091911983112) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10537345171) (lf 14228217940) (lf 10537345171) (lf 10537345171)) (node (lf 26941189316623) (lf 8264898033328603856920) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 1071955126732570632) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 8191093043734633545754) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537319477275) (lf 109964250382376) (lf 33537319477275) (lf 33537319477275)) (node (lf 12685090997) (lf 1135017067730141212) (lf 12685090997) (lf 12685090997)) (node (lf 139103053766813) (lf 1112496870838009888) (lf 139103053766813) (lf 139103053766813)) (node (lf 14093884496544902529118) (lf 8707745998485074772004) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10625756967207516225560) (lf 1144052856904466556) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738221977629) (lf 9150666016837537234984) (lf 35738221977629) (lf 35738221977629)) (node (lf 125909316706469) (lf 1071964475467087940) (lf 125909316706469) (lf 125909316706469)) (lf 3277083))) (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (node (lf 6789194545579406164104) (lf 123157785346106) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1859779) (lf 9150621006130030886998) (lf 1859779) (lf 1859779)) (node (lf 110621361578709332567834702) (lf 8781343811501069385742) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 954862087250788484) (lf 17046790270) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 131404458745999) (lf 9150548914451132366872) (lf 131404458745999) (lf 131404458745999)) (node (lf 778327) (lf 882783596854009870) (lf 778327) (lf 778327)) (node (lf 991351) (lf 8707745992987516633114) (lf 991351) (lf 991351))) (node (node (lf 12684894365) (lf 1080958477897957420) (lf 12684894365) (lf 12684894365)) (node (lf 1466535) (lf 9372080982320913285148) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664186958) (lf 846766893926080548) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114734817) (lf 8781532981377116962864) (lf 17114734817) (lf 17114734817))) (node (node (lf 1008911880453079192) (lf 105563585773596) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139100906021045) (lf 1035937877001551916) (lf 139100906021045) (lf 139100906021045)) (node (lf 135255434215590) (lf 1112519965682810988) (lf 135255434215590) (lf 135255434215590)) (lf 3195179))) (node (node (node (lf 110512261243017) (lf 3539315) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094042157) (lf 125358553464916) (lf 4094042157) (lf 4094042157)) (node (lf 13490495625) (lf 135801497608240) (lf 13490495625) (lf 13490495625)) (node (lf 1657386792662171696) (lf 6936768483318561112078) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1677910025) (lf 878296495806578716) (lf 1677910025) (lf 1677910025)) (node (lf 62126769446953) (lf 8486258964412544385052) (lf 62126769446953) (lf 62126769446953)) (node (lf 1549304248956272724) (lf 806232304564568090) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980599019) (lf 7231916398394055458848) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521357615247) (lf 117661167542358) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622837) (lf 9297942731852075089960) (lf 16711622837) (lf 16711622837)) (node (lf 6510338141) (lf 846775148047990832) (lf 6510338141) (lf 6510338141)) (node (lf 1144052859925168320) (lf 8781713131959281877052) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 88255274378863047984037892) (lf 117658348077086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592315) (lf 1026930677881012270) (lf 4362592315) (lf 4362592315)) (node (lf 1621361844068057128) (lf 8117261021547782684680) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3506487))))) (node (node (node (node (node (lf 155655) (lf 3178813) (lf 155655) (lf 155655)) (node (lf 125905424130211) (lf 139648580960286) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228341791) (lf 9150539919346505515054) (lf 4228341791) (lf 4228341791)) (node (lf 893035) (lf 6493974564656153624584) (lf 893035) (lf 893035))) (node (node (lf 900812294652502150) (lf 3375485) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7315234853) (lf 123159664394326) (lf 7315234853) (lf 7315234853)) (node (lf 181426532859982) (lf 639585917299965960) (lf 181426532859982) (lf 181426532859982)) (node (lf 16175194289) (lf 8781442890692871716878) (lf 16175194289) (lf 16175194289))) (node (node (lf 88520954929289) (lf 954848892238331932) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318524526761) (lf 6641602571436743295004) (lf 97318524526761) (lf 97318524526761)) (node (lf 6241869907) (lf 1112479278249050138) (lf 6241869907) (lf 6241869907)) (node (lf 17114816699) (lf 7231970441589584003104) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606352326799) (lf 1008922877850550356) (lf 122606352326799) (lf 122606352326799)) (node (lf 16711622825) (lf 9297996775047603634216) (lf 16711622825) (lf 16711622825)) (node (lf 15101321437) (lf 990890336124108848) (lf 15101321437) (lf 15101321437)) (node (lf 3227907) (lf 8781650085962545086532) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 95669054717996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738222010417) (lf 1035945575461994582) (lf 35738222010417) (lf 35738222010417)) (node (lf 62129722662957) (lf 8117360100739585015816) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 86871016292486) (lf 11543863340) (lf 86871016292486) (lf 86871016292486)) (node (lf 103365905588388) (lf 136355548954736) (lf 103365905588388) (lf 103365905588388)) (node (lf 1966280) (lf 846775145363636232) (lf 1966280) (lf 1966280)) (node (lf 2023635) (lf 6051252716781923729434) (lf 2023635) (lf 2023635))) (node (node (lf 120407194837147) (lf 963857191004717086) (lf 120407194837147) (lf 120407194837147)) (node (lf 434227) (lf 7084387479601361141788) (lf 434227) (lf 434227)) (node (lf 53332555767837) (lf 792721498770374688) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549869) (lf 7231916400593078714404) (lf 16980549869) (lf 16980549869))) (node (node (lf 35736342749213) (lf 1135030260728823904) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222026805) (lf 8265105207707556298792) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772442787) (lf 1112511166368432188) (lf 15772442787) (lf 15772442787)) (lf 3326221))) (node (node (node (lf 13221798021) (lf 3244381) (lf 13221798021) (lf 13221798021)) (node (lf 2751766537) (lf 13423198254) (lf 2751766537) (lf 2751766537)) (node (lf 12953559225) (lf 9150548947436481200212) (lf 12953559225) (lf 12953559225)) (node (lf 139104127590573) (lf 8707863076682223829000) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10537345157) (lf 15033983072) (lf 10537345157) (lf 10537345157)) (node (lf 7449468967) (lf 8412490000317058220056) (lf 7449468967) (lf 7449468967)) (node (lf 121510330785989) (lf 720654009127665678) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980582645) (lf 8117360110635189665818) (lf 16980582645) (lf 16980582645))) (node (node (lf 4093911069) (lf 1080956278874701864) (lf 4093911069) (lf 4093911069)) (node (lf 16443154597) (lf 8265105201110486532124) (lf 16443154597) (lf 16443154597)) (node (lf 1135030266232520860) (lf 1112511164489383968) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17114718399) (lf 8707863092075386617892) (lf 17114718399) (lf 17114718399))) (node (node (lf 106113677910169) (lf 95667712540696) (lf 106113677910169) (lf 106113677910169)) (node (lf 33538661785629) (lf 8855220876281263800364) (lf 33538661785629) (lf 33538661785629)) (node (lf 1099008066820260036) (lf 1112518865097424988) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440927))) (node (node (node (lf 1188963496369373188) (lf 3309933) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 828759099802157192) (lf 116561118134336) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1459221260487139332) (lf 9372026976508780085344) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 140203907735727) (lf 8117288046444081840142) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268893331) (lf 963853892469833752) (lf 10268893331) (lf 10268893331)) (node (lf 8781505959783715618958) (lf 6862900449926877265948) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135254830145686) (lf 990890333842407438) (lf 135254830145686) (lf 135254830145686)) (node (lf 2089207) (lf 8707863086577828479002) (lf 2089207) (lf 2089207))) (node (node (lf 1302559) (lf 1080959577409585198) (lf 1302559) (lf 1302559)) (node (lf 1368215) (lf 1035937876062027806) (lf 1368215) (lf 1368215)) (node (lf 123710025195679) (lf 990882084149420068) (lf 123710025195679) (lf 123710025195679)) (node (lf 16980582593) (lf 8781650074967428808752) (lf 16980582593) (lf 16980582593))) (node (node (lf 811043) (lf 125354795368476) (lf 811043) (lf 811043)) (node (lf 139101174472885) (lf 9371909854331165917228) (lf 139101174472885) (lf 139101174472885)) (node (lf 8121098343) (lf 6936615357632695353352) (lf 8121098343) (lf 8121098343)) (lf 3440943)))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 102265856147496) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575611) (lf 9297996781644673400884) (lf 12953575611) (lf 12953575611)) (node (lf 16040960235) (lf 8191075019440519381000) (lf 16040960235) (lf 16040960235))) (node (node (lf 17985404932) (lf 3359103) (lf 17985404932) (lf 17985404932)) (node (lf 3288703013) (lf 139652339056726) (lf 3288703013) (lf 3288703013)) (node (lf 1794187) (lf 806229004821676040) (lf 1794187) (lf 1794187)) (node (lf 16175177905) (lf 8707709957593427836942) (lf 16175177905) (lf 16175177905))) (node (node (lf 101715631349897) (lf 1008892087766876188) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607919) (lf 7822194192156302082076) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832853203) (lf 846761396367941658) (lf 14832853203) (lf 14832853203)) (node (lf 2072701) (lf 8781496943784004911136) (lf 2072701) (lf 2072701))) (node (node (lf 105014032031887) (lf 1135023667417153620) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094124059) (lf 1035937876733116456) (lf 4094124059) (lf 4094124059)) (node (lf 15101321377) (lf 999897535378866224) (lf 15101321377) (lf 15101321377)) (node (lf 3547567) (lf 8781713149551467921500) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 11342766215) (lf 13423181868) (lf 11342766215) (lf 11342766215)) (node (lf 11806208975238779568160) (lf 1117015866312949856) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13429734148749317144620) (lf 7231970428395444469768) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1204243) (lf 12080734260) (lf 1204243) (lf 1204243)) (node (lf 129754989961380) (lf 6198808653873847435288) (lf 129754989961380) (lf 129754989961380)) (node (lf 12470404365078758055954) (lf 990890333439754248) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 2056371) (lf 8117288053041151606810) (lf 2056371) (lf 2056371))) (node (node (lf 6862900449933387776138) (lf 1116979578335592478) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1482931) (lf 8264979100320919928860) (lf 1482931) (lf 1482931)) (node (lf 12839366271999406669852) (lf 846764694902824992) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980484285) (lf 8781442902787499622436) (lf 16980484285) (lf 16980484285))) (node (node (lf 35736342732825) (lf 1135032463510175844) (lf 35736342732825) (lf 35736342732825)) (node (lf 33539064504365) (lf 9150593959243499175976) (lf 33539064504365) (lf 33539064504365)) (node (lf 7315693637) (lf 990899682174271556) (lf 7315693637) (lf 7315693637)) (lf 3260687))) (node (node (node (lf 2617319431) (lf 3211615) (lf 2617319431) (lf 2617319431)) (node (lf 97318121824421) (lf 136351119769646) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115288670369) (lf 9150666041026793046100) (lf 106115288670369) (lf 106115288670369)) (node (lf 1135037413930598572) (lf 6051225688587089690638) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14295441541) (lf 15436636262) (lf 14295441541) (lf 14295441541)) (node (lf 91277957943850287122137102) (lf 1008916277895102488) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832804037) (lf 738668407637180430) (lf 14832804037) (lf 14832804037)) (node (lf 16980549861) (lf 7231970438291049119770) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478164998020239958042) (lf 783720902490964012) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 93696104730989123072213014) (lf 9371954881531346681884) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701915) (lf 1071944679626792992) (lf 69825498701915) (lf 69825498701915)) (node (lf 9408965512754617893054) (lf 8117414165925346115632) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123705863938201) (lf 123155503644696) (lf 123705863938201) (lf 123705863938201)) (node (lf 95507501207548606221221916) (lf 9297969755648862617644) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9003074083391570215076) (lf 1112519964609069148) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244321))) (node (node (node (lf 1188972293469052932) (lf 3244399) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1342104577880981538) (lf 15034024032) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 954873085387358340) (lf 9150666050922397696102) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1144046262788374702) (lf 6493992582353198022670) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10671546515) (lf 1035935126880305176) (lf 10671546515) (lf 10671546515)) (node (lf 62125695688749) (lf 6346436651858344083484) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120967255) (lf 1112511163281424398) (lf 8120967255) (lf 8120967255)) (node (lf 991349) (lf 6936714450018637217824) (lf 991349) (lf 991349))) (node (node (lf 17044242358287) (lf 954870335869190202) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362543157) (lf 8264916056523206393896) (lf 4362543157) (lf 4362543157)) (node (lf 140202699579551) (lf 1112511164757819428) (lf 140202699579551) (lf 140202699579551)) (node (lf 16712081633) (lf 8707746011679214305340) (lf 16712081633) (lf 16712081633))) (node (node (lf 1017911383462019235) (lf 138548935098396) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 7084401006900703232156) (lf 8855473077860397006892) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7584129065) (lf 8707502788712033533960) (lf 7584129065) (lf 7584129065)) (lf 3375413)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 125905424130181) (lf 117659019165736) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819325103) (lf 1135017069743407162) (lf 12819325103) (lf 12819325103)) (node (lf 16846282987) (lf 6936714436824497684488) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 7315267629) (lf 138553498501216) (lf 7315267629) (lf 7315267629)) (node (lf 909391) (lf 806232303356608520) (lf 909391) (lf 909391)) (node (lf 111830139851395718072385586) (lf 8707745986390446866446) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738724379) (lf 1116999920441557020) (lf 50031738724379) (lf 50031738724379)) (node (lf 132504104607913) (lf 9150359765465805717532) (lf 132504104607913) (lf 132504104607913)) (node (lf 16846151899) (lf 990890334647713818) (lf 16846151899) (lf 16846151899)) (node (lf 14020088513050675347548) (lf 8781532972581023940640) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 122608365592719) (lf 1080981571400237142) (lf 122608365592719) (lf 122608365592719)) (node (lf 105016045559963) (lf 1144024267790204968) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101304993) (lf 1071953475719815216) (lf 15101304993) (lf 15101304993)) (lf 3227913))) (node (node (node (lf 303109) (lf 3260747) (lf 303109) (lf 303109)) (node (lf 11745419399) (lf 125355869110316) (lf 11745419399) (lf 11745419399)) (node (lf 106115691421873) (lf 1080990367828803686) (lf 106115691421873) (lf 106115691421873)) (node (lf 132507057873125) (lf 8781496930589865377800) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1728659) (lf 13087801408) (lf 1728659) (lf 1728659)) (node (lf 4228259887) (lf 6346436649659320827928) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 1062947927477813256) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 6493992588950267789338) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043618172539877081226) (lf 878296496611885096) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1482805) (lf 1035937875927810076) (lf 1482805) (lf 1482805)) (node (lf 123709890978005) (lf 882793492458659872) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104127525053) (lf 8707709969688055742500) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10625756950164884652056) (lf 1135039060579942512) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570860077) (lf 8855473075661373751336) (lf 68723570860077) (lf 68723570860077)) (node (lf 59930162274341) (lf 1062957276212330564) (lf 59930162274341) (lf 59930162274341)) (lf 3162395))) (node (node (node (lf 319495) (lf 3342687) (lf 319495) (lf 319495)) (node (lf 97318121808009) (lf 13423247412) (lf 97318121808009) (lf 97318121808009)) (node (lf 7121298999747529801888) (lf 8855446079352376918102) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69826572574823) (lf 8117261024846317568014) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 810733705035399300) (lf 16644595832) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 131404458762415) (lf 9150539907251877609496) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 806241099852414990) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 8781496940485470027802) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684861595) (lf 109962706640940) (lf 12684861595) (lf 12684861595)) (node (lf 1515671) (lf 9298194926834138529820) (lf 1515671) (lf 1515671)) (node (lf 69825498701903) (lf 792723697793630244) (lf 69825498701903) (lf 69825498701903)) (node (lf 17114800369) (lf 8117450194722365145136) (lf 17114800369) (lf 17114800369))) (node (node (lf 1008894837821505688) (lf 92369446043676) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557187765) (lf 7896071249239915102252) (lf 106115557187765) (lf 106115557187765)) (node (lf 843815) (lf 1112519964743286878) (lf 843815) (lf 843815)) (lf 3309861))) (node (node (node (lf 92919001325701) (lf 3408241) (lf 92919001325701) (lf 92919001325701)) (node (lf 1342130966965370914) (lf 16913072252) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 179226167328774) (lf 9372081032898448162936) (lf 179226167328774) (lf 179226167328774)) (node (lf 62129856946225) (lf 8191093037137563779086) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14429642887) (lf 1134990678310223896) (lf 14429642887) (lf 14429642887)) (node (lf 35737416605737) (lf 900812294920142876) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510256153) (lf 1071955127135223822) (lf 6510256153) (lf 6510256153)) (node (lf 8389615675) (lf 8707601881097975398432) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614550798358) (lf 1008911878976176192) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953526453) (lf 900815594260381736) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621446814) (lf 1071955128611618852) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1144052860462170336) (lf 8781641074365243818044) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 55528894308389) (lf 105563719991326) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298010295745849426076) (lf 900818893197967406) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1621357445350457384) (lf 6493947543058389352456) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855906) (lf 131952670539816) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325167) (lf 9298276008120105762874) (lf 17114325167) (lf 17114325167)) (node (lf 68727060930667) (lf 8707601867903835865096) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1216014783430770703) (lf 13087506460) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 103915728511141) (lf 136354743648356) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731087) (lf 792708304630841352) (lf 7449731087) (lf 7449731087)) (node (lf 2007251) (lf 8781641049076476379150) (lf 2007251) (lf 2007251))) (node (node (lf 10404369013426366930962) (lf 810734803673841694) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1080969475564880044) (lf 8855220867485170778140) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9224371956933029675162) (lf 1071941381091909658) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599005) (lf 8707863089876363362336) (lf 16980599005) (lf 16980599005))) (node (node (lf 8191210140627843104910) (lf 1026943873429831776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9224227824150620029082) (lf 8855392010868080934952) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772459235) (lf 990895278289027123) (lf 15772459235) (lf 15772459235)) (lf 3195149))) (node (node (node (lf 11074084997) (lf 3227993) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 138550008840236) (lf 1384489) (lf 1384489)) (node (lf 12953575601) (lf 1135043458961997944) (lf 12953575601) (lf 12953575601)) (node (lf 130307900350637) (lf 8781532959386884407304) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 12147957907) (lf 14228676692) (lf 12147957907) (lf 12147957907)) (node (lf 61026184060967) (lf 8486258962213521129496) (lf 61026184060967) (lf 61026184060967)) (node (lf 6241820755) (lf 1071931486091722760) (lf 6241820755) (lf 6241820755)) (node (lf 8389566549) (lf 8707601877799440515098) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129505521691) (lf 954855489308098600) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622757) (lf 7896161312436369653788) (lf 12416622757) (lf 12416622757)) (node (lf 139103322218709) (lf 990879885126164512) (lf 139103322218709) (lf 139103322218709)) (node (lf 14093884496544902529086) (lf 8781532974780047196196) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10625756967207516209176) (lf 85772107743256) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311925) (lf 9298239969427482083368) (lf 68723839311925) (lf 68723839311925)) (node (lf 134706081079493) (lf 1112519962998456388) (lf 134706081079493) (lf 134706081079493)) (lf 3293467))) (node (node (node (lf 10134610055) (lf 3178861) (lf 10134610055) (lf 10134610055)) (node (lf 828759099802173604) (lf 131953878499386) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1613893) (lf 9372081014206750490710) (lf 1613893) (lf 1613893)) (node (lf 110620845065368920025317422) (lf 6051252710184853962766) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954862087519223940) (lf 711652313336627224) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 855780697969049742) (lf 9150593950447406153752) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 712727) (lf 882803942785318926) (lf 712727) (lf 712727)) (node (lf 1040503) (lf 8781532969282489057306) (lf 1040503) (lf 1040503))) (node (node (lf 14832378013) (lf 1080971124496269356) (lf 14832378013) (lf 14832378013)) (node (lf 1466519) (lf 7822176178857304195102) (lf 1466519) (lf 1466519)) (node (lf 105784551419033653416149022) (lf 846775147242684452) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114734785) (lf 8191345257408394657840) (lf 17114734785) (lf 17114734785))) (node (node (lf 1008911880453062808) (lf 13423050780) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 103916399599773) (lf 1117002670294368300) (lf 103916399599773) (lf 103916399599773)) (node (lf 135255904018598) (lf 5682236760618164142088) (lf 135255904018598) (lf 135255904018598)) (lf 3244331))) (node (node (node (lf 756688309476966532) (lf 3252619) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 401453) (lf 126458065109076) (lf 401453) (lf 401453)) (node (lf 13490487432) (lf 135802302988339) (lf 13490487432) (lf 13490487432)) (node (lf 16175194349) (lf 7231916388498450808846) (lf 16175194349) (lf 16175194349))) (node (node (lf 2214797321) (lf 837755301926486044) (lf 2214797321) (lf 2214797321)) (node (lf 11215908654132681343016) (lf 8855193845887406506012) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1549291054145634328) (lf 720660610760835098) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980599003) (lf 8117360113933724549152) (lf 16980599003) (lf 16980599003))) (node (node (lf 105014166282395) (lf 125357748936804) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526441) (lf 900818892795314216) (lf 12953526441) (lf 12953526441)) (node (lf 53332690051105) (lf 1112492473865175088) (lf 53332690051105) (lf 53332690051105)) (node (lf 1144050660901912768) (lf 8191345268403510935620) (lf 1144050660901912768) (lf 1144050660901912768))) (node (node (lf 88255274414894044026257412) (lf 123155906297886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592303) (lf 1035937877135769646) (lf 4362592303) (lf 4362592303)) (node (lf 1925227) (lf 8191047997842755108872) (lf 1925227) (lf 1925227)) (lf 3522871))))))
set_option maxRecDepth 524288 in
private def p36566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x123c0cd857101ea066420c83fb0a9a231445a88dd116206c40d986df0df2227444c8741112e409c7c947f7833e23643fb856f011a0694045819b0ad61d9446a88c111311fde0d688dd0ade0694046808b01d2066420c88b10df21b7c1fd819b0a9a1d042c4888f20de224444e880f1f251d76046808b209d15be0d6848f0ade15d48319047124515be8329045033e0694046858d0b26418c8378921126241a447c876502ca24bc06580c9074a249448f842d0d761fdc19d41ad834a06b481a819f0ea616348318930835b12a40cf81a5011a022c3a8875d12f2269c0d688f7205a24c20cfd06b11c6067c4bb856f20d6067c0d288df0e1e123c046808b11e6066c49580e9033215c41b288ea833f069483588df09520234045875f033e23ce471906b091e24a42ba906291c7237c835870f034a123c046808b11c6066c49580e903320d943a484130ae223ae3bd86f30d3e1392473c59d2011238e450906b091e418c2ba906b035a239c45a48dfa0d6237c471901d2062239e3af84a891c7237c83588e311d6264447389770eb613cc4d148e7a0d615bc46f48e391be41ac49388e70ade238c3ad84ef11e5249e46f81b309f613c44cc875b12e9237e83581a5091e023404590410ae2066c8318927125213c446f5041a08241ac0d2848f208615d48385043811a022c20980f503314106835870f034a123c04680110042022c818819b125615c4375877b0de61b2c36680dca06340c44bb904111d540c6818904311c540c60d99030a0e30694046808b033641c2839ceb70b86193a460c4f3118141968328922a0d741ac2c69071a0c62282837c08d20db04ec0a48ec6872b0ca41ca506b834a0234045858d033524ae046808b06ae0d4c0cc4921811a022c2c6819b06de0dcc1b8891f125e237c3668ba0923341a43fa875d0eb22484496892f0dee0eb41b986b9085a205440b888d0e3217cc2f6861b0c522464495891b04260aaa834c3fd080624843fa8932a0cf224444750658b1a418e046808b20c63b240b48e82a0c70234045816b02da3942830c50b02e6046a7c9c08d011603a40648199115e106420988b11f2622d240dc8851035417e412885ea0bb3e7c3ce505b80724144047505989f6226282bc0f520ab12c427250538122414623187a7101a208a827c41d05be41361b38198a09720a443f87aca093126402980931f4a026a817c08b205d2b5e40a8817111915be0d2808d004a008c00880190116411c0cd856f0842066456b88c503662262823c8a1035a2312822c8a103522262400c8911001410e0d688dea08306a40d9892891ef269c0d988f6a06f227481b88a0a07f050c6f9503d8462177281dc22d06160b7a81cc22d05d140ce20f866c975f0d3c5d787c68feb106c819478f8f1e1fd219dc327067540de0d388b4a06b0234045856d033540ce04683310e0e0e8a818c1ab124540be33382e2a04702341989022a05b03a42108198833f03a420981988337066c1b1819ea05706dc814c79f110a1f3280ec4212039409e3c78814a04b16742e35023881e0e6a80ec08d011603d480e50218b3a17723fbc8110fe3222c3f847918f221fdc1a74665847219942ef501f8d5e0db280ec56f0345406e19886e70e0e1ada1a4c32f06910b96142828d1e590b8e171836105c940660f4823ca02f144c098501586620e74351836ca0231b943648adc9f6b0cc41cd494b8dca40424a0c6d10e7124fe4a0894b09ea24fa219c3ff08660d3c7da880e97431b945d045d18dd208d42d285da8b97172c34e85d0a0270004282814d1f5f121c04a8faf106140461c386cb0de5403e1a9836104c540360af900b899e1512804c6d50b8d401e1c28264a00b04440c4836ca0070e040e3811090bb114421f836c8f171e2c42e48639fda3fc440ec8630fcf21fc40e42cf859e0d3c3f38baf91021fea5d5c69b0d5a135256fc7450b1a19bc246857084cf08c42ef426184c20d541334add870e1bca56bc0e901ce15cc247802c95ab2b5456b8add09d22b7a5d0c3890de52b6656c8bab175e13a45d04ad995b22e9c2758b9a95b313bc27a8b9895ab2b4c56c84eb15a92b4e27784f515a5400604580a89fff08e42ce85da9ffb00dc1478ffb81223fe61808ff78f3e22143f54ff58cf63fb27f9c8830fb53fc62d7803508c93fbe04887898f421e2440e84649fdb16bc3174feb8f463fa643888489fcf16dc01d84649fcb00cc12380688fc71e2c3f14fe38c1e124a7f0c10901ad3f7e34784a89fbb00ec2328fdb83fe3f664108fd790aa1f5a7eac14d0a613f4e340860f0c951f7644287dc9fa3014c7e7c2c301393e767ce87dc9f9b14642494fcb8456097a7e4c03718de02427e3c05100d13f1630482bb04e13f0e01d82430b6a07f27e0c08301023efe1c2825e9f7b222c43c4825910620927ddc7d3110a1e527dcc6770c5d3ede303862e9f6b22443fb4fb384ae020a7d8c7db1f5f220c3ce4fad80a602727d5c681094d3ea604e8fa7890609c27d2c79d1f47220c3d44fa1820e0db27cfc8830f6d3e7644287aa9f37219c42a87a498df07f43eac7a1018f21fc3ea40bd817a031c0164bbd8dd208c41b64217840e085c0164bb9977a31bc2f78bb8977b17842f28bbc9f33178461d4f978462176a7cac0ed09c51b8e37086e318b93e4e1b783a70859084610182110059) (ReplayFast.packedGroup 6 0x2062492c22d05c115e604585790ae6029c2588924873b0cc41ce502f9566400c59a502d80b24002451c50d1145409e7fe8492a03b1bac82a4ffd8c2e185435b491f885206ea3f0c91f071e1f843de811c9ff7088c19f836c9f2716542524d8981f603624d3c69d0d561ce24c8c663092525e634287450cdd25de2c5900c92eb1c041ce497388ba1ada4b8c38108ad25ae3ed8883100d247e241891e92ab3fcc42f49338b3206ca498c109010124be22c847d086924b62c684a8901321c440447a7901a1e9a495c8710fa124a63f58302924f1f6c44187e8908b2214422492580be1392491c51512431bac272491f871e09ca48ec50d0e8a246e2c485749233052c29848ff811a238605a901691bb022c02c80a6915700c404845798dd61b9c2bc48918dd61b9c2b8488f86ba1acc2ed47b7811e1e743cf8883110a1edc3ca811b000e01a2433c16103bd216e01880688f7b21c43de48158d0e19ba3fac2431ff91fce38e80908fdb1c5414e814d0c623e6c04944538882114c1b647d7866a0ccc016471d9f3618c2379c03104963fea2c2c8550fd910d602284cf08dd10ce0c1818506d910c642a886687b70e14088439b81e2138a0e8c6f50dbe196439f41c386620e6a0d9c6850951038e0cf848f0022008409c81b30fae038c19e80d70216237c49585470e3a2282071c1b3074a06b40cf808b01c607441ed8923126241a44978431101e224444784330ede246449689330dbe1bd439f86530cb2070a219c1ad01c60f6c49181b3074a067c8348431102a205c42d89310fae04e4247808b0a8e24a446f852903b23a0407d81091c4e00c40258585093a23aa1edc1d101c61f5c0d98139035a123c04581150e3a151c1ed857508650f6e37387f507e625c41a286f283a3038c3eb81ad0dda10d40e88923022a1c741ed896a886b038c3eb81ad1262045438e897307b71fd43bd41d183660e940cf8373086a205440b888d102622043f986ed01c61f5c0d686b9067607443fa877b0e3a247c499834107b61bd448d87190c360b9238ec19f01161c7473088df02e61624780471d811616442cb843382863a040b98f5e83a31f5c0d983a5027206b41fa83f306820aac30d81430e39038e0e881b3035a04e40cf87d711ba237c45588ff01c610841b28345086507460d981ad0272067c3eb88dd11be22ac47f834101c610641fa82ab06c20d941a2864304be1bcc0e888d481c706cc0d68139033e1f5c46e88df115623fc1a080e307ea0aac045808d03461a2c1b583450de616643c04433835a1bcc3bc40e3835a04e40d9819f0fae237446f88ab11fe02341ed808b0346040c1b382df01c60d040cf808b02863a046c48d851e520a144aa88e1129e0dc4162843291ff0234008802101160fcc06b84190206068a455c19f0fae237446f81b3027206b4046818911561a8434d834507460fca47bc1e31f9122ae45588f38dca1bca475c09b11c7019c3d4c7a911061e4a455c8dd033e1f5c46f81ad0116050c74085910f021dec81787451ec60b3445548df82863bfa46ec139091e151c2c3848f0272151c046808b0b2e066a460c35706a6068a451c58b0a8d1f5e09c81b3035a228c3eb83f9011a022c728819f1d52004401080d7021237dc02580fb04f222623ebc08d0272067c754808b1ca206cc45183411d6e0a143eb80fb021237dc45ac04b113302443fbc79f110a1e5403347d7811a06b409c819f1d521f5c764858f03bd1f5e09c81b3011a228c3fb8ec511323adc14281e301221e943d38855101a1f5c41188b5066e16d40ff48b58022008406f88b1897a118a44cc08d027206cc0458e51093a226476388a30a0a06b41a083f904f20a940488ecb115f1e9c303880d107720ec24348a3811a067c7548011004200dc0188eb71bee0d047f047f78fee023409c808b1ca2127444c8ec70a0a02443d3880d1076228c7658607090d228e3fb808d11323b1c24880250022228c23886490afa128446248a3811a02443d288550fae067c7548011004216a42e18eb703c63f240ff8247066e3f846fb4899811a067c754848f10c11fde046849104f20a3414290731d9506ce09c819f091e02343fb8ea910c206ca3fbc19f0fee050477d47f7891e04e43fb88618b2e151a1cdc41907351fde0a181411e9d06ce04681b28ebb0e3c0a088fe8adf1e841f4c069041f21fc3cb41c385c624720d9cec3029a3b1a0d6c1ad089a408c24888d9116206cc2b781c311421d741d983b7115e229c15382ad043219243b888d507d2083a3aec8a1089a06cc247808d01163b0c73e83e902e623547a8875b0ae915be46288d9091e151c44e852907723d3a1f4c44d0366231481188b1022a22740e69058841f23640468ec307660edc45788a7054e083c10c81d1914617c446441b3a04622c404681d10396227445083b9022a3b0a0d6c491011606cc1f48775035a0b8c20883fb85be08e433541ad833e022c73084910cde06b21f4c7f5082a40d41f488a08367067c0458e61011a3aa41fd81731e0206cc3fa841507d3067c0468ea90046004404588b1071e045477d889d07d20f944538269050a22ac776903b04390fee0cf808b1cc20234450819b0eba06cc3a281ad91560b34782419f833e236483581ad0ed612a20d9c48f0aea410c2b841b1910a21820d6c1ad0ade1fdc0d2808d0116)) (q (ReplayFast.packedGroup 6 0x45b6341864aa2d7092c03490e108c545a641d87c10235459e284811ea2cb14142974fa1821e3e8289cc5052271458e3d3808ea2c3457c23151598b6a45628afc825103145762da8464a2b707d4232515988ca175440c882508f1455e0f482e8a2ab1e841078fc6a2a7157c8a8c8531055453e853808ea29b20943c9514b806a45263f39118a28f1d142b8439f8e160e7a8a2c0ef01e600b28a1cfa3013545063de87af013544fe3d5809aa27b006c040513b83c609c289cc57d0a5d44de23786d50b9144d630387fca2671e4c898c82508ed44be3fc885ea25344a4138512d908614ba895d0cb00fd44a63f2883aa24f1d3c3bc512582a243e2891c2cd04e144863ce8092a23f0b541ce511d8a0a20ea88dc0392233130c23151178a12047288ac4cb0d6d20164028896a2271214298511182a24012887c5bd0b8a1ada886c7450ef9041e0838252a21721cc32f51098a121fe2883c5d508f1441623c91038cbe4406439882ca1fb00fc87e50ff8096019a87ec25700fd43ee1c68274a1f302d409850d9887a436287bc031011d424e0849092a1eb01142679070a1e70b6480050f18072118a877c4dd110143b630387f8a1d7012c04d50e9852e22aa873c10302160db2872c2d90155423e02582cd01394186025809c978f0aec5e35005816a03627ccc50f0a2216f435b4ad38c0e25d615c827291c315d4445c70708360e72444c17320c22216003809a9107009c06b425384a6096c1b6488180a611da43fc04b0f3a3e8c04e487d813a0024138487b9f4621e615c8fac90e30ae404e486b8662423a42ac0e920091d0627d8ad28dbf1b7c3a0473d8dbe1cf239fc6df0e7d21362f18f9886730c9c19c483382a2238240bc33112e9201640b88048f87205c3e1480d910220ca3dac8810f691e36406878c8fcb20343f247d9901a1f623e0c80d0f811ece40687b28ffb22143fe400d910a00323e9c8850fa5210644588788163222c058483f91162222401c88b1005202e42a880a907b21c4420478790fe1e1a41cc87f107d20a643f8828895f220c25747f991061fe23c1c8830f0520de441886a906b220c426469790fa1a5a419c87b0d2d12be41e84ae890f20dc2434831906a121a3fec833090d1fee41c84868ff320c4243434f8ffa0d3a3dac7fb069d1e163fc834e81631ed4058400d8f0a00323c6c78d00191e1e3c3800c8f071e0c0064fad89323eb281ec04108e1074620581d0a0431ba481e439b896e0e6a332c6e90cc9405e37490209fff023480b4add8dca2b727cbc6e91ffd099e374826682670234099412f811a04ba09ac08d026904de0468136815b022c05643a386620e8a1d0c33107411d3e373874e8263023409844bb88b612ea2eec6e90bb9176637485d89f2b1ba47cb45db8dd2176a2efc6e90bbd11c622c847083df0ccc0f740ab811602aa053c08b014d223e3758f9489c31bac27044e38dd6138a273c6eb09cd11ce22c84728d531aa444746e38dba1b8a871c4bd0a89214e4388852a1c3206c3ca4473808e13342e28472a177144485d40a58212425412d8253086602940ea48e18116238286fc4dd090e11dc4198885104d4376168836c90e7215443940a58866022c21e830b06da017c05250db82be04240ef479f910a1e7a863c109218d436622790caa1af010c11050d580720a6c2db8fee8f3f1e7c86850d38f2a1eac033809b01f6059c0eb50cb80b6432a868c28d0121433e21e82d706414336442879f2191432e02e836ca18f431c06c45f58baa17d2864c28d0129431e00d807ea18b119440e862e8f3713b4033443588b210d2044c80d0f35021e043800f0111430e2c984a8a1831c542984fbd80a2216a403c05121151f861a786971f7a1fe2113c22705ea201a113c4810fc1087e1138015043d02a6045806105b602a285fc4b30a3d42f60c5836ca177143c35b50b98016047a85bc0391fdd42d60b289d8a0eb1f8c3df47ff869e205c3ff47b9910a1ee23e8d0750fa142ce01380dca1630dfc22b50af855a089a237c45908dd426e04585190322426a856d0ad0276052476850ad9e12050c75550ab849601b2854c795214f22143cf50a588b6124a851c459008e11c2850c03120fd21264248871103d427e2868544a13b13dc299509b8262006c05350998282053477048e182fa238284bc7150c6140c6018824b01223fdc18247b780621eda3edd0310fb5411e1c090470221425602c9093807a01fa848c74705ba19ba847c9750a8d26460458990a10b104c84281a0873f0cc420c839ea11b1e7c4428795211703fc0335089828e05340a08eaea10f16340d94991814e02ac00f8990a10b0d5c22b50838d6e3ff422e849289cb1bac22d84e4a1030964086807ea0ff092c7e3487990f21a5a403c481100d41ee83d811ea0fb00741104859803a08723e4c8590f9141ee0058274a0f3001413a480787a204747cf8806a0ef16a4317507590e21e62839c0390b5e3fba838c45908e541be2c1852ea0d7092c834c0ff00d941960b5858120c703fc0db5059803e124a3cbc4bd0a9101be43f879700db01bc000806ca0af130c2975055829a413e261905aa08f0d8c22b502788b2409c2a1504188b24102801c0e9200541163d1892b037d410e7cd8094a08301142395027899a131c813503b8dd6415a81ac5710dd603d427250319106) (q (ReplayFast.packedGroup 6 0x4c8e210874ea64309e404a531f8092029a98ec70f0a854c6e2ff870f0c99429630790a509254a5e94b90f8a6331d143bf53178a1a15ca98ac48d0c954c4e0aa85130a894c462468544a61f017c42e530d8b12451a88ac4d322294c2e01893098292023a983c70f0a8d450e8a18792a60b1f748538607051a1ff40488503000a43ec09a50798286142429741178fba429c303828d0ffa024c048811720f14c0e0a8818121f147ce328864b0dfa47ca8c1c28503c6460a980c7870f414bfe0c380a6a52344e42829290a5fb1ac430c52fb856602aa3e4c7c902ed4be63098611099a131c35b52f788aa0c8a3ecc7d910d14bd68838601256d02c6058878491ef0a1447b52f38e5a150a923c5c3248d4bc60f181fca5df47347fe52ed80624bae3178f9b01214ba60c390e4a5cf3e8c3f452e58b12151a971c5af0cf64312970cfa325714b7e28c81a0a5bb00d488c52db8f56206c23152d98c1e19ba96bc7b310754aae36b92aaa5333e8c94c52d581660db2969d281060e03a484a510ba2161fea968c0072115476e8ed855ea5470aec95152cf8cf6218a966c0fb01b94ad63fc92b4a59713742af52a38c0e20ec3e087e525454b267ec81fca4f70a0493d52c7847e0c728eac49723a94b1686e92c3832a029a951d2a302354b0628b851525254afe897862ea57b00ec2db8466a577142483752b980a6126404d52b7905220c295ac84320dd362601a84631b12019a959cfe920dd362625e8d88a563206c23252af8b0205b424e805309ba157c42b92ad8f6648ca955c219069148de07f9236a5530ae413752a78c0e0a0413852a58c0e09c2951c00b04e13f3e24f8fcea5430b347d6529f86ce0b8294ec5470a8a1b4437e86b6a5371e344118464a533059c8755297883204d23e8c7d1036d4a5628e851b252716e42df86b6a5233fa4243528f83623ee2946d16524661ecc425528b89d211da91bc04b246d41be261906ea503016486e825325014a2601e84cf21ea036406f86d7021a0d22943c5a91f914a160c5818f04a64a0e1b69281821a425293fc0f509cd3ee63008fb8a25b1424929857f1f3e44b293ec6cf0b9149ee3038ff4a4f3126c3fc526780b2499c93652778276142c0b5855f109e21443dc88290236001c23b50dd814e437480052758f120252939c149209d49c626491f4a4df1e7441287a50fc6441c0048fc4a4db016487e526b89da06da934c195032e0db2933c0a72002043408290dd883a4372932c03f00b23eca25bc4b7124145962bf9164a4c7056405a8134a4c3496c4035133900e014424a84dd2265497e24981350e120e7292ec50d0a85496e3ca90a721ed4966411828d0f4e024292bc20d005949561a9819ca4a705ac928c50b0235493e3048270a49b017c925c06106d94926023851d0a36443c8385107892e441a85ec18f2179491e150821ea48b012c84651418a1205a48a0811aa48704348655241803a088a91fcffd1f9948f6303828d04ea3ec4049523ba152201a91cc167013548de0b6858124661ebe0db892b0f5d40160ac9004a46b04141b65233893a05b404d50a588ba4292918c053093205a409d922f81363e94047522d8e6613442a4522b8c1e3f360468fcca453106440b52278b8645b2912c2471f8d488e1bd8110a44303fc87f521f807216bc90ec789011d3ea6146907287270ae40f18fa887230e441c987e0a4370a3c04852199ffe04d42a3817f102d485e26e91fca42b1374909c5d5184d484601e8080a41f0dfc12f520d811a02d406b820500591b6606b86d901b1482e1479209848623da903c18711b9481626e9139108e47f2901c0a9240310cc46e51ff86f20d228fec4970baa11d28fdc039051e47e62da8feea3ef1eac8538090a3eb184c8f9c6110d6d47c641187a7237547be01c91bf857246fc7d651ed81ae03648f5c6d9069147a608490fca3cf11e415985d30cd9211e4148846a3cb137423b5123850a18240f19122a3c709fc30488ab0f4e20ea8f0c7a1041e3ef28efd0bb0d6e184c24951c9806247228eec5a908c9476e3fe884ea3b3116424951d7892e175423c882723ab18243fe51aba35642828acc49722b1474e24e9060a3a308fc03451cf808a11c28ccc49d2331473605b84baa39711e48258faca393130c2318823233b1e9c8ce40e180620a3c12088ab0f4a1e847eb820f0fce216c0368463001203ec25e81fb066e036e070801301b5471e1359060a38b0a3c12091c391564706854885aa37f1eac8ded0a7237709fc04851b9850a02428dbc031048e4574870885aa36b0aec8bd51b38b7216fc23490bb0a9218f631e8492a3630a1445551af8a361ada8d6c06923571e548d4d0a72339469e8548090a14b192439987212176429435b51a582fa44928d1c0430442009c06c51a1882e205a8cfd19b2141467613f88aaa2db183c150916ca33742a4455519982e6026a43dc87b0f39465e2e190f4a32b13c42975193a14e02528c8c00908f1463e02c81c1030a060c8c6c25300fd462e396864890fb1e943ce87e31f4621f28c4c03703c602547d88fc4a30f21e48c2c7ab214e024a8c1c78322fd46063878648a2ff1e7404a517d808e170c838470788361c1c3a7517b8cf21bca8bcc59d0bb545de7d39060a11f127c8475175812a3ec41385173814e017c1b65171818e1e8404a516f8c1e) (ReplayFast.packedGroup 6 0x3c542c086851f124e1471e85d5288e3a5c8168665152612845235447892a50ec78a816d288e027aa1dc68528753fde1828ff7012550ee9c28e3d28763e149038e972897512c7c4544d8d962e820c4c749031215d2523ca470cca29caa25c49f0d223d6c7e880532893412c88354478f5a20a4877485790ae157aa1dc4dd288e47f4a1d5447a70a38f426e84950a9a1a447ad882f0f661a147c485d51fa23a5c02c80a7205a060c33284e71511503e284838f281e41d499e52cb8a0a4b2aa22c1490125510e01b921a9237143448d54418276023aa1fc17d02a604bc055839705c14f1602693c4a70b1a447ad803100ca46ec3d0820f270950f60f18274a8771a147c450eb893a43aa973c87125ce0c02a1cc6b71ffa117499752fb8a120e3ca07800b25f550de4358134a86b0184170533d8c124cf2a19c20f20d150c60b380aaa85f163c252542d8ed6077aa15c60903c60a1432f887504e150a60299106a84f18248845425891600b2a11c41906d9508602580fb02ce23aaa0fc109010d50761448f6ea83702d4892851b1ffe1b6426a80d8a54320bc3d992a0a0fb003c83e52258066489223cc49708f1440e24b910308f121d63f28874a83316742ec485790ae1ecc04d5417a29a01aa8dcc037237150568168e969f8f01447e3914d220d3fe67fc8092a82705740ef48678892219aa08c17f03a9503e1c78145023d503605c817b0261502e0a5891ea8130d0410e540782ae426aa02c25103d20872a01c0b3020a0372a00c14302354ffe7f58092a7fb095c19153fb8b8216ec35b53f98e2a180438e53f782da2f42440c49911014fd639b859502c2193c2a385c10b7642ea967c607259d479e0298fa3104a479c04e434386861ada9f9c60705160e3c24387fb0f7a1f8c08f800b26954ab68778053255a20ba9f8c05109ba454c23b53ef8a1204fc08d53ed829615fc28290c0a7d7051c04a52fb9f3e3fcc08e826f02ce4bea9bdc03508c522064128fa300a6220404d84d726f546de02591b6a7d3123431c854888f3014423c53e7848201a29f2c58709494f8e14b8090a7c316e42df93dfa176150a9eed08b0f2a429c40d808f08c6438e09c90e2a7b700c40a49260a7b3118c424852c88a7029c0ee805f00c2114a9ebc53122c7458c42553d5817612ea9e9c58d0d16128a9bad37501294f460a1904ea79f417404753cd8e5e1942221c44304aa0c8a9e5c50d0b124bca9e4c149278f4dd404953c5809e1e429e1c027002a0372859c043216608929e0c257043d4efe01a9220a77b0e7409a53bb82764d129dcc0ed12414ede1b1835302214ed64f689e109d6278a920c00f24812266025803111314ece02180dd2763009c1114a55875229529d7c49911014806350869924014eb603787a0a1d705cc87553ab847e01b29d4c29901294e9e0b180daa74b4e9473985af1cf14e962da85b11d2d033e06780c100594e8e2718740a743443c61cc04720e12f2e1e083c7076a30325c9cbcb07622c1c1d38b0a87632f2c1d583b117992e3e61c8b930bce2e3a8a1c2a126612f46025914300d12f2e5848bcb077a2f429c9c331065e4e4a612c28d18492f569d08bd9179e0e9c5ea53a1a7422f441d98bcca7430eb41df8bcaa73f11340ed539d81d6039c016539b80720242471c04b11c602729ccca1b0be62a729cbc161272b1cc42a5539382c2113439883f2a7230a5c61248899f3e3e8c24e8888a71f16bc2324fd98cfe4cc2100cfd90401487601c921ca71b03c40164c2b8bd629d2612cc251ea60a647964c2585260a3c79b4ad1946a28cc2778a3c8133012c04c4acf8dea4cdc38d883f11252b365668c25159e13bc5684c2589e613c46174acd984a2b3427d8c2aa7170d444794acb8496090c70f4ac795962b243128ac6a713123433f864896a717ac5a948019002221a61cc5f30bd230e2829c03920a54e1e37486e70cd545ae025806898b3010c06b4c498166035a623c03522d5310e8398e7e95ab16bc2d88d628e832b543a08c4309e213b46244c43988e13dc62c474189f21d042798c42a5ab010c06d80d9065e4b525c6cb8d270e30cc2f88c3aa70f17bc2f98c34971b2e445c985ed17194e167ad90a11c794e0e3ce8090a7031a1425148158e8a20529bfc19111b94df614b86770c614dee0b38572a5674acc3d141d982ba11340ec5379a2921e829bbc1430a12046a9bacfeb0a5d0bfe21482fea6e7130c296537180a611e29b7c41d05c14db609d829701254dae07980e901014da601c93089f7f0204041822d1f7d4d9e3df87e304e54d9641a8818a6c70e14131471d8e3a02529b0c449063d4d7e1599000a6bb2124299535b892a137493b535989864d5e23188490a5d113e084803d087a112422791ed219602cc8c65355831e062c940535382fa029a9a8c17d11b94d3e086934d867a035a9a5c60704e94d260288476a68f050c9a2c039011d04ce28c8132a68700b43eb823306d91bf637e86ff09254d061c48110a67f003c00e822485bb0b740c280aaa67b0aec13952eb806e16c4975533b8b2a12a299cc6f907294cde37a873ea66b10042175333a6662e4c5c785e317194cce99985f10bd630c2999cc390bca30d2998c60f0c994cbe2868492a65b00dc14d8090a6571a0c33651c1812200248e053298b623f22993c7450ce14c962fb878b1059)))) (q (q (ReplayFast.packedGroup 6 0x2062a27c5050abd50463848618a68f0524959d2b326d14c061668276a47b0a4ca75438b84c20e2a6c4c0431b11471e13f94c2a173050c9a3905d1ba540ce01e89310212054408390d92821376601e81092221374e196832922cd36ee196832b00724c049a24dada06619aa6bac03f21711ec60bf843d03b50606196832b0f6236ec01c8181268a1e743ddc0530f0506063d88dbb00720cb4195813900a61e0c3c3879d0f5a02443dd8d1f1bb2059c04d849d1ba606046a79369028e37246d685871ae937663dd8d1f0f6236ec01c832d0656014c3c1879d01221e1c3d6878d027243e428185191ba6127441d826b01391eee3d88dbb00720cb419580530f0e1eec3d6878310321e749a3813b1b92353c2ca8dd902e6374c28690e29bb30cb4194944f024135d628985470e6e53d23d8c7b1238e32ec23e923d29ce11f481e804129e2024c04794f7006e365c6ba82970b863762a78cc85064a04e40a1814d0292347c6d68d4f016a3e84084934f2196020291ed1c7197611f481e832d06561e744978dc900a61e0c01b8d750b86376491e813929e148f6194832b247953ee2ce8f94a9cf10d46e451c7a9f63724018804b065a0cac8e38d4f26024c2a8e3c4990062012c196832b260253ec6e48031011e22ac0a1814d1a3e36b405a94e71ba61414018804b065a0cac006878d10761eac8e354fb8062012c196832b09321e0c00687932116353c2ca815f21a545c614c917128c1162e2c58544a9f302d409a90f9083200f4084940d231950260219408a9ef53dc1428d74a9ef095c1448dad0682087c2e194f5851a3762a78c143029a052468f8dad1a9e02d41a0810918b151861958327006e07fa954c27f2551438e87890e3268925ae345864c8f631ec465d804b04f20cb4195803128c123fe0ac88fe8f631ec46cb827906520cac4b58dc929e235d41508dd926961f8c3d28091007224bc6dd54f1806e09e4a7854718fc651c2a79c47d207925ae3d88d97190a0c944b58d7529ea04e40a68149028636b46a78d1f0892042401e80b503aa4d3c7d0817b04a644aa4b5c27906520cac14f82a11b5a37649a5896b29e553d63d88d9704f20ca41958327006e02543d28fd70fc6202c0fd823f29ea37641518dad079e09bc21182b30d1a0c82a7ac7e304f20ca4195934aa9e70ca4193814d0e2a0f4aa78c053065a0caca3054eb86520c9c0a394eaa9df014ca3047b184f24aa43f187b110f153b633d862ea9d710a41e752a986520cac95454e98a26056c2a44fa182a60e5c0bf812e820f3e84040810701053e8602e805b1f42094c04354e7830214640a98130a9cb161c43554e38b6a4872a70c58109ba12542af54df8b0e12a2a6ec059126300f449854498b1e12a2050c167056602827e8c053093251247e84fb3807e3ecaa6dc139209d536646e936f2059535e01c91baa37b00e48de479b8f3611daa6ac49d05664182885c49b2215534e2619138a9a3092c7e354cf80ca533623f84a4a997130ca64c28d20a5531e05f802ca98b14e4249514ba2961e82a61c4bd20a553060259232a97f141429854bd82b23622a5dc06508fd52e614b9072a96f124c4b9c45b12e552d61259433a8661e82a59c035051a02443d087e71fe152c6340864aa95f01240b380a6a95b479c3c954ab904a52a60289106a58f0acc96354a78baa29caa52c689094d528e01890a121524f8aa50c505092a1fe288fc17d0a3a02ac88f9476a6071464981549f8e7619aaa4ecfa310e1526e02891e4a3af01448eb549980a21e74a4bc82523c9525634784a6873f04b41cf52c9a59211921c9c24104f6012c019839290af05b424e857f0a0a215aa49c0b5026d524624e809aa91f12f4878439380d21e4c7d187950fba0e4aa46c2b91f4e21c2a45c05325e9522625884e0a90f141493c54858c0219d431754838d12520623e84a6a8ff01648795155a2aa0242a3ec5a921e951ee14780949527016446e8a93205951e61f091a0a8ef02d4097547582a2040c0bd941aa3cb12548f2471b8b3212a2362c6f70e351af635e86f70c4a1c6219dc6c5067551ce0469089a11242b21fdc49101160fec17154718f4a02423eac7d525e151be1a08224a8db1a3c325546b8d820ceaa34c3770da71b4c1a4546781d20662a32c16128bd42e612b822090230ab412b82ae8fe3105c33746df8d922e82201c6f508061fbc3f8878f20ce204444686df085e15fc38d42739fe63e7c139826f090a42e2488c5eb1221518e04887d503fd51869808090a8031424a00905d0125517e3988546a4b700c4025925b00d1450e3419142a8bb16a490e54598bde48728c9c03123251b363669458a8b7513c08d51778f3a3e8c3d287e322ed51661be88f2a8af0df43668348a3cf12648f3545582820e3ca29c09507a6202640487a2a8a31a2499d544f8902026aa25c2b30641511e39682aca8771a34397864ca82b123c2ca8544a70b1cdc326518784fe461a463c45b2771231646388c500592a4e20e808101064dac086822d06d9291e3428f89270a38f43488f5b148e0acc1619414948f1a147c485d5148e3e142c6943b14921994549543b948e3e142c686851f124e1471e85d528763c5433994471d2e022c8168665092e233c2c18f810a1a124c2ff865f10de20a48fe84d709de15c43ab8aa2a88f1a14a254a47a876) (q (ReplayFast.packedGroup 6 0x9dc34987c50b52486c68f8d03064e0d0413f8a289a3f31f42d48693065a0cac01c817d253531f613b86930f8a31f468f8d031b2e193c3918329064e0d0499f8a531a9f0e8c20b90009a07359c85c8d029a3f1a4c13b817d224a029c05a931500c21a04a1f4c7d86520c9c147935514520f7451547c5864a31f4a8a815302fa02d40538fa100c245cc873844503a91a4e13b87c51a3e16a43494d1f8f8a1a2ca814a578d1619423e2c27714ae16a46c687c5243a355ca8685ff0c124e143408d1f0276353a6abc5a90e6e46823e2c7370b520c9463e8d271b92355c2e085bb21761f1439b815b0b26151a6e4cd270f8a0cac193803929d212f423388211fae0a140ff4d8d94ae16a413b93c11a4e3614a8a814926d2055c3d1909b1fd2534c6c64a5794ae372439b93549b93295c01c94d70f4a1e843f187e708c6130c195827f2a1a3f142ff94b11b91541605a815700860d0406f53cf86520c9c58383dd16114d563278d978bfe543252bc2771a4e541439b86510c9e1a042468d9726aa355c6938a571a1204ec9e7905b02d612f46c685870a85295e193815b0a8e12841a08a56aa0b09dc6c2951526d205240ab909b0f3a1e8c6c68fe90a0a15fc298870f0ca2193c34085ff24f2365a8d7c51d235d4f0601c87168d2700e423288230f4e1a4a8d0c03929d212f48f884668f8b4f0468447178f12535a34ac27700721a4ea828090869b064447f434b834a00341a6832d0d2a0d2c3498329064e186c01c8d9f052602443d2879d10163e7c8d08d150282046408f83d30a1605e438b883f0f8946860be803906560cb46cf829301221e743c18049234a05442469477015a468432755159a1242e46c2550d86520cac01c827f2a0246eaa29c329064e00e4149814d28a5540e13b8329065600e432585ff2a06541613f82891af548f6149923d101202428b8c03922e153be01c85ff051251c4a7754fd830e02aaa7cc5d5220553c600b802b04394f3e1968329007204ec9e78118a9171b5c1a454758d361aac2e65173886645ca94dc0a700924a6aa34c061200109de13b845f08fe5252a31c6eb01ea0db2a30c3f1024a0fe2a2ac2b304dd4c7e98f8dbaa8370c7418f837f04c54f0609d921ca6ab0cac1938039050a16d4a8887df018e07fa8a4c105212909de13b8c818d1e430a13bcc8104ee00348a4905519b5452664082772835320613b800d278109de640868f04ed32160a4921c84ef09dc006803d2172330c05a8c79064a117c64285a9243a052466395071f4251d41294c85801a194498a935484ef016485c8329065600e48008c850566182413b91490fbd32060068ce528fe3724304805919020c94194832b0072400415982770fc61e94048828524ce359aa0dd0b906520cac01c8059190a029c8008609056609dc3f187a501224da41448d2f02fa343a9e0c0391b3e3394a3f95051b914d5685c8cc326aa055c05a85b5026a333c1ee93c0a6ab42e41928c791986055c05a8135269e48741cb8149219653e46634c8580b2029ca3f8325190a4d5468f52c980764b22a08c4972915503e0a8941aa80b0a24a2a53f9853a4fe28c1c0372305450609f9140a41b010c9065277892a49daa00c27d281d4fde0a19400a7e312549f852ad89324ab25e5c49d27ed0ec65e583b0a5d70a6c975515980764562896c13f2259462613f9188a80700d484541898b220622877c49921dd4fae01893eaa59f0a04967534f807a4d3a9cbc6912185457601d915ca6e300cc8ae4ad385022b4a56fc68515bd169e2d39410a68300f4a015339807e5012980c49926e14aa636588f2a0bb165c9cb4d3f81da4d0267ac409267122c61f394688f7703b480e439b8dd60e6a3cbc18119e90036a308039065a0cac3cb800d04f20a8c04887bb0f3a012c3c1400d8f2e518401c800d29e21cdc3dd804b2a1a3f640c047bba552327a3cbd4610f761e5c15292a91aae16d4a314797a8c21eeca78873706520cac45885a91a7e193499885ff091a1e5c0c04d3f80721a0469f48b1a8c21eeca7887370072417432747bb91621eea3cbd30100721f7c3f187e70f4a119c3cb9344916353f43078181091a17fca30873700720ca419582cd04ee1f7c3f187e70f4a4d1409c88b10a911e5e09c8796a9fb518439b82a328db1a3c32647bb80721eec82ec60f1a7f060424f94fc8f771a3c3dd946d0b52518c6b382571902518415183250c9a541c3918d3f27f6417422d8d15011a146c24954fd859a014ca7e546da8c20a8ca3655138682087aa88c3290656543e3048274aa1b127c16694fca8c700e41958327050a518aa85c3251a0631ec9fd55098b6a486e01c921aaa0f1124191505d865a0ca409d905caa0b0ca419582890c12540e04895019f6209d2a7ec32d06561e1c3d6809ca8c3518401c832d0656014c3c1879d05120242a77c32906560a2413a5461a8c209e41958039065a53baa30d2a91af6003601c832d0656014ca7e800d0d06209ca3054fd865a0cac02987870fbe54042d494fcaa030ca4195864b22de17fc9808180a9ff03a40d054fd865a0cac029929aa9ef163c7ef505d82d24d1482e8118a9eb144c2a354f18f764aa46c241558a2605542a352a980724aa47d891baa9d709fc82954e78e6e53a2a30d1070301486e90d828f0f4a3f5ca3047bb80720cb4195911b0f76) (ReplayFast.packedGroup 6 0x1b9c2bb5567852a1c5431a5565857618240f19128aac71c540a28530aac3142c89a555f807e043c349555d845a097aaadc465103a18caaacc8252935555e3009486911f12c444780d6aaab1ee49295553804e3162aa8c601092e1fe2aa7c601092e1ff29d9c06700d203ec11f93b2aa9b017c0ce54398a0a44d238fc71f0e5250e297dc14525f5552e38483a0901304f41c78808aa9302d40ce554790364b72aa2c4f90bf5550e96e8f42856b210415a5541847e088aa9fc4bd276554f696e8f74a5cb1434972553b871a0f42181c223004e037a13ec429057609f4181553981be009c11255378986390aa9ac1b7015e4b32a99c7390ef154c628294e0a79f4f3c41049558cf62552a97c429027a4fb427b81b4aa070434a8152bb9fd24aeaa96c001292d54ae1f58222aa53000c7cf93eeaa4f2084a92c43124f54a7e1b1929eaa4716dc9645367a6ce0462a90c32f0666088aa8fc335065e0372a8ec00327dd546e2ff8630a25b000c8965519865e0ccc35086b30b8e088aa8bc03d020a02cc06c529b8baa4a6a15bc25904a20db215ac2b5056e1e12a8ac4d10d6d50de0ab8134a10306548409436aa2316a47db550d89ba157aa85c00923c95426074836caa070cfc62c54f588320fcaa77c825220d03e608280b301f152c60b593eca927058c2a254559fce2084a29c7e3287f181c143913a92ab16bc303828112aa001486253f38a1205149f95437a2920672953c4311f6d255693d8955254d4fd620b82e08fd309f43f44195807e01640ca93f4a10300fc02c908121794a6e304929aa74f0d049d353f5a1020db29f6c13d123d4fa62db93cf852210c430393cf1f6d4f7e14a90969f6f0a047db53cf8fc63f5c97882f322754eae28493aa8cc30aec330531fa63e18d29e0c34107e14eae09f852e817303a405c8ffea6f7528442193eca67b144c2a4507584fa04f41c7933d20ea20229aac4310c65157e0b5850b0abd4c7e18281b10fd51fa6214813d071e0c0c13987e8a58b02d40ab8c58a3b714142bf91daa5871464a49529da53a124a94dc2bb0cbd3f0e14381e30c0e3fd43ec8fc2a4f30e3c9a55263828e06ea92bc51324c5493e0458059007e1f5a91ec05908fd486e16a80ab08260c7a8e8c21b24ad471e19783330449468612a833f043d460602491d120f902ee09b8335017647d254dca9b153a45c62f38a9ea24b524c0b250e18072050c85690b99fd60252859c05f258542b628481430a6141461a0815d08920fe27edc48d0c993f2e03090dc9b930b540554dbb9b7605040a68ee49b773b5c0a18f769b3f19449f4864e9b2f04e40a390ad21363dca6c6cf0f029a3c726c2d051012935ee16a81850159359e28485051bfd357608490949aaf0a8c39b86509a3f16d40f192c89a2b0a8c9c24d0f9de63c74684c1e3249d340e0a4916499b719242468542990f142c3fc4c7f868242cc10f80fb275531e6282860924f12e0602c92c49013142c0b5811c8f8b0cbc19883f68f630cd419881348f0f03bc0748c5886573bcc0a18ea6864f010c10f8225047e009c62c80df01f612f403690e126f50486053818b21b90036006878718f2336c3e28cc70f62048413c832906560c9c01c809129de1e943f1880b1012333c13795110f2e1a0463f83d3079e1c3c17882f50c9208641098b8098ff04e40a6814119ca330c396859529e931e6006878702420a946678809aa121ec23e2c7b10f0e048413c800d065600e43e2809119b61e941528fd71f86333a3d8c7870242003466a82a319b6202409c814d028e05046728cc71986165428980b50f6250da404c787001a335434781210542333c1518cdb04f20ca41958327007202548b887a50b521f8c405827507a617fc8c04787824209e41968329065600e404887a50f3a1f8c3c1804928aa4002192c4c320a509de0c880a682431e1c090800d18fe33942ca827719aa202466d829318f20c9401c94ef01221e843f3872d0c9e16a490d8467199e12f42e085bb27bd31fe13b800d024233544048cdb05260ca41938039029a02543d2880b07a61c3c34594ef0c9931f625e93c690131e1c13b800d0242335463c832506560c9c01c880919ca1cdc0b085950a8e152c24684bd27ea193c66785a9051e3f6c2334809801a04843c3827719aa0cb41958327007242e4661808d02a209fc05a80910f3a1e0c0248051190e042401e934f115228a403f802d06823f2a3c3c00d0242331c13b8cd50f8a336c404878719c92026006812104ee335466387c519b60c9c85c81491986055c13f93cf160e0d04667921b0b524d523e2c03924791e1e13b800d02423354196832900721cdc3c38cc30276023c3ce8f9f023e1214a864787a38e53a234ac09510120f3a349c25900fd0486349812106971a2c99d412182421a4c13b87c5069616a434a921d0f0e42e40a68d0e8f0f367c0a08d148d2b16a490d832d064a0cac01c817d014e006c02487871b761e8409c8091026204bc149851b0e1631fc9fd8d5c869709dc34981210f8a1a54053817d1b2e193c1a5870f2172514c687469582420cb4195803900921e1c3d086948f8b35ec6c29515029a05f498f41218d2609dc1968329065600e43e285950e6e05842a58547097a12cc24685030a26144423190530c9e20647cf87830092029c0b381211a120a3ca8547c598fa))) (q (ReplayFast.packedGroup 6 0x3ea405c809900723bdc75f808f20b61e74b0b961b89863d0ab0bd2ad2b7a3d1a75fcfa901323bdc05c814902763d0c75f851311fe059c95692b91e8e1eacb0ac5872b3d31fe7a18f471093212488d40998172026463f82851f52415479b4c7f98fe3ea4a1082991b5636a4b268f74a84335cc6b8964d1e8531fe7d48c7f236e0a6471a4c7f9f520a2479b4099813204242cc9644813302e47d48c7f2c3611240ae827900724b7440c88231f46022404c4c7f81723ea463f8e43236e3d0a63fc15d01723ea4b0d8fa9007246dc193c44928a216547a5886703b6127ca1040b99f5202e474e83271cd658540a4921d0b5231fc6f782572a26595a63fcfa901723a741938e6b0292416c25e921d0b524da43d0820f2c2a09e463f9656864f3ea405c8e9d04f2585c1938def2b9e21642d48341243a05347474327ac2e3ea405c8e9d04f2595c7d4845f02ba0d04aee823f064e00e4232921d1046050c0448e5b2bae01b205cc2791f52117cb0a80b92cae058caf840b99f5202e4b2fc691267557c612b95dc8173595c7d4845f0172487482d84bd2be102e60b18e6b04f204ecb0a8e5b01725772af8c5a92be24e92b2ed343046e0db2b0fc2892c3d588e1449622ac9f0d54b27565b8ca23f6ca2e8546acb30a2471a565785123a3ab2ac1431111594e347933aaca30e3cb2555bd8b0e56f2b27c35305d122161c781692c96221408c564d8212057c2ca95cd03bd592e240848320f5592615186510e6a47ca2c5c50d02be162ab23c149029a398ab22c15d0892077ab21c5871fbd590615193ccac7f12342a455cd8212573422750c7a676057c2ca90c7062e077aad6c6092b59431e01e90c6a2af35d48b79156a1b300f408490d8ac7b4914047515fa2be43ba475c49d11d5517609c945ca13f161c84f563b82763b8ab1cc0b52c6f054406b560990365822b1ac4d501b558ce1199408ac6312840ef562f850a35cab16cf1b02863aca1eec3dd01bd58ae27693aeac530a147a15627850a3bda86cc07f21b20c8a05cd2c501720f6ab12c8230112422ab11c2851c2d58861428f36ac3f0a1473843278b520c9aaf2c0392bca08fc8b5561d8e6e193ab0dc2851c3d586635384d4a07f40fc70656179f5258561428e789b3f1cdc6cf561382da4ae2921c03d0106490c0435611abfe583e42e83229a633504ad38d30ac1b0db416983212c171054337560988ca118c2d484bd234557de157831c85a70b4cafb560784ae58125c0cb8106ae0d4c9405605853e00e422f95dd2a26565e09c9596ac07055c87c55ad807256b2b00c44b064557d601f82572bfe544ca0492670b4257d2affc32f06660872afec105225557ee47f95f982ce4ae2afbc2d706d91e1e3c38110abeb1a642e355f388ca118c2d484bd2be3010c14f834102c654e2af7c147029238c21e9c33707a557b612392f0abd711fc25355e98b1a3c627fdc0432a42007402f8ffaa45323fc92b92292679579e38783d4a97b02d4a5e557f865e55faaf2c0392a260d04a0485a9004e119462c882301f6578e04490feabc303fc47555df853e31faaeec0430682544ca04802703d6402406f55db83c64d2aaecc8250f390c6e225831aa3bb206c8ee55d781f64b12a99c6990d461b9ca9955d5807218042d78675218955de63c9576aab31154348831ea34b19d4a7c4d6faab24b726b6cd6d1ade45ca88fd1a502a2447a691cd211a460db2ae9c49d0ff1512e3f18fd70b6e512aae8c4871fd214ca867c689219d573e12b907d23d1573686c90fc90b3010c084825710b243f2ae5c6010cea18b204cc04b21fe216c07d823f03aa026418c48eb809623aaae4c6e70ce1571e2ca90daaaa70d04aa955c5804e005406f55c3865e0cc41f755c18a0a38caadfc1d30951554eaa99408ab7b143444050c782be431aa25d43f28964bc2addc1df0ece152a3bfc6e50dce1dfaab8c5af2ae14de69bc8094aa270a7ca8955b98e1e1c72adbd59d0e1e556aadac28d115556ce34884aaab63180433a8862ab5f1a4438d45239042206441184310ff21e9c3198523012956b624f82cd10fb21f404855aba35e04da255c599095555d604887a50f3a1f8c7d19574ab531eb441490eeaaeb55d404e4faf8a123ebaad3c0392b4b130c0a68d84a7f305349fc55a3853e5022ad0c2d70e8e19c204cc16705660262aacd559103145fe1c7814104e645faacfd0a71036438a830c04b0f2a1eac42d9061289708fca2555358b264e02929d25302d654d2acec0390a86151c25e81391b09566e289815b0a8d566601e8a92a58b0d04962479b80a21e6a99ec159267949762c3925caa7f00e423290f10b5254faacbc0950b521e22258c0f909c21a7c2589517268205741a45595827207529d6c241275a510aac9c5812a1949ae274926aab230a5c85b555f827606da7d8cfb1269552fe2bf94bea4070164aaf9202ab1f058c2a5558d828204ec786539582c64e527f6c6010cea3fb29c7c039271d55260599548ab17057c2a54c87892a321aac4c45d03d600b2ac3c2390bbd56162898136a4a704ec929558382c2152aac0c5a918fd55fe1bb836caafb1f9c8ae557b8b5242da885c50b221555e65d58940aaef206496e48499092534aabac009254955ce05b84d4aae3181c862556f814e006c06b837703a955b619f80daaad717547b155698dd6) (q (ReplayFast.packedGroup 6 0xc8c75f80392a920674225876d1fb61944acb90c682431a3c9cb845f205a0b5401c947f024250149bf90b31a1e54dc9bc832b82920caa687d47f08be40b416a93970d1e0484a02937f056600e468791191042208c3f187a71a1202540a481431d69343e01c8da122ba20843f18d091a1e52f609d8ee482434e5c01c94bd02424dfc85990892a71048601e9397205a0b5446e8039284204840c58d312a7302543d087e708c6130ca9bd02d05aa35a46b59280a97b4e5c01c94bd26fe42246d054bd807a4e5c81682d511ba00e4a10818b024234c46d0d3b3012934c60a481471b463684940412191ba40b416a9397007a50840c581211a620d649405421aa9206740b2835701d247b2a02c44b20c25904397901128ea449a320c7210e661904a5b53b3aafa1e8299ec2891b5537766ed8ddd06d94a0e26e8474a3f3452494147dbac4e3bdc3ed91f8a4730a146b852159a9635341b651f99dee34247915159a9161b4c32850e3918e15c23edc7db22b94186151906082430b54168901f00b20e7487192571a6204846a195a71a69438e0ce80a69b2f05246cb50d990e61972867c0e90339431e0c59015026941863469600a0ab139c90a50518e6e566a81fc7312b35407e351901e9fbb1a7430c43bf877e2c625a1c28d16853afe2c68fde9aeb591c73381471d1530ee1448d34971f132405b80d8867f0d0419f4885a07e052409d8dfc893f2e3c61d8c370bd62e4219fc04321b10c9e36a84d50d62173204cc09921c60cfc19343d382320474005848504e90cfe19f803901221e843f3846522ba1e7441290531f520f4cb0d8257098635d434493010bc2179450f43d3807202443ce8fa91d7e3e8c9188fdc867f00e404887a10fce45743ce882520a612f47d4803d0212547c1e9849f04ae54fc19f84c31b8e35d4867912a893f130ca1043d38212431a1e7c5e126010c9e87183270132414c7d483d3079e54dc7d494e5007222d407f904f1e350f3e1e9849f20a63ea4a9b8043007202443d087e708ca16a41079053097a3ea402588b5276603ec19b9111110a41441e7904f1dc50f3e01c88b501f6012c048879d1f3e3e8c3d2880b0fc6429c7d488892b5a0e3c1e7964b0846026c83081670d1207742c78f90a0a348e4442c8850282053477148859daa050c7ba43d3893e010c01c80910f4a202c82984bd1f52597c82a8e351c2241444428e0102b202d492b933d01be0e3438783d2910b02443ce8f9f1f461e943f18884a0ab010c01c80910f421f9c23285a9041e1e7482984bd1f52012c45a93b3297a0cdc7a5953920aa03fc7595055897a222407f8f1f280a1c3c92e4f4bab1a3b540a38eb2893f00e404887a10fce457410790a71f523cdc70f93bf1dee127c82a8f42893f012c0af859528a2434c24f8f4aa1c70c9c04c8fa900723a3c9cb95a51d39219e2318787897a162a193c099064e581c8718327053e1e1c8718327053e219a871c3270132581c7d48099064e0a7c6f780390122414c3d084bd041e1f9cac08464864f026401c90e3064e47e48ac51c1a5be04d28accfa920a64564b0d515f87d603728acc0391f523bdc04896170f393f76afd9644864f438c19380991f5211248ac915f007216d48ae88211fae208c3d380950272042401e81e325e23f7411f833700fe006c06b515f9e86057408481df0b1e446c8af8f46a2b30c9c22495c6a1c702647d4803923f239e2193c0991f5200e4871832701221e8410787e722ba387c9df8ef6864f438c04c8fa9007202443d087e722ba387c0ae83272a85438e04c8fa90072117c6f78e79274a091c8e092c896870a24b104af995f22d0c2f58b449aeb50a47c74bcb80a6456242cd5bd0b0e1e7440c90e2849f518c25d40b984aa093c1b6409990b2026402182791f5202e412b8bcb243a16a46ba907d043e07ac0f4807f0bba03244eb85e513d12f2e021827904ae57fc22f81392be25634a7282891b563b5492b88ff08320e7434d86ab0b8e46846ba907d03d20db408290fc8173216404c80b9179609e43c38fa92cb200e404787a1041e3ea414495398096422c7864bcb84f202e404c88590f0e3ea48288bcb29cb53940a3814d1e35539678681491ee9414670881471c692f2e7d488592b1a04e404c80b904f200e4144804b1e1a3b5492b851311fe1064a728f7903422f2c91980e9047e58243d547879f5200e43c39051243a023c82d85a90f4212f410795df2a6d41461a080431f5200e409c90512bca1e5440d90d988ca118c2d484bd2a71414670881491c851e1e1a08fa90072117c0b195f32bba208c11f82550f4e02248b5808f1c2204ec70088ff0f0e4b1242cc099008609e422f90510212095cae788592bfe021c2d48347243a171c09c86a521b25734b18505184f202e404c88672cbe414413c88671f520a2491cd04f1ee941467d490511c86053471a505180863ea4144804b0072117c7ba953d028620644118ed51f46022498190ff1ef203ec24e9239281d219e22f815d089241441a095f12bba570c12788670086117cb2b8027016e089436785c709aa1a942cc95592c9a036ab2bc0d701be1b4426a86a70b325564b26d0e7083a076a433c15d08920d041f795c31f5200e4af988230112579465c859503b6219c20c90e681330a1404c5645a55a56f47734ebf904a43bcade8f1e8133) (ReplayFast.packedGroup 6 0x1c5e01c85a90e2d560e39b9582abe30ccc19780430445579612382431941570e15295c2abbf183c99755d98212547aa9fc35d06a254fcae382a104c9551e198832f0546551aae7c5e70be62872ae3c333065e170c11155c386620cbc39b816107ed570639782a6924f3f1415d8927060135ee13f82851ab1100e0458d7a86731b042018338ab030aecac055ad854a0fc2ad2c2bb1ba9565e15d8dcaab1b04ec8c3480d80ee01c401644bf897e203229ec53d2b0b049c0b25581857233daabec047054a54faa3fc35106be0cbc19a947eaab30cc419a9584a5bf0114267951e8f8b058c3e247b186b60d7c1988335025e4b7c3d855478e5e0fc2aa1c2892b5930ee1508c3aa5c34b843ce553f86660cbc2e18224aa7b0cc419a8d172a1e370261dc257187554e6022802c8f8b1cdc3e252bba5761e8a995c2d90c1e4caaa9bd2731b0135ee02c8d7aaa1f146409b547182b651c2a66c35106be0442a43c2ad145551fe08880d6a8e3144c3d8543781b20dec06f542ba3e61ccc3285427ab8238c23e8c7d100d906de3e581b6a8433e7c1459651284d505e05a8399286d3cc60a58f30a813521c3ce53c1853e4f0297ec6ad25f950162d185daa7671e8c7f485830a694ea60008094a6f30e34892535b84ce50649a8c5d104414cf609d8ed8a1b34364416532588b2058c21a91b321e94c7601892f5a4764342441c88328114b4e8549344a56f551c41341cb83961e822b9c519032215ca958c473008e41c42d485bd0c5a42ec98e4cdb8e5a336a942d23b0129499e41588530ab90a0e1419266a50314640c88130a4db0644961520180664802698c0b5286d07fe0ff83b31a61499e1c78d30a4cb014491cc49725e948061238fc6a3db14148c8d2b72935096e019825aa31f175433a82470b6211e69928478a0bf01441239417220d415e883905f0c5d3cc638a85349d730294a664d658b3e18626aecc79108652fa5d4c50527e1096e40381218536469a052c25b175251fc0529265024211f46df4b81970202425d4c0a500b247a4052926508fa2ea2437c601092e197c436886f0fba20a48c892a49753096c0908d5d1b72096c09086e50dd21bac05282570d1e17545d484dd1d7e36d26aec61b04b6048430484971a7a1a9434c80a504ae40b415985c72a260a342ea86751b3a35b432f814710da43243ee8005254934268fa961c970300048f2425b80b2022c12d80a504ae00fc93395ff0542546212dcd7b1ae50296090947f014a096c5c08dbe84b72e0412d45fb89de17ea5c0c0a50d4a1a6423e94f3292a172212dc0a5024240b41598d650baa125c142942b1a1219d43ef8db910523afc90b8db4814b048402c947f011635740528d7b1b7902966b98d5d014a51fc0908f1717023e1c12d8d0f1dbd35766ae8121011601646bd902d0566358c01b82851e6135ee22c80410fad35760528eb8896305047ed425ba05a23741689284814b2e0401e80591af63574052825304b6463c2584eb99ae63ae27edc03727513ae6090947f205a237415982d105aa059c94092d30bbe4a148598eb91e763c4c76d8037050a04ec7ed4eb98baa28e41428ef120ae3ae28acc5d509ba2a2288cc5530cb919163228546a18f167c30c869b0b91420627989d0a0af142c6d04fdb812a35b630487a50f3a1f8c4128d6c9e631824a38913a9b431374a70915123f935ce020847d152535b61388009220d254626e80952bb247f20fbc95103ee256a6b0c0ed09cd357e1598d089a63078ca874d07853a0a6c7984d05850e4bc263fc86d10de206c41484650002441a5d4cba918b617cc62e4c3b807e57fa5f6c6a503dd072e3f38466824301647d4902d11ba0b54090818303962fb48f48d5d247258bc1294bed83960484903902d1f5200e402c810923d23574185830d267630ec09c87db8b32077a100cbeb16e217ac5f641cb91ba04840c19351240e40b416a82d100721a3c7ef933b0af607240e5926d040209e4191825b0fb635b468295370a0a130c0a193568fb70a14100c8dd02423f7c0e4926d038a072c2bd868f2676060c9a8902d05aa0b4401c845f007a357411f825b060e407c90083a30fb60fbc1fa83370e1e080468290e12a6d08068ae85b504011f6e8f69159016e58d2090cfa908be00f409087db04ae31fc13c95f52bfe4cf49334c7f8fb6095c090803d272e3ea401c960529ca02543d087e708ca16a4a9092671b8e569c6d547db824240b416a8fa918fe42cc3ed92392c5e4a023edcfa9272e0484a3f902d05661f6c63f937f037242cc16a80391a6131fea3f8fa9205a0acc09087db272e341cb148149050a31fa687c58126b5341e46e902d05aa5524a3f8fa9056604843ed93970072341c0c58d0f1a6302549d98d711ae64a02687c059027253940a4934f1b8a371c86e4d07807206e461dc095276631fa0dcc1492c750486347812104f2341c12b8323084640b401e95ff05aa0b4446e908124da03a407d8fdf0af64e5c0b3803908961db461d86511a6206e42d492b10f99341e7ef857b272e00e4687937f21663584a9b832b1abe341681682d51a0e34149404d61850a04826afd1190a12207c7f490569a1f0484347803d272e117c81682d511ba51fca02942103160a14144902d05aa35846af928082433f7c347902d05aa0b4446e812124da095c15080e9021a))))) (q (q (q (ReplayFast.packedGroup 6 0x3df282ac1071c6a4a84a5441079b5636a4020847d29e6520ca1781071efa04841b1836122f24152925c0bf043909b604780930a12000c3fe826d023d3ffe020813908b2456c7a594e525123ffc87a84cf24ae0234a8180df0832432c8e851cb8a26011426788ff201a072488851b382ce04c28d0cf7b0121456e05a8f4aa2ab014c3a2912f8cde19ac15985d323952a36018805123ca20bc04484dd0a9a44cc0338f0d01f616540af933b03be075c3b8927f150e13ec54650d381520b748b950c58b1a04827bdc28d04fe3d4a7bcc001000a52327b9c03327cd05de3e381769edb00d410787e722b645aa7a8d0f301524c3a79ac601225e3ee2719c6b10b91249e33c892688a336b416f412188a209fc0908f511ed904860908e3308a23cd4a518f789e6b3cd47b98f7b0d02183c0908e3308a2092c01885c30c9609e48aa4f35824238cc2288f351fcf510c3d0820f21413dce0908e33006253442284f0b8c024df2090cfe71eda11f4020846f097a40f42d48451218a3c2c0908f791646482c79a412182423dcc0a48451052e19eca2287a5086218bc7dc84851ef658dc9e350c59fce3db484ac47d0b3212927f3c45129d604842618f729f77130c0a493b326d13d4609083251ee511467a884511eda04847b995af24e63c2a228d5af1e1604847b98fbb08a252547bc44519f523db4ad78f0b02423dcc2288fbb88fa4f6c71944519f523db42288f3521465294a0c8f7b186f19d42ea8691186d1146ad78f0b050e11447b68da708fa38cc12385b10066014407f8e8d80d63eecaf64da78d22129a228c4511c660294746803b0b6e0a1c30381e31fce548c86288191b4b20942f4930088a300ec34882872b5e3c2c6d38da528aa3f9c159882128964254228843f1d1a02ac80080f32495425609096251ee5093e2cc8fde830b11f4ad94121849e3c2c2ca8da71b4a048474681831c66434c0c28f6d1ef64684b188f5129723de20c1d33b0b2a060a0c2c03121a63db48d094d11ea1060e08488dd205a425486d8183030a0dfc15b830ca1a70484746824f1e161654252808b02be369c6d2845921ea46cc7bc939729463d42090c499049e3c2c0af8595024212f42678f6d0072434c719810903ae059c02992daa1a7093c7858121099e3db401c84bd02be165402584631036434a090c24f1e16057c2ca8da71b4a50542a284890a22143c9a08e3324c200c47b690f5086a4e848d98f351ef204849125261809646849308f50a68316540af85450a1e0424a8b95bb27454986a6b949d0f3946861278f0b0b2a3ea47ef8f789da71a3c04c424f849e3a34b4c8ed323423db401c9230a343093c74696991da605a421a847d093238cc8a4c0312bc1093eb4c8ed30276369c6d2824f1eda35cc719803124c1093eb4c8ed302764d143d1892b011606941278e33007a40b446e8059083a059c93f921d20b655240ce926b118616d425e802d22924d041028f34849f093c7a896991da604eca5a9344849f5a64769813b268a1e843f3820f0072117c6d38da5243e4dc490e905b1ef23cd42d484bd0d1e0a848d091812c5e4c54a15921b014e0b4405b824ead3711f4252569982b2144c92b80b5252e164c435569780620a3445a5695a54250a28ffc20523fd44f6009913cad270bf45045691947628fc3128a368e030fbc1fc870107455a3e084815d03a9514ea2987a4ad1b05347ed568b806e0242b44d04b275d5a1e13f8094ad0b0a4cad35683898653aab40d42922034404b3fc6750baa180424b865eacfb14242be817322a559ee33d8ff8aa5754ac1104015803a00540415679ac420b82b3bcb93164e0adab3ac6b5124159ce1af86b509c5072e01c81cb0129557614d82971e4d0c36186955cace300f4a07566f8a2605642a2536589ba15f488d9365289d4a366818149251a212c00087a72611505e28e9416acdb47948a894e0a9d3010405a8159099e4a241eec3dd29d159ae3968860acd31464b015667808240f423786d50b3e1722abac297057255d2099d125026525de2868976a927161ca49566589ae598e35b84cb097550be23e942eacc311f49f2565984ee0644936806127ea02aab2bc6010cee4f7a96dd2db01355946225877cac9b06442ba510d8b224432b12d2dd006a012cb1256478b524102b22d0a720f558ee3978fd8a70316349c056158a1a5852b1bc57b270113962c3850d2166022c81686670cc615c4272932eac6b161c286873702c6151ab18c6810951586601880948b4b08d42d285dcaacb05a495c511381261e943d184311fd2444c31943dd82c602d41ee9256a77b09ecab25153893a13748a993ae9a2302d4a81808d17262c9c5d5803f21963444068810506da0adc0f48223005a1b544b94d11816a2eac36c92c509aa12cc9de4b938d325862593c6b50d421352592c1431a212c8e2e194f287632e4c1d88b2716460ea45924b2787760ebc593546f808651ba075c0e901d6029ab17d02d2bd540ee286914720762472b10d001083a029a2b2c5650925586e2e180470441585e3968fd8ac13050c047560782820a4c04a549180965242508ca1f14220bd4505507b84fe51123f2c7c10fca41eaaffc03d2bfd5816198833502fa054409755ff865e0cd40849636abeb1a8435a832f066a135406f55f3800a3f12aecc03d09aa57627f0c03d1fc1) (ReplayFast.packedGroup 6 0x41be8378e7d27cf05b42bf850522a54d96b4a9364a0df41bca7c950d1c464c2c3ce88250242129c34293e6aa4752a47aa550da0de53e46bf8d7d2b3153e609089390c82388aa70d0870c3141be83794e11e9941be0a493dd1c4623749bf816720de3b0aa70cd7f1b5653769ed8e22a96f1634252461f8c3e52fa84ec509213a42b2a4ec4d327414b262da82472591523642c92ad024120de320883726cb3eac7aa51a3a14e567c9dd85131d85219eb188f552d2a39f4a6e92070c810f2e01a91a30796219c76151a3806a024413c9345027239f4a46812126ca1e4c40c90ff22d6118c23280fb047e12f42d481f523454d967d190eb26ca5242a46c8591cf9219e73e879d0f423e8c3f390eb10ce04821e5c7a10fce0f2c2ca948c87971e843f383cb291b4b747a748eb82da23aa8fbc03923ee48caa2ac9330b323d54254923928971a2c08353dd806a24e440381210f2a402c853930b1e9d451e24c93af22aa135c2469146a0174f747a685870a1a00c44038795214e023c09c900aa7bb01442c3850d006a4f72a15d5bd0f2515e601a80510af23bec2c3850d27b915e62c3850d030e537c48d85790ea249729b2c16711fe3b0a42cc50d10b1468e8d18f24a6834ab473e48378242137432088dd205a129c93f866524251c8640c938e8cbf067c6bf8d7d11ba4dfc25481671d8604ec837865f1e9e2064286938f21e2041c25e872124b9197e41b8f9f0ce64dfc761902d056623740b3906f1e9e13947aa8497220e1754003865f090a046a320c1212682209c32093e6a683206c09084dd08fa3d3488d90f11e9e12f49a08efb0b0249dc9148ec28c8304846bf8d7d08fa3d3401c9365104e206c88d846508c64e3c7a785a9097a041c9a0860f0d0258c477d864b0c92067c29c8640a6cb137424a84750ba64d9413c8f530c1e1a04b18866b0ea619329b2c47d1e9a43bc73e91e50092029c00093652c6212a408386732ae14d9624a816708fa3d349b285931e9d4f9e90b8f548f1300d43c488aaa657183c05482d92656405c33793b38ea61922897c053093244ba822d30b029241129d1c22b005916862d0802c9b3f058c6cf4bcf8a1a1cb49e58547097a2f3a1e3c5b7078d410e34084a29fdb00e48218fec9fc7022c7f1537d814e017c273530fa61e3ca41258e1aa61f090c1238e26901305ac404850b0f72213ca7052e9859a5a0295bc5810a164ada96dd00f2a994ade0b584952a1a59b442780072aa93bbe2d88eeea543116423f52978a124992930c5a103dd497e35886ab0a3d0e0e1c188f2a3db00ccaf651a18d2224b28adc38f1d5944c6083838f1d6541663038c69892a47b25dbc6b10d3a13525dac5e917692ece82c900097632ec46348bb30bc62eda634c5f10bd631a25d8c5f30bce17b45d84fff894e007c22c807f08fd3df61cd802d01ee139a682c0650221303e2ce9020981b3ed41ce80b50a3a0e423f2c7e510d11f6668287d91f6d2fa63f2884a97b3132c26991f28e674b0498a47218e4218e439994b6979f04e482d4bcd8a324b0cb0188e095af183c8ec49f98cde19ac11c85dc92cf0114949847092bb066c4fc494fa76e433a4a3c47d1f55195632a8c5a927300c489943cba91e4c4a1e3c29b03950ef61de83cb079a0f1c60843cb877a2f641e58bcc877b0f041e283bd179d1af616d90bc885b0eb42168ad70d79200637b8719072b20041ca493586f21b4a334c6691f2d0f26197837906d90bbe1e483b718190bb649a82ed12720bbc4a342ed85f20bb44b3493592ba24d4179894e96cb2d945f18b630ab62fa25b2cc0f16c2154c5b24c0f8aaa15645f343a987520f0c1dd8c0e9ef70d541b381109eeb11642dc91de8fa303fc3e84f6f8496090c70b4f5385123dea79bc0472a7d110e14f84429e1b02d494b4ed5808e571a71ac44b2a8d36ae2018d72896f1a34b2040f980b603e2078c0f1096d0e46046925e86530ca41c84183a2621e72037c24b00dd041e0838f53030638d46d5919e9d1f09845044dab820e3dea6d4c58d2d35065623e8685094d060e0c18f6f1b5636a46b98e8f020e3d4c0ca8fff230d21ae2c193c6832b24cc7be8dab03063dbc6d48d731d1e041c7e88f528307060c786810710d63d2c9a287a312561e84107879d104a3b5490e905b007236ac6d49231100e3a3c71a902d11ba10740b3926b0b6a47f479b8f7d015206541568f7b24fe28ca435c1831eea04e4a72915b0a26495c94b886b03063dd42c994e49eeb416c25e84c31eea164cb37506f8b06130c284906f26ae54a442150e5816a4a5c688418383063a3c08390e51eea00e4930879d2341498641295bd21de0482872c1831d1e446c40c8825285249820c1c18308be439409092ff0b1e48f425250e59eea43946b78e34a1cb23749038167024212549b241839b5636a487281831c6943960328f93151b117c23f4107820e3dbc5468e35014a026275cc47f27c92a360838f6f0132041c7b78a8d0242163475c4a8d951a526c95b8f74820f041c78690e51c6a00c4899880702421e543c990a7104a4c2ca548f751efa4a2634494dea0bf00cc82f50e5a9063df4a79847d2832529a82ad2452615041e82a8e8f020e38d487281210b1e53f497484a905663df4339860929f14396546949b1eea209c2be850527e2059c87291d51ef9415682a92619266)) (q (ReplayFast.packedGroup 6 0x1ada458c20104320c5418b823d0046034419780cd019208840f48775152222c427a8b409163115442e876b0a962d3a20ac6e7082a55fa10cc30f040208f418e802304324e6418b484d80e602ac031430f862e08f4187889d109a17cc2f58aa0909b573c50f4317847a0c5c187889d109a196a44ec4110dd208e4abf484d862e0c3c11e837b065e21345108aa70bd22a8a426c6e905a63e5a18bc39f14c20c5c4268a3c90cf25240cc484d84d2293a293c1d302210c5e11e802304020dec1978219062a23244d6865b0dd219042ee85df0c2a583211ec20104ae488c1008215062e008c1bd832f087a2ef454d4023840203441bd832f0b52008c18b8257047a10f45de8527089f30e423f423d8046080412b9222804716a410080d11872213401185a9040208f41048309062a196c374844f0aa21904039957f00c6104c055444f8b522434433423d8402010c2d48201109a08f4250822103d2196c3749610847b08042d4822103d208f42d4839f01a20cbc42e86e90cb60324346876b0a962d3c22789591b3a3ea4083423d840210f42d480d1187256fc18a823c909b29d42f88a12847b0334084822103d255fc374847f2665008e2d482010022008c064884d04420c54064848f01a256fca3985450eda1522100c0d106f60cbca45834928ae22c4064869904020064011848f1192152448b889d109a196ca39830f087a08f4873489d81a222c410080c9091e152418b95bf28e6227248bc0d111620804064848f0a920deca4588c909220d2434e869f28ae0cbc48b831706162ef4b058f94922f0324068884d28e6074c49f85f11346262c27489211331213648a85f111f508061bd83490d320cbc100885c8cbf149c61a8c310bce30ca293c84d14e5113e58b85e3162508061bd83490d3a1a6406480bf019a22c4a2b948b073e0cbc1b089170796190432d8315089e432c030865f1686149c100465f8d1e196a293c65b062a03ec293899c889f0334064837b2916515c05f832f01a20e7c45883490d321a7448b83cb0c82196c18a894d1312113c293c65f0bc617c4293465f97e62c5c1dc8bd2889f0c3c07d865f038e113c056899d933a1a3c083499d8b62385c44c8e708cbf0c543ba868d0a96041c2d88eef1e66052432f49898d1a2d0a4acc959076e0f3457985f1166525664ac83b5160617c45ad4959983a17945c3494d8cb60c543468b43146d25268e0812e8c8308d4320491786c2245c18b8bbd04a6116423f897f109a260248bc02b003e245c11e830f0cb5245e11c85d90d12122c32495f6921b17c42f6894890cf25344da85ef13590e7e1bd840f073e219c1a4465b97622ee46368bb518d5190611d8550873f103c1bd832f01922bb41ce86a3073e432c801456b8a5614a453d452795fa2dcc1e68bba8817149c53985eb167630046208c23185e2f7c61f85290816196c35f856a8a4f288450e8b7717162bdc5ca8b9716d62e24205865b0a4e1ae42b5c3cd159d0e7e1cf837b081e0e7480f8b4908ae0cbc35180b90e121aac4458641047a15ac484c3150d0e506486b456b8cde17621cfc37b081e0e7480f8b4908ae1c24445881701922bb41cf8641204603441848237061e0b442a881a10c9a438c3b9856b121224344c7899d09d626e2486c8d7121a25644c483cd0c52041a486c4eb11852426486890909d6245a616cb4f0242370c6e88c0d853a1c548894b4f969e368c0a38d42969f05240a68d349693071c0e68aed881e2bb487c8fb495db12246064aeb881e0e72574cae915d62d1c2ad8b4e95d715642aa8b4895d32bac574855315d9309603080a696cf018416880ac961f02fc06680d10aa2231445f88c7111313a446148678d360e72292c83113ca14944f0483193de2a0c2938a968e430a4c14e8f648cbf2c4458c8525161d19060f490148af34744a454551819a531a1e5c22f2745016e2bc8f4d0c823d3c1e5812100b6388c32f8efb23963b0c28585508c830f2c090850500b6388c32f85511df515e602d8e23079604842bc8d6f1e9d15e632f8efb0b2a129422f805b08fd0f2e02d8e230c823d342bc865f1df619047a693031d86016c71193d107963d3a2bcc7210af23d3a390c6411e9a016c71192dd1032209484395228c83197c77d89771e9e016c71193031d8614242a8c05128a9016e02d865f1df650bc7a692071cfa15443908f928aa3016c32f8efb285e3d3401c8f4f0986118c40f88230fce3fa43d3805b0cbe3beca178f4d098600e42c792071cfa4c0c76185090286126443388310a660254311810680b7016c32f8efb02121904043405b8242197c77d8d7f1afa016c01f825904a219042a8936b08660adc73e817f1d86142c255868b0d0a041ca088f548aa3237473e864100b60944090865f1df61664255868b0d0a041c7aa85df0baa5044616855116cd016e02d865f1df61904498405b80b239f403a805b0242139c26e9365056230945ed4837821259c20dbc169111206da32fc65f1e9a35fc6be8837024224e47118d73268120de8378f4f2cc2402c711465f8cbe4f74711465fa91a39f46bf8d7d0cbe20dc32081071526435401f8f248cbf41bc7a7948d1cfa161c8d188270cbd5236837948d1e9d1c8632094df210e014c3458f55020e441c4128720a0df41bca6e847d24e63d3282ac03120a941be83794b70241) (q (ReplayFast.packedGroup 6 0xe541a080bf019a01dc36b837b03da17221fdc023017e03343b0877501a21b341f183d707ce0e941bd88a707f622a451e8a3105da13ac3758a32868f09fc1428f2886570a1419542ed8822245c9a1407781a201da172c03f068d08be14082e4837306e4b164219851a589a03bc37b0882074c08882ed00460f9c1f283e30a52156422081d3045e01dc1eb80cd017e0d042a9821928ee277c0a4832b053658b22acca3f13b214ac5184553814a01647df90008a530bb4538802307ce0f8c1768a2f0aa60bb401183e30a5228ba220c6cd00460f8c20a802307ca0f9c08a84408aa718ac53b44418d9a0bb401183e714de29dc294862b08822a7a294c22f00ee008c1a0962885db1b3417645258dd2196a220c4f514f90bb603b802307c60dec226844b02220d0403e807305da0e7c20aca35147a13d451842ed804610ec22587610eea196c0d6c023068a02fc06683e307ae0f9c19786e9113a55fc11a840b082a1c344b9864105da06b220ac4912849102e247848900590fee1fd8a27080a28aa1fdca27147628fc51e8a410cb21ae4567422f8b2608ba1cfc27f05c907b622e832f2afe432c0f6802c872b123c2a4434784a20882117c02307ca0f9c068854a84030d040f78550839b0da47e5414fa67a3c4208ac56b0a49038e204880080ef008c1f383e314ad008e011837b00ee0d8422b81d301c60344115822f019a02fc3668115005a231446a84f5117904560128b0e81c70dec011807706c2115c0e681c703a60e7c068841501c61b4c3aa80cd017e51dc08a805b0402053c0a08ec88403016c2c589a3028214a208ac36108ae071c0e681e90ed61d9c3aa81d3022a053c1a382010aed0d1e22094771ac204841da8867288e2b420a7c54d1ac2102a08ac36106d208dc1fd88c5268622fc27a88d681c710541bd802300ee0d8422b81cd038e074c1cf80d10a96053ca2b875b0ee251dc1ca80e3068e15ac08a434783d20d841b4823707f60d1a08ac44107723b4408a89f513e20bcc5004441941e297c1798a4281c70dec011807706c2115c0f481cd03a603442a58369073e016c07183b9068e245c11d86710ad6299452f8a430cb23d8a1cac37b004601dc1b08457073e071c0e681d301a2152c20a8a63072a20c4220439580ee053ca2b81e90ee20e5451144418a5204545024395817e033403b836911b62364554802d05e6245c528414f872a053c1cf8a6106f6008c03b836108ae074c1cf84f514b9053e1ca837b004601dc1b0845703a610540e385590a561afc1dc8441111a1f0c0d2814f022a154c4ff455986f6008c03b836108ae074c54b8559072914a6a3b8ec6872b0344541837b004601dc1b08457039a074c068854b14f610541bd802300ee0d8422b81cd038e0e7c0688529072a2da460d8115077251dc7684395882a14a41bd802300ee0d8422b81c7073e034435c83950bd61b141dc805b0496042471846c581a225bc4b68641183111061dc86c4872b2d7c5c28407022a0ee437b83950d891056366802300ee0dec1b08457039a074c0688a0713c9080649085150ae901de36680c9017e1104011820106f6097c803807700e201f4102821b920624140164201819211044dc80c914ea1104100841306ca267420a839f0436405c47d884d06f6522c10680d1068d23ee48a891111f5086e1bd86d72916086c9558a7501921104068846f127e40947ec917894eb1104064837b0da61dac53c8a7513d929e610a90170479281e50389e08d771aec35f8b5a94eb27ac2f689e6940f13d44f6493f927e2cea4dcc9e713da17c44eb44418402104c1cf813928ee0dec0688023082a267422081d30eea1db409c90892c7e19bc4dc918b25561932220c1390402104c4ce841500460e7c068844128ee42242a593110e5a1dac33789b9855a3d2c503828b028229d44dc81471d5129d60a38eb4940f016c14089b91dae04ec78749b98cee2f1a486c1eb0d6d0d1e1a380bf019a0cbc2a895890912122c463890c8ad704e42b588309347053402d4441888208022acc4f51559154e27a8a028817102c2ac8a070aa627f2433d099024115662aa8559151d08061bd802308ae55fc1cf81c7039a51dc0e986e50dd61054068820110ce152c39682ad1ea62b42100d5690dca1bac100499d882a008c1cf80d106f6104444e84572afe074c0e381cd0dd61b94ab4947705c226744338200933b152c988876b0cd5266605382de931700c44c4c28922fd2566209819c922f104411b957e8403245c5748201071e347210cc1c70431253614489d8922f2cac59984f5165d242634884a89163051c0a08eac844307a4110486790ce2c946d14867829a050468c475f822210fe129924288172a64543855b13fd0c5e37286e70eed008e3668022862b196c110916f0ba108f611e830f15fa179c57f430f8be62d4a11ecb0116b217a45aa42198826219a100c57715d20482011c2011162083410c823d1212032448b80d104321dac2a5875f0d1a115421f831504020dec05f830f062e08f4011839f022202940398949203242240cc957f15f21bacab48ae909ea30b218ac91701920c3c10c8315047a03444a6873b12b21dac2054959840222c42ce89591f660dec4c4494d929a08624c4c4550221256611d85dc929b1d7c53c493f95ee17ac59b49178eea0862486c4bb0e1a) (ReplayFast.packedGroup 6 0x7b41ad868506ba0b8481681d30a52080465e4529a946074a220c68503da074c1ad835d05c240b405582c30882400400786730c0e0cc42948cbd191e32bc64b926d20f65024659452986ba181c1ad82e106a20d7c19890e90f4a1e7421885851f6e16a423c95970576348c93694a12b4911e6199832f144e0c04aa082aa8883061c0be8d1b1a42323c68b836f893614148f142c383da0d6c342835d05c240b435786b30c32074c0458bb30a06144c1618d21191e0c3c87442c383da0d6c342835d05c202ac35786b30c32022c5d982c30a260d7c286819d2002003c81681d3065e0cd41b781c701ad10262d887d886df181c9c98331065e0ab41d88ca7024243a4643879c85870d6c289835f0a1a057c0ce4201892e4a8a0e9c68503a618246cc41d383da1a141ae835b03a60b8481641d39942074c342867306ba0d4413282011ab257946cc833908f108066cc82011b2618bca55885e840300c476a8fef1b01074e0e9868b1b25074e2d4835d06a216c42d78d591b0253cc13281d283db1a141b7868503da1a2c66b8d992d02364a0f6c35d06b61a141a8835f03da08043458ddc84031a14220958106ba0d6c173852883db19cc34282c3088207b4100958106ba0d6c17384090a531754525440986ba0d6c173852908120bb62d482ec8a53186c35986a10b9235dc12185b116f1080622081ed05860d741ad868505ce56043428cf70baa2dec5e2824319a210242d4864319e259fc947886c83db0b0c1ae835b0d0a0b9c0f6824b06de282a0f6c1ed0d1632da0f6c2c30d0a19cc0f68529197a0804300862f10be21a47d187a71f9e00040484529ab021bca0f6ccf7191207b44558f9b1f71110634286a888770aac51342c38d0a0d441ae826504be00fc1ad82e70d420ccc19a82c3094201d403e88f306de231452784fb138d0ce62ea8d9885870b0c1ae868506b60b9c19c836fab0236641668cd686730d441ae825f0d0a1aa419c8bc118022ffc109843a86730e940f8832f0ee21d8c3ab876f17ee2fe46028c0317f60dbc19c42c38d160b0a21dc5e317f910564b189650fad0b0e1a8835d04ca097c01f86b30d420b0c23e85c71022471a161c6850d520d441ae825f06b60b9c1618213082a366466b85d5059a2f1220ac2130d0a560451342c38ce61a1411f835106ba0994a7982c31b323604aea8d92858753cc21d82c32baa105221dd4f306ba0d6c1a8835f1bba36f42d78a7085870b0c66f4415858633c2204c03f2a410fee19783351fc10f9e30387ec868f16a4af8430faaa21e72161c05309320b0c97342ed9f6e217c4348fa31fe61e9c7bc93e284d34a9c3d242018b5216c42d78c9d03a632aa0f6c5a90b6216bc6688cdf03a7011ca9041d18496470a0d6ca21143a178c50d407380ba020a011c023068201ca08ac47d0b9901ce068807300464e5422586cd07c60f941f38115068e1052066c5191a6101deb1f938480e706b40f6826900ee14ac03987610046034436683e307ae0e940e98629028603345c285f31835033610086b918a6033467a8c4d1006227444981d1180d0806400840918a617cc5d241d396da17cc5f041ad86f6008c21d832f177a07b413480770a56034453f802306f60fec0f6826900ee01cc3b080d107ae0e942958143150a3054066c4090cae33d4402933680ef008c21d844b01a201dc1f3837b035a26344c781d31746085406680bf079655fc12e86a500e208020e9c02307ce03440d686cd18a217cc03941ad80e6008c36683d707ce06b460f81d30be62e1a0e9c02307ce0f5c0d6837b07f6305a0d6c761004610ec36683e7035a31dc0e9957f0dd613ac62f41d386d2008c1f389bb137a0f8c5fa837b019a02fc1768440835b01cc13481ed0ec21dd4011843b0896074c1d284090df206b439f88931006050c67a41ad8d9a008c1f386590cae0c3c11f81ad18122274639430f80460f9c1bd8aa5065e22745de8b7c80e709a40f6877501a21b3401183e700e631d42958c4e80e709a40f68775004603441f3837b00e60c3c2958b9f07f63082187c775177e0fec61e40738046074c068877504d207b43b0843b08960dec11f81110bd60c3c2958c2100e6312a187c23f0ec21dd4011843b0896074c0d642698eea008c36683e307ca0f5c1bd85530a522c541878269163d0c3e01183e50eea0dec366852916b222741878aff07f62ce2294c37b00460f941f186cd0a522c5c2f98aef07f62c32294c52906f6008c1d283e707ae0f9436680d10eea154c2ac856b16060fec59e45598dee18a438c86bb0d722d12294c37b00460f5c1f283e30d9a1dd42a98529047e15642f982691642227411e456b847e1d843ba80230876112c0e986cd07ca0f9c0d68b5a8ab317cc58b4529910e419c197837b00460f9c1eb83e507c61b3421d87750ec2154c2ac852916362bbc2049337177a195c589455996062d745de84090df21cfc32b8b568a53221c833837b00460f5c1f286cd0eea1d842a98559160a14a42049337113a195c57e455986f6008c1f283fb13bd154e5988b330be62bcc1fd8b288a5309a4578444184d2302a0d6c02307ce0dec2f985eb187a31c4088807380e606b21fdc07d0a4d07b61fd802308960d041a3802306821dd421d81d301a201dc36b83e307ca0f9c1bd963f02224e140f686a50b9107b601183e707ca)))) (q (q (ReplayFast.packedGroup 6 0x29423e8e4d17963ab2168c7d11d6a1a3c15082d11be6029459182571c9a3ab418e8323007250a4208882723ba455a168c2a10d1e340467e83151c9a0b44756832b8b862f648be431580620a843e88eb50d1e423c3d6820f22d608fc1958ead248e011c2e183148657423c3d5881b214e00c43ef88ab268a119419585a91aad0c5636683148fbf550c75547d1900239343ef8ea7100637cca418fdf1d5a45743e888191d5e20942c390ef1d612006347880090071f7c75382470066183c34787f51c9a20069958fde8feb0144a5680688fbf489c75682d10fbe1f4475747df8542585a3e8ce4d098643c440c882521de3afc75842d185421a3c6808cfd014a37cc90d86f905a20b6475a8c811d5e55dc75890b306da110c755908902ca2532195c279007242247578139067e0caa3e1c27f2be646ea3b3c039028614249ab47558e2a4f5a37cd00100be0c7490d80b88d53275c4f582fd13b90c0e1a080430605197e20e950882eb06a407281748b9f04940e140f781ee4e32295c0050129105606c80dd068205921adc4850afa4dca0e7c1cf095104563048497107501ee1a3807503a657aa03ac1150ca61aa435986a1068e1be42e681d300ea176c32f40758a5608fc1ad81150ca60d7419c80a505d21aa437c85cf00ea01ec3aa82cd0baa10523aaccd10e1b0a1468f452b822a194c35486b30d420d1c37c85cd03a60d4429545cf8df20d1c19c80a519be04546b191230fbe20a4a1441158df2074c08a861b068e1acc350835d06a2173c56a88f30bba2a6a08ac115068e1c346de8339014a337c0e98db7187653dc30794df1ac634e46d7803726121cfe8f3879c8e1b045419c80a51d7e026208ac339022a02941a386f90e1a36f467b8dd521de1bdc6bb470d86720d1c35086b528a2576237cc347067230ec12b803f2a31045619c8347022a351469c80a51992026461d90ef1a4a1bde413881b22b904561af8339014a0d6c0d0834706620cd408a8db319da00e49188d1b2ab22524a6d953c822b0ce4052834703a61acc350835d0dee4ab466f8cf70132177461d8fdf0c1e19ac08a93b28def4ab419c80a5068e337c67b8fab01310d1e0e99481068d1b4e0b689d48d8b0a6c9e346bb9f4a5242220c2852c310d1e1a384408cb304ec0b489d488830d741af81d300c61acc2ee86a106a223cc22c84410fae234446685e711a91956025828523363f922acc2630b92196a1a3c3390ab20d1c49982d903a61acc1ae85dd0ce2195405584a902ce074c336848d0bfe19c41ad835f06620cd42bd856d0ec206741908135047e04e43e88d4118d2351232ac1d3195e325c2549001015601240b3856d19660ece282966c868f1564045845903a61a841a886b506be1aa41d984a9094e53344798921068e1f5c0248655195e325c65e85d5220e209c422865918ba13742c68cb28cb3163465984dd1a0613e456d46579546420454446558d420d4447986a903a600c432a86591b9519562bd86a903a6195c9858d510baa441c41588530caa16346a24655892e141426e8c690caa157232cc5d51f8e2a8c2f98aa08caf00c43ce87a1104a083ca54908b1aa115ae8ea88268ab34e5c19c44418d660d742ee86a106a223cc0e9804704c6127c1a3c47d06ba0d44023846d04c6156219cc34719421a841a888f30d660ce46ac835d0bba074c2b5924f0882235c320c5e711a515ae3208d8100720ecc694835b06be0cc419a8cd72462014c685856b12921eac09c914e876716641d943478c82360419c8d5906ba0d4403286571b261aec69486592b8635f41448265068e1e2232cc6410672356402186588d770ce46ac86411b020cc435d8d8724ae342c09d93bb0f42083c7de921d047e0d1a35dc6412a6d195e19c8d5900860ce46ac864100ca186c32b467dac2a1e5232ccd871b02413c09c95f48caf0d741a882652a31190619c8d590c823cdc6c98ca1008e181c1a8835d04ca54840e984a7095211a432b933b0b1e361c6348d8e8caf0cbc19a94cd01b9190623e81d3094d15ae24c8331066a48cc04d95651a16059ca878d8e86730ce40e9948103e2074c35986a106ba0d4412f85dd0b9a14aa1d9c1d309510ce61ae81f106a2097419c86b30d421ad41af95e50ad617242e68647076611a4479892115b232841a8835f0b32163469481111b1e03fc26e8aba87671a8435985c90c360d741a8825d03a60cc419785db093e1aa43298b7f17062e445ca86c10dee0ecc33e8719107e21da2edc6a1271515ae1ae81f106a209742acc1d30d661a841ae835111e6154e2ee865a86731acc1ae85dd0d420d440f8835d04be1acc19c85c903a614ae479865a86730d440f8835d04be074c35986a11af614ac2a985590b9a360432585b50c1e0ce45f5455983a61a841a8847d11e6127a2a9c6b306ba1772295c1f11af6078c1a8835d04be579494381d316ea0d743258b710c1e5014294c5e116e5074e345869103a614a41468d928a5309fc0e9c69103a5080643f88aa83a71a2c0e941ed85c202aa0e9c2010d0a376c0e981ed0ce61acc1ae85db0baa11e465b902d119e0acc92787f51ae111e601894d08883022c02c803d119e1f5a161c57f289d08060f6835b0d0a0d74170902d03a619cc80080ab001e059c1618441040232bcacb90e90f4a10c42c28fb70b5211e2100c5090286) (q (ReplayFast.packedGroup 6 0x7cc4a2893b03f224da1dcc173058d0ede1db88fd0772254a1dbc3cd076e240249ec45d127926de22e845914c926ce146827f1eb525a6146896892b718944ad4981851a291a4b4c2851e7907de146941c83eb26ac31589b683e707dc0f981f512d10b3654182cd057639fa49ec981204224f24d4c9b30bda26a24c1c6c90b9925fe4bf85e313052bce85c853095df050c7674aed893200121e9c38f07a5226e22d88d709f613bc44d93b911852ba602991f691c700c44714adba3c24faa56bc0951fd614ca56ac6cf0b8d2b3e26187669537002c0048f9f1f462a6a1dfcb07077e2c2a486c163121920463078810955b0a84a3645438a8603542a34aa581b655cc06b4aa38d161c6a441c04306820a940ae8882953705a4a2d4a998096311a54bc24b24b52a3e7228deb21e6389a543ca43202e19aa542c51727f52a0e7ae82b91d3129feb498a3a8b4311742d0474d8bba177c2d1874d0cdd29f6366894b01b929e6a4d95e3105d29de24b9104938f0e144e34a75884619cc17e8a1094cb1b242e34a6384fe3c0a530c5192c9914de23486d50a6e135625984d494bb104c20880aa8f230394200879094af15044a0431186fe0c4422b4a5186ee0f8c22b4a4f8a1a151a525d24d0159290e33582390cdd28fe2e1864a8b4b16942ee845d005928be26484d12105283e7c085b11e7121c621481471fed001614b82b92aea181c002800104e23e744384a0ba05a08b4a6c4a07808211ba4b9c60f270e25cc85d8fe2940b130c9ec4905851e0c92073c0e7120a1c6a4e3c22d0cbd241634586911bee38041468673100a1a14701483fa1ea40342398f98872b00e49f140e79926323c09c82c7110a051c6fc883f01ce3804152868b00ef1cdc03b40e7920a0e546fd80392b2237dc07384bd24b2119a073c29f0682010c9d380df2b8a039c1ed821c920b21bc1ca8dfb1926323c2d48905097a13444ce94c91c0126f60f09540933b0a9468449058b520d0402193a701be0c0c07383da907f37e41ca8dfb1bea16d41ca8dfb0072119441187a7133a324c6478fa91c021a3c1518d15107e24121cac2c71926323c22c90f5099e0e542d4909f1c0237fc9568ddf011615244dd8df505365a2c3d2879d08622094a4291e51c0600240248fc9048643cc6fb49bba1ea21bc88745498a221bf42a443958e6e133c1ca932480ef4e1441f8076937314442a4499da88637da486c3412b8a2352391c7230e6a45f42e184cb121a23524c7c341054a0fe22cbc59728bd26363f195da92df1134886496da832309a4b2d101242d19962ef8665047640024b1c5d521b252a24a6d0bb25391a0e3419330929342ec2638ffd23b1245e1ab8353034107161a98357038a04940ce491187e22f5402d49058e6e01da481d15f01b123ee02284cf07b923669608ad691ab0a94a3748d18da21352466c36106a6099245ec60705024b8a45ac50d28c9229e42287fd263614c244ec5052ba5224e28c8130910f17a42f292ec90ff02e419042d18c020b4243bc1590a2623fc78681a090eb4be48c5486f816e010c0b183410992037a433c515092520fe246922d24e10b962c48bce858f0b94163827f1d510b96172886e85db1a1486142e585da3ab41728e4d107e3ad4340860f095b00e4256483f85ca39341638fd11d511916b10819c8a731a04af542e590ce0bb475682c71d5247ec75385391fa63ad433c82bb0de637cc81688dd05ca4dba29cc2c71d5220fc1638ea905da3ab48fd8ea7054a3aac04588671a0233f481688dd2d0a3abc32286810c1e58c432485392149191620e82b305da3ab401c82c71d6a4a7c6b6819d012a537c2c3850d02721912437ceb305da3ab41638ea9259e25546f982b3057240b4726486785da55ec756484d85722552418c67b2a210bb667e8d0110623acc1638ea9294637cc6b98e4d0cf60bb4a794831858e3aa468088311b5620fe8cf8df290630b1c7548e4d10623f4475a4831858e3aa4340860f106237cca798b230b524824753483b898e3dd2418ce4d058e3aa43fac24b00621fd2408c6810cdd20162ea82bb10dd200e2829139078a14b23efc8751f8912b68f393828597181c1459096858f0b1c75982cb1d4e12b414d8fa91d5a11f46f987c9806e469c91244ad85963a9c1638eb3095a37cc0528e4d00a60a6c3e48ead290653cc75a85a90fa3180433a90568f930b1c7d48eb28f1b0a6c45544ad85963a9c1638eb3231e529475a42d18cea4baa165c2c71d660b2c75a8607051a1a2467d8cff1f523ab4a418df309520b4472682d9015243cc055805f0b1a0d3e0ce84210ce219bc18ac5a30bb90b4601888ab093222d43ce887d01fa04047d1882505920b141a792b921de1f22165c2c71d6619d43008d0119fa175416582d11c9a02946f9910305661a4437c42d185960b1c7598653012e0264756804726b60a34163809701323ab416580530baa441c5ee882708fa429c4558df285970b1c759829f1d560b2c9748e4c85970b1c7598675014a37cc01893f9272e3aba163c3151be60b44753828503c60b1c9648eac858f0b4475381e3050a1f4475a8609062a37cc019868f1a0233ec67f8cfd048e0144a54905f104e20bc07d810101fa1f4c3ee8045227647b40fd878d05960b1c2d48337015e02c487a80d7095a59240b2431585a23a9ca4a87d11d6a) (ReplayFast.packedGroup 6 0x124a4ccce77014a38724cbce75014a386a4cac2a326c1264e2ff81e3230602bc09b896921f5261e2618e80930b4ddc0b385769307057cb35497f851a51124bec45900b521ee43d944292f7137c3ff41f9849607e2320c5890c81258670c85b11c79257e265889e92b7374c661494daada4b5243cc5af10f1250e2e9949e927b145c24949198d0e4c9a489c5170c2e124a480c60f231523f628292d72c2523d6281913491df1c5448c48ed897a3cc2474c0b51e1a0e4246fd04b2571236e0a5813f1bf1235e14f96008c7b03441114017802e18f22a4c0170a91234e00b894c919f005ca6248cb802e4512463c0172cb903de00b80f6901b005c40643cb802e0f2a462c0172739154600b85508af3005c2bc48c3802e3f8a45fc0171ef922ee00b922a8acb005c2b248b7802e577a459c017249d22b600b91de819f005c06747d7802e1f5a37ec0170df922a600b932e914b005c9a14391802e0e4244fc017247d226e00b8fcc9113005c9064217802e085a249c017092502f600b80bc8423005c108402d802e00b2391c143058d193e15287230c9d1f0e85387dd0f85008e011912a90f3130c230475b8b6a0a641b94757a11242d238dd35d08c1177611d85dc8c9b0adc895464192021512314d5a910f1178e23a85e309f9189e44586708adf107482682e687431c2c1d0449f8dd257220bbc50902ed122e0a68f0689131434986445d8b86194222dd407058d11660a690c080470414011442d802e02d4a9c441582a251da1f2d137207905ce0b9849d028648ba1f1c57b07af19cc25443b780a612648a0800324610ddea7392288477005c11a823b00590d8e00b841f2cb90d0e54e85f1154d0be65c69017093d089628290de83f3090c71041f5827607ce8c29564805741b446f82c6804b00c42b79618802f07cc012802b002e1da432041f38056005c3b288d6804b00ac00b87530ed20094467402b8952005c3b1889a80530d641b28456804b117401285d8803f0a2402d401783f2005c00f822500fe07cc463802b00521dbc0fa82f91112250c2f2899e85f307e400b801f044a01fc014944d117d00a601488d6805707cc467845d0d0a1762014c2f903f208940158029002e007c462807f118e13bc46142f983f2005c00f8225010612840f94225a54222ea0f9c22503e60be4366877885f312a40fc87590829089624581f306860f8c32683d7005212241f2813505f22c0422688db044a227c781813b1d950d0e38d81f306ee2c0422b836300460d0a17cc1f9114a07cc0fc83b706ee2c0424588d305f222a41f192ab0c920ab220ac8a511a617cc46b41f391a610540f988d6882b07e42f988a486e700e493a434383f2005c7ff41f58d92005c00f834283e707e4580848b06e61934a7889b703ea12a40f98f2d0ee60eda1b9c48b06e6260c3248414804b122c00b8025003e00a452185a50cd5105658082aa876f229446982fd116d0dce0fc802b002e088c364801f094e4a841a1cba100fd089646986291151085637286e70ef107e63ab8459094e11fc22d8757095216342708373045a129c2168b0100fa085412f838703f2235c2f3899509e623ba0fcc9b503f2265a10ac757094e01f43138373045a10b486184a90b322c04245845d08b2005c00f8029115a4e1c6d6866b0e8626643ac83b70eb6193411282152012518420a422588ba00ac00b845b044a471c1a148ada9b20b8a1dbc7570c4e0dcc116842d0ef20edc3adc2130eb622b21dbc373045a007c580841f13320b7c492888b0dce1d5c253807d11b6430c254859909161224014864d116604d41db9089122522ce12c8459002e05940c586bd2cee547a1dbc48900520edc09a8107211218a447e48ad936226d42f189aa8eb726a42f085e71359189e3ab84a906e608b42168b01091610443b0866b05c110b622e85dc86e71d5c24583730cde10b446988cf0bc2232c31385e711ad0dce1b987610eb6226a216c45d1f290dce46d8757116e23a41b9875909510dce45688d305ea0ffc245845d11ae0dcc810866c86e70dcc38388b3085a232ca7d85e7119d23a64968757847e116c345875709421634270876f11ae1dbc22e8459127a25f4275897b201225fa472c35706ce09923abc95b11ca1d5c4d748e591da252c47a88e912be239247ac8f512be13c44c348f5932613dc4c248ed91da25844c984fb133523b647688f509de23a24d7c48908b613844d2c92101ea15d24adc95b0949258627984f11349257e27684e911d91d5e3ab889b8056005c00f8029113623124adc07d2541189e245845d08b2260c36482130c9a171a0fac1f512c2256c4af41f583ea18a431389ae96031a4422c95eb08ba2c0481088cf0d22234c12b85e70bc2235c4c188ca9603229458088d70be61a444694b0380ca57aa580c8a508b2005c00f869111a6129c23f807f17421b242f788ca9307117422c89829277051449d4afd87f6573254dc1a51b2d282e09d8a9a916b0294505459782c2165a433c45b10cd149e151943a8803162445a4175880205d2292c6e50a490f0e1c0852685df0f0c1774af9892a564a57bc50d2925119601c8464940f11f45034a838276494a532c49922a9254e085956e928b3e7c97d493b9fe6508249bc0611ff524062c4903a91e31b94a9940bb891a02ea1e6d5ff206507e627988f083e7))) (q (ReplayFast.packedGroup 6 0x183415a4c35a1da1e748644c33851a30c63f6848517a930be267958a985b1eccafc4c27807e0adc03f40bf8a464af2009c0bf0025308e36c84d501b130863b4942c8813090c2044c1fa9864e9a5fbc44508720db25d9c14327ee000c5d9403b80762fda4c1c50d1305054e0a981da95a70e345694c1d8b5e0dca60dc1092825306626183ba982f059c8244c15914e429c9904a8b93a62a2c27984ed154e252c5404c138baa137462d4c11806e51ea607c72d148a59aa605c167106d302613f959c95df2bbc7b581411db12bbe0a68aee97eb05645fa4c07a1da2062602c15713d5300e146888e98034ea48f24847a3ca211c22c4bff8cea4fe25fec843127922c609d88b11d9d2fee05a958910e10c0e0b1830282b7144c0ad88ff1e1a53fc9624bf98b0252c25fbc5b7279e4af25bec36b16f92fd687c8f0d2a2e06825f9c49523212fc61af835d00c61f5a4a1c9430ab92fae261916121dd2f8624d93bc97bf54b4421435b80a612548778225108e0d6a5cac27f17292f762d88de297b349fc9be46698cd21de2447d499115515ae2b5921687370e6c44780de97ab05349ff845897a71a7c7194bcf81fe22625a6c60128112cd6aa78827242d01ce80b8c0f00e52c7e282886a963b052463e4b0f893a0012582c5b11e752bfe0b493ec95eb0a5c121932891a7134426488d295e308fca954a9f88522952542c6cd1296088a2e2c7391282171483847d98b62090c33d80370fb111862d784c32a4e118222ec2a108b9131e1758347054211cc2e184c723e529d677c81491e8929ae2e1948a94b71f4ca3e91ec94ab0aec13f89298f8624a21e9c28907a5294e0ab8b4c80ef0a8c03b46bb8d7622aa179ca1114a629d41794a5394d60bc45264a45891a144428793fb0c9128a6144878892c728a47da808d092517b6aa585ec916719e494d4871a8e22c123e2c49712c506de09d81b680ef1f1403b474d85021d32402cb0f1b19193eabe864e839b0d740e647f19166480a216c6872b410cb6046842c81630cb405844e589ca537a03bc16300ed08be30d822e8f230a4c438474d8cee2012349c3610e9919be1b88790839b0d9c0e642df86d20d9416f849e85e70bcc52244e386b20da413244bb881612ea07bc0f709c514561e08e951e2605a476d43c1877239940b58e54876b145454243af807e115c4b8869287570eac1e083b514b50eae51583ab14590e9e1d783a685eb0bd459a8aff05e22c7a17ac66f05ea0bcc57a466f95e20bf458e45ed91161fc47da43bb8072361209ac0b5235e04d2098c0b502610ebe1dd83af14a90eee52983bb14b50d0e2f683430be617bc54f442180865484111802703d2035ca819234883b108420e866e826346bc09842ef87522f541778c11075e304a1d4c42307522f525e5c0b50086439406f47a98eda1d845439388813b0ae404e471b89861c6a04ec04b093a45ac3d4809c94531c2c1ce43a7945228ac1d38a2c978f00247b94bc58f42083c8b54bc1a29622aa5dfc72f0ef92ef6a19930897772cf432447b7828614243db426f83c609ec1374bb980963f92322c645014d2ed6284886a85871e8c7f4892b0f3a20d40a4816d093a0b0c6814bb3800e48ba5d8c03d16812e9683090110ef12e8e2149262858749ac1614b9f807a4dac07c4b97850a39c41498e6e8ca30a9c3284b959ef20242081c043068205740818c488c9b057c084803f0a2602d4a068f0d2a0619325c8c14d1fb63fac89c4b8d829a050c72944c5a2a2479225fc4c5097d25be2da83728cff19fc397896e97170f2c12f4b898a12050c9ba4b87928a1e725c2c51311852e0e024949696ff00fc0848dd902a2503c0bf8d1096fb00f4afe43b982da0ee25b8c05316e125ce4618511120219fc2dd85c112e52dee0a1909c96f3051c8c34b77854a2c54013946e96e705f420a4b71ab5246625b6c03724612dae018817296d31cfc8dc4b5fac124c241634b5d892a13742be944e900715f44014b5ba22a41c25acc49525052d5e854961890d705244354b55a8ea497c28f869f0b992d4e1ae901708a10be612f82f8969302dc05a851e9683023405a802c88a311443364b3d811a4a54249494d848e3cb2062cf6f00b5030e0f58043011624dcac482230aa2030c062894c8bdb287c50d85ed14412cee3a2858d0ae92ce61b090171b592cde2e18fd29667183c1528a3e96633e449818eea965f44548e64b2b811a02d41758347008e0a7c1a08b132b1216f499f426d8f72429c0a1826c9653050c073401f84fe007a592c27f1c551e7e018879e938f076c0ef89c7063d2c8613f805a9497231c5254b1b899e48a258bc29f2bb92c561a0815d18b12c4ea0b91152a09193e8be84d3099647d42e1864e961f05240a38f76961b59e48004b0789a249c2582c86f2a0a505ca8a4b01899e23ec914462d899e42ec97791d88a93133c2a489ba8b13143424485890e621bac813440f8e6e058c152834107ee0fe420783a28b5b1c4c2d6862c936f09242158304933f0a944cf49018cfe24023a5c74b225d24f62849562898f131c8be401380264ec23f0c6131279198630486608b4b08ec2d246f1896a1382377c6f10dde1f824dac91d0912059c26b9689257126c613c80928c4f189c09b49af88925a3a4d6ce21014a39ea4d5c4f317e126a62d48464933f19fc9e6499b8a22) (q (ReplayFast.packedGroup 6 0x366c7b18b130b0605246c74b5188fa005612b8087002a284a476c46f2d2a23b479f932d0f3a3e8c5a895fb1f052d4679f85830292172c2d889e7181a055c7b848ed811a5a54a798a07125e12f42978f63251a3d9c8638ba48a5f11f46d3446f88de23b42974b4b96a23d5a476cdaf255a421c714452fad2a11bc7168f5d160241547b1446f811a14bc476846f169636bc71c8cad16a3144cb4c88710c2a124a5a5c52f11da11bc0a49055051a181ca22879d113a38ec60b8b1b8a32580c4bfc58d082111be34480b5011a0d1c47086a12d3211bc1468bcf2bde32c4049849900a64ab43ce90ed1c8220948f38503122611dc30a966488df5a6435080430b06052482a828d288a1e743d188251fd211bc4bf844f0b5216f46068ca90932014c23b90ed09ae509c4c6c0b5011a1464489966292ff51143d18fe90b0612f4265886b1e62509c654889e88df11bc25184bd251a3cc486248edad2a23b46d78e3e91db5a5447088ed1b5e2c6c72248edad2a160c0a490551c6e0a7460694450b521e8c61c8fe911d914be6e9852f12fe31ac71c8e1924ae0a6c996838d131a1e924bfc097068e36bc5808cb10dae25869568e408daf0234031889b1226185488a452f9ba61a242c181490a5e172c82a8e1912c24cb4606879d0f4638bc7f4815716a22d2c30f8c3e8a5f1a241a394a512fe05242c1808d012e1e743d18fe90a5e41042d48c0d00c60b0c6ed4063a082011405a889b0c2a172436b80dd1ef649840314ddb9f4602d409091e72572055c24691b28a5f12f426984cb08d214bc28184931ffa1ba41ac83690dca098c32d4c6b809600c48468c6a9ba75a546e98ddd1602376a6eed6950b06052482a8e21053616c49569049181a39240b396691c6d376e722825b1e89374e79f825b1c7d3746a0190a92775140623b882b107a14026dbc28d03e932860b487b90f9a32826d7c0ff2d2d36b60ab82ae8f1b1e348548bb89b4703fc14d88989b3f1a2c4964d9d8d1612a26ccd2e12659365e0b6953088770b8c1cf843a9b274ab47af4c2ba14e30aa6c7cc0d00b536360ad96989b0f49149f54d8581fe160c8224d818292053a68bc09720aa345a6bfc0931afb3e6ca42402385d601d4150868f004535eeb0e8b071b3d30ae01b9308942711f450380c1289a284c45c880c94e74ab47c24a1388fa284c6158a72843f16a49a8821e8047010c12b80229ae72dc478f4a538a3614749fd931491c32cac96286ef86d60d640884063811a018c5a044118a32238496142e98b1a294a011c323063a1044b2782e906d2008c99c421f8b521bbc366821e9ae30a841954c3f8b1a38ea61dd163227110f604b82a10d1e095c9fe831d087a47a402e82e88c1b0a7c175807b02ba1152305c60b0c190fde32783f691b7019446d45c5888a30fa148c29118750efe02385c4877b0ef41df4d59892a4b2a1e9c14107a52df61af8b7c9aaf0bac9c848c585d63d4a459c49711651a8635088c496671a0459941cd86aa07324a4c51b27a91bbe2d4865a8dbb1b7437744cd899a2522112c4950449030e35280c2914704240af88a28cbb19d432e4d298a1a462c44892f8918b1a6434f869b2939018e46280629a4b14142be8bd49a4705440ed4c8188fa320222ac5990d221152690cf11236e383205fc0370c020a6c2db80be9a3f1a2ca2444ab8d1612aa68dc7ad1052526a68cc6912891345e04c8f809a2b16fc2699040935f059c4d743cd879a497c2494d118a664a2c2984d0b8e2a2dec0334d09a4023bb2681c5132b3e209a451d4df1842228a1dcc16711fe0ee2680c29d012933fe23e949499fb1a2c8614cfb918a044267bc593207d2fd62898bf499eb2ec447f925703d2508a63fcb711e0129cea79847d283229ca607c68b181d31061918c41063d271e0af89c692db1374503847d29e652244b64afd8b5e31fa4e3cafd21b51dfe0f7802c88ab115497b877f138d2c5e0ab8b1697f7105c9e04693811a2fea114c2290f6910b69a78b8a85af0b5c349842c89ff130c27f4bcb82ae2f2a66bc163162d33460298e98994f12fc44a454982c61522650c1692abd320612b941e978f0114065846e83fb2f1c0fe4c499f6e12f4b234ba58a32124a493c24303c609ec493495385d60e7c155824b1d1d236e175824b04c2287a39ac0a7001e254a346c13b01cd105639a841487eb0a8c1fa872f0d1a2e9425b413d91b638c4706813d1bf9236e62488db1c1131f60a080e698ef053471b4c75a53e1912639c38f0516592a1b1c6e706c523be30388ee98e314148eb4c6d850a3bd2635c9691155317e643885e98bb0a1473a43f58e0e1cbc1fa4c53899e563a628c3b92921313e267966e989b12f48be48ef827e142414588ee98971b3c8204c49829605141634c4780622ffa4c2c8cd124919762848601090e1ef4aa7886d104e175491c91fd0cba001c26b873b13091ee685387b92a3a4c2230fc61f11391c2e0229041286e29ac06f47098e121c2a61fc3ef06f6077a4b1c5bf187d0e761ce870912c5215606c94371ef62152620d00f207130fe8fa8b3c8f9f1f343e787b9041e4b4408d4be9851a4f1a5eac29d17a923be477838f17d130f68ad8f068e6b0e5c873470b8e16124a1fbc341054a54140ab8bcb1a222edc8d783970e6a0fda5e5c341179504ce28c81329877090c2d8931e8c1b) (ReplayFast.packedGroup 6 0x190400a8097136a23ec0b184cf213e066c32c898d0732039c3698dfe936b06543204993a55a3b82320c0150a2a19047c0803923f63d0c15c827f2376414c3d2879d097a1f8c7d195051dc605a45058fa7013d190600a809703061904ac68edc8c83025c0c181630c8200e4918898da55a3b9a28acaed0029122614b81f487230e4476d41a1812e145482441838a2651c40c181a109110a4633d82908fd71fac180480d816a02340228b1306824b142de81eb101a088a4afc9c914d213b4533493f940227c417e89f692370ae44ed43d987b22baa320c50d0c8106de2c081b692270b0ca2248eb8b0e143481a891a8f5f05b426e8b6087330a5c5e74391a9723b9a0d0c5871121060e2898159016a23fc92b8f0d072206841cc836b0b26060a244c587011a23aa16bc0ff138103d62c38689189e247424480f505ae06621dfc6fd077d1d2e30b861516b515d63d792b88ab3346ca60425b8e8a16345329147091a20bc616857480c7185c3a54015802a018c12d8f610ab23d6c95688591ec923ae48981828ab3018c00a825b1ec224bc031801504b63d8471580ff006223ac910942b1ec9096e00a806304b649cc7ad425b802a018cb4a8f691b2a0ce412d94f3140e1b5425e928d1eca0edc4af8eca84b7005403190551c55018e04b8099002a018c12d85590d12520ca6f8a728ab35a547c49661255a3e4212dc063002a156412d861f255a26d472346e9899e2bda2acc063002a096c3448559255a537c7234559806248843c995bd006248843c98fa301fe23acafd8ee684b75a5472580ff006223ac910942b1f21060e289808d145e59ba031c01500c6096c0c19483076e3e0212dc06302d200541db8e4309324522031c01500c6060c34494831f023b740a492ad1f0a14642ac8257162e07dc049825b0f391566029849902923cf401b9309245e1e943ce81670fc6264c8f34183ad2a3e247c78a0708fa160c25e928d1f2216345374063802a24fc4f3834713be0234031895d174a18540298499127e2384350810729ca156465c898d0512135c0c180928ab300c440387950512464a031c01513ce0d1c49f8689127e025c4ae80630dae134c374835906d21a94372855893cf345c71e49df9c024154771495da55a3e2c82a8e46927f5a5472590551f1d22e609d921e802b3ea400a40718e8a1634b2840159b6e00540388ec5272e0a3424c80971b02024c824879d0a2a43b4281825b8b1a220200ac01500e2096c45c9483033e281ca798347125e24fc2de83b71b16445495689131ebd24fea4183b716da3ca245cd4831a1a067c50384bd29e61b541a3892f09963b1c0158ffd0b064a342498ec90a06145c9e3910f05363ada12dc07104b636dc6d780e7255a0a346ff8313812656f43ce425b9b6e0d1c00a80710626096c45c8daf1bf922e6350868920aa324c14694450f3a20948f393af0c4f123430b86151ffa135c597446fa0aa37fa189cdf720aa3b1a12dc25b1bfa368c75d425b8d1241546fa93e7265a096c3ce882508dd096e75e825b1bfd00560389695002a36dc76f40158c4e281c25e9695125e0c4c00a813b0d8a3d8c2c1850917d11b1623e8257010e2f1c4ef401588fa005476643138c4e24bc50384bd2d2a0c4c766802b1ec63cbc2c185090d890c4e4978a07097a11f4b4a80972cce22e40b4895d02d21294253857b127e03ec908808700320c4c2498567051a27ca49fc169027632841cb829b1e8923b61db8f8c91735a547608ee5053621ac45c85030925189e1468626913b3ba430f8e488c4f5a545e781f51c0518967728e450c3f04ec30ec0312c791686b4a8e491f1a3ba407f8583194111be2c69146872f40ac0494217ad2a41547244071811a11bc476839700e2085c6c18b4b00e2085c2c183cf00b60a345ea94450a0614143ce8f591f4616343a295f90ae90f3e2909505179626cc25e850310d5085e03880b504ae1a2458b828d042e5a647b581472092024c0b3879d1f4620948f38fad2602123415985d30c4d085e1468583288a1e7441282c3042e0f3c2c68a950bde28621e7c121079e30ca10bc28d288a0b0c0a48583181a085c0908c170821085ea22879d106a05242c18c0d1b2e4312038c075290653cc503847d125e1a8426580711b16227c6c940718b7a16a403a80b5011a160c0a48c0d00b64b140ab8b1317421ba449f8071042d0e5e476846f00ea02342d083972aba3c9c99687a50fc618747ab92570a26124c1c685ff2879187679385830292172c2d88c0d00b6055c4f34397807a02d404680970d12187430f81570c4a495c47f851329be0e5ca7f81a109261b645c7836b1ff918962e58f39141e4cb454e88f71b4a1e7230fc5cb1a0e0abc51b9699141d18762e586890b06052430f8157051a27644f589e7288a1874312879d113a27bc58283e10199187e0a486891a0e51143ce87a31fd20abc2e58a35147628dc30f858d1609168601e8075016a0234a4194f3140e24bc26984cb16363ca46c5932d113e3ff43ce8f5f09263e8c8d792330092168258dca0709a653cc2d4847d290600f405a808d0b060524606805b02ae4d3c1f28b8b11e6167449f48ed88de02d4b4a809711da2d44668828d0c0e126447e8f8302b223fc9828167227d23f624c9695029223f48248f8702ce2c6a5a8c07529e624bc2d485bd16a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x183c2934015831a065400a81ab026609fc0da908902ca0e642c1891313ca16342d041b5802a06540c681ab036a051c13f80930f4624ac1898015085204cc04b81ab031a0654b4a819b079e498c16b85811c9104ce00a81ab031a0654b4a839103e610a40998f8f1b0a392a099c015032a06340d5839103e610a4b4a880504fe024c3d1892b03ea04cc2c18bcf1c8904ce40280930f4624ac3d2880b037e498c07f8167026639120fad6950c3e06fc93180ff02da39220f9d6951eee415471b41b584fe5a545e78e36835706340ca80152d2a0bc40d5827f036a07cc7c78eeb0b0605a43dc87cd15fd07ce00a9695032a063417881ab04fe06d484480930f4624ac0f9858303e907ceb4a8aff1dca1c546068fbb0b5253cc76f41b59eee3b5c2c18509159e21ac1058f7083570bc40c68195002a5a54497827f07f2051c0d581f31dd506ae0a38429036a0f440d5904887a3051c04987a312565a5457f83d0836b024c3d1892b2d2a06d40b483d087f309fcb4a810720e63dc2178c18d032a0054b4a82f1072209fc40283f91f1e041c2c194450f4624ac48f816712fd0fe613f80930f4a1f8c60b8ad3258504ce38a953b02650e460c6969885e306340ca80152d2a0bc413f880507220fe47c789131f210fe6b4a861f01261e8c4958fe9123e05b47c68f31097a130c5038f8687235a544ef8f7685e30bc40c68097007a02d40ac88ff10ee2fd406b891701e647ac444807e85e306340ca80152d2a03ec17883910a9a02d42c1852101f609fc4029445072e1e8c0b3892b112606fc0658429140e3dc486284c314f50e462c18521031a065400a969504fe511448987a3024224ac2148805037d0bc607d818d032a0054b4a8097020a0bc43908f77100a10a404987a3125606fc0da857b0c3e059c20842f18a26056492b88771e1a205c972420b897a281a0c6c20b032a0e440c6969505ce00541788399076e160cb4a8e0301fe48dc4e7858d1dd10e66b4a839885e35a5400a8195072206340fa82e7076e0bc482783cf1b523b7a0fac72103ea3b92178ceeb052e4122173c1492979082e105818d0722065400a9695012e0b9c9db946705e2160c1ccce450e422f3a178d69508763bac1cc8e0285cf082c0c68391032a0054b4a82e70196281c178856f07f210ee0b4843a8adf3b949398ede887716344ff42f184160b9c0658a07027203ec1c88195002a5a5417883f98b063e3c39090731f050bc60b3857485cf06341c881952d2a0b9c32c8ee50b063b940a4858d13c90b9e0c68391032a00541759695012e15bc17385831dca04ec48d42e785721634524420bad2a06540c683cf012e066c00a82eb012e0b8c15c89f4831b0634962819512ba00520c6c157282e02d40468195002a025c10582e7019a224c0c6900302220f6c19e82f100862e9430c85a70b3e088a178c2eb05560e7c21d8a2d05e22822173c097032a0054175820b276e3dec1738157072253fc15c969513ea276c0b681a71f1a3614724420ba82e02340ca897129e6082c6b28ba4841725c41c88195002a0bacb4a8a070c3e034423e94f302ae129c53787750ed20fe4155820b142525c6a0b808d0722065400a8971176e263430c8ba4931b5a544c689d5a4e623124c6cf8d0e422ba47c14971832a0054a82895d85d6025c15c843a918b5a549f38f868f5f19ec83b4721852e3e3a10bc2171f19187e2c085831f190e4604b8015032a33dc2ac9695079e066c0b187310b26314c2c989ff13aa160409d83908ab3058c244c73125c90f468398ede879f05a40b68ee886e7144c0ac80b51e1a27644b88a5118b20ac201dc4c3007506568438015079e0dcc09082eb0e422f3c0ca42d780ca0bac4fb904705ad0dce2ac8195832a0f3c00a82eb1aae0ac41b983d11c3a09841218a0886e700541e7837316f204821b9c015079e0dcc503948905d606541588d570912187c0834489802a0bac1e781951aae0ac41b98a07291224bc244861f8852025c3d784dd210a2f5a244c16d27ce36647994373832a0dca1e8c2eb012e05b44f9819b210a5a645168429122638c21b9c015079e0dcc5bc810686e7005417583cf0562355c24492ad024210a40a380930f4a1e8c405892b06e6160c38a895d17aa502c1e8850302ce4de21b9cf411efe16dc1b94489802a0bac1e782b11aae025cb4c819b0c3e12241c8461f8b0205b42c98b628a2b3d048fd8f7e832b145430f8195255a391a30fc515079e041c00a82eb118a0ab430f89e70296461a30fc0971b1a025c0cd861f1319279e7c58f810b0205b45d19029273506a60d48a2c93bf5114161812092bb10a438a814b16162c643b68b108c3f05a44f943cf874a187c1e790870292148400a895d052e024c3ce82c3076e1a146ed846e936b02d40ab889313b2059c15595d7072d226e4f284a113d519060a49186879f065430f8015079e19020d0c1490341190657683b70c810f3e30f801502ae052429082eb079e14645e5839f0da70aac4ec43cf816a055c9a7808d007a0bac93983cf0b962e2c36993e71f091b4e0a4829701260b0c79d8b0504862bea320d2731db9187e00a89b50da6190444d8e430c3e3b8a44dc297179e07d46fe46418da6190400a8097136a277c44d8aed1b8d226e44d861502ae1ec458986d693bf257414b8bcf12c1270630a8b128da7) (ReplayFast.packedGroup 6 0x209c40d915d00463be2002d087042e045c00281830c1e1a0410587f50369060e10b8117000a012c00a8183058e31fc125885b0f2a1e4c8538fa321d243ac78f4005802a381c00285872c622bb47084005802a00140fa8e10800b0054707849d000a381a098ca7916e203ec1638045099e401208bd28905d601ec0c682170436060c08b85930261045e00a82c71ae6005434482eb00f6045c14690f50932351c45587c90f3a3bd441291e708e616f49a4849109ae18b208bc015022e0b1a10dc0151c1e2c0400a8b71058d045e24e8c51022e1eaa10bc92f0319082e0468513092506360c68183210e0054163820b16e23c4a105d3970d02183c0da827f095906d600a8c7f058d06360c18015272e063404f850d0b0e00540da94d70f421f9ca47801529ae1e7413f8af7213e04e483982c722620ae413941b580723c0c2d78607051a56da0c6d397002a063477e8f15161e3c4a0c6d3970306063413f90b70b5e00546b982c6831b00541638f031e0216bc24e850b180e11920c1c0970199027e04f8efc819b060cb4c409f95da3c5200ac09f019a082c00a818d076e06d20c6d6951dca41547014015831a005426793cb013e03341059695255a2272105c20b031a0054066809f08fa4f4cb4a92ad11da3ba2105c92f031b027c066969504165a540668015013e063410b963510b23d744589186842f5a54b21820b84163b7c1db8f8284175a541738039209e48c4772418d802a1a2c25480cd0b2627540c640cd802a58c42c680cc836f07cc0b241698cd619b42288743046e08cc5a4802c819b00540669630826334543078681270e43d426785b921764bca066c01502d2011468a8097013e066c066860f0d024e1c2c981311142124c5f8925f13f21d0c3ac91150d6e280c4fd84b509d627f20b4c0cd0a720052066d0870199052e152955280430064010821a81f3183c3409387054658c47e98a87167215b42b4856501f20084129934f05a60c72066c0150d02183c066814b29e611f4591948320862a1c3a982a72661052e00a820b012e027c0cd80cd211205943078681007a57d49c381b702d223e4249925f13f21d0c3a3851f169212cca1b80df0296432c2bc8648819b00543078681270e025c09980cd29e611f450384cb150e1d0c5a98966819b00541058133007a03320f9c6810c1e3f4c1f68648836f264c93981f2819b0054340860f013e1cbc4b5864904f20a942d4832716aa033424989930042067c481851501f606da105c01503eb164cb1841f3a55a3b6a0dad6950c490686480872d0b2654d4234854a82db1b3c2ce85cc82971a04307925f13f21d4cb18413182d205b42378ee0819b027c64281a0813f027c04680152d2a025c06681b503e614640a580b51a2a01145d287e10c222fc409880ff19823914b3191150932014c26b917d08ee388461588268263005404f80cd036a07cc0468ba5026205242c18045012e02345f886110a321f8468a80b52d2a41546609663222a1264029857509ae41040b38501002e18dcb0192c30dda222c5758778826303340228097011a06d400a809f029607cc3f08ba50c222fc4b4a8519016a34546e781f5222a04e442a813083eb5a5472280310932201c8c388e30f2a1e4c3cc8f630566429c440892b0d1e02542bd81bf04f2108c18f41f3813e06d40a592ad2d2a085a0dac015019a06d423e93d2836b06d40668015013e5a5459194f3140e16e42df84bd016a126402992ad1bae37547c68f49222a052401b9417011e48bc09087a502ce0a643f195ab10d60e34242943c836b0054066919729d1033604f9695019a052c0da8f8320aa38fa0dad695007206d49df8bcf0f2a187413c8285103604e4402833f14e906d69398e44832b144c0468493160e0dda0c6d695031903360a5809f011a0054b4a8195174a17fc06681b51f060a2447e41b5a4e6005428c83a511d204e49a287a10fce027cb4a80970356008c8ae8f44819b02345d285ff0a325a540668f831ee22f2c79f828511f903360468ba50bfe49cc6e58dcf1eee0fdc0668f45071a0a140f19501273506560a5809f2d2a06544628f82832b027c0ca41aba3de3d8a0cad69524e606369568f8c8297144c00a808d012e124c308815924ae0ddc91687b109922c1c80d836b11d621da04fc195002a183c04684930a0606ac0da814b031a027c3078681270e22ec82a8cb3167a479c7e9879d1361027e04f8014836b06ac0ca80150c1e023424985130a061a049c388bb031a4abc6e08e41167a00c47e982791b0d06ae00a88bb0c1e02342498503032a06ac9f3814b0b064acc0da8f5908520a4c9e380930f3a1e8c412892b2c5606fa0dac6810c1e58c489791e70ea61e74556968d1e75027e0b68583251a0b0c04f93090f96000493588568357005445d860f011a124c2898195255a3dfc0a393450f3a1a0430791e6813f12743408fa3106a027c2b182b30e764b620cac0150c1e02342498681270e22ec04b8195008a06345f88b3d0c9206ac39781208357140c9574195832a005445d81ab0c820054090813324e63d620d5d3e7032b0054307808d0926144c45d8681032a06344b08031295a48820c6c681164633fc23e818d06a20d742ed82f8832b0054307808d0926144c45d92ad02423dfc0998039237e3d7a0c6c60f0d024e1c59e94f28267)) (q (ReplayFast.packedGroup 6 0x13c49e342c99432288427a84ef09f6285450b87bb1385019e23b879b232a019a162c97700090b0e28488af2c11096e020847d04b6599c1f281091262021c00c805d04be124c1bc963924bd09ce3cf882684b711f47c9425384c22862122c607051a1fca11bc5b1048e0a1c74642198096526c413882f214e02243d988ab10b6474c13c92c6842f082c30a84cc83eb050c54b41d1a67600120c6c8df21dd060eb468feb08b105de2cc800482971e54125916a82631e1c82940b18212010c0ae810306822c54afa80db154a006c5c986d1184e10e4a7a968e80e324cc00240638b5e556a00ac15d2699001600a969500c601c4709804b000a3c1413f81d0800b0054031969500e2384c00281311aa235543478d710caa3be2038c0152d2a018c002813129e62c8c2d48ef919fe482c7824005ad2a00540318f17002a0014b4a80631e3a01c470992dd1046022401a804b098604c442d905b21fe08fc09c880501f6052c8db8ef880e30054002969500c63c740388039002a0014b4a80631e3a130c0988d53012e1264029911b17d6208440c8f210fc620947ef8477260215ec26d84df0bae1d9c163808d174a17fc0118ef903c60a14386878304e2091416480b082630054b4a80631e4604c478b817715da3c120bbd695002a018c2978e13093200c400a80052d2a018c78e8d530302181c146969721a231a443e810101fa1e7416482c51f461fe43da8177257104c600a80052d2a018c78e8097013201c6b418f0480c7060c03181310c1e1a049c38071002a479c3ce8793244a4284455807b1dda09e4195418380c604c4340860f00e2001400a8183295a48920c1c2eb00f6489c3078681270e3bcc01891e70f3a2d7c4558b3d04f23f4a031c063002a0014706813100e2060c7039187237e053401b8e09166638120c1c063002a01c409886810c1e489c5b48e0482e700c4874824b178905a6a518efe826300540b9821900c604c477b87c91c2104c600a8173043204c402588ab0f3a1e84412820f0c0e4c04443885a826300540b482eb00f6018c0b9821900e2001404b8e0d193638140988607006e126436b82c7110a3eba0b9c17302d3018c8438015000a05a4098818323563c0a0c1c015009600c430390d10f42083c42d824b18d23c020b9c68904b6018c002801502d204c40c1804b00c601c400280151e3e00c40b990ef058e209c47090a729ca023a0c1c0710d420054175807b0d12181c01890d10f3a209463491e7275e351c3134131802a00140b48e110262383a0b4ce0d1e36300c78c406380e2251c03894f3140e1b5403185c90b3a11f4b33800529060e7c1558041012e255c3428493094605a42b28a8680c71a1403894f30b7a281c2d49483000a005404b82df0306018c10b8a870e86063441881f4842f09fc2ff8617031a53b40facd4b2229063642f88691f463fcc3d38b9480c701c4a41809705be53cc2de8a07002a01ec781860700a6089478080632229060ea418f1b15da3bfa07cd1fb1c09027e8438f0080e3005407c80711dfa09fc04f8e0b0096074204fc01501f2001478880711dfa34e469e809f237e461c01b814d02863bc478383f7058d027e00a80f900e2027a07cc0f900e21a0430781f5000a00540c140f980e203e20c1d1ef1dfd03e601c801501f2130c87888230f4e535c78185af051a181c24c852281f3001400a8eff109a3c6a038c01500e203e40c18e0b0caa3bc20c1c1830c1e03e40388689000a00540c681f5898643c48f38818831b3484779418381f201c400a809703ea060c705878d1de1060e00a80971f5207d207cc0710d12005407c81830c1e063477881331e0e1cfcb46418d9fbe15ec3078015098600e43b382c7011a22ec24981330a064d5c0a68beb0241060e00a809703ea03e40c18015210e04c47894183812e026207cc071002a0bac03d8005012e3c447798285030625bc8ae8139103220948778f19117603e48444071802a0bac03d8689000a025c0c68071042e07d43079143054245b49c3870f0b52087c1638509210e149c844871b1c163c4c0258b6a843f02345298016842f01c40c68005002a3c4478d8e0d0072450c8b6804b00861b3c2d484650f1248744118289027202247848067068203ec5524071831a087c00a8097000a186c0c18689042e0a347058899115603ec3ce87a3258a3e8c7f482c718a22dec789870f00e1085e04b8216843f005404b80050c36060c10b828d1e0e382c10dc607029a1c5401888ab24b61c743d285ef26a9085e30d8098831b005404b818d036a07d604c8f14836b095c344860f1fbe0a848b68a870ec20c8a0c6c097002a001430d818300a602643038225210e3c4a0c1c0991e2104c602981178c0e089204ec24b0139001600a80052d2a045c7098183026200c4ade879d0f26489477c919721a23c8a0c1c015000a5a5408b8e131e2e00c409885870a1a567c3ca916b047e025c12591b71e0a3be404c8ed30542010cb1a821f14523c3a098c005002a5a547908005002a5a540c18f17022e384c018813083071274b4a8015000a045c7098031012e0ee4a4886bb17a21eac3d6827904fe08fc40d8f6d1e0a119477c8ed30086087a08bd695002a00140c188592d2a00540028f21022e18a47824117ad2a00540028117030724bc78b4117ad2a005404b809921de) (q (ReplayFast.packedGroup 6 0x19e21487150521014e63993f28097203c99a4005812e012c0188005049646b2002c0672d2a01c404b8053014200c40028f2f17721e543c990a7104a0fdc4bb93031ec658247664067812e00c48df809d000a026c981805300ce45f425e8071012e0284b4a80310096366c766864f0932050c284826d00b61e54413828921fe0b4c23b409d800a026c981806700a601c405091972d2a373c7b1864f1b76461a04dc06700a601c404b80a100625a5404d91bf22fa12f46cd8f670c9e268c61d409b80ce014c03880970142465cb4a80311ec602747c6409780e25a54050809b012e388443d8e2c812f019c02980970009026e050806700a601c4b4a8b23232e33047228e2d0c9e31dc8c3409788fa12aa029c14b00e25a540508f5d0136014c0028097059a09fc100849d1f0e4c0c0fa8ede8297026c029803125ba208c3d391bb2d2a0014038806700a6026c192904f029a00c496e8823011243fc07d916b047e052c0b787a723623cba0b7c8831641052e029803101364b74411808922d608fc40c8fa3064a09e4827814d00ce001434794f72a0e0484a6a831c8137014c050809b029601c4b4a8f5d07263cfa0a5c04b00e25a540a58f63238a3d120a5c0050b2a012c03380712d2a052c8e2824b1aee35e442d925b032a2a643c98ec1097a3e8c0a0858b2b064664090414b80e25a548db8f2e8137019c03880052d2a052c6df8dbd01363e0a0a5c0a100a600c403880052d2a010c0a58f631b9a0ae413f91bb040245dc3c4905311321e9424181e503ce1b0c25e84c101f6040407e87e312ea44441948ee48297019c172800500ce16540b78031029601c4b4a83b91ecd05be0af8513016a414490c414ba352052a050c005049e019a04dc15f181d014e038969502de014c71f8e210136391405089051c5902862618071000a5a5403394f71c922e4471b844902ba0fd204dc071000a5a540298e3f02de3884033965323f638b2029c16f00ce01c40029695012e014c05081711e7e3d74668849928861e747d1809b02ce20dc76f96551a3e3e1a0b8c0a100a600140b780712d2a05c4981904f02863b348fd8ec082e3130c01c817121e2206441188250f4e510c1fb417180e25a545f58f488143001408480712d2a02847c1859502be228c0eb8f8702ce0632050c17300a700140b7806700e25a54a7b965302e2014c1e88f8680a7001403394f70d1e01c4b4a8039098643c440c88231f461e9c24c805317d63d24b46812108922654050968e82e305bc03896951e8a3e347c186f721dd05be038969502de38fc0b891ef1c5905c603880052d2a05bc71f803900ce53dcb298e4917d639120b7c00500e25a540b881770a4202c45bf8dbb209e05ba0bbc07102e20014b4a81731b7e36f47c1864d11463b7c5b88f8682e7001403380712d2a0d2c0d54171800a019c038843c82df461c7ae406780e20014b4a81d102de392c025803102e2153424c81731f1e2cc40a185092c121e743d087a3104a083c7f4806682e705c4162817682e301c4b4a816f03a2392c0258177000a3e44a4d8b71104e20bc77591cb214e1ecc7c791d3044a09ac455416f83a205dc0028219043605bc4bb930300625a5403881731ec63b3424c82c282df05dc0e8821904365a540388181000a38b465f82970cf612640298977260639147018b290a122ecc0b7809302e21e943ce87a30f163e8c41287f91fd23eb49d78d110c06181415e84db0e26188442086dd0f0a09242fe421b843605cc13983f6843701c4b4a8e2d161e392210cc0051a3201c4002969506260d6c10c8f8d0f1a3d243068121053a086a10cc69104310d6e0bb8313000a00c42ca933b185e19cc3878244862705dc0e8800500e25a54724849d21de209c0d8831328723912189ccc105d601ec2ca90f5267630bc41f85a90ce61c3c710829b0c690746002909502ef01c4b4a817703a20d6c1898f891c7e0ddc7ae90e90f463fa414b804b1f061c3c00291c511323cfc07d8b7b00863b7c88892c52af10dde1ad969500e205dc0e883131c7e3e0c7c4870f006201c4002969506ee3e1c9818edf2c121e843d1820f1fd22dec87f437780e25a540028031093a15f42828bd527ae3dc409c84492d2e434407d879d25320752189c0972d2a01c404c83a106250d6e1ad80712d2a3e24208835b2d2a01c400281d11f060f4468c8f8686b707440bb870f00e20014b4a8fa91f1e0d6c1fc41d187225a54038817706ee38fc0188f890e1e10e40e8437780e25a5404b8099076e3da4725885906ee3e421dbc00502be16541e78395052e1e748298825097a427c98983b72c5622621e7d69500e2025c00280990b2a38b442c8f6707ee340c1e744398ce609121c8c00502ee07442ca839087ef01c4b4a90ef1ecd0e463b590da82ef0e440bb8a4700e25a54348841087a301c400296950afa1414b3e915318163b7a0bbc17700e20014b4a80391f520f447c784c317d60fdc82d441195da3d721fcd04f07ef050c59843d180e20014b4a815510b23bac5b88f90879f0ee4a4c8394877301c4b4a8b711d990ede03896951c062dc472443139c960c4c7c743a1812e5a540388099299652e47b14399a97238b21c8c17709510dde8ce882f21dd0c4e8e48f6885f31aac37d89f885e3243c48a84ef12150b7e803863c85af552c1d0849285a7) (ReplayFast.packedGroup 6 0x3e4238dc5a929e61c6a3cfc52f0da25212171c49505c51e6630787a882474a7c0518645161a048c119802c8f1b31d4800441fa6461d3c20f80aa8d732c3402f819d03d9166e0098e448a5b1a0449644ff8b1a4c6227ec8cd216112be967858a881b188440484ea83a3159c31081d10a450dd62828b34842f1a146144057811a085a02ac4dd092a130c2be85051032207c4128835107a3fa48f284751ab2157427e84ff0a5a001c02a8057081a1bd435c8375294212bc3ff859b0d2d1e1e2ce91650a2d1b561b48bec87730a941dc45c18daa20ea1dcc3b91af621bc2e088ac8f0b022c4544783806e4322343c68705b243cc0558f5100be063c43f47698c0e0b2c28487e48e7f0f6c4df4723852e024c3d287e3254a07842188fb71ff216a45784005800a587a390c00518b91c6e0028bdc8e3300145c64713800a2e5a386c005130d1bee00289988def00144d646ed800a256a36ec005151d05d600281748daf00146ba46d1800a4e92367c00518850b3e00282ce8d87001466146bf800a331235dc00519e11ab60028cf28cdf0014671466d800a33b232cc0051bdd19560028df08c9b001474e4647800a395a321c00519b105e600281788c83001474b463f800a3a1231ec0051cd518ee0028e808c6f00146f24635800a33a2316c00519c118a60028cde8c4f00147484625800a394a310c0051ca9187e0028e5c8c3b0014728460d800a377a302c0051c9d180e0028e588bfb001474545ef800a39ba2f2c0051bd5176e0028de68baf001464545cd800a39ca2e4c0051bc516ee0028cd28b4300146f0459d800a39822c5c0051cc915e60028e5a8aeb0014751456f800a3a1a2b6c0051cd915a60028e9e8acf00147444565800a398a2b1c0051ccd14be0028e988a5700146f44523800a39fa28bc0051d0514560028e688a0300146f644eb800a3a5226fc0051d35136e0028ea0899b001475244c9800a39ea256c0051cf112ae0028e5e8947001473a449d800a3a4a24cc0051ced120e0028cd488f700146444477800a33aa239c005199511be0028cf888a300146774441800a333221ec00519c910ee0028ce688730014663442d800a337220ac005199d10460028cc8881f1cb49f04409945a1dcc51e43f98b0626d21b9c15906e627721fbc67b08110fd624a817084b74c2c3d1892b04b50fa600d800f01ad0f3e04a849509ba15f4282879d0f4620d4a508fe91ab215743018605227214c42068ca7266d0c5605482d912320c5440a4397815640040b3926900360e5c19e92cc86ef1efc3de87e30f4614ac9a5434b852e0d2a03ac28d1fd9004e00981e5079e00141f48eff1d02362c1bb8f6100ea194c34584a90af616347af84dd24ee3b1c45a82c487d30ddc5518f6086ef00147408d8b1b563d5c81682b306ed0f3e00281e5014a0f3c1f48e930ca60264011899722ba206441292171d7e3a6a011c0a500450fa605280050ca617542c6896d1d350f3e0f2969b000a07940528e9303ca02947ef809883cb004c7138909000a163472080131c4e13746f58bd9079e390c0e686530bbe175433a81e524250f3e1e780051c8237ac5ec80050026389c26e8deb039a194c1e8c5df0baa2a221e7c0131d7e389a1dac1cd217a062c12a960e85c7137493391e4858b0164b10902d176208cc8fc41e58942316a071c27f0fbe22ca009c74d03ca09fc1628013205a0acc6e38dab1f0235b49cd4013858a01641758653205a22d4b10929f05c208e400980e30baa28e2071d02d05d6194c02c962105c20da46d588dd011619e41da849305c651d432186470952129c55485670a6e0a9c3a78b5515020e945558113025a1afc0718a5e85c7194c175902d00b258841708239116a1a2c17143b5a05a0164b1082e1047222d431f863b05c72a8450f85e51539004e816823306ba0da402c962111ba022c01f8c27005a0b8c1da84930c7e004a1dacc2700260ed4849954885c700fc92542c5800a19e474e868b05d6194c17182bb1499079633c81e50e9a390a0f2c27f03ca0aec49441e5879e38c416282a504fe0bac32982bb144e2614459886d214e1f749cd8fc503ca38e2162c2eb05890f3e2148aa31c190d6e2d7931302aa12f43878467103a0d6a1dcc6b10d3a16ec4ce43b78c0219d43e243a18d5a145c1d089a50ae10e8628b870309250e4e358861910cd0e462ea85050c0219d438a95512a9e210c413886d0a62446423d419383262f321bbcafd2cfd0d6e2d795ca8697024c7cd8f0a86531d0c4fc4313891a23a2172c163081e1cdc4dc42d38d1e2652162ce1b124e389a161d3230ef505c61468170857b160c9d542b9806e09ca148c14d0ea909ce14d85b11afa02520eac17d16ce447c0a88449082a0752136c50b17e509ae12390690f2a429c220425b8b06418a124c0950f4e045210dc29327d5086640380890229080626e8b4683fb03fc9d641f5857619dc21885850fc63ee41808fc50b5226f20f3c08b149507960f0961a83a3595c49d885e835719dc38e418d80120fa20c0c2bb2802000c4c440c7848200cc10780c703f905de214871882e750bc12d404b8cde012a0b8c607257d05be30793871679053e7088c9b192e183c59e414b996632d44b18e4681430a34618805a813b02d4046803d02ae4b14216409b82860f1a04bc14f1b021c8a038c1490e45)))) (q (q (ReplayFast.packedGroup 6 0x57ac18786851c7d0c3e2278e250cf2113c712830f07a62a7c03143d389fe2a8c71e430f9c5e0c3c34583d30026113c71284a91546018c1f0867908b5106e33294a6861f38f418794b7094a113c712829707a6004c71d86010b32018c1439444861f38f41878c3f094238bc20d8dfb0b32018c2278e250cee0f4c22d8012861f0f4c0098e3d1c5e113c712852b061e38ec20d8dfb083a05f40318297169a511220ece3b07a6004c300841d0a55106e1e980130c0214ac20d8167083b1074053441b82260f4c0098505093618042278e25052e2ca4884879d012a000c8b4430f889e38f4329852b07ae0c3c6fd43d7a4da0644530841b01563094170430f8a5642cc6568cab061e018c0c38c2517ee05740ed430f87a6004c284844f1c4a0c3c9b643d387a613fc71e43d3889e3894295808b195a32ac1eb8e2f1546018c1e98dfb027646241dc8e1887af2a8c2278e250576018c1e98dfb07c20f5c3f443d3889e389413f852b0416018c65683d31c7a14cc3d2809301224cb40a3802f1c3223fc71792c50682062c349887107b6167c920453387a638f42278e250cee018c2c2844f1c4a09f467b8e2e8a5b0a5c85381b1012a3c2c09c930689ff113c3a68e24896b0d9c02f8b0c88b70524602444f8d2257aa20ec0490449065e0cb8dc887c30f842c9801287c337ec0318c3f027615ec24d816b0f721f34427855f24d644b461d43d3995a32ac0ca43838a0a1fe4112879d00024c2218ad65b04f24e6cace87a1091a1f9c4d4864880c7053c07c8e0f00c6384c67e87bf1c19053e0a78e0d1c2203e4707850500c62cd4709414f80c6384c07c8e0f0b42164c254866517b2456207cc0631c26116c70694df0ce616843c285ff0b0e143407c8139029e382c01c83151c220a34adc959c862b018c709845b1c1a537c2c3850d0b421e147ef86391812381a0a7c0631c26116c70694df0b421e1464d8c97029e4be431c925c829f018c709845b1c1a38443a693971c0d03e60318e1308b63834a6f85870a1a1684859909f25ca1d4480e857080c7018c07c8e11029e381c14086071c1609ee01c92e280c7018c580814f1c0e03e4708867b0502018c3038c9b0b42325c70692eb0fda3814704827b1c1e0c549cd8e0b258a2c4c7bd93b7200e16f4061431581f238443038287a9421e7213dc0630b4207ce28c81911675053e03180f91c22181c2d082d9200202ac02481911c1e0bb41128e0c80c707cc44280631c0a03e47088037272e053a0f9c0f91c22181c0318e05050e1e0c3d287e322760acc01b8c9b0b42325c09e814f87ee381a09ecf5120020c5405592db0b2d018e16380631c1203e4708828b0b421a1486181b31c1a15ec4a28bfc81db50c41e9406381f23844146806301da383444283e10d0a053c70680f91c220a343298c9519321a8409e83cf1c1d053e00086a11c1a03e47088607044a383c342813d8b1a1d143bb83830ef903b62d0808b1936325c0768039027903b607682c6827b152470540ed81f238442d086070116325c9cb8e0723761e943ce843101da3edc2d78e0b0b12321c70740eda72e381c07c867b1c21018e0a78e0b01da1c9409e870f01f23844146860700c5053e07687251936325c4dd413d9936325c01c89bb1c1503b609e8e0d0e1e0b1c2d0808b1936325c442814f005e00e470583410d42124c37e86151ffa1a1488a91cd016e03746b08d3f01da04441c084fe829f03e4708828d0c0e1c7404a86730f463fa4856857b095104f634286ff091a06cc25390870ea62a1c85f844e81f31684340860f118604f40b380f9029e07cc70482a52c7507ce1638503071e31f408e87bd1f3e1e8c42193451c1645f42e184bd0c921c3c29d85331c19053e07c85a10c1e1a0409e841d011607cc37e83a31002381c702827b058e230c0a78e09054e0e3c63e853d161107ce07c860f0d0212d4324414f81f20b1c2d088011c0e1c3c39b8e0d110a30443d196311fd215ec85640f98b42183c34080f90c92192c0f9872f029d07ce340860f01f2192c13c85a1170a383445d81f31185053e40082a6827b1a04307813d01f2192c13c85a1170a383445d88c3029e07ce1528e09029a07cc1f0cc191c1507ce70685a11c1e14740458c9b192e011c92484bd22722d2488a8843170656220a7c6810c1e04f407c864b0c92168440082a707c207cca3b40f98b42230c28d851d1002381c30d8c9b192e053c9fd80f91c1504f62d088011c0e325c09e84b512e6170c7068e0b110a09fc60c44b58b42200470386811c0a09ec0f184b52186383225ace05048616a42908885006e31bc608413d858e1a0430786490e5e38241c785a11186022c37e852d2316147c25a813d217e383484883a30c9609e43878e0f100206dc1538b2d15ce30e42aa90e11c151f7602a911a88b7116c70387cb8cf2175415d860901c7038c0048a7688b73afc22d8e108f7f14142b5445b88b61efa3e2c1b1099e4ac23dfc3751c1d116e2c6845b1212381a22dc5a10f7609fc1a580930f3a1c5470485a108b655423ddc139213601c222dc50908b51ecea2287b19fd652fa3d6c62929721aea3d5d38911850e46300850524ca176c0a6829d20260e42398d2010955165e3448320858705842ca87310b2e4b9422685110f560b0c0ed47ab82c21dc40ef944d20b91ea67238f4720be) (q (ReplayFast.packedGroup 6 0x18c280858108f61a04307938719fa1794939830f09ba49dc0738b3d1fa6410413c8272859b022c24942bd8c6e0af41668e27083a38a420385051c4a052c2b58e2c883b22ecb2c44079c520b347138c9f19461f72200c39d031e105c05542cd857a0ce46528194857b0b3415e8aa300c50af66fb850916520af41add2b3061d0af615e8df70c6e022c19c8ca51546018c346835b1c4e14243278045083a385401b92b70b0602547148b890f4e12f408a907111b238b21adc63701160ce46529324857b37dc02d801f18fa0af4166ccfd1c4d03b601c809513121e943ce82b30fc63e7c07642bd8c6e25143ce88430962025470a80391c4a2a8c2e1904100c612f415e4273897a2c7a0ecd04f1df9061e123824b1dd905e6939859c80eb347c03a40e5806258243d0820f0f3a3e7c0a1824b2156216c3db810101fa001c0279167080e2ebc072407583b2346403a8521030e05e431f852326061874386814303a30a341dd4179a606061c0bc8579030e0764310846100e905e60ec8075030e06942a68143059a0744874879d1f3e1bb487487a10fce4b74316820f052e19ec12590ab0de640c43db885b020203f41ff8179009e2eba0e8c187059a01d40a181d91a3214841ad852b04e6173405881d1080109ce0ec8187006e09cc200d0870a5d0d6e166829700ea050c60c42cd830e076432080750286130c82d864083b32a8c84381d884eb1d14342897915be19c4248861501e217720ecc1d9030e09d468c863f08f213320ecc2751a32163c03a8187059a15bc87487a1041e4c0c30f835b0c4e092c85587b701f6059c0ec435b80ea34640c3856f21d21e8c7f487a1041e00c40288d0a859b09d498182cd052e46d2166c0751a32061c94b861c84eb50bc0c386590caa4c0ca178d19030e18dc03a860d0a122ca43008297092e55443fd879d0fc657cc04a4189892e1972098c0990c8101d613a8591030e04c40c484011a3213042918075126615ba03ac03900b60d6c03a81410c39062609881871a3210f431f413184ea25dc098843d04ea061c0c488a30cb10626499813104fe061c0c4830f2baa19520c4c8a304e904c6018843d04ea100413f850d0312164444882eb030e092c09890e90cf641cc3d0820f00da01a407d800915ea13043d685670b9a4c0c0af80431f6a18844308b8f059a1d7438f44c192ee09d2098c27f030e04c4288443d930609d62c881870aaa3f7c31d827f030e15542c88fdf0c7614f424e91fb0946143c12580310c6a10f4455878920a61e943d085a90b661f8c10790ab00d203ec08080fd001213045bb93030bfa191c4c4838f0c1609d22aac1870c9a346431d8555126615a22aac1870026180429e82970cee218c24e453d830e50bc2f2853d2946193229ec187285e179401884790ad2428433f88bb0f2a17f432390a72c0d03960728178859b14bc4d982cd0a461f0c3f54533807200c4187451192ee1902287c0132c6215a2114c6e10451141e5658e2b08a7092c4a64187830e1644ab48507184a42ccb3a84531246062487345079a324bfc2c881870aee1d24843943529f90bbe1bf83c905dd13fe35880b70efd12064a08c4b0e71106e037934487a3233c522406f80de1e8209fc117094a1a142c9858d0b3604fc7234117822e129c342860d0836380a08bc47f01cf18346498c8f07a2039c6fb81cd0d224e5c4848dfd0b1a37fc5ec81171ae2380208bc60d090243cc02481168903380c2ef867518250f462408dfd07a20afc6fb43d18c1a324c64781a5039a24242c68bd91bfe137409e83d11c0504f616c813c89034e5c6fb80e78902380415f8dfd01ce0bac306868b0b261cb418a830f232e37d41308c1104861e943ce878b104a13fc70186790baa47f42fd8bac89ff022c45b814a89030afc6fe80e7052e19ec04987a5086249ec7db947d061d0afe24082bf1c01120613f94450f4a161443984ff1c0619e44938df5058212046b38a5504fa19842118df90e761a2c2c68bbe89ff0bac30688c30a060b046fa920b0b5212ee3d595c11fa50b06939886b189a0c3a15fd273061e160c14b867b288a1e9421882bf1c063edc306808b1926323c2d485b11bea011c61c84bd2792140c3a58492857f0a5c33d94450f4a16144db879d104a21cc2189273061e160c0738c8d192218041a582d11afe16b43888df50b5216ac61c84bd2792141cb3f91fd0d2e0b0415f897a8973125494842ff9bf24adc09041a184fe10720a5c14b0d02183c9c388c31546018c17f85110a1e462c0d092930272323c95b8cb2827f04fc95b42ff9546052c46186f124be183c34089f90e0a42fc28f84b9100245f42818063015258c47d581ef0ea619242d4846d0976012417f8e292416387222dc1650e150bfe4fc873b0b020b8a0a5c8c30c1e2004340808b2c623eac0a580a702560bfc3d58fd30ea61cbc33582a7008e169217fc68102de11b43eb414bac6215ec4618aa30a36140c340860f270e186c02482ff02962a1c227c73b05c50bfe024800f00361a043078b85212215ec461850310021eac7e990710e1e1d4c397881704f212f440882a7126e0acc051823f025e04e4031844f23ca018c413882d108a1614a5f8e2705fe38c2227d3c91c81111639d8a86883b0a1470a43e1a2fa12f490242dd85ba434c05483d3888a057487387da861f) (ReplayFast.packedGroup 6 0x4e84331886682e302ec073850704a504f603a927301f1039e05d80e7027a4e5c721413d81ce02ec09e91a11c8d04563e08114827b02ec07387bf1c9602ec073865905b202ac0b390f300921a24254857b098a3562073c171272e0734175825504ce039c6578cb10b361b74499868905b2006c007804900be3ea403180ab061e059c254857b1ea21374b36859724ee140c1ed8dfd059a42f430a861706f2445406e40e784ce095407381d5027a32fc65d86f705770a6c01b83ce827b039c0b881cd05d602ec34482d921e6127ca0d80ab1f520c3c1a38933027a3d4485e859726c60de413ecdad07d107560b882eb017601ec0a48b29029e24cc66081d481cf095405d80e702920534594814f1f5224cc1878cc1165638da073c0bb1f520c3c073814f126609f2073c0e704fb0a34303826704aa32fc65d827c81cf1a44175834704ce15fc0b891a105b2127c34380e70df1099e12a8171272e46846598cb51c9239047d4868912660b641878063029212a42bd8f510b2e0c7c11f82671c3a1a1c073c29f01ce23bc17f4267851a00dc2d887d50f0509560b881cd0ca6177c0f8c5d50cea1a44550417182e2468428080bb0b0256bc0a741718d2207c412a86550cea05c42ea85e50b26318ca0c82670ba231845d6871b0be2011c61c8a8518c905c68d085010a0a095432a8675093607c41468691072217540b8871b008e0a7c9ad8bee84ab181c8d0893304a909f61128001079d09560318501092a13741c192770bca033430641ff8c1a1404031868d256d07c618780bb0131078e0a6857d0ea9052e4d08c630926168c2ec40c58e120e8a05dcd9f03c62a8c03180bb018a0a840a5859b057a0a9413c81f1060a39220f8d07b0f4a16143ce8c790242068633c827c818b03140a58e2103fe03147ef8255018a02ec0f8814b1c4218240f18e1b04f2126c8098224817702ec0d080c50b921a3c90d81cd1fbe052c710860903c6386c15d83170c9618440f782c0862f02ec0f180c51c3617240a58e210c1206847ef868f039a0aec90d926105832a8c03180c50b92029c0a4808b1d7e3874aa48849005a011418742bb818a012411282558b1a38720d0c0bb018a052c71082bd034219e43458a3a817702ec15e82550576078c55180630296166c13f907b0f4a1f8c7e281e11546018c1609273061d0b06551814b22fa170c023961b150a2394466892507b640745e48ac509e62f0a12acaa300c609540f180bb0296166c15e865504fe0b04284841d022d09560f18aa300c602ec0a5859b057a0954724827f060b14141604255817607fe3e582bc81772a8c03181e31d7e02ec2f28501029214140ff8655244e0d6a0ffc1e30bca141455180630292182424d92b507c20c3a05dc68f094e11fc551868f2436078c75f8fdf02960734175834708ba45f451f870f0e4e1db439784bd0bfe0c8c1ce825503fe125c2ff81e31546018c0a5859b02923574ae88cb51ace42f405d41ff8b36201425c8e4883c74e5c0f141f988ba14fc8be41f1818a0a841518e1683c7052c15e80c50d16164c396831703c60c3c0f8917d0b863cdc43a41f18f963882071c2bb0baa038a0f1c68b04e503166cf868b03c607c418282bd029607e471b8679054e03120fcc72f03f20c140a5859b006e0af4147831b03fe02543ce868b2312392490585a90c9217fca50431b83f20c140a5859b057a140432a850517c10c1601b868b03f2078c0f883050bb61cbc15184b70d0616a4142865511ee024411f87a506361f8c6af43058d16052c551859b00c605241418e370242588c304828701290a0e0e6872f0546149c22590612436184c1318387224d07fe0a484b100c507e60f181f11546018c0a59397057a07fc71b81f902960a3c01b8cbd0d16164c67b868d022e02544b787a50f3a0c3c7eb883525e216a457c8cdb1a5239220ffd39703fd03160f88261050a03145ba41ff924e0af20f1c29903c61a2c0ff893300c6051c4b7830f210e140414192b7022d0a0e0a3860f08f605bc10586490bca1c3c3d8968c83ff078c23d85d7053200dc32a81ff00ea03e40a3896f012a0c3c3d2879d0fc620948fe84d71a2a0a0c073808d174a146405a87e10c22598a0ffc1e3053200dc5518063028e14044a8865483c70a641d2814b1546018c18281e3032e590c1ce859b24da5a345c3811683c7052c18293970b365a343d18fe90a1e0c3c34782eb068e2a8c0318147053200dc28894bf081e1c3c32485a903c6330459e8809022d078e3d287e31fae078c0ff45118f3a209472491071ada01249af440f8bfe0a1cb4643058a1e0c3c5518063028e052c0458299006e0e940f882bd04c210a404a87a50f4616147eb892b0a2214ac65e8cc11c9207e41828673081e184415385d90a524bc2207caa3081e018a295caa300c6051c8c482bc881f14ac2cd859323161704207452b828e15fc3d994b10e1e2eec07345119546018c0a382bd231200dc287830f1546018c14c8147057a02543d28fd70b0a10a40f882610296022c1d28cbd198207e418286730b1a0a9c5b7873325e2160c24985a90b362c1c66d450f9546018c0a3875a898348f425344b1829610f609c8b2902fa4d4c0558c2500364fd4097440782fa02ac61293f516e50c56829830e8297421c551814a84e7164c3968314829709cc0a5853884e7))) (q (ReplayFast.packedGroup 6 0x4004452811b80861b4a08bc0b5014e02aca3b800f00be0cc420b943703cd0456203960502fa054439a90d28217014c14a812d00ce039c05d86eb0d461b9c65c8cb5194a181ca50879d20f6053c2cc817d16e605440ed83d916c9014e14a812d00ce02ec5948053197232d430394a1224102be0ae859913c9014e14a812d01ce02ec05782ad00a638ac7008107071e060472586850bda28aa029c0af052a019c6b38b29025a015c3038115208216a40858001022e1c54319885f10ca3e7c7f98fe900a611642be8dfe822f0a5403382250241042e3038295165204b4033809502161e74a508120822b02bc14a8b290c0e04b41878533012a1e9421881150e2a16bc319411581ce49ec02d410b852a04b459480950f4a10c40338d6705960f8c3aa401f852a0794096801f0a6604f404a4103852a040c71b40af852a019c5948057022e0574057810b00860d041cd80df01b6006c05381c90afa0802085c15d025a039c05d86d2815f019c05782551c3902be0338dff1966045c0ae82951ace2ca402b80430682037c06d801b015e042c05390d302ce392408a811a822f0a54594812d00ae019c07380bb00c6045c15e8e471c52181c83d87a508620afc09f830e857f019c0738e29052a4aec83d425580ce02ec723803704a90af60318117052a2ca495b429583ca039c05d8e271c860a5418782bd2a4a1e9215ec295061e04b49cd429581760794721860700ce39040738e27025a015c82085a929da217c43488250f4e479400090d084d319ec1fa425580ce039c1fb8e2883cb0bb405d81e51c96039c71580671c8e04b402b89271c3e010c0b88e0104aa018c83a8267817e041a12ac08b0b2a4cec0af82c32b160ab416b81070ed60eac4ec41e583ca181c096805700ce039caea830f04aa38a48208b010b5237dc62f948484ab1d340f2c607025a039c716867b03ca0c3c29992e283cb019c7248607025a015c82085a90c5e217c5808c871c05054e0be815282e30f74b4c413f8f5e410200fc01f00ae019c073813f00b6509c090849b208216a479a413f803e079402b90410b5219d49fc80010fa104f603380e70f4a1e7421895571c52595c0904103829a039c716829500ce39242828cbb197e0f3c2be8001108d007e073801e817f164c9ca4057827a015c2cd80670176040c05f81491652053c09f85010a0a485c413954f0cb104fe0738406817f040c02b859b097a019c05d80bf240a391a05fc0bf0e9a040e02b859b017e12f403380bb1c96392414b8b1f029e040c89c8843109620943d38c00820719542cd80e7087902fe02b84bd00ce039c05d8e290c6e329419c8e2b1c5a180424d813d0b3609540b8830f017e04fc70a813902920534021814f016a016c0be8fa10206099a0b8c0e70c6e0ce465280bb02e204e40a4814d029e02d4022805b26a605f47d0805f04cf1cd40f3425580ce039c714849b017638ac3008b2902e3039c03392911c5104fe282849b0c0200e488e95572ba21e9c40c80950c56119a09ec4bd099e05c41874057897a24cc12a8057099e018c096813e80af0954267893300c6095402b812d097a04f433d8267163e0af413484bd025a24cc031805704aa04f433d8267163e32c465780e70122024ca21802f110a57bc70d92c5162616f415f42bd9266018c2c08cb1195e04b425e813d04aa039c2d485b11c36011c24a84dd24ee045c15e80932bde4b1458982bf9ef607ac16f42bd8f3a1e8441288390bc5099e031812d027a019c6598cb51c82160c4358c33090a140c6b3942725d60b344e08e1c80af04b425e83151266018c25e812d00ce140458f85e508f6175c02b81fe84ab04b425e831484a702eca5c8658827f019c073813e83ab497c19490be82e304b4829413f9c522c7c713413d80ce02ec7238b1f1c8504b607380bb051a2c9207cc419025a0672071c69b1fb9019e071828d00cd02860a48c1880cf421c07380671c5a038caea830f0cea180431b807501f202841a690f5099e1a342d4925d0e1e1f44000871c814301d407c80e700ce38b407186750b36160c050806701ce38b4071807501f2166c0a482b91c2a160caea830f033e0ce465286370176501c08b85090b1a2c7435090410b7a0e841c986b680cf038c03a80f900ce04f432a867b20e60c3ca03868d022e024c3d287a308623fa4374859b0b06312483c413d80ea03e4071813d0d1a045c7f68d7f061e16a487a90410b3612f45da413d81c619dc3008067027a1e9421886310e1e04fc2cd807501f2052407380bb07f104fe2c3959a827b01d407c80e3072a511418788fb0b35019e2c6807501f2038c09e859b288a1e943ce8431104a019cb2b85db031247f415f84d70ae5019e03a80f90b3651143d2880b086257bc07180e701760e6471b867b061e019c3c884290e2a0f54ab38e21047e0cdc2d48047215d04f6071813d24ba427c38781390696024c32a87a50f0a19ec218951a827b12f482984cf061d038e05d8659027a390c3c285ff29be19cc0738e2b01c60bb4725413d8176196403a80f901ce04f4253813f032214644c89658827b02ec32c80e7027a06449368c250156105c84382e0827b24b409e830f017601d407c858301ce38ac7008509008a19643dd8521011632e465b86730942226c1d0816502e209fc83d926f10d6392c25e80a9072e) (q (ReplayFast.packedGroup 6 0x1a74008412d8042281c02e82312126162c01e823517620d8403f94670c420d9c032813b256e13ac096858d1b3e14bc2ec86410d6206244909317002504b611c8275256e13aa08bc23906aa0d9c479869f0d3a248456f85d88023004481288c904461b42042c6c711e50086010847d046208d402e803d00fe032c06780d1025a02142ec8cfd176d0216010847d0462017401e807f019608d406780d1025a0d841b380851762066480e8355255208e41768117094204fc19381b5043a0a9436b83af05ea40dc2ce413f89224ecc521412d84620d841b488e7119210843684117ac620bc447381b9012e16bc464408584620174849402180ba24c40968231022e017411a8bb1007a021406580cf027e10d425e8021029e067c09d94eb0c41053e2ce94eb0b1504fe11a85630c8e04ec010412d8462017411a8bb1007a01c404280cb0042033a091c0130ad1045e1b0835506ba0da41b3875f010d040e2c5807509d501be03a8053003e002c018806f00ae158a05dc4790c7501be005801f0a9a01d42c3850d112201bc05d80e78062015a05dc63d08f252a4900859d104e040c347959f098e162a037c06f01760bac1a3801f05a219d430085870a1a224400580310a9a52a402b88270f8a040a05dc00b00ea007c01894a300ae1672037c01f05a2161c286800b006201d405d806f1f52162c2e695b50f4a1e843f1820f20d2422c11f80090c36335c2b39699051a49e431040bb806252e4125852d0b161e54834406f851a1b3a02bd4a9229a201a029c06f00ce002c00f811700a6015c24c80bb0a2a052407340bb80622ffc090866d0175039e01894a9219a209a02bc11700a6002c033806f1f52007c0188bff00ea015c081844101ce162c5959297058d015e00f800b0062015a029c00b00de014c28b807502374f6c2ce411780ce0b4400f410b8292096a081c49900ea12aa073c12100ea159205dc15d053e1152033c06700df141400591d7003d019e033801f001601bc228866d08f252a428b88270d1e206c88d84eb1ae2002c00f806f08f2145c9ed85152952209c853868f09325a3409082a308923102037c07508f252a441390a710364c2c2ce911b0d1e162c3988411088235c2033c00b0062007c63884db00ea18f402bd30929561e72029c01f04fe46d4005401f801600c400f856f00a615a402b856d00ce133404c852f099e44cc40385750f2a427c57b90a7027234043134067803e15bc23780530ad21a3c00580570ada019c29784c7099201dc313824705322b6a033c68f04e5015e0298569003e597c2b740538016014c26693db0ada01d482c857480a7007c2b7800b00ae189c0a680530d1e00c403a85750a0a15f424a949b182a209a02bc01f0ade002c02b852f25ba208c3d3930b049e15b202bc01f0ade0a8c347800b00a601d416984492a0e15d411685050afa2fcc9f88495293617fc0b38827147e229c9b1959480a74f6c2b6401f803e1334033856d00a6189c005846f00ae14bc3278fe70991007e033801f0ad9019e00580ff00ce133403790e880cf03fc8558795214e4c2c67e856880a7002c14980530ada52d49f5405782ba00c407084c92972133415291f1067d014e03a8575001600bea4d919d105d007e00590e90f3a209403a949b0ae9002e05d801f0cb2039c31b867b0176007c00585e5005e176c1f386588017007c01785db017619640738637052e019c28080572452183463e850b071e040c1bb811f0a66002c7d88d00805f02ec017814f003e015c82e85e500a6019c28085050cb2039c31b95050206172401d830e80a7019c00f85010a0a02ec32c860701ce18dc14b8b2902060c3c29980530129040e073801f0c6e019c28080bb0cb2015c82080f78b5209a2017c0f7061e007c01785e5034a019c58081fe81ef007c07382530c6d018e14b827a80a71e942188ff4805f007c07380bb0cb2181c31b80670a020a1c83d401f852a039c029810b022a018c0a4812d00ce02ec08b8157023600bc04980ab0f46059c495801f1c8e041c2bf891e803f014c08b815702360a54073810b022a018c0a4801f01ee040a08dc0e700a6042c08a8063052a019c05d8e291c56016c303937a805f039c017835306aa0b8405d8053022e055c1568295021604540318149025a015c033809314621e8c49580f71c8e041c2bf8429146a06fc27c840881ef039c029812d0176045c0ab82ad0d0a034e33d8a3a805f0a540738053021604540318149025a02ec07b800f005e010c02280a72002025418787a501a61af419c8cb727d23272069c11700a6055c07b800f014e173c073810b022a588422b80d301760ab414a806302920e9c083801f1c6d03de07380bb00a6045c0ab82ad02160454031812d00ce046c07b812300c2017c85e836d14ba27140d489f28247022c0539001217a0b6c09140f78216014c05a808b01d603dc00e813dac42229480040f7825a039c029810b022a02ec075811703ca055c064811b055a02d40458067168201841b690bd14ba02ac1b18417224a146c07b8a33148227cc1d3855b0241046e0738053021604540458057066633eca8f411780a602d402b811b286e037c197811682370a540738053021604540318149025a02ec08d411780a6015c0858117031e062c14a80e7022a018c0a480b5025a022c05d90bd00c2) (ReplayFast.packedGroup 6 0x11942d4803b047e0c0c04887a312561e9440580190c9a0bac08390af028e10a419b869507aa0e34387925724ba15e45fc84da807712f400c864d0b2602fcb3781070af21e445fc952f0cf2136c0b3891d099900de175906b0f2a429c01b8641031a4e6a01bd06b0f2a429c874401980ba00ec01b80730032181c0d28fa9020612542be85052942121c421885308b235644d78566803300dc01d803d00ea148423e8c8112620f94b3380190d4a0f32039c03b006e04c40c2805d806e24cc029403780ba18f40e4805d0c7a052401b803b140e520c25e84cd240a468426d405d806e011401d805d08fa53cca418073010e30dc2b64087806e0174a79803b008a11f4a418073140e134c26584bd05d60d1c0a486c507ca1a948d0806509c22e7c21f835311e61b8c04386f70aea1e5c15d4087a40a0ae437d405d80a6002c0e4860718d2421c28a403780760bac0988037010e162c316842d00ba002c029930b0ca61e943d086070fc6083c0a7405d829200ec098860700ba13ac2828495044a000461a405d8c52095c2c1866f00ba43f4082810d016207a40f5836d01ee0a7c21b951306322b545fd40f78b06159c47786210b1a064a058c0431682568c31088ef0acd017602e90870b1a1a4429785df0baa19d46314087813200ea01bcfa90b16173401b829b029202543d28431085a18b43cf82b9079e421c275403b8342021c0b980b10076002c07b85230b9a09043688180807700f4146803b021203f4081866f0c5218b421685230b9a14142be81830ace05740bd81430c42023405a8fa1022e4d3c1e5912a82f700dc6088b4d079d045e0ae8109007a02d441b96391f424d3c0bd83c9225503f601d8075002203f4080c4990b7610543ee40fd8986042401e8521078e04e408b88371bb258e40bf817b172655fc3ed403b8b16167401d84aa816306840438173051a02c4192858a816301d402181a1010e05cc1468521037e05741a0839b0162002c02985331782040c316842d0a4615f487486070f4a1e84218820f0d0a166433d94ed2156315c37982450b5a16ac07e810109b21c4415a41bf8342021c0b9828d0a42076c5bf81bf0e32142460e81030ace15f41488bdf1279076e0d0808702e60a34005853303b6130c0818d250acd076e0ed814d20a6159a0edc0950f421e8c3f38fe925ba44e408141bf8a422dfc38c8c1d0c4105ce043864101ef130c0c69052810f068407b863d00ea136c0df800b08fa281ca798109010e522426e818d02e6084c5ed417381ee06fc00581a102e618f20dfc1a101ee18f40df818d115506fe03a949909b503de07b800b034206fca51807520b2145a0dfc00b2356167207bd4f30b52281c23e8045034214840df84110b3a110413f80f7270215b46bf82d10dae01c440684aa81ef011423e8a07037e145428280f729e506fe03a81090b32021c89e948914fa2b320d0d273031a06fc0d086410c0e51143d18fe912561e747cf87a50862160c0a4867b29da18c49ef86d10b561c442b38043068207d4297868503b612f458f93ab09d60ba431041db8a5e1a141a08043085a18b42c195050c4241e454184bf09d622542c687450e7a319a0d0c1bf031a160c0ed85a903ca482c25686a10b7a068450381c883431ab435d94450f463fa43d28585097a132c88a8b1f2756136c2bc9417113e041c0d084cc83cb16a4a2287a508621e8410781e5140e12f4435848529d90796835800a83b753cc0e4d3db001506fe0c694450f42083c3d287e324e618fc29186430906181c0df85a929e6002c0298653029d06fe30384830c8651143d0820f0f4a1f8c0a48d7f029e002c23e8a07097a05240d287a50f4610c47f494850f0e4e042b741b58a0614142848493011a180a0d4c8ab0015067ea5c863a833318f4257859c831b0a3413f863e83030a6c018932d1f9206343d0414f851a00c484590690012013c026824d269609c420282ce80ef10e4239858b0fba1452010c58b081a159a008c02100ee053c2ce827f002200e402e836106aa0d741b48367273652e48fd87a10c7a12ac3f382b7203207a467a846505660b1c2d488d5131215920a7c02108be3ea467e813080ef165403a805d06c20d9c0af81092126075c1158bb103450086010845f00ba2ec403b822b0466130c19282792126053c769831c827f045c8274021804201dc08bc071028601d430186c30d7e1f7203bc03d00ba0d841ae836906ce158c084918d184e18ec8fd84a2804301741b0835d06d20d9c90e904f0b6a158c2518109184d0046096803d00ba08d45d880210462174c849801100ee0b1c08b8563213e145426e849508ea209c853881b268a4574232938f028212ac2d4863d121a159208bc2c708e610e403887dd098614544838767022e08ec5a280f109de2cfa064c13b0c8d01de09f802100ba08d45d8812d04620da41b0835d248600440329273019249cc1b4836709ce05440c0813b028e18743128ed300ee026209fc02100ba08d45d8812d04620da41b0835d248600441b394b923f649cc09f84e702a2060409d81470c0a15e41728624830327844eb945913c613a444d41518c8e343c26f413f80ca032684f90870245004611a823904620084503805d176200f4096909300fe02f406481390022517446482230b6a12ac30292b70931004613a8d9f0bb2))))) (q (q (q (ReplayFast.packedGroup 6 0xb540c780aa813300c457940918b860982047ca0f0b5e16d47a1408d800a0b642cb406780460174033408b89d22aea043c005039a407c30c86a50d66437203bc9d313920bf44e14073818a0fc2037c1d91dfd019eb2c800480bb07cc0024053a166248201dc28d14c5008e00281910046146400d8197250204dc0ab839c805f0d34002402384ee0012010c0190042008c25e85592992041a011c0050f0a17fc03a925d15ee427c3878f0f020e016c09c8039051a06aa010c01100ea0b1c1d2838f05ae521c1458a6280330064010802308be3ae2011c4e50009008649980211e02008ca5c8f1e804700140088d471a8a230c30786812c620f448fd8ef4804300144008fa91e3d007e0a08005051203b200cd0871e3200146e180191ebe2a8c7c582970b5e1e2400587f11f863d0200cc0051f5220047c5401181160016008868b003e01d4002801100320c948278279029a008400580531ade58ec0904021803e001400c813f064a01d4010845f16fe0a140804019803e008400880230ad2048c032824f0031008e499801f800a0084011802f0ac600ec00f805d29c6128a02ec021002204cc36b402f800a008422f80110c3649cc192904f00ee04fc36b88bb0a32019c5e582850955008e037805d000a00448fd8021005e12f426185630946137c0a8858100760234a82860f09261b5c281934500461e72037c021000a05e431d405d800a008401784c30ac6421c01dc0210ad2039c091402fa9d60012010c005005e09cc008400580221a2c8618021210e00bc0108005093a01bc008860f09d606d4011884300764cc4b1d870f1faa159a01dc02f004200443078005093a01bc27581b50046210c24a84dd04f200ec41588531ab215740b3873b10222a1c324870f28f214c4856813928ee188201dc0110c1e01bc27581b500461e745c04023892a1374412883512862d62002d4810016001401184df12720172011c43b0022520400580310c1e4e1c03a88bb0ac6191c403813b0f2a429cb0c827906561c82002c023210e00140089481001600c430781b500e60a8c01d90410c9212f438789330dae2b5a01dc01100e60a8c30782eb068e4e1c543816f0e8600442dc82eb068e00ec949407385d60d1c008860f270e4cc47e982f90b7205bc949872f0077445449980b708b50016008922704f24cc4397800480470044a40800b0076008c13c87130e5e4cc201dc0112c6252040058b3704f2467c2cc811a8047467c3e485ee804300bc0108011004611dc21d8569024611e431d92011ae2128a011c0110c3652040334021805e004430d852f093a019c01080730076008c2e680870b1a13aa043c011092e141490b8827214e1ff4b4685ff0a4e159a039c49d00de004429785d518c619e47ef852280df15f42c18102807714bc2ea85230cf22a82017c68b0021008609685de803f10ec00886810c1e4e1c8b69143054216a410f80c924390066329800b00a602ea008c011003224bc0058031005e007c02b8087007600840088019125e00bc00f806f001614542ce80730cea0edc2ea85030a9e164c348814a810f004400c8595201a140c039c011003224bc017801f00764994005403b80220064497802f003e002c01886bb0d5a480402b84ad0c7a165441f402f80220064497800b006200ec017863d1272201c26d879501ea1ba4853863f0436041a017c011003200ec497800b00ea514426d802f0c7d00ee0088019160224bc00580210076021c039949b092a209c047859511ea4032047c01900420044580803b010e01cc497800b058e181c136408780220064580803b004201d407a859c80e71454a2885168077004400c892f001600c42678939100e1e54853808f027204ec84f86028043004400c892f2946002a00cc0190042137c26e80110076002c50394890246520c31d847d0c9a19ec10b403b8032193401d85690c02019401084df08ee0044a4d826d104e191c85390e903524cb431d829d09462cac2fe403b803200ec02ec9330ac500ee00c80211272137a010c0190c9a01d42b18021006f4c74005402180320044032847d2702048a008c019006e00443268099033d004601b80210076004404c805d00e616540af8109184212a2039c59521b6057c08481d708260fec03a803d2b16055443088c10346123c5be836b016603cc4699589241d017604c863d2972167201dc0370042002c04c8199001600ec0af80990c7e038425680430d5a1aec2ca807504fe4e6c82987a1097a083cac594150a8a02fcb3790ab0e5242ec083857909ee13b40f58141117e2d1a01dd4b3001500de0108019093a19042c58037001611fca5195b30a4500de2ca866f138e148c499874d0a5d00860d28019004200dc04c863b0c7e22e430e80cd051a57542b740378042006424e93970a45008600c803b2972127433d803700160694010816300ba122400c849d007a13ac2c084dd00e6172c5388a9d09422a42039c163034a0d040ad839b0c4204ec4f1405d803212740b1803d0da20d042ac84eb02b60e6c26e83c1033627f2010c019007652e424e82970cf600dc005803d05d606942b381470f2210a40498373047e090c3d285cd0862202c010850d0b0e3edc2d490af066e579c2a1403b806e002c01e8641003219348fd8039095a09fc04890530f421e8c25e87e71256) (ReplayFast.packedGroup 6 0xc405d964301ea015c7a240bb800a0324052800b006e200401880ed0176015c7a440ed800a008c052800b12723af2064c005006e5254052847f000a0a14052800b048e03248348a5b0f29032600280a5001600dc4008031004603b402b82e6817703cc0024037ab5e00da02fc4dd0a9e315201bd1a1000a032402f8601004600dc16380a500164e5c13680ba80bf001401b805f00460b1c06480a50016181c13691a11e4100de0648005014a00da07ac005014a0722079c13b014a002c018850b20ca05ac3e740ed800a0294135800a819b50ccb0c40c98192017e8d0805e819356bc00280c9014a002c01880cd0f3a1e84412820f01da04ec079825b295e422a066c005019202940058031019a510407640f3800a02940059397017103b600280a5001652a479140cd819a20bc04480ed23423c7a076c005014a002c070c031100d03362a680cd00bf24cc02f40cd800a029400580cd127256bc79140cd800a0294005949b104e032428591d48193001401180a50016468477389392b5e0b1a05dc00500460b1c052800b1e3e4a5c78c40b9a9523e3a02fc68900bd02c600280230161017e00281cd00460b6487980ab00be0d3a05bd25f059902c680083210156017c4ac40a386ae4952046c0110e9e1c0c4cd4087a15256d2019c031012a4c2c2454023800a008c05f8691019212a42cc82d901c20bac1a3849f0d0e073442e831f016202341e4800521e602dc13e4023800a1a4406484a90b320bac1a39397004602fc05b81cd014a002c043800f003a012405c80bb019a028c079803301da3c8c82f8ef681db00c407682371dea0dd477c40ed846e3bca019c005016e4e5c0648691010e007402480b9039a02fc17583470952166405d80cd0146003c07980a5004603b42ef800b03e200cc53a40f38022001405f81cd05d60d1c058836d272e1a442548599027202ec01180b708860efc47480050a36147420f9249221e2a143bc40ed801624e43d440cd800a4e5c34884a90b3202e40438049016e029400586a30d4a18641668503019a00c40a482191b9d03366a692391aa902ee2258b4f10b902e60028691019212a42cc82eb068e4e5c05f80b7039a029400580bb01fe02e422580cd10b902e600280b70d2212a42cc80bb014a002c07f93970046028c10a8d431a9a351c387828d0131028e00280c9010e0bac1a380bf016207341b680a301f6003c00d81572699028e00280c9010e006c34882eb068e02fc05b80b1080202e405180ed026e0c8c28d851d055e443c49b40b986420c7c05c82ae819b350c69a8d4d188e355205dc0f302ae001434880cd0952166405280bf039a177c39f80ba81e7001434880c90952166405280bf039a02dc17583470bbe033405d83db010e100407680ab063e108c42e87730d461a9430c82cd024e40bc55885e7156903b600286910952166405280bf07b6003c00d9397004602dc051830b026e147420f848101d902ee00280a506461dcc1e180ba81db29f43bc40cd800a09e40438049039a1a442548599017e02c405280cd01c203b4190823f001600c45ab806a806700cc11b40ed8bbe112c3b983110175038600280a507860f6c19040cd800a021c00d80c9039a177c34884a90b32008c1758347017e02dc05880a501460c1c18480cd01c204dc28d851d01da0444065815706b24e8415740ed9386274c2f489d081c300141ef8400819b04bc38394790ef208541b6838915662ac42f48aae810f0014064869105d60d1c9cb80b7014a002c80082b3019a10040708087061223c4008800504f2011c05a832d0d4256240f08135235e04e416685ff006245d2043c0052002029c0e685df0d2212a42cc82eb068e4e5c05f80b701620ed41ac86e511e22d3c043830b059a049c11e40e1800a033406481cd0d220bac1a39397004602fc05b82af065a07bc352869d0d56269c42e841f06462b743bc40cd82ae001434880cd01c20324254876511ae07342ef832d24c2196a070c0050896029c34880c9095216641758347004602fc05b80b1039a08541b680ed059a038469840ed800a02fc28e80f9083e0fcc1be8778819b00142259001014e032434884a90b32008c05f80b7060e03341f780f9059a03862d3832c819b001405380bf016e02c40e680a506f2021c13182cd008e0814095840a813315f428280988193001434880a52bd502fe002805f0316029a05dc0bb15ca2b042f58ae0817702ec55f85e7158502ee2f485f315c502de00280b10d1e008c05d818b016e0014a4a80a508fe00140089397017605f40118fdf0af6525434781cd05d60d1c05f84bd08d2345426580c9027256148ec91f5000a1b941ac88010bbe0294005865b04c6117438780cd1a8624e46e140cd8a6a210c41294a927b63552064c0050d1e02fc40081cd0bbe525423480b508d63f7c05288e906264c5432482a10eca196c9b1893501ad02fe05a80050176008c93f81cd05d60d1c0be9495014a4104008894922fa11b493089630b7e02fa05dc005004652547ef868f1002073405282eb014e02ac2ef801b001e007405d8401026e11fc1a38aa3019a170c29b80c8819b04dc246864b0c920c1c3b2865a8193004468a9071252a02fe1ac834919f6037205dc005014e017c058868f016f001440080a5050638d4830872f0896085405c40b1800a)) (q (ReplayFast.packedGroup 6 0x1a042bd806a8123008c048805f002a16a404f949b104e06c41fa8485051a18ba048c02300be014400a8673095215ec0358f03210e0bb478081690a0a31a417185ff088901ae0028011004634b419c80151186183c46c8503150e113c780405f804600c403280150b52017c78280c90baa0144a54882d105e1e2c04480b10bf201ac2fb84f90ce619d42538f0308d202445ce40b1804652a441381b10b5202c42e18f03051a521202fc05f000a008c0688075002a16a40648bd90b322a8c25284a91eca11a4339949b09ba17544168c55188a1e2c27a85f481a3008c5518f6880bf017c2cc802300ea3d9ca4d8827108a429c01884a901a23d8c2be8ba902ce03cc282897c81e705749cf40d1800a008c161883300b63b340a08d0080bf00c400a85a90c02017c7c98595267611a4339828d0c5e21a43d3809502721514281926480bf0014011807517b203242cc84a90ce603447af956b076e017c59a40d1800a008c300807500624fe402d844d02a631a401192971d9102de01193db01ce3d8a030c0231a123c12023c4ed174d0056011801500c2428c25080b70192011c61c80d129e6196c06590070cb630e40798657151617848b840d18d9a252c07b4061800a008c00a85990b1a0344a798261016e032432d86cd00c20114820944d25520d4c07a83550eca1dcc0f68023038a028c0ab8651054e2d0c48840f5800a0fa406b9549014d034607a801480c3008ca798261016e032400a806109421dbc9994061800a008ca79800b0496098405b80c90cb60184b10900105c20d54954904080c3001401180b70192196c00a800f00c241c4954877306a60b8450840c9800a561ca3485de802b008c05b94f30016005437284e301a2367406480231b36356c8c78d9481a3008c0028c3929e6005427186e50dd602dc2548665001604046cd868b0baa365430091a50566400492080d10cad0406011800529e6005427186e5016e12a4332800b049606b200ac4a90d160052076c005004603b207ec02308a503ce002901d21665222045c08b1579030e27b84f11731022e0458ab880e70e2432f4015808a008c05b80d529e600542549071203a01cc1548f5301860d4c1ce8ad100463d4c154800b0d9a1dc43b189531221030e9548ad080e7001401180b701aa41c480e801500e62c341aa80f280e70014011801100c202dc00a80d5203a03f41a982e1015612a4223833d0556030c3b1946100e5030e01180c281fb008c079d2a90185005605b8047002a03cc1a080f681f30014008813c81ef00140118223248207a458640f3800a008c00a8047016e0ab4076c22120fa2c3206ac005004612d200ac023008e02dca7988e5119a032c1e48265002a0354156933e81ab008c00280cb016e2c32065c00500c208b48004015800a004401188e5119a08fc005835506fe0de41c28b0d0036012499f8279002a032c1eb80c501aa0fb407e40d587e604e401240cb800a008c96286b88193092c16440c385560e7c56840bb86d60d940ce40b78366001487a89332082032406a813929e602dc7e988c3036e040413c8127014e0124920823f004a002a05bc0050046421c87a8933008a11c405484a1019253cc05d876d0ec21dcc07980c302ae111c05b82650aa5030e002802314ba02a482094f309fa115c01482ad1ea60d4488a969101f102ee0028023210e43d402284710152410425080c901aa53cc05d80cb0dca252c3b2875925521d2c1a982cd13f2075409480f9018608bc15580f71221032e002801129e6011423884a1015202ec82084d321ea032484380cb0dfa1ce40ab80b701da4452065c005004653cc0228471094202a405d908721ea032482080d5019608543bc87430e8e44543a580b7059a055c05f8127055a0db4053933f071502ee1a380bb01ef254c00540c9a082008c342859929e603dc022947f01921d2a07bc005059a12cc3429091270e164c2cc908729e6129c054846b03aa02fc28e84d328fe02d435b80fd0186040407b80f88203001401184ba81fb008c13090070792316207cc0050046002c06182ab073e114c50440f7800a008c84880a9270e11aca3f836d01ee03e4a269007068503e6011861b01ae0cf424082ad1ea62b1a07bc0230c3603ec06b833d09020ab47a9969081eb12848e740b7800a185405b40f38d56185c4fc40bb804602ea076c0230193138c29240bb86a20994a9040b18046061a052c0230555020600280230022100c0208059152653cc503836901023f0410380ce80af008c13f8efc806f00441dc4023a342001402b8037100202940058031004602ecad782c7016201c428480c91e4231b412440c9800a00dc40080a5001631a4a4d85ff0c12209c2938ef9214e5a3478740b1800a03cc02b95af01ea032405d8037039a1a3c05280ed0566098c05840f5800a02ec01b868f1002029414140f3800a56bc05d8057006e1a3c40080a501e60a0c06440f3800a008cad780a301560acc02b82c7014a262c00540ed800a029400580310046015cad78989058d03269cb8f088177001401b82a105d6015c03d868f292a029423f8a3f0bfe56bc195800500460b1c052800b04da351a02bc005039a00dc34794951fbe200401180a5034a015c23f85df08ba07e43978765211205944f689eb0bce27a202bc0050192029400580371002) (q (ReplayFast.packedGroup 6 0x1804010402b80ca00ac0b486070043148400082c704da00840aa402b8002117c29c4023804604dc0008035008a201c01592d280474f6c0008023008d00ae09c81850055008e000845f026e008c09c818500e1011e6b78154808b000401a92732266056a020c04100ea00bc163404182aa063c0b94001802a010409982ed00be054c096800101ce002a000c04702d6180402f8153008204cc0c582b32cfe259433a85d510da04d453b90a7005e0004094813b0089017e023816b008204cc03a933b031e04d43398129126604b430085d500be002c0c582b32215017e03a8135008204cc0c781290a16011c932816a808f010467e813280830104023805f010604a4037812d1f3e01d40a9816727de001ca77406fa10e011a02fc1810016011c03a93db02a5011e0208835104a04d42be949b1ab2002c0b381808083011c0208aa302a50106421805f026a1414023879d2616052400594bf03021c3c0b392b71b4204a409680411fb1017e6cf80478f3a05ac023813500ea054c985800b031a04a4843858d031204b2023c16b10861e7402381532616052400594bf0302059c1d984dd092a00048ed86230129011e0b585050afa116402d813f00f6001410f8129025a050c24d844d0b32306c2998c34808b079404a4041802a04fc03d8059016a067c100807d022e0274081401d836e088200dc0c507e5005e01a88ab20a61e743d08825041e1e6a00ac0410016005c125801700be01040058031002a006c00e85c32476011200ec00b27b606d200dc07b002e017c020800b0062011c00d801d25ea03f2023c05f0082002c49c86a70dce23ac0a7401d802a170c020800b00f6017c01881f500b6051c0d99284802f017c020800b00622ef40208015008e007400b805f0016052c03d80b7127207640ad4047803a005c02f8041001650cc022c00b00624c24868816e803b005c02f8041001600548348795214e01142e1801c808b133c0208015018604542c98046803b133c03d81a5001600740fa86ef274d007602d81b327d5006e00a85c3022a007200bc06f00be010400584cf002e427c09c80cc802f005c03784cf00be01040058031034a005400d80fb00da1e54853821b27c61bbca668267003b133c2dc85bf01b1006e00b806f099e011400a900525be00742dc85bf0172006c06cd0bb239a064200dc04500be069400a836b06b229ac06e801b03d102e696f8045099e401402f81a50352058c1b5836501b2067400d8090803b01bc02284cf200a010400e80c300be069400580b902c60364059c01b016607a205cc27f020203fc55b401d80de133c022805f034a010400580150b86007405c9005274e0334a518f4a819b09fc06640b9802a170c022805f034a01047bd817f03fe0d641a8837b03ea044410e401d802a01bc267804500be0694020801d041a4f0c0b8894f0121005e03784cf008a005408a801703da358410693c2802f01bc00a80b90262167c00b8587040e538208ac015017204c42cf8017099e2f4c93e925d09c102e628686f0802f133c00a801724ba0812037c01500de170c02f8041001600c483f94d10f2a429c98480b91e8a35a46b581d912723d0205cc041001600c483f87950fa600542d4828f23d901be037805f0082002c01881a520d21e543c990a7104a4c2405c89391f1601740dc968680df010400590e90f42083c834805e8047008c037403b804600ea010c02300410016002802302290896011878d000900460088708818b0044062422180462c34002421f85ba001210cc01109fd085e6a780048427130400242118f560012103c011074108165ec800484030b14002409d804602720ffc01119f507e600888a883eb00442a441f38022008c5c541f18046483a0f6c011117d07ae869800483d3191400241e780220d8a015c0230055079601189b28053008c01441db8046249200bc011002d076600888d883af00442d241d580460e7a0e6c0111195072600888c6838b4d4c00241bf802215420dbc8c3000906d6011930e80b7008c02d41b380463d4a075c0eb000906c6b028004835b588400241aba16600120d4c0112649068e49b8004834349a4002419fab3200120cdd1730009066685e8004832f48f40024193953600120c8c0111159063e4198004831b4dfc002418ba05a0012067c011019d061e00887d6815302a40024185a13600120c1c4330009060646e800482ff008c803417d8046349a056c0ad000905ee0118d2c82f3008c695417380463b220b7c0231ec105ae0118f5a82d3008c781415f80463d920adc0231ebd05560118f0082a7008c77e4151804636520a7c0231b21052e0118d8a827f008c6c1413d80463d8a09bc0231dfd04d60118f588267008c7ab41318022124a05ec011017904be0118f04825b008c7ae412b80460b82094c0231d89049e0118eca8247008c763411b85b6001208bc0110421044601182ac8207008c153410180460ac2068c02304bd0326011825c80b3016400240c380460982058c0231e5502ae0118f28814f008c776402d802200b204fc0ab00090246053800481174004002408383220012040c17d0009017e020805f0015011e56c86c91742022c06180471735014e002805317b10106002805908fa0104040808280d7166450c405fa356017c499802300be01440488f032c62) (ReplayFast.packedGroup 6 0x82c29d801a811b000c01780eb1a0a0e141a9835506b204ac11081a3013e1564867820b0b3e21c2042ccfd022101ee042800301fe01ec0178cfd014a04440468653258a0d041f484890449023667e807b0222029413c8c1f19fa01ec08880a5001e00540178f171a7a0d049d3886f18b213447fe81f900fd021600a80032976272a03dc003000a01ec13f89c480f7000c002827f005e00542c990c3094a28d40cb809109f628f43b185470a96293c28980a3255101e607f8002805f00bc0014053800a43a43d287a10b0a083c03d4003807a014c03a80592676165406481ad011a01e4072877b19fa005402980850016032c032933b148e000c0f840e5810a014c03a8059012249fc2ca80790e824cec2a08c20810b03f4029407980a60164048859526761d8c03c944d0382152a03cc053267624cc7c980c900160e1c072830c80a70164064808501d6430c2c984a5021601e402981238442089408bc233168102162c980c900b206b40488cfd095212940298205010a029401f80ef0016042c0ed4085804228d44e284f11465014e2548cfd004207e433192fd02261564029808502222b42074c0e91a0902b60068d48810f0114043885b05660124056410b802a52ec0cb80c90cc607e410581e881ef003c0d694630121019600c806500b203f401e800b01960bb411040e5802a049a06dc03d022d026e01e800a80cb00bc00ccaa30042006404d803900ca01d44478f8a80cb371c00780590192004c0d681c505663e3c77180a903d62624032409b89860084829408b889a015607e81de8033015406d800500b2071400c84c300ea022c0b9809b0161022e06d80050115015630d802101b6001401f80e300aa006206dc4610031015601c8059038a06b42618075001e03f400580cb08c60eec0cd81430db6347463d80548117006402c809102ce21e440c883516b90066a59861b00b2071401c80210c0e006497181228033186c00980c90566036c01081a50116006206dc9550279022e285810880f70114035c30110b60acc024808a80cb03940834051800a535c3d0820f00a1003e0e984a90b26019400780db0272005459381d3095216641a8835f1a0a273407f905b1a71003e007806580b200f40c3400f802a036c59381d306a20d7c1978335001e010c06e81cf1a09003e00a8b2706a20d7c197833500ca341406e800f0122059c03584c3021634e2035c07b1ad207f46a0406586a20d74032807b00ea59cc0358d6904824eb42768a1680d701d41a8835d00ca01ec00a84c31b66358c2be824100d5036e00a8b270d5e0d741a886b5065e04b403a81b12bea036c28f800f008600f407d801d012201940e3812901ee130c6e290d51ad103de03d81d3150203dc50a412d802a2c9c1a8835f065e0cd406d80df1a0a00f2094c07b275a358a093c197011606b40ed94bb007e045e07e800a8007000c99d89330585038e01f80e2821f36d4084c495021d000e0c7933b00ea0084088810900b2032404881ad0566059c04681171db60484303898902820e3c0019366822f01d4102811709ba2f9a08bc075040a165426e8be30a9e155c087c607226a44a4413950a811b199c0464109a67619cc00088ab0f42083c3d2843100623edc2d4918101160acc04340e3821e00ea05bc38f0e2a02dc11393f2818700d49ac4061821a00ee084800a805f0054a5d8f9280430a3401081b303aa09e40178059019208841169632805f09fc00240218366075413c80610042038c13f800502a20164061803b1a1e00bc0934021802a0084a5d93e480c300540f2811700c2038c03a92730075045e13f816e81c709fc0af4061802a07942828061268e00ea030c01503ca038c030821f0365038e36d8c830fb9031602c810d01f1030e99d81d302c2063c2ca8059035a0b0c06285c503d500860fc801500b2032401f81ad29be198c071802101850046008821681df0d5c07780e9039a002c10181f2819b0d640548059007a0434048800b036604441bc80cd0b9e0ef208ac0bf01520db207bc2fd14cd038610780e0810b0214954925c81db0e0468240238086008c076820901ed044e1aa83530255032602c808a8187076c076406580ca0322023c0650185002e023800a821f043c0054105820a002a086c10d0015042612c800a80fb01f4005410384a2002a03cc079001503f6084800a807b00f4005403f807e002a02cc0590015039e09c872281cb0d641e940d981ca0012066c35305dd02e63ba8798816f05143b440b388360012053d17b000902768d580048113236c00240878de6001203fc0b5016501ce372807280df42ac002406184fe01ea02fd4a3000901468508004808f016403f404584960012020c0151b7d00de82d8980805f010c349402b80b605340a381368047010c076822306820442010c59f0b8d0016010802300562a8c03a815f02b6053c00281730286000426181d08057008455180230042000424a8d6f2936052c0b78827000a5584091402380423e4c000806515190086011800100a200840158dd1000200d489988070cfa05ca015c021004633f40178001006a44cc403808702bd00860288001004601ec0bd80210226056405a8195008205a4a4d90d5104e20bc053881b01123622010c17b0046000403d82c7005604bc0108061006e007c02d402182d2)))) (q (q (ReplayFast.packedGroup 6 0xf402c8b410daa005a024c03d0d320d1402480b502ae02fc06280d680930d14395869b00b2024401e8011000e0694211821707e202940778d9f03d1011650682fd14b1010e0028a2105fa2a9a017d0870145005e02c81ad0091004621180110682010c0078007034a005c02c80c900c206b40178035008a012608a8008808b052402c8091035a010c03080c9001e01142c681ab210e068407c81db046603c400580bd018227944f084e913c501160a48059012206b40108015034a01fc0f490cf044a03bc06e8685097a0eec0008b1f147619ec7c2403580060164048801506d22e4c1109505210e02ea017c003002e03241598059035a010c03084230022001c009802f006300848398003002601640d6800f034a371c7c78115210e3b8c0dc92b71f1500be001800f002a06940008db11f023e0c08a867b0d0a025c07389ea802f108c0088015005e00c400b4011802a1a2c109801080634f6c003402f800e00bc010807b273500461a0872f131e055c008402f8e5e108c152898f28ba1a2c9e64011802256b200bc00300be3e02004c059022e0882003c0090846001c00b8059012207040ae802581b601640d680c903b6000c03a820501b6032c01e805901221664551800f002a1a14478818301c60e1c10c8741005e1e0200bc009000e16642118054800f00242118007008a005a00cc0031f0a15f47c040178b32077c07d8031154601b401091a6800f000c2118009002a00645518599004a059c00b800100ea04e40ae90f704fe1e747cf8035000e3b740838f81222e0eb404c40078006002403a801500322a8c2118599002e00940b3813902ba000413f90f70f4a10c43ce8f9f006a012c76c8f6b0a16494408e83ad000e3c2c0248f828097000c0048075002a006455184230b32005c012816702720574000827f006a00c4282804b03c63b3a025c003001201d400a80191546108c2cc8017004a059c09c815d000209fc87b879d006a1e8c7f487a1041e00c49fb80072aae01246858f708093000c0048019154604e487b87a1041e00040ae827f0d0a044451d82fd10b500d600180011efe3e1476d80b70241009600b8031000203cc0ee809104fe006c07d80490fee025200bc0811a450026012827f006a005402688ab0f421e943f18fd71a6e34ec0188017074a012c7788241238a4eb4063800906e207ec19d87ef278a0ff41ff826e8097000c0268015004a09fc01a8f1111561e841078d371a76005c1d2804500de216c07d8371009e4b14163804b0f6d013601a8071004a09fc9cd87a1041e1e943c58031002e0e94ad88045014e01bc33c80ad20a601a41ff8371009a10bc40982292a8901c60018025006a09fc9cd87a10fce005c7f893710f1216a496e8f1b1de6267c78e4035804a005c211803500c7017402c80c900c600f4397868b1b3e0354089821500fe03e2031c72f0e2e084202ec00304fe00547888d3d010a04e403887cb007a02d405f8f17018a308c0db4035804a005401a8f1500af09fc064801500ae1f2c78b40578006005478882b3210e3c4c2828108806b000c0128039006a22f478d4035ad060092019c00300263c72012c02502d200040109072804b000c0be8179026e00046cf801f8fba055200bc003002e000409b801f1b3e05540158848803f000c02d800102d200ac14e8c1c802f007c02e803329ae1e843f3801725ba015a00bc01f00c60174012803304fe15ec01a849b002d00d600180351e39015e00195e8806b141401a403380060054788805d0b1a3c4c0128f1706de007a012c00300ba15ec00a801f00c60234788858d1e26141402b8bd500663c543ce87a10f463e7c41a820f1fd20092046c01f00ba1634a6b87a10fce4b7400194d70f3a2094a4d8f18806b00d406183c51409017600f8015299d009600180151e22053469b8d3b036e140c329827f084a109c022802500da001c026804f0ffe1ed444b87c7011a3c4c06c805c811b053440180990afa13b41d693370ac2047c0ba405d80ba0b1a00fc42300c6021c02c81ad01220324088801f0442076c1198059007a026c0df8b41017a070c1d8401f8846018c043801f029a01640488167035a003c00a827f011a3c5469e80b7013d0236001842300c6021c088801f029a0324159827f268a1e943f18757007a02a402c81ad017e2d0404681e1254a485200fc0030846018c0438059035a003c00a80131a863c4478e801f013f0b1c08a808d800602fc02c80a9007a2d040668061134e07ba043c063000601640438d410026350c00a8f1d035a3c4400f91fb007a0b1c77980610229021e13f814d2d0a021602c80150122059c6cf8f1316ba213c42890a710523002031c0031a663c2469780151e0e018c0838d9f0fba0482031c607002a018c7834079802a2c0a028c003002604f2017c00311a1006e577800380060144017801b027202ca017c079005d01460178003003604e400a8cfd00a207dcb0c807b81c21e82028c163003500be00d8159005e0b1c001805119fa005478a8057000a22ac3d0820f0f3a3e7c00d8139008a19ec043802502ce001c0b18c3d023101460288002803700bc0018cfd00f603ac6828385003600840228a08803701ec001802f01d634141bd835306b203b467e8085014a21bc021808d0036427c03f80de8037003c2688ffd0262) (q (ReplayFast.packedGroup 5 0xcc02d81b7017202740318086801b00345518d9f2d0605e400f40a782ce0242052c2b300b1028e00c81ac812300640484059813a032200cc09d00b1005600a80188037005400d409f802a25a2009c015021d000e0018012812f000c00a80968133000c00a84d4800b00144af400f801e07aa047c00f03cd023600a8003011d0226007865e810b003c0e44083800606e2040c00f034101f6007818280f700140dd4079802a3e2203bc0031b8d01ce0028a6c80e3000c0b7406f802a3b72036c00514d101ae001815a80d3000c00a8f8280bf000c78d405b800604da02ac0030e71014e0018f40809f000c7c6404d802a3e12025c0151e29012600180151f01011e00a80031efd011600a8db8808700540018db0807700140de402f80063b92016c0151a25009e007836c803b00540018f38802f005479d4011800602aa003c0031de5001600381a50022001400b8429003a000401e8059005e009c016807f210e014401080a0805f000c000814b02a20a74ad34027804e001401e80110056026c01d802f01ad00ee0018005004e00ac04d80c90466001c0d28011002e10a400e8059012206b401e800f002a059409280bf03320f2401d80dd02022eac52b83a8806f009c07a802f8db247fa015c03d020a031200ec00300b2024401e80c9001e00543458d9f094e01fc0eb802d005608cc00e9585184601f4039823c802f000c0028059012200f40648011002a001c0d2842300b6005c3458d9f094e01fc0168233003a56146118105018a01f45a786a8802f004402d800500b2024401e80c9000e069400b86850222048c00181a50a9a020c0c9827f2169005e008810700b60a0408880d2800b001c0088005085201e40028673289609fc0294011800600540038011002e0014023824b005e19cc34585cb1436023c98581490f4a1e842c2820f00d6000c0478969098600da017c011002e011c0028007034a108c0258049005e0134022402f8022005c0238423000a0bcc044824b002a00bc02185e7068628740b68668805f005c0088047000a00bc00b80050022092c023800708560e9430d872f1b3a288c3ac86c128d628943c786f5111a05da026c33d07d61aa40d381af127e03a403b4045808a0012025c00505ee0bec50f404994fe0012017c021014a29fa00bc059012206b401e80c90022001c0d280170092055c017800b009602f2017c059012206b406480cb03b600bc06840178192003c19e8017009a026c06580d0809b016404881ad019206fc025d0cf0466421c11040498006012402c8091035a00f40648011001e005400381a508462a940868017219e367c0528700802f) (ReplayFast.packedGroup 4 0x3600180a500160034000809f012e004c024801d048659ea009c003013a003404b800b001f027c000800500ae012a002c0a70b060014049400d8006002c00790530986023485b400b814a0034007801f0016010c01685090026010c2c6908703120102005c0a300b20064001809d001a007c000867b001e00fc017809700c2009c1b38103023608cc042800b004603c405e80cf0dbe4ed2013c01901460164048809d01ee0884040802701121a1403f80ef01362b245f28a7d135500be04e809101c601f408180da803f3ea4006400f80060082006c0030042000c006804500ee01940508d4c801b000c006800100e201940508168801b0274001803f001a0124037814300c21f2c03c800f210e012c95b804c801b000c04e803f00ca020c1dd84c300be01840184003813a000c6cf82051b3a0034035803300a100360538003000200346ce857b029200149b44003814e00346ce857b003e000c0a494d7000b40a403d400380b202740068d9f000600140278d0f005e00f40044005814e007c0068d9d0af606dc8de80b90f9a00ec07d8d9f040a01b4279800500e61b2c04c401f813a367c1028d9d003e000c0348047006706dc26e80b900d9007e053800d1b3a15ec0a4807b2c8a1f32006c09d1546003402e8000801b02745518d9d001a))) (q (ReplayFast.packedGroup 3 0xda002c005000e000c005809d001d001e001800500260122002d3450f4624ac008800512de003400580a700a6001c2c0807a800b0044001800d00164d143d18fe9000a130ca6981cb1e3e16dc77a401184fe000c0108003014a00e404a87a50fc6005c038943f0021005e001800d007202543d18fe90986534c0e580b10b6e057a00ac0bf0001003603380008017000400c81c48003027400680650b32000409c808b00350006006800b0002000c04e806500ea005400e4001813a002c006806500ea004c00080170afa007605780db01fa032c00e4001814a0034032800128a6304200ec1f10049004e00087d90039) (q (ReplayFast.packedGroup 1 0x1a6435186e5001200d402a868500521de2002c005027202740008019007a2d0436a8001002a006404e800b0146003401e8b41016a00ac07c809b269a) (ReplayFast.packedGroup 0 0x14600540008059013a000c0058005007e02d40308085011e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36566 : (runProg 6 (evenMask 217) (s36566,get4 s36566 0) p36566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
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
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h21 h35 h36 h38 h44 h52 h72 h74 h85 h99 h102 h103 h104 h108 h116 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s36566 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z909,(R (R Z4780 u8 8) u72 72),Z909,Z909⟩,⟨(R u27 Z1559 27),(R Z5548 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2703 37),Z6776,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z189 u72 72),Z3861,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1099 21),(R (R Z4872 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1879 37),Z5930,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u104 Z2888 104),Z7112,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u44 Z585 44),Z4144,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1224 u8 8),Z5085,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6236,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z3138 121),Z7429,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z754,(R Z4572 u36 36),Z754,Z754⟩,⟨(R u91 Z1426 91),Z5348,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2442 44),Z6454,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u128 Z3316 128),Z7756,(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,(R (R Z4796 u8 8) u72 72),Z932,Z932⟩,⟨(R u91 Z1598 91),(R Z5757 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2758,Z6804,Z2758,Z2758⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z3982 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1134,(R (R Z4894 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u104 Z2054 104),Z5982,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2934 121),Z7164,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4206,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1252 u72 72),Z5112,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2329,Z6286,Z2329,Z2329⟩,⟨Z3192,Z7481,Z3192,Z3192⟩⟩,⟨⟨Z775,Z4658,Z775,Z775⟩,⟨(R Z1498 u85 85),Z5387,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2523 121),Z6510,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1001,(R (R Z4812 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u128 Z1642 128),(R Z5787 u36 36),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨Z2788,Z6869,Z2788,Z2788⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4018 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1157,Z4948,Z1157,Z1157⟩,⟨(R u44 Z2119 44),Z6024,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2953 57),Z7318,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u6 Z679 6),Z4286,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u74 Z1350 74),Z5159,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2374,Z6326,Z2374,Z2374⟩,⟨(R Z3234 u64 64),Z7552,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z804,(R (R Z4734 u8 8) u72 72),Z804,Z804⟩,⟨Z1514,(R Z5421 u36 36),Z1514,Z1514⟩,⟨Z2585,Z6654,Z2585,Z2585⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1038 u116 116),(R (R Z4846 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z5839,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨Z2830,Z7070,Z2830,Z2830⟩⟩,⟨⟨(R u74 Z511 74),Z4062,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1196 u85 85),Z5047,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2217 u99 99) u108 108),Z6131,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7383,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z713,Z4364,Z713,Z713⟩,⟨(R u91 Z1387 91),Z5214,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2405,Z6360,Z2405,Z2405⟩,⟨(R u128 Z3300 128),Z7675,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z830,(R (R Z4759 u8 8) u72 72),Z830,Z830⟩,⟨Z1535,Z5478,Z1535,Z1535⟩,⟨(R u52 Z2648 52),Z6733,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3602,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z914,(R (R Z4784 u8 8) u72 72),Z914,Z914⟩,⟨(R u27 Z1566 27),Z5584,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6782,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z193 u72 72),Z3874,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 (R u6 Z1103 6) 21),(R (R Z4878 u8 8) u72 72),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u101 Z1898 101),Z5958,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u104 Z2895 104),Z7118,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u74 Z602 74),Z4156,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1229,Z5090,Z1229,Z1229⟩,⟨(R u37 Z2285 37),Z6245,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3149 121),Z7438,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z760,Z4608,Z760,Z760⟩,⟨(R u91 Z1430 91),(R Z5373 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u128 Z2464 128),Z6471,(R u128 Z2464 128),(R u128 Z2464 128)⟩,⟨Z3322,Z7766,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z954 27),(R (R Z4800 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1620,(R Z5764 u36 36),Z1620,Z1620⟩,⟨Z2768,Z6824,Z2768,Z2768⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3992 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1143 u85 85),(R (R Z4899 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z5988,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2938 121),Z7295,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z654,Z4226,Z654,Z654⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5128 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2345,Z6302,Z2345,Z2345⟩,⟨(R u128 Z3196 128),Z7506,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z783,Z4676,Z783,Z783⟩,⟨Z1502,Z5392,Z1502,Z1502⟩,⟨Z2541,Z6522,Z2541,Z2541⟩,Z3382⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,⟨(R u52 Z1007 52),(R (R Z4819 u8 8) u72 72),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1646,Z5799,Z1646,Z1646⟩,⟨(R Z2800 u102 102),Z6876,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4026 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u21 Z1162 21),Z4962,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u74 Z2150 74),Z6110,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2974 121),Z7338,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u6 Z686 6),Z4300,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1355,Z5171,Z1355,Z1355⟩,⟨(R Z2380 u102 102),Z6337,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u128 Z3247 128),Z7559,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z810,(R (R Z4740 u8 8) u72 72),Z810,Z810⟩,⟨Z1518,Z5428,Z1518,Z1518⟩,⟨(R Z2589 u116 116),Z6665,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3817,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 Z1044 21),(R (R Z4851 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1752,Z5853,Z1752,Z1752⟩,⟨Z2850,Z7077,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z544 91),Z4092,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1200 u85 85),Z5065,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2224 44),Z6147,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7390,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z726,Z4448,Z726,Z726⟩,⟨(R u91 Z1391 91),Z5282,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2414,Z6378,Z2414,Z2414⟩,⟨(R u128 Z3304 128),Z7685,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4763 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1540,Z5493,Z1540,Z1540⟩,⟨(R u52 Z2654 52),Z6738,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z921,(R (R Z4788 u8 8) u72 72),Z921,Z921⟩,⟨(R u91 Z1584 91),Z5606,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2732 101),Z6790,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z3881,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨Z1108,(R (R Z4883 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u101 Z1903 101),Z5967,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u128 (R u104 Z2905 104) 128),Z7126,(R u128 (R u104 Z2905 104) 128),(R u128 (R u104 Z2905 104) 128)⟩⟩,⟨⟨(R Z616 u108 108),Z4170,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1238,Z5095,Z1238,Z1238⟩,⟨(R u101 Z2310 101),Z6252,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3166,Z7447,Z3166,Z3166⟩⟩,⟨⟨Z765,Z4622,Z765,Z765⟩,⟨(R u21 Z1461 21),(R Z5378 u36 36),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u128 Z2471 128),Z6476,(R u128 Z2471 128),(R u128 Z2471 128)⟩,⟨Z3341,Z7846,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3661,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z971 91),(R (R Z4804 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1630 u64 64),(R Z5774 u36 36),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2777 u38 38),Z6833,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z429 u10 10),(R (R Z4002 u8 8) u72 72),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1147 u70 70),Z4916,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u121 Z2093 121),Z6008,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2942 121),Z7302,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z666,Z4246,Z666,Z666⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5134,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2353 u38 38),Z6306,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u128 Z3200 128),Z7512,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z793,Z4696,Z793,Z793⟩,⟨Z1506,Z5403,Z1506,Z1506⟩,⟨(R u52 Z2554 52),Z6548,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3388⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3753,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1018,(R (R Z4824 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u128 Z1650 128),Z5814,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R Z2805 u102 102),Z7056,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4034 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1180,(R Z5018 u36 36),Z1180,Z1180⟩,⟨(R u74 Z2162 74),Z6114,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2978 121),Z7347,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4320,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1378 91),Z5179,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2386,Z6342,Z2386,Z2386⟩,⟨(R u128 Z3292 128),Z7638,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z819,(R (R Z4746 u8 8) u72 72),Z819,Z819⟩,⟨Z1524,Z5443,Z1524,Z1524⟩,⟨(R Z2593 u116 116),Z6680,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3472⟩⟩,⟨⟨⟨Z175,Z3823,Z175,Z175⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1761 u102 102),Z5864,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2857 u103 103),Z7084,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u91 Z554 91),Z4108,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1206,Z5074,Z1206,Z1206⟩,⟨(R u44 Z2230 44),Z6158,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u52 (R u44 Z3072 44) 52),Z7401,(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩,⟨⟨Z738,Z4502,Z738,Z738⟩,⟨(R u27 Z1400 27),Z5321,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2429 u103 103),Z6390,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u128 Z3308 128),Z7695,(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨Z883,(R (R Z4768 u8 8) u72 72),Z883,Z883⟩,⟨Z1548,Z5503,Z1548,Z1548⟩,⟨(R u52 Z2662 52),Z6746,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z927,(R (R Z4792 u8 8) u72 72),Z927,Z927⟩,⟨(R u91 Z1591 91),Z5675,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2748 u85 85),Z6796,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z3974 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u6 Z1112 6),(R (R Z4888 u8 8) u72 72),(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z5971,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u121 Z2930 121),Z7135,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4190,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1248 u72 72),Z5100,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2317 101),Z6272,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3180 u64 64),Z7474,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z771,Z4638,Z771,Z771⟩,⟨Z1483,Z5382,Z1483,Z1483⟩,⟨(R u128 (R u104 Z2481 104) 128),Z6486,(R u128 (R u104 Z2481 104) 128),(R u128 (R u104 Z2481 104) 128)⟩,Z3355⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3668,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z980 91),(R (R Z4808 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1635,(R Z5780 u36 36),Z1635,Z1635⟩,⟨Z2781,Z6842,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1151 21),Z4943,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u121 Z2109 121),Z6020,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2947 57),Z7310,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z671,Z4258,Z671,Z671⟩,⟨Z1329,(R Z5153 u36 36),Z1329,Z1329⟩,⟨Z2358,Z6310,Z2358,Z2358⟩,⟨Z3209,Z7525,Z3209,Z3209⟩⟩,⟨⟨Z800,Z4724,Z800,Z800⟩,⟨Z1510,Z5409,Z1510,Z1510⟩,⟨Z2573,Z6560,Z2573,Z2573⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1029,(R (R Z4834 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5820,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2815,Z7063,Z2815,Z2815⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4042 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1184,Z5029,Z1184,Z1184⟩,⟨(R u44 Z2171 44),Z6123,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2982 121),Z7356,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4336,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1382 91),Z5187,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2392,Z6354,Z2392,Z2392⟩,⟨(R u128 Z3296 128),Z7647,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨Z826,(R (R Z4753 u8 8) u72 72),Z826,Z826⟩,⟨Z1528,Z5462,Z1528,Z1528⟩,⟨(R (R Z2641 u99 99) u116 116),Z6701,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3496⟩⟩,⟨⟨⟨Z182,Z3835,Z182,Z182⟩,⟨Z1095,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1095,Z1095⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z5882,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,⟨(R u52 Z2866 52),Z7092,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z560,Z4122,Z560,Z560⟩,⟨Z1214,Z5079,Z1214,Z1214⟩,⟨(R u44 Z2239 44),Z6164,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z3118 57),Z7409,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z749,Z4546,Z749,Z749⟩,⟨(R u91 Z1422 91),Z5334,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2434 u103 103),Z6396,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u128 Z3312 128),Z7724,(R u128 Z3312 128),(R u128 Z3312 128)⟩⟩,⟨⟨Z901,(R (R (R Z4774 u8 8) u36 36) u72 72),Z901,Z901⟩,⟨Z1552,(R Z5532 u36 36),Z1552,Z1552⟩,⟨(R u52 (R Z2671 u36 36) 52),Z6768,(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z910,(R (R Z4781 u8 8) u72 72),Z910,Z910⟩,⟨(R u27 Z1560 27),(R Z5549 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2706 37),Z6777,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z190 u72 72),Z3866,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1100 21),(R (R Z4874 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1880 37),Z5942,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2889,Z7113,Z2889,Z2889⟩⟩,⟨⟨(R u74 Z592 74),(R Z4150 u36 36),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1225 u8 8),Z5086,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2276,Z6237,Z2276,Z2276⟩,⟨(R u121 Z3142 121),Z7431,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z755,(R Z4580 u36 36),Z755,Z755⟩,⟨(R u91 Z1427 91),(R Z5353 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2448 44),Z6456,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3317,Z7757,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z933,(R (R Z4797 u8 8) u72 72),Z933,Z933⟩,⟨Z1606,(R Z5758 u36 36),Z1606,Z1606⟩,⟨Z2762,Z6818,Z2762,Z2762⟩⟩,⟨⟨Z343,(R (R Z3986 u8 8) u72 72),Z343,Z343⟩,⟨Z1136,(R (R Z4895 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z5983,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨(R u121 Z2935 121),Z7165,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z645,Z4210,Z645,Z645⟩,⟨(R Z1253 u72 72),Z5115,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2339,Z6288,Z2339,Z2339⟩,⟨Z3193,Z7486,Z3193,Z3193⟩⟩,⟨⟨Z776,Z4662,Z776,Z776⟩,⟨(R Z1499 u85 85),Z5388,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2525 121),Z6512,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3376⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3742,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u52 Z1002 52),(R (R Z4814 u8 8) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1643,Z5789,Z1643,Z1643⟩,⟨Z2792,Z6871,Z2792,Z2792⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4020 u8 8) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1158,Z4949,Z1158,Z1158⟩,⟨(R u44 Z2128 44),Z6105,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2954 57),Z7332,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u6 Z680 6),Z4288,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1351,Z5160,Z1351,Z1351⟩,⟨(R Z2376 u102 102),Z6328,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u128 Z3239 128),Z7554,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z806,(R (R Z4735 u8 8) u72 72),Z806,Z806⟩,⟨Z1515,Z5423,Z1515,Z1515⟩,⟨Z2586,Z6656,Z2586,Z2586⟩,Z3458⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3813,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1039 u116 116),(R (R Z4847 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z5843,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨Z2836,Z7071,Z2836,Z2836⟩⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,⟨(R Z1197 u85 85),Z5048,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2219 u108 108),Z6132,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7385,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 Z716 74),Z4402,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1388 91),Z5215,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2406,Z6362,Z2406,Z2406⟩,⟨(R u128 Z3301 128),Z7676,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4760 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1537,Z5481,Z1537,Z1537⟩,⟨(R u52 Z2649 52),Z6734,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3603,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,(R (R Z4785 u8 8) u72 72),Z916,Z916⟩,⟨(R u27 Z1571 27),Z5586,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6783,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3875,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1104 21),(R (R Z4879 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1899 101),Z5960,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u128 (R u104 Z2899 104) 128),Z7122,(R u128 (R u104 Z2899 104) 128),(R u128 (R u104 Z2899 104) 128)⟩⟩,⟨⟨(R u74 Z603 74),Z4158,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1232,Z5091,Z1232,Z1232⟩,⟨(R u37 Z2291 37),Z6246,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3150 121),Z7439,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z761,Z4610,Z761,Z761⟩,⟨Z1446,(R Z5375 u36 36),Z1446,Z1446⟩,⟨Z2465,Z6472,Z2465,Z2465⟩,⟨Z3326,Z7834,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z964 91),(R (R Z4801 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1623,(R Z5765 u36 36),Z1623,Z1623⟩,⟨Z2771,Z6826,Z2771,Z2771⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z3994 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1144 u70 70) u85 85),(R (R Z4900 u8 8) u72 72),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z5990,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 Z2939 121),Z7296,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z657,Z4230,Z657,Z657⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5129,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2348,Z6303,Z2348,Z2348⟩,⟨(R u128 Z3197 128),Z7507,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z784,Z4680,Z784,Z784⟩,⟨Z1503,Z5394,Z1503,Z1503⟩,⟨(R u52 Z2542 52),Z6524,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3749,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u52 Z1008 52),(R (R Z4821 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u128 Z1647 128),Z5807,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R Z2802 u102 102),Z6881,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4028 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u21 Z1163 21),Z4964,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u74 Z2152 74),Z6111,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2975 121),Z7340,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z687,Z4302,Z687,Z687⟩,⟨(R u27 Z1367 27),Z5172,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2381 u102 102),Z6338,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3251,Z7564,Z3251,Z3251⟩⟩,⟨⟨Z813,(R (R (R Z4741 u8 8) u36 36) u72 72),Z813,Z813⟩,⟨Z1519,Z5431,Z1519,Z1519⟩,⟨(R Z2590 u116 116),Z6666,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3469⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3818,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u21 Z1046 21),(R (R Z4855 u8 8) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1753,Z5854,Z1753,Z1753⟩,⟨(R Z2853 u103 103),Z7079,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u91 Z546 91),Z4094,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1201,Z5066,Z1201,Z1201⟩,⟨(R u44 Z2226 44),Z6148,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7395,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z728,Z4470,Z728,Z728⟩,⟨(R u91 Z1392 91),(R Z5317 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2415,Z6380,Z2415,Z2415⟩,⟨(R u128 Z3305 128),Z7691,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4764 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1543,Z5494,Z1543,Z1543⟩,⟨(R u52 Z2656 52),Z6742,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,(R (R (R Z4789 u8 8) u36 36) u72 72),Z922,Z922⟩,⟨(R u91 Z1585 91),Z5661,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2734 101),Z6791,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3882,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u6 Z1109 6),(R (R Z4884 u8 8) u72 72),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5968,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u57 Z2918 57),Z7131,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z618,Z4176,Z618,Z618⟩,⟨Z1240,Z5097,Z1240,Z1240⟩,⟨(R u101 Z2311 101),Z6256,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3175,Z7448,Z3175,Z3175⟩⟩,⟨⟨Z766,Z4624,Z766,Z766⟩,⟨(R u21 Z1467 21),(R Z5379 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u128 (R u104 Z2475 104) 128),Z6482,(R u128 (R u104 Z2475 104) 128),(R u128 (R u104 Z2475 104) 128)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z973 91),(R (R Z4805 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1631 u64 64),(R Z5775 u36 36),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R Z2778 u38 38),Z6834,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4004 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1148,Z4917,Z1148,Z1148⟩,⟨(R u121 Z2096 121),Z6010,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2943 121),Z7304,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z668,Z4250,Z668,Z668⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5135,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2354 u38 38),Z6307,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3201,Z7516,Z3201,Z3201⟩⟩,⟨⟨Z796,Z4700,Z796,Z796⟩,⟨Z1507,Z5404,Z1507,Z1507⟩,⟨(R u52 Z2555 52),Z6550,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3390⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3754,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1021,(R (R Z4826 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u128 Z1651 128),Z5815,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2806,Z7057,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z502 74),(R (R Z4036 u8 8) u72 72),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1181,Z5021,Z1181,Z1181⟩,⟨(R u74 Z2163 74),Z6115,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2979 121),Z7348,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z700,Z4324,Z700,Z700⟩,⟨(R u91 Z1379 91),Z5183,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2388,Z6343,Z2388,Z2388⟩,⟨(R u128 Z3293 128),Z7640,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z822,(R (R Z4747 u8 8) u72 72),Z822,Z822⟩,⟨Z1525,Z5451,Z1525,Z1525⟩,⟨Z2594,Z6681,Z2594,Z2594⟩,Z3489⟩⟩,⟨⟨⟨Z176,Z3824,Z176,Z176⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z1763 u102 102),Z5866,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2859,Z7085,Z2859,Z2859⟩⟩,⟨⟨(R u91 Z555 91),Z4110,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1208,Z5076,Z1208,Z1208⟩,⟨(R u44 Z2233 44),Z6160,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7405,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z739,Z4506,Z739,Z739⟩,⟨(R u27 Z1401 27),Z5322,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2430 u103 103),Z6392,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u128 Z3309 128),Z7718,(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z894,(R (R Z4769 u8 8) u72 72),Z894,Z894⟩,⟨Z1549,Z5506,Z1549,Z1549⟩,⟨(R u52 Z2665 52),Z6764,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,(R (R Z4793 u8 8) u72 72),Z929,Z929⟩,⟨(R u91 Z1592 91),Z5677,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2753,Z6800,Z2753,Z2753⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z3976 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u6 Z1114 6),(R (R Z4889 u8 8) u72 72),(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u37 Z1972 37),Z5972,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2931 121),Z7158,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4194,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1249,Z5101,Z1249,Z1249⟩,⟨(R u101 Z2320 101),Z6274,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3181 u64 64),Z7476,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z772,Z4640,Z772,Z772⟩,⟨(R Z1494 u85 85),Z5383,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u57 Z2499 57),Z6488,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z982 91),(R (R Z4809 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u128 Z1636 128),(R Z5783 u36 36),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2783,Z6843,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1152 21),Z4944,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2112,Z6021,Z2112,Z2112⟩,⟨(R u57 Z2949 57),Z7314,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u6 Z673 6),Z4264,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R Z1330 u10 10),(R Z5154 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2361,Z6311,Z2361,Z2361⟩,⟨Z3211,Z7526,Z3211,Z3211⟩⟩,⟨⟨(R Z801 u8 8),Z4730,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1511,Z5410,Z1511,Z1511⟩,⟨Z2574,Z6561,Z2574,Z2574⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1032,(R (R Z4838 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5828,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2824,Z7065,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4044 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1193,Z5031,Z1193,Z1193⟩,⟨(R u44 (R u35 Z2172 35) 44),Z6125,(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,⟨Z2999,Z7357,Z2999,Z2999⟩⟩,⟨⟨Z707,Z4348,Z707,Z707⟩,⟨(R u91 Z1383 91),Z5190,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2401,Z6356,Z2401,Z2401⟩,⟨(R u128 Z3297 128),Z7649,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4754 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1531,(R Z5465 u36 36),Z1531,Z1531⟩,⟨(R Z2642 u116 116),Z6702,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3517⟩⟩,⟨⟨⟨Z183,Z3837,Z183,Z183⟩,⟨(R u21 Z1096 21),(R (R Z4869 u8 8) u72 72),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5890,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u52 Z2872 52),Z7093,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z565,Z4126,Z565,Z565⟩,⟨Z1216,Z5082,Z1216,Z1216⟩,⟨(R u44 Z2242 44),Z6233,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z3132 121),Z7423,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z751,(R Z4556 u36 36),Z751,Z751⟩,⟨(R u91 Z1423 91),Z5335,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2435,Z6449,Z2435,Z2435⟩,⟨(R u128 Z3313 128),Z7725,(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨Z904,(R (R Z4775 u8 8) u72 72),Z904,Z904⟩,⟨Z1553,(R Z5544 u36 36),Z1553,Z1553⟩,⟨(R u52 (R Z2672 u36 36) 52),Z6769,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z911,(R (R Z4782 u8 8) u72 72),Z911,Z911⟩,⟨(R u27 Z1564 27),(R Z5550 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2708 37),Z6779,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z191,Z3868,Z191,Z191⟩,⟨(R u21 (R u6 Z1101 6) 21),(R (R Z4875 u8 8) u72 72),(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R u37 Z1885 37),Z5946,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u128 (R u104 Z2893 104) 128),Z7115,(R u128 (R u104 Z2893 104) 128),(R u128 (R u104 Z2893 104) 128)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4152 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1227 u8 8),Z5087,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z2278 37),Z6238,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3143 121),Z7432,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z758,Z4592,Z758,Z758⟩,⟨(R u91 Z1428 91),Z5354,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2459 u40 40) u64 64),Z6469,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3319,Z7760,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,(R (R Z4798 u8 8) u72 72),Z934,Z934⟩,⟨Z1608,(R Z5761 u36 36),Z1608,Z1608⟩,⟨Z2764,Z6819,Z2764,Z2764⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3988 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1139,(R (R Z4896 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z5984,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2936 121),Z7170,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z647,Z4218,Z647,Z647⟩,⟨Z1254,Z5116,Z1254,Z1254⟩,⟨Z2341,Z6294,Z2341,Z2341⟩,⟨Z3194,Z7501,Z3194,Z3194⟩⟩,⟨⟨Z777,Z4664,Z777,Z777⟩,⟨Z1500,Z5389,Z1500,Z1500⟩,⟨(R u121 Z2529 121),Z6514,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3378⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3743,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u52 Z1004 52),(R (R Z4815 u8 8) u72 72),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1644,Z5791,Z1644,Z1644⟩,⟨Z2794,Z6872,Z2794,Z2794⟩⟩,⟨⟨(R u74 Z495 74),(R (R Z4022 u8 8) u72 72),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u21 Z1160 21),Z4952,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u44 Z2129 44),Z6107,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 Z2955 57),Z7333,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z681,Z4292,Z681,Z681⟩,⟨(R u74 Z1352 74),Z5162,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2377 u102 102),Z6330,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u128 Z3245 128),Z7555,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z807,(R (R Z4736 u8 8) u72 72),Z807,Z807⟩,⟨Z1516,Z5426,Z1516,Z1516⟩,⟨Z2587,Z6662,Z2587,Z2587⟩,Z3462⟩⟩,⟨⟨⟨Z141,Z3814,Z141,Z141⟩,⟨(R Z1040 u116 116),(R (R Z4848 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z5847,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2839,Z7072,Z2839,Z2839⟩⟩,⟨⟨(R u27 Z518 27),Z4088,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1198 u85 85),Z5051,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2220 u99 99) u108 108),Z6145,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7386,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z721 u70 70),Z4404,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u91 Z1389 91),Z5221,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2411,Z6364,Z2411,Z2411⟩,⟨(R u128 Z3302 128),Z7679,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4761 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1538,Z5484,Z1538,Z1538⟩,⟨(R u52 Z2651 52),Z6736,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3613,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z918,(R (R Z4786 u8 8) u72 72),Z918,Z918⟩,⟨(R u27 Z1572 27),Z5587,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6787,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3879,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R u6 Z1105 6) 21),(R (R Z4880 u8 8) u72 72),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u101 Z1901 101),Z5965,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u128 Z2900 128),Z7123,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u74 Z605 74),Z4160,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1234,(R Z5092 u36 36),Z1234,Z1234⟩,⟨(R u101 Z2304 101),Z6248,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3155,Z7441,Z3155,Z3155⟩⟩,⟨⟨Z763,Z4614,Z763,Z763⟩,⟨Z1447,(R Z5376 u36 36),Z1447,Z1447⟩,⟨(R u128 (R u104 Z2469 104) 128),Z6473,(R u128 (R u104 Z2469 104) 128),(R u128 (R u104 Z2469 104) 128)⟩,⟨Z3327,Z7835,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z967 91),(R (R Z4802 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1628 u64 64),(R Z5769 u36 36),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2774 u38 38),Z6827,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3996 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1145 u70 70) u85 85),(R (R Z4901 u8 8) u72 72),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z2064,Z5992,Z2064,Z2064⟩,⟨(R u121 Z2940 121),Z7297,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z660,Z4238,Z660,Z660⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5130,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2350 u38 38),Z6304,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u128 Z3198 128),Z7509,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z787,Z4684,Z787,Z787⟩,⟨Z1504,Z5399,Z1504,Z1504⟩,⟨(R u52 Z2552 52),Z6525,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3750,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u52 Z1009 52),(R (R Z4822 u8 8) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u128 Z1648 128),Z5808,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R Z2803 u102 102),Z7053,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4030 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u21 Z1164 21),(R Z5013 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2160,Z6112,Z2160,Z2160⟩,⟨(R u121 Z2976 121),Z7341,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u6 Z691 6),Z4304,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u27 Z1369 27),Z5174,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2382,Z6340,Z2382,Z2382⟩,⟨Z3257,Z7633,Z3257,Z3257⟩⟩,⟨⟨Z815,(R (R Z4742 u8 8) u72 72),Z815,Z815⟩,⟨Z1520,Z5432,Z1520,Z1520⟩,⟨(R Z2591 u116 116),Z6667,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3470⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3820,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 Z1051 21),(R (R Z4856 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1754,Z5857,Z1754,Z1754⟩,⟨(R Z2855 u103 103),Z7080,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u91 Z548 91),Z4096,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1202,Z5072,Z1202,Z1202⟩,⟨(R u44 Z2227 44),Z6150,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3052,Z7399,Z3052,Z3052⟩⟩,⟨⟨Z733,Z4478,Z733,Z733⟩,⟨(R u91 Z1393 91),Z5318,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2418,Z6382,Z2418,Z2418⟩,⟨(R u128 Z3306 128),Z7692,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4765 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1546,Z5496,Z1546,Z1546⟩,⟨(R u52 Z2658 52),Z6743,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,(R (R Z4790 u8 8) u72 72),Z924,Z924⟩,⟨(R u91 Z1586 91),(R Z5663 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2738 101),Z6794,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z3883,(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨Z1110,(R (R Z4885 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u37 (R u35 Z1969 35) 37),Z5969,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨(R u57 Z2925 57),Z7132,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z621,Z4178,Z621,Z621⟩,⟨Z1242,Z5098,Z1242,Z1242⟩,⟨(R u101 Z2313 101),Z6269,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3178,Z7450,Z3178,Z3178⟩⟩,⟨⟨Z768,Z4632,Z768,Z768⟩,⟨Z1470,(R Z5380 u36 36),Z1470,Z1470⟩,⟨(R u104 Z2476 104),Z6484,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z977 91),(R (R Z4806 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1632 u64 64),(R Z5776 u36 36),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R Z2779 u38 38),Z6836,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4006 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u21 Z1149 21),Z4918,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u121 Z2102 121),Z6012,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2944 121),Z7305,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z669,Z4254,Z669,Z669⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5144,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2355 u38 38),Z6308,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3202,Z7517,Z3202,Z3202⟩⟩,⟨⟨(R Z798 u8 8),Z4712,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1508,Z5405,Z1508,Z1508⟩,⟨(R u52 Z2557 52),Z6552,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3403⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3756,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1026,(R (R Z4827 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u128 Z1652 128),Z5818,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2808,Z7058,Z2808,Z2808⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4038 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1182,Z5022,Z1182,Z1182⟩,⟨(R Z2164 u108 108),Z6121,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2980 121),Z7350,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z701,Z4326,Z701,Z701⟩,⟨(R u91 Z1380 91),Z5184,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2389,Z6344,Z2389,Z2389⟩,⟨(R u128 Z3294 128),Z7641,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4751 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1526,Z5452,Z1526,Z1526⟩,⟨(R u52 (R u35 Z2600 35) 52),Z6682,(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩,Z3491⟩⟩,⟨⟨⟨Z177,Z3825,Z177,Z177⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),Z5869,(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,⟨(R u52 Z2860 52),Z7089,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u91 Z557 91),Z4112,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1210,Z5077,Z1210,Z1210⟩,⟨(R u44 Z2235 44),Z6161,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z3106 57),Z7406,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z745,Z4522,Z745,Z745⟩,⟨(R u27 Z1404 27),Z5323,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2432 u103 103),Z6393,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u128 Z3310 128),Z7720,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z896,(R (R Z4770 u8 8) u72 72),Z896,Z896⟩,⟨Z1550,Z5508,Z1550,Z1550⟩,⟨(R u52 (R Z2668 u36 36) 52),Z6765,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z930,(R (R Z4794 u8 8) u72 72),Z930,Z930⟩,⟨(R u91 Z1596 91),Z5700,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2754,Z6801,Z2754,Z2754⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z3978 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u6 Z1115 6),(R (R Z4890 u8 8) u72 72),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u37 Z1973 37),Z5974,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2932 121),Z7160,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4198,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1250 u72 72),Z5104,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z2322 101),Z6276,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3184 u64 64),Z7477,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z773,Z4644,Z773,Z773⟩,⟨(R Z1495 u85 85),Z5385,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2516 121),Z6496,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3372⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3697,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z985,(R (R Z4810 u8 8) u72 72),Z985,Z985⟩,⟨Z1640,(R Z5784 u36 36),Z1640,Z1640⟩,⟨Z2784,Z6845,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4014 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1154,Z4945,Z1154,Z1154⟩,⟨Z2117,Z6022,Z2117,Z2117⟩,⟨(R u57 Z2951 57),Z7315,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z674,(R Z4276 u36 36),Z674,Z674⟩,⟨(R u74 Z1345 74),(R Z5155 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2365,Z6312,Z2365,Z2365⟩,⟨(R Z3232 u64 64),Z7528,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z802 u8 8),Z4732,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1512,Z5412,Z1512,Z1512⟩,⟨Z2577,Z6562,Z2577,Z2577⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1036,(R (R Z4842 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5829,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2827,Z7066,Z2827,Z2827⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4046 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1194,Z5033,Z1194,Z1194⟩,⟨(R u44 (R u35 Z2175 35) 44),Z6129,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7359,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z709 74),Z4354,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1384 91),Z5192,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2403,Z6357,Z2403,Z2403⟩,⟨(R u128 Z3298 128),Z7650,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4757 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1533,(R Z5468 u36 36),Z1533,Z1533⟩,⟨(R (R Z2644 u99 99) u116 116),Z6704,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3519⟩⟩,⟨⟨⟨Z187,Z3841,Z187,Z187⟩,⟨(R u21 Z1097 21),(R (R Z4870 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u104 Z1857 104),Z5906,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2883 u40 40) u64 64),Z7107,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u44 Z574 44),Z4132,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1219,Z5083,Z1219,Z1219⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6234,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z3136 121),Z7424,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z752,(R Z4560 u36 36),Z752,Z752⟩,⟨(R u91 Z1424 91),Z5338,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2436 44),Z6450,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u128 Z3314 128),Z7730,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨Z906,(R (R Z4776 u8 8) u72 72),Z906,Z906⟩,⟨(R u27 Z1554 27),(R Z5545 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6773,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3598,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z913,(R (R Z4783 u8 8) u72 72),Z913,Z913⟩,⟨(R u27 Z1565 27),Z5556,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6781,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R Z192 u72 72),Z3873,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1102 21),(R (R Z4876 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z5957,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u128 Z2894 128),Z7116,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z596,Z4154,Z596,Z596⟩,⟨Z1228,Z5089,Z1228,Z1228⟩,⟨(R u37 Z2281 37),Z6240,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3144 121),Z7434,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z759,Z4596,Z759,Z759⟩,⟨(R u91 Z1429 91),Z5361,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u104 Z2463 104),Z6470,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3321,Z7761,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R (R Z4799 u8 8) u72 72),Z935,Z935⟩,⟨Z1617,(R Z5763 u36 36),Z1617,Z1617⟩,⟨Z2766,Z6823,Z2766,Z2766⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3990 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1142 u70 70) u85 85),(R (R Z4898 u8 8) u72 72),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z5986,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2937 121),Z7293,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z648,Z4222,Z648,Z648⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5127,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2342,Z6301,Z2342,Z2342⟩,⟨(R u128 Z3195 128),Z7502,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z780,Z4666,Z780,Z780⟩,⟨Z1501,Z5390,Z1501,Z1501⟩,⟨(R u121 Z2532 121),Z6516,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3745,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u52 Z1005 52),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u128 Z1645 128),Z5793,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2797,Z6875,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z496 74),(R (R Z4024 u8 8) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u21 Z1161 21),Z4960,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2148,Z6109,Z2148,Z2148⟩,⟨(R u121 Z2973 121),Z7337,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u6 Z685 6),Z4298,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R u74 Z1353 74),Z5165,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2379 u102 102),Z6332,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u128 Z3246 128),Z7558,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z809,(R (R Z4737 u8 8) u72 72),Z809,Z809⟩,⟨Z1517,Z5427,Z1517,Z1517⟩,⟨(R Z2588 u116 116),Z6664,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3463⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3816,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1041 u116 116),(R (R Z4850 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1737 u33 33) u38 38),Z5849,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2841,Z7076,Z2841,Z2841⟩⟩,⟨⟨(R u91 Z541 91),Z4090,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1199,Z5061,Z1199,Z1199⟩,⟨(R (R Z2221 u99 99) u108 108),Z6146,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7389,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z724,Z4406,Z724,Z724⟩,⟨(R u91 Z1390 91),(R Z5272 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2412,Z6377,Z2412,Z2412⟩,⟨(R u128 Z3303 128),Z7680,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4762 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1539,Z5487,Z1539,Z1539⟩,⟨(R u52 Z2652 52),Z6737,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,(R (R Z4787 u8 8) u72 72),Z920,Z920⟩,⟨(R u91 Z1580 91),Z5596,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2729 101),Z6788,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3880,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u6 Z1107 6),(R (R Z4882 u8 8) u72 72),(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R u101 Z1902 101),Z5966,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u104 Z2901 104),Z7125,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z608,Z4162,Z608,Z608⟩,⟨Z1236,Z5093,Z1236,Z1236⟩,⟨(R u101 Z2307 101),Z6249,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3158,Z7442,Z3158,Z3158⟩⟩,⟨⟨Z764,Z4616,Z764,Z764⟩,⟨(R u21 Z1455 21),(R Z5377 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u104 Z2470 104),Z6474,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3339,Z7840,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨(R u91 Z970 91),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1629 u64 64),(R Z5771 u36 36),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R Z2776 u38 38),Z6829,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z406,(R (R Z3998 u8 8) u72 72),Z406,Z406⟩,⟨(R (R Z1146 u70 70) u85 85),Z4905,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R Z2086 u33 33),Z6006,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u121 Z2941 121),Z7301,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z665,Z4242,Z665,Z665⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5131,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2351 u38 38),Z6305,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u128 Z3199 128),Z7510,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z789,Z4688,Z789,Z789⟩,⟨Z1505,Z5400,Z1505,Z1505⟩,⟨(R u52 Z2553 52),Z6546,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3752,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1016,(R (R Z4823 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1649,Z5811,Z1649,Z1649⟩,⟨(R Z2804 u102 102),Z7054,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4032 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1173,(R Z5014 u36 36),Z1173,Z1173⟩,⟨(R u74 Z2161 74),Z6113,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2977 121),Z7343,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4314,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1377 27),Z5177,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2385,Z6341,Z2385,Z2385⟩,⟨Z3263,Z7637,Z3263,Z3263⟩⟩,⟨⟨Z816,(R (R Z4744 u8 8) u72 72),Z816,Z816⟩,⟨Z1521,Z5441,Z1521,Z1521⟩,⟨Z2592,Z6668,Z2592,Z2592⟩,Z3471⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3821,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1760 u102 102),Z5863,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2856 u103 103),Z7083,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u91 Z550 91),Z4104,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1205,Z5073,Z1205,Z1205⟩,⟨(R u44 Z2229 44),Z6152,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u52 (R u44 Z3066 44) 52),Z7400,(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩,⟨⟨Z735,Z4480,Z735,Z735⟩,⟨(R u27 Z1395 27),Z5320,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2427,Z6384,Z2427,Z2427⟩,⟨(R u128 Z3307 128),Z7694,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4766 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1547,Z5499,Z1547,Z1547⟩,⟨(R u52 Z2660 52),Z6745,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z925,(R (R Z4791 u8 8) u72 72),Z925,Z925⟩,⟨(R u91 Z1590 91),(R Z5670 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2740 101),Z6795,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨(R u6 Z1111 6),(R (R Z4887 u8 8) u72 72),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u37 (R u35 Z1970 35) 37),Z5970,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u57 Z2929 57),Z7134,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z628,Z4180,Z628,Z628⟩,⟨Z1245,Z5099,Z1245,Z1245⟩,⟨(R u101 Z2316 101),Z6270,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3179 u64 64),Z7451,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z770,Z4636,Z770,Z770⟩,⟨Z1476,(R Z5381 u36 36),Z1476,Z1476⟩,⟨(R u128 Z2477 128),Z6485,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3666,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z979 91),(R (R Z4807 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1634,(R Z5779 u36 36),Z1634,Z1634⟩,⟨Z2780,Z6837,Z2780,Z2780⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4008 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u21 Z1150 21),Z4937,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u121 Z2106 121),Z6018,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2945 121),Z7308,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z670,Z4256,Z670,Z670⟩,⟨Z1307,(R Z5152 u36 36),Z1307,Z1307⟩,⟨Z2356,Z6309,Z2356,Z2356⟩,⟨Z3204,Z7519,Z3204,Z3204⟩⟩,⟨⟨(R Z799 u8 8),Z4716,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1509,Z5408,Z1509,Z1509⟩,⟨Z2560,Z6558,Z2560,Z2560⟩,Z3441⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3757,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1027,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1027,Z1027⟩,⟨Z1653,Z5819,Z1653,Z1653⟩,⟨Z2811,Z7062,Z2811,Z2811⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4040 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1183,Z5026,Z1183,Z1183⟩,⟨Z2170,Z6122,Z2170,Z2170⟩,⟨(R u121 Z2981 121),Z7351,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4330 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1381 91),Z5185,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2390,Z6353,Z2390,Z2390⟩,⟨(R u128 Z3295 128),Z7646,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4752 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1527,Z5456,Z1527,Z1527⟩,⟨(R u52 (R u35 Z2604 35) 52),Z6684,(R u52 (R u35 Z2604 35) 52),(R u52 (R u35 Z2604 35) 52)⟩,Z3495⟩⟩,⟨⟨⟨Z181,Z3827,Z181,Z181⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),Z5872,(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,⟨Z2863,Z7090,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z558 91),Z4114,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1212,(R Z5078 u36 36),Z1212,Z1212⟩,⟨(R u44 Z2236 44),Z6162,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z3112 57),Z7408,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z747,Z4526,Z747,Z747⟩,⟨(R u91 Z1421 91),(R Z5330 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2433 u103 103),Z6394,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u128 Z3311 128),Z7721,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨Z898,(R (R Z4773 u8 8) u72 72),Z898,Z898⟩,⟨Z1551,(R Z5511 u36 36),Z1551,Z1551⟩,⟨(R u52 (R Z2670 u36 36) 52),Z6767,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,(R (R Z4795 u8 8) u72 72),Z931,Z931⟩,⟨(R u91 Z1597 91),Z5705,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2755,Z6803,Z2755,Z2755⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z3980 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1132,(R (R Z4891 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u37 Z1974 37),Z5981,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2933 121),Z7161,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4202,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1251 u72 72),Z5111,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2325,Z6285,Z2325,Z2325⟩,⟨(R u128 Z3187 128),Z7480,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨Z774,Z4652,Z774,Z774⟩,⟨Z1496,Z5386,Z1496,Z1496⟩,⟨(R u121 Z2519 121),Z6509,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3727,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,(R (R Z4811 u8 8) u72 72),Z989,Z989⟩,⟨(R u128 Z1641 128),(R Z5786 u36 36),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2786,Z6846,Z2786,Z2786⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4016 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1155,Z4947,Z1155,Z1155⟩,⟨(R u44 Z2118 44),Z6023,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u57 Z2952 57),Z7317,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z675,Z4278,Z675,Z675⟩,⟨(R u74 Z1347 74),Z5157,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2367,Z6325,Z2367,Z2367⟩,⟨(R Z3233 u64 64),Z7529,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4733 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1513,Z5413,Z1513,Z1513⟩,⟨Z2584,Z6564,Z2584,Z2584⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1037 u116 116),(R (R Z4845 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1712,Z5837,Z1712,Z1712⟩,⟨Z2829,Z7068,Z2829,Z2829⟩⟩,⟨⟨(R u74 Z510 74),Z4054,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1195 u85 85),Z5039,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 (R u35 Z2179 35) 44),Z6130,(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7360,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z710 74),Z4356,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1385 91),Z5199,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2404,Z6358,Z2404,Z2404⟩,⟨(R u128 Z3299 128),Z7673,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R Z829 u72 72),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1534,(R Z5470 u36 36),Z1534,Z1534⟩,⟨(R (R Z2645 u99 99) u116 116),Z6732,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3521⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3854,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 (R u6 Z1098 6) 21),(R (R Z4871 u8 8) u72 72),(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z5910,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R u128 Z2887 128),Z7108,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨(R u44 Z583 44),Z4142,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1222 u8 8),Z5084,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6235,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z3137 121),Z7428,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z753,(R Z4568 u36 36),Z753,Z753⟩,⟨(R u91 Z1425 91),(R Z5342 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2439,Z6452,Z2439,Z2439⟩,⟨(R u128 Z3315 128),Z7754,(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩,⟨⟨Z908,(R (R Z4777 u8 8) u72 72),Z908,Z908⟩,⟨(R u27 Z1558 27),(R Z5546 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2700,Z6774,Z2700,Z2700⟩,Z3579⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36566 ok36566)
