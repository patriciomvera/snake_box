import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s26327 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971123556745246) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 9298113868637915480104) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6241820741) (lf 8117306057544056471560) (lf 6241820741) (lf 6241820741)) (lf 141303956283577)) (node (node (lf 900812294652502148) (lf 86871887822876) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131404458745999) (lf 1035945575461994582) (lf 131404458745999) (lf 131404458745999)) (node (lf 1135030266232471708) (lf 1152998479011495948) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023841345)) (node (node (lf 1253401) (lf 15436677222) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 9372081032898448162936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8121016421) (lf 90170691190816) (lf 8121016421) (lf 8121016421)) (lf 3195163)) (node (node (lf 18144022421519) (lf 9150341751067296202780) (lf 18144022421519) (lf 18144022421519)) (node (lf 869299194305118368) (lf 990882084149420068) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 140203907735783) (lf 9445795936206219739228) (lf 140203907735783) (lf 140203907735783)) (lf 3318163))) (node (node (node (lf 1597603) (lf 1008913531800387648) (lf 1597603) (lf 1597603)) (node (lf 2751782921) (lf 9150666016837537234984) (lf 2751782921) (lf 2751782921)) (node (lf 6510272597) (lf 8781641045777941495816) (lf 6510272597) (lf 6510272597)) (lf 17114816731)) (node (node (lf 9961593097067773902854) (lf 117658348077086) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12416622757) (lf 8855401042256591503444) (lf 12416622757) (lf 12416622757)) (node (lf 6510338081) (lf 9445453619753585475598) (lf 6510338081) (lf 6510338081)) (lf 70926084087873)) (node (node (lf 85232590957988797898440714) (lf 139652339056726) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 95509714830349899919687708) (lf 806229005090111500) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 8255283307) (lf 9445615759235775758368) (lf 8255283307) (lf 8255283307)) (lf 3522871)) (node (node (lf 855771900802187414) (lf 9150539909450900865052) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1026930679425286276) (lf 15972810803) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1657395039200723052) (lf 3482023))) (node (node (node (lf 1351813) (lf 1080980471888609364) (lf 1351813) (lf 1351813)) (node (lf 15772115117) (lf 8264979113515059462196) (lf 15772115117) (lf 15772115117)) (node (lf 6376087579) (lf 8707556834106585333772) (lf 6376087579) (lf 6376087579)) (lf 139105067180221)) (node (node (lf 14161240211) (lf 105564659515436) (lf 14161240211) (lf 14161240211)) (node (lf 2023615) (lf 9150593984532266614870) (lf 2023615) (lf 2023615)) (node (lf 15369789603) (lf 8781532962685419290638) (lf 15369789603) (lf 15369789603)) (lf 141303956250817)) (node (node (lf 51129505521691) (lf 6641584554839210524696) (lf 51129505521691) (lf 51129505521691)) (node (lf 9298023808194401697964) (lf 1112519959240359948) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 68726792429613) (lf 1071946878650400804) (lf 68726792429613) (lf 68726792429613)) (lf 3195205)) (node (node (lf 123708011454617) (lf 9371720695450234617886) (lf 123708011454617) (lf 123708011454617)) (node (lf 1925339) (lf 135805658841182) (lf 1925339) (lf 1925339)) (lf 2056419) (lf 3539327))) (node (node (node (lf 1122313) (lf 1080990367493259366) (lf 1122313) (lf 1122313)) (node (lf 12684992653) (lf 1008916280579457088) (lf 12684992653) (lf 12684992653)) (node (lf 12839492374438441861148) (lf 120955675049996) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2089087)) (node (node (lf 954862087250788484) (lf 123157785346106) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12953526441) (lf 9372063005305799114848) (lf 12953526441) (lf 12953526441)) (node (lf 1099008066820260036) (lf 10335535130) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211529)) (node (node (lf 103914386186381) (lf 9150539907251877609496) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325103) (lf 10335739930) (lf 12819325103) (lf 12819325103)) (node (lf 1080994218402152620) (lf 15838576734) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3342667)) (node (node (lf 88255274378863047984037892) (lf 8486340035802906968104) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131956429406408) (lf 78074452492296) (lf 131956429406408) (lf 131956429406408)) (lf 16980549861) (lf 16107724912)))) (node (node (node (node (lf 286727) (lf 1080971124227833896) (lf 286727) (lf 286727)) (node (lf 6912598055) (lf 8486466136592473571368) (lf 6912598055) (lf 6912598055)) (node (lf 14295916741) (lf 107761266884616) (lf 14295916741) (lf 14295916741)) (lf 136905708437688)) (node (node (lf 1155085) (lf 13423050780) (lf 1155085) (lf 1155085)) (node (lf 483379) (lf 1035951073020133472) (lf 483379) (lf 483379)) (node (lf 53332690001951) (lf 6936669404126758780942) (lf 53332690001951) (lf 53332690001951)) (lf 70927023743073)) (node (node (lf 10805780631) (lf 117661971955796) (lf 10805780631) (lf 10805780631)) (node (lf 68723839311931) (lf 1112467182413004808) (lf 68723839311931) (lf 68723839311931)) (node (lf 8121016361) (lf 8707601881097975398432) (lf 8121016361) (lf 8121016361)) (lf 3522845)) (node (node (lf 34636696870927) (lf 9150359765465805717532) (lf 34636696870927) (lf 34636696870927)) (node (lf 1153027620096901280) (lf 13154803780) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 140203773452463) (lf 3457387))) (node (node (node (lf 2483101701) (lf 1135014321366990912) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 9297969755648862617644) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510272537) (lf 5903597691702104670220) (lf 6510272537) (lf 6510272537)) (lf 9372081034554964132026)) (node (node (lf 96217938911367) (lf 136350046027806) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 9150593983432754987092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 70925010313249) (lf 738668410522861582) (lf 70925010313249) (lf 70925010313249)) (lf 141304359002305)) (node (node (lf 120409073885339) (lf 139653010145376) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399665325) (lf 9395658764) (lf 103916399665325) (lf 103916399665325)) (node (lf 16846266603) (lf 9445723845626832846880) (lf 16846266603) (lf 16846266603)) (lf 3506491)) (node (node (lf 1318945) (lf 8412724189696705167388) (lf 1318945) (lf 1318945)) (node (lf 179226167328774) (lf 17181335680) (lf 179226167328774) (lf 179226167328774)) (lf 17248952557) (lf 3539315))) (node (node (node (lf 1006706695) (lf 1035945575126450262) (lf 1006706695) (lf 1006706695)) (node (lf 128654538801314) (lf 9298167918430513791028) (lf 128654538801314) (lf 128654538801314)) (node (lf 14832853147) (lf 7231844329804901122060) (lf 14832853147) (lf 14832853147)) (lf 141304224653501)) (node (node (lf 14295474323) (lf 123156845821996) (lf 14295474323) (lf 14295474323)) (node (lf 9076653869361316282518) (lf 9371981935014948159574) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1876069) (lf 9445804900524521013262) (lf 1876069) (lf 1876069)) (lf 9482770506747171700928)) (node (node (lf 33537319477261) (lf 8264898033328603856920) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362592303) (lf 738668407637180430) (lf 4362592303) (lf 4362592303)) (node (lf 13429788191944845590572) (lf 129754989428796) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342661)) (node (node (lf 1008911880453079196) (lf 9150539910550412492830) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 909391) (lf 1112519965682810988) (lf 909391) (lf 909391)) (lf 1859763) (lf 13087604776))) (node (node (node (lf 1188972293469052934) (lf 1135039060579942512) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 130304812884133) (lf 8486511185782886891584) (lf 130304812884133) (lf 130304812884133)) (node (lf 139103322218715) (lf 140746884644876) (lf 139103322218715) (lf 139103322218715)) (lf 141304358985967)) (node (node (lf 5838675991) (lf 138550948364346) (lf 5838675991) (lf 5838675991)) (node (lf 16711622825) (lf 9298240002412830916708) (lf 16711622825) (lf 16711622825)) (node (lf 9003074083391570215076) (lf 8117414153830718210074) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178765)) (node (node (lf 12684894365) (lf 8486529178191163850776) (lf 12684894365) (lf 12684894365)) (node (lf 17114325167) (lf 135800021565466) (lf 17114325167) (lf 17114325167)) (node (lf 1957999) (lf 140753327095916) (lf 1957999) (lf 1957999)) (lf 3277145)) (node (node (lf 125905424130211) (lf 963880282695057448) (lf 125905424130211) (lf 125905424130211)) (node (lf 16107962568) (lf 9445372551661757775880) (lf 16107962568) (lf 16107962568)) (lf 16443547829) (lf 109964250251288)))) (node (node (node (node (lf 1204357) (lf 1135014320159031342) (lf 1204357) (lf 1204357)) (node (lf 15503532199) (lf 9150593959243499175976) (lf 15503532199) (lf 15503532199)) (node (lf 16443416773) (lf 130851011411976) (lf 16443416773) (lf 16443416773)) (lf 8389615723)) (node (node (lf 9887652997285959254020) (lf 125354795368476) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1532083) (lf 1117018065336205412) (lf 1532083) (lf 1532083)) (node (lf 105784551419033653416149022) (lf 8781343811501069385742) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926889590881)) (node (node (lf 12416458905) (lf 131955623329876) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860061) (lf 16577003528) (lf 68723570860061) (lf 68723570860061)) (node (lf 8121098281) (lf 120957017227296) (lf 8121098281) (lf 8121098281)) (lf 3227941)) (node (node (lf 88521357615247) (lf 8855274910680699322396) (lf 88521357615247) (lf 88521357615247)) (node (lf 1613893) (lf 14764925020) (lf 1613893) (lf 1613893)) (lf 9372026984762365821102) (lf 3309933))) (node (node (node (lf 4630814725) (lf 125357748936804) (lf 4630814725) (lf 4630814725)) (node (lf 92919873962120) (lf 963880282963492908) (lf 92919873962120) (lf 92919873962120)) (node (lf 8120868889) (lf 8117206980551277395980) (lf 8120868889) (lf 8120868889)) (lf 70926889492541)) (node (node (lf 113261375897743) (lf 116559507521576) (lf 113261375897743) (lf 113261375897743)) (node (lf 1515687) (lf 9298194957620464107604) (lf 1515687) (lf 1515687)) (node (lf 141302345474209) (lf 120955809267726) (lf 141302345474209) (lf 141302345474209)) (lf 141304358772929)) (node (node (lf 837756402579759250) (lf 136354877866086) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139100906021037) (lf 1112492471449255948) (lf 139100906021037) (lf 139100906021037)) (node (lf 1958123) (lf 103365099356196) (lf 1958123) (lf 1958123)) (lf 3277117)) (node (node (lf 10625756950164884652056) (lf 8855473069064303984668) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 876623) (lf 103360401735731) (lf 876623) (lf 876623)) (lf 2056437) (lf 3219847))) (node (node (node (lf 188423) (lf 1035951072684589152) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 1135017069743407162) (lf 1417261) (lf 1417261)) (node (lf 1810525) (lf 8781370831999322030092) (lf 1810525) (lf 1810525)) (lf 139104664395965)) (node (node (lf 14295474329) (lf 138550008840236) (lf 14295474329) (lf 14295474329)) (node (lf 4362543145) (lf 9150612004428334268512) (lf 4362543145) (lf 4362543145)) (node (lf 59930162274341) (lf 8117288053041151606810) (lf 59930162274341) (lf 59930162274341)) (lf 9482761497348356702400)) (node (node (lf 10478164998020239958042) (lf 9297915701458217795608) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341883) (lf 9530433550) (lf 8523341883) (lf 8523341883)) (node (lf 139104127639781) (lf 13154107460) (lf 139104127639781) (lf 139104127639781)) (lf 3260743)) (node (node (lf 1351843) (lf 8412490009113151242280) (lf 1351843) (lf 1351843)) (node (lf 7449731087) (lf 6051162634893771505672) (lf 7449731087) (lf 7449731087)) (lf 8121131093) (lf 13087752250))) (node (node (node (lf 110512261111943) (lf 1144052856904466556) (lf 110512261111943) (lf 110512261111943)) (node (lf 1433647) (lf 9371954901322555981888) (lf 1433647) (lf 1433647)) (node (lf 139103322218709) (lf 882782499087351820) (lf 139103322218709) (lf 139103322218709)) (lf 9445881521099734106302)) (node (node (lf 10268893319) (lf 131954281152576) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 9150666050922397696102) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843815) (lf 9445615755937240875034) (lf 843815) (lf 843815)) (lf 3293453)) (node (node (lf 121508719763613) (lf 8264852999531353325596) (lf 121508719763613) (lf 121508719763613)) (node (lf 11806208975238779568160) (lf 10738393120) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 69826438324327) (lf 8781641074365243818044) (lf 69826438324327) (lf 69826438324327)) (lf 3244381)) (node (node (lf 125906229469349) (lf 1117002670025932840) (lf 125906229469349) (lf 125906229469349)) (node (lf 14698586323) (lf 693629115714191368) (lf 14698586323) (lf 14698586323)) (lf 974951) (lf 1035935126880305176)))) (node (node (node (node (lf 1335431) (lf 954870335869190202) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 9298185926231953539112) (lf 15503581351) (lf 15503581351)) (node (lf 16510542034) (lf 8781496930589865377800) (lf 16510542034) (lf 16510542034)) (lf 16980599019)) (node (node (lf 11544002701) (lf 139648446742556) (lf 11544002701) (lf 11544002701)) (node (lf 93091568025198314593337380) (lf 1135039060915486832) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510338141) (lf 7231844330904412749838) (lf 6510338141) (lf 6510338141)) (lf 70926889394241)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 98415418261512) (lf 68723839311901) (lf 68723839311901)) (node (lf 1621361844068073512) (lf 140748226822176) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3359031)) (node (node (lf 87421577519247) (lf 1080973872201596956) (lf 87421577519247) (lf 87421577519247)) (node (lf 1459221260487139332) (lf 974942) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 7584211053) (lf 3244399))) (node (node (node (lf 13221568645) (lf 138551888470140) (lf 13221568645) (lf 13221568645)) (node (lf 11745468579) (lf 9371954890327439704108) (lf 11745468579) (lf 11745468579)) (node (lf 1549304248956272664) (lf 6936669403027247153164) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 114852675792889672658419772)) (node (node (lf 1237139) (lf 126455112319016) (lf 1237139) (lf 1237139)) (node (lf 1466535) (lf 9372081013107238862932) (lf 1466535) (lf 1466535)) (node (lf 6913040483) (lf 140747018862606) (lf 6913040483) (lf 6913040483)) (lf 141304224686305)) (node (node (lf 981886983952621714) (lf 139654083887216) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115557073053) (lf 135799082041356) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930565189677) (lf 129753378816036) (lf 59930565189677) (lf 59930565189677)) (lf 3408193)) (node (node (lf 106113677910169) (lf 9298275991627431346204) (lf 106113677910169) (lf 106113677910169)) (node (lf 1794255) (lf 135804450750556) (lf 1794255) (lf 1794255)) (lf 2056439) (lf 3539325))) (node (node (node (lf 11208302727) (lf 1144037463741677664) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723149) (lf 9298113878533520130106) (lf 59927477723149) (lf 59927477723149)) (node (lf 68725987057693) (lf 8707601870102859120652) (lf 68725987057693) (lf 68725987057693)) (lf 9445872513900345000124)) (node (node (lf 14295670941) (lf 105565196386356) (lf 14295670941) (lf 14295670941)) (node (lf 12953526453) (lf 9150666047623862812768) (lf 12953526453) (lf 12953526453)) (node (lf 134706081079493) (lf 8707601877799440515098) (lf 134706081079493) (lf 134706081079493)) (lf 3318163)) (node (node (lf 121506840682651) (lf 1035937875659374616) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575611) (lf 1153057303823384590) (lf 12953575611) (lf 12953575611)) (node (lf 132507057823917) (lf 14764720220) (lf 132507057823917) (lf 132507057823917)) (lf 3195211)) (node (node (lf 1859747) (lf 900822191330246696) (lf 1859747) (lf 1859747)) (node (lf 15101190345) (lf 630578720930889736) (lf 15101190345) (lf 15101190345)) (lf 16980582645) (lf 14362894422))) (node (node (node (lf 900803497552822404) (lf 123155503644696) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819226767) (lf 9298276011418640646208) (lf 12819226767) (lf 12819226767)) (node (lf 1135030266232520916) (lf 8707854071681992327180) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2105473)) (node (node (lf 10671546503) (lf 14228717652) (lf 10671546503) (lf 10671546503)) (node (lf 16845873339) (lf 9372081023002843512934) (lf 16845873339) (lf 16845873339)) (node (lf 135255434215590) (lf 1062934181703303194) (lf 135255434215590) (lf 135255434215590)) (lf 3244303)) (node (node (lf 8117414157133615939724) (lf 6862945485923151052828) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197744829) (lf 11006271524) (lf 141300197744829) (lf 141300197744829)) (node (lf 110620845065368920025317422) (lf 1153029265337073732) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3162463)) (node (node (lf 6641602578041397330052) (lf 8265096200508301541416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698569875) (lf 8117288043145546956808) (lf 14698569875) (lf 14698569875)) (lf 2023655) (lf 1008913529384468508))))) (node (node (node (node (node (lf 155653) (lf 1116999920575774750) (lf 155653) (lf 155653)) (node (lf 8412526040113757855876) (lf 9371900844932887904296) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7852499029) (lf 738665111987978248) (lf 7852499029) (lf 7852499029)) (lf 140754200477940)) (node (node (lf 106507) (lf 92369446043676) (lf 106507) (lf 106507)) (node (lf 1071961176664227982) (lf 1080981571735781462) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 69825498701915) (lf 8781713105571002810380) (lf 69825498701915) (lf 69825498701915)) (lf 70927023808625)) (node (node (lf 1677910025) (lf 16644636792) (lf 1677910025) (lf 1677910025)) (node (lf 1548349) (lf 2023475) (lf 1548349) (lf 1548349)) (node (lf 6913040425) (lf 7231862355198526914592) (lf 6913040425) (lf 6913040425)) (lf 3244315)) (node (node (lf 34636831121423) (lf 9297915703657241051164) (lf 34636831121423) (lf 34636831121423)) (node (lf 1153027620231151800) (lf 12616958003) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132507192058031) (lf 1071986461069115486) (lf 132507192058031) (lf 132507192058031)) (lf 3342687))) (node (node (node (lf 873787397950718084) (lf 1035935129564659776) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3825541157) (lf 9298239969427482083368) (lf 3825541157) (lf 3825541157)) (node (lf 8120885333) (lf 1062924286098653192) (lf 8120885333) (lf 8120885333)) (lf 17114816699)) (node (node (lf 9961593105863866925062) (lf 123155906297886) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12685058213) (lf 9150548947436481200212) (lf 12685058213) (lf 12685058213)) (node (lf 70925010329633) (lf 90169483231246) (lf 70925010329633) (lf 70925010329633)) (lf 116061638501487749844697152)) (node (node (lf 85232590957989897410068490) (lf 131956428636256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557187765) (lf 1112473779751305228) (lf 106115557187765) (lf 106115557187765)) (node (lf 13355992209000642732130) (lf 990879885260718112) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3359035)) (node (node (lf 855771900802187406) (lf 8265105201110486532124) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8412670170696942895236) (lf 15973376110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 141303419363565) (lf 3391859))) (node (node (node (lf 1613957) (lf 1117009268907638868) (lf 1613957) (lf 1613957)) (node (lf 12550791331) (lf 9297996781644673400884) (lf 12550791331) (lf 12550791331)) (node (lf 104576584825608357357961242) (lf 6051252709085342334988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141304224719069)) (node (node (lf 10537345171) (lf 13423181868) (lf 10537345171) (lf 10537345171)) (node (lf 1368215) (lf 9371954913417183887446) (lf 1368215) (lf 1368215)) (node (lf 15772475619) (lf 9445615749340171108366) (lf 15772475619) (lf 15772475619)) (lf 141303956119745)) (node (node (lf 33537051025421) (lf 6862945483724127797272) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298023808194401697948) (lf 693632411363393550) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13429788193594314408036) (lf 107764756545596) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3227973)) (node (node (lf 864779649745649816) (lf 1008916278297755678) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 128657491869890) (lf 140754065293406) (lf 128657491869890) (lf 128657491869890)) (lf 2056403) (lf 3309953))) (node (node (node (lf 1188963496369373188) (lf 1117019164512288870) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15906349229) (lf 1117002671636545600) (lf 15906349229) (lf 15906349229)) (node (lf 12839492372788973043740) (lf 9396011020) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023726687)) (node (node (lf 954862087519223940) (lf 125356808634426) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12953526425) (lf 8855473108646722584676) (lf 12953526425) (lf 12953526425)) (node (lf 1099008066820260004) (lf 129752707727386) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227913)) (node (node (lf 121506572230797) (lf 8265105198911463276568) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325087) (lf 16577151002) (lf 12819325087) (lf 12819325087)) (node (lf 1135039063399415980) (lf 15972810846) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3162451)) (node (node (lf 88255274414894044026257412) (lf 9297996775047603634216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15034073288) (lf 6936615357632695353352) (lf 15034073288) (lf 15034073288)) (lf 16980549845) (lf 16644595832)))) (node (node (node (node (lf 286739) (lf 878307492130979886) (lf 286739) (lf 286739)) (node (lf 11342766243) (lf 9150548923247225389096) (lf 11342766243) (lf 11342766243)) (node (lf 134705007206597) (lf 120955406614536) (lf 134705007206597) (lf 134705007206597)) (lf 140754200477880)) (node (node (lf 1206980094170578948) (lf 116558702215196) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 417827) (lf 1117015866312949856) (lf 417827) (lf 417827)) (node (lf 69825498701855) (lf 7231817309306648477710) (lf 69825498701855) (lf 69825498701855)) (lf 70927023743041)) (node (node (lf 10268893321) (lf 123159530176596) (lf 10268893321) (lf 10268893321)) (node (lf 33539064504365) (lf 9127223304) (lf 33539064504365) (lf 33539064504365)) (node (lf 8121098341) (lf 9445471644047699640352) (lf 8121098341) (lf 8121098341)) (lf 3178785)) (node (node (lf 52228882915343) (lf 8855220867485170778140) (lf 52228882915343) (lf 52228882915343)) (node (lf 1614019) (lf 16577495108) (lf 1614019) (lf 1614019)) (lf 9372026984762366017742) (lf 3178861))) (node (node (node (lf 4630585349) (lf 1144021520621748288) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 7084387488397454164012) (lf 101716168319113) (lf 101716168319113)) (node (lf 8120885273) (lf 78074720927756) (lf 8120885273) (lf 8120885273)) (lf 2072701)) (node (node (lf 95668115988614) (lf 138549069316126) (lf 95668115988614) (lf 95668115988614)) (node (lf 93696104730989123072213014) (lf 9298185950421209350228) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8657838113) (lf 9445471634152094990350) (lf 8657838113) (lf 8657838113)) (lf 141304358969569)) (node (node (lf 102815008776339) (lf 126459138850916) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399665309) (lf 12013633548) (lf 103916399665309) (lf 103916399665309)) (node (lf 1941739) (lf 1062937480238186528) (lf 1941739) (lf 1941739)) (lf 3522875)) (node (node (lf 35736342749213) (lf 9298167905236374257692) (lf 35736342749213) (lf 35736342749213)) (node (lf 179227241070598) (lf 17181892736) (lf 179227241070598) (lf 179227241070598)) (lf 140753663541484) (lf 3252619))) (node (node (node (lf 73735) (lf 1080981571400237142) (lf 73735) (lf 73735)) (node (lf 128655344124076) (lf 8265006138411358617658) (lf 128655344124076) (lf 128655344124076)) (node (lf 14698569883) (lf 8117288045344570212364) (lf 14698569883) (lf 14698569883)) (lf 141304224522429)) (node (node (lf 14295670931) (lf 125355869110316) (lf 14295670931) (lf 14295670931)) (node (lf 1515577) (lf 9150666042126304673878) (lf 1515577) (lf 1515577)) (node (lf 7315693637) (lf 6051252716781923729434) (lf 7315693637) (lf 7315693637)) (lf 9482770506747171569856)) (node (node (lf 51129505521677) (lf 8412471985918548705304) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362592287) (lf 738668412200583182) (lf 4362592287) (lf 4362592287)) (node (lf 13429788193594314358828) (lf 130854501072956) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3162439)) (node (node (lf 1008911880453079192) (lf 9371954882630858309662) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 647183) (lf 1153057310265835630) (lf 647183) (lf 647183)) (lf 1728691) (lf 13087637548))) (node (node (node (lf 1188972293469052932) (lf 1144046259834699888) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 130303739076749) (lf 8855446067257749012544) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709890977949) (lf 7231970430594467725324) (lf 123709890977949) (lf 123709890977949)) (lf 141304358887615)) (node (node (lf 5838725143) (lf 139650460008506) (lf 5838725143) (lf 5838725143)) (node (lf 16711622809) (lf 9298276031209849946212) (lf 16711622809) (lf 16711622809)) (node (lf 1099008066820014244) (lf 8117450182627737239578) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3195149)) (node (node (lf 14832378013) (lf 8855464059666025971736) (lf 14832378013) (lf 14832378013)) (node (lf 17114325151) (lf 1112518860668239898) (lf 17114325151) (lf 17114325151)) (node (lf 69826572574823) (lf 140753461313646) (lf 69826572574823) (lf 69826572574823)) (lf 3490139)) (node (node (lf 125905692565667) (lf 1026930677478359080) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839167571) (lf 5903651732698609958920) (lf 5839167571) (lf 5839167571)) (lf 16443416757) (lf 954870333587488792)))) (node (node (node (node (lf 1335429) (lf 1080971125033140276) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 8486529186987256873000) (lf 11745419427) (lf 11745419427)) (node (lf 1098999269653364932) (lf 140746616209416) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8389615675)) (node (node (lf 94568470126724) (lf 131951865233436) (lf 94568470126724) (lf 94568470126724)) (node (lf 1466531) (lf 1080990367828803686) (lf 1466531) (lf 1466531)) (node (lf 105785658228184424664121374) (lf 9445426598155821203470) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889590849)) (node (node (lf 12416393353) (lf 136353669906516) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977645) (lf 1112492471180820488) (lf 35738221977645) (lf 35738221977645)) (node (lf 1621361844068073572) (lf 10738188320) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3309861)) (node (node (lf 105014166282395) (lf 9150422815860589019164) (lf 105014166282395) (lf 105014166282395)) (node (lf 178127595274309) (lf 16577691740) (lf 178127595274309) (lf 178127595274309)) (lf 9372026984762097385646) (lf 3342701))) (node (node (node (lf 9463472261) (lf 126457260564582) (lf 9463472261) (lf 9463472261)) (node (lf 828755251310133384) (lf 9150539918246993887276) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8120967193) (lf 5903651734897633214476) (lf 8120967193) (lf 8120967193)) (lf 70926889361469)) (node (node (lf 927837191354310790) (lf 117659019165736) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1515671) (lf 9150666041026793046100) (lf 1515671) (lf 1515671)) (node (lf 17248821409) (lf 9530228750) (lf 17248821409) (lf 17248821409)) (lf 141304224751857)) (node (node (lf 981871590655615122) (lf 138553901154406) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115557138605) (lf 1112496869495832588) (lf 106115557138605) (lf 106115557138605)) (node (lf 1925347) (lf 107763145932836) (lf 1925347) (lf 1925347)) (lf 3309885)) (node (node (lf 10625756967207516225564) (lf 9150620974244193681436) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 876635) (lf 135802840137796) (lf 876635) (lf 876635)) (lf 2007267) (lf 3375485))) (node (node (node (lf 319495) (lf 1080987068958376032) (lf 319495) (lf 319495)) (node (lf 33538124849165) (lf 8412670162993851039802) (lf 33538124849165) (lf 33538124849165)) (node (lf 68725718605853) (lf 9445453618654073847820) (lf 68725718605853) (lf 68725718605853)) (lf 139104127525053)) (node (node (lf 12147957893) (lf 139649520484396) (lf 12147957893) (lf 12147957893)) (node (lf 4362543129) (lf 9298185957018279116896) (lf 4362543129) (lf 4362543129)) (node (lf 130307497681093) (lf 8707583863400931000346) (lf 130307497681093) (lf 130307497681093)) (lf 3162371)) (node (node (lf 10805813403) (lf 9371702677753190219800) (lf 10805813403) (lf 10805813403)) (node (lf 4228243487) (lf 16577052686) (lf 4228243487) (lf 4228243487)) (node (lf 130307900350637) (lf 129755526299716) (lf 130307900350637) (lf 130307900350637)) (lf 3293511)) (node (node (lf 15235063971) (lf 9297942731852075089960) (lf 15235063971) (lf 15235063971)) (node (lf 1958095) (lf 76974940848136) (lf 1958095) (lf 1958095)) (lf 8389566565) (lf 13087801408))) (node (node (node (lf 92919001325701) (lf 92369177608216) (lf 92919001325701) (lf 92919001325701)) (node (lf 1360147564766552102) (lf 9150666030031676768320) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 123709890928797) (lf 8781532961585907662860) (lf 123709890928797) (lf 123709890928797)) (lf 1153061709118619838)) (node (node (lf 14429659287) (lf 136352327729216) (lf 14429659287) (lf 14429659287)) (node (lf 12819341499) (lf 9298240003512342544486) (lf 12819341499) (lf 12819341499)) (node (lf 7449927779) (lf 990876586725834778) (lf 7449927779) (lf 7449927779)) (lf 3326221)) (node (node (lf 12684861581) (lf 8412426952121298173980) (lf 12684861581) (lf 12684861581)) (node (lf 11806492703664705601592) (lf 16577200160) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 69826438324271) (lf 990899676470018116) (lf 69826438324271) (lf 69826438324271)) (lf 3277149)) (node (node (lf 125905424130181) (lf 1135017068535447592) (lf 125905424130181) (lf 125905424130181)) (node (lf 14295916691) (lf 6051252706886319079432) (lf 14295916691) (lf 14295916691)) (lf 974935) (lf 1080971123154092056)))) (node (node (node (node (lf 1597575) (lf 1080971125435793466) (lf 1597575) (lf 1597575)) (node (lf 15503515783) (lf 8855473075661373751336) (lf 15503515783) (lf 15503515783)) (node (lf 135254360342678) (lf 882780300064096264) (lf 135254360342678) (lf 135254360342678)) (lf 16980599003)) (node (node (lf 94568470126724) (lf 92369580261406) (lf 94568470126724) (lf 94568470126724)) (node (lf 11363716799950966136882) (lf 1135043458961997944) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 70925010329693) (lf 8117288046444081840142) (lf 70925010329693) (lf 70925010329693)) (lf 70926621089889)) (node (node (lf 32437673631771) (lf 126458199326806) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570810925) (lf 135798813605896) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925227) (lf 8117414157129253093408) (lf 1925227) (lf 1925227)) (lf 3408183)) (node (node (lf 105014032031887) (lf 1117002669220626460) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377215173) (lf 2023518) (lf 125908377215173) (lf 125908377215173)) (lf 70926084202605) (lf 3285391))) (node (node (node (lf 1155205) (lf 139651400097918) (lf 1155205) (lf 1155205)) (node (lf 12550791341) (lf 9150539919346505515054) (lf 12550791341) (lf 12550791341)) (node (lf 1794139) (lf 7231817308207136849932) (lf 1794139) (lf 1794139)) (lf 114852675792889672658288700)) (node (node (lf 1269907) (lf 131952670539816) (lf 1269907) (lf 1269907)) (node (lf 1466519) (lf 8412724221582542372950) (lf 1466519) (lf 1466519)) (node (lf 7181492323) (lf 7231970431693979353102) (lf 7181492323) (lf 7181492323)) (lf 141304224686273)) (node (node (lf 1286173) (lf 138555109113976) (lf 1286173) (lf 1286173)) (node (lf 139101174472877) (lf 1062926485121556492) (lf 139101174472877) (lf 139101174472877)) (node (lf 68726792478765) (lf 130852890460196) (lf 68726792478765) (lf 68726792478765)) (lf 3522881)) (node (node (lf 123705863954585) (lf 7822176178857304195102) (lf 123705863954585) (lf 123705863954585)) (node (lf 1925327) (lf 1112518865097424988) (lf 1925327) (lf 1925327)) (lf 2023651) (lf 3383707))) (node (node (node (lf 10134610055) (lf 1035953271707844708) (lf 10134610055) (lf 10134610055)) (node (lf 12684992677) (lf 9298167921729048674362) (lf 12684992677) (lf 12684992677)) (node (lf 68725718556701) (lf 9445471633052583362572) (lf 68725718556701) (lf 68725718556701)) (lf 9445872513899808129212)) (node (node (lf 810733705035399300) (lf 138550545711156) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12416622761) (lf 9298240000213807661152) (lf 12416622761) (lf 12416622761)) (node (lf 134706081079461) (lf 103364428267546) (lf 134706081079461) (lf 134706081079461)) (lf 3326211)) (node (node (lf 10537361549) (lf 1117002668952191000) (lf 10537361549) (lf 10537361549)) (node (lf 12953575599) (lf 738675004706947098) (lf 12953575599) (lf 12953575599)) (node (lf 139104396091565) (lf 129757136912476) (lf 139104396091565) (lf 139104396091565)) (lf 3244363)) (node (node (lf 1351717) (lf 7822257249148155150376) (lf 1351717) (lf 1351717)) (node (lf 16174932169) (lf 8707493781512778776584) (lf 16174932169) (lf 16174932169)) (lf 16712114405) (lf 15033983072))) (node (node (node (lf 900812293645844612) (lf 126454038577176) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040583343) (lf 9372062987713613070400) (lf 16040583343) (lf 16040583343)) (node (lf 1008927827197329564) (lf 8781641047976964751372) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70927023841401)) (node (node (lf 14429708439) (lf 14362935382) (lf 14429708439) (lf 14429708439)) (node (lf 138001394393243) (lf 9298276037806919712880) (lf 138001394393243) (lf 138001394393243)) (node (lf 135255904018598) (lf 1071941381092261914) (lf 135255904018598) (lf 135255904018598)) (lf 3260687)) (node (node (lf 1302559) (lf 900812294920142876) (lf 1302559) (lf 1302559)) (node (lf 141300197744801) (lf 12013830180) (lf 141300197744801) (lf 141300197744801)) (node (lf 110621361574202983892762670) (lf 9445804930211334963268) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3211615)) (node (node (lf 8412526040113757855906) (lf 8486457129393218813992) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8043744303020015894674) (lf 720650713478463496) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023639) (lf 1080971123422527516))))) (node (node (node (node (node (lf 90119) (lf 109964250382376) (lf 90119) (lf 90119)) (node (lf 3154452519) (lf 8265105207707556298792) (lf 3154452519) (lf 3154452519)) (node (lf 121510330785989) (lf 8707601867903835865096) (lf 121510330785989) (lf 121510330785989)) (lf 1153058410315284664)) (node (node (lf 122891) (lf 94568469331996) (lf 122891) (lf 122891)) (node (lf 1466419) (lf 1117010368754810966) (lf 1466419) (lf 1466419)) (node (lf 53332690034719) (lf 9445804899425009385484) (lf 53332690034719) (lf 53332690034719)) (lf 70927023808609)) (node (node (lf 2214797321) (lf 16913072252) (lf 2214797321) (lf 2214797321)) (node (lf 35738222026805) (lf 1112466082901360648) (lf 35738222026805) (lf 35738222026805)) (node (lf 8121098343) (lf 8117306070738196004896) (lf 8121098343) (lf 8121098343)) (lf 3277083)) (node (node (lf 52229017165839) (lf 9371702679952213475356) (lf 52229017165839) (lf 52229017165839)) (node (lf 1153027620231151776) (lf 12617932860) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 140203907735759) (lf 1153051255569743966) (lf 140203907735759) (lf 140203907735759)) (lf 3514795))) (node (node (node (lf 1089541) (lf 1080971125838446656) (lf 1089541) (lf 1089541)) (node (lf 2751766537) (lf 6862999537914772619308) (lf 2751766537) (lf 2751766537)) (node (lf 5839167513) (lf 1071931485487611912) (lf 5839167513) (lf 5839167513)) (lf 16846250171)) (node (node (lf 9961593105864873598986) (lf 125354929586206) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16443220149) (lf 9371909876321398472788) (lf 16443220149) (lf 16443220149)) (node (lf 8657838173) (lf 6936714440123032567822) (lf 8657838173) (lf 8657838173)) (lf 141304359002361)) (node (node (lf 102815008792731) (lf 136354475212896) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557187741) (lf 1112477078286237708) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040960235) (lf 8707854082677108604960) (lf 16040960235) (lf 16040960235)) (lf 3391803)) (node (node (lf 855771900802154638) (lf 9298122869240100470812) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1026937276495052932) (lf 16577839214) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175194349) (lf 3424627))) (node (node (node (lf 13221798021) (lf 1008923970718318603) (lf 13221798021) (lf 13221798021)) (node (lf 15772115119) (lf 8265006135112823734324) (lf 15772115119) (lf 15772115119)) (node (lf 14832853203) (lf 87970325725196) (lf 14832853203) (lf 14832853203)) (lf 141304224719037)) (node (node (lf 12147957907) (lf 116559775957036) (lf 12147957907) (lf 12147957907)) (node (lf 2023591) (lf 8855473100950141190230) (lf 2023591) (lf 2023591)) (node (lf 15504007331) (lf 1071934784022495246) (lf 15504007331) (lf 15504007331)) (lf 141303419248833)) (node (node (lf 51129237069837) (lf 7822176175558769311768) (lf 51129237069837) (lf 51129237069837)) (node (lf 9298023808193998979228) (lf 693632415926796302) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13429734148749317144620) (lf 120958896275516) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3260741)) (node (node (lf 1008894837821505688) (lf 1035937876062027806) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1695823) (lf 1071986465699643500) (lf 1695823) (lf 1695823)) (lf 2056371) (lf 13087473688))) (node (node (node (lf 1188972292462395396) (lf 1135033563021803622) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15906218125) (lf 8486457142587358347328) (lf 15906218125) (lf 15906218125)) (node (lf 12839492374438441811996) (lf 129751768203276) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 115457138711704186634747966)) (node (node (lf 954862087519273092) (lf 131953878499386) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16711688377) (lf 9150621013826612281444) (lf 16711688377) (lf 16711688377)) (node (lf 1062975421309026468) (lf 130852219371546) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3260681)) (node (node (lf 121508719730843) (lf 9150548914451132366872) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325179) (lf 1112492472388780058) (lf 17114325179) (lf 17114325179)) (node (lf 1135037413930598572) (lf 17180917854) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3211609)) (node (node (lf 95119098552483) (lf 7896071247040891846696) (lf 95119098552483) (lf 95119098552483)) (node (lf 16107815112) (lf 8117206978352254140424) (lf 16107815112) (lf 16107815112)) (lf 16980549813) (lf 16913031292)))) (node (node (node (node (lf 9518673074317735018500) (lf 1080971124630487086) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 11745435815) (lf 9298122875837170237480) (lf 11745435815) (lf 11745435815)) (node (lf 14832804037) (lf 9127575560) (lf 14832804037) (lf 14832804037)) (lf 2056315)) (node (node (lf 1206988890263601156) (lf 117658213859356) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 417811) (lf 1035953272043389028) (lf 417811) (lf 417811)) (node (lf 69825364418591) (lf 8117261024846317568014) (lf 69825364418591) (lf 69825364418591)) (lf 70927023611969)) (node (node (lf 88520954929289) (lf 125358553464916) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723570860085) (lf 12013600776) (lf 68723570860085) (lf 68723570860085)) (node (lf 7584129065) (lf 103364830920736) (lf 7584129065) (lf 7584129065)) (lf 3211553)) (node (node (lf 52231030431759) (lf 9150368772665060474908) (lf 52231030431759) (lf 52231030431759)) (node (lf 1728707) (lf 14764703795) (lf 1728707) (lf 1728707)) (lf 9372026984762366017710) (lf 3195245))) (node (node (node (lf 2483134469) (lf 116561655914580) (lf 2483134469) (lf 2483134469)) (node (lf 828755251310133384) (lf 9297996777246626889772) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8120967253) (lf 6936615359831718608908) (lf 8120967253) (lf 8120967253)) (lf 68727732019261)) (node (node (lf 113260302033030) (lf 139648580960286) (lf 113260302033030) (lf 113260302033030)) (node (lf 1515699) (lf 8855473099850629562452) (lf 1515699) (lf 1515699)) (node (lf 17248821469) (lf 103363622961166) (lf 17248821469) (lf 17248821469)) (lf 141304358969537)) (node (node (lf 120407194820755) (lf 131956697071716) (lf 120407194820755) (lf 120407194820755)) (node (lf 139100906021045) (lf 9396215820) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040943843) (lf 1071944679627145248) (lf 16040943843) (lf 16040943843)) (lf 3178813)) (node (node (lf 35736342749209) (lf 9371954881531346681884) (lf 35736342749209) (lf 35736342749209)) (node (lf 13490495625) (lf 990895278289027123) (lf 13490495625) (lf 13490495625)) (lf 111830139851395718072385586) (lf 3449251))) (node (node (node (lf 1543626759) (lf 1117010368419266646) (lf 1543626759) (lf 1543626759)) (node (lf 128655344107682) (lf 9298023806540972556346) (lf 128655344107682) (lf 128655344107682)) (node (lf 16846119067) (lf 720652912501719052) (lf 16846119067) (lf 16846119067)) (lf 139104664527069)) (node (node (lf 10537345157) (lf 131952938975276) (lf 10537345157) (lf 10537345157)) (node (lf 4362543157) (lf 9298276023513268551766) (lf 4362543157) (lf 4362543157)) (node (lf 7315693605) (lf 87971265249306) (lf 7315693605) (lf 7315693605)) (lf 9482770506746634698944)) (node (node (lf 51131384602653) (lf 8486258962213521129496) (lf 51131384602653) (lf 51131384602653)) (node (lf 4228341807) (lf 9529876494) (lf 4228341807) (lf 4228341807)) (node (lf 132507057873125) (lf 140750105870396) (lf 132507057873125) (lf 132507057873125)) (lf 3211591)) (node (node (lf 1008911880453062808) (lf 9372062969021915398174) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7449862223) (lf 5239505895649074839560) (lf 7449862223) (lf 7449862223)) (lf 9224480056518695862450) (lf 13087653934))) (node (node (node (lf 92919001325703) (lf 1135043458626453624) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304812884109) (lf 9150593972437638709312) (lf 130304812884109) (lf 130304812884109)) (node (lf 139103053766869) (lf 8117414146134136815628) (lf 139103053766869) (lf 139103053766869)) (lf 140204578824383)) (node (node (lf 10268893331) (lf 117660629778496) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 9372063007504822370404) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 882790195668746266) (lf 1892455) (lf 1892455)) (lf 3244301)) (node (node (lf 103914654638221) (lf 8855473066865280729112) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581121) (lf 10737836064) (lf 1581121) (lf 1581121)) (node (lf 62129856897071) (lf 8117450201319434911804) (lf 62129856897071) (lf 62129856897071)) (lf 3178845)) (node (node (lf 125906229436579) (lf 1035937876733116456) (lf 125906229436579) (lf 125906229436579)) (node (lf 12470404365078758055954) (lf 84671522357256) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 9298276040562678857908) (lf 963877532842246168)))) (node (node (node (node (lf 1597573) (lf 1116999922052169780) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 8855464068462118993960) (lf 15503515811) (lf 15503515811)) (node (lf 712787) (lf 7231970428395444469768) (lf 712787) (lf 712787)) (lf 8523833403)) (node (node (lf 10470137988) (lf 136349911810076) (lf 10470137988) (lf 10470137988)) (node (lf 1466515) (lf 1117019164847833190) (lf 1466515) (lf 1466515)) (node (lf 105785658228184424395685918) (lf 87970459942926) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70926889525345)) (node (node (lf 101715631349897) (lf 138552693194836) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311925) (lf 990890333439754248) (lf 68723839311925) (lf 68723839311925)) (node (lf 1621357445350457384) (lf 129753110380576) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3440943)) (node (node (lf 88521357582479) (lf 1026930676673052700) (lf 88521357582479) (lf 88521357582479)) (node (lf 178126521409540) (lf 770099) (lf 178126521409540) (lf 178126521409540)) (lf 9372022478413690945710) (lf 3162479))) (node (node (node (lf 1122437) (lf 131954818703472) (lf 1122437) (lf 1122437)) (node (lf 101166412513416) (lf 8265105209906579554348) (lf 101166412513416) (lf 101166412513416)) (node (lf 1549304248956272724) (lf 6051225687487578062860) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 68727329366077)) (node (node (lf 1812127763) (lf 123156577386536) (lf 1812127763) (lf 1812127763)) (node (lf 2023609) (lf 9298276022413756923988) (lf 2023609) (lf 2023609)) (node (lf 140752589652128) (lf 129751902421006) (lf 140752589652128) (lf 140752589652128)) (lf 141304224751841)) (node (node (lf 981886983952629915) (lf 136355548954736) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115557138589) (lf 1112510063635562508) (lf 106115557138589) (lf 106115557138589)) (node (lf 2056427) (lf 120957285662756) (lf 2056427) (lf 2056427)) (lf 3350935)) (node (node (lf 88521357631641) (lf 9150666010240467468316) (lf 88521357631641) (lf 88521357631641)) (node (lf 1486246157188972554) (lf 1112519962998456388) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 2007251) (lf 3391869))) (node (node (node (lf 9597689991) (lf 1117015865977405536) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723173) (lf 8486457139288823463994) (lf 59927477723173) (lf 59927477723173)) (node (lf 68725987057749) (lf 90169349013516) (lf 68725987057749) (lf 68725987057749)) (lf 9445872513900345131228)) (node (node (lf 14295441541) (lf 102266258800686) (lf 14295441541) (lf 14295441541)) (node (lf 8120705081) (lf 9298194964217533874272) (lf 8120705081) (lf 8120705081)) (node (lf 130307497681061) (lf 90170288537626) (lf 130307497681061) (lf 130307497681061)) (lf 3227907)) (node (node (lf 88521223397517) (lf 963880281621315608) (lf 88521223397517) (lf 88521223397517)) (node (lf 8523341871) (lf 98415820914702) (lf 8523341871) (lf 8523341871)) (node (lf 139104127639725) (lf 130855037943876) (lf 139104127639725) (lf 139104127639725)) (lf 3342663)) (node (node (lf 1368227) (lf 900818892795314216) (lf 1368227) (lf 1368227)) (node (lf 1695887) (lf 6936606350433440595976) (lf 1695887) (lf 1695887)) (lf 8389566549) (lf 1638595))) (node (node (node (lf 110512261243017) (lf 13423018008) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745419407) (lf 9298239982621621616704) (lf 11745419407) (lf 11745419407)) (node (lf 139103322218653) (lf 9445615748240659480588) (lf 139103322218653) (lf 139103322218653)) (lf 1153061708850118846)) (node (node (lf 10671546515) (lf 138551351017536) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559963) (lf 9372026979807314968678) (lf 105016045559963) (lf 105016045559963)) (node (lf 135255904018658) (lf 8707854079378573721626) (lf 135255904018658) (lf 135255904018658)) (lf 3162383)) (node (node (lf 14832345229) (lf 9371657643955939688476) (lf 14832345229) (lf 14832345229)) (node (lf 96718788228421268288241696) (lf 846764694902824992) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 69826438291503) (lf 8781641078763290329156) (lf 69826438291503) (lf 69826438291503)) (lf 3293533)) (node (node (lf 125906229502117) (lf 1144024267790204968) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698602707) (lf 87970057289736) (lf 14698602707) (lf 14698602707)) (lf 2040055) (lf 1116999920173121560)))) (node (node (node (node (lf 1335443) (lf 1116999922454822970) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 9150620980841263448104) (lf 1384489) (lf 1384489)) (node (lf 135254360342678) (lf 8781532959386884407304) (lf 135254360342678) (lf 135254360342678)) (lf 16980598971)) (node (node (lf 1171471) (lf 13423067166) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 8265105231896812109908) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332690051105) (lf 720654012013346830) (lf 53332690051105) (lf 53332690051105)) (lf 70926621089857)) (node (node (lf 85232590831888008332066826) (lf 131955757547606) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570745373) (lf 1112519958971924488) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449976939) (lf 8117450185926272122912) (lf 7449976939) (lf 7449976939)) (lf 3424567)) (node (node (lf 7010483411371519295630) (lf 1135017067730141212) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 117111478853765) (lf 15839158380) (lf 117111478853765) (lf 117111478853765)) (lf 8657969263) (lf 3309935))) (node (node (node (lf 11074117765) (lf 963886881576763476) (lf 11074117765) (lf 11074117765)) (node (lf 15772016813) (lf 9298276001523035996206) (lf 15772016813) (lf 15772016813)) (node (lf 6376104027) (lf 8117261023746805940236) (lf 6376104027) (lf 6376104027)) (lf 141304224768237)) (node (node (lf 1728659) (lf 136350717116456) (lf 1728659) (lf 1728659)) (node (lf 1564839) (lf 8486511197877514797142) (lf 1564839) (lf 1564839)) (node (lf 15504023779) (lf 8117450176030667472910) (lf 15504023779) (lf 15504023779)) (lf 141304224555201)) (node (node (lf 18143888236557) (lf 139654620758136) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100905971885) (lf 1062926485860220940) (lf 139100905971885) (lf 139100905971885)) (node (lf 68727060930661) (lf 140748495257636) (lf 68727060930661) (lf 68727060930661)) (lf 3547567)) (node (node (lf 106113677893785) (lf 7895981169550786134046) (lf 106113677893785) (lf 106113677893785)) (node (lf 1794243) (lf 1112519964609069148) (lf 1794243) (lf 1794243)) (lf 2023635) (lf 3408255))) (node (node (node (lf 11208351879) (lf 1080989267981631588) (lf 11208351879) (lf 11208351879)) (node (lf 11611185293) (lf 9298276008120105762874) (lf 11611185293) (lf 11611185293)) (node (lf 12839492374438441861204) (lf 103363488743436) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9335178535360133824700)) (node (node (lf 954848893111255172) (lf 105565599039546) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12416622745) (lf 9372026976508780085344) (lf 12416622745) (lf 12416622745)) (node (lf 130307497435301) (lf 107762474844186) (lf 130307497435301) (lf 130307497435301)) (lf 3383707)) (node (node (lf 12684861595) (lf 7896161310237346398232) (lf 12684861595) (lf 12684861595)) (node (lf 12953575583) (lf 10335182874) (lf 12953575583) (lf 12953575583)) (node (lf 139104127590573) (lf 130856648556636) (lf 139104127590573) (lf 139104127590573)) (lf 3260747)) (node (node (lf 55528357437477) (lf 7896044225443127574568) (lf 55528357437477) (lf 55528357437477)) (node (lf 16175079631) (lf 8781280757807751200776) (lf 16175079631) (lf 16175079631)) (lf 16712114389) (lf 15302418532))) (node (node (node (lf 7379454317793297612932) (lf 131951596797976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040452239) (lf 1080980472224153684) (lf 16040452239) (lf 16040452239)) (node (lf 1135030266232520860) (lf 1062926485121908748) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70927023841393)) (node (node (lf 14429642887) (lf 15034024032) (lf 14429642887) (lf 14429642887)) (node (lf 12819325083) (lf 9372063014101892137072) (lf 12819325083) (lf 12819325083)) (node (lf 1108016365720846502) (lf 8781713113267584204826) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3326223)) (node (node (lf 18144022454287) (lf 8486258964412544385052) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557171361) (lf 11006828580) (lf 106115557171361) (lf 106115557171361)) (node (lf 140203907735787) (lf 1071977664975978588) (lf 140203907735787) (lf 140203907735787)) (lf 3244383)) (node (node (lf 8412490009117514285188) (lf 8855392010868080934952) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1744981) (lf 9445453616455050592264) (lf 1744981) (lf 1744981)) (lf 2039929) (lf 1116999920441557020))))) (node (node (node (node (node (lf 155655) (lf 1008913530189774888) (lf 155655) (lf 155655)) (node (lf 6912548903) (lf 8412679160297501147176) (lf 6912548903) (lf 6912548903)) (node (lf 14832804051) (lf 103363220307976) (lf 14832804051) (lf 14832804051)) (lf 1153058410315284664)) (node (node (lf 221195) (lf 102265050841116) (lf 221195) (lf 221195)) (node (lf 434227) (lf 1144031966519083094) (lf 434227) (lf 434227)) (node (lf 69825498701911) (lf 84671925010446) (lf 69825498701911) (lf 69825498701911)) (lf 70927023808577)) (node (node (lf 3825410057) (lf 17047289982) (lf 3825410057) (lf 3825410057)) (node (lf 35738222026797) (lf 806222407751811080) (lf 35738222026797) (lf 35738222026797)) (node (lf 7584145449) (lf 738678306127511584) (lf 7584145449) (lf 7584145449)) (lf 3490077)) (node (node (lf 17044242358287) (lf 900814493943431196) (lf 17044242358287) (lf 17044242358287)) (node (lf 1153027620231119008) (lf 16577429564) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 140203907735727) (lf 1153052355081388126) (lf 140203907735727) (lf 140203907735727)) (lf 3309929))) (node (node (node (lf 872488965) (lf 1116999922857476160) (lf 872488965) (lf 872488965)) (node (lf 3825541129) (lf 7084360466799689891884) (lf 3825541129) (lf 3825541129)) (node (lf 8120967255) (lf 8781713103371979554824) (lf 8120967255) (lf 8120967255)) (lf 16846119099)) (node (node (lf 81605370723245044522893318) (lf 131951999451166) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16443154597) (lf 8412724220483030745172) (lf 16443154597) (lf 16443154597)) (node (lf 6510321697) (lf 8117306060842591354894) (lf 6510321697) (lf 6510321697)) (lf 141304359002337)) (node (node (lf 120407194837147) (lf 138553498501216) (lf 120407194837147) (lf 120407194837147)) (node (lf 139101174472891) (lf 1112479277309526028) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906726115) (lf 8781641058972081029152) (lf 15906726115) (lf 15906726115)) (lf 3440955)) (node (node (lf 855771350710796430) (lf 9371909845535072895004) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 179227241136206) (lf 17180917811) (lf 179227241136206) (lf 179227241136206)) (lf 17248952559) (lf 3506547))) (node (node (node (lf 1105927) (lf 1008923977362178134) (lf 1105927) (lf 1105927)) (node (lf 102266259734690) (lf 9298023803242437673012) (lf 102266259734690) (lf 102266259734690)) (node (lf 16846135515) (lf 6936696424625011425292) (lf 16846135515) (lf 16846135515)) (lf 141304224653533)) (node (node (lf 14295441555) (lf 117659287601196) (lf 14295441555) (lf 14295441555)) (node (lf 2023575) (lf 9150621006130030886998) (lf 2023575) (lf 2023575)) (node (lf 8634112179769926238370) (lf 1152999578523123726) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9482770506747171700960)) (node (node (lf 51131384569883) (lf 7895963151853741735960) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362592315) (lf 1112477078420455438) (lf 4362592315) (lf 4362592315)) (node (lf 13429788193594314407980) (lf 12617236540) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3293509)) (node (node (lf 8265006124671624773784) (lf 8412670147600688250910) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 778319) (lf 1071986461673111660) (lf 778319) (lf 778319)) (lf 1859795) (lf 13087506460))) (node (node (node (lf 9740061028098481635332) (lf 1117024662070427760) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915460010125) (lf 8486466149786613104704) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709890978005) (lf 130851279847436) (lf 123709890978005) (lf 123709890978005)) (lf 115457138711704186634616894)) (node (node (lf 2080579607) (lf 136351925076026) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 9150666049822886068324) (lf 12416524441) (lf 12416524441)) (node (lf 1099004218327990436) (lf 140747824168986) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3326217)) (node (node (lf 10805813389) (lf 9150593950447406153752) (lf 10805813389) (lf 10805813389)) (node (lf 12819226783) (lf 1112510064575086618) (lf 12819226783) (lf 12819226783)) (node (lf 1135039063399366828) (lf 130857722298476) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3227993)) (node (node (lf 99517145063587) (lf 8412580081105698816040) (lf 99517145063587) (lf 99517145063587)) (node (lf 16107962574) (lf 8781289765007005958152) (lf 16107962574) (lf 16107962574)) (lf 16443547861) (lf 17047249022)))) (node (node (node (node (lf 1106053) (lf 1116999921649516590) (lf 1106053) (lf 1106053)) (node (lf 11342766215) (lf 8486511172588747358248) (lf 11342766215) (lf 11342766215)) (node (lf 16443482325) (lf 129751499767816) (lf 16443482325) (lf 16443482325)) (lf 8523849851)) (node (node (lf 1206988891270258698) (lf 123155772080156) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1482931) (lf 1080989268317175908) (lf 1482931) (lf 1482931)) (node (lf 105785658228184424664186958) (lf 693632414249074702) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926889590897)) (node (node (lf 10805780617) (lf 126458065109076) (lf 10805780617) (lf 10805780617)) (node (lf 68723570860077) (lf 9127780360) (lf 68723570860077) (lf 68723570860077)) (node (lf 8120999977) (lf 107762877497376) (lf 8120999977) (lf 8120999977)) (lf 3277089)) (node (node (lf 88521357615255) (lf 900822190524940316) (lf 88521357615255) (lf 88521357615255)) (node (lf 1859779) (lf 14765416540) (lf 1859779) (lf 1859779)) (lf 8855513644349823500462) (lf 3244397))) (node (node (node (lf 4630618117) (lf 117661167542358) (lf 4630618117) (lf 4630618117)) (node (lf 101166412513444) (lf 9298023798844391161900) (lf 101166412513444) (lf 101166412513444)) (node (lf 6510256153) (lf 7231763265011608305676) (lf 6510256153) (lf 6510256153)) (lf 70926889492573)) (node (node (lf 113261375774854) (lf 94569274638376) (lf 113261375774854) (lf 113261375774854)) (node (lf 1564857) (lf 9150621005030519259220) (lf 1564857) (lf 1564857)) (node (lf 15101304993) (lf 107761669537806) (lf 15101304993) (lf 15101304993)) (lf 141304358904001)) (node (node (lf 120409073901723) (lf 136354743648356) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399599773) (lf 16577036300) (lf 103916399599773) (lf 103916399599773)) (node (lf 16846282987) (lf 9445795903220870905888) (lf 16846282987) (lf 16846282987)) (lf 3244349)) (node (node (lf 35736342732825) (lf 9298185919634883772444) (lf 35736342732825) (lf 35736342732825)) (node (lf 13490487432) (lf 1112510066856788028) (lf 13490487432) (lf 13490487432)) (lf 2023669) (lf 3187075))) (node (node (node (lf 122887) (lf 1026943873429831776) (lf 122887) (lf 122887)) (node (lf 128655344124066) (lf 954873084648259642) (lf 128655344124066) (lf 128655344124066)) (node (lf 1126020867820241050) (lf 8707583855704349605900) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 139104664527037)) (node (node (lf 12147990681) (lf 136350985551916) (lf 12147990681) (lf 12147990681)) (node (lf 3825639449) (lf 9372081014206750490710) (lf 3825639449) (lf 3825639449)) (node (lf 6778560549) (lf 6936696432321592819738) (lf 6778560549) (lf 6778560549)) (lf 9482770504547611443392)) (node (node (lf 51131384569869) (lf 8855193843688383250456) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228341791) (lf 12013649934) (lf 4228341791) (lf 4228341791)) (node (lf 139104396091627) (lf 120959433146436) (lf 139104396091627) (lf 139104396091627)) (lf 3227975)) (node (node (lf 11208532131) (lf 7822194198753371848744) (lf 11208532131) (lf 11208532131)) (node (lf 6375989263) (lf 5903588682303826657288) (lf 6375989263) (lf 6375989263)) (lf 8389599349) (lf 13087703092))) (node (node (node (lf 110511187370119) (lf 1144050657881211000) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062952877763625100) (lf 9298167925027583557696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510733455517) (lf 8117450174931155845132) (lf 121510733455517) (lf 121510733455517)) (lf 1153061709118619886)) (node (node (lf 10671562903) (lf 123158187999296) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751533025091634) (lf 9372081021903331885156) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 909415) (lf 8781532969282489057306) (lf 909415) (lf 909415)) (lf 3260685)) (node (node (lf 121506840682637) (lf 7895918118056491204636) (lf 121506840682637) (lf 121506840682637)) (node (lf 70922862567457) (lf 12013797408) (lf 70922862567457) (lf 70922862567457)) (node (lf 69826572574767) (lf 8781532987974186729532) (lf 69826572574767) (lf 69826572574767)) (lf 3195229)) (node (node (lf 125905692598437) (lf 1080973873006903336) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430150867) (lf 8117261021547782684680) (lf 14430150867) (lf 14430150867)) (lf 1040503) (lf 1008913529116033048)))) (node (node (node (node (lf 1204359) (lf 109964250529850) (lf 1204359) (lf 1204359)) (node (lf 11745419399) (lf 9150611973642008690728) (lf 11745419399) (lf 11745419399)) (node (lf 778327) (lf 8117414143935113560072) (lf 778327) (lf 778327)) (lf 17114833147)) (node (node (lf 11543879812) (lf 138548935098396) (lf 11543879812) (lf 11543879812)) (node (lf 1482805) (lf 1117024662405972080) (lf 1482805) (lf 1482805)) (node (lf 1843297) (lf 6936696425724523053070) (lf 1843297) (lf 1843297)) (lf 70926889525313)) (node (node (lf 828750302635278472) (lf 139652204838996) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311917) (lf 1112510063367127048) (lf 68723839311917) (lf 68723839311917)) (node (lf 1621361843396968488) (lf 130852622024736) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3375413)) (node (node (lf 105014166282383) (lf 1035937875927810076) (lf 105014166282383) (lf 105014166282383)) (node (lf 178127595151364) (lf 1466462) (lf 178127595151364) (lf 178127595151364)) (lf 1974385) (lf 3211631))) (node (node (node (lf 11074084997) (lf 136352865214584) (lf 11074084997) (lf 11074084997)) (node (lf 101166412497032) (lf 9371909854331165917228) (lf 101166412497032) (lf 101166412497032)) (node (lf 1549291054145634328) (lf 84671790792716) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 68726792364093)) (node (node (lf 5570256915) (lf 125355600674856) (lf 5570256915) (lf 5570256915)) (node (lf 1564851) (lf 9372062998708729348180) (lf 1564851) (lf 1564851)) (node (lf 1859683) (lf 130851414065166) (lf 1859683) (lf 1859683)) (lf 141304224751809)) (node (node (lf 981886983818403986) (lf 138554572243056) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139101174472885) (lf 98415686696972) (lf 139101174472885) (lf 139101174472885)) (node (lf 1941613) (lf 11006623780) (lf 1941613) (lf 1941613)) (lf 3375425)) (node (node (lf 123705863954589) (lf 9372026939125384740892) (lf 123705863954589) (lf 123705863954589)) (node (lf 1695939) (lf 120958292312156) (lf 1695939) (lf 1695939)) (lf 2007219) (lf 3416479))) (node (node (node (lf 10134560903) (lf 1135030264486920288) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 9150539925943575281722) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332555767837) (lf 738667311011233804) (lf 53332555767837) (lf 53332555767837)) (lf 9445872513900345131196)) (node (node (lf 14295670937) (lf 102266661453876) (lf 14295670937) (lf 14295670937)) (node (lf 8120639513) (lf 9371981940512506298464) (lf 8120639513) (lf 8120639513)) (node (lf 125909316706469) (lf 7231862351899992031258) (lf 125909316706469) (lf 125909316706469)) (lf 3252619)) (node (node (lf 103914654638235) (lf 1008916277895102488) (lf 103914654638235) (lf 103914654638235)) (node (lf 8523341855) (lf 135799216259086) (lf 8523341855) (lf 8523341855)) (node (lf 139104396091621) (lf 140750642741316) (lf 139104396091621) (lf 139104396091621)) (lf 3162443)) (node (node (lf 15235080355) (lf 8486313014205142695976) (lf 15235080355) (lf 15235080355)) (node (lf 16040714383) (lf 7231754255613330292744) (lf 16040714383) (lf 16040714383)) (lf 8389566517) (lf 14228676692))) (node (node (node (lf 756688309476966532) (lf 117657945423896) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16040452263) (lf 9372026958916594040896) (lf 16040452263) (lf 16040452263)) (node (lf 139103053717661) (lf 990868890144440332) (lf 139103053717661) (lf 139103053717661)) (lf 1148555360443678910)) (node (node (lf 14429642899) (lf 139650862661696) (lf 14429642899) (lf 14429642899)) (node (lf 12685107355) (lf 9298276032309361573990) (lf 12685107355) (lf 12685107355)) (node (lf 1108016365720846502) (lf 8781641055673546145818) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211535)) (node (node (lf 14832607389) (lf 6346436651858344083484) (lf 14832607389) (lf 14832607389)) (node (lf 106115691421857) (lf 135800424218656) (lf 106115691421857) (lf 106115691421857)) (node (lf 110621361578709332567834702) (lf 1071964470836445252) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3342685)) (node (node (lf 125906229436549) (lf 7896161319033439420456) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430134419) (lf 7231844327605877866504) (lf 14430134419) (lf 14430134419)) (lf 2089207) (lf 109964250284060)))) (node (node (node (node (lf 1597587) (lf 109964250579008) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 9298194933431208296488) (lf 2751782949) (lf 2751782949)) (node (lf 16510541974) (lf 990866691121184776) (lf 16510541974) (lf 16510541974)) (lf 17114816747)) (node (node (lf 9961448981879698046982) (lf 116558836432926) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12685090997) (lf 8486466160781729382484) (lf 12685090997) (lf 12685090997)) (node (lf 8657838175) (lf 8781370833098833657870) (lf 8657838175) (lf 8657838175)) (lf 70926620958785)) (node (node (lf 85232590957989897477251082) (lf 136353804124246) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 95507501207548606221221916) (lf 1153057303420731400) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7315742819) (lf 8707745996286051516448) (lf 7315742819) (lf 7315742819)) (lf 3473719)) (node (node (lf 720663361889681550) (lf 8412670146501176623132) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 954873085387358340) (lf 16577822828) (lf 954873085387358340) (lf 954873085387358340)) (lf 8657969261) (lf 3408241))) (node (node (node (lf 13221601413) (lf 1008922877850550356) (lf 13221601413) (lf 13221601413)) (node (lf 12550774947) (lf 7084387492795500675124) (lf 12550774947) (lf 12550774947)) (node (lf 6241869851) (lf 693631314737446924) (lf 6241869851) (lf 6241869851)) (lf 139105067180253)) (node (node (lf 10403111059) (lf 102266124582956) (lf 10403111059) (lf 10403111059)) (node (lf 1564823) (lf 8855446079352376918102) (lf 1564823) (lf 1564823)) (node (lf 15772459235) (lf 882783598598979598) (lf 15772459235) (lf 15772459235)) (lf 141303956250849)) (node (node (lf 33537319477275) (lf 139654889193596) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100905906333) (lf 1112518859728715788) (lf 139100905906333) (lf 139100905906333)) (node (lf 68727060930605) (lf 8781532974780047196196) (lf 68727060930605) (lf 68727060930605)) (lf 3178821)) (node (node (lf 123708011454621) (lf 8264916051025648255006) (lf 123708011454621) (lf 123708011454621)) (node (lf 1925315) (lf 130853897093214) (lf 1925315) (lf 1925315)) (lf 2023603) (lf 3441023))) (node (node (node (lf 747680011046158471) (lf 1117018065000661092) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 15906218149) (lf 963880284305670208) (lf 15906218149) (lf 15906218149)) (node (lf 12839366271999406669852) (lf 107761535320076) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445872510601273245884)) (node (node (lf 954862087519273106) (lf 116560715481146) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16711622837) (lf 9298276029010826690656) (lf 16711622837) (lf 16711622837)) (node (lf 134705543946405) (lf 120956614574106) (lf 134705543946405) (lf 134705543946405)) (lf 3178761)) (node (node (lf 14832345243) (lf 8265096191712208519192) (lf 14832345243) (lf 14832345243)) (node (lf 17114341567) (lf 12013748250) (lf 17114341567) (lf 17114341567)) (node (lf 1135039063399416036) (lf 140752253354076) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293515)) (node (node (lf 55528894308389) (lf 8412553059507934543912) (lf 55528894308389) (lf 55528894308389)) (node (lf 16175079625) (lf 9445363544462503018504) (lf 16175079625) (lf 16175079625)) (lf 16712114357) (lf 15436636262))) (node (node (node (lf 900812294652502150) (lf 136349643374616) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403384938639) (lf 1008923977697722454) (lf 131403384938639) (lf 131403384938639)) (node (lf 1135028616763703452) (lf 1071933684510867468) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70927023841377)) (node (node (lf 7895918115861830975622) (lf 15302459492) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16845856923) (lf 9372081028500401651824) (lf 16845856923) (lf 16845856923)) (node (lf 7584145509) (lf 9445804907121590779930) (lf 7584145509) (lf 7584145509)) (lf 3162395)) (node (node (lf 52229017165851) (lf 8855193845887406506012) (lf 52229017165851) (lf 52229017165851)) (node (lf 141300197728417) (lf 16577232932) (lf 141300197728417) (lf 141300197728417)) (node (lf 132507192090799) (lf 8781713149551467921500) (lf 132507192090799) (lf 132507192090799)) (lf 3277151)) (node (node (lf 8412526037914533249156) (lf 9150539916047970631720) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6241820755) (lf 90169080578056) (lf 6241820755) (lf 6241820755)) (lf 1056889) (lf 1135014318951071772))))))
set_option maxRecDepth 524288 in
private def p26327 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9a778c63708c13bbe0258e549b3f012c7604203855616b46cf871a83f7080c00981fa84ff017413f80ae9ddb0fc42274e9783320b2268dc4450b991c860178dc88e1f0aac39e87208e031ec438046e58dca1c3a636c5331d2d0e7e1c5839e988f333c6238c39028231b2667cccf027a052c6744ccf9a3605146674eeb8dc23ba63d886ea9dcf07bc1184ee5871a0f0a771c38b008a0e826c6c2911b191dce3b9879b0e893b8600b80ac9dbf3b7c63b8147187d3b7e0a1814f19e53b7631086729db709e41644ed980aa3b5e01a80769dab1b840314ed38bf6016c20f430185220d8c1804ed186ba0e0415981a099a333440a4813f029a30f2668ccd1029e051c6194cd19896050c668452f8b8214bc27c85949d9f23dc477868511e53b3625484609d970a441804ec984fa3b1e2988248883b17ec20e4d298c6218dc6944ec5852e0382761c6eb0f621b84760c10500c53afe29a85cc9d7b097475dc1d104993ae60e481c505c60e0a75bc2a103f11e8e3d185ac9d6b00ec0ad80bb01c53a6e13e85311d351b963cd86e49d6700bc2658dc89d630e2c1d24eaf894e117a756c4ab036501ae082806980d600040344eab8802389274fc38b1d3e11e2754c40d1d4f0e2c02183a49d3f102c2028e9e9d4b07440ff4ea3871e14cc1e14ea18a6a14cc2e646ff8dfe1ebc3854e7184fa39c274fce9d078537de2fd8df69d3b14bc29685cc9d37093c00c80b29d3312bc1f14e9783b2093a74ac037022a08ac0404e77807a39da749c38f0b993a46298825d1bf53a3e0e882469d1b07440fc4e3d881e38f2745c15501293a2624d84609d0f12cc71b4e85821e01e2741c0191cbd3a0600881369cff0e2c1d68e409cfb09746ed4e69807a07447344e7b80aa0332398c79b0e611bce39a86f29cf30ff406e810100c539de12e809a9ceb1e6c3874e738a62394e1278e5304951dbe3d8876e9ce314c42c84e6f801e02b2736cdc308c139ae29883c29cd309740fc4e6784fa14c46fd4e65829a1182731c0bb0cbd398602a80ac9cbf14c41274e5d82de025272dc027011939660e880229caf0ae42e484f68f0f1e1c1cb4e55804e0192382c79b0e09394e0e8826e9ca307441274e4f807201f2726c04504b607440fe4e4b8c6e09640a785471b22023a724c5470eeb1e443ba4e47852a0a4c0114e459b22151a721c27d015d3906021840d073d38fe0ca819705911e463c087908b0b0b9c08b457d8b0a15f41e1441b81ee106a38cc5f706ca1c62339c5f70ce538f630e86569c770ba411a4e398c1e17bc33e856f0cc938de2d383e69c6b31140a28d109c670acc15781a68ec31d841da46e38f561b8a6e9c5f51ba5182e2fa860a8f1b1ec43c6460785d6181a718c14b19bd0bc6144811b05e138be14482f08c0b17d417486049c5b11040c5811c9c57388404647418f621d02714c74b0f15389e6c986e89c4b00bc0458e23872a388637987350e911eee3a787ab0df11cee39d873d0f711c8e3dd872297d705145f54e1f842213e270ec5f50c09386e2fa86069c330da42c741a38bc2068a70bc35f07050a6e143829a9c2b17dc30b866e9c27156c32d41a38aae195a0cfc19f057e068a386c6eb0f621c32708c5e50cb1383e25e84e09c1b17d42ed8e0905621812705c5f50bbe0b7c3024e09897a13e238cc6230ce51b7636e87190555381e10c858309f51cde2e282c886e31cdc1b84e05852217dc31185cc85530a3c1544e03869a380630982ef85120bba6ffc52b1bf537f60b581cc9bf70744124465f889204ca32dc65f0b62196a6fcc5fb01e637de1f7841a92c317d42ed89609beb178432e8df38b82138a4ffc5f51be513ae2f1865c89cb17d44ff438989ca16cc275438587120abc1c24df385d217743044df194e22b7434e8ae09bdf29cc57d868115f937b60b5840d08f537ae05d81329bd300fc04a4de78bce13826f2c6b106be19ca6f1c2e7046937860b38ddc9bbf03446eec03b01291e1e3a385150db31b643c3426b84d6376e01e80969bb3371c6e58dd78f1e1d0e3d587429bab00ec0ba80949ba70b9430547658e821ec43b24dd1807e0e824b3c5f512cd373e01f809692cf0ba430541cb85c20b9c0e549658b62170c2094237842213ea118c231056208da4b0c2e90c11257e4af896112ca10844b34a1185d6182a4ffc2eb0c11258e4b18a0b142210844ff496392c6281421189f892c7109c21689f692bf25744b1842312bd2576213842d12b937362ed86029b97132c01583969b93023436bc6ed0dae1d0c1cb4dc7899615126e2c6ef1b871e6c3b94dc189a200c41cb4dbf8bc217326dec029044a01926ddc52b078536e629283c29b6f09942b04db5821e036a6d9c031072e078c6d8c7470e271e0438942f585ea064c0984daf829e11826d6c5a50a4a15826d5c3d507c90236041808c9b53012c03246078bb2181a6d3c0131b4b099404b40a3810a028a6d1c07b00f23686173822e9b3f1edc3d1474b8f5e1d2a6cec2ab0e2e1eec38c4d9b809e028a6ccc5a51b2f0f4c1f24d958dd21bd63d786f4821b04341644d938f5e1bfa6c8c7910f021bc2388c7ab0e2103361ea80ae8187030c06680229b1f17e410882c89b1b0d94311830083e707a40f980228b1317dc2c484fd843213f2510ca2115e2143450e4a2189fe140c5104d8b842213da6c4c0f30835) (q (ReplayFast.packedGroup 6 0x37aa7ffc2c902263b627fec0fb083d1d961ca8765086d3fee2f084e29ff30f3438e4ff7827a11040bf84910ef61df4380874f023a001c1d44ff58dae02427f9c14b0f293de60e88f789db709d476d4ff1884a06c27aac49d1ea93fbe0af80bb026d3fb67f58d9e9e3f367c02583c71e3d3fae3708ee912b93fa60f680229fcf0abc0d04fe582fe110408e4fe380b601741644fe1808a11342258eab1d6139c61e48e709d2f066c74b46ff887e05f408e86ff03613b0e0248ec28e0b10fc0be870502393f7e0898f029fbb00640ff4fdb9dd6367a7ecc18509423f5437dc1b11cea1bea7ebc6df0dea3f561e7818501413f4e02783cb02fa04f47e8c0a11b2a022a7e7c51d0ada15127e6c64d081e11fa7e5cf7b0b993f261128da89f8f0b7408b4fc5820a1eb27e1c02f09963f0636b808a9f7f0924126820d06c20a0a7dec49b08b93eee132809a9f7307642634fb79f3a366a7dac4171f3d3ece20b8fb189de2a027d7c2e1045d3eb606d85eb01b93eae20b8a849f53105c7928f8d1f3d3e9e02a8fa587ae390a7d1c4b108f93e8616d82a89f3f0f2427783a69f3b1bdc774808c9f3714a47ccc5270b993e5e7158f4a9f2b036c06e85eb05513e4e2b183c30c5610ec2314f9183b2139a7c7c3ab04e213b42c74f8d8e9e1dc27c5c6f30ec13e2668d85cd0a520f0a7c3c27d049d3e163ab877a9f070e2c1e14f4987923d227c0c44d05fe04da7bfc3cf0f553df602183a09ed30f3c7b44f7b817a0fea7a3cf471b3503961d587bb1b35037e072801101bd3de612f81fc9dab111c2248eca9cab009c1128f4b1daa39527bbc4d309b20e6c68d847f0aa315441e14f75889617327b9ceeb01193b96326863f1a363b942e64f7183221ce27b7c04103fa007406e4f6d80863c8a77ccef90ea93bbe37b86f91dd21d043718eef1cb53dae37180629ed3062c0504f6789ba3aa27b2c41711f53d8e323855e9ec31bdc7afcee9011d3d7602480648da3011426e8eb08d9f1b4436786170ced0d961b286230ced3d6e25e84f69eb302b402d82c88e231c4437680909eaf10fc0904f55887a117a086c11502193c9621e8f249ea71d247a8c6f301153d3e7a683949e93133c7a44f4d8e961cfa7a5c4cf072d3bbe0178eef03ba0e5a7a4c39709de1cfc3a583aa9e8f09c46ff4f4586c23b2a7a1c4911e831dfc3a84f3f89b215942f18eb09e7b1d3479dcee901153ce62f186589e6f1d2c36f4f358c4e0c02799c2c91e6303d407c80229e5f1bd405047058e0a1bec0504f2d802e01e2795cecb18d93ca61cf8f278bce138a792c49908bd3c8e1fe8eb09e4303742f481f505ba0aa278fc4170dbe1d2c1d44f1d9e0601da39cc1531bd50dd61ba87250e713c6e21e87609e3300bc78bc40107291f0620485cc8e571cac3e04ed7876611823d4c1530f513aae26b84df0b993a6e3ce85789d0f10fc38e4e7189de0eaa716c5791c4b1e743a9495d804e022a3e1c10f1dad1ede01783948f6b012405047b18212044416447af87ae02c23d6c04900c51eae02480a28f5302ec06e47a7888a111c26b85cc8f4b013c3d1c41707511d6e0c5875b000e02823d0c04f07511e6e1eb8e9a8a5f16e4297479581063aaa3c4c0831c491e161e98e868eb7021c7164667886625722f7c5ef0ccd19962f786648247021c0914121810e048208fc087023d0476043811c814b02140524299850e0a6204fc085013d029e04280a681430214050408b8106022a047c083011d024604180908e7b0f5c738472b8e7a1caa384c73d0e111cd63d6875a8e371eb438d400d8e6a003237ec7350df91d5e3d8875688871e1422147078f0a1c1a291c7a10a451e063db87a28ef31edc3da47258f6e1c923b5c7810f851cce3c087328ed31e6c3b446d58f561b523b3c7ab0ecd1d3e3d5874e87db1ebc1f6471d8f5e1c72369c7af0da51d8e3d787948ebf1ebc3bc45ad8f5216b23aec7a70b591d6e3d285ac8a471e2429144438ed6110a1f6c76307d90ed63ae83b48eb31d6c1da47578eb20ed238fc75f07691c763ab83b485571c7c155471b8e3a0aaa36dc71b0555003636d800c8dab1b5400646d38da600326cdc3cb010a366a78ac0390741181e2fa86069c731b046e94e1f86aa38e220dc5f91c3d0fde1fb841a9c0f17e47034e098bf238226f2c5f71bc928462fa8a109b9b17d46e642378bf208da337c5f70cdd19de2fb86768ce317dc33843fb871a0fea304c5f50c11180e2fa86028ceb17dc33a44f98bf213e227ec5f909f913d62fc84f49b1717e46c544f78bf213da27dc5f909f5131e1c784c687470e2c1d143a187160e826c4c5fb1b1110662fd8418883f17ec20f43a587160e9213fc3d704fd395e2df8e569e270f547304dff84be37fa6e8c38b1ba13c461fe847a8eff1e6c3bf423f803a08fc09b4ed58e821b82375c08d0dd61ec476a43a5808a102c26f83a49a37111c68d44c18982008a787c417076a0ea43ac87b10e993c361dc847a8f3b1e043ce4f0b82d6043c0e64eff821e3bfa784c04103f93c1e017825709a23722782c61d04993c0e02b805905913bfe77f80dc9e0313bc289471585561c743d682738e2a09ca77fc01700ed3bf61cb8dd70a8905be0b78efb80660252720c38b1c813be603186e78e6a1b9a77bc5ff151502060ac865e80ff01fc00780809deb178432b4ef3895a) (ReplayFast.packedGroup 6 0x1d628b4c38d1b11459e3ed8022a2cb1a9470d516385ca1ab470b516186ce01e403d90ad02260834164515f8782422a816c60312ce382c2ee902c90ff2494214887ea2bb1774272515b92064566508896700fd44ce89984908f071bf43c1515792ce284403b5003887a400a8aac14b011d454e01b829d045607e2844c449211144ee325837f02e244ea8a8c2f70261422e0ae908aa29f056c6ee512fa25e397a876c3cf21d9452e01e914aa29b05cc6ee4267807a099c04b514b84ce026a8a4c2e1070d451e371806aa28b1aec0e651438a6216528a0c04f1ce144fe1df80228303105c48c404d809a06040505049a092018a0e3c17b0202071a89ec0bb0e72112c32f8fad0826037289dc2a306893f260148fc8a2730f241d54e2d879238b41d5513787be249289ac4bd09e944ce3c186fd014144c679b8066a25f1c642ca490187be2402896c033012d44ae01d80969b53012c6d48f371ce144a60b481cca24f001c08e40bf817e063c0995125854607e2891c25b1bf544860b4837f0689447e11481cf03f1447605c810b01c137166e2808ea237136c26a85cca23318dc28e8e44a22f0bdc125511584be3aea889c5251dba0f0a7c7c04f0dea1d2c7c780a284db09b404c4f218f4a013c7908754a223012c20b8f430751443e21f8141023944360a6849d087a3bc2885c0332213098404b51078292024272ac0491ca944160e882f70499440e1e0854f08fd0eae02583aa9e2304ec7884fed804e052c7f65101872a1dcc22e50ff87de43f607d841ca1f711847a8cf510eed42ce8598090a1f31dc43a18392a1ef42cc04750f5807e3ac225cc1d10401080e25c8202a1e704f4846488d912a222c211888c9fbb003c7ee46eb80921baa878c895085a223a877cfdd00ed40b601a902d00ed1e861e587a0a1db062c3da50eb84ba025a874c2530121439e0bb80dea1cb11c42f18654a1c70dac33a40d581aa031c01150bf883a257a517ceab145b01147584a2ba17e27c428289ec945301248248064944f43246324a25944a28bc5148305145928965128a2b061a289a512c309062a2892375c0270dd5298e1128b7e94c30dfc0e44a5f94c2298c2138a5ea1c336342ca40ed81e203b401150df82d6103402180e2a1bb00bc04650db84ee09ec16450d982e2435e3258480a1ab05ac240475b9b261bd41e7875aa1a7132c1cb45a38b4641ba868c4c91f8300bc7e040f781ee008a867c29303b2346a866c3c1077217e42fb8594a17342e462e50cb84b2095c69850c99a92094c69c48c79192231c21388ce95170d9c1b18e5e92b7177430449578ef21ef24aac9551516255c213895a951710ac2148a8a92ab29fc4aa84331509431e1568608813f013c04f50c58782168c2af50c38a1226c2860c7230f6542fe2888507152938ae0178e2b072942f62fc85f70b1542ee1e0809b0026093285cc25518a93a6e02080da958302e406d4aa9877a0aec02f8e4692bf257c3338a9d953a10a42128aa8953b2a8c2178ac08ccf10c4333842b15392a4602080df01ba0a3c74d4a8f873e13a24f5c9eb15222a3c2878a96952314342888a9093d727bc4f8850b13d542de20b8c62a16b0f4c2d383e09e5f012479786e8a047408c37750b39b8a117a858c04f075542be1e0812f049d42b607c80ef00f142ae017904a9b4301e403d820d1b4142a61ea83e2a14f1d7c39f4e459c8a0242852c265214714ac12650a18ee6118a84fc3c7082e3fda84ec40121370e543b9845ea133064405650978226425614f80daa12704dc848c01d0499423e0a2908d805e022a845c0bb21130bdc09b50879c1607e2842c6750cde0abc2d88e1c9bcb185c6f250838046391c10982c88c33186430d83c2a103003c00c820085030a040cb80b0a0ff25844ff83a2a07700b4266903aa0fb12bc1f3507b8c2a38ba83cc3591d9541de3078664a0eb16c42da841d057e19ca839c5810ce915f62be8670a0e304941804a8d951a27c44f6850113d52a36838850f0a122a32838ca950a062a42837c5250ac541b630b86729d1310f4744506b810a062c2209031014141a6016906784ae0232832c4ef20c7145436c8752a0c30dac33b505f808e02b282ec3fb1f35416e292855ea02f405c6f550598782158282bc159089211ea82ac2711b35414e1e0847aa0a300ec0ba809a8f8310443e0504f82b637aa826c0272097052c04550499e5e1b7a823c145087e117a7ccc5670ac218647cc50458daa1bb2821cf25087a403a820c271016140fe738851d204940f6013903b8a8a36440465039887e1d5a81bc6f5204d40d60158f16a06714942c850318dfa1d8275ac03f1d69407e2f4901e9f0f14c47c34e9b81720b2238fce9b0e3d36c67c2849083c336c40f0502f9d5e1dcc1ca502d802e0382815c019049140a601884d10731409e02783cb014140963a787589cf300ac73c8394a047370c7575021894206141e7804f082e12443c18f218dfa3f5275ac0bb1d6a3c8404d501f83ea0aa27ecc1051fb140763af876ca03711f423d85e30c321732006c00d0e920e5a80cc17b0f69405e1b18136a02b1da43a85013889a112c808c4d309b21732807cdc3076940367aa8fd520171bf43bb500988420ea2803c17d0f693f660248fd89d5f10047575005806a103475480dd01c617a408982a8a007105c248500182f6))) (q (q (ReplayFast.packedGroup 6 0x7fa902c295051e0382901c28f052616dc2e484e103fd480601a810b017203728ffc417074d47f615e81a0a3f71d7c8d951f9845608a416451f782ba04da8fac417092147ce07782c8a3e30a8474d51e983a247a28f7c363068547b63a58e70a3d7008c05c8eda825702bc1db83bb0046093c05580f5025547a612d9124a3cf096c73351e38a3a3bf275bc03704563ada25cc25b0971477615190e6a3b710fc0a0845ea2071db488650bb889211fa847c7910a9112460bf84410921392688686371c913a0613082f702c242ec740809aa0bf02ec0ae8e9a9b6310f424e8db08e23021c388501ba0360f0a822ca8b034104ae1b1812b03413fbe2248fee9ff30dbc0d94fe980aa00dc7234ee180aa0eba713c1f71fd1334614782930401333e0448cd1199d388e495892d199714144974bad887e05142304ba78782158a5c1c567220615925bace2301212c0e0878ed89593052c7aa471188821c72142c0f501de3a6a091cd05028a332a006c00d02461c445b6412382460a1413191dc8e23048c1318b8302921c42399c52b0abd0a161ea873315920a12399cac9171a1ccc388c12304be2e0c3888b789593098c091400d801a2d32091c00d02462d32398c0910e620c7a369c663082e2b2232fc15903223b8432f432183a23d12146c6ef1b8646a2145c4ef2271048e190812323ba048c19083d5050b020c5c18b8d1c4e053c0c8905f2089048e19083d5051a0a24145802f01060a14257865302e2120423e83fd087611241ca873f1b261b4c02380ad02f6048c5ae428587aa0c841428b031c4e055c0c880bb015a0bd4007801900ba476c3d8837d03850c867fc802f17062db40a4832101151cce0a78bad16e90c8637887330a56434414482870ac215942d4862b06422e9a7fccff923c613245b6908f23cb112484551e396da2e340a590ab0dde370c8d48b94a3a302ec0ae80410546038a7fccb6d23a2020c5c690ab02961ba43778b951b8610f424e84610c56159c2b285a50a363fe45d051e1889a3dd2847d08f16b93d161268f45049147761468289005e2e0c8ee8b5d0286022c3748d93024211045ca51dd823211248ee51c78a56471a713cb5d1c4e2e328efc3c10ac947767b88b5c8973010415184b89c5b13bc71651db85923d6402d80b9076e008a8ecc5e9055147162d885c109cd3d6671f8f5881f717ec07d82c886430dbc1904bad8292052c5d6508f827a3f02388c02f04a61c448474f918a5609347318f9095eb13bc2ce866315e946e60858ed883c300c40f0518b8792462a89ec1532279446612c9118a0d70f3c835470582821c1237fc1410dfd3fde1e38ff69d0f021c7435111878e4442790c3cb1e4140ee12b903a9d6b3ad487a4f4980623d228dac02b1d81392e0418e4a8f4b0f2c3d25107804e441a333c1010ccd425e01a909695530ae45544f4b80623d2a8bfc0291e9545ce13191b4a23b00d488e511f806e447a858c3cb216144561a89172a20b096c88250d98962436283dc35120f50a061eb82809f730cdc8bf4e638a5644525c0c03f073d1c0e2998fb887ef17ec1fb46d58bb61812006c6d50a561c0c1318653001a15925adc93d11ee1a4c49f46d5a37200bc042828d0516013c1e586d30daa1cfc1388f4b17011c0e38191b917191b56042828d05161b5437c80a28e072e0c381802f010a0a34145804f07961b4c36a90450dd21be409d808d1b360284129827102f6398c6ff8b5a970337fc5c04bb181de0692006c4c9005e0214146828b00191c0e0178085051a0a2414591c502862ec40c5844102461c0c02786d4a38b02148e251d78892056423e51d58c5611fa8e9c35b0505474629591cf8ca61592006c04f001946e60178085051a0a2c78c91b90e7d473621e8490a397052c811d0232155471e17b90910261423e017828b050e133c12981e29cf3010473c4e27828a423c71391c6a39300d408787a8a38f0a341448f56a38b013c822c28d051600bc822908c9c3338642c551c3897a362a8a8c0bb22a1449602091249e231edc788908ca38316a42b151bf807e026a8dec15f1cc546ee1d68f14a373013c36951b78892059423f42f582ae0bd28dac52b05e6092a8d9c4a1082e0f1c24851b180aa3a1601a8e84a35f0bac70e478789de1e1a77fc0351dfd46b60be819f113946ae132912c8e3f0f3438f51a988023c928d3c0c50045469623483c2a34701247ea51a1887a11828cfc3c31d270e347495147a28e1bb28cecfdb1cb53f5e0248fd71d81466e2ee8602a3333e3c36f5197871639aa8cac43d078e1c728c9c6610b15464602587a29e6b14ac124412f825e3cd20f0c1e1072d44ce0c283cf093a10f4899518f879e02828c6c3fd0f6d462e042804f207d0fbe1f78418a31310f47fc51878a3a16642a25161875a365a332c0551e26458473d459386a21854177872b0cc916362c983bb0b19461605d81308f470f1c3d1463b8c2618ea8c1c5d30c2614f431c4c4799a2311a8c0c5410c7138063918e008537175c14d517f85b245f62f282a8a2f71adc1728e1aa2f3176430150678c2638ba797c3690ce92576797895c9c4300bc8338e21205145de1b4906ca2eb192c23e51738c2a17ba7f5c02700923fac03242df8bbe0b7c304517185be177c1544f8f87963e3a398c7310ddd45be3248562a2db194c2b1516b8e86) (ReplayFast.packedGroup 6 0x2d9253dc4dd237529c65388a7b14da1a2c5704a7b8d121a8453d4a718d3a1a6c3418a70a63701041518200a63303bc07880ac8a4f4a0c49444c78a4e131a98bc0af06ce02b230ac61505dd4c560a2808aa62701240be870500064122988c3d507cd463e024918ea52f00d494b530f85220a540c8815302614a5e1478295021e4a5a986c5b70b960a3c14a841301c536d601a8db4a6171d2c8585309844a2c320b6c16d04d94c1e0a28fc0a5fb0ae415b92fca60b133c5bd530385720ab411a92fea6030a4473152ff85260a3c26e81fea4ff14ac93f52fd8a560a0c93f52fb85260a447c3459589f2165297cc12702f1292e022826914954bde13190a385260a4485148dd85720adc1498291048e0934298828291b3236446e830d11e94296149829121494bd61c5803f1c8d4b263718dbc94b706940984a4b85260a3c26e8200949309c472f4a4580aa4b22520c291051e29145208a5b060a2922520c291051e0c2418a8a40948b0a441478a4514960c3453751f781ba0b7407142fb81760bec8fb52d1829a4b42979c5991c9547b66fb847e8987130c27b4efd9dfa371c00091ed0f154bc633192b7a56e1d4a977c0bd01c54bb61c581770ca639042068ea91eee0ee423f52eb85c6045a95dd2bb0dd94ba62958f82a5cf0f2420b91910cc64b963a8877f091d4b8e26784ef044a418a970c02925b54b7e05d91f6a5bb012c81fc3c9207d4b6e1128da8a5b310f496bd02523214b3601492cca5ab372c7a6828aa5a73d346e545438c5e150a89cc4ef0b3208942669063a0c644e2898c04b044a44c47384e299ce238a42a252d18c6e1192967c43d22214b366cf82571ee5146636c8518a597056c6f452c9871600e472352c78792198c24f841709294b166f4803500f203445c050e9805a43a2961c0010f454b06250841715794ab62ff8a9490f710ac43d47999d0e1db2380c41723663d047cf449180720eb433240f381e6107a09fc41702fe1244220813f0ef61df4380874f255a04723cbc7970f321d043a78397000239c2591c3df15792c865918b2105912b1e5048ac50a222b1a95fc4ef257b17fc2ce8af0a5771d0c1cc52b98942427a091c14b024546e60778f948aab18fc3268555233d3ffe8dc8ffea56f1e742bb52b581de068239bc5b90e6d4ace20380bd01b9484e151921297d72fac0a5813d17dd28ae5158a97152614244f752138082484a756c36f1d594ac60278f48a4270e5c1ca84c907fa484a3b9c7731e3140de81b873ea55f17fc49752ad800e1e8a868d083042e0b227e6c567174e434423e4f91a50a1e927a2c52b1f213c167828f449f973f3423f863f1f954aae01a920101c60a5416452a9875e0fa2319c6331d114a9e20b92a5893e198c56152a3878211fa950c1d5049d4a7e7a687a4a53b18cc232529b879e4122868c13b21a13e4617b85630c9e3e4294cc0bb252f054c06d4cd39a4a0514669432d865a038a760c10b1e392fe63738ec08b7b16f42094beb97d62fe25c1c65317054a560c29026a52747b439f4fdf806a01ec7ef807ea52305746f5528f851e0a4c0fc528da37a05ec813508982ca42222b6cd9b0ada42c2945c3af07c948f6147923ca5131b9c3d65287820a4122942c74b0dd14a0e3308ecf0d0e1a344925281805e3bf293fc2910526093a77ec51d0996166477e5221a44240d2911c4d1244549f600c801300f10ed61da8dc308c549ee2e18654a4f30cb41265209a4120e5a93bc74b2281150e28e859b0a8549d6257847ca09301248245273853e0b2290ec2a3243a4492938c4d1241237022a3c59b0a8d49be257907d02d63c32936c4d10e4149ae0e6917b090149a62648dc89f6f09c47db52678b761382932c1cd01de0722931c391075d114e04187470e7e1d243c8871d0de615242298090a4c3478409c525f89660fa292ec6f924b71d3c3d25259805e10040a78b74a233053c88c5257880238aa910d2210e7d3c4677487411e2149561db83e6a4a712b485a4ecd8c5e3b32928c02f08f211f41fe813b16e9493e01a8664a0bf0a8c82f50bb82be42ea75fc24f18da3afa926cd8d0f35492e25091f49fe310847f851a1893a4682366c37f0d9949260bb8480a1af05dc86b4dc78a3a16646e350d3805e434a90ac0b924291c461e38710a48f0e3c0e98022a48b086427d52439cce2ffa7e1c13d1f8549060b88480a47f14d4124502b84a23e9413e8531205548f616c82c883c3133c0f0471f810e110438f523ba142370291cc401214240d23b9c773235148de1e68710a46740d421f9232a46b02f42095233a4361cfa918c7750a9548be056801701b60b640e1522d89de3572915c00f1f49407680e8492a1c309f40e890e11ccd48a631b814708c145460ab9150868b0d1411d8342a44f0834117522586b60e0a911c3971bae1522910c74b2321462628e91889fcb1c047f2521f85f2173290ec01d1d35486e28e83c90e39486628e83c90ead485e36283848ceb0d7c33a50e184b6438472f4e4387ae011c7215215817606822a3c51d0a8d484e071801d040148460e8825b053a08028afd15f2209483e1eb85f70bf2450e13e9142a41b10f48d94f85810e3e128f8c11323e13e162208f850921443e0018d93221d40be200843f028240ba905c7f310ce10ac42552098e8e1e442a551e389a2478a903c28f0526)) (q (ReplayFast.packedGroup 6 0xbc721874d0e823c641cb90d31a8a13246a485250b4a471c2b0855f08d215525d5c3d31f320f9c2d38d4d093e2eaa7ccc49717572eac79ecde11a192eae77d813b17563b5e8a78cda9c871e946568e430f453b4e7da8d4a8daf00ac36b8e5a81cb013c1e580e49cdf180c6e685d90abd39b610580229cc3187c3374e2f82ee2e0a6f9c401094a426a6dcc417093e10d26b5c4d11c5d35962d283e09abf00bc0a78ff49aaf08341414d3d87ae36e268fced301593466295824a9a1334d41128c0a99cf1e947a68dc0827f0f1c09f4cb99bbe2e02609c4a1175711040bf83c723ea3d043bd80071fc92ea61c583ae95c716c46f945c78b8e17042274a698ede1e3476b4a67880243e42324a659b82290c3a283b31cd9290e0189222947f0f1c96c4a1b8b8e16cc2094a1794d229942108a66942b141c50b4a13942628fc50a8501143528fe287850915c5284e28885050a16284a37fc6ff1a12133c68f46ff8996133468143f787ee008c07e841e84db05cc13646e582821bfc0be800303621b947e24a39881210447cc4a3782e646ca326c63f0a9e19348cf475b804e3cf485847578b22162c10c84f880c7018c6b2473b827a1d6c37490f280c7018c63487570e751be68d186f90e9e46423abc06318d2378468c87571ad600ec04b914f229a339c6a68087146e10f490d91028ecb0eb46cc47578eae32e40318c691e42378468c475780c631a429cd14d025d018e1e3841700c634642509323182600d429c8d571e423fdc65c8ce71e2639ec02a80bb02f63ff480687d91abe008c1218fee8a73010c5d48bab075a1244720839f19724dc46af40638a72355c031919118260eb451f4063882e14e46ab87571abe12641e387510efe47340bd874d0ede018c1fe8f25028a053c67391511a99018e3aa86e70e9a3ba4021839f075a304c025802700c64c5408087a919cd1d5e1c58ba917561034754816b095e49ac2408f0d08f6304c30c84451472012c75587551a7a1b9c6de453981060f1c01787651abe05ac2578a390e9a3ba43a08f11011a1edc1cb843b08920ff43ab84810a72460c5214a3997522eac8c887a51826398465c4765805e0e4420b84010f2a126478c8765028a1cfc0808ce70e9639bc51c518d86ba0e0a8c1c6531ad145fe8c690569c5f095c95d4a439a9a094412993531a7a18fc2958320947f46c46b28a398f4a32e21f9c3f307e204da51bc2651ad128d67ae86e10e8245fa4e0c15b1ced1cee6ea8d5e86e71a5c18483730e76460a4dfc6130c7226f68608e2e86370a3c16d82c8861f0c6c1878a3e86270c4c51a89bf091a28e2189c313137a121c4e043138912122c51b4307860e0c5c1898a42a7130ac41618116a70f432462e53858716134c7c445198a321d4a992c3fd08b94c0e0229302a38f0f4c9924a9d84c6471a333c66715393ad60ad8eb4a32f0f4c8cb50178176405a97fc04525fd18561a88614a70729142484f7787163dda9c0c61f07854dfe7908d46a6fb129c87b510f82fa129c200843f1d5e426c887876ca6f717fc8ad5379878e40329bbc70d21194dd60138f1f1a8d44c60149130a6e73b0c826537187fa1dda9b7c449008610348de8ded03761ea29b6c17b026503962c8858b04e213b4072536b879e021438e536984fe0a047ac536787a23a1c374904b0002000c38253659e0a15929b1c5c709c538de1e98e36a6c3162c70c8edca6bf259479c535d8776157a949cdcd23363a9a913c04f25263c6276cc5ff09de2a52097c3d51f4a14c413e801900360f0c058812f1cbd39861ea84af021e398473d8ed91e1606540cb82e123f2489a935c4af02d611ec222810f240249ac85f535b805e3f4a9acc3ad07c54d5e2398b80a6ab1b7c7fdc74b05153e862ab8ffa8cbf0f5432f4e6f87aa0644737913c9e5b079c7d0401180223cb275dc25b1d754d4e12c8d68a6a30a3c16d8e3ea69f2334468853d11954d36087816903854d2e6a9859f1aad2a5e2ff8a96a693382c06d50e9829e43a29a3c02d01194d168a08e259c4a15e62cc84ef0a3a0f242bc5343887e12649a0c18b1e854cfe24c8f42a67b379c2f385c708254cee66e8d51031632ba865c58706d219c2864d0cb21914ce600c801300f537be1b0824c95ff2d6c99d8def15fe4ce299dc6830d1619f453c4aff8d3a1a1c57f53398d0619ec53a4aff8d262bfa99bc2e124494cd60278c2ea57700bc95d8090a667095c6994f53805e3d4c1cc5331806a44f2997c4491e2146fe1ea83af1d3146de05680b1001e085c3d8922f1eb1429e224815f08f5403620b84991e32429c8e647779592052c806877700021bcc82551b384c246fa17dc44d05f53d063d18f412365401601c80bb02be1034802832d865a46da7d1c6471f454cb626490f4a65700e478a839f0bce14ca7ddc03b1f75059e01d81671f754ca629585338a66138a6eec13b1bb92fe681a802b00922fe43a453278c92168a992c5a507cd4c8e0138f1ea643099489544c5842a131427c531f82fa409a98ec08f0de21bbc3c88dc31daf3b5c2a4432d82ee02ec1968feea3d707448f54f43879e105c7a187a09cb3180c30585b3056213da5b2c0bb23e216f45b28965006e3c0c72c80d702160b248fc81cf03fe008c2f38e929cb302ec2de8b6512ca3eb47498e588b7b16bc2de4b658b9616dc2094ae1828a) (ReplayFast.packedGroup 6 0x2c142fc805f025e105c1e38b4115862af4422857125b102ae4b8818101ae07040dc8cdb037a0b741ac81d1051e0b140fa90790c4a187473b80ab247e3b6c10b84851d720c4c8e082968627268c63b40ab9cee097c11d80ab052e30c463b8c3d0316105c45042978626051c14b8d46862731045c38c38852f051c9a18c2c83eb0b14153828f1bd60ef4313844b135a12142e681f504361c0a0c0c0d7038206e466d810f037a0744080808903020c4c4d38297029e050c76f8deb077a26b44ba8484852f035c0e081b9021e336c0c0831305da0db40808297138a1cb418f8c1f0e5e012c0138f6a8e5b035c0e081b9037a043c66d81810626269c16282ed06da0a5c14789c5063e1cc43968003005e009c6c98c1b1eae2fc47f08dea938b035c0e081b9037a336c0c08313134e074412889ad1bd641e491f82170f8e12124d6c3bd0782121410b8dfa934f0d6491e85fb0bea2ee40a7888c8627060406b81c10372336c153810f037a0d640e889710d5e25bc189923d029e2e4a189c96f0286053c1538101134e085c686897506260c7449388ab091624fa4bac2a7051e07d44ba49a7890a268e20b87d892eb0944162805d043625d43138deb17de1bac6464975a0f237ac3818f748d5f0d6414785f70e32363431186af138a48f4749823b04822a242424971837a06e4518496f92de25c44d1848d135925c62458489134d25be4b8896f090e25d20c0c0d7038206e466d810f037a351c6988c17093228c40c04d319a8e0404013804b1df24642686c61d1bfe197260ac4011829336e8de90d50c3a41e2656c0c501a6035c24291670fae45a462ec4210fb1301e566888f175711544454b878c6e2b3644b891508ae249a544c017043604cc1dc858f06c902ae02e80aa946310742e183f51bd641e24e2c35905b20a3c2fb8365247a075486d8ec68eeb389c8ec448581a6469a114c20f1cd905be0b78d0d1bc2058e1148d43090a351462e80831a8e058c603816f1a1a2e1c5c2936f02d63904754840d19b611042578f0d1bda43547bb84470bc2012c87c8656890b351c24c843d02c6301c0b78d0d090a0ee41ea8cad22224d0c0bd91b0890b31746a3843d0106121462e80830eea336c6a3843d02c6301c6a4934325ba440c65647759a8e10f42428d490452350c24c845102c6301c0b78d0d0096105c88890f902f6353432d92930e7218bc2ff8acd08961062242c2291a86351c0b18c0702de34348cf804b21f23532114c163180e351c11492211a8908a67e5808902c6301c0b78d0d1c8605bc68684af21520e441d78163845205bc686810f02c601fa114cd4702de34345c38b850eea00dc115822902c612148568e3f23f232b40c98cdb0882271492f85a90b4e35248c58d4a890b058c3ba82291e2632b424289c59a9a05bc6868dd11a9227146a583d31d32351432d862f22b217fc54d49c59a9a37446a4859f0ad213bc27d85ab152512167898cad02c61dd41148d4702de3434259925f0b52169c6a48d4b09f613bc8c58a89090a27123bac77502de34340b18e848eeb0154656807100ae351c3ba841f082e3744137938714611dd60b78f3c8923043c998416f9dae31740b78d43170e2e146a39323180e12445d5416f8eea35140b78fe5180d05be3ba8d451f964dfc6568b87170a05bc0b18d490cca3c1c01b8d309daf1dd46ea8d449da7009c9b947759a8e1dd46568ecd830a127421e8f429ba33d1c8bf47759a8e10f46e8877518ba052c76b8c07209a1ba4377874b1b8646cc6a48ecd1a9a351c1ea83e50b4e3b4a8d9cdd10eea317476b8c07209a1ba43a58d990516352a76bcdd1170e2e149274dd19a8e3b5c0b18c068eeb351c21e849d025e352c1ea83e50b2e1dd46a1912b1cfa34c401883d507ca165c0978d4b04a209948f18d488eeb37a46e78b811ba204ec128826507fa13246a4851d08be1dd42a251b18e72336a8c1c4a50c5e2eb2744c62f1d1129fe20c8a7e82df058c0b7917f9b32352a7ccc17b231d390e62e8e4322fe460c66d4e4398ba00ac0468251211a04ec6568d471f321b7c39f87ad1eba0e541cb8101043a0ff426481dd1c853e6637a90ed1f32463a8c1ccad0dd21bd48768d46a2ff1bb43a1917f095e460a8bfc6ed0e8645fc8c14ed7887a1274991911118ba05fc76b51a387aa41f28cfd191082e127c2ff87510eaa1da4373843507fa1b447e48d30a30740d46a24f6f830a4a6a7a3cf47235631727a3cf6f1e8e350a7b7c4ef0ad200e48dd83ad09b244d41cf83fd1ede16a46a6860325593dbe7b78d451a8e1ddc686925f1a9a456495e4f47809e3d247388d310e9a1d543a086fd21a63d1c6a44f9d805e3e747ea5103825e352a87cc7850966352c1f3903f201b16a46a44fe5a6ea3f2e6ea8c5c9f3305ec8de8cda9edf351c0b183e907ca12b425783d51a9a34346568185258e496c3be4e439ede34c25d5cf2119591556295825f1cc607442b0856309b61354782861d1d26173422583c282df351c20b83d502c63c4c73d83e51ffa381c7d841639a8e058c3a685551da5058e6a383ad1a861dbc3a08bab18ba3bec09d91a91a8a05bc0b18d0d1826336a5d5cd47082e2e1c5c283ad1a863c643db90d31a8a0ff46a4926b1a1a12847fb8cdb214e46f40af844907b23ff47518fca8aab351c5c38b85075a350c1e98bab18ba)))) (q (q (ReplayFast.packedGroup 6 0x5145b4420f85ba01cc19b83330346159c3628e0b054616941ef822f0aca130c546410da3be07040dc8377021a0dfc09a820e88ab068c3fc8073066e0ccc8ef833506463f1c0e081b906ee0dfc09a837ba47a083e2fa85fb09122da45e1820f03b90c461c382a986b645ca0dec05d03790a9e5e9822518a90a5e14b8c068347035c0d1420f841e0a9c08d888f0d22225a153c8e90d222382107c8a30d2222aa0eec89511ce046c45441d38f661c8c0e9907b127a285449441d391ce0dec46f41cf910622440ee8884834701cc19b83330ace0b7415e83350346268c0e785a9070d06f615e82c50379073e5c182bd039e159c0dc837f0aca0f04294857d055203cc44682971ab1073e1df8564837b420c05741a383821b141c340ab935e267c22a89a880e70b7403982bd07020704055820b041e32b2055c2dd00e602ac06b81a303a645f406980c5057a0e040dc81bd039e0e0c35b86a903820a9c15491851bc22714829824e855303cc24442a7857a0b1410b916721061f5c0fac42d0fc5074e0d182dd00e60af41c181d322e2458c36081f505ba01cc15e8381039e06f40e080d709020b14055816f06220a9c4d5821b0b1a0a5c47588e511aa15bc6ae41f585ba01cc15e8381015606e40de81c101ae12040d188e9159a07d408d88aa83a7074c15480ab11ce0b7403982bd07020704055837b885a2382154c1d305ba01cc15e83810382068c1c1867903720aa422d85d50622079c3dc870906f50bc61a782f086f706a40a8811b091a228a154c2dd00e60af41c081c1124e284c0e941f5a30a337a0e9c0d7122a0b7403982bd070206f40e080d70902242c0d182dd00e60af41c081bd037202ac06b845903a6272452b811b0622461467441d38346116416e8073057a0e0c33c8381037202ac06b85cf03a614240fa831102dd07d606b8819063e29520f3c3110c75074e4dd89db069e046c1888613137a18ea0d1c2df00e60b7415e8381037a070406b888b111d01ce16f80cf018a170c0d182dd045e378c039806d00ea079c3fb80228347033c2e189950346074c0fa835d058226cc3fc80ab05520dec03783db0162017a1bdc2dd23b207b406b82a685530b742f491d903ee407c0e989210346033c2e180d7073e25c47078f5b0b460e14087837a83a7033c2e182dd0552074c8ec42a98b86033c4be82dd0c360aa42d984f88c37170c06789eb12fa035c51681a303ea0b043fc80ab01ae0b7430d896f098a0a9a30dc6c7070a043c95441a38b86033c16e917d0346074c449889483a707c4704897c8347266c06780c50b8607d41ae82c11366035c35d838503a6068c2ab861b08f6196a0e9c2dd021e08d43578ba901a60b748be85e501ae0a3c0e983db0c3238420e9c47b1e1a49bc1f184471a3625d432b924703a61cdc263499b83821af41c2488b9336222a1bdc0cf01ae170c0fa82dd022e0dec4d34a31912e226433d88948ba317442ea89b89127224c2858890934f222c70590f0933710b444a497192e2266a4cac891112a143c44149218382485a245c88f1102122c44c46af8d5e26522e1c1f506ba02ac09d918505ba035c05589b30b8607041c286c50d7a377409d8c472546394c7b1901f0ac5170e09d81f506ba26cc05580d705ba170c8c289a7188e1204829892088af28c422b8459155528c6553845b15a528860e985cc854f0a9c06280d3051e121492383bd077e45a442249a78276170c16e8efb022d0a5e09d82971599170e05587f9136607d41ae837b134e382c06b85c2942710b449d45c3827646142e18de11389170e2448d890b6a170c32c8a1311c2242c45189270236116c1888ce89427284c245893d142b10b448b4a13913e123621688a88913123424488ad090e22824e2cedf1a8d269e09d80d720a60b7424089219ca245f2244c489091624820fac9b30156035c16e8381247a07040dc81bd0b5e0aa4069918503a243ac12781f520a6269a4d9c0ab01ae0b741ad8381038206e40de80d306b648f42d7918505520e0491290eb03ea269c2408f0d0d7641f24d6c35d034126ae1ad8217247906760dc819c934f269c4d58ae1175d26ae0a7814316cd269e16282c1166a2c840a38b3093471b047054981a672091a18ec31d1a9112364948919091a228a4bec981132e25f4282897e932f14448614981930226d428389b292f7158c5d3905c833b0d740ce49758902068c223847a92e325ec284899692df01bc397484587f618a42e647f98bee0d7c91e47af8d0a1a44577473780de017c3d784fa8e630d6c2fc82192479067652d819c8e5f070408b472d945a0eba357c97b0a1e266a30ecaed15d619fc568431f842a0c7a2b8ca1314422b9c50a8ae481570d6405582dd055216bc91e85b103aa41e406780d31f7247641c0838303723a2c6f583bd0782121410b824904de16a42af431f84361212095c1d500ba04aa189c14d04aa18dc532429788b6116448541f58bea17ec44640ab86b202ac16e83808303096431b931c81570d640e881c1037206f4153818112e21abc055896f03ea48f473b8b3883eb351c06b81c10372336c0de81f520f2187473b8c77052e2eac56642978ff226ac2428637042e37fc63e40ab8302035c0e081b919b60a9c08780d3037a0b741ac81d112e21abc055923d0e6e41e46f58e8b077a2cd459c84850932) (q (ReplayFast.packedGroup 6 0x1cc19a83330126031406982dd034607c41bc828f033a074c0e781bd0d621b1433c81c101ae17a419183370606026c91e81230451026e04d845b03ae245c52781dd86a215ac83d872b20ed075e0a081451649073e0de86b100e60de433c80d706460cdc18182dd051e073c52c8ab903ae28046c78ab10ad6164a0ebc073066e035c0e780ab156a14440de41cf837a01cc0558323066e073c52e81d70a22278a0ebc073066e0c8c0e782dd034629420e7c6b100e60de40558337039e2c040eb923d0bf6108c56741d780e60ccc19181dc839f06f435886c500e60de433c81c10606164c0558073066e15bc2b581d7039e28f43988af683af01cc19b82dd12660a3c3988d8f13a506f60e9819d0d8a035c0558073066e06f457d845b156506f60e9819d0d8a01cc06b833705ba06f40eb845b13fa068c53e41d78d8a288c0d18a98837b01cc0e080d70d8a074c0ce86b106f20b7408b850903ae116c53e81bd1559075e35886c500e60de40e081ce83a71ac4362807306f219e4055833506460c0c16e81e703a626dc3fd81d71316164c2ba89b10bf20c7c91e41d780e60cd436282dd0156074c4da8731132e25fc0d1899883a70b740398335066602ac0e989890a2225dc0d1898683a7074c16e807306060cdc19183350156035c33c86c503ce075c1078983034626720ebc6130a7e18e42e885cf1341074e16e807306060c8c19a80ab0d8a079c3d9872303ae087410786130a22074c4c6873112f9083e35886c500e60de40e080ab066a0cdc0e789b883af1ecc39182dd00e60c0c191833501561b1435881e703ae0b740398335034622220f3c991132614444bc81a3131d075e30a898483a70d3417741cf80e60cdc16e85110a122a645798117037b01bc24441a380ea1cba0cec07306f20ccc19180d3018a06742468b932479067603982a30d621b141bc81c101ae024c2f48333066a0cdc16e92a3022e45b40ce85bb09c506760398337066a4a8c06280d3012617a416e828f03ae346c1074135873e139a091d169024502ae03980c501a617d419983230156382a091c38b071e25ec274410d98d218bc632409381ae024a055c37908ad024e069807306660cd404981d3039e0e8c1518123021a0cdc0558135033a070414b419d989e31242688c42826b0b740398323066a0ccc08681cf02460a8c06983a303a6024c055819d051e031409a8c5f1112050462084d11869067659f8b2709a22cca055c073066e0cd40e980ab0382034c1998093039e0e8c15180c502460c8c16e811703ce06748c281a3189230cc200899f138e046c52941a3921a100461d8c2f028205f44b94135a30a4b7c0ce8e9707720ef40de412385ba04d40e08117039e01cc19b83350666074c12381350382068c086832305ba034c06282a303ce06748c288890296048c12b8cd2848f2344442845b1189079e02a807b1b4208bc05783b70451074e0e788ff039e0b7c4818073066e0ccc0e788c3048e01cc0d1810d03a6079c1bc8d8083a7073c0398333118601cc19b89050a8219ec0f3835f120d04d616f80730666074c0398335066e0a5c09a42478a82241209ac2df039e068c0868073066a0cdc47e8889120a04d41ae81e70a8214a449741e783460434039833306462eec24541dd81a6091a09ac333066a0c8c18181e70a82077409a8131078242420eec335064633d409e81dd1a4a1a441bf8d6883cf24bc47188a50d22173c30982f12182079a0e7c07306660c8c16e81cf0bea177c70e83790917034c123923c88af123491e4247818a12320e7c07306660b740e782470e5e074a123c1cf00e60ccc19a833700ea122c0e781a3021a01cc19983371ab6074c1ef934e839f073c1238457034604340398333066a034c15180931a6a356c12b8c608a5310b4486424780e60ccc19182dd03821cbc03a83df070e0d6c12384c50ae1115e0398335066e0a5a055c4570155123624681d5042e091a1bdc7f906f5122e14b83df119a233c28888ae839f068c086807306660c8c16e837f022e034c062807500de122c0e7848d0ff1073e199833505460dfc191833706060a5c0e744c3a5be0bec7ba448d83aa44fc12641cf812631840e78d1083a72324467842d1189073e33c8d35039e04f40e9848d04ae356a246c8d1117e233c2e7863a891701cc1bc86b10d8a15c4244c073054a03140698323066e0a3c2fc923d042a116489f86291d260c7a22cc3bd00450b061ad9082841f01cc15280c501a60c8c19b82dd051e075c0798844834701cc19980d7066e0cd49518323212201cc19a8337034636241fa91ec8347068c16e820f058207042568386869f0f7c2b8420f8346035c0398335066e083c1af86b11dba11fa107c073054a01cc19b833501ae0d3c951833306460b74147820f01a6075c22ac35b0495075e1c7828f247a3c0c0eb8022869f068c154c1c11f8d083e68d8844834701cc19a833701ae1202086c07306660cd408680d71705043603983350666115404d81a30219026e019809a834701cc19b83230666477c96f410d841e0a3c039833706460cd419981a30ff211540868303135a0aa4440848b112e221c44888851132223c309834f0ba619fc8c089570bdd0aa603983370666068c3fc828f06460cd422a810d135a01cc0d187f9041e1164154923c88b317ec2448b391772) (ReplayFast.packedGroup 6 0x73e2778417158d06e60698b7b052206e47318b9c8373034c5bd8041027214dc03080d316f60ae41568235240504e60698b7b02724c0c15682b9046a07ec1288b9d03822c34022829104ba096c59581b9232e39cc13e8aa883732e8c28e8599207904e60698b7b071600f42e485b705720ab47f491bb075a23740f7833681a7073c11682b9056e0a4c148829501a61bdc0dc8b89148a2d3c141902702f6093c1e0813916be062c5cb41b9839e074c29b82c104a20e440dc41d3839e0ae42e484f7045a076c2db8b9d25fa29145c484e7099e074c49540d3845a0b041288ee9052e2d3c5228b890062034c5ce90a5063d034e77482c104a214dc06942979dd2073c160825105720adc04e828324fe034e9a38b2b039e08b4160825101a606e20ebcfd5172d073e11681cf148a2d3c1888b2b005a0b041288293052202340eb86e8839f00f41e9829707ca14941e9822d03b600f42e485b705720ab40e7822f09f20b742af429797120a5c188c1db007a17242db82b9055a42941a884e9045e0c421a8c22d007a458218fc08d165508b615c81db055a08b416085c90b6e172c15d9309063e138c273855d06a20e6c304841d12c60d7c03185ff1416105c5cb435f961a0ab415d84b316de045c5cb8105082e251a1a8c5b70b92138c29b82b9055a08b401e8291051e0d345158e570ad227544ec89ef13e627c42eb8613061a1a3c2d086390ef21e7a1a6c5b7218d0cde27c860914550c7e15c81db055a08b401e85c90b6e0ae415683118c120c1627c857085bb00f42db82ad0ae2162c3528e1c8583172415c84f90b6e0ab40ed82b9045e172485184e3007a18242b8429796562e749368257052d091e8a6816e807b00f412890a3048e00f412885c90b6e0ae41568b9d04ae2dec0fd8235006e334446e8a4509c1091e160824716550b0601e825121462e7401e829784aa05bc8a68b2a83f717242db8293051e07e40fd804509c1092e02a80350fbe391a107ca09084e283a0bfc49d239902860bf86630946272a01ec0a1007a083c1258b2b052e291485281b8852f028401e820f04962cac8528b0d007a0284107824b165639f45bd8b9d22722e8a123ce7d16f5083e5d185c50b6e0ae415b82ad052214745ce85a91cc6428c97b8e570ce2018c70e822f16f615642ad8b8507062a341ef8a41052e083c12342978f5e1872125c0a1007a165c2e485c50b6e0ae415b82ad0522092c14b8a45058215145ce85a91cc6428c72b867100c6387411784e70ab62a341ef85ff0c390b065228b89005e0ae415b82ad0b7e0a3c3c787930e861bcc1cc809107fa04ec9554297961a092c01e859705720ab411a829716f64c245d181d320c50a5e5d18297173a1514154cffb0f150a5e01392ff1b922e22125c0a1007a16dc15c82ad052207045ce85a91cae018c70e820f046a091c7318b7a848f4c240e985ff1439083e5229301260a2e220e0c4c905720ab426684cb16f62e248dd82350381028601e859705720adc1498291052a0a0c5d18b4f07a2083c5ce851d048e2c34024824b1656396c37486f5014205ec12783c102722d7c8768b9684972c345ce82b9057637645c4805f25e9091e01e8ba3041e2e7428e8b4f0b2e06e48dd84c90a8a49dc3c5420f807a4bf20f3c78b0ec615e20eec0010119074e2778ba283732e8c5c48efd1739031614782951b6900f606290a503a62c342e482b909f20ab42db85a71c3a08d406282bb25f6017c97a84e1007a06e41128b7a83a703142e485b7055a16942d380d3173a387403184e11712132c95740d3a25a17242db91bb075a138c0f78cb900fd031697d85970b4a169c0e98b4f00c62cac5ce80d3011a1bb43a186e90dea1bc43c8804f21a603145c48545099246ea069cb9d055a16dc70e85c5005e2e241d68e410bfe034a0ebce5f0dea41520e9c2ad057208d42d292fb0b2e2d3c5ce8b2b161a012472d86f10dd21bb43c886f50e86372c5c480c5207615145bd84c90383011490340c585260a441d880c4837322f445c8501116d04d677d9359075a4d5a01ec03d240d034e32a8b8f0c5e2a6a062ca490145024e46d830511d101ce04982dd00e6045a04dc925124e19ec494407380e60dfc1bb81b901360ccc19a8323066e034c0629185091a0dea049c10f012502ae02c807a812701cc151807301560de404985e905ba0a3c06b80d303a607040378f030b7604d20e9c38b071e139a0e7c3ad09cd070604982dd018a034c06b809b00e602ac86b85e906660cd4191833703820b0409141c1852e2e4a055c073054602aa0d1c54d0a65048e994824a815701cc19182dd01260ccc2f483872652115204dc1c105ba024c04d80ab03e20e1c15e822e81570b740e0809b0156048c039833306460aa41ef89808157024c2f4807306660cdc16e82a301561cbc0d181bd875a0e220d1c563075a12fc27340ab80e60a8c06980d7012617a405584bd151e0b7404d81c1062201ca055c0ab14550676951916c82470d6c1c3409b813606740e981cf08b606f435880730cf2070406b80ab06660c8c18181230a7e068c0eb89db0a22295a0ebc1d70b9e2adc0ee907b155e1c9439887bd1c3e28ea0ebc9bf06a22adc2888a02834705040a28c4504da3452091c9cf0a2228ca04dc1c105ba045c16e807306f20a3c6c7819d03a6073c22d80d7121e))) (q (q (ReplayFast.packedGroup 6 0x38c421891508b620741a3811b02a10a1e09d8015003e0a1c15b8e0b01c50a1e09d8015003e4d22104c823050e17c409d806311c2239c487836d115e0c64349838f071a11442078e05103a0a241a3829b01ae1fd416981af02a2046c40188e521fe161c42687af01d2082438d87271c050a6e18c813b002a007c40a80db059a0a6c38b872305e2200c0ddc36b03764ad2143c5f100c6239c1b688af0d260e2c1c6841312ca17ac83a90cb102a21343d78287059a0a6c1a482090e2e1b74075880306d619ca415c88b17512086475882b105219fc410485390a621a4350885690a71a5c34c8852922b0e3c1c68d8d054a3812487c3bd003e1c6409b48e791ce1a4c3438870921b17dc30b803d1d2523fe1c5838d08251ece1c7838b0f6523f61ef87d4904f22bc41386911042238e1ef881e90df238c03147ff871a10623fec5dd082511fe03183bd002a007c3ff847f0d261ff415b934890d71094425486390ce21ac33d886886770efc010833a90b30e3c43145838b0621bc42c867b10ad21be342869110e1160e436886f0cfe215227ec38f0b0613f2475c8eb10e21a3442b48eb8d321a0442c48e191c221b434f885691d30cf493c48e790de1a0443648e580c61a4c34090e310dd0cee193833b0499235636a88d491c71a4c3f148e18d261a6442a4359877e0084912838306b2093a46fc83308362012431c58109e9216e431850b10b5236e27f8503101121962fb86171d2520de4328830901720dc41c867b10751ebe3d7880a91ab0e3c1c58021002a421c462c5db09cd21962808836904721944318693104522fe40f88370d2620e2457c8af10d2219c3498824917322e4345869710e122e6435868110d122be45788290d1e209a457c69d0d2e21b2452c0630fc61a3c3f24899830a3f4244bc21d22491f161c687e30866109c3e28d890fb122562208f428f771eec98f456d8dd21bd43a5856c9127013c7ce488f8f761eaa19cc015012e0ce404a488b802a006c8ab41f583ea459a444c2251469107614784c1243e1dd202bc057083916561eb828104fe02c40c88edd0b8e1652443d015086d220e17b82632125122629283d3091104fe250813e910311e406c847c90f7037c91a80da903316a440c48458a4a0f4c2d28f8e81830a54060911a903312cc988449b887a126c880481189ea0f4c407c2191c12162a260c38f0981154e2a9932b07111fee16f89ff01c11fe68c892890ea91fde1eb827d016509ee13d8531049e0924179826e8f7b1ccc137470985ce1c223dcc1d104b6454a3d9c5db09c11ebe4088693101d1e9e75b801d23e10c9619290708f3f0e6c2f384670ef30fc4209434b86ba0d6c05840e781ce0d2c36e472988ee13aa383c4291349054683381510e0e1ca2167c779059d02ce7f180b2859f0b3c14d47799c021c5a10cc58b043216423b1c4c509f20e3c01144a989524a723b0c5a90ac11cde04392328e6300e41cf472f87720f8a392c40122011c2610682c08d8f12bc1f4926f081a0eba360c4cb24110e967548ded074a1e9a299cea90a663aaa327c4470c3211fa320c6410c9e1b4426e8409144216fa357c2a304b64482354cad915b61a4c53544b1896245d2352cdcd23363ac2338d135150118ee7128fb48c7317fc6dc462989f6381c10d80cc8c3b13bc95b828a8c3714ac131916c8bdf346c80d45df8ca6192c2d545d38efe4b1a2e8c04b0f460f1c27792f08b97346c2028e9d1f05172615982af034906de15782b3036e04940d04163868228940b1419d8ca60672196c043081a0cb22d1c64904c6168a2e2c4ef226a2bc22e1c35906b6397a2dfc269263516862f184128b2710f43178fbc83ab075413a8f348b1b0af415782348afb00bc329916d0abe0944934435f8a3a0d7a2bac15f089246f480b81a48adf3c142b1456b82b63eea178c61305e1122e106848b0469156e8f480b923f10be629a82f91d7514ce05e804102ee0a8c20380e28a530bdc12681d90985142625290fa89ef169c77944e9a62e0682271c5a5251512fe2029384893b46447c68f2489170abc14144898b4a164222ac3d708a9115e2648f6288ab11cc23784771d3d0ec60168f731f910e8e264837b8a3a1664714437984ae396a1afc59920750d460248dbc866f00bc0a2843f21350c7e31b90fa862301048f54299850e0d2c6ce829885bb0d9c79942c186ce47ca14cc5d7062a0a6215bc5dd235d03f601c82291c9d03de07e80f6852f398470a856285270ff4996424b81ba03841518178845b127c97341fb8a3a0f443b041db880235aa0ebc63714cd074e353855e838336548c741b9887a3d0209cc93110f6246a069c5ff082e0894505406f8b6e0ab430485c901a62dec15c84f9027200f40378b2b04d62e7427081c11c4501be0dc8b0d0b6e0ab430485c901a62dec15c84f9007a01bc7f4824b0fc601c628287e080df04e45c4802f00de2dbc15b82bb05220a545a78fd3009e2d7c0eb8a5b0dee04ec79d406f80e22e3c09c8b89007a17142db82b7055a172c15d806f0966018c3398e1d172e1074209841708022a845528683154501be03881b9161a034c5bd8037027200f42db82ad0b960aec1f492550c121074209895f00de391a038c1b9161a034c5bd8037007a16dc15685cb057612bc83e83e924aa10741e98b971c8e2e8c72b860900e2) (ReplayFast.packedGroup 6 0x2194156916480e3008403180150fa61f8434587e68043039c010801b00e61ae403840e7803601cc35a87e28043006c03986a70d72046c3ef401f8286333200dd2550036018c03986b30631006e00a801f0fa6006c3ed401f80e617643ed80150fa601cc350868d0fc224343f3401b8d3e1f8a00ac13700e603ac3eb85e3002a008400d801f11fe11c48b380e702a20abc1ac40e78042007c00a801b01ce01ca0a8c13700e603ac3eb85e300c60e0c15682e510ca1f8c34287e6826f0cec039411b871e086427a40eb80e60e3c0108015071a006c00f80eb00c6046c2fb8617026e459c0a887e100de1a6c2e685d90fc5054603986170bee0e3c1c6803d0b9a17643e2413780e6379408dc0eb00c601cc3f381370fc21a0c08d413781d604dc47e87da826f018c0398685023745ec3f140eb80e6008400a801b003e1af435b81f481cf1af435b831680e706b40738015003603ac03b807322d204dc08d86bf05de054462e88070a06213a0a8c0e7002a006c0758077023645743eb411b82361f8a09bc073035a1f7c1c785a709e9046e08d80e701d6008400f80150036459c03b9169084e1f6208dc0e7002a006c075807b07be01ca075cba90fa901ce039811b03be03ac16f86c881d701cc08d925501ce1aac1874073877e077c03983330ac60c8c00f83bd066a04dc19c80eb0fca05443e38d1518ca04f467140eb86fe06b2039c1df05b201cc1788e1701d501ce0ef82d907020afc03981fe861f1f243f085110fc5077e3f0830f03be1f8a187c0e70a221f22169c02f1fe907fe073801500360edc03b81fe83bf039c0ef82d305df176c00a801b05dd0b4e1db81ff97520f920efc0e7004200540ff83bf0abe077c1698d3883bf039c3e487cf03be1f72169c2d30fc908661df801500360edc00f82190ec6162a177c4e500ed0b561a3837505dd05463f0853f0f95039e0a8838b076e0f941d7838d02a2106416a820d076e0f94187807501ce08bc174920b0fc61414424842b0fe10b4e3ee853d0fc1039e1158151076e0f9403a8325071a49543f280e708320b54106830f1de612cc1df838b0042006c00f82d306921b242fb836906b6093414886231d9647e407f907116ca2a421adc1ef06b62184433850110b90d6e42d84ff0a0a217a1a4c015003e1fea169c38d0832008400a825b06921b2416982df04010d261df8ebb05e60a44882825b0036007c2fb83650592399c0cf80fe864b054492a87e501ce0b5410683b7061e12cc1df801b05c20d6c35883810b16474c056822f1d76441417c832506460a140d0430f871e13e216ac151076e0efc16a8591061e1f843ef84ff0fba0b4c28287e285ab1f9407382d50d621ab418c430f871e362a16ac7e501ce05443e982d50d56495216ac7cd0fc20d241df838f076e1f8c16a841b0b1d0b5616a83650fa20dcc3ee91c30a0a1f7a0a8c7e5043a0e3407385a9061e0f7c20c80e70d7e1f8c07386bf071e0e2c0a8882f084620b46f3883687c70acc1618234861f0c3c3ff83e313fe11cc3f6845b0fd511ce239845b085220fa239c847085e20f21f1c3e308e6211c219884c87c71fbc3fa84270fd90c3e1db830f07c511fe03083ae88e710ac214885488b7109421087ee87d70d8473143718b9a0be40b743198042005400d801f062d0bbe309834706120bba18bc7c522cd03ae07380eb10e10c3e03a8ba885a70efc1c7838b05a6176c0f7856309c10bc6259925485a70e3c1c588c485a314ac44142cd82e212c2095c27502550ade18b830e85370f1c9254299805e0e5a144c3d521310a1e1e98d6484130eb4398420787ea43f2073c62b01cd080e1318f448377044491741af8282443a0d6c7e501cf018c07381ad0042005400d801f0fc61a448b341ad8faa0f7c0d680630d1e1f820d6c0e7114a219a073cdd3035a039c415881e835b018c07388268357062c666411b81ce1f4a075c0eb00c6198408d88630b060f7c405411b8d0619f443640eb9ba6198407380631052208433e88e31049039e03180e70d021f92073c06306da039c45f80e700c623841b683df115d039e073882b1071039e031869910de039c07588eb10a6432c2d88605035503ae073811b10de03ac0d681af07be13f441d87ff219616c43068623235e1814402882d10621fa4417881710660b4410385d501d217cc1f58289068e080a0d7c1ad00c61a5c1c788b910ba1624430896711b506b603186970bb646bc0d688410fe61ffc43540e790de018c07381af12ce06ec45c83df107506ee0318697077e0edc871882b037638340d6858e837720d440288310b02140c41941af80c61a640d740e790de018c34c80e7035f23ac4298967035706ac42781ad835e23520d5c80710b2140c42840eb87160e342ee81ab08fe104a073c8fd10de018c34b838f071a22e440688010ffe0d2442585f301d606ec42e86d50bb620248d78e0505a208143f9881b035a0a2418480e706e106ee031869712ce202470582d1040a204c0ef8298835f15643d941ab87160e3423987fc82a30e3c46f411b80c61a4c1b68015003e04ec18c8287115e239c48781ab01b61fd47d680dd122a06bc40e83470236200c1b590730411046e1c5838d023605442288412835704ec031828711c2239c48786930376200c0d580d705361c6440e41ab83560c6409d8015003e)) (q (ReplayFast.packedGroup 6 0x7442adc0bb00450e5600083948a6710341a9853285e7111488d40ff84d2473a07bc2a300820744298825b1d761ee4891911f05e6436c16e8f030ab603b407b80fe8c2717fc56546058a621812306c42b120518161eb90e08be710fc91445f186c2355c78445ef82361d8a2eec3f50831175e29585d686eb00641ba45d784c6445a2eac251011d165626482988b1f111c15f458b867606922c4d24d0e79160e1fb8cd485ab0c2416a458183ea05ba2b7c14f0c65159601588888aa73a7415f42ed85da34622a8c1d10431151e73b8bfe8a7f09942958da726c914f635f8a8c8a1f10ec15f44f5899613d2280c4ed232513f6298910489eb10041c944c387ae0c5a258cf2118ad12a68de8c3685a31124168448588920b92239c52b04c6473a168c16505a1116e224831688af101c2078ea086df018c1b7816e883b095431b814d14d10fde21d908a87873c846ac43bf887a40c494a43bd946e05ba1dbc6371cc90e3e1fe8592871b0ff4968438b8a56098c17b8f3f09850e0e0a684a8870314ac6db437584fa09221b9c08720710d6e7af874c802b005420e4359802a15421a9c0150c9d0d2600a85ee868f00548d2433b802a3cc207ec01501f90b7600a82dc8673005486840f7802a03da114c015045103b600a80ec866b00542424333802a1dd2197c0151a790c9600a83f6862300541884323802a3e2206ac01501a90c6600a9112862f0054735430f802a391a182c0150c310bc600a908285df00547c942e5802a36ea0f9c01503e50afe00a83c2818700540614023802a008a13dc1451999093e13486410ac908fe267825305a507867a581e10e7e141c9854223a1420e4a110c4cd06f5087e8fc8f1c843711049a042198a5615ba0ffc027005631220fac14f1de1079e2da844e83bf054c8c241bd842238220d6c3c108ad060e7948f1482a3062c1e781451fa104ce0ba90510892005405d803b0266405c0d2823f1e61000e02783cb0e0a000c7e941318b9246e40d2412185b607c48ec411b802a085410d8022821b005476e93810ce502de496850f1269027e4f58e09145501c621e8f0e809b013404680711812096c1318c0f04c20a9c1288eb280e30234131804d181e096c5ff8261054e00b4128835f1822465c21d8071013e02dc2248c0d1a12031c09d918502f64cfa063cf91012102de130825b054e2ffc0168c1117da3f4c5fa8bed232e10ec3c28c0d00c602d60c5849f1e85027e130825b054e098c6078bff005a2c3c585825105da0cc417b832f17da3f4c5fa809f028a342420684af0901027e1e584cd005a087c111808301221bc437487910e26364c3a5871d0242047c85885210a3e002c05b80b50312141c0f186db0a96175c3c0407198222f8413e919707a614c4130825b04c62c440378fa504fe02c400b800f0032016c12790af00e209ec19782c901b604440d0404d843a0984131825b04a201346328c55099a046c615809f05ee031c8dd8209075a154c79383fd097a31b41388c63021a4d14633410d98ca465c2248c610262018c086859f2462164a098c3d30b4e42d42c586ab1455031e632811b1856013c1e580c718a9046e5978e7b270609f462f8efd18cd027e0268261186e096c62a83cb009e027c063cc5f1e961cfc3a590b70751027e104840d18c24d0c631407d827a06b2026c07d04b6098c10e811b04c20944063804d05ee4b7c05d908902ba04c421d817b02a2340464a90690dd21bb437a8743013e434c1388d0f18da46ec793820882a305446518cb1196600b40a5809123f61ba20a8d0270dee3ba483491551a6901360a891bb0412103426483fd01d6060c66a8ccd190e2d745b08223043e41a402786e906f61bd40264183830606b46518cb1005a10fc25390b2835b3d8498f4183992a34449a18d1282a3054401684cd030606b404886ed0e861ba437a90d3195e4c7c68741ad830604f43908d0e83071c8466e41519d6634ca075c0eb027a38c2075ce351999031e01a81691dfe1f0c087801700b201fc06d81bd075a0ccc16f81cd095e0f7c50d830480fb096c131821d04a234e4016807d018e3e5c6a940c784c6096c5cf806f04c246ec10483ad1e4e076413d8fde80fb098c12d821d023632d40278d39005a09446b38f491aa646ec01c8209075a3c9c0a88c6d05e60cbc075807d018e1302075cb9f00de005c07541519f6e32d208dc2511cf609d413e81510236132426784cd2376354a0a8cb7f1a7234ec9c181379dfa34ca08dce7b04e20f5402a931700de046c09b8b9f1ffd04de0f39186823701bc5d28ffe809b0f2c02690271b36060c38a40eba12e3c0a074c6e920d1039e21e903e811b089412d825104c2018415382631a72039c0758eb31a662df45bc82270442009c04686e90dda1bd43a586e30236328c14587a1204e366c3d680e906a61c5208dc11b051634ea08dc531232e09f43c2859481d7094412d826101ce12bc130806104b60a9c13182251a72298c0138251011a1bc437486ed0f221bd43a18dcb1a6601cc206817104c6096c69c825120ae414c240847b21b2335431583310ca2433c03190ed049e151c651827d1a75039e1128061054e009c8ce8d0080e7089469b4071849e0ca4124402184aa05ba00dc14b113100563ea801507be006a00ac02100c6005403987d30fc201c434e87e30bb2) (ReplayFast.packedGroup 6 0x174e6ea8c2b009e12bc0b5810f038a05ec4448dd51ce21d4463185d300c522262d48fa3077241f2443cdd518bd220e6ea8c2b095e3c2c0b5810f038a0d7401a8dd522821d343a08883165e087c0e88696910737546328dc118a915de2cb85a90aee198c031467184120eb48dd83ef0ce11e5e265879690e33fcc6ae486f84a2484a142c15d050904ce0998ce08f7f13d463b4437880210da1ffc3ff0f7d14ce0bb85328e571cac88a486d99aa04fc69b486b8a6244ba36bc4c90dad077e0c881df1ee2054c17e83b9236d06ee056800f037521a67318dff05ca0d8476a459184be398c6ff8f790b2207541b0831a90cf11cc17282f905e521960a18bec90c705bc35681491a29070e1b681c290c301046ff859105420c4242fc4cf19b10c2e1c2830a8df705f437d900690bb464420b888690b70b0c8fe4859881a492242bc40d214d21562f983bc8c4b17847534147829a051c666448b95fe018a17fc17b05fd07f60228dff09ba097c0e8848b03f90b2631282c88493170479541d983b20922429d1e10e71211e12c884690a30c143948df521e9213e39c843b219a4c947f0480984b22022368c6d109ba28e23d3c04706e50b2631382be850b0a8c3d39291202e447c14282c8909b18dc425c4d1205248ec3a383b3211d0bfe17f92609093032401148479c960ecc4044843881a4352420c03723f201da229c453205120fe0a187e6907b1bf441690268ef33eb43bc80dc90771ae48a24839942240b241bca111c16259c6e690ee906b17fc2668ae6906710ec18b42238c6e10fc11147fd88020ed21b9c637087e0dcc38e874d0eda1ff2111c4010996088a0abc157039120c626582d28d8300bc360482f90fa24742158425126a27fc488482d82f61242415c07f24fa3efa3f6c7ed1ef106b63239251035a0b4a414cf4d2281209e8de8ce2834b057c0d248259d0205ba411c02b1fad20860b78e8119b91abe00e86968b1707442c591bc82cb11240b288212379192e32586ae9043405c5d8905e8b171124020815f202e162a3d7c2c70f5d06966f590172402069240fc3c725ad207615d82b900be0c3a280c501091d206e3d98c40902f00c4409481588021dda409c40110233d3c3d2480d879e1f6601387d890173ff468f4809829e37140fa48078b6a4d8a402c1050dd5200e8328fb4900348643a68fb4815738240de80aa881f10f43904349881e101c1a447ff880a3a823fec5f32012118a3fbc0f31ef51fd608786408fe7198c24f867915ba19d470a90850d511fc6730866f0c420afa3d6c7ad02924dda3f7ce611c2a157a0e0c1c11cb50d961b28f2f1a31079e0f382be862b385418a430b94e20c2c3f7869f0d1a2bf23f7c30b14e229dc3428a728ac714ac12f85628fdb37fc36dc3eb1aad1a1e36d8687126a1a1449c46db9252249434189228d430f5c9b4469b87724d822a8c25f0aa118761e4861c81d7022407543f985220fe2190c3c10641093e525824e8bd34bec34d40158bd200522e2c5690b89092e020824a8c9b00f4326469d897a204234dd20f0fed0b3e18682ce81fb016407e41fb810a07ea091ce8f02451a5e19d81a68b6716cc2e086588d270ad4162823488b311641fd43f98c4e0fe42e644038db6241214ec767086907de34981f70d2e1a7449d41f791e61a3c47a41ed853a07b40fb84028d2b1a5435045279d9e4a0c293869f12791a2649a89390cf624da343c69b0d1224f2190c62706410c5618a86870d3a1a2c49e4687926a1a1c49c4693926e24d434988f08d431a6c3508a788d531aa43f68adf0d3a29ba3f6c6970d2a1a3c53647eb838a46340e647e986d604323f3c02f16e91b6e481867b120d1af69418b5a8c3347840bc431591e223cc34188f68613010430c40b78db602dc288850d125d024e46c809306120c5446b459183a2097c100436786d60d9c2c8430b94e237c456c868714d50ade1838a25056e291c1858a4c860f0db41838a248d631af4358880f21891f9620082228fc717fc03147e19a360b923d6c18502921eb23efc5ff11791f763e08ea68fb7451c82547d98092006a274c4e901591f5e018902e82ff1bbc6e18e750dd21d7c0a58185079e05fc56445cb8816172a3eac0350ab51f4e1f7895483c700b495d81e307fa3b123e8cff1239905fe7f8817e85db09c417647cf84a6328a3e6cd3504a7094c0b747cb80820a8c0b481091581087e0b5810f006e112405d80bf202e47c410f4735a38a1adc339880e88070cec16443ff88060ffc39a47c9899e0b4a3e3cf1d045308a411747c5860a38421bac37504fa1cf47d28d8d1d051ee6224832e8f6700dc08791c902a644f40c98b648f5f00d476047ad89463fe21bac5251f4a098c1ba4781a4ba409a0d5c18503551cc602787308eeb06440ef4763860a1f02398d25d1ed11c9e1e3841709324732391c3c723fd1c860a5937c89cf47142e3844f0b6a139a04fc22f013d1c5e05e80bb089d1c5630b86a70cb11c2633080e483cf0c140f386588e0b404c15f46f7844a34e2371c4990dbb105c50246db917622dc28588bc8dab17fc481913712691afe15682b9046a4a3a35bc2bd1c123862356c25902dd193e0a28bec8673072438481cc81670ce40594641854605a474d42fb85f61f048e8424f8da210442048f9b09ba093a319c13b2119188e82f816e8c33))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc63e821f08a206a404e80ab01020e440df421f817e06a404e80ab010206ac6b0809d00de356c5cf84af0f4a1d343a0810f02d6087c78587b7038a0d741fe9201034d06fe9a1881a817f020432584510a3a0f4404281bf0c8602fa325c09d035206ac0408643a2821d343a090d2837f10f492d8758817f20a43df40819bc206a404e81bf1aa606a404e80ab037e213404080bf18be302402480271aa205448af8cdc817f317c05f843d09321e3a05fc51d25e6351a040c1a9013a06fc2b4888f1a9e12bc04080bf0b564d2c03185690fe502fe0d4809d0c9602aa040c1a9013a06fc6a784af111e20dc0408fef23ae38f482b4081911e02740d481ab037e213441b8d4f035202740df80bb02a602ac02083af09661ab4224808123ae02fc7fe864303a2156c02f82b10c12255408086eb1811223e04e81a9037e3542426cde1035202740df8d53035202740df8d510352027405581bf106e1ecc94b8b8b043d20de8c5844119b91ff61e880850a3a18dc3fe438b80860e2a0efd30f03bd095612a884c902f00dc41b47f5878e400a3d7c2bb0f5d0c661e983188d372844471466787821a6a1bac5a506e916de2db891c8caf0f4c81941ed851e07b21c5d2f7071501c61e38070837f04dc2b4881711b206fa0f8c4af074a17ec33341bf808a15a40e8832500de247433381bf03e2009c8a08da90e9a087477491e9091635846ad843d0932223a245c6ad1cb507c66078c0d120a302a0dfc04503a20c941d691bb1d0a043c74a801700fe18243fa81f103de255406d8fbf096606fc29a8e610b56195c2454667895e39fc20683a50bea2c445cd8667004e1fe2490c3050ca924762d785b50b62104451748eba336373451645c58b3a1712076c0ed00bd205e09b8569102e236653d81fc902f18b440b8c6491171fd400b8e84902f013c04280e718c51b361e880850a3a236209bc0ab026e23ac366888b102e00b468788d79026344a445cd051a0e340c01788128d9b222c3668569237644d410483ef075a235a47ed1411f621d3420b8ee921d2351a445cd051a0e10f424c888b17e6223e1e8888e9117222c68348eb8156311240bd2b11a391b369708bf48a33462c68a422189de1462055c13701560882229c02d0a3a095c26884528443205c1109227044234d46ac84cf253e0a62110cd331a9e354436682211a65205e3168c6318aa205c62f478f901205ba2a6c3dd057d02ae09b854d0f1e02ac48e8921087a126447586cd89320f4420b9141087a1d343a88ee90efe43a4247816f0cc2198c03184b30b52192436648eb87a22ffc447c8eb11fa45042b9888e924330349708d36923b013c48a843d123a0f4404287a500e21d5428e86e706a2303a48ed18b1a71245648a8d36815715a41d691bb041200e415b80ab0bce20ac301891b9db2018a415c5a924bd1e3e69a878f25c2302a3c7c88b1ab1153662a854d25c22f4a2a6c569075a46ec89a820907de0adc48d84b323361e3c2a68559021e20aa48dc3e90b5237340878954856f08241f7803923760eb4571810f1d0a004403f8059045225847d782af05b6255433b80db253212cc0b48ecb0b5609bc15b4917a4ee1ba248ac35f1ac124461af8d5a921f05ec2488cf0905b126421e93431e8620b466b48358c5e20d4266917915d1243626c84111d4d241621e918a91ff13bc7d88a950856256247ec3d12282105c972478f8f1e167454b48f397b244e463e478f9f663202231c46320121182176d2c90f1d029e37a8d93014e0bb408f48eb87a20214812914091b345ac81448279dde1ed46b0817b0e62209a09bc13711b234049588d0e91b339fc5fa86afa5c2340209bc45103560f4425788eb026e236435748df864e1e9246cc027044a3954514817b237a4cea357cd3311e24504193c4491e221d3209bc8eb026e0c9c35788899812133c41482988d5f12bc0b58569006a043c78592b31112238c20c867512be0ff403188df10521eda193cbff095e05ac01a810f1e164acc44484af0ad2018c20c8675254e34da09bc8eb026e088611088d8826f2ffc47584af02d615a401a810f1e16071409b835d06fe16ac83e83b924ea0c9c7dc92df0d5e036a475d36f11d64b84478ccd50e6234da475ce7f26de236a473c0272091239623382e491c7382c8cd80de91c3095c37548dfa54e354246dcc0d0e622fb246cd2b11aa5235e7d98d12826f432409b4221809e095c11048d584b20242462cdd50c5904ce0d48cdd104604ca45fc17d19c122ee3dd8bec826f04dc69c48b9a5c222be7908c0c914b3c8469b47bb8f76450244cc0291edd222e1d68039041246ec05583ef1f65220e2d48ef28ebb0b7c4b08e8c856f3bd457f82b71a991b1e0c2817d187d18d65ed8bd719ce2f62316c1ab185613ce7908c62888711240d2441584aa134428e83d1010a013c6738dc114861d1c39f86350c5a1e4437a874b0e3a1e84858841509e63f3c3ae80a702fa110a2bbc7311a2512a68c887310eaa12a437e8f98835706ac68881ab1bc231820d5c5771baa30a48a087550dfa409c0bd91bd035631322bbcde1095e15dc0378c2b165e2f4c8a092e10eaa315437e83a51b36317c13892d51bfe31922e9c5ff082e247a2bbc16b018a39fc44388831baa05ac44485d30d8e30ac5e98063079213bc858875318c61e742bb83b30459) (q (ReplayFast.packedGroup 6 0x34dc39d80cf19a900260048c650a3a318c0a3c09d0c5a0f440b64009826600d405e8d5b00123562074cf071a69002600d851d07a2128439d8cdf001205240b7908b22be10ec69a936b01d1002639d8cdf01760614017908d1fa21bc437486ef0012011c389936b1cea156c21d81b103a2422c0808d350d5a13440f141338042020404e8bd3181e02f4605813302622fb2099d35b003504c68f2815f0b1605bc356826f0292221205ecff30035028e0c2920c811f010c8af825b23d212e417c86bf07c61a4c26b8eab0b0a1f0405e824a8037006c04791ab004215ac45d408f8036023c0518dd51a9d028e01080a31816015e8dd8209075a10246ef92c500fe015c0de896111fd028e044809d1189023e00d802107a2129c0478c091aa63bec28e815b02e633740aa816e811f028c04780fda25a46ec10483ad03de377c03f40a388a2023c77d91bb04120eb40ad81731bbe0364064816f00fe03f45718df5045e3ebc1578ecb0125023e253802107a2303c28e92cb17da3a1c3b68854803715a404e801b017e008400d808f0146302401a8d4f010204c404e80ce814700840998c0b1ece028a099ce7f0785028e01088b917fd023e279801b0ad2027405f83d1011e34cc016904b1aa21bbc73a86e90ebe052c25381850fa21dda047c08f237608241d683fd0eee028c10483fd0eee000c67040a389a615a489a8d3717360fbc1c588fc811f00842268bfe80370084040809d003618b4051808f1a9e162c098c7bb19b9023e010808f181e39fc6ad408f80de020404781311cfe46ec1048b9301d6132426b84db0f820be43564131804222ea047d15f0d5a05bc0a48917011d028e04e80a3181234cc6a78035005a033c7e98cdc819f47948de8fef0176057c17e81308147051c72089111a69006e00d8c650a3a0f440b68c628037008400d80a3019e04cc2db806f0a3a4d9c5f68b63237608242cc84d70812392c1b840a3894e006c0518d5322be1ab40b791550ada211a051c0210146303c10483fd0eee3582051c51d0b32457c725816e80370084051801b028f0eb4607835f17fd033e6a980cf19b904ce0018ce2819f14749b340a38146006e0278d33005a0f4400d8d508147010c1cf83fd0eee2452014c18102dd008606780290042020404e8133011206ac81a873f0e921bd4373804907a2028c1388dff1b7a3402099c0cf005215a404e80bf026d033e0108049236a1b843a08ee9020a208c5fc8029013a04cc316856b019d04ce375908d05321edc128814909920ff40b78e2f1ab100a6014802101020f44042809d1a2a14740998089066e06aa099c021010200a468a851d0092027409b8c4501da34442c58ccd20d6344a076c4510f2a495c075915f10c500a60108049236a1b843a08ee900560f44082904902fa05ec373882317f2020401480cf237a3562067c09d00422fe401583d1020a41240be83910266337a014c02b013a18b48468e5b027609444318d61242637042c181fa804302040148d0f019e00a4040802125c209ac6804021810200a468a80211a021474067809d077e06ac02483d1010a2704133816f199a051c1b940218052033c266809d077e06ac28e8049146e05bc010863705da1522067c029077e02046224029819e00a41df8c5e819f00a408283bf07a217cc6a784a703f23374740816f029a3f646a84029819e01842b4809d03fa033c01483bf0be60a4c08283d1262609b40b7814d1fb215ac6704029819e0efc0308569013a03b401481fd18a903b608283bf1ede318a067c0ed043e033c6ea8e7702b61eec66f40cf820a129c030808104ce05bc0a68fd91ac239dc2cc81d72712378c0678e68843f03b41df85f3043e0a4e9708d34843f0ef40a68fd91a6e0a4c6b040ed843e011408283d1077e02743169313094e01840408c6501da30da10fc3bf043d17ce04e853f88a223121dfc081077e14fc6878089013a04dc7b38089013a04dc01380811a2a0a2c6d4874d043a3ba48f4848a877f02042f98d0f0112027409b80610ad207f4044809d026e02041df8d148be7009c0828ed31ede35622a6cec3220d14fe01393551f89136e0478d91230d13560a482590c623912258cbb10ef111360169141250a412a1dfc02707a2021496e828b09de36a421d87550eb6087437e813b23d21ed48008cce86c3112c226911b20b10cde81a873f0dea1c7421d843f199a406482742938c6e053425380291f8a1b843b7841d0526119219aceab1dc50ac616382b5022d03b62cc81d727120744076855a843f027409b810500c212c444c88f283f3050437d41d790fa21d41ef8878838313442a140a79b26449c05341bf8996075a0b6c085077d05563cc85f281333d447924081810202742b48099017f0104295825f1cc637fc0e887ed06c21b6c26a84db0eba0a0c8f481f905860b141588217066a0ccc2ad80bd01960fe42a8854d217d026604081a9013a04dc0b6852b04ca369c6e780991e6a09340aa8def1d96471429f40ab9c661faa040cde1037e02040d4809d015602fc0e08d61093210043c48337029e338c8af8d48838302fc63241bf810206a404e80ab017e06fc0d583d11ac2062e6ad8c0f095e05ac0c588df19c5062e024802f031607047e888e7145209440a18101043a48746a441bf817e020410f81bf005e192e4098d60837f) (ReplayFast.packedGroup 6 0x5bc27e8c6108023154018881118c501f6004807d1aba353c040807d18161be46ac407d83f601f40518ecd1aa1028e89682511df604ec2538009237613240b9816f0102359c6b1863714d21dec0514081875a0f4c6cb81ad26b101f60fd84a700fa30240828d51079e3f640fc814d104101f6253807d181e02046b0407d80fa07f4082826702de05342538fd90dca2704670407d83fa012425388a500fa0ef20fececd181907ee00d8ecd18c507ce03192930b3e1b520f1cecd18fd06f62cf883483633e3c3b641819d9a2f62099c4a7001231fc5ee8081830a4b3a03ec4cd1b7a1074370401b8266006c0178fd3003601f40c0806f001206c40408eb30d5a04c45b180f6810301bc5d28ce50892020475941b19e0e22920c0c02f1fa603a40c08ff319be3acc27e86ac83033c1c7f98d3481d30024438407d80363f0c00d807d07a603a418b844919c2208c5f6413187a6116a074c01b005e03a47f98c0b009204148da86e102621bac3a0813b10de218a074c0e917f210047108bfe80fb006c0048c111046358a00dc181037a06c4037801b171601f499980f70d59006e0de801b19b906f600d81b1037a39fc00183c2837b08241fe8e7f19be1ddc67041b1803606c409e813111b506c65f6932319c106b62d384b483573b4c5f84181803600246aa81471cfe08241fe83ad013a46b40048cf70eee33ea0a3c0091e4233ec612813d0263009c761808a819f465c21d88091a8d01b60048ed31849006e04e801b019e01b4098858b1a9d04c603684a722be05bc404843d1aa101b68dd83ad1cfe16dc1e184d7099201bc05d84a7029606040b7905f02ba0bec27285f912e201b40f940cf8262006c01a809d028e06ac0678d4e835734cc253814b071213340c0816f02ba22420a3c3d3006a01bc05d91bb041239fc2088409028e34d45c990691d3a1ba46ac82bf0dea47847ea80470981051e1048411237613241d680350176129c0a5818102de057484b81830452182425e89708263006c00481311aaa01bc8dd8e7f0992135c5d28d5d05f6129c0a580288263006c00481311a7e41a437486f5028e4a346ba41479a7e129c0a58389099a22440c0815d1add04c600491bb041239fc26483fd1a76357412b84a70296060439083f702dd006e044809d0036051c6048ed30262353a0a3c8af0112041437586ad065a023a00dc1ab003630249998804803702740aa81471a6a006c605414787a601bc253814b1da62ffc12b9069099a4c7431780630b4e051c1f241ab8012355460881b103560cb40d641b1801230446aa809d02aa06b67698d5c835706ac004809d020a1bac12c858b1ae106ae00484a702963b4c60c82590302455426486ef145a370c1c641659e42307a0aac043019d051e0a584a707a61ba43778dc3028e3a9c264818102fe1bd405d8d471f1e409c0ae83c126d9051e1fe841108120e6c22f843b057e3a742fc82b5058a17d4119857082833c846124137a36a3bac87940bd87521d443b484388103094414286ac80430de477583508037041447040098012027400d81ab011204dc2b480bf0102002404e801b0356008405e8d150c86343a05ecbf51cfe344200dc009004202045fa8035003602f46d28d14817b0024040801b00422fd477d815b199a10fc0b9816f02760f44042851d0ffa343c1d687a72589006e0408009188a027409b802117ea15a405f8d150036333421f8081001202742b480bf0a31006e0e8915f0faa1ab40b7804724b2343c1d191ba80130024990801a814f403c757401b8012006c04e8165014e18b405e81470012006c1c880810ad202742958263017e0504329817708e647046e6819f238a018c3378a31027a33840c286630bfe27320a3c035072202ec0ae909702ba02ec037826323ca0bdc84585d7153a2e4c24682c10ef102f604e80a70c5a05940048569017a02fc00d800902de052401a808102820554129814700c616a425681ac828f052484686ef1cea1eb445f8eac8283337c39d8d58817b02740048569017e0274053862d02ca006c01a8081013a033c3e688931ab1029e0048569013a02fc00d8401094e00241e88147036202f461b814102fa10fc8ed876d04c6029a0d8c01b0802129c00481b1035e30da0a3c01b028e06f462a80310036204c63141bd803642ac0a586ef1b860fdc75741478012006c20084a707a205bc0a681b1028e318c0c291a9201602920a3c4a700360f446318185087a051c8d48573203906c60b7814d21563d4c37784c91b8611941c1862b00c616a43994165801200842b4809d17a6059405f8bfe82cb008400d8391111100260048dd5003600240b28021181e3bec6ad816d835e056c67141658012022404e81650a7e04ec00d80211df63034605843d08020534366816f22962ffa0b2c089013a14fc00d816508020f0a0b2c08507a2147401081651df6056c0b9816f1cfa006c436825517222e3420a4165981a410c6054009801204ce7908d608013027400484510c5a006c28e8133006a02041e8808502da04ec09e814902de05940aa84d104ae41a471086f10dd20ff43c8871d0a9210ec8ea4165810202740b28f2119c105b604e800908a218b400d851d026602041e88085211a1ba43a5871d087605b41fe81a50f4a00bc7e98ce082db006c004809d08a21e243164155813a))) (q (q (ReplayFast.packedGroup 6 0x67c00181af095a05ce08e88a702e61fbc45641738d0619f44549179115503a607481fd013d000e005801501c602740cf800302e616a42ac912b001206bc0c2c11d0956228a0b9c003002a038c00481af013a067c0b9817f075e00941f08105078a270c82484a1005635da0bfc0091df605d40bec1e1114505ce00184c9001600540718009014607f404f81730aba191c32982971b9a0c2c08e4173801211e423e83fd02763d4c6aa40038012038c00a81af013a067c00183af1139000e00591ab0012038c00a81af013a067c44e8009002a038c24b81af013a067c00583d9000612b46e6811d06b2047a08ec1bf1909000e051811d0006027a0b2c3d3062d04ce1a4848081c7002c990800b238e002c0998043121a027400a819f01c614941e985a5217a05940b984b5057e20742e387570cd21aac3e085cd1152227c1fa842311410596005813307a616942928ea9095a203c35b83188267038c00583af1b31038e005801501c61d940bf826b238e0f4c29282bf0b4a171c27384b503a61d5a071c13300160f4c2d28525002a08cc07191bb041210244078669089e0c5a071c00b026600540b28179046614942d283d3006a4c3485e82bf0b8e1d5c334866b089e1c5c1f891f701c605f478183330abd0596099800b02ca0eb410f8286830316942928dad067e157a0b6c3d30b4a14940a0873504d241ba08ec11d02da3fcc0c04165801604cc119801500160f4c2d285250c9247042af826902c904ce00583d30a4a04cc00583d30b4a3bca099c133057d06067908cec823f047c455868f115105fe29283d3057e3bec23591c682fb0f4c2d285250b8e1d5c35391c682e705f40c286c7035633ca0b2c4e7057d050640786b720d904ce22383d30b4a1494052855f08d2471a052c80f0ce6199c15e8e08802b002c2b5801480db00246ae8ecd1ac500960048140802b0094052801502663c84004806c826700240998c7a802b0054005809d1ece055209ac00917ba1be463f40a5814a00540058025001229ec8dd820909a6136407480bb0796013c7908bc1177e35f46a087c1029600b417f8fd081d300240f18c7a814b002c00a8f6720090056012801501d2002405281351aea35dc4068c1c826b002409a8bf9104635f209ac009184a205461040e9a37a05ec0048025002a002c0528485078a03a46bb86f9183903a6004802f1e424a1c61240a580122f74639882318fd027e004809e802b00540128009014602940fd8d74814b0094074409f9e4235f200ac09d0892005418180bb02be46f401a90170b922ec42c58f94802b1124005809d013e0eec05d815f1fde46f401a9017034a15d42e48bb1080e0b1c07c80db002a4dfc19491ce813f1124172800a804b00942b5800a804b04d4005852507a60afc21d816502e6053404f80a5004a14941e985a5217a3b4c58c87051f1e36b437485d4804b002c29283d3057e10ec0b28173026a053404f80a5094e169485e8bd9166e1c142af862b1f1e1b7c3b68d9f08ca009479140a580163f64052818082e7059409a800b0a4a0f4c15f84490876169485e809f20422edc63b8c1f0e0a009c6d682510a990596005852507a60afc21d813502ca3b340a68173204635420b9c00b1d9a05341e985a50a4a31c40d88eae814b0614253877702fe0294825870b00023fc48994165801614941e982bf089204d47908c771ae6052484688450dd102961e785a50dea1d7c052849304e2198432b4135801615ac005852507a60afc22485a5217a027409a8043013e2074382855f02ca351c324823282cb10ec810413582ca002c29283d3057e112409a82071a8e471c25a932704a2095492b817284ab2f645fc8c70840f04d40b2800b0a4a0f4c15f8449040e471c10fc5a30969081e1e782070eee1f6460a420797aa2fe46354135801614941e982bf0892169404e8035026a3b340b2c00b0a4a0f4c15f844908761694103809f02ca087c01391991f89027e2d28a7b075a095415682b9069a027a103c00b0a4a0f4c15f84490526081c60f8d4718ee35cc1428232840f002c29283d3057e112414985a5013a061414883e5238e12d4993864904d243143cf8d090462226c4588367040e2ec4459842510e50a4e005852507a60afc22485a5013a00d47908135826a351a148cc17104635b2142d3270c92094436b90c484ab14941e985a5217a1c148dd4233896a471a10fd02118ed07f67f981fb80123b346bb406d80da35f20fcc3ad10e9078625084a71af906fe67f8d870e7635ea0d7c17d030a33ea0d6c401109505ce7698c1a81ef14c475d829101ed04d60ae82f7026a46120b6cf2119e504d60ae80bb0a62422c1b384b0823f228c1ef88a681e7106407992b2823b3c8461f40bd8bca037a00dc3d3026a0202005c00b1baa002c00d800918ce0f4c63184a1030a116c44a8c36814700247908c7e80fb105c05e400b8036002403e800b1aba319c8a781af19c9002e03e801b014605b40b98c0b1df644b409d914f229a337c0be8e7d02de356c265825107a634d46e083170e7e10ec6c9811f023a002c6d9830d03c249c20b9c8231ab105b600d807d014606b40b9816d1df505ce2538efb027605cc0df816e835b01f45fc801b0146303c5fc84a7035e2fb40ad854706262092051cc6118ca129c20081af186e13d43a28dc325a2) (ReplayFast.packedGroup 6 0x943d240c784120fbc1d68f64817b23ac7718a9b09be248204fc09f18c502d61d68e98813f318400a83d3000612bc040800300de2cbc0318065093e086c61b4065a0ae01b429685ca804b02f43a84015802a354c012801500ca354404f8c090092009c0108d331a9e10f424c81510ff2202466e81010c45027e6a883af24a6000c257809f00c6127c77b4065802a031c0728d5107a6126404080650f4a1d343b78e89027602d42ff869b226e456a072c0031ae61e943988755107a33aa063c003095e1e140b5810f006a03cc34d81c502f61e046bc85ff10fe247a05ec77f0e12123a05ac003021e126403285ff0b3e18bc05e80b515b102f600188171b9a06f441640b595f6196c182865502d2439405e4065893210f40019343121e3d0a012c01518e2000c3d287510efe0094637849926861fd461d817b00ca31c46378499082e124439c83af089629fa032cc71004a31bc24c84170f4a1d443bf83cb087a123c33087f502f6027499a808500e2146c9a18c3b07a6000c39c844b01ca10641ef88fa804b31c400184af004a1e1463a40258f4a1d443b48003093e18e41fe9057043630ea00ac015004a00ac030800300ca02d46b083cb08a2209c0c58d3880cb000c78380651a6e23c491091911a6a1d34257932e80cb01943a48dca80cb00ac02486f30dce396c245806503a2094444b40818f0a000a012c01518c648842548c60802b00540128c0f010200540128f0717fd0136026826e813f05ac34d4081802a009431a8bd0804b009469c8f4b0e7e1d2c3d28d60804b00941c480810006132c14c806f0e7e1d2c3d28b9b1ab234dc20080e91ad60514087803519c244f494c80bb03260a7c3e3408180061e14001802f09960f4c14c87490de6018c39f874b0e8e1b6483e803d0b2e12bc2ff851309da1e943818b9b1a6e095c04886c1027618ac0994025804a31647a5873f0e961e9463e402598aa339c6314015802a0204001802f07a630344098c0b02621e1418b8bed013e018a00ac081002a009401780b58c96356a00ac081004a000c00a87b30d5a38ac20086ad005e05bc6ac8cdf0286031a012c003006e0744012408181022f6c0e88037000602d463c87b318824d0c63e40b58006009604e8024810302045e9409f887602d2040c003013a074401b8025002a1ecc0408c77187e351c4e2822281031e943a6874109ea3182012c10f095e05ac0988f0b038a170c34b4015821e01040b487cb0546190498680df10f6005c2de85e310820ddc8f7934c8007000c0048d17010214941e985a5217a027c0128381214a1c1400a402581d6020429283d30b4a42f404f80250006471c0728f8f0dd21b7c7e4811d1cb601bc68082510da1047662184dd049e243438a855e81db098c29440e381da465a040c0031a2a000c012808101c603ac04e809f232e03b468882311a02089468084cd232e0f4c6f4914d02de214431b8a19100e03de57192cb089d03b6298803f103a097474881d11d7a39dc13b862702520c841958e6904020f8c34984d709be3aac02f83f907e20fd422c40e38006345400180eb01da00846808003010203ac024809f232e10ec0128d110796023c245816f0dd21bbc0a7863701c503b60018c4481d702040018bf481030094040809f8006027c68740e38e96370c231409f81c6169404f838104ca41bc31584c9225a0f4c18b843b004a000c688840107261d146e1845d092e0ebc143409f81c603b41e980250006344420080eb013a0f4c18b85310b4a42f4001825f03a2158c46e8361043218ac66685a3013d03b607b840101c60f4c0128003013a03b4075c5a50a62311468087b70e8a1d246e186f321d205bc1318dad05de080c07540ed84be237407640f78006009468840ed8a62169485e80f70aa9038e1e980ed062e038c2988003023a2fd42b28d00823b097475e8e770252099c19040ed81c600940018d1117ea31140768e551a0103b600180ed1889038e1e9800301c63bec8858317027639f421d86ff004a000c08e84010fca0e4c3a28dc308be125c2528e371a5e34a46a6411d804a000c6928d0519ce348a071c003004a3444622802f01c503a63568d5f02dd038e00188d6813f10fc001809f028a038c5fb8d21004e1422071d239005e10045fe849b17f5027e6248bcf18a610040ff849b189900960048003004a345a036c449057d00960988015800615dc666400381c601b46ea801501c6000c0a3800301c604d2001c003002a038c1d68009013a067c074400b8a56143a001c0e30016000c8d580a31f7605d40128bf9013d028e0048d548007000c005801501c600240d7809d033e028c0fe809f023e0614005801501c602740cf800300120ee40be80a303fa027c0b984c9023e0f040d2857d1cde04743f8830a823f00240d78497095a11ac234811d0d36047c44e417d801206bc6778d77204e1e0c14d4173801206bc0179037072d03a60d7889c8007002c00a80e3001206bc04e819f000603a40b9817f02fa09b401d817508fa191c8bc83af070a0dbc0798a5e82e7002c0b985a91baa12d20b9c381001503a6005801501c600240d7809d033e03a40b981858b5206120b9c00901c6002c00a809d033e000c07481af014607f404f8173034b3d8c1dd83e681d3002c07483dd05c903a607180e90012038c0058015013a)) (q (ReplayFast.packedGroup 6 0x2f9a135c00316a109a60018cb484cf000c658426580062f8212fc00316a509760018c8884b7000c64542558006324211bc003190d08ce0018c8e844f000c651422380062f9210fc00317c5086e0018b088433000c652421780062d2a103c003194108160018c948407000c64c41ff80062f320fec003185507ee0018cc483f3000c65b41f3800633220f8c003193d079e0018cba83c7000c64b41e18006326a0ecc0031985074e0018cc0838f000c65741c3800632ca0dfc003193906f60018cbe8363000c66341af800632aa0d5c003194d06960018be88327000c65e418d800632a20c5c003169906260018b06830f000c5ab418580062d1a0c0c00316b105fe0018b4882fb137c2a941759212247c218887682e7483c97d8e970bd1054e00b800f01b505460418091078e105c24c843d0dd21bbc3af91951b861fd4247851f0a423c94744846106ae0ffc83b400b9816000c0a98d11196205446ad8f1302f60f546ac800b0e01054e0018cb102a2356c2b4922d1cf6491478983d51032018c8718d5910161b4a0a8c00319622e4c9c18d4f1cf609c408e4147882e4b943d1413587be2a1a099c4a1082e3ff455e83df158904a611c8022815702ac0e241218a56097c6fd8e6303a217c208fc51d0b321872081c5a90a56098c8b740c18b5214ac6ff8e6304be158c1f587610c9218f476580410182040a06ec0dd01be02e4939411d8f2e15e208dcea103b21732081cdff03a20fac0118217050504060218ea7103a404a078c51d0b321742075d135046e27aa074d0610d95033e17c8334818f1d443bf91cc817f053c18f40b58882207a051c2a300860be425c91e904b6137c26b86bf0d2617343e092ee813b1374020886100b61642042c25717fd01c625e886a809305146b54021829609ea00ad0b9144d00266e58c64800701240048015000634ec1a880710dbd000e00a8009182200840518003075a0824087882b07de4a4c0fc860d11f501c63a580f08093008400a809d017d008606780150012008464180b5184e009c0248bc517922f1c0518ba1000602146c191910ff21cc43a687550202041c0818cfd00864dbc3b786e70dfa4a643d48d7f1eba463c7bf85eb07fa126421e8071040a05ec0c6885308ba184415584b70a45008607580b5018e009c00a8003001200846b180e901e21fe405d874d02023ba4320848a8043005400480211a75031e00a8009182102d6051801500120eb410483ef018e00540048d63023a00240018015014646ec1d6820907fa0fbc08d8c670d5a179c15b8e95021e182403f801112aa048424b8e9b027602d421e90f6823b000c0518015075a222c15b411b9cfe028e05180cf9bc2000a051c0eb002a002405180cf1aa9028e07580a30012005400184af1ac603c419380e881e3005400487a51ac503ae00a800918cd033e01780150012033a074c01500121cc467240cf816a204c6b140c791f6105c6c140b5802a00246ae40a3802a028a040c5c10c2e1d5a00ac015238e02d404080150006027402fcd990966169429283d31f06199c257814100be06042d9875709f20af4836405f8a4a16941e984af09663e0c0a08dad0cce13141d68305018e3ce4776839d0e2e0cf42ad811b01b603c402f40c789660f4c2d2852502823a9a05ac015238e005400184b30b4a14942af83d30169020604080150006471c2d28525096639ba05bc23b0e321222040c015238e00541e985a50a4a000c25784b30102054c0b480b703ce157a05bc003002a12cc1e985a50a4a1cd400a80030102054c2d281690aa1020600a85a50a4a000c063855f1b5a12cc25783d30102098c9af87c501bd02060018015021e020406380150b4a08c405b4081802a000c04080c7896602f61e985a50a4a02d640786b70219020612f8dac802b000c6f0801480cb1c0c3ee404f916a22f42168427086622c44598df910e500962da927a802b00946b0804f004a0054001806501024dbc013800323221fe43a6875502023ba43b786e70dfa0d447bf918f00de356c69c827102f6126482f884f1cb60c7404540818e62338a032c02518c9013e01280150006013c61183ad0f0a4dec6c2404f804a00540638c0e804b009400a804f000600245cc8b95079601946068027004234dc0408d59016a33840a293150eb625747f586e909e2061c0c482270dea1c6c13987aa816b008469b80811ab201145cd800300de054c05d919703a213f47c08fe1064a1ab46a380cf09d61bac0a786370e0d0206001806f03e101961e983ad016a1e140328d5900c617fc31780bc80cb00e41d680b52656060c0878e8500fe016411782bf05b64a642e3404f804a00540278065093210f4404816f004e07cc24c843d000612cc1bf80030ff244440b481c680cb000c03284af0102018c949809f8bfe127c49240658042009c69a873123221fe466f874d02023ba482f848a809f000c03783cf0f0a018c24f809f009e2c4420b859f0bfe1e8403e821b0e9a1d4c3a8810117da1dbc3b5877f00ca302c3178e890fea1a8c09d817b038501961e984af00c9027e0018785075a08248ac83ef013d03962c987710ece18e204fc7e31f5500966318015013e00940278499079e000c03185ff0f4a086c03e874d186e010c080876f02a602ec1c780dc804b027c24c843d07a6169c1e78531082e) (ReplayFast.packedGroup 6 0x30440168c0f02de018c28e859b09a9031e05b809d00e2303405980c7214e2fb2063cbf50882021c01680bd17a6303c0b78c11031204f428e83cd1f16235205bc12f013b0f54059817706a6027405b84af23464904829847b007a031c2fd85f7241e2c7458d92a7163d031e2228651219e23a487381110212046a05bc0b3013a479403880bd17ea2fb411180b717b22f7c25180c682373b6c13683310235031e05e8bd9078e302420b829b1f0a1dec28e874117ba370406340b780e230245fa91e517da088c09e92b91f823c1c26484b91805027625690d680e3088c04e8071037602dc5fa41bb81663a9c2648071013a086c0dd808307aa00b425791a302d637b486a812f0b2e00f41a9843b0c563bd42f0883b0a961aec08881090f160724180826d24362c72136c445219e3b6c75f4071816600b47538177014609b425791a3248201c42dd8fa084db027410d8bf517da04f40bb80a3046202cc0218e411d4e04ac704826d095a0f7c352897c84db05dc1ea83e710b211ec17e85de80e33a9c1ea84af234643649208ded01d219447d0827d219e01c204ec3d508923a8c1ea844901662c440378ea7017646f485d809d1ffa0fea0ddc083050e30346088bed088220020b0c77503be0bdc58940b382c20ff401680bd181a09945888bd300de303c60883d50a3a0f3413682a3053a06ec6048453051a2ffc09d814b029e01045fa80bb02de064417a87cb016506ee13283d500de02f45e98b11053204ec0a5814f17ea02ec021816f0512064417a805b016706ec059429d981a0f340168c0f0a3a02f45e9864f053302f45e9808320863032146c43d079a1474041802f1e3646241da86f30e7e02442a0839884db0ff40168c0f02c2304428e8c0d081a302405e8bd304ca0f540378b110f6e1cfc91b8bed08ae01b20b0c3fd04360a340b0840d17ea0a1c136428d851a09920b0c21b050e0ff40b0428d981a2c4403786a1056637dc3c2919b0ba6018a143c02d181e094412b924304c909b6606840f1815088e0168c0e826b04d4952421f8b3e184a10dc0bd17a507fe146809082c338ac604409d860a36fa04cc4ad0c8e0c2a02fc3d5057d00b60168bf5181a0264605805f18122c2c58780bd05f62f4a04cc02d17ea017c8df8264805b09941ea852b017a2f4c60684a1005a302c036909f17d900b605e8bd3005a302413283d50a560afc21d91ca805b099429583d5005a302c0368160805b02f45e98b1100de099404e8bff005a303429583d5029607fc3828f6d013107fe05e8bd3029630346098bec82c301bc58892ed016d02f605e81611bc22fd20b0cc0d03fe304428e8dd50546086c6e78251007e025410f8bed02c205bc2cc8e48843f37540ff82a3181a30441e6851d1d0e1db48868246843737540ff8c110a3a3024605914d007605bc04b863704a2290c73e8bfe83ff14e413241af844a34020d2cff3040906260178027181105c6112811f1a7505664f38a1905aa277a090c4eb0c4a1972080c499213903fe295886905ca0be417980fe81db15a407682991e96132409081ae81db1cfc3a58fb50361031e8f38bd0817b4c8460740b7981a2fb409f816e80bf303414380b700be0ee41e9826d017a088c257815923ae415c7d18e1507de105c95281a4817b02dc02f841702e20f4c13683b9078a0a1c39c817b018e3ed202fc0b70436062414392e9078210ec2249013044602f42d2855f0c56017c24c810107de0ff420b845d157e2aec3b8850b053902f605b828725d209b40ff844904460f0410d8189121a04041fe8fa9029e03b410f40b790320a1c05b865f05dd02de2d2832f017a416405b8774850f0994143831f050e0994177c81905460f541908c10850f09941ea8819234616943f88287163e2c7424f82ee850f09941ea91a30b4a18a401e84af050e0c8c1e08447088a40447588013098e3b9486a432387aa193423c428788161014143870306450c7e18f832e8643018c24c82fe85df198c2cb82ee85ff198c17f431f8b8e0a5e2d2881904fe0a5a18ec2810d4209fc1be81690f620c7425981cc863b0df41ea81690f620a7c0e680df02a6259405790e506890c661ea8e98862712b4074931086173f3412890dd24a21bb41e087430b2a157a0ffd32103fd0bfe1e6841709de3ed43a987510f3a1dfc2478495076605ec820857a85fb09f47d280b10032016c54590af03410bee0028f1885df24a448383df12710b6e1ea87f082db4c9c0b68dac82e312640b842cd81064b720b8c3d5038503a60b884af0b56177c166837f088e0b6c07481c885db35541168c0885b705c471c81cd1422457486c4147878e051a16bc5250d610ade1b4810c856b1d9c3be42aba0c219dc1b480b08547002c610429789f2199a0e0c2370fae089a0adcc13046d015e02b8265227239f411340a7887e4b7202bc05700c237540058efb027637840ad81c7040a147411b83c9010e10fc053407d878e01f2029c419083e16d4159860880a3169482d40079bae0702002c417078e100424c843d0e7e1d143a5875f0ed2370c3d183a70fea123c21a843708ba0014003805100a60d5c30785cf05ae46541f6870f097616b2149c2051eaa070a148c6ad211608da143c5e7097d0a1621d84c28007000c3e7428380062d0a13dc003168909de0018b5484e7000c649426d8006)))) (q (q (q (ReplayFast.packedGroup 6 0x18ac6d781e6813f006c04583d300221494001819300fe06f428780810eda0f1c20b932103fa094404f87510efe1fd4247817b0cc21224407855f0c5608ec2308bad0276461412d409f87a60044292807f037a143c04086e9264207f40ee87a281030f1c20b874b0ebe1404391400384ce004499081fd22c2004c1e985250102027c128800320de36b43248140810300448e3932103fa4584009890d07a6149485e824f09ba157c0408659096602f204fc011264207f41d882268117006c0e382670086004429b80b3075a08240e1841707de19c454185070a0a27a483f8a8480ff12640de401b8036071a014c0c309f5006e00885a500520eb400d4029802216a494980430b4a0e8489a80110b4a07e400885a91235006e02b82668023006c01480111cfe004c013807f03f20304102801b002212bc6f6843b0036004473f807f03f209a401482cd002501fe134801b00223aa42648e7f002600a403781c323221d343c6807f095e210c315825f074a067c2a587850b3e018a03fc01102620814014801b002239fc00980272646367c3708ee9011604f411940118022099a014c0110052099a01dc1f104aa0a6c0fd40299baa07f200dc01104ce071c00d80291baa07f40b0803b0409011e2578f0b02d6043c0e2835d018a00d486a91d724ea38cc0d383b90f5e0b1c05c80f90692491c7d7403b895e3c2c0b5810f038a0d746ea81fd04d2070c86984170e7e1d2c7cf87a303f2011c09887850f86069c05587cb1f5d00a60e3801b040a09a46f081fd0026372c3a486f3038600a40318eb30916094489d819e805305ac25786790d36027a00dc011038e006c0fe826704d23f0c11b844902620a4494081f8803700446ea8266802300a40fe8e7d005207f48a780111bc2071c0e08204802300a40fe803b1bc202dc88580fd075a060c8a78cb9002201fc11482af0492006c6ab40b7805207f46f08205005207f451b8013020a129c02b8269005207f40b780b70dc201a411280e3044d02de1e9876f10660eda014c029016e071a05fc169021e00d405d849125320bd484b818f06363c7205bc26b03160bec0e140a3831a085c0bf82fa805309a401480b70026009c10281c3087a126405f816f02d2033c051819e819f00a405b801300ae081401381c3087a126405f816f031609ac2b4911102a205ec0a29151046d02de05b820907fa03940e140b780c608241d680430052081408784b300fe00441f787fb12a900a60148ff3029606a413481c7044e41a43778dc3016e08241fe82928053129c7f9814b0112114413481c70052004c02b808f004e0f4c18b816f087602fa014c25f00de0eb410491bb081213240678028833f095c11340a1833e08dc10281c30142018a0c3c277030e17320c2c187264606120cdc6871c2a19d40fb4189821a2bfa0b0c161040a01662578059057a0b0c0b5810f0f86071410587d5034d05860b080590faa082c3e1820482e705cc3ca416182c2099c0b9c14504660a0c13d82fa82c3016415e82b9058a0b0c7e08795099e07840d5810f1081056e09e814904b9055e0ad81c2818700d4108821500b201dc0ab81fd01863bea0abc1570412016410887c3040608543ea825b027a304c0de41578422085402c803501aa01da029cdd32336014c8bc90851cb2240450b81570d321a3457c4157942e2b543408ad681db4c840fe80ed03e504061dc847907364d72073c02701830a2c79b8d9e80af015c0e140bd9fda081202bc1f9087a02cc28e805703fa004c041881e8167004c0fc8269038610f405985a9045a018a059c1f904d2070c059810304c614ac1b285610d3a2bd403140b38026015c0fe802703f202f405992db043102ce02b81fd029e004c0fc805703fa02f401380030166024205ec0bd04d2097c06040bd80c6004c0e181f9087a08b205bcfed002502ce7fd86e8810b0b2475f4057a64207e402b82688027004c1324071a62e0bc4066402d8322055a009c0bd17a601c411180e718120404042816118021344169807102c20a8c13e8531016e02cc09d802d17d60bdc009402d80e205841518b17162a039c05b802d0639058605b81610446040404280e71812062404886ef1b8605cc8d48c0282e7088c07381db1811004e05d8f870f364a8400991f7033605ca08dc27d1f4a0bf4058801900b6422c8224101816e12e426491e70376039c7e08c0881cf088c08080e704e2046a047c08f02d2028a0ddc07103760a8a0b0c30302960584327411b982218ec60640e780e204041518223010603340238c0d01ce3042084c5f50bb618241568ea082030f54059827d232e3e9413f82fd001e00643c28eb11c1221aa063c43d020102de038802d016e302c0638c090436046c0848d49029e00b4611835b1f6904260b7811b181602cc75384c90b324464000837a818f02f45e98071016e302c041811b005e031c08480910377052c327814f02c305845fa41098dd2462460640c7805e046c0388c0b005a308c6a4814f03fd02de0978c10813b09f473983d504fe02c40c88d8d0a5e0c02038c02d00e2302404e80b7018e197c10d811b0212306461388651061046e01686ad181d04260388c09013a031c32f821b005a04246a4886505a613243e48c05018e0c64059872c82134a0410d40c7816e027403880bd17ea031c5e984ad0312) (ReplayFast.packedGroup 6 0x19e4009806505920c1429a805f088e18846ef80d9018a03540828d2b0dc6349206ac10501aa34b424e8d2681ab147405184ef023e0d544f089d7059e287a032c00307aa0f9c01e804d0c520192062c0d512a2250c186894081833a9c1f791bb0026023400183031d4e01341ea83e70c521c0c8dd8085046216ac33c803d018203143e083050a6a017c31080e501aa457498c92eb0d95039600191bb046201341ea83e70b5619e445a800307aa0f9c8dd8013020a041c2148433141a277450582d51c72279206ac9531292251c4a184870e561852062c0031d4e01341ea83e70c521c0c01e82c90f8103060018ea7009a0f541f385ab06260dfc01680c104820b24776805e8183000c02683d507ce16ac1bf9129000601341ea83e70b560dfc753862901ae05a40018703007a0f543b18342817f10bc21489f681530bac160407180060f540384085800602a45168045009a0f541f38629007a3a940e887030542000c06580850046016c76d40a980060f5405480bf0032013451683e70c5200f438180858812104404287c08153000c8dd83e30b1a013c18d80bf2102005c0268045145a08d490883d507ce18a401e80a9047a39f438181cb00be030423784110c3103068dd804f0b1a0f8c06240bf800646ec027823505c20f8c2c6831b145a01141ea83e7007a02b406681d10402008c11e80c900be0ce409684e8809f000c02e820d0199013600191bb017e0354988827f007a013411886931bc608d451681cb05c206440e684550142106c302404d800604bc72680032056000c06a83d5017e1e1406780031016471c02680c100050136027804d118d038e630816f029a311200fc945003e252206ac003017e0f5471b8ea9000603448e38ea70822248494980630d7a046c1c240d180061fa415b80b08183466c06040cf8a72000a05fc5310006017c05f83d509660bf2062c2311bc60c6c74d40bf817e030e1ef8f7c817f000c05f80c1a4563ac2050c0030a5a028205fc0bf096a000c23384c2817f000c1ea8281021a1cf205ecec9000501e60018a450072015433291bb04120b1403c8da303d2035205bc46b036a257a059c41709062af2055d20f0005028e2cc8e2c8143171c02f409f85663f9a04cc6770c3e163a045c6a90d2a022c34c869114e5022e34a8a750d3e2bea040c40b0ffd01fe040807f129a14344b4408192da253c281896a80ff13fc283894a80fb198c20b813480b3012c03e40579b56000a029c00300b606640564047a622000a01dc4dd046100a61ef8029226e108448940298846109c485401f8842251a00dcc5b2262321200ad0c9002900461ba800380060e44008932103fa00a492b879504a2053c00d801300ae48840b68d468037004499081fd003e06a4001802902e6495c00d839102c2472494b87b30b7a028c05f82528053006c133401f8036000c008932103fa0694133401b8036007c1f484ad00223664014800303f203b4277859d01d62a4a00fc047095e006c0018391075e014c221805900fe007c01d808b005200442ff808108ea41bc2b385c503f1020601a80f3111901fe00881770339016600d800300a6004499081fd00b205dc32992a30af901661288047095e000c1c883af00a6110c1ec849700224c840fe802f003e02443748059003e055a02cc74b003606fc6668fb508821c440fc851b0101007e008932103fa056c00f81e280a7011c1ec88e50021011e001801b007600a400891c7033603b201dc011264202640fe40298036000c1c88011264207f401483af013220e2014c01b00220fa41f284ad077639ba00dc003002216942d480ed0036014c27781f88037000c00885a90b4a006c1ee80ed07be1fc4201854f068d006e00d8047007600442d48839005100ee20f85dd07de220488e402980b200ec00885a90b4a00a400d810b0aea07e43f880a08077000c00885a90b4a00a40768047264207f44af83fd0f6e1cfc3a4874b0ebe1bcc03f8449007617fc43f8f9e80ff004499081fd0c6611f202cc047003600442d483b907b611f423c915901a21f4a023c029002216a4329838522f2169470a80030a4e03b2014c01b006a00442d4816b021e016478580470ca602ac3f582d92531006e00885a503f2000c1c883af0026004499081fd0e5e3c443a6828a80070044001801b007a071c4868e7f1d5239042068f670026134c7d083df108611e405b8d1a8037000c008801b00fe074c01484af02d606f47da87510ed241f41dc8f0d1f460ff431c81d88053000c00d807f0406000c00d807f03a613bc008932103fa06f420b932309423fdc009825b005246f42428ffd15020f64960407f802239fc7b38013013e12bc2568155252602dc03f808b070a0c54059407f80fe4bb400840b780224c840c281fc8167022c1c281f6813f3904008809f02020f9a04fc0111d52134c73f81f9002601fc486863f0c8e194c949809f0876111468d8187045a060204fc8571bda066c045401b800600441e98525217a006c4868ea909a601fc3f0408b836209cc103813f1a9901fe2068e7f00860a5414782bb055a481486f811680370f4c001801b20fa080c25081bc80370f4c00880030a4a01b412d81bd00224c840fe84171fee41f410140038036022c001819300fe004499081fd0a4a0f4c0de850f01021db404f906f02da)) (q (ReplayFast.packedGroup 6 0x39ec00140b1a152000a057ce67000502b67898002814f02bc001405d80ba000a049c3d70005020613a800280fb09f4001407984f2000a02ac0550005019e058800280cb02b4001404d819a000a01fc195000500ee0cb8002805b0f54001401b807e3784001803f002a0f5402690a90966034400d827f0125006e001801b007e013485484b30b5636aa00dc00307aa00fc02690a90966034400a8dab1b9a00e4009802d0a6e137401d8d990aae0194405801313e227d44f989e90cf610ac00d404d807e00e4009802d002a0134632807d09a6000c14b832e80cb0a9c26e8c64809b000c00a8039002600b403282a709be14dc01f83d5009a373406880630b3e019c25783df12421a22033c003009a00546e683d510160e6c0149310809b000c01f84b32622165c0018015007e1e1489a84b30072004c01683d510160e6c26490b718ce02040264065800600fc1ea880b002a0e6c01c8013005a019c0278e3b1bc642dc0ba403f8072004c0168c451cfa000c03c8539000600fc00a839b0072004c0d7823107aa01e4990805b003e0f7c57182ab002a4c8457188070006373c1309321002a0f546ea8eb5024212d422782bf021208f43648ed10161007e4b185db09ca007c05f806513f1016e4058002807f00e4009802d00b600fc622405b800600e4009802d002a0e7c053801900ba016c7048df7016608c40f78de31c76373c76488ff18a102ce0598e7d00f102ce00180a7002a0174704839f0bce42a41ea83e50072004c01681af0346017c23380c1189627b42778c510b4a169c0598c4f18a618bc4f940c1800642a400a85e707aa0f940d1805f08ce0fc499080f6814f000c00a839f0bce42a41ea83e5015a05ec05381a300be10ec23380c1264237a479381270b8d03060018039002642a424b802d22223132053c39f002a029c03c40b38d7211c449040a79b9e37a40f5884880f300e4009802d188900e60018055075a00e403c807a805300a448c8909085a247a033c8b3116210842128423116a21cc45e84b3142100b6016806700060f5400a827f1c120302033c003005a005413f8e0907aa029c2d380631a26127c03340a7800600b400a827f1c120f541f384971a26019e001804b050a051c330808c805b000c0138061002a13241ea802d1a2e0214277804b05161d4c3aa86d90dce029c28b80670a2a10c42cb859907ca34541cd803b13f5029e001828b0ea61e743a6878d16e6132410e81af008a137c26e8d15230e15e412886ad04e2048c746812b01620d8c0f6402d805a01f600180a7002a13241ea8085101601f4259881921520f9c6b0839b0b2e464420b808189de1d4c55e8a9f0db210b4780407d810a029c03080151b9a018c0598d610bfe167495f84dd00fa0202059c0630006127c1ea82fe814f000c030801507aa359c6b184dd0076206469d880b1b9a034c031402d800600b46b18537002a0f544058417014e12cc6e680630b56087a053c0031ac646443a6876f1dd214dc01383d507ce16ac0538d5d09324b3c0bd80b3087a1602059c16914c1029e001853701d2197c0b78ce502862352016c0030a6e009c0418015099214740168319095e468c074839b0b2e1ab42a287930de6024409d847b08764b72016c00307aa202c0428083002a132406184b307ce165c0168d59245a047c0598800805b000c28e8027010644640b7837f005a28fc0538ce08187018c06182a90a85030e0788d5881831e14068808c81273824046d143000501fe3578d1680cb1094502404da3220a2c63f40439db6000a00ac065002a3b8c1ef804d010a01145168043237615c40278de30ae228b41f78139105e13fc665404385be27fc75240158006019406284b3018646ec118804d010a0f542b882df0d861ad4753895b05660abc00a914d2596373c0b781a1016208ec049401580060f5403280c50966030c8dd8231009a02142b882df00863a9c8ae895b055e0354165807f0822102435a86c30bea12b433c806f0026005405680190e06030475087c100be0b248f0824d02f202340828d011a2a13340ac4015836e027c0ae87330f7a00540b140d58006054c06d92150159031606191bb0462013404292930ae1030e0618064818314ac39986b51cdd0216001924509f601740664065800603048dd80650d2601341ea83e70c52165c0098ba514c60212060c0032376019434983d507ce013402280c10cf23de42d540c1800628b48dd80650d2617d42fd804d07aa0f9c314801300c62e942d484ef173e14740518271019a3f7406b8138810b17ec04084ef041d01960428065000646ec02683d507ce16a403e823100c6165c009880b0bfe02046b1849f0db90206110828a80fb000c031801307aa089469d87f1101601f40394065800601341ea83e70c5246ec04282311d4e0fbc0328dcf010203046b38d61082e13bc50440c180060f548dd804d07ce00f431480851d4e0fbc0328dcf01021c0c11880130182017c21d80c5099a281c4e88257216d031662a82cd1a75030629a87c08103004c15380830dee08940b88d3b09de4b74059807280cb000c75383fd07aa0f9c042803d237603041378de9027601940628003010211bc02f40c5802601cc24e8d0880cb0304042826f1bc2000c1ea83e7009a18a475380c1010a09bc6f4813b07de0ff48dd82310b56) (ReplayFast.packedGroup 6 0x1cfc3af872680f3000c052807d00cf002c6ae403b80f200ec033405d894a1c92026c05d01020132049c037012502662c380988127024c04340b3811a021e043802a815f01540468070815b0acc07a80ef067600ac0f282288153017c00d857f0b55029e0168484814b00b402a80a68147015401a8129014d018603082348073018411840138072004a015c02b0025024e08a8012811f042c009408d8226004a043c22b002501d603a8012810b043c00940338066004a01ac035002500de01b801280ab015400940838772029203fc679031100a61ef802880f71b1416b407788de02da039c49f024101ae049875680d3132c42f40118176004202cc5f50151012e01688828073015403d402b80aa01da013c07922e5007e00a8bb48013038c0b7814f02923442001c0031cfa000c030800107220ebc0588057001202141189321071214f42d54011802e02e40844009819e000e0048003000231849108c62801300440018dd500c200b4000802700b2002439f874b18c603441e3801f0755009e0008391005a0184945859700063754597806f18ce009c97180ff18a900460018dd5005a13dc4418026800700e402580111ab22e6c0018ce1028a00ac6b08d591736000c670814500020e4403784010e6e1f9c6b1811b0d5900ae5cd800319c210fc000802b01ee37cc0314011809601ac01c8b930006337c220806901ee018c11680111ab901ae910800080d3012c000922123224b4c6ad404b8072011608b800100c2498a01cc001009600e40228137000200ac78f8ce0808b00e4022802d090a000401580691e3e35849668d3680d3057c000802b1e3e367c6b086e11dd21d0486e886f091500e60258001008a00b4034811902be02ec24280391a2a4644783874d0eaa34043a086e71cf101a65b98045005a01bc0358d1700d203fc03f40699a2a1474034406b80d200b428d811f00bd01a60418ccd016a344a02cc02d00020e44271404580b2011468840599fda00049108d12808b00040158ff31e3e356201ccd1301ca3382013c00118ce4b54632401f89da0232000c015005a00046a7801f09ee018c0138d0f0bfe011400981050071011607e801e8073009c687802d0002353c00f84f700c612ac02c8d50803f00046a78887004e343c6aa801f01ce004a00fc01f1aa602cc138863b1aa1009e00f8d530002353c07580e51aa2165c66e80270f0a355428e84ef0072004c05982710e3d00e66a880011a9e039466e8441010e007c96e8d52804f00046a78027022e03f41d740278002353c07585ab003f35440008d4f005a220c02d806301a2007c68784af238e009a00fcd510002353c00f8886804f105c9528d54803f00046a7802d082e1284441806302423fdc6aa810719b90006000875f0e96354424c91910fea004c0bd80ac80031db40168b8b00de00e462f80011aa2126400f8d0f01ee000c0318cdd0ade411c0b783fd004e004c034800f008901a60378b8b0eda00e462f8d51003e343c00080f700c615bc0b784990006337482383fd004e05a421e8069002e47dc08682ec80d301bc5c5876d0072317c6a8801f1a1e000407b80630ade05bc24c800319ba411c1fe8027002600b4022c06502f64b3a013c169005a0154060810f006a035c02780dc803f1db401c8c5f1aa210f400086e9209a052c00991a1015a18ac0bd8c130e0233746aa80270b4a41ba000cd511aa600e462f80830eda1ba400f8d0f209a052c00991a1015a05ec0dc8417078e00046d8853b0121007e6a9843d093207d40b78b8b00de000c0b48cdd2306018c1bf84b3003d00e63b693211aa6091c6a8910d1bc2343a013c0b300aa08e43ea401fa4ca07240e6803b02221ec4021805d0099006e295805e802b007c0678045005a016c01c80130096007c6e7825126420054264801b004e358200dc01b0072004c0828015226a007c6f4813b1b9e3b9c2508059082e217460985fd07fa33940e78b8109de2c8a022d2cb003d009e1bd8d62803f007c00d8039002600540168c63020a128442e83fd004e44d463384ef2262315402284dd073e319428e8599014604cc1388066804f007c631801b0072004c02587a30ea21dfc14d8c370eaa1b9c250810510ba0ff402c8b2f00de00540168fc900d231542888fe103ae1fdc0be401f803e006c01c8013004e0054039808f09ba3f6c035408f80263fb46844073803e006c01c8013015e023c9918072815f006c01c801326462e6a047c01509ba00e4009806f003600b429980e701b2009c6b38fdb0915007e00d80390026009c3ed8039003e006c00993231ab101ae00980270112412c6ad808f0915007e00d803900260054016806b0dc23ba400f84dd015d007e2068039002a08c4095801f095a37343ef8062815f103403781a9002602bc29982b123b902be013816f0916441c1288da9015e359a095c02d00b5000e0ef800282470b6c001412185fe000a08fc2fd0005017e02f800282370c7400141178632000a04ec09d000504363508002821313a400141078f72000a080c589000503f67d3800281f3479c00140f79032000a079c1d5000503c61a5800281db0a2400140eba346000a074d3510005039632f800281b304bc00140d7a62e000a069c311000503367d28002818b3d6400140c39d2e000a060cb03000502fe77080028167))) (q (q (ReplayFast.packedGroup 6 0xa7c43d815d0211004e01c8015000e040c1c480a500fa0134016805500ca035c01a806f00d608bc304802b00264914160834f001e00542de800706da00a43674039800e01bc00a8041020612e401c8055014a02cc06985af24cd00e68f484b922be01340038103229a003c00a802d004206a4030933d05ce004412540378b52011a013c6450bd9001e00380628043003c01c80270006008462280332211008600780371a2a344400084011c4234043ca915f004100de0078b6d16e234440009321188a00c617d8d12804f003c0008d11004e4c846898c4500121dca013cd1502de00c4622825916e6000c0134031801e05bc6888d150c6e000c00080331cfa025c04a8d0104a204ec0d64027811202940378015003e09bc1c486ff1195007e01a80550166034a00cc055005a01940528033012e025411e8127057d001e00f8251003200b433c87f10006003c003803b005a19e401384b50079009e03c803f05c60142012c00300a9001e037801f04a2013400381d1004a376c0168003165e0154052803700ca02cc16e4007803e0944895800f003e094400c862b000200946338c5518c200c4200802718ca001c8144027803610ec02e4025803e094400c8001008a003c00a8679004a009c01d800f0cf2000c0218401094a12d448540458002007c1288019003610ec017862b00060174021c00f00cd00ee0078038803f003c00f803980720002013c00f0b41007e0078043003e19e401384b5008a000c0078679096a00ec01ec03d0d7901160078e13008d009e0218027003d00f601a803c804f009c0078679096a00540168527008a17643038e0b1c360cfc19882b301be054c08483f3082500ee0168055014a035c01d4045808a23dc47a867f11dd0116022893f0d3224a2022c6810d1a249a021c679005a00fc03c82e30006014201ec60b05d60ba4015403b801e00b433c84b50fe245dc33985870b62180c045401f804e007c4694027805a19e4068401f8cc2009c00f88cd07be230a00fc67d0d061a2c00f4019817a006406640279192234c342868d0cfe007e46788c122f62342007c003006a009c02a802d01d612bc052806501ae3ff404c803d0086011400781cd0d9601dc054400f801e005401380430056013c05282710076354c02a802d01ae0c3c7d782e1018a01245d9863b003d0116021802700aa00b40328ffd095e00f44af80a501d611b423b883b0151010e0428026807b009c02a802d00ca12bc0758093007a45740da8480807b009c07584af1c7237f2013c0a5005a009c02a802d01ae019408492b5013e0b1c07a80a500de015401a80d3045200aa013c06d048a3fba00bc0110045003e00a804b004e11fc016805b11f616a4058803d0a56006c036846708d623e402182b30212005c00791f68087182c2118902807b0114013c027008612bc02580a50b52005401685a5007a165c040807f013601cc2398085006a017c264802b10ce0874401801e80e735340398d6e813701fc01680a50102009c02184af0096005401e8bb31a8e219c02f407f805a02940408027095e0c0c434805f810a00d40b5802b1f5e0732013c09b04c603cc239802705a214ac02a804b007a00b402f80650212111c222809f256a0b1c88d807e81370154053802d009a019406b8869013e020e95a807f845e014601a802a8097186c041807f009606a41c2809d0c160144031408380fe06a41598057002a00b405f80a7021101fe04d80a1008d0146016807f15fe048c336852502ca020c02840a181d612b41c2802d013a14ac737806d00fe2bfc1b581010245026e02384ad01d60054016809d08a235346909321013612146668143047e158c685409d808e11a400d409b98a612b462540938d6645e203cc0f1070d01ae037802d01ae03ec032403f81e2452201dc015007212bc075803b00aa00b4032803f008601ac042803502d64acc0e68e390056013c7d7806f01ae0b8406285bb0b5e138407290bf07fa03340e884b90b56008c065820104a201e48068b6b107e2cfa03cc4cb07261d1c3c88dc7174901ae0198e5c808700b401d805501ae029401c84af238e010c07b811712ce01d4027821d02ce03ac04c859700de05ac0e68faf266e074407f85bf0bbe132403c806b10062f2a03ccb39178200bc3c3406b893e026a021c03b006a0214015403b808a00e601c800300aa03b401680f701a201ac033803901ee000c02a802d00ca059c03184a5002a00d4042802b009e006c21d803b005e427409d87790e2e16e42d880e910f500ee0318401005a0154032817b18c61c9c15a863880733784021806f005a00e463c8003167a31f459d8b3f00aa035c01a80850056013c062800501263d2c62c40398086356c01c8003008600bc01d814500d3031c6b0403b80aa03b401d80688073010c00a930700f202741c480390dee22da04ec043005a015403280ed02f64de467c407980864c1c001803b805a00ec026806f00aa024c0768b6b018901ae29285a5014201aa024ce7d01f20272021c003008602d46f08c628087010c001805501da01e420080b719c2012469b40b7805a000c02a806502f64de403c4043805a000c02a8065007e05ec052807900de024c05b804326f22e6a05bc003012639f4016805500ca00fc052806f165e010a05ac079005a0154032817b09ea) (ReplayFast.packedGroup 4 0x3c0214009800e0114000800d006e125c0a590ab0e1a0022007c165082e003c015400d8002001c07b801d000e011c00680f716e200c2023c00701ee4c84622404582f60052020c271005900e60128038802b009400a402d80060292011c02d0045007e037801e807f00b4029400f805a01ea005c00f001500f60168108807300b406b4009801206ca015c00911d900a60078d58804f003c63d4021801e357200ec00f1a21006e0078bbc802f003c63b4015805a0192009c01518e5002601081a9005a000c02a803500ca00248a78097015a0422004c0210352001c0098003004e0024016803500aa007400d8016803b003c0008b93173e2cbc12c92588037007400180350026004402880290036036a014c00f000600740088051014a084c01081a9000e004c0138009005a015403280d7006a01bc00a8179024a014c061831b010e038413789650e520c1a011c01d01aa006e7d68f2c802300d404780ae8013003c016805500ca00d4052806f002a16a402b8011264217bc01180090426006c97c877900ea01644be402782de004e001802d00aa019401a80a50072001c037801506da040c0268389002616bc32282a5068a00a400e80c905ba18040134029806a015401180a304860d02009c00f002a00b402a8035004206a400982b3011a)) (q (ReplayFast.packedGroup 3 0x1f402182571a6e0a3469d400f80060094007800b019a0082007c007000a00bc04886ef1b8610048d492bb1a6e13446b0400d807e002601d80150072000c004809f10b6020a004c00d005a01f40048001174a010408e400d800a2e7c004c02d0006007a003c009000e318a004c02d000600540128033012e08e46f08019067600f2003c045005a001c00487270efa1d3c03e8fb50025002600380450e4e1dec3be87410e9e4b0c78b4007804a000c00580cd004d00160038003006e4c840958009000a002c00b800f004d00160229321001200340008b2d1652318c2008005072a06e2004c003000e04ac01b80090052) (ReplayFast.packedGroup 2 0x940048309000e011401d800502760004001814b001a4de45bb4003800a04ec001800b001a02ac00d400d801200340128003007600e401a855b017600440388051212a008a002c001000e00b40018005005e003c03e8043080201a40168003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26327 : (runProg 6 (evenMask 217) (s26327,get4 s26327 0) p26327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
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
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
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
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h35 h36 h38 h44 h52 h72 h74 h85 h88 h99 h102 h104 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s26327 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4240,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,Z5388,Z934,Z934⟩,⟨(R u44 Z2128 44),Z6800,(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z3091⟩,⟨⟨(R Z193 u72 72),(R (R Z4751 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1194,(R Z5763 u36 36),Z1194,Z1194⟩,⟨(R Z2381 u102 102),(R Z7030 u111 111),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3268⟩,⟨⟨Z565,(R (R (R Z4863 u8 8) u36 36) u72 72),Z565,Z565⟩,⟨Z1496,Z5872,Z1496,Z1496⟩,⟨(R u52 Z2649 52),(R (R Z7399 u24 24) u88 88),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3443⟩,⟨⟨Z729,Z5085,Z729,Z729⟩,⟨(R Z1653 u88 88),Z6377,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2837,Z7841,Z2837,Z2837⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4528,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z999 52),Z5412,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u44 Z2224 44),Z6872,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z322 u8 8),(R (R Z4776 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u74 Z1347 74),Z5792,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 Z2442 44),Z7081,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3284⟩,⟨⟨Z643,(R (R Z4882 u8 8) u72 72),Z643,Z643⟩,⟨Z1523,Z6038,Z1523,Z1523⟩,⟨(R u37 Z2708 37),Z7452,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3579⟩,⟨⟨(R Z773 u111 111),Z5162,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R Z1761 u102 102),(R (R Z6485 u24 24) u88 88),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R Z2883 u24 24) u40 40),Z3830⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4608,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 Z1077 85),Z5591,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z2291 37),Z6929,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3193⟩,⟨⟨(R u65 Z450 65),(R (R Z4802 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1389 91),Z5820,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2523 121),Z7135,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3308⟩,⟨⟨Z675,Z4939,Z675,Z675⟩,⟨Z1548,Z6096,Z1548,Z1548⟩,⟨Z2771,(R Z7559 u111 111),Z2771,Z2771⟩,Z3633⟩,⟨⟨Z822,Z5221,Z822,Z822⟩,⟨(R u101 Z1901 101),(R Z6684 u111 111),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2939 121),Z3886⟩⟩,⟨⟨⟨Z141,Z4696,Z141,Z141⟩,⟨(R u85 Z1129 85),(R Z5710 u36 36),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2353 u38 38),(R (R Z6976 u24 24) u88 88),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3211⟩,⟨⟨(R u74 Z509 74),(R (R Z4842 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1425 91),Z5851,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2588 u116 116),(R (R (R Z7338 u24 24) u88 88) u111 111),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3352⟩,⟨⟨Z705,Z5026,Z705,Z705⟩,⟨(R u91 Z1590 91),(R (R Z6247 u24 24) u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2802 u102 102),(R (R (R Z7679 u24 24) u88 88) u111 111),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3670⟩,⟨⟨Z906,Z5358,Z906,Z906⟩,⟨(R u104 (R Z2058 u102 102) 104),(R (R Z6736 u24 24) u88 88),(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,(R u121 Z2977 121),(R (R Z4036 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4300,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z954 27),Z5392,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u74 Z2152 74),(R (R Z6819 u24 24) u88 88),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨Z247,(R (R (R Z4758 u8 8) u36 36) u72 72),Z247,Z247⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5769 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2389,Z7057,Z2389,Z2389⟩,Z3272⟩,⟨⟨(R u74 Z592 74),(R (R Z4868 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1504,Z5960,Z1504,Z1504⟩,⟨(R u52 Z2656 52),Z7408,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3458⟩,⟨⟨Z738,Z5099,Z738,Z738⟩,⟨(R Z1658 u88 88),(R (R Z6454 u24 24) u88 88),(R Z1658 u88 88),(R Z1658 u88 88)⟩,Z2850,Z3806⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4548,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1018,Z5441,Z1018,Z1018⟩,⟨(R u44 Z2230 44),Z6886,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3155⟩,⟨⟨Z343,(R (R Z4781 u8 8) u72 72),Z343,Z343⟩,⟨Z1355,Z5799,Z1355,Z1355⟩,⟨Z2451,(R Z7090 u111 111),Z2451,Z2451⟩,Z3294⟩,⟨⟨Z654,(R (R Z4888 u8 8) u72 72),Z654,Z654⟩,⟨Z1531,(R (R Z6053 u24 24) u88 88),Z1531,Z1531⟩,⟨(R u101 Z2734 101),Z7478,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3595⟩,⟨⟨Z777,Z5172,Z777,Z777⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R Z6490 u24 24) u88 88),(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,(R u104 Z2899 104),Z3841⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4632,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5636,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z2311 101),Z6936,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3199⟩,⟨⟨(R u74 Z492 74),(R (R Z4806 u8 8) u72 72),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1393 91),Z5831,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2541,Z7172,Z2541,Z2541⟩,Z3312⟩,⟨⟨Z685,Z4945,Z685,Z685⟩,⟨(R u27 Z1558 27),Z6113,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2778 u38 38),(R (R Z7640 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3641⟩,⟨⟨(R Z827 u72 72),Z5282,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 (R u35 Z1970 35) 37),Z6704,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,(R u121 Z2943 121),(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4716,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1139,Z5733,Z1139,Z1139⟩,⟨Z2358,(R (R Z6981 u24 24) u88 88),Z2358,Z2358⟩,Z3239⟩,⟨⟨(R u27 Z522 27),(R (R Z4847 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1429 91),Z5858,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2592,Z7347,Z2592,Z2592⟩,Z3372⟩,⟨⟨(R u74 Z709 74),Z5042,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1597 91),(R Z6276 u111 111),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2806,(R (R Z7686 u24 24) u88 88),Z2806,Z2806⟩,Z3729⟩,⟨⟨Z913,(R Z5374 u36 36),Z913,Z913⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z6747,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,(R u121 Z2981 121),(R Z4084 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4416,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z971 91),Z5400,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u74 Z2163 74),(R (R Z6827 u24 24) u88 88),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u57 Z3110 57)⟩,⟨⟨(R Z272 u38 38),(R (R Z4762 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5776 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2404,Z7066,Z2404,Z2404⟩,Z3276⟩,⟨⟨(R u74 Z603 74),(R (R Z4872 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1510,(R (R Z5984 u24 24) u88 88),Z1510,Z1510⟩,⟨(R u52 Z2665 52),(R (R Z7428 u24 24) u88 88),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3491⟩,⟨⟨Z752,Z5134,Z752,Z752⟩,⟨Z1712,(R (R Z6471 u24 24) u88 88),Z1712,Z1712⟩,Z2856,Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4568 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z5465 u36 36),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u44 Z2239 44),Z6895,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3173⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R (R Z4790 u8 8) u72 72),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u91 Z1380 91),Z5809,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2477,(R (R Z7112 u24 24) u88 88),Z2477,Z2477⟩,Z3300⟩,⟨⟨(R Z665 u69 69),(R (R Z4895 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1535,Z6060,Z1535,Z1535⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7501 u24 24) u88 88),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3602⟩,⟨⟨(R Z799 u8 8),Z5183,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 Z1880 37),(R Z6513 u111 111),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2931 121),Z3868⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z4656,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1095,(R Z5670 u36 36),Z1095,Z1095⟩,⟨Z2329,Z6944,Z2329,Z2329⟩,Z3203⟩,⟨⟨(R u74 Z498 74),(R (R Z4811 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1399 27),Z5840,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2560,Z7301,Z2560,Z2560⟩,Z3316⟩,⟨⟨(R Z694 u10 10),Z4950,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1566 27),(R (R Z6123 u24 24) u88 88),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2784,(R (R (R Z7647 u24 24) u88 88) u111 111),Z2784,Z2784⟩,Z3647⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5321,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u37 Z1974 37),Z6717,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2949 57),(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,Z4732,Z177,Z177⟩,⟨Z1148,Z5737,Z1148,Z1148⟩,⟨Z2367,(R Z6996 u111 111),Z2367,Z2367⟩,Z3259⟩,⟨⟨(R u91 Z546 91),(R (R Z4855 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1470,Z5863,Z1470,Z1470⟩,⟨(R u52 (R u35 Z2604 35) 52),Z7361,(R u52 (R u35 Z2604 35) 52),(R u52 (R u35 Z2604 35) 52)⟩,Z3378⟩,⟨⟨Z713,Z5066,Z713,Z713⟩,⟨(R Z1627 u24 24),(R (R Z6303 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2817,Z7721,Z2817,Z2817⟩,Z3745⟩,⟨⟨Z924,(R Z5379 u36 36),Z924,Z924⟩,⟨(R u121 Z2096 121),(R Z6774 u111 111),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 (R u27 Z3014 27) 57),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4480,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z980 91),Z5406,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),Z6837,(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4767 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1329,(R Z5784 u36 36),Z1329,Z1329⟩,⟨(R u44 Z2436 44),Z7072,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3280⟩,⟨⟨Z618,(R (R Z4876 u8 8) u72 72),Z618,Z618⟩,⟨Z1516,(R Z6010 u111 111),Z1516,Z1516⟩,⟨(R u52 (R Z2672 u36 36) 52),(R (R Z7433 u24 24) u88 88),(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3572⟩,⟨⟨Z761,(R Z5153 u36 36),Z761,Z761⟩,⟨(R (R Z1737 u33 33) u38 38),(R (R (R Z6475 u24 24) u88 88) u111 111),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R u52 Z2860 52),Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4584 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1069 85),Z5493,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6921,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3180⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4794 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1384 91),Z5816,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2490 57),(R (R Z7117 u24 24) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3304⟩,⟨⟨(R Z670 u69 69),(R (R Z4900 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1540,(R Z6084 u111 111),Z1540,Z1540⟩,⟨Z2760,(R (R Z7509 u24 24) u88 88),Z2760,Z2760⟩,Z3615⟩,⟨⟨Z809,Z5190,Z809,Z809⟩,⟨(R u101 Z1895 101),(R Z6656 u111 111),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2935 121),Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4672,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1115,Z5678,Z1115,Z1115⟩,⟨Z2345,Z6956,Z2345,Z2345⟩,Z3207⟩,⟨⟨(R u74 Z504 74),(R (R Z4827 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1421 91),Z5847,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2584,Z7317,Z2584,Z2584⟩,Z3326⟩,⟨⟨Z701,(R Z5016 u36 36),Z701,Z701⟩,⟨(R u91 Z1580 91),Z6168,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2792,(R (R (R Z7673 u24 24) u88 88) u111 111),Z2792,Z2792⟩,Z3663⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5353 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u104 Z2042 104),(R Z6726 u111 111),(R u104 Z2042 104),(R u104 Z2042 104)⟩,(R u121 Z2973 121),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4744 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 Z1188 85),Z5750,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2376 u102 102),Z7024,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3264⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1482 85),Z5868,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z7389 u111 111),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3385⟩,⟨⟨Z721,Z5076,Z721,Z721⟩,⟨Z1636,(R (R Z6353 u24 24) u88 88),Z1636,Z1636⟩,⟨Z2829,(R Z7762 u111 111),Z2829,Z2829⟩,Z3750⟩,⟨⟨Z930,Z5383,Z930,Z930⟩,⟨(R u121 Z2109 121),Z6787,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 (R u91 Z3040 91) 121),Z4164⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4244,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,Z5389,Z935,Z935⟩,⟨(R u44 Z2129 44),(R Z6801 u111 111),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4752 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1199 u88 88),(R Z5764 u36 36),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2385,Z7034,Z2385,Z2385⟩,Z3269⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1500,(R (R Z5906 u24 24) u88 88),Z1500,Z1500⟩,⟨(R u52 Z2651 52),Z7401,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3445⟩,⟨⟨Z732,Z5086,Z732,Z732⟩,⟨(R Z1654 u88 88),(R (R Z6449 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2839,(R Z7846 u111 111),Z2839,Z2839⟩,Z3757⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4536,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u52 Z1004 52),Z5413,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u44 Z2226 44),(R Z6875 u111 111),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z323 u8 8),(R (R Z4777 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u74 Z1350 74),Z5793,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2445,(R (R Z7083 u24 24) u88 88),Z2445,Z2445⟩,Z3290⟩,⟨⟨Z644,(R (R Z4885 u8 8) u72 72),Z644,Z644⟩,⟨Z1527,Z6040,Z1527,Z1527⟩,⟨(R Z2722 u21 21),(R Z7474 u111 111),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3589⟩,⟨⟨(R Z774 u111 111),Z5165,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1762,(R (R Z6486 u24 24) u88 88),Z1762,Z1762⟩,Z2887,Z3835⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4612,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1079 85),Z5596,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z2299,Z6932,Z2299,Z2299⟩,Z3196⟩,⟨⟨(R u74 Z486 74),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1390 91),Z5822,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2525 121),Z7136,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3309⟩,⟨⟨Z679,Z4940,Z679,Z679⟩,⟨Z1549,Z6105,Z1549,Z1549⟩,⟨(R Z2774 u38 38),(R (R Z7633 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3635⟩,⟨⟨(R Z824 u72 72),(R Z5270 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R Z6688 u111 111),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,(R u121 Z2940 121),Z3891⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4700,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1130 85),(R Z5714 u36 36),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z2354 u38 38),(R (R (R Z6977 u24 24) u88 88) u111 111),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3219⟩,⟨⟨(R u74 Z510 74),(R (R Z4843 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1426 91),Z5853,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2589 u116 116),(R (R Z7340 u24 24) u88 88),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3353⟩,⟨⟨Z706,Z5029,Z706,Z706⟩,⟨(R u91 Z1591 91),(R (R Z6248 u24 24) u88 88),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2803 u102 102),(R (R (R Z7680 u24 24) u88 88) u111 111),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3697⟩,⟨⟨Z908,Z5361,Z908,Z908⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z6737,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,(R u121 Z2978 121),(R (R Z4040 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4380,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z964 91),Z5394,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z2160,(R (R Z6823 u24 24) u88 88),Z2160,Z2160⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4759 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5771 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2392,Z7058,Z2392,Z2392⟩,Z3273⟩,⟨⟨(R u74 Z593 74),(R (R Z4869 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1505,(R (R Z5981 u24 24) u88 88),Z1505,Z1505⟩,⟨(R u52 Z2658 52),Z7410,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3469⟩,⟨⟨Z739,Z5111,Z739,Z739⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6456 u24 24) u88 88),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2853,Z3810⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4552,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,Z5443,Z1029,Z1029⟩,⟨(R u44 Z2233 44),(R (R Z6889 u24 24) u88 88),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3158⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4782 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u27 Z1377 27),Z5805,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2454 44),Z7094,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3296⟩,⟨⟨Z656,(R (R Z4889 u8 8) u72 72),Z656,Z656⟩,⟨Z1532,(R (R Z6054 u24 24) u88 88),Z1532,Z1532⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7480 u111 111),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3596⟩,⟨⟨Z780,Z5176,Z780,Z780⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R Z6492 u24 24) u88 88),(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,(R (R Z2907 u88 88) u116 116),Z3854⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z4636,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5656,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z2320 101),Z6940,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3200⟩,⟨⟨(R u74 Z495 74),(R (R Z4807 u8 8) u72 72),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1394,Z5832,Z1394,Z1394⟩,⟨(R u52 Z2553 52),Z7293,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3313⟩,⟨⟨Z686,Z4946,Z686,Z686⟩,⟨(R u27 Z1559 27),Z6115,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2779 u38 38),(R (R Z7641 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3642⟩,⟨⟨(R Z828 u72 72),Z5297,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z6712,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,(R u121 Z2944 121),(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4720,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1140,Z5734,Z1140,Z1140⟩,⟨Z2359,Z6982,Z2359,Z2359⟩,Z3246⟩,⟨⟨(R u27 Z531 27),(R (R Z4848 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1430 91),Z5860,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2593 u116 116),Z7356,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3373⟩,⟨⟨(R u74 Z710 74),Z5043,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1598 91),Z6284,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2811,(R (R Z7687 u24 24) u88 88),Z2811,Z2811⟩,Z3739⟩,⟨⟨Z916,(R Z5376 u36 36),Z916,Z916⟩,⟨(R u57 Z2067 57),Z6764,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2982 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z973 91),Z5403,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z2164 u108 108),(R (R Z6828 u24 24) u88 88),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4764 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5779 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2406,Z7067,Z2406,Z2406⟩,Z3277⟩,⟨⟨(R u74 Z605 74),(R (R Z4873 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1511,Z5988,Z1511,Z1511⟩,⟨(R u52 (R Z2668 u36 36) 52),(R (R (R Z7429 u24 24) u88 88) u111 111),(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3495⟩,⟨⟨Z753,Z5135,Z753,Z753⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R Z6472 u24 24) u88 88),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,Z2857,Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4572 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1039 u116 116),Z5478,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u44 Z2242 44),Z6917,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3174⟩,⟨⟨(R Z352 u69 69),(R (R Z4791 u8 8) u72 72),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1381 91),Z5811,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u104 Z2481 104),(R (R (R Z7113 u24 24) u88 88) u111 111),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3301⟩,⟨⟨(R Z666 u69 69),(R (R Z4896 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1537,Z6064,Z1537,Z1537⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7502 u24 24) u88 88),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3603⟩,⟨⟨(R Z801 u8 8),Z5184,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 Z1885 37),(R Z6552 u111 111),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2932 121),Z3873⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z4660,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1112,Z5674,Z1112,Z1112⟩,⟨Z2339,Z6945,Z2339,Z2339⟩,Z3204⟩,⟨⟨(R u74 Z499 74),(R (R Z4812 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1400 27),Z5841,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2573,Z7304,Z2573,Z2573⟩,Z3317⟩,⟨⟨(R u74 Z698 74),Z4951,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1570 27),(R (R Z6124 u24 24) u88 88),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2786,(R (R Z7649 u24 24) u88 88),Z2786,Z2786⟩,Z3649⟩,⟨⟨(R u65 Z866 65),Z5338,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z6719 u24 24) u88 88),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u57 Z2951 57),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,(R (R Z4735 u8 8) u72 72),Z181,Z181⟩,⟨(R (R Z1170 u21 21) u24 24),Z5747,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨Z2368,Z6999,Z2368,Z2368⟩,(R Z3260 u111 111)⟩,⟨⟨(R u91 Z548 91),(R (R Z4856 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1475 85),Z5864,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u35 Z2606 35),(R Z7383 u111 111),(R u35 Z2606 35),(R u35 Z2606 35)⟩,Z3380⟩,⟨⟨(R u74 Z714 74),Z5067,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1628 u24 24),(R (R Z6304 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2821,(R Z7754 u111 111),Z2821,Z2821⟩,Z3746⟩,⟨⟨Z925,(R Z5380 u36 36),Z925,Z925⟩,⟨(R u121 Z2100 121),Z6779,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 (R u27 Z3015 27) 57),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4500,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z982 91),Z5408,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z2219 u108 108) u111 111),(R Z6843 u111 111),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4768 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1330 u10 10),(R Z5786 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2438,Z7076,Z2438,Z2438⟩,Z3281⟩,⟨⟨Z621,(R (R Z4878 u8 8) u72 72),Z621,Z621⟩,⟨Z1518,(R Z6012 u111 111),Z1518,Z1518⟩,⟨Z2700,Z7438,Z2700,Z2700⟩,Z3574⟩,⟨⟨Z764,(R Z5154 u36 36),Z764,Z764⟩,⟨Z1752,(R (R (R Z6476 u24 24) u88 88) u111 111),Z1752,Z1752⟩,Z2861,Z3823⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4588 u36 36),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1070 85),Z5556,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2276,Z6922,Z2276,Z2276⟩,Z3181⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4795 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1385 91),Z5817,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u57 Z2499 57),Z7118,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3305⟩,⟨⟨Z671,(R (R Z4901 u8 8) u72 72),Z671,Z671⟩,⟨Z1541,Z6089,Z1541,Z1541⟩,⟨Z2762,(R (R Z7510 u24 24) u88 88),Z2762,Z2762⟩,Z3619⟩,⟨⟨Z810,Z5199,Z810,Z810⟩,⟨(R u101 Z1896 101),Z6664,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2936 121),Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4676,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1126 85),Z5691,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2348,Z6958,Z2348,Z2348⟩,Z3208⟩,⟨⟨(R u74 Z506 74),(R (R Z4836 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1422 91),Z5848,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2585,(R (R Z7332 u24 24) u88 88),Z2585,Z2585⟩,Z3327⟩,⟨⟨(R u74 Z702 74),(R Z5018 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1584 91),Z6237,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2794,(R (R Z7675 u24 24) u88 88),Z2794,Z2794⟩,Z3665⟩,⟨⟨Z883,Z5354,Z883,Z883⟩,⟨(R u104 Z2043 104),Z6728,(R u104 Z2043 104),(R u104 Z2043 104)⟩,(R u121 Z2974 121),(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4746 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u85 Z1189 85),Z5751,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2377 u102 102),Z7025,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3265⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1483,Z5869,Z1483,Z1483⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z7390 u111 111),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3386⟩,⟨⟨Z724,(R Z5078 u36 36),Z724,Z724⟩,⟨Z1642,(R (R Z6354 u24 24) u88 88),Z1642,Z1642⟩,⟨Z2832,Z7768,Z2832,Z2832⟩,Z3752⟩,⟨⟨Z931,Z5385,Z931,Z931⟩,⟨Z2112,(R Z6788 u111 111),Z2112,Z2112⟩,(R u121 (R u91 Z3041 91) 121),Z4176⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4276 u36 36),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u27 Z941 27),Z5390,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2148,Z6803,Z2148,Z2148⟩,(R Z3100 u116 116)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4753 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1254,(R Z5765 u36 36),Z1254,Z1254⟩,⟨Z2386,Z7036,Z2386,Z2386⟩,Z3270⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1501,Z5956,Z1501,Z1501⟩,⟨(R u52 Z2652 52),Z7405,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3446⟩,⟨⟨Z733,Z5087,Z733,Z733⟩,⟨(R Z1656 u88 88),(R (R Z6450 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2840,(R Z7847 u111 111),Z2840,Z2840⟩,Z3763⟩⟩,⟨⟨⟨Z35,Z4540,Z35,Z35⟩,⟨(R u52 Z1005 52),Z5431,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u44 Z2227 44),(R Z6876 u111 111),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z324 u8 8),(R (R Z4778 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u74 Z1352 74),Z5795,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2447 44),Z7084,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3291⟩,⟨⟨Z647,(R (R Z4886 u8 8) u72 72),Z647,Z647⟩,⟨Z1529,Z6044,Z1529,Z1529⟩,⟨(R u101 Z2729 101),Z7476,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3591⟩,⟨⟨(R Z775 u111 111),Z5170,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z1763 u102 102),(R (R Z6488 u24 24) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u104 Z2888 104),Z3837⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4621,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1083 85),Z5601,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z2307 101),(R (R Z6934 u24 24) u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3197⟩,⟨⟨(R u74 Z488 74),(R (R Z4804 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1391 91),Z5828,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2529 121),(R Z7165 u111 111),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3310⟩,⟨⟨Z680,Z4943,Z680,Z680⟩,⟨Z1552,Z6107,Z1552,Z1552⟩,⟨(R Z2776 u38 38),(R (R Z7637 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3637⟩,⟨⟨(R Z825 u72 72),(R Z5272 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1958,Z6702,Z1958,Z1958⟩,(R u121 Z2941 121),(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4704,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1131 85),Z5720,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2355 u38 38),(R (R Z6979 u24 24) u88 88),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3233⟩,⟨⟨(R u74 Z511 74),(R (R Z4845 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1427 91),Z5854,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2590 u116 116),(R (R Z7341 u24 24) u88 88),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3355⟩,⟨⟨Z707,Z5033,Z707,Z707⟩,⟨(R u91 Z1592 91),Z6252,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2804 u102 102),(R (R (R Z7681 u24 24) u88 88) u111 111),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3726⟩,⟨⟨Z910,Z5365,Z910,Z910⟩,⟨(R u104 (R (R Z2060 u72 72) u102 102) 104),Z6742,(R u104 (R (R Z2060 u72 72) u102 102) 104),(R u104 (R (R Z2060 u72 72) u102 102) 104)⟩,(R u121 Z2979 121),(R (R Z4044 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4408,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u91 Z967 91),Z5395,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u74 Z2161 74),(R (R (R Z6824 u24 24) u88 88) u111 111),(R u74 Z2161 74),(R u74 Z2161 74)⟩,Z3105⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4760 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5774 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2401,Z7062,Z2401,Z2401⟩,Z3274⟩,⟨⟨Z596,(R (R Z4870 u8 8) u72 72),Z596,Z596⟩,⟨Z1507,(R (R Z5982 u24 24) u88 88),Z1507,Z1507⟩,⟨(R u52 Z2660 52),(R (R Z7423 u24 24) u88 88),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3470⟩,⟨⟨Z744,Z5112,Z744,Z744⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6469 u24 24) u88 88),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2854,Z3811⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4556 u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1036 u88 88),Z5452,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 Z2235 44),Z6890,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3167⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R (R Z4783 u8 8) u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u91 Z1378 91),Z5807,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u104 Z2475 104),(R (R Z7107 u24 24) u88 88),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3297⟩,⟨⟨Z657,(R (R Z4890 u8 8) u72 72),Z657,Z657⟩,⟨Z1533,(R (R Z6055 u24 24) u88 88),Z1533,Z1533⟩,⟨(R u101 Z2738 101),(R Z7481 u111 111),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3598⟩,⟨⟨Z783,Z5177,Z783,Z783⟩,⟨(R u104 Z1857 104),Z6509,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u57 Z2929 57),Z3861⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4640,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5661,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z2322 101),(R Z6941 u111 111),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3201⟩,⟨⟨(R u74 Z496 74),(R (R Z4809 u8 8) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u27 Z1395 27),Z5835,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u52 Z2554 52),(R (R Z7295 u24 24) u88 88),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3314⟩,⟨⟨Z687,Z4947,Z687,Z687⟩,⟨(R u27 Z1564 27),(R (R Z6121 u24 24) u88 88),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2780,(R (R Z7642 u24 24) u88 88),Z2780,Z2780⟩,Z3644⟩,⟨⟨(R Z829 u72 72),Z5311,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1972 37),Z6713,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2945 121),(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z4724,Z175,Z175⟩,⟨Z1141,Z5735,Z1141,Z1141⟩,⟨Z2361,Z6986,Z2361,Z2361⟩,Z3252⟩,⟨⟨(R u91 Z541 91),(R (R Z4851 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1447,Z5861,Z1447,Z1447⟩,⟨Z2594,(R Z7357 u111 111),Z2594,Z2594⟩,Z3375⟩,⟨⟨Z711,Z5047,Z711,Z711⟩,⟨Z1606,(R (R Z6301 u24 24) u88 88),Z1606,Z1606⟩,⟨Z2813,Z7691,Z2813,Z2813⟩,Z3742⟩,⟨⟨Z918,(R Z5377 u36 36),Z918,Z918⟩,⟨(R Z2086 u33 33),(R (R Z6767 u24 24) u88 88),(R Z2086 u33 33),(R Z2086 u33 33)⟩,Z2998,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4460,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z977 91),Z5404,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 (R u35 Z2172 35) 44),Z6829,(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4765 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5780 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2407,(R (R Z7070 u24 24) u88 88),Z2407,Z2407⟩,Z3278⟩,⟨⟨Z608,(R (R Z4874 u8 8) u72 72),Z608,Z608⟩,⟨Z1513,Z6006,Z1513,Z1513⟩,⟨(R u52 (R Z2670 u36 36) 52),(R (R Z7431 u24 24) u88 88),(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3539⟩,⟨⟨Z755,(R Z5151 u36 36),Z755,Z755⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z6473 u24 24) u88 88) u111 111),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,Z2858,Z3818⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4576 u36 36),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1040 u88 88) u116 116),Z5481,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6918,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3176⟩,⟨⟨(R u1 Z417 1),(R (R Z4792 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1382 91),Z5814,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2484 u108 108) u111 111),(R (R Z7115 u24 24) u88 88),(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,Z3302⟩,⟨⟨(R Z668 u69 69),(R (R Z4898 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1538,Z6080,Z1538,Z1538⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7506 u24 24) u88 88),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3613⟩,⟨⟨Z804,Z5187,Z804,Z804⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6564,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,(R u121 Z2933 121),Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4664,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1113,Z5675,Z1113,Z1113⟩,⟨Z2341,(R (R Z6947 u24 24) u88 88),Z2341,Z2341⟩,Z3205⟩,⟨⟨(R u74 Z500 74),(R (R Z4814 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u27 Z1401 27),Z5845,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2574,(R (R Z7308 u24 24) u88 88),Z2574,Z2574⟩,Z3321⟩,⟨⟨Z699,(R Z5013 u36 36),Z699,Z699⟩,⟨(R u27 Z1571 27),(R Z6150 u111 111),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2788,(R (R Z7650 u24 24) u88 88),Z2788,Z2788⟩,Z3651⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5342 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6720,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u57 Z2952 57),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z187,(R (R (R Z4741 u8 8) u36 36) u72 72),Z187,Z187⟩,⟨(R u85 Z1186 85),Z5748,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2371,Z7000,Z2371,Z2371⟩,(R Z3262 u111 111)⟩,⟨⟨(R u91 Z550 91),(R (R Z4857 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1476,Z5865,Z1476,Z1476⟩,⟨(R (R Z2641 u99 99) u116 116),Z7385,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3382⟩,⟨⟨(R u74 Z715 74),Z5072,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1629,Z6305,Z1629,Z1629⟩,⟨Z2824,Z7757,Z2824,Z2824⟩,Z3747⟩,⟨⟨Z927,(R Z5381 u36 36),Z927,Z927⟩,⟨(R u121 Z2102 121),(R (R Z6781 u24 24) u88 88),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 (R u91 Z3029 91) 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4504,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z5409,Z989,Z989⟩,⟨(R (R Z2220 u99 99) u108 108),Z6846,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z300,(R (R (R Z4774 u8 8) u36 36) u72 72),Z300,Z300⟩,⟨Z1344,Z5789,Z1344,Z1344⟩,⟨Z2439,(R Z7077 u111 111),Z2439,Z2439⟩,Z3282⟩,⟨⟨Z640,(R (R Z4879 u8 8) u72 72),Z640,Z640⟩,⟨Z1520,Z6024,Z1520,Z1520⟩,⟨(R u37 Z2703 37),Z7447,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3575⟩,⟨⟨Z771,(R Z5155 u36 36),Z771,Z771⟩,⟨Z1753,(R (R Z6482 u24 24) u88 88),Z1753,Z1753⟩,(R u52 Z2864 52),Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4592,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1072 85),Z5584,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z2278 37),Z6926,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3186⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4796 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1387 91),Z5818,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2516 121),Z7131,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3306⟩,⟨⟨Z673,(R (R Z4902 u8 8) u72 72),Z673,Z673⟩,⟨Z1544,Z6091,Z1544,Z1544⟩,⟨Z2764,(R (R Z7511 u24 24) u88 88),Z2764,Z2764⟩,Z3620⟩,⟨⟨Z815,Z5214,Z815,Z815⟩,⟨(R u101 Z1898 101),Z6668,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2937 121),Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4680,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1127 85),Z5705,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2350 u38 38),(R (R Z6971 u24 24) u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3209⟩,⟨⟨(R u74 Z507 74),(R (R Z4838 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1423 91),Z5849,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2586,(R (R Z7333 u24 24) u88 88),Z2586,Z2586⟩,Z3341⟩,⟨⟨(R u74 Z703 74),Z5021,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1585 91),(R (R Z6245 u24 24) u88 88),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2797,(R (R Z7676 u24 24) u88 88),Z2797,Z2797⟩,Z3666⟩,⟨⟨Z896,Z5355,Z896,Z896⟩,⟨(R u104 Z2045 104),Z6729,(R u104 Z2045 104),(R u104 Z2045 104)⟩,(R u121 Z2975 121),(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,(R (R Z4747 u8 8) u72 72),Z191,Z191⟩,⟨(R u85 Z1190 85),(R Z5757 u36 36),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2379 u102 102),(R Z7028 u111 111),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3266⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1487 85),Z5870,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2646 u99 99),Z7395,(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3390⟩,⟨⟨Z726,Z5083,Z726,Z726⟩,⟨Z1644,(R (R Z6355 u24 24) u88 88),Z1644,Z1644⟩,⟨Z2834,(R Z7835 u111 111),Z2834,Z2834⟩,Z3753⟩,⟨⟨Z932,Z5386,Z932,Z932⟩,⟨Z2117,Z6792,Z2117,Z2117⟩,Z3052,Z4180⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4288,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z945 27),Z5391,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u74 Z2150 74),(R (R Z6818 u24 24) u88 88),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4756 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5767 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2388,(R (R Z7056 u24 24) u88 88),Z2388,Z2388⟩,Z3271⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1502,Z5958,Z1502,Z1502⟩,⟨(R u52 Z2654 52),(R Z7406 u111 111),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3456⟩,⟨⟨Z735,(R Z5092 u36 36),Z735,Z735⟩,⟨(R Z1657 u88 88),(R (R Z6452 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2841,(R Z7848 u111 111),Z2841,Z2841⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4544,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 Z1009 52),Z5432,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u44 Z2229 44),Z6881,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z3150 121)⟩,⟨⟨Z326,(R (R Z4780 u8 8) u72 72),Z326,Z326⟩,⟨(R u74 Z1353 74),Z5796,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u44 Z2448 44),Z7089,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3293⟩,⟨⟨Z648,(R (R Z4887 u8 8) u72 72),Z648,Z648⟩,⟨Z1530,Z6048,Z1530,Z1530⟩,⟨(R u101 Z2732 101),Z7477,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3593⟩,⟨⟨(R Z776 u111 111),Z5171,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R Z6489 u24 24) u88 88),(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,(R u104 Z2893 104),Z3840⟩⟩,⟨⟨⟨Z88,Z4624,Z88,Z88⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5606,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z2310 101),Z6935,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3198⟩,⟨⟨(R u74 Z489 74),(R (R Z4805 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1392 91),Z5829,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2537,(R Z7166 u111 111),Z2537,Z2537⟩,Z3311⟩,⟨⟨Z681,Z4944,Z681,Z681⟩,⟨(R u27 Z1554 27),Z6112,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2777 u38 38),(R (R (R Z7638 u24 24) u88 88) u111 111),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3639⟩,⟨⟨Z826,Z5279,Z826,Z826⟩,⟨(R u37 (R u35 Z1969 35) 37),Z6703,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,(R u121 Z2942 121),(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4712,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1138,Z5727,Z1138,Z1138⟩,⟨Z2356,(R (R Z6980 u24 24) u88 88),Z2356,Z2356⟩,Z3234⟩,⟨⟨(R u27 Z518 27),(R (R Z4846 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1428 91),Z5857,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2591 u116 116),(R (R Z7342 u24 24) u88 88),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3359⟩,⟨⟨(R u74 Z708 74),Z5039,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1596 91),Z6272,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2805 u102 102),(R (R Z7685 u24 24) u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3727⟩,⟨⟨Z911,Z5367,Z911,Z911⟩,⟨(R u104 (R (R Z2061 u72 72) u102 102) 104),Z6746,(R u104 (R (R Z2061 u72 72) u102 102) 104),(R u104 (R (R Z2061 u72 72) u102 102) 104)⟩,(R u121 Z2980 121),(R (R Z4048 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4412,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z970 91),Z5398,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u74 Z2162 74),(R (R Z6826 u24 24) u88 88),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4761 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5775 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2403,(R Z7063 u111 111),Z2403,Z2403⟩,Z3275⟩,⟨⟨(R u74 Z602 74),(R (R Z4871 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1509,(R (R Z5983 u24 24) u88 88),Z1509,Z1509⟩,⟨(R u52 Z2662 52),(R (R Z7424 u24 24) u88 88),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3472⟩,⟨⟨Z751,(R Z5128 u36 36),Z751,Z751⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6470 u24 24) u88 88),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2855,Z3813⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4560 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1037 u88 88) u116 116),Z5462,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u44 Z2236 44),Z6891,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3172⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R (R Z4784 u8 8) u72 72),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u91 Z1379 91),Z5808,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u104 Z2476 104),(R (R Z7108 u24 24) u88 88),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3299⟩,⟨⟨Z660,(R (R Z4891 u8 8) u72 72),Z660,Z660⟩,⟨Z1534,(R (R Z6056 u24 24) u88 88),Z1534,Z1534⟩,⟨(R u101 Z2740 101),Z7487,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3601⟩,⟨⟨Z789,Z5181,Z789,Z789⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z6512,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,(R u121 Z2930 121),Z3866⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z4652,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5663 u36 36),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z2325 u111 111),Z6943,(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3202⟩,⟨⟨(R u74 Z497 74),(R (R Z4810 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1397 27),Z5837,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u52 Z2557 52),Z7296,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3315⟩,⟨⟨Z691,Z4948,Z691,Z691⟩,⟨(R u27 Z1565 27),(R (R Z6122 u24 24) u88 88),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2781,(R (R Z7646 u24 24) u88 88),Z2781,Z2781⟩,Z3645⟩,⟨⟨(R u65 Z859 65),Z5318,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1973 37),Z6716,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2947 57),(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z4728,Z176,Z176⟩,⟨(R Z1147 u88 88),Z5736,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2362,Z6995,Z2362,Z2362⟩,(R Z3258 u111 111)⟩,⟨⟨(R u91 Z544 91),(R (R Z4852 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1469 u21 21),Z5862,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u52 (R u35 Z2600 35) 52),Z7360,(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩,Z3376⟩,⟨⟨Z712,Z5065,Z712,Z712⟩,⟨Z1622,(R (R Z6302 u24 24) u88 88),Z1622,Z1622⟩,⟨Z2815,Z7695,Z2815,Z2815⟩,Z3743⟩,⟨⟨Z922,(R Z5378 u36 36),Z922,Z922⟩,⟨(R u121 Z2093 121),Z6773,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 (R u27 Z3012 27) 57),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4476 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z979 91),Z5405,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u44 (R u35 Z2175 35) 44),Z6833,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4766 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1307,(R Z5783 u36 36),Z1307,Z1307⟩,⟨Z2435,Z7071,Z2435,Z2435⟩,Z3279⟩,⟨⟨(R Z616 u108 108),(R (R Z4875 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1515,Z6008,Z1515,Z1515⟩,⟨(R u52 (R Z2671 u36 36) 52),(R (R Z7432 u24 24) u88 88),(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩,Z3563⟩,⟨⟨Z758,(R Z5152 u36 36),Z758,Z758⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z6474 u24 24) u88 88) u111 111),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,Z2859,Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4580 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1041 u88 88) u116 116),Z5487,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6920 u24 24) u88 88),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3178⟩,⟨⟨(R u1 Z424 1),(R (R Z4793 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1383 91),Z5815,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2488,(R (R Z7116 u24 24) u88 88),Z2488,Z2488⟩,Z3303⟩,⟨⟨(R Z669 u69 69),(R (R Z4899 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1539,(R Z6082 u111 111),Z1539,Z1539⟩,⟨Z2753,(R (R (R Z7507 u24 24) u88 88) u111 111),Z2753,Z2753⟩,Z3614⟩,⟨⟨Z807,Z5189,Z807,Z807⟩,⟨(R u101 Z1894 101),(R Z6654 u111 111),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2934 121),Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4668,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,Z5677,Z1114,Z1114⟩,⟨Z2342,(R Z6954 u111 111),Z2342,Z2342⟩,Z3206⟩,⟨⟨(R u74 Z501 74),(R (R Z4826 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1404 27),Z5846,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2577,Z7310,Z2577,Z2577⟩,Z3322⟩,⟨⟨Z700,(R Z5014 u36 36),Z700,Z700⟩,⟨(R u27 Z1572 27),(R Z6152 u111 111),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2790,(R (R Z7651 u24 24) u88 88),Z2790,Z2790⟩,Z3661⟩,⟨⟨(R u65 Z872 65),Z5347,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 Z2000 101),Z6721,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2953 57),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4743 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 Z1187 85),Z5749,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2374,(R Z7022 u111 111),Z2374,Z2374⟩,(R Z3263 u111 111)⟩,⟨⟨(R u91 Z554 91),(R (R Z4858 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1481 85),Z5866,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2642 u116 116),Z7386,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3384⟩,⟨⟨(R u74 Z716 74),Z5073,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1635,(R Z6332 u111 111),Z1635,Z1635⟩,⟨Z2827,(R Z7761 u111 111),Z2827,Z2827⟩,Z3749⟩,⟨⟨Z929,Z5382,Z929,Z929⟩,⟨(R u121 Z2106 121),Z6783,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4152 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4516 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 Z993 52),Z5410,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),(R Z6869 u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z321 u8 8),(R (R Z4775 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u74 Z1345 74),Z5791,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2441 44),Z7080,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3283⟩,⟨⟨Z642,(R (R Z4880 u8 8) u72 72),Z642,Z642⟩,⟨Z1521,Z6028,Z1521,Z1521⟩,⟨(R u37 Z2706 37),Z7450,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3577⟩,⟨⟨(R Z772 u111 111),Z5159,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1760 u102 102),(R (R Z6484 u24 24) u88 88),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u52 Z2870 52),Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1073 85),Z5587,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z2285 37),(R Z6927 u111 111),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3192⟩,⟨⟨(R u65 Z443 65),(R (R Z4801 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1388 91),Z5819,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2519 121),(R Z7132 u111 111),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3307⟩,⟨⟨Z674,(R (R Z4903 u8 8) u72 72),Z674,Z674⟩,⟨Z1546,Z6092,Z1546,Z1546⟩,⟨Z2768,Z7529,Z2768,Z2768⟩,Z3632⟩,⟨⟨Z819,Z5215,Z819,Z819⟩,⟨(R u101 Z1899 101),(R Z6682 u111 111),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2938 121),Z3883⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4684,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u85 Z1128 85),(R Z5709 u36 36),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z2351 u38 38),(R (R Z6972 u24 24) u88 88),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3210⟩,⟨⟨(R u74 Z508 74),(R (R Z4840 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1424 91),Z5850,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2587,(R (R Z7337 u24 24) u88 88),Z2587,Z2587⟩,Z3351⟩,⟨⟨(R u74 Z704 74),Z5022,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1586 91),(R (R Z6246 u24 24) u88 88),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2800 u102 102),(R (R Z7677 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3668⟩,⟨⟨Z898,Z5357,Z898,Z898⟩,⟨(R u104 Z2054 104),Z6730,(R u104 Z2054 104),(R u104 Z2054 104)⟩,(R u121 Z2976 121),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4748 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1193,(R Z5761 u36 36),Z1193,Z1193⟩,⟨(R Z2380 u102 102),(R Z7029 u111 111),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3267⟩,⟨⟨Z560,(R (R (R Z4862 u8 8) u36 36) u72 72),Z560,Z560⟩,⟨(R u85 Z1493 85),Z5871,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u52 Z2648 52),Z7397,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3441⟩,⟨⟨Z728,Z5084,Z728,Z728⟩,⟨Z1648,(R (R Z6356 u24 24) u88 88),Z1648,Z1648⟩,⟨Z2836,Z7840,Z2836,Z2836⟩,Z3754⟩,⟨⟨Z933,Z5387,Z933,Z933⟩,⟨(R u44 Z2118 44),(R (R Z6794 u24 24) u88 88),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u52 (R u44 Z3069 44) 52),Z4184⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26327 ok26327)
