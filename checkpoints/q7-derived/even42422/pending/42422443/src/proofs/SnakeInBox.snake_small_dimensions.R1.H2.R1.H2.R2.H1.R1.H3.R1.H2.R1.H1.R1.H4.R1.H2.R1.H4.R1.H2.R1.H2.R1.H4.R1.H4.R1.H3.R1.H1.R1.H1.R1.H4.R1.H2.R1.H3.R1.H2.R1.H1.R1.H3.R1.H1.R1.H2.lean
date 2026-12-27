import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s25189 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135033563021803622) (lf 57349) (lf 57349)) (node (lf 130304812884133) (lf 107764152565772) (lf 130304812884133) (lf 130304812884133)) (node (lf 6241869851) (lf 882786899415564308) (lf 6241869851) (lf 6241869851)) (lf 140204578824415)) (node (node (lf 756688309946753158) (lf 756688305114120216) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 9076653869361316282518) (lf 1112510067527876678) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6778560549) (lf 8707863092075386617892) (lf 6778560549) (lf 6778560549)) (lf 3178801)) (node (node (lf 12416393365) (lf 9371954888128416448552) (lf 12416393365) (lf 12416393365)) (node (lf 12819325103) (lf 846751505326768136) (lf 12819325103) (lf 12819325103)) (lf 13429788193594314407980) (lf 3383707)) (node (node (lf 55528357437477) (lf 1144030862041055304) (lf 55528357437477) (lf 55528357437477)) (node (lf 1966224) (lf 999906875724562444) (lf 1966224) (lf 1966224)) (lf 1728691) (lf 1008913530995081268))) (node (node (node (lf 1597603) (lf 92368640999464) (lf 1597603) (lf 1597603)) (node (lf 7583686701) (lf 1112470481350590478) (lf 7583686701) (lf 7583686701)) (node (lf 8389369941) (lf 7231862351899992031258) (lf 8389369941) (lf 8389369941)) (lf 70927023611969)) (node (node (lf 95667176464518) (lf 9298239960631389061144) (lf 95667176464518) (lf 95667176464518)) (node (lf 16711622809) (lf 639585914816921608) (lf 16711622809) (lf 16711622809)) (node (lf 7449927751) (lf 1071960073998024764) (lf 7449927751) (lf 7449927751)) (lf 3350935)) (node (node (lf 4093861909) (lf 8264925065921484406828) (lf 4093861909) (lf 4093861909)) (node (lf 12953567416) (lf 1071931486695702536) (lf 12953567416) (lf 12953567416)) (lf 69826572574823) (lf 136352529252472)) (node (node (lf 8412526037914533249156) (lf 1135043453861691464) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12544308434414017740820) (lf 1071986461069115404) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16443547829) (lf 954870336271843392))) (node (node (node (lf 11074183301) (lf 1144008873016803372) (lf 11074183301) (lf 11074183301)) (node (lf 1466531) (lf 999897533499818004) (lf 1466531) (lf 1466531)) (node (lf 123710025195679) (lf 8781532969282489057306) (lf 123710025195679) (lf 123710025195679)) (lf 3383707)) (node (node (lf 46732801155093) (lf 9150611968144450551838) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064504365) (lf 7305550239107557474312) (lf 33539064504365) (lf 33539064504365)) (node (lf 8121016393) (lf 8781641079862801956934) (lf 8121016393) (lf 8121016393)) (lf 3490133)) (node (node (lf 6375596059) (lf 8265096203806836424750) (lf 6375596059) (lf 6375596059)) (node (lf 116561454579844) (lf 891794094777597964) (lf 116561454579844) (lf 116561454579844)) (lf 1144046262788374702) (lf 954870333990141982)) (node (node (lf 8486285992611741450374) (lf 9372026979807314968678) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134704470204565) (lf 8191237152325639897102) (lf 134704470204565) (lf 134704470204565)) (lf 17114833147) (lf 138551552344136))) (node (node (node (lf 13356032135) (lf 1008922874427998292) (lf 13356032135) (lf 13356032135)) (node (lf 9002839869819446395028) (lf 1112518861339328548) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8657838173) (lf 8117414159328276348964) (lf 8657838173) (lf 8657838173)) (lf 3293455)) (node (node (lf 10268893319) (lf 9150449844055423057960) (lf 10268893319) (lf 10268893319)) (node (lf 139100905971885) (lf 6936669400828223897608) (lf 139100905971885) (lf 139100905971885)) (lf 7449976939) (lf 3309933)) (node (node (lf 794655) (lf 8412724209487914467392) (lf 794655) (lf 794655)) (node (lf 876611) (lf 882795691481792524) (lf 876611) (lf 876611)) (lf 1007699) (lf 878300894926897196)) (node (node (lf 102266259734690) (lf 990866692798906376) (lf 102266259734690) (lf 102266259734690)) (node (lf 14430150809) (lf 7305649324896429572116) (lf 14430150809) (lf 14430150809)) (lf 114852675792889672658288700) (lf 1117010368419266646)))) (node (node (node (node (lf 286727) (lf 1144046259834699888) (lf 286727) (lf 286727)) (node (lf 4228243471) (lf 120952453488652) (lf 4228243471) (lf 4228243471)) (node (lf 16846135515) (lf 891794098670321684) (lf 16846135515) (lf 16846135515)) (lf 1148555360443547838)) (node (node (lf 221195) (lf 9371729699350954491928) (lf 221195) (lf 221195)) (node (lf 3825639449) (lf 999920075568562268) (lf 3825639449) (lf 3825639449)) (node (lf 125909316706469) (lf 8117450201319434911804) (lf 125909316706469) (lf 125909316706469)) (lf 3309873)) (node (node (lf 85232590957989897410068490) (lf 9298185926231953539112) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17114325167) (lf 8781532959386884407304) (lf 17114325167) (lf 17114325167)) (lf 139104127639781) (lf 107212585435160)) (node (node (lf 88255274414894044227608610) (lf 1135030259721961544) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14430150867) (lf 990900775847247884) (lf 14430150867) (lf 14430150867)) (lf 8389566549) (lf 1116999922052169780))) (node (node (node (lf 1409359877) (lf 1080956279210246184) (lf 1409359877) (lf 1409359877)) (node (lf 7583670313) (lf 999897533097164814) (lf 7583670313) (lf 7583670313)) (node (lf 1135030266232520916) (lf 8781388854094412939290) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70926889525345)) (node (node (lf 9731948680) (lf 9371702681051725103134) (lf 9731948680) (lf 9731948680)) (node (lf 105016045559963) (lf 846751500762972168) (lf 105016045559963) (lf 105016045559963)) (node (lf 1108016365720846534) (lf 8781541999571487998020) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3293509)) (node (node (lf 172045) (lf 1080958476085690412) (lf 172045) (lf 172045)) (node (lf 1614019) (lf 846754799297871884) (lf 1614019) (lf 1614019)) (lf 110621361578709332299202606) (lf 107212584845336)) (node (node (lf 3154452519) (lf 9298185950421209350228) (lf 3154452519) (lf 3154452519)) (node (lf 14295916693) (lf 6936642382528994508814) (lf 14295916693) (lf 14295916693)) (lf 974951) (lf 1035935129564659776))) (node (node (node (lf 1006706695) (lf 954868683783176256) (lf 1006706695) (lf 1006706695)) (node (lf 93091568025198314593337380) (lf 1112519959777230868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202699612375) (lf 8781541976481743814682) (lf 140202699612375) (lf 140202699612375)) (lf 3293449)) (node (node (lf 117110136316053) (lf 774711499716657192) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362575925) (lf 8781289765007005958152) (lf 4362575925) (lf 4362575925)) (node (lf 7584129097) (lf 1062958372301406278) (lf 7584129097) (lf 7584129097)) (lf 3277149)) (node (node (lf 122606218076311) (lf 9371954891426951331886) (lf 122606218076311) (lf 122606218076311)) (node (lf 56630687899719) (lf 1071938082556772364) (lf 56630687899719) (lf 56630687899719)) (lf 70926084202605) (lf 878296496611885096)) (node (node (lf 2751766537) (lf 9372081032898448162936) (lf 2751766537) (lf 2751766537)) (node (lf 12618104419007622332438) (lf 8781641049076476379150) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114816747) (lf 963886881576763476))) (node (node (node (lf 9740205143286557491204) (lf 1026943870007279712) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1515687) (lf 1112510066856788028) (lf 1515687) (lf 1515687)) (node (lf 1843421) (lf 8117450188125295378468) (lf 1843421) (lf 1843421)) (lf 3195163)) (node (node (lf 10671546503) (lf 1008898681950765096) (lf 10671546503) (lf 10671546503)) (node (lf 1135011022429913260) (lf 8707556831907562078216) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 15906726115) (lf 3342703)) (node (node (lf 794649) (lf 9298167925027583557696) (lf 794649) (lf 794649)) (node (lf 1925315) (lf 1062939679260966924) (lf 1925315) (lf 1925315)) (lf 2007267) (lf 1026927928967725100)) (node (node (lf 128655344124066) (lf 1062947927477813256) (lf 128655344124066) (lf 128655344124066)) (node (lf 16711950549) (lf 7231970434992514236436) (lf 16711950549) (lf 16711950549)) (lf 139105067049149) (lf 1035951072684589152)))) (node (node (node (node (lf 1204357) (lf 756688309945958424) (lf 1204357) (lf 1204357)) (node (lf 12819226767) (lf 135804584968204) (lf 12819226767) (lf 12819226767)) (node (lf 14967070875) (lf 990873290472652820) (lf 14967070875) (lf 14967070875)) (lf 70927023841393)) (node (node (lf 9961593097067773902854) (lf 8265006119719660945432) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12416622761) (lf 120958292590684) (lf 12416622761) (lf 12416622761)) (node (lf 134705543946405) (lf 8117459208518689669180) (lf 134705543946405) (lf 134705543946405)) (lf 3506485)) (node (node (lf 119859250970779) (lf 9298194933431208296488) (lf 119859250970779) (lf 119859250970779)) (node (lf 8657575997) (lf 8707754990291166740488) (lf 8657575997) (lf 8657575997)) (lf 139104396091565) (lf 107215269789760)) (node (node (lf 99517413531813) (lf 1117018059967332424) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430134419) (lf 108860241657868) (lf 14430134419) (lf 14430134419)) (lf 16980582645) (lf 107214866546746))) (node (node (node (lf 2483134469) (lf 864785696119324716) (lf 2483134469) (lf 2483134469)) (node (lf 1369155862459154472) (lf 1112473780288176148) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 138553499295956) (lf 8117414153830718210074) (lf 138553499295956) (lf 138553499295956)) (lf 70926621089857)) (node (node (lf 10403094675) (lf 8265006123018195828766) (lf 10403094675) (lf 10403094675)) (node (lf 12819325083) (lf 999873890375270408) (lf 12819325083) (lf 12819325083)) (node (lf 9076870067985174806694) (lf 8781641078763290329156) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227975)) (node (node (lf 761869) (lf 8412724198492798189612) (lf 761869) (lf 761869)) (node (lf 1613893) (lf 999877188910170124) (lf 1613893) (lf 1613893)) (lf 140203907735783) (lf 1035935126880305176)) (node (node (lf 11745435815) (lf 9372026976508780085344) (lf 11745435815) (lf 11745435815)) (node (lf 14832804037) (lf 8707529813608332689422) (lf 14832804037) (lf 14832804037)) (lf 2023655) (lf 1144021520621748288))) (node (node (node (lf 9597689991) (lf 1080969473349779520) (lf 9597689991) (lf 9597689991)) (node (lf 103916265447573) (lf 882803943590625306) (lf 103916265447573) (lf 103916265447573)) (node (lf 1144037465621479638) (lf 990876589007536154) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3244301)) (node (node (lf 7822230218758660702340) (lf 8264925063722461151272) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115557187757) (lf 6936642379230459625480) (lf 106115557187757) (lf 106115557187757)) (node (lf 6778593321) (lf 999920072146010204) (lf 6778593321) (lf 6778593321)) (lf 3318163)) (node (node (lf 122606218043535) (lf 1008911876090298432) (lf 122606218043535) (lf 122606218043535)) (node (lf 117661100425350) (lf 882790193923571724) (lf 117661100425350) (lf 117661100425350)) (lf 8657969263) (lf 954870334661230632)) (node (node (lf 101716168319113) (lf 135798812934152) (lf 101716168319113) (lf 101716168319113)) (node (lf 14967038151) (lf 7231817312605183361044) (lf 14967038151) (lf 14967038151)) (lf 16846119099) (lf 1080980471888609364))) (node (node (node (lf 9740205152083657170948) (lf 1135032460087623780) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1466535) (lf 1112497972765573188) (lf 1466535) (lf 1466535)) (node (lf 15369789603) (lf 8117459195324550135844) (lf 15369789603) (lf 15369789603)) (lf 3326235)) (node (node (lf 1253401) (lf 1116985074618269736) (lf 1253401) (lf 1253401)) (node (lf 4362592287) (lf 8117306057544056471560) (lf 4362592287) (lf 4362592287)) (lf 16846282987) (lf 3539315)) (node (node (lf 6644080675) (lf 9150666030031676768320) (lf 6644080675) (lf 6644080675)) (node (lf 7449731143) (lf 891816085010481164) (lf 7449731143) (lf 7449731143)) (lf 2023651) (lf 107214061240366)) (node (node (lf 7315234853) (lf 135798813884424) (lf 7315234853) (lf 7315234853)) (node (lf 136354475983060) (lf 8707709960891962720276) (lf 136354475983060) (lf 136354475983060)) (lf 139104127525053) (lf 1144037463741677664)))) (node (node (node (node (lf 1335431) (lf 1008893187614048286) (lf 1335431) (lf 1335431)) (node (lf 131404458745999) (lf 135805658841100) (lf 131404458745999) (lf 131404458745999)) (node (lf 1810525) (lf 8781713109969049321492) (lf 1810525) (lf 1810525)) (lf 70927023808609)) (node (node (lf 96216999387271) (lf 1143997876692123672) (lf 96216999387271) (lf 96216999387271)) (node (lf 12953526425) (lf 122057804218462) (lf 12953526425) (lf 12953526425)) (node (lf 1099004218327990436) (lf 8707854098070271393852) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424567)) (node (node (lf 221197) (lf 9372026945722454507560) (lf 221197) (lf 221197)) (node (lf 106115624304824) (lf 8707854069482969071624) (lf 106115624304824) (lf 106115624304824)) (lf 1135039063399415980) (lf 123158389719136)) (node (node (lf 125906229436549) (lf 1144040757645852744) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734814781461) (lf 120954869743628) (lf 46734814781461) (lf 46734814781461)) (lf 16980549861) (lf 1080971125435793466))) (node (node (node (lf 4630814725) (lf 1035922481959714860) (lf 4630814725) (lf 4630814725)) (node (lf 434227) (lf 882803943187972116) (lf 434227) (lf 434227)) (node (lf 105784551419033653416149022) (lf 846761400931418138) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 116061638510494949099438144)) (node (node (lf 7748434236364146507923) (lf 1080950779504295966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026805) (lf 5460875831733246869512) (lf 35738222026805) (lf 35738222026805)) (node (lf 6913040425) (lf 8781713136357328388164) (lf 6913040425) (lf 6913040425)) (lf 3244363)) (node (node (lf 6241624085) (lf 9150611975841031946284) (lf 6241624085) (lf 6241624085)) (node (lf 11953940559313576148996) (lf 693635708220506124) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 140203773485231) (lf 1144021517937393688)) (node (node (lf 15503515811) (lf 8855473108646722584676) (lf 15503515811) (lf 15503515811)) (node (lf 14295802005) (lf 693632416530776078) (lf 14295802005) (lf 14295802005)) (lf 136905708437688) (lf 125357412614216))) (node (node (node (lf 10134610055) (lf 123154966773832) (lf 10134610055) (lf 10134610055)) (node (lf 134702859460757) (lf 135800021843994) (lf 134702859460757) (lf 134702859460757)) (node (lf 1843297) (lf 8781713113267584204826) (lf 1843297) (lf 1843297)) (lf 3162383)) (node (node (lf 5838675991) (lf 8265006128515753967656) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021037) (lf 8707529810309797806088) (lf 139100906021037) (lf 139100906021037)) (node (lf 8120770601) (lf 8781713150650979549278) (lf 8120770601) (lf 8120770601)) (lf 3178861)) (node (node (lf 999903581552459926) (lf 1144019866924679232) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 40136939708425) (lf 1062934181702746124) (lf 40136939708425) (lf 40136939708425)) (lf 1056881) (lf 1080971124227833896)) (node (node (lf 101166412513416) (lf 882803942382665736) (lf 101166412513416) (lf 101166412513416)) (node (lf 122609976533143) (lf 8707556838504631844884) (lf 122609976533143) (lf 122609976533143)) (lf 70926889492541) (lf 1008923977362178134))) (node (node (node (lf 6198790635083801870468) (lf 1144046256412147824) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2023615) (lf 1112518863486812228) (lf 2023615) (lf 2023615)) (node (lf 1876069) (lf 8191345250811324891172) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 10268893333) (lf 8486511172588747358248) (lf 10268893333) (lf 10268893333)) (node (lf 12953575611) (lf 738665114269679624) (lf 12953575611) (lf 12953575611)) (lf 1941613) (lf 3219847)) (node (node (lf 1368227) (lf 9372062987713613070400) (lf 1368227) (lf 1368227)) (node (lf 7449731087) (lf 1071960072789655564) (lf 7449731087) (lf 7449731087)) (lf 2056403) (lf 1116999921649516590)) (node (node (lf 59926403915789) (lf 98416625664012) (lf 59926403915789) (lf 59926403915789)) (node (lf 136354475983000) (lf 8117450179329202356244) (lf 136354475983000) (lf 136354475983000)) (lf 1139548160517701820) (lf 1135032463510175844))))) (node (node (node (node (node (lf 90117) (lf 1144040762276560998) (lf 90117) (lf 90117)) (node (lf 129754989961380) (lf 135802839924748) (lf 129754989961380) (lf 129754989961380)) (node (lf 6376087579) (lf 8117459186528457113620) (lf 6376087579) (lf 6376087579)) (lf 140203773386943)) (node (node (lf 756688309946753156) (lf 8855193843688383250456) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1515577) (lf 999907980940656710) (lf 1515577) (lf 1515577)) (node (lf 59930162274341) (lf 8781713118765142343716) (lf 59930162274341) (lf 59930162274341)) (lf 3211569)) (node (node (lf 12416393353) (lf 8486529186987256873000) (lf 12416393353) (lf 12416393353)) (node (lf 12819325087) (lf 8117450172732132589576) (lf 12819325087) (lf 12819325087)) (lf 13429788193594314358828) (lf 3178881)) (node (node (lf 55528894308389) (lf 1144031961552699464) (lf 55528894308389) (lf 55528894308389)) (node (lf 16107962512) (lf 1062957271447273484) (lf 16107962512) (lf 16107962512)) (lf 9224480056518695862450) (lf 1026927929504596020))) (node (node (node (lf 873787397950718084) (lf 954855489643642920) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4362461225) (lf 846775145766289422) (lf 4362461225) (lf 4362461225)) (node (lf 12839492374438441861204) (lf 8117306067439661121562) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926889590897)) (node (node (lf 95668115996815) (lf 9372026936926361485336) (lf 95668115996815) (lf 95668115996815)) (node (lf 1531963) (lf 666607512983797768) (lf 1531963) (lf 1531963)) (node (lf 131407143526599) (lf 8117459212916736180292) (lf 131407143526599) (lf 131407143526599)) (lf 3178821)) (node (node (lf 6241345557) (lf 8265006130714777223212) (lf 6241345557) (lf 6241345557)) (node (lf 12953551032) (lf 666610811518697484) (lf 12953551032) (lf 12953551032)) (lf 69826438291503) (lf 138551552508028)) (node (node (lf 8412526040113556504708) (lf 1144050653250650184) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12544308438262509764628) (lf 129750962896908) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16443416757) (lf 963877535526600768))) (node (node (node (lf 13221666949) (lf 954858788178526254) (lf 13221666949) (lf 13221666949)) (node (lf 1466515) (lf 1062947928283119636) (lf 1466515) (lf 1466515)) (node (lf 140202833862871) (lf 882790197950447642) (lf 140202833862871) (lf 140202833862871)) (lf 3178761)) (node (node (lf 5704687637) (lf 9298185920734395400222) (lf 5704687637) (lf 5704687637)) (node (lf 4094124085) (lf 8117206978352254140424) (lf 4094124085) (lf 4094124085)) (node (lf 8121016361) (lf 990900778263347270) (lf 8121016361) (lf 8121016361)) (lf 3359063)) (node (node (lf 6375596047) (lf 8855392014166615818286) (lf 6375596047) (lf 6375596047)) (node (lf 125357547602052) (lf 990873288056143884) (lf 125357547602052) (lf 125357547602052)) (lf 1144045712696983726) (lf 1026927928028200990)) (node (node (lf 1384489) (lf 9298276037806919712880) (lf 1384489) (lf 1384489)) (node (lf 9003002017000365523092) (lf 8707745986390446866446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980599019) (lf 139646433034251))) (node (node (node (lf 1122313) (lf 1135023663994601556) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123072213014) (lf 882808893070671932) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101321437) (lf 8707709969688055742500) (lf 15101321437) (lf 15101321437)) (lf 3326223)) (node (node (lf 14429659287) (lf 9298023796645367906344) (lf 14429659287) (lf 14429659287)) (node (lf 9298023808194401697964) (lf 7231817306008113594376) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 7315742819) (lf 3342701)) (node (node (lf 4362330137) (lf 8486511185782886891584) (lf 4362330137) (lf 4362330137)) (node (lf 876635) (lf 891802890870751244) (lf 876635) (lf 876635)) (lf 111830139851395718072385586) (lf 878304193461829676)) (node (node (lf 128654538801314) (lf 1112510063367127048) (lf 128654538801314) (lf 128654538801314)) (node (lf 16711950551) (lf 8117306064141126238228) (lf 16711950551) (lf 16711950551)) (lf 114852565098911132447113276) (lf 1135024766928781398)))) (node (node (node (node (lf 286731) (lf 1135043458626453624) (lf 286731) (lf 286731)) (node (lf 7449468943) (lf 120958292295692) (lf 7449468943) (lf 7449468943)) (node (lf 14832853147) (lf 8191345242015231868948) (lf 14832853147) (lf 14832853147)) (lf 1148553160883421374)) (node (node (lf 1206988890263601156) (lf 7084360455804573614104) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4362543145) (lf 1062970470351863900) (lf 4362543145) (lf 4362543145)) (node (lf 134706081079493) (lf 8707746011679214305340) (lf 134706081079493) (lf 134706081079493)) (lf 3326257)) (node (node (lf 120409073901723) (lf 9371972902526925963304) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325151) (lf 882780302345797640) (lf 17114325151) (lf 17114325151)) (lf 139104127639725) (lf 107212988088350)) (node (node (lf 88255274378863047984037892) (lf 1144037459110920264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698586323) (lf 999907975236206604) (lf 14698586323) (lf 14698586323)) (lf 8389566517) (lf 1135014320561684532))) (node (node (node (lf 2483101701) (lf 1116985076229275688) (lf 2483101701) (lf 2483101701)) (node (lf 7583834157) (lf 1062947927880466446) (lf 7583834157) (lf 7583834157)) (node (lf 123160135155924) (lf 738675009874329626) (lf 123160135155924) (lf 123160135155924)) (lf 70926889525313)) (node (node (lf 1204243) (lf 8412490003615593103390) (lf 1204243) (lf 1204243)) (node (lf 12685107355) (lf 882780298318807048) (lf 12685107355) (lf 12685107355)) (node (lf 1108016365720846502) (lf 891820486949388356) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342661)) (node (node (lf 499733) (lf 1116987273641525292) (lf 499733) (lf 499733)) (node (lf 1630403) (lf 882783596853706764) (lf 1630403) (lf 1630403)) (lf 132507192090855) (lf 954870333587488792)) (node (node (lf 6912548903) (lf 9298185957018279116896) (lf 6912548903) (lf 6912548903)) (node (lf 121510330785989) (lf 7231790287708884205582) (lf 121510330785989) (lf 121510330785989)) (lf 974935) (lf 1080971125838446656))) (node (node (node (lf 4764803079) (lf 1008911879311720512) (lf 4764803079) (lf 4764803079)) (node (lf 93091568025198314593337364) (lf 98416223846420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610245099679) (lf 8191345245313766752282) (lf 122610245099679) (lf 122610245099679)) (lf 3326217)) (node (node (lf 810731505810817156) (lf 8264916056523206393896) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723839311925) (lf 639585922467348488) (lf 68723839311925) (lf 68723839311925)) (node (lf 7584129065) (lf 1071965571556163654) (lf 7584129065) (lf 7584129065)) (lf 3162463)) (node (node (lf 105014032031887) (lf 7822284277342989189172) (lf 105014032031887) (lf 105014032031887)) (node (lf 98530627489893313900199942) (lf 81372450553868) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584211053) (lf 878300894658461736)) (node (node (lf 466985) (lf 74770213339144) (lf 466985) (lf 466985)) (node (lf 12618104422856248573974) (lf 990869991937769486) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17114816731) (lf 1008922877850550356))) (node (node (node (lf 9740205152082650513412) (lf 1117015862554853472) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1515671) (lf 103366106546236) (lf 1515671) (lf 1515671)) (node (lf 6913040483) (lf 8191237164420267802660) (lf 6913040483) (lf 6913040483)) (lf 3244315)) (node (node (lf 14429708439) (lf 1026913080728682536) (lf 14429708439) (lf 14429708439)) (node (lf 1135012671898681516) (lf 8781343808202534502408) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 16846266603) (lf 3359091)) (node (node (lf 794689) (lf 9371954901322555981888) (lf 794689) (lf 794689)) (node (lf 1925339) (lf 1071946878649925644) (lf 1925339) (lf 1925339)) (lf 2007251) (lf 1035935128222482476)) (node (node (lf 1417261) (lf 1112518859460280328) (lf 1417261) (lf 1417261)) (node (lf 15101239449) (lf 7305757411287486660628) (lf 15101239449) (lf 15101239449)) (lf 139104664527069) (lf 1080987068958376032)))) (node (node (node (node (lf 1335429) (lf 774702708455473176) (lf 1335429) (lf 1335429)) (node (lf 16040583343) (lf 129754385448972) (lf 16040583343) (lf 16040583343)) (node (lf 14698569883) (lf 8707863083279293595668) (lf 14698569883) (lf 14698569883)) (lf 70927023841377)) (node (node (lf 9961593105863866925062) (lf 8855301930079440338968) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12416622745) (lf 135804451029084) (lf 12416622745) (lf 12416622745)) (node (lf 1099008066820260036) (lf 8781541995173441486908) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3522869)) (node (node (lf 119859250946194) (lf 9371981909726180720680) (lf 119859250946194) (lf 119859250946194)) (node (lf 8657575997) (lf 8781541966586139164680) (lf 8657575997) (lf 8657575997)) (lf 139104127590573) (lf 13087408200)) (node (node (lf 125905692598437) (lf 1144039658134208584) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698569875) (lf 999920069864292364) (lf 14698569875) (lf 14698569875)) (lf 16712114405) (lf 954870335869190202))) (node (node (node (lf 4630618117) (lf 94567664255020) (lf 4630618117) (lf 4630618117)) (node (lf 1369155863667130412) (lf 806234503185203220) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1826911) (lf 8191201130125690634266) (lf 1826911) (lf 1826911)) (lf 70926620958785)) (node (node (lf 14161191059) (lf 8855301933377975222302) (lf 14161191059) (lf 14161191059)) (node (lf 16845856923) (lf 1062924286097981448) (lf 16845856923) (lf 16845856923)) (node (lf 7584145509) (lf 990899678751719492) (lf 7584145509) (lf 7584145509)) (lf 3293511)) (node (node (lf 761917) (lf 8855446056262632734764) (lf 761917) (lf 761917)) (node (lf 55531042054213) (lf 1062927584632881164) (lf 55531042054213) (lf 55531042054213)) (lf 132507192058031) (lf 1080971123154092056)) (node (node (lf 11342766215) (lf 9298276029010826690656) (lf 11342766215) (lf 11342766215)) (node (lf 16443482325) (lf 7231817309306648477710) (lf 16443482325) (lf 16443482325)) (lf 2023639) (lf 116561319460936))) (node (node (node (lf 10134560903) (lf 1116998270368809024) (lf 10134560903) (lf 10134560903)) (node (lf 101716973625493) (lf 1112510064575086618) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008928926708973726) (lf 8707863086577828479002) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3260685)) (node (node (lf 954862087049461892) (lf 7084360464600666636328) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 139101174472891) (lf 7231790284410349322248) (lf 139101174472891) (lf 139101174472891)) (node (lf 8121098313) (lf 8781713149551467921500) (lf 8121098313) (lf 8121098313)) (lf 3342687)) (node (node (lf 122608365592719) (lf 1080969471201968192) (lf 122608365592719) (lf 122608365592719)) (node (lf 126457193447558) (lf 891797393312530444) (lf 126457193447558) (lf 126457193447558)) (lf 8657969261) (lf 1008913530189774888)) (node (node (lf 828755251310133384) (lf 806225706286743560) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14967038103) (lf 7305604288900155785236) (lf 14967038103) (lf 14967038103)) (lf 9372081034554964132026) (lf 1117009268907638868))) (node (node (node (lf 92919001325703) (lf 1144039659342381156) (lf 92919001325703) (lf 92919001325703)) (node (lf 1466519) (lf 990899682174271556) (lf 1466519) (lf 1466519)) (node (lf 15772475619) (lf 8707755005684329529380) (lf 15772475619) (lf 15772475619)) (lf 3178785)) (node (node (lf 1677893641) (lf 1134999473396187176) (lf 1677893641) (lf 1677893641)) (node (lf 4228341791) (lf 8191093033839028895752) (lf 4228341791) (lf 4228341791)) (lf 1958123) (lf 3252619)) (node (node (lf 11208532131) (lf 9298239982621621616704) (lf 11208532131) (lf 11208532131)) (node (lf 5302181903) (lf 990895278289027084) (lf 5302181903) (lf 5302181903)) (lf 2023635) (lf 1008913530592428078)) (node (node (lf 4094009357) (lf 98415820259340) (lf 4094009357) (lf 4094009357)) (node (lf 123159665344664) (lf 8781496937186935144468) (lf 123159665344664) (lf 123159665344664)) (lf 1139548161054703836) (lf 1035953271707844708)))) (node (node (node (node (lf 1597575) (lf 1026907586123563038) (lf 1597575) (lf 1597575)) (node (lf 1071961176664227982) (lf 12013535244) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725987057749) (lf 1062930884510711828) (lf 68725987057749) (lf 68725987057749)) (lf 70927023808577)) (node (node (lf 96217938927759) (lf 9298167903037351002136) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711688377) (lf 1071986465699643500) (lf 16711688377) (lf 16711688377)) (node (lf 9003074083391570215076) (lf 8781641074365243818044) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506487)) (node (node (lf 499739) (lf 9298275998224501112872) (lf 499739) (lf 499739)) (node (lf 106115624304824) (lf 8781641045777941495816) (lf 106115624304824) (lf 106115624304824)) (lf 1135037413930598572) (lf 125357412974692)) (node (node (lf 6641602578041397330052) (lf 1117024657037197384) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 51132995510293) (lf 1062971565098647564) (lf 51132995510293) (lf 51132995510293)) (lf 16980549845) (lf 1116999922454822970))) (node (node (node (lf 10000343173) (lf 1080958478233501740) (lf 10000343173) (lf 10000343173)) (node (lf 483379) (lf 1112496870032703508) (lf 483379) (lf 483379)) (node (lf 105785658228184424664121374) (lf 8117450182627737239578) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3252619)) (node (node (lf 1220629) (lf 1144001175227007006) (lf 1220629) (lf 1220629)) (node (lf 35738222026797) (lf 5682236760618164142088) (lf 35738222026797) (lf 35738222026797)) (node (lf 8121098343) (lf 1062957272789778500) (lf 8121098343) (lf 8121098343)) (lf 3293515)) (node (node (lf 6241624077) (lf 7822284274044454305838) (lf 6241624077) (lf 6241624077)) (node (lf 11953940565910645915652) (lf 738671705165299724) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 140203773452463) (lf 878300893987373086)) (node (node (lf 11745419399) (lf 9150621013826612281444) (lf 11745419399) (lf 11745419399)) (node (lf 16443416725) (lf 8117306060842591354894) (lf 16443416725) (lf 16443416725)) (lf 2056315) (lf 126456924258376))) (node (node (node (lf 11208351879) (lf 136349106503752) (lf 11208351879) (lf 11208351879)) (node (lf 134702322458773) (lf 882803944261713956) (lf 134702322458773) (lf 134702322458773)) (node (lf 70925010329693) (lf 1062934183045595162) (lf 70925010329693) (lf 70925010329693)) (lf 3211535)) (node (node (lf 5838725143) (lf 8412580081105698816040) (lf 5838725143) (lf 5838725143)) (node (lf 106115557138605) (lf 8781316786604770230280) (lf 106115557138605) (lf 106115557138605)) (node (lf 13282196226605658701864) (lf 1071986462277091436) (lf 13282196226605658701864) (lf 13282196226605658701864)) (lf 3195245)) (node (node (lf 999903581552459918) (lf 8265096213702441074752) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4899528713) (lf 1071941381091704844) (lf 4899528713) (lf 4899528713)) (lf 16175194349) (lf 1116999921246863400)) (node (node (lf 101166412497032) (lf 1112496869227397128) (lf 101166412497032) (lf 101166412497032)) (node (lf 9076798001593970114710) (lf 8781343814799604269076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889361469) (lf 1026938375871692886))) (node (node (node (lf 684626317392527492) (lf 1135043455203901560) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1368215) (lf 1112519962998456388) (lf 1368215) (lf 1368215)) (node (lf 6778806341) (lf 8707854084876131860516) (lf 6778806341) (lf 6778806341)) (lf 3227941)) (node (node (lf 10268893321) (lf 8855446054063609479208) (lf 10268893321) (lf 10268893321)) (node (lf 12953575599) (lf 7231970428395444469768) (lf 12953575599) (lf 12953575599)) (lf 68726792429613) (lf 3375485)) (node (node (lf 1859747) (lf 9372081002112122585152) (lf 1859747) (lf 1859747)) (node (lf 16175079569) (lf 103362683437068) (lf 16175079569) (lf 16175079569)) (lf 2056371) (lf 878304193998700596)) (node (node (lf 12684992677) (lf 135800021008396) (lf 12684992677) (lf 12684992677)) (node (lf 136354475966616) (lf 8191237155624174780436) (lf 136354475966616) (lf 136354475966616)) (lf 1139544861982818492) (lf 1144039662764933220))))) (node (node (node (node (node (lf 286725) (lf 1117024662070427760) (lf 286725) (lf 286725)) (node (lf 1433647) (lf 108863664209932) (lf 1433647) (lf 1433647)) (node (lf 14967087323) (lf 8707754996888236507156) (lf 14967087323) (lf 14967087323)) (lf 1148555360443678942)) (node (node (lf 106507) (lf 9150368770466037219352) (lf 106507) (lf 106507)) (node (lf 4362543157) (lf 108863664685126) (lf 4362543157) (lf 4362543157)) (node (lf 130307497681093) (lf 1062939680603734052) (lf 130307497681093) (lf 130307497681093)) (lf 3244337)) (node (node (lf 828746454143238280) (lf 8855464068462118993960) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325179) (lf 8191237149027105013768) (lf 17114325179) (lf 17114325179)) (lf 132507057873125) (lf 3277185)) (node (node (lf 55528894341157) (lf 1026943867054456904) (lf 55528894341157) (lf 55528894341157)) (node (lf 16107962512) (lf 1071964470836232204) (lf 16107962512) (lf 16107962512)) (lf 2007157) (lf 1035935128759353396))) (node (node (node (lf 1089541) (lf 1026913083681701928) (lf 1089541) (lf 1089541)) (node (lf 7583686697) (lf 990890333842407438) (lf 7583686697) (lf 7583686697)) (node (lf 123709890978005) (lf 8191093043734633545754) (lf 123709890978005) (lf 123709890978005)) (lf 70926889590881)) (node (node (lf 95668115988614) (lf 9372080980121890029592) (lf 95668115988614) (lf 95668115988614)) (node (lf 94905178124558541550665754) (lf 693629111150673928) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 127008828350631) (lf 8191246189211708604484) (lf 127008828350631) (lf 127008828350631)) (lf 3195205)) (node (node (lf 4093861901) (lf 8412580083304722071596) (lf 4093861901) (lf 4093861901)) (node (lf 565315) (lf 693632409685573644) (lf 565315) (lf 565315)) (lf 110620845065368920025317422) (lf 139651064135806)) (node (node (lf 8412526040113757855876) (lf 1144052852273938504) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14832804051) (lf 130850474541068) (lf 14832804051) (lf 14832804051)) (lf 9298276040562678857908) (lf 1008913531800387648))) (node (node (node (lf 13221798021) (lf 1035930178541109306) (lf 13221798021) (lf 13221798021)) (node (lf 1482805) (lf 1112518860265586708) (lf 1482805) (lf 1482805)) (node (lf 123710025162911) (lf 8117459189826991996954) (lf 123710025162911) (lf 123710025162911)) (lf 3211529)) (node (node (lf 99516071190675) (lf 9371972897029367824414) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723570860085) (lf 8190993954647226564616) (lf 68723570860085) (lf 68723570860085)) (node (lf 6912811049) (lf 8781650087062056714310) (lf 6912811049) (lf 6912811049)) (lf 3408215)) (node (node (lf 52228882915343) (lf 9150593962542034059310) (lf 52228882915343) (lf 52228882915343)) (node (lf 1026937276495052932) (lf 999880487445102604) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1974385) (lf 1080971123556745246)) (node (node (lf 2751766537) (lf 9372063014101892137072) (lf 2751766537) (lf 2751766537)) (node (lf 1761367) (lf 8117459183229922230286) (lf 1761367) (lf 1761367)) (lf 16980599003) (lf 139646433034307))) (node (node (node (lf 40134926082057) (lf 1144030863249358932) (lf 40134926082057) (lf 40134926082057)) (node (lf 1515699) (lf 891816092325429308) (lf 1515699) (lf 1515699)) (node (lf 15101321437) (lf 846766898489557028) (lf 15101321437) (lf 15101321437)) (lf 3375385)) (node (node (lf 10671546515) (lf 9371810772940340330536) (lf 10671546515) (lf 10671546515)) (node (lf 1135012671898730676) (lf 8117261021547782684680) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 8255283307) (lf 3285391)) (node (node (lf 6509813785) (lf 8855446067257749012544) (lf 6509813785) (lf 6509813785)) (node (lf 12175328519692063621130) (lf 990882084149297164) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2023669) (lf 878307491996762156)) (node (node (lf 128655344124076) (lf 999897532694511624) (lf 128655344124076) (lf 128655344124076)) (node (lf 15101255833) (lf 8707601874500905631764) (lf 15101255833) (lf 15101255833)) (lf 139105067180253) (lf 1144031966183538774)))) (node (node (node (node (lf 548899) (lf 1144050657881211000) (lf 548899) (lf 548899)) (node (lf 11745419407) (lf 135804450734092) (lf 11745419407) (lf 11745419407)) (node (lf 14967070931) (lf 8707854076080038838292) (lf 14967070931) (lf 14967070931)) (lf 9408965512754617893054)) (node (node (lf 1171471) (lf 810731500642664472) (lf 1171471) (lf 1171471)) (node (lf 4362543129) (lf 1112518865097424988) (lf 4362543129) (lf 4362543129)) (node (lf 134706081079461) (lf 8781532987974186729532) (lf 134706081079461) (lf 134706081079461)) (lf 3375413)) (node (node (lf 102265185853586) (lf 8855473075661373751336) (lf 102265185853586) (lf 102265185853586)) (node (lf 1581121) (lf 8117459179931387346952) (lf 1581121) (lf 1581121)) (lf 139104396091621) (lf 107213659177000)) (node (node (lf 88255274414894044227608580) (lf 1035953265466703944) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14295916691) (lf 1062958370958917644) (lf 14295916691) (lf 14295916691)) (lf 7852564533) (lf 1144021519816441908))) (node (node (node (lf 4630585349) (lf 1134999474738790440) (lf 4630585349) (lf 4630585349)) (node (lf 7583834153) (lf 1071955127135223822) (lf 7583834153) (lf 7583834153)) (node (lf 138553499295962) (lf 7231970438291049119770) (lf 138553499295962) (lf 138553499295962)) (lf 70926889394241)) (node (node (lf 1812111379) (lf 8412526032412612132894) (lf 1812111379) (lf 1812111379)) (node (lf 16845873339) (lf 891787497707765768) (lf 16845873339) (lf 16845873339)) (node (lf 1108012517094375590) (lf 8191345268403510935620) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3162439)) (node (node (lf 761877) (lf 8265096202707324796972) (lf 761877) (lf 761877)) (node (lf 1728707) (lf 891790796242665484) (lf 1728707) (lf 1728707)) (lf 140203907735787) (lf 1008913529116033048)) (node (node (lf 6912598055) (lf 9150666047623862812768) (lf 6912598055) (lf 6912598055)) (node (lf 121510330785941) (lf 7305577264003856629774) (lf 121510330785941) (lf 121510330785941)) (lf 2040055) (lf 1116999922857476160))) (node (node (node (lf 1543626759) (lf 1026926277821235264) (lf 1543626759) (lf 1543626759)) (node (lf 93091568007182266614972436) (lf 135799619190804) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 140202699612319) (lf 8707854079378573721626) (lf 140202699612319) (lf 140202699612319)) (lf 3178765)) (node (node (lf 954846693886673028) (lf 8412490009113151242280) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 68723839311917) (lf 5682263782215928414216) (lf 68723839311917) (lf 68723839311917)) (node (lf 8121000009) (lf 8707863122861712195676) (lf 8121000009) (lf 8121000009)) (lf 3211615)) (node (node (lf 122606218076303) (lf 1144013269854912564) (lf 122606218076303) (lf 122606218076303)) (node (lf 98531217785703672605851654) (lf 738675003700232204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8657969263) (lf 878307491728326696)) (node (node (lf 335881) (lf 98415417589768) (lf 335881) (lf 335881)) (node (lf 14967038163) (lf 1062927585975828494) (lf 14967038163) (lf 14967038163)) (lf 17114816699) (lf 1026937276360065108))) (node (node (node (lf 79791760605869319544422404) (lf 1135030261064368224) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2023609) (lf 135802303545404) (lf 2023609) (lf 2023609)) (node (lf 7181475939) (lf 8707745998485074772004) (lf 7181475939) (lf 7181475939)) (lf 3277083)) (node (node (lf 14429642887) (lf 1035920280117641256) (lf 14429642887) (lf 14429642887)) (node (lf 4362592315) (lf 693629117995892744) (lf 4362592315) (lf 4362592315)) (lf 1941739) (lf 3391859)) (node (node (lf 1297089473536049176) (lf 8855464081656258527296) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 15705260226) (lf 90168543707148) (lf 15705260226) (lf 15705260226)) (lf 2007219) (lf 1080971124496269356)) (node (node (lf 4094009381) (lf 1112519958971924488) (lf 4094009381) (lf 4094009381)) (node (lf 16711852185) (lf 8117414150532183326740) (lf 16711852185) (lf 16711852185)) (lf 139104664527037) (lf 1117015865977405536)))) (node (node (node (node (lf 1597573) (lf 864774701003046936) (lf 1597573) (lf 1597573)) (node (lf 16040452239) (lf 135805524606988) (lf 16040452239) (lf 16040452239)) (node (lf 16846119067) (lf 8781650059574266019860) (lf 16846119067) (lf 16846119067)) (lf 70927023841345)) (node (node (lf 9961593105864873598986) (lf 9298023787849274884120) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16711622837) (lf 1062971569863491678) (lf 16711622837) (lf 16711622837)) (node (lf 1099008066820260004) (lf 891816088902877244) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359031)) (node (node (lf 981886983952621714) (lf 9150666016837537234984) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 532537) (lf 891787501600555016) (lf 532537) (lf 532537)) (lf 1135039063399416036) (lf 116561319952468)) (node (node (lf 125906229469349) (lf 1080990361923141704) (lf 125906229469349) (lf 125906229469349)) (node (lf 8043744303020015894674) (lf 1062970465587003404) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712114389) (lf 1008913531397734458))) (node (node (node (lf 2483200005) (lf 1008900884195442732) (lf 2483200005) (lf 2483200005)) (node (lf 1369155863667130408) (lf 1112479277846396948) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 53332690001951) (lf 8707709964190497603610) (lf 53332690001951) (lf 53332690001951)) (lf 70926084087873)) (node (node (lf 10403111059) (lf 9150449838557864919070) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150620029082) (lf 1071931485486940168) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8121016421) (lf 8707863109667572662340) (lf 8121016421) (lf 8121016421)) (lf 3162443)) (node (node (lf 4093812749) (lf 9298167914032467279916) (lf 4093812749) (lf 4093812749)) (node (lf 11953940565910847266882) (lf 1071934784021839884) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 140203907735727) (lf 1116999920173121560)) (node (node (lf 15503532199) (lf 9372063005305799114848) (lf 15503532199) (lf 15503532199)) (node (lf 14832803989) (lf 7305604285601620901902) (lf 14832803989) (lf 14832803989)) (lf 2039929) (lf 117660831105096))) (node (node (node (lf 11208302727) (lf 1135012668878323776) (lf 11208302727) (lf 11208302727)) (node (lf 103915996881045) (lf 1062947928685772826) (lf 103915996881045) (lf 103915996881045)) (node (lf 1144037465621479582) (lf 8781650062872800903194) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3293453)) (node (node (lf 954862087250813060) (lf 864783492264230952) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916399665325) (lf 7305577260705321746440) (lf 103916399665325) (lf 103916399665325)) (node (lf 8121098281) (lf 1062970466929311836) (lf 8121098281) (lf 8121098281)) (lf 3514795)) (node (node (lf 855771350710796430) (lf 1116998268757803072) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1035945575395639430) (lf 990876586591076364) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 925805) (lf 1026927928699289640)) (node (node (lf 101166412513444) (lf 806234502379896840) (lf 101166412513444) (lf 101166412513444)) (node (lf 14430036119) (lf 8117261028144852451348) (lf 14430036119) (lf 14430036119)) (lf 2072701) (lf 1135023667417153620))) (node (node (node (lf 84122371432581) (lf 1117024658647875696) (lf 84122371432581) (lf 84122371432581)) (node (lf 1564839) (lf 999906881429028932) (lf 1564839) (lf 1564839)) (node (lf 15504007331) (lf 8781541981979301953572) (lf 15504007331) (lf 15504007331)) (lf 3277089)) (node (node (lf 10330428896601853558792) (lf 1144006672785145896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8523341883) (lf 8707601867903835865096) (lf 8523341883) (lf 8523341883)) (lf 1925347) (lf 3449251)) (node (node (lf 1351843) (lf 9372026958916594040896) (lf 1351843) (lf 1351843)) (node (lf 7449862223) (lf 999902477677985804) (lf 7449862223) (lf 7449862223)) (lf 2023603) (lf 1026927929101942830)) (node (node (lf 7315365933) (lf 135799215603724) (lf 7315365933) (lf 7315365933)) (node (lf 1117015867253227672) (lf 846758102396534804) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 1139548161054703804) (lf 1080989267981631588)))) (node (node (node (node (lf 1335443) (lf 774711504548495400) (lf 1335443) (lf 1335443)) (node (lf 3154485289) (lf 16576937996) (lf 3154485289) (lf 3154485289)) (node (lf 6510321749) (lf 1071938083765469204) (lf 6510321749) (lf 6510321749)) (lf 70927023743073)) (node (node (lf 783713206245908614) (lf 9371954879332323426328) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416524441) (lf 129754385612908) (lf 12416524441) (lf 12416524441)) (node (lf 1099008066820014244) (lf 990895280705208380) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359035)) (node (node (lf 761883) (lf 9372062974519473537064) (lf 761883) (lf 761883)) (node (lf 106115624304824) (lf 990866693402886152) (lf 106115624304824) (lf 106115624304824)) (lf 1135039063399366828) (lf 126456924602470)) (node (node (lf 8412526040113757855906) (lf 1135039055815114824) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 64327135043605) (lf 1071978764487606284) (lf 64327135043605) (lf 64327135043605)) (lf 16980549813) (lf 1144021520219095098))) (node (node (node (lf 11074084997) (lf 1116987275252531244) (lf 11074084997) (lf 11074084997)) (node (lf 1482931) (lf 990890334245060628) (lf 1482931) (lf 1482931)) (node (lf 123710025195735) (lf 8191237158922709663770) (lf 123710025195735) (lf 123710025195735)) (lf 3318163)) (node (node (lf 3556974613) (lf 8412724190796216795166) (lf 3556974613) (lf 3556974613)) (node (lf 4362575931) (lf 6051171642093026263048) (lf 4362575931) (lf 4362575931)) (node (lf 7584145481) (lf 1071964472044535876) (lf 7584145481) (lf 7584145481)) (lf 3342667)) (node (node (lf 1302559) (lf 8265006131814288850990) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 846758097832804364) (lf 125908377182341) (lf 125908377182341)) (lf 1144046262788374758) (lf 878307491057238046)) (node (node (lf 15503581351) (lf 9150666049822886068324) (lf 15503581351) (lf 15503581351)) (node (lf 121510330671253) (lf 8117414147233648443406) (lf 121510330671253) (lf 121510330671253)) (lf 8523849851) (lf 131954482479176))) (node (node (node (lf 13355835527) (lf 138548129792072) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424759972) (lf 1112510065246175268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510338141) (lf 7231970443788607258660) (lf 6510338141) (lf 6510338141)) (lf 3244303)) (node (node (lf 10268893331) (lf 8486367057400671240232) (lf 10268893331) (lf 10268893331)) (node (lf 139101174472885) (lf 666607520231620616) (lf 139101174472885) (lf 139101174472885)) (lf 13282160192310947151912) (lf 3244397)) (node (node (lf 999903581552427150) (lf 8855392024062220468288) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4899512329) (lf 84670985486348) (lf 4899512329) (lf 4899512329)) (lf 16175186156) (lf 1135014319756378152)) (node (node (lf 12550791341) (lf 990866690986631176) (lf 12550791341) (lf 12550791341)) (node (lf 15101255893) (lf 6936714443421567451156) (lf 15101255893) (lf 15101255893)) (lf 68727329366077) (lf 1035945575126450262))) (node (node (node (lf 756683911430455428) (lf 1144050654458658936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2023591) (lf 107764153057348) (lf 2023591) (lf 2023591)) (node (lf 7315693637) (lf 8781641061171104284708) (lf 7315693637) (lf 7315693637)) (lf 3309861)) (node (node (lf 101715094446217) (lf 9150593959243499175976) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575583) (lf 8117414143935113560072) (lf 12953575583) (lf 12953575583)) (lf 13429788193594314408036) (lf 3416479)) (node (node (lf 1351717) (lf 1035944469373550664) (lf 1351717) (lf 1351717)) (node (lf 1966304) (lf 891820483057057804) (lf 1966304) (lf 1966304)) (lf 1859795) (lf 878307492533633076)) (node (node (lf 15906218149) (lf 98417296834572) (lf 15906218149) (lf 15906218149)) (node (lf 1794139) (lf 8707745989688981749780) (lf 1794139) (lf 1794139)) (lf 2089087) (lf 1080990367493259366))))) (node (node (node (node (node (lf 548869) (lf 1135039060579942512) (lf 548869) (lf 548869)) (node (lf 3154436111) (lf 135802974158860) (lf 3154436111) (lf 3154436111)) (node (lf 14832853203) (lf 8781541973183208931348) (lf 14832853203) (lf 14832853203)) (lf 1148555360443678910)) (node (node (lf 122891) (lf 9297942723055982067736) (lf 122891) (lf 122891)) (node (lf 3825639465) (lf 135802974634054) (lf 3825639465) (lf 3825639465)) (node (lf 130307497681061) (lf 7305793462074738245692) (lf 130307497681061) (lf 130307497681061)) (lf 3260721)) (node (node (lf 3959676955) (lf 9150611973642008690728) (lf 3959676955) (lf 3959676955)) (node (lf 12819226783) (lf 8707745983091911983112) (lf 12819226783) (lf 12819226783)) (lf 139104396091627) (lf 3309953)) (node (node (lf 88253503491431971867082756) (lf 1117015860944044104) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5839167571) (lf 107760730013708) (lf 5839167571) (lf 5839167571)) (lf 8389566565) (lf 1080971125033140276))) (node (node (node (lf 872488965) (lf 1035920282936459304) (lf 872488965) (lf 872488965)) (node (lf 4362444841) (lf 1112510063769780238) (lf 4362444841) (lf 4362444841)) (node (lf 139103322218709) (lf 8707601877799440515098) (lf 139103322218709) (lf 139103322218709)) (lf 70926889590849)) (node (node (lf 9731956873) (lf 756691603649003550) (lf 9731956873) (lf 9731956873)) (node (lf 12819341499) (lf 738665108095467528) (lf 12819341499) (lf 12819341499)) (node (lf 131407143297191) (lf 8707755023276515573828) (lf 131407143297191) (lf 131407143297191)) (lf 3227973)) (node (node (lf 6241345549) (lf 1026915279751938092) (lf 6241345549) (lf 6241345549)) (node (lf 581699) (lf 738668406630367244) (lf 581699) (lf 581699)) (lf 110621361578709332567638062) (lf 878307490654584856)) (node (node (lf 1368103) (lf 8412724220483030745172) (lf 1368103) (lf 1368103)) (node (lf 14295916741) (lf 5682263785514463297550) (lf 14295916741) (lf 14295916741)) (lf 1040503) (lf 1026927930309902400))) (node (node (node (lf 1105927) (lf 105562780532800) (lf 1105927) (lf 1105927)) (node (lf 33538661720085) (lf 1071955127537877012) (lf 33538661720085) (lf 33538661720085)) (node (lf 140202833862815) (lf 8191246166121964421146) (lf 140202833862815) (lf 140202833862815)) (lf 3227913)) (node (node (lf 99516071190661) (lf 7084324435803647606824) (lf 99516071190661) (lf 99516071190661)) (node (lf 35738221977645) (lf 8707502788712033533960) (lf 35738221977645) (lf 35738221977645)) (node (lf 8121098341) (lf 8781713137456840015942) (lf 8121098341) (lf 8121098341)) (lf 3490135)) (node (node (lf 87421577519247) (lf 9298167915131978907694) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630279) (lf 1062930883167813644) (lf 1630279) (lf 1630279)) (lf 7584211053) (lf 1116999920575774750)) (node (node (lf 335909) (lf 9372081028500401651824) (lf 335909) (lf 335909)) (node (lf 12618104422856248672278) (lf 8707854072781503954958) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980598971) (lf 139651063988296))) (node (node (node (lf 9740061028098481635332) (lf 1026938372449140822) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1564857) (lf 990895284127760444) (lf 1564857) (lf 1564857)) (node (lf 1843423) (lf 7305793448880598712356) (lf 1843423) (lf 1843423)) (lf 3408153)) (node (node (lf 14429642899) (lf 954855485617012776) (lf 14429642899) (lf 14429642899)) (node (lf 1135012671898730668) (lf 8191047997842755108872) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 16040960235) (lf 3309935)) (node (node (lf 6510092319) (lf 9150593972437638709312) (lf 6510092319) (lf 6510092319)) (node (lf 1794243) (lf 999889283538255884) (lf 1794243) (lf 1794243)) (lf 2056437) (lf 107213927022636)) (node (node (lf 128655344107682) (lf 1112511162878771208) (lf 128655344107682) (lf 128655344107682)) (node (lf 16711868569) (lf 8781388850795878055956) (lf 16711868569) (lf 16711868569)) (lf 139105067180221) (lf 1026943873429831776)))) (node (node (node (node (lf 1106053) (lf 1144052856904466556) (lf 1106053) (lf 1106053)) (node (lf 16040452263) (lf 122057803939852) (lf 16040452263) (lf 16040452263)) (node (lf 16846151899) (lf 8781641052375011262484) (lf 16846151899) (lf 16846151899)) (lf 70927023841401)) (node (node (lf 9961448981879698046982) (lf 7822284261949826400280) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12953526453) (lf 1071977669606621276) (lf 12953526453) (lf 12953526453)) (node (lf 130307497435301) (lf 882808889648119868) (lf 130307497435301) (lf 130307497435301)) (lf 3424565)) (node (node (lf 119857371898002) (lf 9150620980841263448104) (lf 119857371898002) (lf 119857371898002)) (node (lf 532541) (lf 8191246156226359771144) (lf 532541) (lf 532541)) (lf 132507057823917) (lf 107213927612460)) (node (node (lf 99517145063587) (lf 1080989262411497544) (lf 99517145063587) (lf 99517145063587)) (node (lf 14698602707) (lf 1071965570347876364) (lf 14698602707) (lf 14698602707)) (lf 7852433461) (lf 878307492936286266))) (node (node (node (lf 1409392645) (lf 1144006673993547816) (lf 1409392645) (lf 1409392645)) (node (lf 1369129474180087848) (lf 98415821193230) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 138553297944788) (lf 7305757414586021543962) (lf 138553297944788) (lf 138553297944788)) (lf 70926621089889)) (node (node (lf 10134659219) (lf 864777994706092062) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393243) (lf 990866690986311688) (lf 138001394393243) (lf 138001394393243)) (node (lf 1108016365720617126) (lf 8707854102468317904964) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3211591)) (node (node (lf 499725) (lf 9298113870836938735660) (lf 499725) (lf 499725)) (node (lf 1859779) (lf 990869989521211404) (lf 1859779) (lf 1859779)) (lf 132507192090799) (lf 1026927927625547800)) (node (node (lf 11342766243) (lf 9298240000213807661152) (lf 11342766243) (lf 11342766243)) (node (lf 117112149942421) (lf 8117234003248553295886) (lf 117112149942421) (lf 117112149942421)) (lf 2089207) (lf 1135014321366990912))) (node (node (node (lf 4764852231) (lf 1035933477075992640) (lf 4764852231) (lf 4764852231)) (node (lf 103916265447589) (lf 846775146571595802) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202699579551) (lf 8781641055673546145818) (lf 140202699579551) (lf 140202699579551)) (lf 3195149)) (node (node (lf 954862087250813074) (lf 7084333443002902364200) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106115557187765) (lf 6051198663690790535176) (lf 106115557187765) (lf 106115557187765)) (node (lf 8120999977) (lf 8781650099156684619868) (lf 8120999977) (lf 8120999977)) (lf 3277151)) (node (node (lf 122608365592731) (lf 1144016568389795898) (lf 122608365592731) (lf 122608365592731)) (node (lf 126458200121538) (lf 846761396367736844) (lf 126458200121538) (lf 126458200121538)) (lf 925807) (lf 107213658587176)) (node (node (lf 92919941079177) (lf 74774776741896) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430134471) (lf 6051225691885624573972) (lf 14430134471) (lf 14430134471)) (lf 16846250171) (lf 1035944475614822484))) (node (node (node (lf 9740205152083657170950) (lf 1144037460319125600) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1564851) (lf 891820490371940420) (lf 1564851) (lf 1564851)) (node (lf 15504023779) (lf 8781532974780047196196) (lf 15504023779) (lf 15504023779)) (lf 3293467)) (node (node (lf 7895918115861830975622) (lf 1080956277062434856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592303) (lf 6936714436824497684488) (lf 4362592303) (lf 4362592303)) (lf 16040943843) (lf 3506547)) (node (node (lf 1335331) (lf 8855473088855513284672) (lf 1335331) (lf 1335331)) (node (lf 6375989319) (lf 882808885621522444) (lf 6375989319) (lf 6375989319)) (lf 2056439) (lf 1116999921515298860)) (node (node (lf 3020201997) (lf 98415418540040) (lf 3020201997) (lf 3020201997)) (node (lf 16711950489) (lf 8191201126827155750932) (lf 16711950489) (lf 16711950489)) (lf 139104664395965) (lf 1135030264486920288)))) (node (node (node (node (lf 1204359) (lf 86871082860574) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 130853897093132) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029675162) (lf 999880489727410196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70927023808625)) (node (node (lf 87420906365063) (lf 9371810764144247308312) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953526441) (lf 1071978769118249054) (lf 12953526441) (lf 12953526441)) (node (lf 1062975421309026468) (lf 8191345264005464424508) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408183)) (node (node (lf 221205) (lf 9298239969427482083368) (lf 221205) (lf 221205)) (node (lf 1056833) (lf 8191345235418162102280) (lf 1056833) (lf 1056833)) (lf 1080994218402152620) (lf 117660831580246)) (node (node (lf 125905424130181) (lf 1117019159478976584) (lf 125905424130181) (lf 125905424130181)) (node (lf 1744981) (lf 1071977664975962124) (lf 1744981) (lf 1744981)) (lf 16712114357) (lf 1026927929907249210))) (node (node (node (lf 4630683653) (lf 1026915282704957484) (lf 4630683653) (lf 4630683653)) (node (lf 1369155863667114024) (lf 846775146168942612) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 69825364418591) (lf 8781496940485470027802) (lf 69825364418591) (lf 69825364418591)) (lf 116061638510497148122693696)) (node (node (lf 14161240211) (lf 1008893184392626206) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 74775380721672) (lf 1548349) (lf 1548349)) (node (lf 6913040457) (lf 999906878006476868) (lf 6913040457) (lf 6913040457)) (lf 3195211)) (node (node (lf 6241296397) (lf 8855464070661142249516) (lf 6241296397) (lf 6241296397)) (node (lf 11953868501719538221060) (lf 78073915621388) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 131407411994799) (lf 1135014318682636312)) (node (node (lf 11745419427) (lf 9372081019704308629600) (lf 11745419427) (lf 11745419427)) (node (lf 16443416773) (lf 8117261024846317568014) (lf 16443416773) (lf 16443416773)) (lf 16712114361) (lf 123158389325896))) (node (node (node (lf 13355786375) (lf 1144019868133081152) (lf 13355786375) (lf 13355786375)) (node (lf 134702859460773) (lf 98416626499610) (lf 134702859460773) (lf 134702859460773)) (node (lf 1144037465621446814) (lf 999883788262293530) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3326221)) (node (node (lf 2080579607) (lf 7822284270745919422504) (lf 2080579607) (lf 2080579607)) (node (lf 139100906021045) (lf 8117233999950018412552) (lf 139100906021045) (lf 139100906021045)) (node (lf 7583899689) (lf 1071977666184069212) (lf 7583899689) (lf 7583899689)) (lf 3309929)) (node (node (lf 999886538786652302) (lf 1135012667535720512) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4899528773) (lf 999883785980035084) (lf 4899528773) (lf 4899528773)) (lf 8657969261) (lf 1035935127954047016)) (node (node (lf 92919873962120) (lf 846775145363636232) (lf 92919873962120) (lf 92919873962120)) (node (lf 122609976631495) (lf 8191048004439824875540) (lf 122609976631495) (lf 122609976631495)) (lf 70926889492573) (lf 1144030866671910996))) (node (node (node (lf 92919001391241) (lf 1135039057157390448) (lf 92919001391241) (lf 92919001391241)) (node (lf 1564823) (lf 1062957276212330564) (lf 1564823) (lf 1564823)) (node (lf 8634112179769926238370) (lf 891802894763343908) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178789)) (node (node (lf 84122774184073) (lf 8412724196293774934056) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228243487) (lf 8781388844198808289288) (lf 4228243487) (lf 4228243487)) (lf 2056427) (lf 3187075)) (node (node (lf 15235063971) (lf 9298276011418640646208) (lf 15235063971) (lf 15235063971)) (node (lf 6375989263) (lf 1062952873400696844) (lf 6375989263) (lf 6375989263)) (lf 2056419) (lf 1080971124630487086)) (node (node (lf 7315234829) (lf 98416222961676) (lf 7315234829) (lf 7315234829)) (node (lf 136353804877976) (lf 7305793440084505690132) (lf 136353804877976) (lf 136353804877976)) (lf 1139548161054572732) (lf 1117018065000661092)))) (node (node (node (node (lf 1597587) (lf 864783497096069160) (lf 1597587) (lf 1597587)) (node (lf 4362461229) (lf 806225706689396750) (lf 4362461229) (lf 4362461229)) (node (lf 8389402717) (lf 6936714446720102334490) (lf 8389402717) (lf 8389402717)) (lf 70927023743041)) (node (node (lf 86871083442310) (lf 9150666008041444212760) (lf 86871083442310) (lf 86871083442310)) (node (lf 16711622825) (lf 135805658988654) (lf 16711622825) (lf 16711622825)) (node (lf 1892455) (lf 1062952874743267388) (lf 1892455) (lf 1892455)) (lf 3440955)) (node (node (lf 1812111373) (lf 9372080988917983051816) (lf 1812111373) (lf 1812111373)) (node (lf 12953567420) (lf 1062924287440945160) (lf 12953567420) (lf 12953567420)) (lf 1957999) (lf 131954482741360)) (node (node (lf 8412490009117514285188) (lf 1144046255204073544) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12544308438262509879316) (lf 122054381387788) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16443547861) (lf 107215269199936))) (node (node (node (lf 13221568645) (lf 1135001673762045996) (lf 13221568645) (lf 13221568645)) (node (lf 1532083) (lf 1112510064172433428) (lf 1532083) (lf 1532083)) (node (lf 140202833862875) (lf 8707745992987516633114) (lf 140202833862875) (lf 140202833862875)) (lf 3547567)) (node (node (lf 5704458261) (lf 8855464062964560855070) (lf 5704458261) (lf 5704458261)) (node (lf 68723839311931) (lf 6936615357632695353352) (lf 68723839311931) (lf 68723839311931)) (node (lf 7584145449) (lf 8707854103567829532742) (lf 7584145449) (lf 7584145449)) (lf 3391829)) (node (node (lf 2080595983) (lf 1144009971320029230) (lf 2080595983) (lf 2080595983)) (node (lf 125358554259650) (lf 882786895388639244) (lf 125358554259650) (lf 125358554259650)) (lf 1080995317913796782) (lf 107212987498526)) (node (node (lf 15503515783) (lf 9150666050922397696102) (lf 15503515783) (lf 15503515783)) (node (lf 134705007206549) (lf 8117450176030667472910) (lf 134705007206549) (lf 134705007206549)) (lf 8389615723) (lf 136352529055816))) (node (node (node (lf 13355901063) (lf 139647641436232) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424759956) (lf 1062947929356861476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8657838175) (lf 7305757420083579682852) (lf 8657838175) (lf 8657838175)) (lf 3260687)) (node (node (lf 10671562903) (lf 8855301938875533361192) (lf 10671562903) (lf 10671562903)) (node (lf 139101174472877) (lf 6051225685288554807304) (lf 139101174472877) (lf 139101174472877)) (lf 1925227) (lf 3260781)) (node (node (lf 253977) (lf 8855401031261475225664) (lf 253977) (lf 253977)) (node (lf 876623) (lf 846766893925957644) (lf 876623) (lf 876623)) (lf 1007733) (lf 1144021519011135528)) (node (node (lf 15772115117) (lf 990890333439754248) (lf 15772115117) (lf 15772115117)) (node (lf 16711868629) (lf 7231862348601457147924) (lf 16711868629) (lf 16711868629)) (lf 68726792364093) (lf 1080981571400237142))) (node (node (node (lf 756688309476966532) (lf 1144052853481914492) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 2023575) (lf 135802840416324) (lf 2023575) (lf 2023575)) (node (lf 7315693605) (lf 990882086565675044) (lf 7315693605) (lf 7315693605)) (lf 3326245)) (node (node (lf 10268876937) (lf 9298167911833444024360) (lf 10268876937) (lf 10268876937)) (node (lf 17114341567) (lf 8781496930589865377800) (lf 17114341567) (lf 17114341567)) (lf 13429734148749317144620) (lf 3539325)) (node (node (lf 29140078370853) (lf 1080980466318344264) (lf 29140078370853) (lf 29140078370853)) (node (lf 1835152) (lf 990899676335603724) (lf 1835152) (lf 1835152)) (lf 1859763) (lf 107214463893556)) (node (node (lf 15906349229) (lf 135802302988300) (lf 15906349229) (lf 15906349229)) (node (lf 6376104027) (lf 8781532965983954173972) (lf 6376104027) (lf 6376104027)) (lf 70927023726687) (lf 1117019164512288870))))))
set_option maxRecDepth 524288 in
private def p25189 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x90c05c425f847a097a256c5b1095933862d88ce0896316c425844a98b6212a266ec5b119b912ae2d884aa895f16c4257435186560d4223bc32f08ed0cfe194833e868b0ca41a2434386520d0a1edc5b307b515d62ba8dae9a7707f469d4e55872e10aa367c6e50d9d394e35286449c7f102471f4db3807a36ca373c6d10dcd39462ff8526868300fc19483b10681393e020819e9c9b171c0f34e4b80a601541404e498672391e69684fe8c971a843254083840a078a040c081001e020a722c329076201141a04cfd809636aa0d2c2630ac633f434b419d834a004c0ce421780b6085c0504e438716105a720c147050138fe20385828cd31be43344de189ea378271ec28100b608340524e3b8b2217d2712c329068130c6208814d1c492d3e6188b4f023a2dca618c119026230c271cc6450c9f1be43274e378326075a71ac3170bae2152719c32d06d938c6233884a9c5f119c1be4e2d865201141a14e2b9912175c6474e29804e37f2671c23f19c5389e3d287b10c321eb2712c10f1c47005c04f4e218b96182270fc5df0a01387601381cd0116348c11b4e1b923623fc30c891e9c33348c1194e1784220a0270ac051007601e2704c2fd1c12057215ac23f06060ad2709c12f023604cc5aa4e11842a0292707c857109618644294e0d847e0ad2705c21509e6078a704c26b0631381e18782329c0b13dc2c14e0382ea079a700c4f303c91a2e350868a87130e242c14dff83a203f403c4dfd839a3412376c6ed0ac537ee05880d29bf3005c08a4dcb8032067a68ec21509e6347236dc6db0df2372a6fbcded0b0537d6019847d0c7537ce30085829be3254c1bd88469b77006c1b64071829a36ea037c071000201ba6f7c175034137b619784f506d937a627b8de89bd70144053809e9bd313d42c14dc7842a371a278c4f109de160a68ec1e90032029235fc0330d7e022a370c329007e0d0a35fc6550da21b8468e46678cce1afa6f3c40f09e20db26f2c01f06d9378e20881109bc305ec0f44ddf865e160a6eec4051b85376e0ba81e09bb305d40cd4dd7852e0c6a6eac25301a1374e20881149ba3014405380a08caf1a8432b4dcf876210aa6e6c019014119d637286749b971a0c1194dc989e6369e0f48da703c9371e27985409b8b13cc0f4802106d9370e279836c9b8308546dfc4f30bf536f627981e89b7702c4208810e9b73009c0454db78b6616bc2284db582a60c240524db382ea008a6d8c47d0902320a6d7c2710afe12aa6d6c02d0902072436bc6d7067136ae013806a9b530aac088466d8dca19b26d3c175040536960ba81e89b47071c6944da183f605d40cf4d9f83ee36666cc808a9b3b0ee40664d9b848609040114d9999d61402693c027039a349a6cbc21501411a2636886889b2b1b443704d938a5a0db26a6c5af060a3532304c5af0c11364601f83448cb3196437b86428d7b1af41b246478de6191a6c7c65b1b1b1be436d4d8b85fe0c82152c23b020e0a926c4c26b04ce05522dcc5ad053e16e26c3c277064136166c1808a8d4b1be43524d838cae1a843554d818d621bcc32e4d7f81fe01ea347c6f50d1d1c06060824a8d3b1c0434e4d7d824e2f426bdc1b5095935e659f811917a135de5a4811917b535d606d8387079135ce2d685b89a8f16b46a34d7187a2114a6b7c3a50b0535b62cc850d0be535ae17e83209ad316b414f8d468d270c2429f463f8c7e1a4a125c2390495359e2d785c10c09359637e86be9aa316c46a84d638a2217e26b0c5990bed056e1da80d282af055c13b815a9abf166428684931abb15dc2f94d5b8b3a17da6acc4690855355e23784929aab16b42c98d5104d216e2375c5ad0b2e0a542dc46678dfa199a320c6410dd6158a6a9c6c30cc9354623784ac9a9f14c42574d4d8b9a182234ac6410d2a098a6a5c06515a60d5c56a4d49837a14cc2574d478b2216e26a2c5c10b05350e2d082609a8308fc2d785cd0b05097611e825c84c308f41304d3f81fe01fa361c7010d8534f62e086069a7713b42fdc17503c517e62fd85670bf112762bb8494892f16c40dc847509550c8e24b856909390c7e1918267063d34e647288d90c3223824d8c96b136218c44da4d3792e2270c30a89c49a6b02c40874d3385fe1822698c3d106a134be68f847d0daf1aa426e863d8c7a1b5a696c6dd0d4f1bcc35343cb8b560f2a1a9c32b06a5076e0da84ae83af075c13481da9a5706f423784aa9a5300c40f78d27811634961188d238c9e1be43414d0586b63412222c44502b134862aa8d1c9a3f0c9423e802d067118ee04586510c761a9c19c4d1d88fa13fa364c6e50d91346e0dc81b70a7d34662cc85829a2f13b41b64d1589ce0db2689c17b0b053446354867d8da219f2687c40d0b0534362ad84e70a2d342e10580929a1310441b64ce9806233a4045c0850115341e01c81c506b23416025806a8127021c0494d038072071c240818a9a0301f403d829d03a933fe14c832099fb1bf437646ad8dee1ab267dc54b09fd33e6131868d0e021a5267bc02100260d0a67ac04f012533ce2ad838099e30c2c2e08ce499df1934676c6f70cb133ae37086d10ca933a60c586510cf71bcc33d4ce7870e0f1a672c5af088e1822671c3050b9a0ad2670c1bd0961337e66f89bf0996243a66fc4b30972245266ec1b50955038e1ed80e307f5) (q (ReplayFast.packedGroup 6 0x23bc47884c711d53e8e6538e29160d3e86326808a9a630cac78d8d3100ba02a27cfc1f70a9614027cec13d08a53e6e02e8d309f331a947414f9780ae0d427cac3df06a13e4e027834c811f08cc34186810c9e33b40458001011d3c0e1058f029f230dac08581e885670ac415986069f1f01ec03e81b101f53e362ff843a8dd3195c374434b809e0d2a7c5c4ed03cd03f607e825184a2032a7c4c6550cc2022c00080909f0f00740f34f8581623e0e15581129f031bac0cd4f7f8a663df60de84aa9ef706c40ea4f798046366c0db82809eef170c2e2836c9e9700c423f8f4a9eeb01740504f738b120a3416587009ee30c2429a8d3c9edf16742e38e0d04ce0c0469d825c9edb364c303498d931a23c447684b511d526367b684cf098626327b6c997097226427b5c4e70a313da62e086089e6f021c0a284031e6e02427b3c40506d93d9671f85e508513d8e0188f6183f2022a7afc1f91ebb11fc6744365864e0d927adc47909b93d6626e863d0d653d5e2ea84289eab10ac21883fd0baa1a6c36c85009ea7139c28a4f119e2234d27a8c36b0a2d3d3e205842a9d930dac2154e6780523b221d7c3c1075d1b26733864288471b242114eab8a3a145c2e18eaa8cff19fc37143658e0e13841b24f4d9b1a13fa7a5c4ff1e9333ac045440188021ada7a3c02f01153d1611880951e8733b43404f4186ee050c04a4f3f802e01fa79ec41102b93cee1d485829e73139c2a04f378cc61af2750c4f31d413cd633d818a9e67040406646b599ce1ad2798c18b001201aa797c49703cd3cb6325806a9e0b103c7824f2b881e10347854f299b2a1ad2793c55504613c9601c848306753c8e027837301210d9635883649e4309ec0ae4f1f88720f141a84f1d8416025278dc0571e330cac6984d0b86f2342a78bc20b19ea197435887069e2b10b4215859b0b86160a182c5cd060a181a789c049006e3b247298e829e230c0c0894e83806e3a0a787c4f71ced3c3620a84131e17121424585829e13190c783c6ad0e0d3c1627b836c9e0704fc1bc80951e03149477fc6e70cc13bf61b9813f0e093bee24181029df3118c2144cfb850203f470a410389c233ea07dc10301f60a0277bc59909293bd62028d169de70ccc3d34ef1875a3ab274dc1751d353bbe20284630855385e1068e169ddb088c4654eeb8162044a774c6510d4e347a773c26702b137560808dd49c83016402d82809acb052c72046b98d821ae2362cead06d90f1e1c383c7073e35943624ee589be0db2771c01903413b862788d089dbf040407c82809dbb010412e4edb8656345276cc6750cbd34fe01d8d3e879b02c41e64ed780c20a0276ac37702860242769c0b11da300ec1e6c3b501fe03321cac3cd07293b3e2738d089d9b07246824ecb809201a2764c0f300d13b1e2798d089d8b078c0f381b11d870c0410d4ec183de022a75fc17b08ed3abe7578cf49d7b0a5c0ea4ebb831e008a75cc0cb0b46033275bc0511b2d3ad6148825c9d6700cc0f7848101163ac66c183389d5f196c327808a9d5b13ac755c4e90b053aa60bd84989d4f066c0cf848d04bd3a961a68205093e14fa751ce3f0b0613ac1b64ea1842a07a2366c6b70d993a7e194836c9b3b010c6ce4e9d81660e52727c48f1c593606727825e81ab0d346c08cf4819f035400880ce9d3707f40cf4e9988123a5e2058e0c9b5707146dc8e391b553a3e24684871d1d3a56284836c9d27104c2c14e91842a34ea719ce3f1c66160a747ce3f085a10ac2f28d6e9d173a2c7144e8d83de341c745ce391b713a061a18e251d020db2744c29f03a93a1e1ab8e8589020ce2741c39b066d3a0620784851ced39fe14885a304bd39f6022848f068939ee18285cd0c191c1e1b887069cf311bc2554df586f237d273bc3a7076e160a73ac48106ba0ce2739c2051a7539c61808e0c9cdf00fc72f4e6d8b3617da735c6ad0c850ad62e882b49cd30a04074c0e501d2008a733cced012139962cf83c29cc7175c2ab85029cc3155427f4e5f8772389272ec4790685396e2cf84949cb3015c0114e5787a20d3a724ce4b00f137d60248d0a875f0ebc2c14dad80860d126bac4890922160a6a7c39b067534be2c9846f0929339e37385248e0f12841a647058092024237ec1f71b711be602e80a48def082c67a46f580ae0cac6d946d7864a1b5a379c35d1b5918ee019863a81c716cc07146f1864a37d2377c35d1a5d1bb62d58d748dab16bc6a74337864a0cda19dc32506750cd6192833486730c9419c43c78b560f1a350c5ab19cd0f262d583c882130224084434d864e0d3204ac0870129092611c8248849b08e4126408f810e023a048c08701210d2e193834a8d331bd434c467f8d4219fa338c6a10ce1198e35086628d6f1be435b46798df219e2363c6d50d8d1b0636a86c08dcb1bf437646d18da21c1a365c6e50e091ac637986b08d371bdc34d46bb8dee1b2a2b1c6f10ac51ae6377856286cb1ae41b246b78d6e0d9235ac6bb06c91a6e35a836484c71a6c13146998d32098a34bc69704c536be192835d08fa00b47244cf586e6021c67a4d91865236426bdc5b11af534f62d78d3c9a9316c46a44d338b5e34ca695c5b11a55076e2d881da9a3f0d7468f435586560d521a7c32b069d18162d786048c1b16bc30646078b5e181a1cac32d0729182e2d7860a8173) (ReplayFast.packedGroup 6 0x3c9e045864d19da3b5272fcb7b1e4e31940228e451cbe32740968bf49e1f0ca41b68ded1e1d412e1ee834ea04f009c7148e391fd13c9e8138c9f03923c9a1b2c35b06c941260218e5ea08f3ddc2fb504589da078a78fc3771e3d409e8138c9d02622dea813c3b1067e409c5368a6b091640fe2428ead1c7e3a7a813c329080e345a810c03f1c490ad608582b49cd7050c1bb845d07fe39aa80bc1311939400e04680631f4702a47f14f8f86ee0242796cf2d0d553d7e1ad87069e4f11fc0fc8031011619546ca8f2702063282793cf5f03f200c404586550d1205f427c820309e605bc0f182051e4d3da61da80ff07f61bac06742b380a237ac15990029ec302c40864ee5826e04d457e4e1387a6114a29cc53906d916362c6824a969f384c5a74eb7818610744474ea58b16092a12ec59d04b9149e1bc85269b0700cc7b08d831e4937161848f6884bf0a5412f4ca786e63a92645c64700cd2f0e2f885188d0f1c6401142b3860e3e3a0c3cfa3160e061c5e180a71d6e15720c3cb83204e0acc65a8b831976117c18b8187194e322c18f868703e60dec4184ca7830e0acc65a8143170632ec80b83170a8a0aac653903703de31b47f7836b02523e145fe4ca7840a082c0f284f319711a1e65d831719160c7c0f98922830f0acc65a8143170632ec22f83170a8a07ac0478205041632e465381eb19760c5c2a282ab03f636f4636801d02de004c01881c7046e1a0c34386790cea061c0b68129048a03c40658bfc994f40845c142b3856630fc08c8b8285670acc65d83170a8a10445c1855d09e63b1c1958021194e0dcc02780910cc21a247728233040a37141559021825e322a772c1eb03e640840f342b3a07e329c0278373027e30fc208813d1dca3f8c1bd84550a6a0aca772cfe3207e329c0278373027e30fc208813d19760c5c1bd845508a60acc7638dc50a620aac18f87a90f4a1e7c26081650f5a0f9c39342b38bfa151465c82b304160454293801f1dc9410e1da83f29aff00ec6bf504188b20dfa81fcfa31e362c1a81ec1bd043540ee2c985b8a02f3e8c583837706de405a735ce6b087140e633186d29d6f3e8c75b8b06a06f02547a18232a02f2f0c80b8ca6849f00f412781d1033540be64581f317053b060188ec0a04b102c7c14fa39f462e0c2a281cd204a322c0f9830f046d40962a28b831f4640946369037205d409681c820502ea07ec81281e2a0733e8c0e68545046a40de18b8cbaa06b17bc2c1503381520dfa6d4c40b1b5140c61408e17054e0782817c1c503de08da816c1f3061e3872815c2ab021940a60b18066a04b13cc2ae4fa39706009c341864f204a3e8c657808b026e07ac0f98bfd024e322c61f90051fdd3e8e8148b830d0a191c0318fa30656370c2ae50299706102c813c119187d4096341864f1706009c7608c6ca04737d4105901ca0430aac645501f86f625a2382c3770e0937761958ddca03b3d0c118501b89be149280bc0a7202d40662798542a02f01747ba83530a661572293c52701253f5e1e88fd6a02b015c03e4f9b86d2008a364c32b1f3501a63648068a0270aac6f050118c4225526e5c00f1b95149e33086e70a4d403e00c849706a53b360158ecca01b12a425785771bc237b413a84111c19402e02b8352a01311bc2544e6b8da6198c048406d9cd601b2803c01d0225401615580b106d6044a801c05101413c26025835b1e123412800c25503353ffe0fd85fa9ffb073c0b9819a9ff708042768fee9ff312342438582924f050c4934ff780ba128c1a94ff5855607926f2c415055e37921a5c37306953fce0fe8e029d4b013c67686ad1d4a024a7cec033066d3c7e1ff86bb19da117476a8143008e3c7a1a5c6ad19da013c1a58091078a3e727f8c46906f93fbe0ba82ab03cd3fb61b58507085d0d36025834c9fd711941bf4fe983ee022a7f3c50d090a122c71f84289fcb17247b64fe388ce0dfa1d1c41b0b120e8a7f0c01d016a3f7e7db815c9daf017c76b4edd819e02c42cb82951dba03327eec077053a04127edc4691fb315741be4fd7880a11427eac0e307e13f4e025835900d13f4618b8559046d37be0ba81a2929737bc101488f870e0e7a235c46b017e02f44a5488b86560db2235c88b0186223a0d2c46b03493f3e02e83509dc70dec2644de59bca044a73ac00f1dc5265e01c8e7490d30dcc1a54705828a1c12430c1f30115216642c8861066621a2495c46906fd24a6213859b0be523c6223830b0c1523b64cb88f1097623b2493c0490d9201aa21ac929124e131c495415b847a090c0ad43c7886a0f1a7e6cce30a813eee0648fba81bb038406e80229f9700b40344fc98066022a107c20f04260a027e3c1c71209318e0fb8c629b670d9c6d94fc5848e071c0c64fc39ca634127e0c0e700453efe120817b1c7d1bce19286f29f7b16c42d785429f77168c1304c6383e607bc6314fb983da2da27dbc307060636f27dac3b31c7d23ae31f8562899313244754fb383ee07c40fa8b5e932f135425f8996897b12f426984d7121d3ec60198d85066d3ebe1b58fad8b6216bc29e4fab809201aa7d4c01303cd3e9e02f83529f4b0104065463b864a18ea4c8c2331e8633d2264c9911f4a135c26489069f4b264448a84d11379264626984d9099a2412475c8eb1322263c267899a9323132c26a899091d7))) (q (q (ReplayFast.packedGroup 6 0x3dc67d5139823204a45ec51379a860b8a89ac0df02b140d62f890f48bd317a481a5133825204645e95131826204bc5de50b584aa42d2897c131225b04645724995897a266c4ca84c311dd42d602090b49daf015c69f4c35823204bc61a4e678092399a6b8c4111ae23c640a78ed6a2573cf40894bf1825204bc5f84c99825e04c464c50b586720cdc23c8397216935661da8d58a253120463d51279ef206ec140512580ae01fc2dc83faa247393473850b988ca42e26b8c4671ae144860bc81e880d30ddc034511f8232313288ec2d701a5446e2088f849f1b0de420181451f19446647d89010c3e23627f6c5f11fd9445e17f8540975304a40978ba8a1c3090c8705115826204a456b5113825e04c457e500785563fd40f0836b200d44462348382a21f04c4886c12917c5434e11e90d2a217037c082486b8bfa383c30d862110d544261ae83571629441e11f824103d1391e270847d0a8e391a2a4c5d90a911a6e1bb869a9e933d2428145798af217ca882c2d703cd440e270854709f901a60248068a20309547d250ff803a004c0694fa59f4a328285cc405069515262a490b8a1fb15c424950fba0e2045264ec6a5193943e608083bb07f543de2148d6f876635ba87ac40b085943ce01d82b2a1e30d5402e832b0076366c159509184aa4242540c355150138160f48de11c0931960e28c651d8143be23c8dee9bf310446fc50ed8066419623e9064a1d7138469050e985aa032a6eac0411ba9439e0e68f08a1cb359437c50e38dc6195c760463b83ee11f41ab863a82db117c18b816ca1c308f406850df8556080a80bc557202d43760de84aea1b7102c08a4d259a4a3fa286cc0ff2189435e07f83b507f543560f78c72a1a70a3c14050d1847e09046de49978d4e265a7e1c02d1a3e07347e1425b8776096c06846b589c21ad2867c5b30b5e115a866c1f50bbe140a865c5ad07f143262ea84309f4b00747d250c785fe182a85fc3a9217d43161da90a2a1870504201843aa1833afc2c150bf81660e520bbc17708ed42f624f8352a1770c5c2ff86368d730e1c35c888ea173138428050b78342007406950b581a600740d150b38b5e16c480cc215203142c6270854b2161339e1b88ce6a133022420186cd2131339e250847d0a96138419c8e470dae1aa410e8ce6816b02d401150b18072120c0f88e46a14b08f412081a0a143137c2804e8580723a126ffc1d1039e0a02468c09b214237fc852421f844e087c46850af81be0a02856c1f51c0d42a60ba90a8a157008c0578e16a15307ec65050a783f63702852c0f702b1428601e805102a2026c8504dff807a014404d8dff1ac937be0fd8deea147095406750a19bfe0a0284fc2190df1387e0fa8e1e9c4705347118114a12f155c18b90971cc54136323904ca13b425c281509b82ea0aac0fd81e0a13305042018438a12f08dc84acd8d0d05424e2ff8974a12302c47d250678822419a847c48303e213fa846c317046d422e7da842b0bde38fa7dac42d1f6a10c2844c40b1dd5421e028803d1b352f56094811902622f526fcc14d1bf20292842c36b0a310d562d885b300ba0d527f6c51d1fda146a841c05902a20f4c05780f901dd33f62d88354869b1944323864d0d5a0dbc1a68cfca103090c11f8112a0ff13b428a507d88163e1283dc1751ce141e62338454a0ef17c483ac469085941ce058804104aa034a838c4151d2539c60f38e7103c541be0d18f6f0a35397e2768e5ea0db13b428d4def808209546f7506b879e160a834c0150042066a833c0b102293f862b3857709313aa628b84990b321462728c4ed03ce3fcc7544e1586ea394207bc0f71c293f1612a819c806b00d47e24f3786ee3cda75bc58f1d6d249e1bb89269e973f840ab48ed83f23d2a25ec4bd11d903f601d80fc9d0f00e47434d4f806e353a37dc1ff0df53ff601e8ffc9f270dcc7c94fef83f63fba7b7c2d71edd0e5620683949c8f391c19c4ff389da3fca75fc4f51d7d3eee1498fbaa0cb0d5c19c506390fa215c313887e9b0336040ce50618816222a82fc3570e0d41762058e96a0af037c0ae5017862e08ca800c1bd1f3b0bec10d4f87851e0c8278bc5f10a353bee2a585249df3156c7b54ee987fe10e274bc32b1a2d397e1558f870219395622d8f8c9c7302a41c0425182020942349c6930a7938ce01d832b0162403c0114d2988de3372650c0412001327672a8f9c97eb07c477d4b7b880a3be2580c40b085d1bee27682a703c90ace05382b2879b2dec37d8b01025204c45fa8c9d023200ec1e64c9f809e3c5a647c20b1a5103ee07d807e9873128436b43cd879a30e2632ce3900dd29b6062802294d7012476a46fb8df6327c5bd8e5f191e00b45358ee9011529ae37d9057193d1bee72f8c8f06ba2dec37d8eb318c91bee27686fb14da29ac64ac1fd1fe6145c28c8599090e171c71985f68df7328472f8c8f16f600b42a286fb06ba07347598f0918ca32541958e731a4e07ac276817503ce34ec180836d0ba23a5c80b46fb8a8a328472f8c8f193e138482b8dae8c83190437d85e0a0af07dc5bd4ca196f6397c6478ca120ae156c64f905b86ba415282cc36d1bbf0cb46ef505796f63fc480b505583ee1bc2829c35d20a50d3625c834ca0a707347968d1e911b030c4465051994e190a827c3dd06f9413603380090315) (ReplayFast.packedGroup 6 0x314438492d951a07dc506487190e205e40dd81e0883b24b420e8934925b108420f892c925f466c5ca81f116c921ce77582af1d2521c60bc8f9b03cd107620e892e90cb21cc432833310bd218e4318871066621728f4c469063e0b742188fbb05ba0b3c216836b1c0505ce0e781729d7700f40398ebaa3cf00f46e5807ca0db0c7c16e82db20d90bce02d82f29ef33de4093812316953de65cc811f18210bce13a827d05e538ae0968b3e93570da428d42f39ef20282152c2f305490276028809c935320cc41e84cd106d269e4d3841d083e26a24d3c9a7084226aa4dfc03d0209265617e815882e705cc0cf490d826e2fa22edc5db1c562dda2edc5db0bb232ba25ec9bf132a12f426084d91219479617e912aa3bf0ca42868492a3a70bec2d881bd21a526fe4ca84bd137e131448a512b99be05524decd910209132e23c89bd099526ee3078900931b240c4c6490f826a2fe2483c47d16fd240e48184b709a2133448749039206130426289069207240c26c89ba99bf44ac08649bd899e131c3ac44cb8eb6201426587f6937326e466f89bd23a626ea18cc2f9063127fe8ef8a0d026627fa8efc131025e29a2817d02f03ea07dc5b74a6d818e29b20d9c1b323bd478e0248e6a80d3050c0344f2780663c9a64ac4ed19293ac60168eb11b710356027837301a947860a18c32a3bf06bc01151dd8b921812740cf191d0201848a28e56a3b7156c1be418d8362086a0c4cd4d0616055c0ae8e2101ca044a002c18d000a0622738c5d11ce147660e381cd15e1475e0a0881a893b159c24e51d58afa15dc20b51d3897e241a4dcd1d31372241425a890c9373133c26189b8a3a7135425d84c7120547461a48b12a0b30124829c02d20a51b161948f2b0d8917962f285070bd6416274fc4e71d3d473e2a0853d037a12b28e6c2d70a3522360078e24817f02fc44651cb89da41ea8e4c21901490a4611e8291050134de30d861f1229271e8c78d37138e25d28e3c26904f6412408251c59f662dda8e1c03f00ae01fa8c8c13102522fb28c7c5fd2321450630d918e9c8f0d5c7234ea986523aa287cc5b721f1096e020825a9cbf07fc72f4f11853635ca51bc0b11e21163e0978a36849b163c126513fa28244fa017c033005d3c561b58f14986b17241b64b7796ee2fc65f88c99230a30d2493c1cd124d410e2349042991707140138ec119d219440048c8aa38317442c1406d805601b206ac5410a7a081424f80d4a37f0c5c2ac8df0a37b13841ba8efaa0cf0ca46e1414f829e0ac48334997932e1942794c4e11e52040a5f7c57d09292dd65f78b74a37707c40c551b98a7a1a4c710505186b241428dbc3dd1f9d46d618b8e1ca3670c5c1e64f9f89c23e7a64bc54f0416368a5f7cbef0262325a8d8ce2d235f38942448e76a35b0e9c71251ab9b2e13cc10a801900360db405182b51b793c760218e2498670de478e4bef96ea2fbc08c8c32a35314cc6954f4f88d2102c6e74bef88d23d3c1da8bef02522dd286ac1f721a9380e0fd8e02a34f2e8c2a58ba4a34b15542ac8cbaa347151c25084e106e214928d0c535233f0c24303519d8b32357424d519b83de07dc63d519983ee061a8cbc30103cd46564e38d372327271c8c95191a32a34dc4e39190a32b185c30f861112ed464e31589c8938f18c430d89c6a323185c3078972938f189c4e3518f8c1e18644b4518d830e07c45b0518ba03a061c8c4c47f16c1407623e848116d1024e80e8092a30f01848a25185876a11a47a745378a6e06f48a25183814e24aa157c415055d42268448b009d030ca40078e80a3031044445517f9e32395c8bec00f00c239e41a1517b89ea12528bcc4e10a96387a22ac14d08a945de3708e5b204145d623284050be210b28b9c467070511d60dc84750959447609f8f22a11302c488e9088a15705d4855424d85120304126517183e607bc62e516f891e1b828b6d16d22de259c30f89b4a2df187431a8978a2db18c4317861712d545ae02082550345038606f80e1013d45a63078854a2cf21ac437516589d211da8b1c357193d45860508307013d039e1c880e701713e3e0248f8ea2bf01741a94dbb9b7602928aec241047a01040d04a4f840a082c52750db84e20994120823d21b5434610290d0953703cc4084a67848208fc7504a4f848208fc6de8a9a946f08fc09881290232299c51b9089149d456e0f58f8aa2b307fc7c5c241047e3e2a8abc513093545561878764a1b707640cd508184e209bc120823f03c2079c279821a9ba73d0c8564a95847e090c86d4a55847e090c52a8dd315293cf61378273047e090c0868f3d2101454e1028dbc9cb30904121832b1cb145461da90e09c471044711514180a24502870c03b01fe43828a7c2b50df1453608c8c44a29704bc08c8c2ca2930ffc58151478caa365487542af81620abc0894d998baa36628a2c47309553c1e0968b7e9c8f391c87580011e0e1b62365c119187518de05980d28a9317642a486370d961b7a05bc0b707293d7e0258f5e9b9b13b474f4707855637340f0436580960dc41b2406d86b6012c0e4806d0e0d450e7568f168cff19fc27f5141865200fc6cd513f807e0aca018c76103061da2017c031005e2f7a89ec0010e0d3aa619783691d5130e62408c38a2770d8c21d4839894220e288fc131223d33ee08c8c4e81ef)) (q (ReplayFast.packedGroup 6 0x3fe2675c2ab03ce05ec43941b7836e086a54ec4ed1fe605d4247804520dd28ae0198a2a94cb153c0e690228a530ddc10585ff0a51298e8b0815894b709d40ac86f887570eac81f4a5584ce086a527c061094e0d4a518c55b0a8128ae6538fa0944741447d5465980923eac32c8d0a8dbf0ffc73185d708b6108e21186de93fb1b8423791768d37021c34d49d7808242aa4eac23905e233e42af49c185f20b4c18e49bf85fe38824dec255008242da4d4c3071cd1158618390ae8abf162c1658248873f157c2b0839e84bf165c12f40ed81da3f024d3c0d901e9251606c838701820f246a980f48bc3162412586910c7e1b0437f839f0ac2178249cc51f0a9a17fc6b3899f1382130426289c50b72246249ac4e106f21af2496c6a51d0d241e8c7919512f5240e2b682651ae5125624a81eb1f16241c24a81eb04e20994120823f03ee07bc4818a5e920f12540f5827104ca090411f8907125a27f4481d08103ce240c1b4908703b124b68ad8494920f12540f58f8b142607c424a49038afe15b4120823d03360674022849290cf3d7c250835b1eb1125613288670ada35cc24a857504e208fc7f98f8b03aa143c4c648c5862e34e2461c02721cd219e24a855c90c736e467581028127082c1bc80928de3183c309894486e7013c1b9820b01251b6e392858f8c361c8224ac86314ce15141388265092a070c0ea86db04ca09c40ea886703f6163a36dc241047e090c50d89f3062e08dc3408dbd0dea33b41028cf5140912562a28a670ab6218c4618241047a125401e819b034211e43788241047e090c6de86f503f6081436d8a85079a374c67a46db8db6299467a8f43202d1bc6120823f145e36f40fd82050db6288a24ac54514ce156c43188c304ca15b46b9857f092a1b8446289fd0de2240c2958533220d23162a2855b10c615b42bf84950dc209941378321118a090411f91531b4523162b6857f092a286c8c581c7062e236a378c6f114b5230e5098a2b153a293c18b808f027a04fc0a18a5490c7156c53385451186284c4318a2b149e349a461c26504e2076446188c5139a27bc8688da30db627544eb81fb10cd2316120823f120e23144f949078092090411f81cd22a6024c118835f1e9a1a0a466d0950461230e466847908fe11f44ea88c313b1233623c823d08fe11f4466819d22ba230c51c8a01026a07ec53148cd848208fc4fe88c5a2a6349a461c045214923064158827096a2092433ca672101219626087f690c7156c4f446db8bb20c4436d850290b3195420e8d95072e432428142f785ee035c34a46c589161b12365c4491c4110760198d8506750a4e1968329085a0f0a039c293063e01cc16d841c813b027419046878a0a45ea039c29300e603fc6a1443784ea0c8220fc119025228c220ec2cf068a376a1c6c60f105d0d1617d832085bb45345c4418f8d962dfa0b9c04f20bd04468f68f07167d03265ea918916aa045c5a140c58b96343a03acb5116fe048c59f4073818a0fb406280c905260414088831f05b603147dd80750192168c8f482dd07d6479c039838d0dc20f0a039c073031e00f475d8687083e1c8a0b0c03d02e5044618f82db018a3eec8f4906d059e0a4c11e811102c224b47cd4161818a3eec0648293137d044603a831f05b626a203ac0c501923eec18f82931fba041403a8da0818f04740968bd0818b05840628111063e095416e91eb018e269c1f78ee2818f0444063831f04aa0d1420e906d126a41b420e831f0222095480e42f3823a2d420b0c111018e0c7c0628345083a41b416782dd052635ac7b0811d16b22d445ae85d710c5031608880c7063e031420e91e9059e0a4c11e843710ca28340b08f611dd647946b2836705e505861a28b7f16aa05847f1899482c3058442c846723ae2e4a432c11101fe10dc18f811104aa10748f4906d05b647ac5b28aaf125e071446644378222031c1a2831f04aa10748f4906d03c10f96657847f18d107865ca8b7f09062d92088c41d23d20a4c49c89bd1c562dfc23e8907063e078414991e9083a38ac5a189bd16fe1bac16782dd02c221641f288c1022e219c5aa81111bc610546998b93086e2192460c8c11186045c5aa81111bc610546998b990c1e23120b0c1611035241e483831f05b60784149810523d210747158a0d20da08f417e8e93125d241e8f4831f05b60784149841d1c5626f449c8907106d38ae14981e1063e26f449c841d05ba47bc4318e2aa3df175c8e9c12d1695462609690d3823a2ce249cc41d23d241b45ca8871825a2d1a0f0c293020a01d47ee831f05b60b3c6d082610b2e07848e9898c83c307847008497131910768f4906d063e0b6c14986eb21a621c48c48fdd137a107449c91ed826204a45fc441d85b60b74264837b083a466e0948c0ca313434c8f4906d063e0b6c16780c504aa47ac8cd9189223d47ae03b81d6a3370a4c18f82dd059e0b6c37590d310e2031c1a2919b23d20c8417e8f610d9624e6378847d12721364466519b9dc61072438c13110e146267b08eeb23ca0dac04d81e4a1a704c4869409d85fa0bec04e50d38dd60c7c16d89a910e307dc8f4906d063e0b3c438811902520bf46268f6118193e6e7018ddb1b4213cc17d81b11c2e086a438d1e920da0c7c16d82cf151a434c0948c0d018e21c2749cdff23cd24d68c48b8290e3) (ReplayFast.packedGroup 6 0xcb453e8a7f0bd11b367468c7e8d8727c458f8f5915f11a861358d86887b0ec419f4395803e043a0dec4e7146106660948d7d17f102fe0cb8015001e1424286893f017e066413282711a8e12f46a8836d087a0d420ccc1990bce14340cb893f017e1f0c0088ff9113212f41f4839483331b3400a8599208d02d605a812f026604ac5a140bf808200f405f8199037a0d741ab89d30d422b520dec041007a123c5698a3906b61a845fb4199817e00f42478199037a2aac500835b0d422df20dec03d06ba0d5c4e686a11559066605f86c3007a121c28485130a1a06641ae83571f161a8458785990d8212a458a89391625066605f86c3007a121c24785090b3214340de86c1095206641ad8b0b160a24e45844199833232920dec6cd091e253435041998b321b042548cab127232a205fc513037a239c7c5893f0a1214340cb86c30332121c35086c1095202fa473c6c3008200f4012848f0a12143423c8b3f154627dc19c86a10d462d0436086ad1ebe2d220dec1bd11cd253609b8a7291cf1b34020848f23d906f649f8199032e0094289850d08f20ce47c586a30d5a04c44a681bd017f12f41f483ef017e239a4a6c6cd0d86010401e85090a1a2b5c3508c031ebe1b0460741bd837a34ea360d0891aa214f20dec4871efa06f43608d508d43003c28486a111151f0e2d887c28d831424286888b1f5e1424360888b0b8a3fe249fc50d06f9239e4be88e7097e25fa45dc00f079e0d4244cc5b1002a14241b68f77081a3fe2350c6a106a1223e2078ff88f8b16b41f847c38b5a12f2376c1f307991b362898509002a17c4009836d0816448a361c5131f1617042d78015091e142428985991ff2354c6a68e508d83003c1a8838f1db51a862d985c519e91a4674f83428ccf2e642c6c11d16b9161630185408abf08541fa446d8a9607dc049820b0002349222ac21309e607a40f182a70405106e83f820287930a7457043c78b8238ea1d1c2971b150e860ba81fb049d0e7e2c98492816b46448408b7280a7014c05a436f8822115218cc2fd05f6028a125c387134e199c1d041659e22165c4a68595130216444d285b704960dbc4ac8165056e0b1418c894e86df165c4a6824b11320a242ca8981018208e42c989930b2226940b182cb1ee61a34348863f0d861b041b783e31316106c31685e0849716544c08597129a092c45d8591134a0fbc4c5841b07ce260c2c28df901860f1a125c5b7049635ac4ac424b8b2a260412580df0b2226942cb894d0b26264c14282cb0abe16340c180bb11ea3f7442f424b87ce260c1f7898b0b2e253434886c11d6d05966dd893f0b2e253411c8593132626942c4889901820a24125868d0d2218fc36186c10dfe05941b783e31316106c1d1839f08fa178a1b7c8990b120e5c3e187c513060fcc2d5838701b21a841e4888f08b211b41b783ff034f1b3421d41658d86165c4a68289047215a485281651332262c1f189830b561bb417b8347034e12b26fcc0d701b622641f389829b770bec363c29b064105ae4ac816b131518062c98f108ac71014216452d876210c21e5c5951e21098e2d582630d8e0f2a224cc351ed90fd672080a485270bfc1908297052633fc1fa89bf1a66431c2e485351b2636ec00d801500fe02a21fac2ff21160c7c16f8cff05260c8414b829b07ea11241bd83f887eb0fd41b48fe487eb0db400d801507ea01fc2b380a9234236ea1fac37b21290a4e18f82d105fe0c8413582930a5a0fd48958563003e11341b643f5852614d417f832104d633fc18f82df05a2422c1fa8609089a111c6fc86009af335e4094844e8c03364c216801f002a032c064444f822e2d421fac5350b961804857429385fe0c8414d8cff063e0b7c84590c70c0e23c4855844d089e159c00f801501960a4c1fa50af82b2044c00e8dbca157172c61a50a58b5206b417b50a380c6075a84ac36d003e0054065829307f5422e14782db0635422629e81bd0a8142060968133167937de7828df69f4b037c4ca4f019bea082c1bc8f0095cf16cc8654ae18362158256fc1ff0a3119d624190e30a05194e0198fe885d704a4566912f025e2b8456f82550ca62ba42f8820105d60ba417c8321052e0a647d24653a1de41245718255008200cc7f481f7083a195432983970d1219d477790a301a62b9c078801715da405c0b68205027a050c0528abaa0df08048a14adf959a2b848248ae315be12048248ae320da2ba40fc906f072e1072837cff103f215140198469086217547a4506d8be20ed42348430a0a310247bb842ea07f36cc7fc49af935a26bc3138964a047128c8054c39838e30e27e0c4af1a9206fc0504fb59f6a422c1d285e89b7f07ec6df4bc389da07fc5e14fbb8b6616c41a74fa183de29927cdcfe919de342a645c1ef191526de4da89b70c4e25aa7c6c26b04ce0572795c0c304950ef602183bd21113a7e7958e9e9eb33b8c10089aa9e9b08048b54f4386ae3aca771c5e70bda377a75dc179041a411254ec4ed1fde2a722dfc45f1f19158e17e815c88db161c2df846d0ac51a6e1ff869a9d2707dc08186d90dc633b432b8d0b00023fa2734c43b040a17f42a04e2b83c607940bd82ad1ced376e85480af1bfd36ce27b82ad1c050eb6059804104aa0eb40694d8580a236ca6a9c40d06d9350e153821a9a730a5c1a24cf5871e)))) (q (q (ReplayFast.packedGroup 6 0x12dc3cf497d8f6612dc3e6494f8cb2253c25c84c50f71253e3aa84b70e9d1c361638c5c8cb3143c32c87c30e1a143c32c87c30a1a01bc1bd894f0eba1d6c3128752929f130c26287be8cb3156c32c494da2e22dbc0f68b608ecf1efc3e0860f0f8d196681d850f092a127c1b4832900420cb419586590ece24b44a681ef03ce0ab44a78ff918ce1284637494f86520cac53884a114f51d9e0f9894c8cb319643b343d387a61d72386c9a70e192536194832b127f2df42508b84925b0ca41958c87094232323e1c32f0652008400a8f810edb164c24c4769896a1efa38bc8050ffa130c3ac46c3865e0ca4196906909323aaa333c3691a8e35cc2c98514869b0d3440046598ede13043b545a38f7e130c3dd43d38e9a189c3ad434d8ffe189c3d443378f3e1efc31387c085ab088440488050c361eaa071c0e3100e201431387aa849f1e04310878c8443088430f8631101908a6114861f0c56203a114c8090c2a201a110c7b10c2e1eb2071c0e30f5e188c3d640e38c6218ac4054083824e30b2037c32904422e1c0418b0b049e32ec53f8a7d01c601bc1b482291dc614642ad88c3197908860418221156e00b41278ba3143a286c071806f06d20cb419590e7174a156c68686c10a323aa42e08ff884430cac0419109049e038c1b382d5069a0cdc58f8e290442191464e813119a90d3603786ed0ecd0cde0418eb3092a093c071806f065a0cdc4d586c31dc6230c2ad8a9e866f3acc019847906721aac3258dfd13e240fc57c42d5810600cc195910901c601bc1b482d50a2e146423c83390d56195c3258fc91bfa1bb44f889ef1dc50b56041832b2212093c071806f163e253c0e688c30cb2336c6e08bcc849f038c0418329049e2e1c7e18ab6849f020c037832903ee1c3c054824f1616274c37e424f81060cac884905481c7020c194832b172232ac884893f0656020c1948cab22122e445438a8500de0da419682291d663b8c63b903f0a35020e037832906560b545c88cab01c631dc0f780831992120c191876881070cac16a8b9104522a1c542806f06d23b8c28c854506560b545c880e318ee01bc1b480210106368a071c32b05aa2e441148a87150a0cb4071894d1991038e19582d5172208a4010806f049e0ca46558033150e2a141b4832f065a13e40fb8fe90e1e19543288d950d4e43ac23e855519960cec3b4876d072e124c1bd81e30b260fc410783d301c50b5616a806f06d20ca401081e7066e0d3411482ab0232310a1a6c369004201bc0f181e7047e081411482ad05560d346ef85a302322ee22d1c03300de046475781ef03ee30ac62d848d12f90d3608c8a58866f0da4037802103ce08fc00a801b2306029c1598a731afe04b452642d5943a286c037836906ce0cbc010832d03ce0b5415682ab16ba04745cc85e908d243da16ac329170e0d5c16a42298dda01bc1e6831f22a90886389806f06f61d9c3de822b044208a43cf87711a721d3a16ac3cd063e264a03bd1d3173101be03b806f069a2e644c1812d0cce0b545a5407780de0d345cc898306ce005400f807701e204745ae812d144501de037807716ba0cdc55b871701fe0e5608b8b4a80ef01bc19b8ab70f860d341958b91143a286c1948021002a0cb41ca813d0e2e0fac07f83c30b3e168c159837f166e01dc79181a10cb624b45b6471780de1f0c1958b9106ae1ca219bc3970f8601bc1958b91005a0d6419b86ab0c9626f45ae871700de260c1b38015003e03c40798a23969643a477549bd80de0d3408e8b988e2f0cac0378b9100961f0c1ac8fca869b260c197832d00de287450d85e906ce41d2037ca57069a0cb451189bd06560e540a383db00de0cbc00a801b014e1c5c03e8713069235ec38e42d586ce005400f8eeb05aa034a539ca9115260aca1a6c34d13060cbc4f889ef026225fc58e434d9446295c4de806f03d61f0c7e486510d4e191c0198015003e0d640948fd31f620ce40788397019a0d3460b4a57823201bc51187c31306005452b90551d66316c1008c2a94af296452b835905662bb2037c32b0f86288c0378a87150a00541599108937b05341ca406f86562a1c54281eb0f86260c1b3832f065a3ec41cb806f198617a4217406f86561f0c01981eb1f921944353833908f23ec41cb8a87150a288c3238983002a007c7418c09019a43cc0788b1500de31940e189bd18ed288e511832b150e2a144c18367065e0cb40988cc30bd241d2518c1311985288e51181eb0f863f2432886a7130607fc8768bcc944707ac3e18fc90ca21a9c3268ced13060464791813d072a07fc8768c5a872b0d9c1ca47c38f86260a4e9c329065632ac5c386510c8e38a45858a7f14fa005415949a789861c823e1c329170e29fc53e8131023204a44d38cb3188630046ef87c3077e2c024d3c329170e0da408c8de5188526660278f269307260c1e68329063e26645c3830f06ae1e7a4ccc12f0799264e187879e93070f34195812f172126066bd874c8cb300b41958cc906d2288c32c8cda92ff11a47da494f86520c8c0eb897f129e1d524bfc1cd038e2be24a7c47d129d1d8677987a0858312e43dd42bb85761d94160877c85770aec15c876092fb0da40108015239a068a4a7c4811909253681f8f58927f41546644939839a1962473c1eb08f2343244cc1f719de36e23e1c32f0652) (q (ReplayFast.packedGroup 6 0x1e8418980c30bf235b416c8a7d0f4e2b843b244cb8f3a389a087c19900de0cbc1968d41021e296425487ad09961eba52cc24b06ce0ca400a801f1616166c069842b0221043e196832f1a8217341258329002a007c0878ce314e60b5c49485ef14b129ce0878ce306d217340cc824b00de0ca4071873123420d347ff83230ed1041e3c783670652041c61d842f02be0fac393410f86ce007c0898a73021d1f0e3e186270c36203a576c24b1616007c1b3811306d200845768329179a04bc60bc11b16a12f361948c2d02322dba542c0d3076a1d12528c5af0b8212546ef4745802a007c069859b0332092c03785f314e217043ce8a850f490c4e037824b03321cec19483130f6218643d284270f42030c5118be9025e2cfa39dc329092a29dc2ab87aa862717042d78367065e0ca4196801f0bd2377c2cd87a10856030c6788be9021e0b0c671878e830301bc1978329065a18cc30d86310302166c1e184270f3a1fac2d785c1092a35ba0c0c181065201d412585f906ce007c7c142bd865201d20c0c06f06ce0ca4215874503020c4c5f4418186ce0ca400f8bb919e2043c671873b03021dec061879283030af40c0473b8e76030c3a0474586ce10ac1978329065a007c2f78a23177216bc6788d410bd2043c24a8a510e8a041c3cc4bb98fae030c3c64a23865e0ca41968a3b14452c560378199062e1eb2589c5e917d12c2e2ce85c705ae17d2576c2e103cd031e3e9824b0bf20ca40108015003e17cc6b6859d0fee1e2406980c3018e0b640d1876f15c306145ef40c786522fe41b3801f0226031a54fc0c317f10e7e1978329073d0ae615c86350c3e1fc24c0c37b0e411fb631389808f3b1e743f8861b0fd91e76319862110190ae640486210fd5093e48185e8830716442d6832f06520cb42f48ddf078e171c127818318ba0ae43ca86210f39295e1bd871289370cbc19685ad09361f9c31a86210fea295c3fd4a858c321ec253ec7a7065e008400a832b034235ec25a87a8930301bc4c087ef0332038c53dc37b0e45126e19783290b26126a52bc4950bd20f1a526c8051012183c4034a23947217a216dc2fb222d06661258329144629340cc831f00de0da416d870f14ae380c7f782cf05a629ea16dc367003e0b6c16882df022629ee1948015003e1c84391860f1af21c9406582991b1529ce2238d4c94e3005400f80cb07d6034a526c29b1a8e0c7c52683291e2216541b3842f003e0b4408980150dd629660698074949b3c442c986eb0332092c1948021002a068c526838114af46648c64a4d83321c3a398c32f06561cc2511c19904960ca48d2871e8333066418f47178eba1f0426887f8833306641258369065200848d28a4d14461c5c1a281e28e2f0cbc1958269052e12b438b4a238332092c2ae837b14452936375829b1a8e0ba417c8320944701bc1b4802103c6079c1a2853505a60a6c4e9419984960ca48d2801f06ce0b4408982df05b600540cc837b100e288c0658d78944701bc1f78cff100a0bfc30788088333007c1b382d102260b7c16d806f002a066406580d307da33fc17f89d283330ca46bc4075833201d24f7c369004207fc0f349d393a627bc3f8860f0fdd27be30c8625101d274e405880d0c261fb24dec59b0785269e197832b0a6633820c0c107185900c6018817f03021e0a4c9c7af00de0cac07187ab1aaa18a43d487a506920f8c3d149839306203c31087ee930718b430a87f0930318b4319880a895312a440586330fdd253e17091048fbb18d431087591ee21d7a3e1c80d0c2a202a3c2c2d305be079a18dc6c306361d72361c759052e1eaa32cd03b0f85132e31287a48953189c31687ec8637188c3ad424b865e0cac32c84cb04961b0c28884a90636133c26687bb1af61d3a254c32f06561ffc3b784a91af614cc3ad821d0ef11cc629884a88e1b0cbc19589810f510c6e286849500de0cbc19587f30b6212a425685311dc609a413a87fb0636186c3d346c38496132c32c832f06561c3436187308ed7134426c87f68e631ffc26c87ba8e1b092c265865900de1c343ff834d10021d5c30782971b16200a386c32f06561c34254471d865e0cac3f98d7b0ea91c36197832b1af614c43ad875d0c1e1d7a125c4cb065e0cac12586c38ab612a2125c6eb0b5a132c24a86590652008400a8785049614442868d690b223b8c0cf876b0eae3c440bf870d0f51092e37586590f0a01bc1948015003e0cac400858b0d86200c30987e907de0fa41f1873101a21f3c3dd87dd051203045fb835b04951b0e32c84cb06d2199c3d486010a360a4c38e4667862e01ba265c06f0ab21964197832b0ffa35ec256826904ea199c265894f06421eaa32cc06f0ab219643618983100a13043de49838cce264c14d87ab097e1d32361c65900de260c2d686eb1206199c4c985b70d86269c4de84bf0c561d54289875c937b1d6426287bc934f12cc25c8758930719644a784b5096620124a7c06f129e260a4c9c29f0ccd260e2ac8804929f0c34037832d0b6a18c4319861b01c61fd43f588090a2616bc2e08ea91ff209bc233860890cb16bc2e08dde8cb319644a78865135635a43b4492d8f5a12d43d3486590ca080432c806f0ab624b4188831f1305219632c89930ed31da443287b88ed312dc3b44993929e1964037829f03aa10dc18b89838f4e) (ReplayFast.packedGroup 6 0x1a7434a82a5049f03643a384450fc109261418297049205fc3ad424d8182035c03781a50c1e1eb41b48021051e0d140f481ad851e0be4167831c834b030403785fd020e293453d89d2820f185c308880a818317f403781a50182041c1f481ad045209343c580c706560f8c1f787e30f821cdc19982890ff240ec6aa875d04962002114c3e9047a08a2126c06f0c22030408383e9035a031c195878707c60fbc3ef87bd0e66043c144903b1aaa1d643fe824b80ca0d244a241ad8faa18443e84107820e184430987ea820f201c30e87ee81830af408382bd092a06942fe806f0c2606b43f383e904520fbc15e878307d2005400f80d107d21f3439780c105121ee406383e30fb6092c38e834906ba2512125c329002a006c19581c300fe352a0d6c06f0c2606940d6824b049a0f2c3e5424d87d20cbc19584d10ea235ec25b87ce84971edc1f487b2835b16f403786130b4e031c19981ad0f6d08a62d6836906ce005400f83ef0b2e377c2e982cf019a097a0d6c0c70666161c1f786eb07c61ca43bf87b5070e08e4240847b11d609320d2c5fd01ae031c03787af049e18441f487ab0f42060e15e87a706661e7a06bc0c700de0c3406b85fd0c2a093c3e1822907d20af43e087d506661fe206bc0d70306202c037830d066e069426c83d2834b202c0378337065e0cac6bd819989820d320c1c0d70656060c81d8d55057a1d7440084bf100d060e06b81078f821fe406383330faa16542dc871681af01bc316819901ae060c4c181072342159c2dc82848307035c0cc80c707d2060c0d689a704460f8c1848535234223c430585670b76173421983ef0b72069412582f105161d443e7872b0f92098c3c9428b86661d543f9872f0fb61e5c131c28b035603641a4823b04c506963a787b30f721ca43da87910f760a2c0d5858901b216ac1c3823b05da06920d6c18300de18ac063810f0f79060e037862b065e0cb4195903b0b2635541f782bd04521f443ac87330ffa0f8c6a08589051616a40d587df0f32036411d82ed057e1a5434687010dd61e1a06bc19900de031c06b81ad07d2060c1608229057a088a160c06f0c56031c1b4832b11e20b046aa82bd0a7d0b0616487bd0e9e1ee429882c08593043c29882c906661d5426287f2859325f43e74183818e40ec11181830ace16e2111c7c70ff60ccc3eb41ad80de18b406381ad00de041c142898281af0664037862d01ae260c0838223050b0a143f382bd857a1962142c7530e6212e43f4422380de18b406381ada07616e43f385950f960ccc3db40d783320c34063832f0656088c16481eb059a19644d583e906261bac6bd83ef05de13ec5bb82e301ae0ccc3eb84671a99035e3b8873f0f761dfc39485a9035a0a140c280d713a90bbe3e687750e861fcc3c1872f05de16a40d68239050a3dcc06b8cf88627088c16481eb033219644d582cd061a031c1f786eb07d20c4c27d8b7705c60e7c19987d706f63f8c6a6439f8f8e1d3c39882c086271d0c0b1872e84470664037862b0eee0fa43e883130fea40ec1118758862701bc31580c706661ef2164c19914ae0fa4063837b0e1e1c54199871b057b143c1cf424b8e860ccc3a0419980de189c03784a9061a26040714183861633920c0c3330fcd043e3fa83330fa1031e0378329049606640638313021e10840c18181049e10b41148187057a203c2eb8bf907d22ee215ec0c700de060c21683290842060408781990c2a1e2c164842f0e6e02f45f482e505560af2217c0c700de0c4c0c1819907de093a216c0c7030610840c0810f06260664125806f06521ec43d7877d0c221eac0c385d717f202f4061872707da1e82127c9830f621ebc30987a48307043c18980c70b5a0664125806f06d20d9c01080150b2210b4127842b085e0fb42358ddf0b8e35a41cf81a103d2132c24d81830fb9132e0b48726896b0ae43d8861d0f5511ae24a82b90e75093e21680c70b5a0cbc196824f085a109c06383ef0b2210840878199049601bc1b38329003e17d42e38113096a0c5c23544b597d2046c5e8442f885a10840878313018e16b40cc806f06ce0cbc194832d08561e943c083ed05720b243968495017a2c4a216c0c70b2210841258369065217e42f98de500e9108608780c7002a007c2104313818e1bac0638015003e0c4c210c0d307da032a189c1990626199c3be87af018e092c037832f06520cb40c085db05ca35042ca87a108422a7a189c0c704431644481886483030d9c21683e9085d043e37580c6820f041c40386350fdd041e315862d0fd5031e58a80c7021e041c1108181047a16744324107818e1fb403740c7821e007c1b380c702260664125806f065e0ca43d6831301c61ebc0c387310bae18941a687a5020e1cf418584470c12159c249892c862706643d6810f049601bc39d88650b321e9c26784b50e19088600a801f15da2a12087c01f06ce031c089819900de0ca433387ad0f62183c3d7810f04421d1403a42218332199c087877d0f5a01bc3d8860f0f5e132c00a801f084e034c189410f80de066433387ad0f62183c57687ae818f0664125806f0652005400f810f0442132c3b287c30b8e2c2c49480d303021f4c3c4880501860b240638a2317d11d960378199021e132c110824b0652005400f87ad0f561ec430787af0b8e2c2c494877d01a6))) (q (q (ReplayFast.packedGroup 6 0x36630f87fd098a1d62018c75f098a200a010c06f0042088c2d68163065e0cb424a837b1ad20af42f4811300620fb41ef80db0176060c2d381070f2a1e943ec872d0ea608ec17a8065051a036407a86650d2a06a40d58773134e1fa2083c2ed0c42041a018c15f0225008601885f900de0f1c1118469049e35a415e817f004200541b4894b03cd05fe01885f906ce356412f403182c60da4010803106f603042c8822300de0fa40bf886504c60a6c087851303cd098e6a380c082ff00c406082230b2215ec23489ef0bed00c60608021002a0cac2d6822302260df424a85110a1a35a40d286eb1dc63e04018817f06ae317a111c23f0b8e16b42c88dde835b0b7c18f417f85761e3c163877a82bf057c0bf8760821f044c3b0810f0c3e088a0bfc621044503060bf80c1065e0ca4037801f0b32098c16a8285035a0a5c190831f04f23b8c24941ad818201bc13182d502fe007c2cc832f06521264249851320d206b47f9428584ca09bc190426382fe030400f85990599060610580331d5d05fe089832f06561dac3b482850e3a35ec266875a818303042d78329065a1704162829302fe166c2138a71078505fe03782b904c60604089810f0c6205fa15cc2c905710b16197832d05ed0ae6131817f0f5a0b1417f82650641098e0c0811305720304131826f04ca060440282cf06421eb2167c599065e0ca4116822b0eb60c4c3b742c98302044c15cc32f0656136426084d305721d62060c1810182044a15ccd7b0ff90306060880709a6202a149c37d0303044c24a80c103021cc413188010982202a0c0c0c10226060440584cd0ff106060b1818105260da40108f7103c5060624a811301ae0b14131818102fd0a2e7928d2d211d060626c818084c7166443241818e620a12089c181092a098c089828b05720b2406b42b98226098c3cf87b70f7e18cc037428b8f3e1edc3e3862100dd098e08982b904c60bfc67f837d092a21942cd859107f5098e15c81130f6e1f1c0378619034a1efa0c0c37d022706043de828b02261efc197832b097635ec3dd411385160a7c0898d470f81044e0c0828b02261ef43dd85d504c612cc3dc428b85160ae606087c085170a2c3df81810f7a0da4010806f04421f1c30f879f05360d144e081e885171d3c0c084d50f7906061bd816282ff0c6c3e9416382c60ae40bf81810e2a058c24a828b0b36219417786db00dd05fe1f4817e83030bbc0b1806f03020af4167431b8f7e0ccc3fb42cf8b1e058c1458599059d0bee1708d62859b0cbc8ef416380de0ae4166828b0e221c7c17d863119e21c8438583ef02c61c22189c19322ad0bee03782cd0e221c7c30f872485ef08f42ce8582858f0b1c3b142f18b8216442fb42ed8f4e18843fd42a5854a07d48e242b985e201bc1768718849f093c15c87a485e30a2c2c887210e3201bc16686330e210bbe166871085db0b34388828b0c6a188438f82cf94a21c92166c28b06d200843c2831e8593164443242c58b362192160c2990ac106061cb818082ff031c15e817e857f034c06442a596ee318c7dc428b81821c8a144c1b101410a1e1808ff2850b1da438e87bb099a1ffa06bc0d701821eba00fc0c1003e203a131c369065e0ca4131859303261464249428396de177c5bf4263865e0ca43b6424f88b212d2126c1312101092e1968d52818b16bc06241998c3e0662124c033067108e61008a9c84530a6c6c541a58b223c42060c5d5018106662a29192806b07b401a4113865e0cac6bd40e382260322060c0c101c6007c06b806f0332069417f82290f7e2014190829709ae0c6a114c19900de188c3de806f0c46038c00f80c1034a0bfc06b832109b21b0a0d2c80d0c4620220ccc0c101c6007c037832f065606641d18d7b101a1d9c2608802833303040cc8731034a1d6c3a784c10ead069639885a30e62136426287fe8333030400f806f101a1d9c26c875e83071fec268875e830305fc063403180621d543a581850e91030606083e901c6007c063832b030208a40b282230fae1e3481d8d5507c60fbc3af88030fca1ce4143824a8303038c0608f110ace119c699417f8e361c4c199871482bf06043e540c181c60a6c037801f02be362c060415f81c6007c78882bd0536031c2ca8d8b0445038e00f80d700de1ec4071815f0f4a18a43d582bd0e621e9c3d484b701ae1e7a0afc0e301ae05fc3be879f01ae057c1f187a307d21e8406383330f4e40ec4c9874d07de0a1c39380651289057e1f487a10306031a071c0d70f5a01bc00f87b101c6057c19b417f8dd6035c03780e3003e1ec40bf85a10e6224b41a6417f8b5e08f46ef80e30f5a1cc41a6892d06523f840ca84c307a5057e3988198820f13443a640db86520cb42ca83c28183202431487f0803f035c03785fd0182274c0838a4d034a183c3d6824d00de183c2de80db05f21e242c58021002a007c18f8321056e0b4414b82990ede1d6c0cd8735019609240bf80bd0c7e2cec37f813103ee178a06dc06f0c1e1e242de85a706d20d9c010801f0f360bd408980db0eb60a5c1a281e881b71a84162858b04720a1c13187790352093c19082fd0e8e0a9434f868f0d32057c79580db0e6a1f4c1f087e0849f08e413382990e6a02f4752868d05ee093c34a4263850e0b1411c82fb134e0d143ff829903561cd405e8ea50d1a) (ReplayFast.packedGroup 6 0x3b600e80ec83bf077c0ee914f049d1cf60fb81c71eb91cee2a584e104160de4749846d09721492392c6630e491ce601981f71e91069630c88df034a24522e9c5d31e161b8216bc59d05ad18168ee86050b96093a39bce191f911a4644b806511c918d634886348e6b237c69b89188d23359c34e45c7a2da1a442e386330c4227122e3c69122da25d430c897085af171c16b85f68e67254c4cd861b133d1cc627681fd0a311cbe4cd899f0c1e2672396cd3b031b0a1c0c6472b8c16181413385671ae5161610c85848e170d54872461d83de18722d4c36b0b510e4611f839081db00440764257891a095a349c36b0e1516ce2d7869282ff16cc0bf422386d6088a2afca670abd0cde27b833682ef121c0bb4431876a10c235cc30711a116ae2d586b88e53441c715467f8cfe3a022f2c4950bc91c9e86e900c8abf42cc2af45298aa214a2392c08712691c8e4fe900a87530ea474e470d8ad215dc2fb421f84da09f40ec416b82d61c344c389510c3605aa10ec21f043a23620e7c5691ae501ce01e827b04d2073c7fe80731c911c8641e883f0c1e21021c8c5d10726160a076c39101d91c7e147819c8db735244c645a58db62172076c0ed07b5095e12b85ed0b491c7638e8bc1027e30f238ec14302822eca07dc0570d3e293c07d422792ca24cc11388fa8c6b18d438e862b0c6221ea38ec8530c462152317c40d111d18a6314862e8e370b4c7f94719805a00dc0198aa28e2f386c309862512391c56707886b22ce18cc43e47138dd640ec6ec47118dd616e40ce470f8606427a386c61920211c2e2e8907a86db21441b688768e130d74758469d8d3a1c24318861f10f91c2643a861b10f118d643b88750c4e2142317c62f0c6a25da380c695213d1bfe4d786ff136618c44b446ff8c5618a4311896682bf418c0af916910a50e36416838d10551bc64a386f112911b9670d89bb11f90c2e18580d88db7216c307885e87770eec06746c3936e45044d9861512cd1a7e2d98cfc8d3b2144429861710ad1a660ba81fd03451a5618583070a811a4e2cd8d448d2345b44d889ad0c3625920ccd18f120e271c0cc862312f116ee24085ba8d1f236447f861512011a360f781c703fe207233fcf19001e1a42333ca63013d16ee2dd8d4e8ccb015c6bf46598076158231fc0471e4d18760f98bdc8c1307bc0f98c608bc707bc0f98c5e8bb700d45ba45d3807e46b22e6cfe1099e1824360433783fe0cda2dec1b303a916ee68880348b5326fc2a045a787320e7437245899f0a33ac1578411077616222d1c31708c225922d0c201063d165e7f091d5082e15ac24c458f839a071c553458b83aa035a0c1c1830a2902ce05980b1082d16262b582591bf6105a2c3d1d5049d158605880228a73103486045219e1a093a0dfc559037d02e61c980b889f700b47968338899f09d46a88692877337a47f7436785ee0fd20cac0ff032a0d9c6448ed318590d9e07f90d92122063a0cac3b91b3a133c6c8819506cd135e098919a89ab04c40948c0e899f0ee407f80ce899704c40978c9a898b05d401143bf877e3bc2153c4071ff103be1008f1681bb0954020817509e607ec70183a11ffe3ff4153820f0626392c6ed80dd01da03ba261c4c30c710c560e58315046d12fe59c8145168912ee1a586431bf912d61d1851b060217ac10d818d04d236020b0c1fd1a763fcc0b08ec289673e64357442d89d610b20bbc4e902ed12a627681ff1fe9126e59783411655124e75f8e7688932e5c2248b84849311e4124447b80263892235c30b239111261a08ab4818f0734063444589de3ed2217c2b7061e0c7c46a442d881e093a213c31f06c2211a10ec21d127910861008fc4880313cc7f743df8556388a1e9c56b07663f521e5c40b20ed0f1e205825e874713b40ff8f16873f102c163438989e60ae21c3c31f06c225421b6c61510f1055613f827902aa433a034c0f300d10da637b820b1ba50d9e0088f3e86c30c3c8d943519a1e093a1a6c08908010cde15681e6865f0aec20b405381fe424200ac01500a50cb600a8de68657005474a4329802a414218ec0151bed0c6e00a844881d300540744313802a26a217bc015224d03b600a80ec836700540d940dd802a037217ac01514d90bbe00a8d1485db005476742d5802a275a167c015210d0b3600a8ea28597005429c42c9802a3bd2163c0151b850b1600a8ec6857b00546cd42bb802a3dda15cc0151ecd0a4e00a8f04851b00547704263802a342212fc0151a2d097600a8d92849f00541b64023802a008a11dc2a704220792006c00d06c219fc0c542239ce2079a0dbc1e7060e06da0d5c47f038e06aa110c039187106fe188823683733a1c7298ecc8357140c00282cb046d06a627681e883070b8412e417f8b3e0e220b1cf9720161b848108d2907c2470a0afc6150c3621ea089c4e10a963c02087c015060a3b1c6a641078a1a44fc19140f5802a06e40df802281b709d4527860c81b300547108c350c11035e2648d510979031e0e38af6818300542088df680df1134710403186a245f41a74021815224aa00fc5551c39005600a80c6803716cc3e24015802a035c00d82290181006e00f8015818206941108369002a006c195806f0042093c1f783e907c6044c0878d55207614f403f803101b21d3439387ab0f461ea4032852123a1)) (q (ReplayFast.packedGroup 6 0x3ec0a2c12915b1048609b8b1881f703ec0908ad7024e2b342008ad10bbe1ce2090c1f71fe211a42a2847d0ebd03ee09b811f015a2b942008ee4815b023401040919f2e0f5402b869f007a084c72c80fa809b0ac40268121154501361588aab05622abc38c8aa315663fc455b804d1562101412e8790809b11f44e589cf064a021c1bb839f015a0b1c552866f0cd619b433883fd028a1a24353865f0d7a0cec04a809109c613941028207041201342d38dbf0d2e1fb455481cb037d0ac615880570d3e3e5c1ea8133025a2cf44fb85528563015c34f8f97007a0f544298a0b0561214e7cb83d500ae1a7c01e8ff1092a0ac607d821389e6084c1588da490573afc06248179bd22022407c55b09ce133a0eec1dd1a9a06f2360c48116c9133e36084cf01b115e62b585788edf31cc86a8daa8d570dec47e464b83e21dba078c0f10d5600b4024806b0c8a193c6dc81eb216a1dda078c02d0cae192c6dc8fab1d9607ac0788776824304e4554840102462a92056c4f3073e0b1c15c8aa507fa2ac40568145021204841518e0315511db60ff8cea8aa70e843b644fd8bae154c27e480d828610e2405c0a91fd52026205824e900f07fc7b544d3915e22d426988b2900b1fcc6bb432f865e093a401c27304de057454a458b807e162a400c3770ab633b435d8095087608142fe8f388b17156c8b787ff04ca09c44818e590b151ffe273855b1f5a148437047fd972e04cc5bc47fb8ff604740988b5a8ff733ec5cb427b860e44ac13d821a8fab3ae432cc0b101fa3cf415587d51ec215c40bd8de1060e19623fcc8d71276256c112837b12b91fde08c8c588feb04fc0a18c548fe704a43f8c11716b51fbe0998aa88fdb07dc0fa8aa88c7f0e7c2b08aaf160618fc58b47eb823a2a923f4c9f913f62d742aa80dd062e175c3be8b4c8fcf13cc701823f01b916f640b88b706f622e203fce4b0b7a01fa3f2c13118051f8e208834a8fc3402c295837c8fbf00ac0148b3a8fbb015c7194761988a1d84611449783fe13b48058497208a1f6e8cb903c8c1318240c047a5892e1e920dbc4ed03fe0aac25481b71cbd1f664a0837b12851f5e1ff87248cb3392c32c402f97fa3a4c3ae846d08f2009401781c3025e36845f44727885a13b4393824b0eca430239fc37902861cfc8f047d581620aac79e887304fe09e466f418f8262063a3d7cfbb20e21eba3e9d07111150efe78b83bf1fd91306260882a8fa3104c20a8ff91ea11f3e6ba8e2c8ecb092c3624075811a147c3b2878100e91d4627681fd1fe634ec0ba8ec506021d423e5c4ed0526098c3e5478589c23bea078c0f10f091d2e031874a8f033fec3c0477d83e21df217ac04105e91f361ab8ce68f8f117c3e347cb83fa472a3e4c36b2371162683e85888d730b3c35c47c78aa242ea110c54f04411f1615d85f2833f067c73f81a28f87127c29447c183e21b7a006c00700190f0624583c11b591efe3ae8b068f7b1d745f247bb805a1ee61ae89388f6f0d4c825888c8f6b09ec2558fa68f67082c37b8eff23451e860a1813f16ad158e30288a28127071c2a781f10ac600040494563838e082c2a781f10f4111962328562889f113c59f428b8a960a2a3d8c98b1ace26223d7cde911151e86049823100121ebc341472d8e5a42a217ac17505ea376210ec21d0f4113d627a8fee8f5f19e43a647ad807a05d410683a106251eae07e85bc8f5307d459447a79e36304a171c337055a1ca40bc8f9d05c51e968b58d2919411e8e2ea90a08f431e8449047499ffe1d222f5c17503fa13b41d1851b0bd636023d0ceed12451d463a88ea68e9707343a5479f96e607b45b244c5808e13123cec11905d51e6e0ff83a31d7639e23ccc4ed03fe3fec2c487808f2f13b400c806103ce3b0c82246999fe634ec12f83011d310a460fe8ff31a763a6c34c8ebb06020a42092c12505d516262c4879585563ea216ac0411a761a6412982d48f2701042b0479188c63f5a00dc48509160ec400d8f651e151e3e2b48d5c8f1b106488a47558916121400988bb066e160a2e8c1430ea9173e2e785d08f0f122c3c3478b82f6078a3c4c8bb23591e1e75685208cff3eec33f4785838644023c1d0051fdd17462e8824e8f0345640ff84ed09520aac0f3801d02f205ec10d8f9d04f2099c18390fb0bda44dc28d477f97ea363c619468b8a9645e410586e30d1642b21b4c54b06d11df60e3847f21391dee20b80b307160332158c6f50562039a3b5c1f90ed51de60f58dca8eef07cc0fb8b768eeb07dc20e4773803a253a211c5df0846387a3aec1f70eba022a110c35704411dc6317832a8edf11fc731476d841e36fa3b5c4830ebd0abe2fc82af0be51da669d8767850e40f239cc55508fa1ce23aec75d0ca90eee2798fcd1b91096612c83ba8ecb1d944878c888ecb04ec4864083810632240928c3a810704ec04147638e5a3a6a3b0c1ef03011d7e42c8fc88ebb1b9c39d475b83ee3d1a07dcdff01f51d5e3ab8da88eb307c40fb8b608eaf3d2c812475582822aea39ec1f11e4e002439e428b89c20a2a3a9c555117d06ae2aa81aa8e4b0c9439291e08e8715543a141ab83ea06aa3a8c26904351d3e60380b118911d360e3847f23751d2e0eb88288e93338c6d247478ad62fba3a2c0f311051d0e23f8fc6834311d40d0474181e6322a39fd0391dd1) (ReplayFast.packedGroup 6 0x34d451b815d20ae09fc0758259075213c200ac015073b156c0468e390ab63fc4026839d169e156c2738ff1049e1f2407f803b1f5a0234241c41501623cf475c90710bee11bc28a439d811a060c2ad8ff101fe00ec27388070bce1dec127418381fe00ec273855b1f5a02c4848824f04a23ae40658f3d0f9241c423781831a190cd62eb8557203e25ca00ac39d009a023400a8aaf0fde1fac2798aaf01522acc7f782ab154e3d842418f8d1ad62adc18b8e35233a213205dc0ff04b2196200ac01501762e5408e8b588177005405d8b57023a2e4a05dc015169e00543d0808d02ae013405d845d03c24074191881b117a0dec3a941e18fce37bc2b290fc817700543d0808d02ae01345068a0b01ba2d940f08039064606ac40d85551dae402c25388bf1d7a0dec25f8b98802b013400a8b9509a204cc5bb4015809a134400a8b9302662dd200ac04d09a202340a180bb08ba04cc00a82031f662d7c2418323106e24c42aa837b126d0056058803b02ea1bd400a8b711fbe15541ab85bc8177050c02684d1011a2dcc18781f50176080c0f083231156382449240bb83ea282405880bb0dea2e24791865b0cba363435286b108fa34842aa835709c61394281833510d217742d544d1816203fc01d808d0fa912fe22f831711610e76046804d01ab11a481984691ed1013606a804d022102460549110809b0244026824980c60626046816d815233ca048c091009a03ee2ad8e2e817b28ac65381eb0d4609246864091812202f406a80fb02622b5a07dcbd5026201348ed845901f6139c12783fd0ab63eb451e8c0b1806050c0978f97204620045f683dd07c641c432682571d822f8a07dc04d09ce093c2ad8fad026228f4605899903d607bc3e88be281ab01a402640bd809a02440348aa3009a139c2ad8fad23b611644fb8b451686050c1ff88010cee0934064824f0f9202f45a08f9720460f141ee83e320e239ac2f682570012421459d81eb1a0502f624f8f230cba1ac41ab8f92812301342ad8e2f025201340488069025a02340268cf30152476c22c84e70ab63eb45c48b9314162e640a18f9720460f8c1ee811716aa02d476d83fd20e220042f682570ce619dc84280fb0d8205b40f581c7017a0012048c04d00d2156c273809106ae329a048c6a30122156c273808d17262e640a1855906ae03540c488b880d3156c7f8404d80d201345fe8187025a3fc4657404d873a01a402684f3058a0ae45e8811d17f112ee1ad84ba873b01340348389058a045c0968c3a80cf03cc01480490db2190c27e8e6709a2019a026c069009a01241ce8bfb167e009c37e81f7039a155470e864d0ca233b432390291f1d0e76094804d00d2018c04680211e0d01ae5358cac80d301341ce8069097e0d740e6802d009201ac3218ced08ce018c046805f180a3bf41a5841117b112fe0948069073a01341ae8e671e26190c5ca90b91bba2e32034c39d009a01a46098453805a0d744934069873a0134094802d00d22e6a1fccccd0562335202fcf1900be395c2518fbb07a2119c1be8293092a14c429584572302092c6c48583020a0fcc2ca83f882930524709444586b22e221ced05900990ac6079814314d63b640b6406986ba01a2109c63b15aa0e2409b8b0c82e338bc65a404d809a05c20fcc131194505c6088839f1af10136026817103f2084c1588c0487330ddc0a1845d07fe39a47a042b18ca6195434481f71812405c39c8fd1040a17640e38beb1b7e2f82109c1190c762f641cf833a841307dc66190171fa21ce410281c70bb231c46df8c9083f304a40b8c04d02e207e45a18b470aaa13cc5a583170bae1df459d8133167a3fbc86941f982e207e40968b9483f300dc0b8812d03572e24027847d06ae0ce43518ced0d5a447476a8f2310d22d545c9813d078a1044233845282e305c40468b4108d22d2c1ab84f3073e0ae425f8157168a117c45b417189e60e7c15c8171022e2d4a0b8c08d02ae1e8408b8b5708d22d7422f8357116d0486222880881230d5c741404d8122084c158804d15a604dc581404d8562084c048804d02422b62026c0910562084c026847d02e22b3c56b81f90ca619546ca8e6315b905c623e820903f204dc7b186550cfa1a246ca8d8307320e744ee89e10646071c0eb8ce9104a1ce42aa8e6103561d0c0b8837b046e1394320862d11ed08261048af0856302b4109c09104260ac2227cff1087304c465742b1a3da402c7f8852b20c235e2109c09104260ac426b433b82623032158d00b1fe214ac830913884270134048900b1e3604a410982b10e7a04c460542b182622f8a109cff108d2151429590610ed604645e7420987361dd2048c04d01222a8c05681cb825a2aba048c08d01222cfc5c18b6108fe3c6c0f881c7170e04ac84b8b6f089e1d5c5bf4091a01602445a3812d172a3fc42959061022e2d62048d01d064602340488b3b1e362d140a181f1038e2d2c22f9097168611a41cf81571179024623e8f97078a0c8c0488f1b01f607c40e58b93038e425c5cf41cb86ee03ec0f88143025a071c2aa8b9908be3f4434186811b1a1aec8478363087103ee0968b648123402c0468f1b1fe211a4295906102ae024408b8b56812311f40a188bd08be045c5ae404d809a024407d81ca840f04c458141cb95a6047c5718401073e2bec0998b0281f7))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe00a904900fe023479e812d049a2d2c18b8149015233cc1c088710a8a175c3be80fa82932d2c00a86e120421ffc23c8397168e1b7c0f880fb88022cea03fc0151e9e01fa078c3f9181901fe0a18377011a3cf400a9049168628345cc80b505620c5c55790210b160e9c1db8b9509e2155c1278de520e21f3c49782ab206e08146f0406b807e203c72c87fe809b0d740c14039892a0df200ac08d00723e8c00a804d00720234054807f125633cc098806b113232ba03fc92b040d013601c807f002a0134046813f01f602a4495808d015233cc121813106ba03c209fcd311fc503ee00a8039011a02a449580fb20b644ba07dd05900720234054892b002a04c400a8033009a2c5c0fb837702863c9c7c480090cfa1d34578804102ea18fa01cc039009a005407d914b009a005401c80fb009a01fc8118fbb1f2e0f3c0a4818f002903ee0468ed30176094a01cc01500fe013407d8ed700720574098813e82bb3e5c1e78fbb20463fc40a4855b17e104fe78d808d02ae06246688c4b199a0c5c2ac813f0ab605720c4c08d02ae050c08c8c4d18a2156c18b855902bb22cc76d8d390b51052623491510bd210c207dc01500fe013401c80ff1dae03ec5f8855b0291053e0978b74829303fc76b80fb1da63eec805803b011a2fc427384831db503ee058803b049100e603f900b093e3e5c1e2804d1dae070c07f8f1b002a03ec0fb86530caa19346ca86890c7a1aec01c855508fa348439c82370eea136c1af83630c4e0e5c2da83fb08b22034668811d18ad00e63328a4f1f76402c81180571dae03fc01d82bd007214ac1bd814e8073015c01d82bd011a3b5c0e18f1b0072194c32a868903ee15540a4414f8162093c83890f904b6075207dcf97079e3b5c0e18fbb204600ec7f884690a8a03ec0fb8fc90caa1a240a4c361046d01fe03f855b0292061c00a814f02ba09640fc415d811a00840a7c015026200540a4808d009a053c08c8c3b017606aa0a4c07f029200542ad804d02ba06241049055026207820c4c07f011a00540268149004205762ad814f041205740a7c1c101f903c67598c7b01e22c620a4c07f002a156c026814f0292119c11e863b06ae0a042088188850300cc25d824382622c6211ec08d1015052600a855b015a18ec0a441898232060e7598ae901e2309a0a7c07f002a01340a7804d002a060c1ab8eb30262156c0e08c7b02320ea462641838c7600520a7c0fd0ab60d5c82a8eb302622a3463d812f0fce2dda07ec0ff00760ed423490d720861bac07680d0817b04c416e407f80fe062403f8015009a02f400a8ff11c5e04c400a804d011a04bc6448183031d02f67178ff1017a04c4046914d025e060c64840bd89ce0d5c05e407f802a01fc0a780fd14ee29bc81389d881fb03f40a7c07f047a090c026803b01fe032a03fc01500fe053c04680a9222210e40468015015244440fc801504b3409c103414f80fe053c2278014829f00547f8807f03f238bc03f80151fe2053c129c131035704bc644414f802a023403f804d00721c740a7407f80fe03f600a804d011a02a488880fd04a606ac58880490ede03c60e680f084a7005404680a922e605261ab8033026233344938b1881fb0234054863b22e60c9482c8653161e2c340a4864c80ff013400a8ff100fe03f4104c131197d03f603f8e2f01f9057609886530caa1a2410440fd81fe00ec07e80b103ee11f420e83970199052635d8ced0d36137c1cc40fd8ca619543268d9519da1aec0fb8d2109be45341cc811d188d01fe31d8c991c5e18ec046911f007303fc01d80b10072057407e81491f5a01fa124d0910f5507861ae8b0c83570d74588415b8c9a3f2409881ef0232308a0a7c04d1e46196c3278f6303c20464610414985521a5408640fb8862056c2f44015802a03ec1ce8015802a0a045b78c17002a0a045b7830f205e28045018b8304b2119c0268411073e09245be8149155607341ad8555046e0d2c3404149809a053c2798a01140609245be8b830506119c2088149016240bc01d80ff0aaa1df44c88b61040a05d41d481ab04b637fc29f856104a6355c73a4281802a096402681c116fe0bcc88d804c84b3005412c8b6f02662dfc1cf8c1684b300545c08143009a023412c815716a20a0408e8b7e850311a42188b870bde117c25f88191e22435c0544259802a2e0c1cf8b7f08022d8412c8545170e175c18b877c84b3023402682ab1ec2057434a905704b2196471c41c1876a3bba01cd09120e60fac1be4015802a03ec01c41ab9f5a37fc1408e4b05ee03d468d81c0807300548018015009a114401c8ab316b23c6c07f813f171a3c8c1ab865d0d6221a41e29043023a2e5201cc01508a201342298389169e0e242538f1b035600e2268c11d16a506ae08e87e880732d9401c81aa88a700542288389094e114c5a744a78fd62aba229c1e10099114600a804d08220e7c2288ab3172a119c78d8b8d06ae0d2c3518ba31d0a11845b48053070d114602680150822114480e83231f0a3ecc101831f06c22492228c015011a01341cf911b08a217e418f83a9155e02a471a8ab68753125420884671b6e02c485f80ff0751114671780148753096c14642498822119c85f83d11ae2395c22890f9094637ca00ac3a9049200521d4c015075241645cd43a988a600520aecf3d06d6) (q (ReplayFast.packedGroup 6 0x80a0c3c01b030e11a40ca4187838601d41bc801b011a06dc0b881871da60ed41af90d7040e38bc65b871d16ea082c2a881ba840f070c1bc808d0a8a35a45bd871d16ea082c0ddc1f31e89061e0db817106fa15140e1807500d6006c0c38f1b00ea01ac04684ed0106098c0dd8c69194607bc1b941bb80ea323c08e8c20830f023464b812f18d61cb45ba41718036061c0b841b7838611b403a419588ce04c4656407580d604a40ca807517fd0656035801b025241248108c151492291c787811908220cf2041c72d0f95006e219801b00d604a40468083032a07bc0db834108d228e451d8bfd17be00f47478762836f04a48f68131181a45bc5f14195800e006c0418129032a04c40358c0d17f2303c8b7816317c6300c2a781c706e50656041812906822ff40ca83cb1af10656094806b06822ffc105814306ee2fa418780ad8a9e40da041c06b2092020c65c80ad025e3232056d04900d641b41714083a3c2196c327904900d602347608131023204bc0ca8c6d18ba06dc610401b86ee13e40fb81431f121b9c00d8083041611b474984b90f09020e824806b02623f6c658407580d6023408c8c41025e02ec646404d9dae34a4805401b89f201ac094801b005e2ffa00dc06b000e1b841a084791d261352003c119000e006c28f808d1bea196c327804d015a020c03a9049016236e476081f3036e06ec62e40758036001c08c804d015a020c6fa865b0c9e009c094820700ea11a481a886117d1081e00d8007023201340568083011a393c07d851f025202347d08a65146a28cc3cc861c810704a40418bd11c9e3e845e740839bea196c327808d2092020c234835f185a07cc53240838a3e3b04041872d184102b602480271f3604a40568c3f20922f62056cdf50cb6193c02480271f3602b48248a7914ee36e40f5827b205d02b66fa865b0c9e01240138f9b02522ff45228a431b723b043bb82390f790136003801b1bea196c3278049004e3e6c08c8db91d8207cc056804d040e2ddc3c1828383d6298452f827ba00a1622103c01b000e046410380ad009a37d432d864f1b7207ac33086e70a3e0234461827b036e178c3cb83530f861bb213dc0b1037701040adcd3b02ea0a1c01181bb04350136003801b1bea196c3278db903e607ac7608119009a1ddc60f88c31fe630bc3498e96809b006c0038119015a01240138f9b009a006c0038119015a37d4676851f011a1cb4010815a815b37d432d864f1d8201240138f9b0a3e04a4046827b015a2f3c5ec8d3b0ece0a1c10d81bb06a6230c5e9427b9bea196c3278db903e6147c094808d0c3a1ddc69d87510ece003c1a988c317d502b61988049004e3e6c28f8129011a06dc0564207800e006c6fa865b0c9e01240138f9b0232147c094808d025e2dd41038ec104f6314c3968c2484f73b043c181b71901081e5eb87811825080e8248c3d230a32b2056c7b917f900961ff8e54800f001c00d8119026202b45728b19025e2bf44ef89e30a3e0a0a003c01b0406006c1bc820709f213840129049160a1efc82480870002001c76a8f370cb62b8c35b918522910096103801b02522b4c3ae8e93004a3972103c01b0252081c56c8ad30252393c64b8ace840f41240468021040d006e00d82f700d604c41a580ad1962333c024808d02323c9c62781eb099602c480382ab04f63d821afc5f108610d2e0948c15181e2ffc09484691492291c1a581f703de07cc60c8be717e613b474780ee86970124793401b80d60d2c09382f700d641241a58129182a291c607870508d239141d8865b0cba2f9c712833f0c9e191c7b18c19003622ec7668c06869704a419e813120923d3c607433da0922f6a17bc06b02522b6c08c813115d6461458d42e3826232c216ec50f06f9059e45388e902ce235216ac4f90ab90af66768df48563158c0328918855b403c7dd8031008a0a041e78e250ace15dc6d98f0f0f5e088a05bc3a5016d0aa672b8f19230e0ae2146d00f03523f62141c08d0f31090e717849504860952140c045236109867f884050762391419f8b7b0b321a1c12742599fe210145bd824f0a8a1e8a12ac4ed04961c9c3628253876e0cfa0bcd15903fe13b41d3824302f239dc7858ebf02f61f6a0bcc1ff09da0edc2f3833705c605e452a8260849b38943aa833e8493004c19e83370925090e0ff84ed208a1ca423d423d9b661f3a11cce2d008a36cc8d7421fa0be0d5c25942099a7607f43b3879706a5080e23e8e92808709540218db31bde42a40fd84910912436c10f8583075e18da0f0c1c50056191c33d8f30833f39f42478045047207f40ba819f0383010416a8059052103c683380f1035606262798188835733dc0bd8e5a8313078c6de8203055a0aac721414989e63ef48e08da481e3419c2798e25067e004c24e874703c636f486f841680d701ac0468fe3015201ac00a9021074e38bc24a8467076e023c0468148811f10446db828c80ff10442318dce80d701fc00a9049011a03ec05a81491e7a04a40988c11062e01ac054911519e60e040c480f080d704c400a90490252304418b8c0b028628fc370902100d60e9c1db84d709e207dc2ab824f011e41c41029012831315140fb8e1c8307139c7d6852082bb35b4412407f802a023403f8149a092032407dc341004101fe00a90491e9e01fc5c9812d1689) (ReplayFast.packedGroup 6 0x1362ff845b123220bc00dc37b120100060438083003601ac20c800700ae2e3c78d8f970ffa2e741e28f1f025a39ac33b8b4900120004026874d1bde2daa02bc01b00ae3c6c805849f0106151c27080c1017a001c3eb80930d163c0c5b38b7516ae04e684d85371fdd015e04180c1017a021c02b806b000e1f5c5c580d188ce3f62060c0870106006c03580072042058c1d383b7171e281450380930d1606445b183b916e102f6043801b00d6001c5be8b851e363e5c5c083c508ba1cfa043c0830f66001c035801b083202340968b490ffa02ec3fd40838036015c0038a151426020c5cd80871706408408e83a7076e03045ac4087800e015c00d808317363c6c5c6806b22c62e82041c00700ae006c22e806b1742478439f865d078a1ac47cb8b8d009e417c0438b8280cf020c6968d1e803702f4033805700d61064003801b20b23c1c068811d167e1d64817878316a1006e00d80bd00ce01ac0038ab515561f5c55840d1800e29945c240bd80ce015c035800717422acc3dd8b8280cf015c0038067010f4124438406780ce001c0359049025a2d22033c08d1f4613848248007010e2ac45a28b9f057a019a043d04900d6001c04383ff025a2a8c8f18365078a00c45a0405780d603440ad8155000e082c20c808d0a9e02f455881391716058c80580571f2e2e7c5c083cf08c20c5c08e8b570fba18145a2839b032a061c4de8f9507ba1bc20c3c7d9030d06560ad800702aa034405e8ab102722e2c08e8b570fba2d140b18b81201602343b3849716ce16ec5ba4187908640044244139800e28440468c9f0dee0d5c32d8b810cf2412472786e120422d145b3847902f2176a05ec00702b605540688df50cba1ac45088a0f011a1eec7af8b81171641247278b45027202f45ba415588ce03440468e2f1f46125478d84ed0526098c0aa85d3030e064600384d0830f001c64f835705e506061bd8918802b001c5c38aab0bfe00520b8c1d70b1e24043958d67218e23f447f862711b1056e06883790286056c0b88133079905c620c8007011a45640b88a1d0f3216320b8c14301a20de40adc0250da6198c8f040fd8aa2424a068c0071432285c20c808d02662de43cc87fa817b05e4126408388fa440a03acde90f16160a017c35906710056024820b0a4d001e00a8007003702347d14015805e006c1988015025201d404180bd01a22f9c08c81ef09da2f6c4cc8263182903461988015025202340c0811903de18743c08bce817b02f4041802f00360cc400a8129023204c40978bdb181e0f2c5f940bd810601d4017801b06620054094808d192e2f8424b812f17b9020e017801b0662005404180b781fe00ec23483b5016e449476b900b0ad23372041c083005e006c1988015011a0344098812f017a02ec64840d19e363b5c8058e970fba475466e4083805e01d400d8347010602dc19880150262182426540b7859203f2041c02f00ea006c046906d01760d1c08c808302621d82041cf430662005408c8c2880eb00bc00d8331002a023402ac03d09da056c3b18d3b1fe612342438287043609f41c8824e805f015401780ff03de07dc3bb811900ea309c862911e80eb4244141405580aa00bc00d820b03023f2432a864d0d1233b46858c33008e34fc0e1846d046215446648d3f038611b419880151e361f740a1811918a50156017801b00aa0cc400a81ef03ee1ddc64187830fed015600d802f0076015403a80d11f9219443538331002a02dc04140d186620054094811913323c9c3a784c518e902de03a801b00aa00bc2338fc90c9a0cc400a80b7198e04641ab87e318b102de7e486510d4e19546ca8331002a43b423e8c75083a155439c83970baa2dec660811d219a31243c18c92810733148768cd880eb006c02a8331002a00bc0468ed71e3601343ee87f702ae1fd423e841d1156070c7e486550d120cc400a8129023204c461481910aaa1ce47e888ad025e0c542f0405580360cc400a817d1b6200bc07f803b00360cc400a8129038e3f2420e8ce90caa19441cb8009023219f43538f27000a091406880b118aa3c6c743874e805f006c1988015006604a40178fbb00aa3064523811902622f6c607840b08d23fc44458ded0a8a137c27b8d6f1eae367a02ac01b005e402c24f807506f204a41058055067501d61bc801b005e402c24f81291fe2151410580550f4e04648f08bd90cc24184373901a80ab194c3748784805f006c0178469006604a403a8055006604a402781811f3607bc3bb9139148a290c5f284f51f6901d61988015025230645248a47180e194c0fb8119133219545ed8c151b2a104405b825907660c72017c01b0662005426a8033025200bc02ac75d180900be019804f1f36135a00dc02f20420edc1d386e108f241241a08075003604a47498055181a304c5228a43023a03045ec4055805e4124810834122de02d4824806b011a05e43c0841e805f01d41bc806b003604a4046805517f628e451d820b005e3c6c233837d17ee30042a286f7062e128433089910dce07bc0f9852517be2fa426f803d0ec636cc1258ff880ab061c69f8055008e006403a806b011a342c33086e7032a119c39d817106fa15140db81eb03de07cc0dd808318b906ee27681e71a86078a0dbcd0b0cc21a24105823302620c5c1b091751965065600d81190262))) (q (q (ReplayFast.packedGroup 6 0xd42a784ed049e010c01b8a69227e3222021ca5d227e31a201bcdd1040a071c11886830cf2071c6f582b5006e1b840978b7e806f3744053851f08f234ac002900b006e1284540913f194500de1618844806b00042a7851f144e2f1c01a8bbf204245bc7378179016900d60008bcb0002147c59780331f92195432886890d4e00d45de8497178a08841ab8bbb067211e40b0403580020c440df8233038e081469d8bba802b153c55780151632138401a88ed15e100d600a8b19000e00d432a8d95020611e401b8e2d160500de00a8b19000e451c01ac75b0ca62b5c5818043222500560038035002a2abc01b86550d12476411b403789da277c4f18fc91606444c88a912f07821db200ac00113be278c5618d3b033e2abc10287371605001e0038015006b0c5c58e4015802a00d401b804e80d700f4159404f862e2e6201bc1eb002a07bc01b831718fd00de28f8ebb09da3fcc01b80499bd60ad41274037861a008e1d08db31ff600f40288175004634ec7f984ed059e029c6f5824f06260c145498393082e11042d68714802b000428f8036800f000428f8007002a00de59781f303ee07bc5de8bc717763fec3968bb7023e2eba00ac015006b37ac6e8892f059e00d43bb81f7151a1eb201ac92f059e37446f58b95141a07d43d68b72802b00540f7805103d6029c6f58035006e00f403c80e109da05d47f982f5049e008c08580b8806f0144053916103d6456c52e8ebb01ee443201acdd1040a014405391611bd600540f781eb038606c411a84ed1f161a0c1278669006a075475e829f00de31fc42b87150bfe110463c403589da093c1fe8dd1036237ac09e803d03a205d47f98d8506260a8c08580ab0212294a00ac0511416283489f80a71bd637448b08015036213b412780351bfe03946c2403596fe1b040ea8ebd053e21444268b991abe01bc0af401580a207ac0539161141a44fc5bf8dd11bd6282c00a881f10522e6401a86c109da2094127850d0c0201bc1c64035807a01cc1608078802b014428f80a71ba2071c5b2803d00f240545c490dd0942213c14c809c800f2abc0038b1903e607bc57e8af11ff644b2003c1f7155d000601b8015006a01ac000800717262e5c0278f1b0091013e01b8001002a001c5c9803500d62e5c5578113093e395c024c7b3171100de7f8803500d60b5200ac04f006a0124829804f00c600dc01a80830a96412400a408380d6001c8248b84809f00dc8248037006a01ac003815b230a013c5558ab5017a2a92027c03702b60ed4234806b000e03fc027808316f23b4406784311d921dca041c007009e01ac0ad8037230a046c5ad404f82b600dc07f9043028610cc01a820b1866198437391bd093e402c0768ed0806f02b40ad846901ce00dc027808d0866200c01a806b000e02dc50e8b9106d2020c1e6404f822e001c05b8b5c806f00d40358001000e2e3c0278ed50cb61a940b98449006e4192041cda905563ed40418de082e7013c76a865d0c8e00a46fe40e782b6023449580a91f2e061c07386f502b63fc4495808d01f602a40b98187028600d4270900b093e1514781800716a200d4003877f1699061e046815b125602a47cb83cf20163fc424a8fbb08d2061a0b9c08d02b624ac0548f97079e402c7f884951f7611a40b98187a0c211cc78a4173815a01ac3f94015806a01ac0038b8509c200520adc001000e01ac5cb80b717310556316898a817b100c39240ad800e01ac5a480b7169502561b584e909d6141c87b4035806a0552049c27f04da04145734035806a02b404a809302fa0004003820b017a2dcc3cf830f14ca2abc2a78f1b13222e2205ec2c9015b00d404a80ad16ea0f3405bd1e104160632056c03504160de40498001000e07b418780ad17262e7c2a88991206e2e2c82e87a0815b0c3c04981ed006a082c1bc8143015900d604a806b01260004003808d172e2de423480fb03da0c3c5c2803505520c7c5d28b9d08be120449182dd12c100d6003806b011a00045cb80fb170a02545bc8093171e013c05e8b9d1daa196c32e86790c8e341c55a80b7090200d45a440bd80d6000400382c9172d02560358001000e02545cb906d0796201204ac001000e082c04a846708d22e645c9855102b5025604a806b011a0dfc24b80a8812b082c0498001000e02545c486f70cc21a245cc83170aa2071c11a409584160de4003808d01f641b41e582c90f42025432e86b11786151405e8187072a2d7205ec007171605cc5c04093817a024a0c6c551030d02f605e815580d615740aa41878cbe1b3c33086e706f217fc22f8143227638520aac00700023fc45ca40bd8002001c0358e4f017a2e5c7398b7f02aa15145cc87bb155e056c5c98f1b22c62e220adc3170bfe3d0422f86610d121b9c3688235098614a20aac001000e393c05e8b7f1ce601ac0008007172e1eec5578e2f17263d04330865d0dce1ac40b98b892016127c2948b98825715f42b4848720dd030627681fd0bf63fcc0ba84b4817b01ac04684ed03fa17ec7f98f8b06021da40c6821b02ee09f413485eb091a38fc12f40938002001c0498b6905922d92049c00716d22d9c003800116ca024c59d8117169a0f2c0958b5e8127001c0358b6b23c2197c367800116ca46145a685bf16d9021e2ff845f12d5020e1838f210435015e20785c9049d) (ReplayFast.packedGroup 6 0x12c27d40018122078c06580010062061c824835701cd000600080910196078a000c09d021200c40c38371064e015405e84e10122078c82480e70002067c1a686af227a1f32000c047020e001482480e701fe00c40c38055017a027408490910002391a018c09d000a013c03080e7008a3894018917f07ba0372030c06100ce02e2030c09d0212015405e854709c2001472b8f1b1e32127c08380610dde36bc73c81c30ef1019e04e81090122078c02a80bd01da041c03385d701ed03b604881e3025a08c422e809d02120dd41928055017a13847cb87dd078a42640cf40dd817202740848055017a02440f180f70bae17fc22d87b0809f027406e8107009e00c409c404f82c6055c00280451c4a02740848055017a151c1cb80ed009e02440f183d101720ffc1e784e1084608f40c641638122078c1e8845d0171055e06e810702730d7407341238d761c0a06ec055017a027408484e10122078c0028f9720163c6c1e280b902c60dd422e80e702660c940c690990272067a04ec09103c6001402780ed025a08c4099818d008e03740834047813a039c02a8046819704b411840c18b361f1202ac0550212001402780ed0182156c0ba81fd1fe60b1c3988d0d0fa23dbc05f819a81830154084855b0122078c002804f01da03040fe8ff3058e325415d8d0d0fa23dbc2f68197090e3fe40cf83910716048c06982308183139c2ad8f6b0326145205dce65137a145202ac0050a3e03040028e4f01ce0154083802d0122078c0258f5f043e1abc11886a5008200bc23c851f0ec6001202ac0050a3e0152048c0050122032c02a80bb019702447ed40bb820e001404880bb018308240c340bb812204242a781cd000a3914073835d1ebe1284359863d1eb60302048c0cb0122032c083855b017a02ec0c3804b000a391482980e681970e2423480bb030e106411a835701ee0c5c002804f01da02e422f838712a21a842a940bb817608c4065810708d21f84404824c819700147228ff101ce156c023c0470179030e2ad8f5281770e2400280b90176041c1cf819f02ae03dc0a0846921b20c7c25f40bb80c60082002c00501ce02768248231022e067c0968f4f03c5017e2ad8e2f101d001602f81e3013a1204002818706ae0cc423480bb017a0c8c858810909e60ae407b898508be02e205dc05f03c60274002818700d20884084405f813a1204002818706ae0cc474382210d5204246ca84f30176156c71785cd00be263a05dc09d017a192c07b4005813a02ec083800501ce0d740e481d70152208202fc55901ed001607d809d0176041c0e481e30056412411880cb017a11fc12380f703e2192c36e867b000a030c02f80b88187030c36f4247821245fc05c83ff06ea091c36e867b0a8e11fc0f8874d001a002c7944247821211fc0f88102819702ec027867f017203dc22d80cb021200c42ff83cf02e24124118804f01da0f7419f81170f0e067a065d0490462013c07691db09ce1edc2518117033e148412987d281773e5c05d80e720421c8c0b183dd23b502ee05d82311e3604b40f18ff10196091c126c117033d091e40484ed0ab9032e04e80b9025a078c23484810662032c19184f3101203dc0cf815708be050445e40cb8ab63fc409681e281773b5c05d819f1e3602e40ab81410cca402c76b81b51e3602e475e81d5053e03dc18b84bf06f6134a05dc03b01fe02c475c80cb01763ad2023c555039a414c7e186ef008e42f40c342458b3e0eaa095c12b077e0eb424682cc800300043d4423980022ea211ac001093508c60008b2284170004514420780022b1a101c001159107d60008bc683e700045db41e380022cba0f0c001176107460008a1e837f00045d741bb80022e9a0dbc0011441067e0008b24832b000455d419180022ed20c6c0011651061e0008b2c82f300045d6417380022b020b0c0011789056e0008ac28287000455f411380022af2084c0011669041e0008aa081ef000459b40ed800227d2074c0011795039e0008b2a81cb00045d540bd80022cca05cc001166102de0008bc8815b000456240ab80022ae204ec001164d02360008bba81070004565407980022efa039c001144d01ae0008a24809f00044f94049800228ba021c001145900de0e3854f046d00d68598a671aca157a011c1e10d09005600b800f01950026450860f113d001e00a80090a96001c0118035006e37446f580a7059e07ec3d685b110722a0201bc03d1bd605d40748dd1041a01440539161059e27fc05a8dff0d7100d60008023165e44c408c8129176e1e0c5d740238a96138401a82051ba2008a01ac54b09c2008c01a80430d7e2d9201ac47f038e233427f402380022eec4768b2e801300542a78007006a0024546913f1ba232bc102802318f6071c11886830c9e3f245ca4023806a00245468a8b00d5002601a854f0a3e13b4004915903fe08ec75d80a71bd63744127806f006e3fcc01187ad05a616b43908a92806f029c41d8051009200dc5068b7f16ca1b045cc81c7106e20740838ebd1d12057a024c03f1a0100de6e88205006e368c8874037814e014401d8d00801313b401a800900923fca004c0350a9e00dc6e8820500122d946308fc90caa1a2470340099ba2081424081c704621a0c340864f0cf21ab47e48d03000a2dcc004824720be2d0c8788b88806f)) (q (ReplayFast.packedGroup 6 0xe423380930501032e13080ca81a319543448071038e3f4456e82c5023e061a065c13115e1031e7fb915f1f9e3dfc29586f90896093a024c04900e3010c06840499fc638bc021837b156627a40244069800202140c385d10806069a021c13900d2031c69d82110086042403880ef04da27c44f680cb13cd04e60638d3b0086042403880ef04da27c44f689e7068a0c5c22f85ff044103be0638ff30b9e07f47c584ed049e010c09c815700aa03bc34c4157818e04745528ffb0fdd04e609c80c703fa3e2c276824f090e123471f9071225d04e606381fd09da010c28d813100aa17c434c4069808604240638071015a34ec7f983010436020c0cd806904d20c5c22f83450441042606380711cf63fca083c4eb049d031e0638aa7020e04e4063804315ee153c276824f07fa01c4579837503ae181457c85ff062e117c0b881090b6a18e438186bb218610ec0c3813d1cbd04260ab8181021105c622f85ff133e0dec4c5415789b204241bd89c48273031c089804315ee075c276807115e604e40ff860515f208ec2ff831710be20bc42b84d906420a6c43e4139818e2a9c083c12f15dd01c60218107059201c402a410780860b2405e40c7818e041c55780710271050623388fa8273041c55b80c7155e2ac422d800100862ad42ff86050a9a04e4554817d03ae163c0b8891906f607fc75d814101ce055c5568fc10942244a0a0c8f5000212041ab890b04162ab2083c0c7008602f2063c13902fa010c0838ab515fe031c0f78b211fa21a0c3278fc90f3a04a407383bd15b5041e08384ed10121e72083c139155207fc09c8aa9020e010c2768ab7062e05f42c781d70572202412786051562061c2ff845f022e05040b888e5154622a411d842506423e9414780ce820f04e40a1810702fa075c054868c841739e48af4139825e010c15b817d03ae163c0f6830f02722ac418f820b118d04e655a858f03ae10cc55b8605063e04e2012c375004908864b5837b10ad082e1058055043f04c4038420b8572142c2324071800204b40388aa2817b04c402a40698086080c0cd80a90a9e21e2021c55b02da02f40348aaf156e0c5c23085590416087c02180e704420aec28981ad12da25942408df1154e0ccc1008e6d12b9088617784e70ab6145471b84cf06fa1c047e78e2107c6019c0cc85a10b1d087e05e8069155e0bb408e818684170bbc2ad8f51210a0aec2cc819f0bed082601c8fad099e1f24251906b1f9d02f68ed816d05de156c273846708d2010c07380bd1f9e1c043658dc683c70aec68c40bd89ce156c2678d0d0a2a06b40988b0d06ae02f20eec4ed049501c608e80711549067e2ad8dc7042a07fc37d806f1c160064708419183221b240cf842d007204b40988a07168242fc84180411ff20a420cfc1910d92067c0988b62833f0644364846703ba07340cf81d703c60df42a2820916fa32ac0f791b484130d744748eb308c22e420f1c4672092024c01c84ed048609543b290dd067e09241a141dd8322119c0cf86c902622ab20c8c0011f463c6c2768263024e0642039c033004e039a035c00100e601ac0f581ef1a1a3fe404641c98b2217ca0cfc0a706fd066e04180ad0bfe080a077c2a701dd011e023862d0c42247a0c6d0a7154d061e1758aa482c71e7455281171545055e021915f02ae3fc421e850501b9055e6e6804300aa3f3c8af8e4f00ba0dac06e833f209e151424a860507aa0f741db837f02ae47540c380a5040a058c5588da315e5061e085809b0519058e0eb8131156a163c0268ab682af0d542558f7d0fa6296a06ec355090a34ac3da84ab0aea1be413a852102b1010e2ad82ef008603747e7838f1fe2105c2e58dc681bb0bbc2ad880f0f92343423a81dd1d410266273855b101e145419f83a7065d010e273855b01ba010c007805d00b6026429f8d510685010e2ad81210086060a090c34305de004c10a8f911c21037606e82ee81db179421440e781ce2bec0978aaa81cf039c0908b0281cf03b420580e681db03b458489db13b2093c277897e827317fc47240ed81da001c090c131155504264c589b509b2240207bc5ff10bd03b655580ed02322b8a076c40b01da07dc12f8b0681db03b432a8f47230a2b4a076c3c7160e36547cf85d508d243d2073cae302322aaa06ec2151b2e028c00c80591f6e3e440ac40918c0e054c04840bda37e2c72024c9eb025e04640988b7715d2048458c400586ae073474588e7000900e602184670071010e0248043092a090411f8ff11d4204c403540498086090411f8ea10001010e01c826f0af6183424a8265017a082c021804901970c5c19080fc817b11a4137857b0c1a032c05e8a910262286a05ec469092a09bc1328317064202f2065c26f0af6183424a857f04e22a5c54c82850aa20c5c065895d07ba0fa47e7895f0e6612c4541834912dd032e23480cb14ea0a1454c8a970aa20c5c06e839721c227941ae8df081bb29d454484950ada16041e18a4107362572065c46904de15ec306826520920c840658a890262283a065c0cb1522286c09b8a4a8197125418b80bd81fa285c0988a8e81731e24785409d86120362048c3090145002600488a280cf246448a860f122d01863728f110d1d01560038b1a809f073411388cb04562362025c3590009011e472861311c500c61ae88e8800b) (ReplayFast.packedGroup 6 0xcfc1db83a70762022c0468467011e032204cce0b00010236000833f0762022c077800101160cfc1d88343001e156c8ed8e2f00fe048404c408b867e02dc824808b07620d0c00880c9016a023425440b7867e15741be83e9099238b437081d6815b000404d80eb0896042c0f440ab8d8602ac31286190c6625ea055c0ab0c4218b44e440ab92ee184c4bc40a985ce3e1c174408d8002026c815408b80020cfc1bf807f07d20e041a1800f014238b437081d70db500fe000803f00a2029c810837f07d601ea044c1fd02561a62042d0b30001020e1358ee680ff46dc0004079800210440a68305019634f2039c72f00e6269430b89a080e7184431189a280e31bfc31480710c5a18944b840718c5225cc31989c280db00041358277028e0fd2035c00100b2051c04f4069882a041a02ace910001014e1f2847d2251012644e889b0c2a2242019cb9116da01b45d2402183ee218a000c001026200cc06a802080670084824807900d2000c024803b000200cc03891db0ab6139c074845908ce156418b811903e602c412787c90826105407a806b0116195434486d11fa208cc0e181c7040a3b5c06b808d0a82014c178805480e307d4010904900f201a40008033000607dc7f490550caa0d5c34481611dae070c7e880e880d30004010904900f2018c038816d00d101c61ae905503e901a600080630042412403c835d01523acc213872d0119010e6df80f0804301c40108043037d008607d806900e200840398179000201fc805846906fa04640dd90610a56157203fc46906fa07440db809520c204640dd407380e60784000811904720f2c0dd407386ae4154000407182520002034c0010252039202ac559062e17f430280d90c72139c7b582db03d6254c26c8fd08093001c05b40438262000201ac9971d81000e00180010086081c0fb80830aae00d40a1805501ce01240ad85d7024e04dc0ca80ab0f0619d4089404980060004024839f02320652024c05501ce0c940018043040e020c2ab800103ee021402480ad00fe080c27083751eaa012400180ad04060dd4021820709c2066c02a80e7064a000403980830aae07dc03f845900d23664580405580aa000c81940558006000403f846902b604dc78e80aa806b000c0218207010600d42708203000204ec0ad839f024900d60018001026a02ac82480030002010c10385d903ee155c28086e30cae3f24073400d8162027c0518f61001e016411f83011e660d9a005cedf019d000e01a80431566002c073847d001a2a8c0388aaf00922ac4044845d023a2a943c18aa70006075c2c78323156a1d0c47b837b0179003603880350395002e0388035155e412409c400380862acc55381f100922ac41ba854b07fe163c23f800d02063ca436e800b00063cd201ac0710262015410a84f3011201fc8979115055602c47508d1d2242004c799814b006902f685382151b2e028c00c80591d4211541558158811301c404487ef155d02268898071821202f403880490086022422c860506c20c7c09980fd15662ad455b8aa90fda152c2ff854881fb04cc07380fd025e2bfa07ec36108b201fc02187771f9219546ca8689028a2c7c2ff822101f9051622c854b020637c411b82330666070c10287f9109104ce024814f1561022603f842b021202f403880e70086102c0c3808902322acc55a8aad0fda391a044c071017a04241fe840b030e04cc044836b01ce010c1be915f201e151424f822303be369c1028119064a010c5598ab506ea1ad2099c04902322ac2084c0bd00fe012402184f3042a0b1c1cf91ab07763724203837b19c63a6415a854304ee09d4133909f095a0f6c2b48d7307e102f623480bd00fe3b24404816281f3382c16c8ea0817b01fc08489d1139a0ca42348d5908623ed476484070bde05ec4a780cf020203e470b80bd05b201d2084d07d0f3901c68248070817b101c7df8e171c0901c605e8f4f00e2046456640bd826601c67a7812900e101fe05e807f00860ed40a2807f017a0ec4073839708fa1dd205ec07f13a227341da83b3074a2a8c08b8817154901fe08480e7017a01fc099d049154501fe03f812d00a9042603f8055021204c455a410980fe0154021810902622aca084c10900fe01540998139825a2a8a099c78d00a9042603f8055072e0a2c05e8aa7026604745548783154902f605e807f80fe0424098815b076a04a4055411f8aae4232084c109076a0e7c0b1410980fe0e5c024804301de039c084811f0032384410a84f30092010c163830b0a8611d47e783d5021607940f5841d08fa120457a410b8606042c0ac411f842a13cc0c4824e8213429c889807e81df085401c83a7076e419c0688e2d09120522068c21501e101fe1cb8049008600044e889cd01de039c03f8aaf074e0edc55b84f101a2093c23c8e2d19ee08540c440ef80fe2abc0218ab3072e11f455b80d180922ac40218ab30dbe1fb40248ab100862acc00087c1031901fe4e689d1076a0ecc1d28aa309e22024038c11715490126024821f155e10141638070809301240fb807e8197045400b8db480ff01fc065904901cd032e06580490ca6194435386c900e243b41c481311619032e024813f20aa0d5c0b9407f80fe039c7d180710d92084c024407f8092032c08c875b02620bac03f8ad6819701c419680d10196)))) (q (q (ReplayFast.packedGroup 6 0x156c80781470276061c056831f0d32428c0b34089839a3fc42ad800d170a2e1c495837b062e0b245c0860508be17fc0438901016e0602014c0f71fe21254015802d005200345018b6101122cfa07bcff10ab615140da811b06ba0b245c78b910c0a2e2c0b880f682373fc42ad90e7036e2d241e38b5b20da046c5bc41b79fe2156c50c849508d2025440487f0836b00345be90e7170906c60e68020835707341c641a7836203fa0cac149064102be0a480ae811b139c2ad808d239d064e24f814681fb016c07e80a08317032c07f418384fe09b40318ae683030a5c07f417f80a2029c01b803d00fa027a0b7c0a706fd056e136829d1baa096c79d41598326428a09ac1b5053e03fa097c89500ca238a095c24f04be14bc2ae411f825614cc0a340f181e2378a01bc051014e0282011c35d0902008c01b407d80fa0f24001410583f61e92031c063020903fe03181d880f7018c0e9400380f6000a03ec07d000502060408002816303fc001403b8076000a053c0a7000500f601e800280a3014400140ad86d602b2030c0b100c1017e02f8604822f03ec6e440f3839a1bba036c27300d901e603c8d6680f7014403d407d80a201f206ec0fd2241036e07d8e0081af03d437d40d59f762a1a068c0b70d42049a05cc09905a20602057c2970641024e00982508123397c04d84a8811741cc1f0909080c3005c057816080bf015c0484047887e111c16580a2808b13b456f403f81ae0282019cfb5024a1572010c0470d1d00360458039001a017c0108fbb028e04fc05c84eb01b9008601c904900be024c045848b001a045c01f8003008a07340eb8021201200cc18b80d517120344230819106f61434302806081ab00fc0018021008a4124006805f00660c5c04590090072024c3ef8117039a075c0688f0906b60dec5cb846111d1017e045800d00be4024824803f000601140e681d700421574019831701a312f42ac85931e22237a019c03301e6035202fc045011612740069049007e000c0e681d70042051c09f846f1a5e12ac6958ef704d2471c06d81351ad615740cc8b4b234e1d12006c0450042017c097800d01a22d8a006c12f00be412401f8003039a00840458479023e2e445a0800d1719047e022812f01a304fc08f8f4f01a1047e0458039008a04bc24e8147094604ec0bf813f2092045c01f815906f6047a0accff1019104be82480390116024c2ad8183019100360f8800c80bf0d1c02f8021008a00fc00190490fbe07340eb835b1a0a10bc32286490cf21a240978b6d16762d7c18b8fd101e623540f5888119fe13cc0ac405f80be022a097c045025e07ac04c801303563892097c03f008a075c00181cd085e008482487df022e022c23c8fd103162e8c1e6816f0aaa060407c88ef05560dec5ae852d1ef1045e01f8003008a07340eb8117025e208a08bc03f000601140e681d710420dfc010904907d601fc54d8116825f00fc0018045039a075c010808b072e41241bf83811c4a208400780a12352051c413811715360fbc260411786b62d02076c361063e207a022c03f0006073408b80ed03f6011471283a70072008401f8003011611e40ad823d055a281c4338a18822f022c24780210aaa15645d140ed9c8a412405a4021807e000c0e680208127022c2458485007e11a47f880931c7e09140764021804200fc0458039209211a41d88ff101263f9c0108f4f04c23fc41d884691c8a412401f808b022e047e0a38d2f23520fec09a80832215045e0108f4f209200fc001808b08f2045c0f787412272412401f800301d2409c604411780423d3c7229049007e000c08b81f701d2409c63b411797ca045c61340218042047c09d8fbb011600e482483cf0f0e2f5208fd04901160084247803f000611e408f813118061d04638411f804e439c098812f023e1d0463e804318c1047e6078bed0087065416340218042412426b4021a09200fc00181f701d204a401f8003011611e401081f7183a409c2aa812f0fca349c1e6813f040a010a074c6fd1a46047a006c0f301d2047a000c00d000102460488000817b02f4000419f87be0002063c0c70001066e104800081a303440004195833e000207cc0f90001037606e8000831b0704000418983be00020c3c79b00010606750800082fb1c2c00041798b0a00020b9c70f000105b6235800082c71c0400041618cce00020add0a70001056611d800082af0dbc00041539c7a00020a8c55f0001053e7088000829b3aec000414b87ea00020a4c319000103860708000828f457c0004145a2c200020a1c707000104ee7e780008273365c0004137a106000209ac6f9000104ce6da800082573dd40004127a0620002092cff70001048610b80008227371c000410998620002083cd1d00010296052800080b7016c000405980b20002081c219000103f6106800081f7085400040f584220002053c0a70001014602880008147028c000409f813e0002050c0a1000103c60a6800081df054c00040eb82a2000204bc0970001026e04d800080bb017400040e980561a0c34286792099039e40a884700ca207a072d0190001012602480e5114a18b444b40e58c26188444a40d79c2e000206acc1d1812230c5a540cb8002016c14440b784d210da04eccd502622e8a047c00106160274051408d89de161a045c0392092) (q (ReplayFast.packedGroup 6 0xfc041816701f613cc00086c70056029c0108033058e019402482a102a2021c06f810b01b9020e000803f0d8e00ac053860b036100fe13a826701ea020c043803e80af05d40fd8126807f0004053803f028e00ac02b81b0810f00a4041803901ca0b1c6b9856b0ace15a420b817d0959020e0b3860480af09d4023802b80020dec1f483ef08ce05bc015829b0d8e35ac1a282f900ae0292040c3d9027501ae0b6806f014901a665f8359195d015e0148017019a0434064402b80020dec053846707de181401540478002029c78884af0b26073402b80471212244425b88f280af23e447b84b711d1011e78885930c26059448984b7121500fe1338275039e12aa01ec06507ce0122019c03d12ae00cc4ac403d807a262431089a4807b18540aa402b805600f401f86150562267a01fc8a1133a019448b403d8c5608b430f891e805700041bd80a7005600f43488611025d00f64ab861112b100ae6f8889300ca237a012c0d900ae181a000c029007e000401581eb001a009401e8025005200fc015892f026204745ac81f11699009601f81eb000200ac01282a502860aac07a80a8804b00fc01584ed008e027c0a28024808f07ac00c805103ce428c0e682ab01d90096000803f03d613b428d8109008e097c035800d021639440548593063e009201ec4ed0a36097c7f18596805700ac01f81eb000200f4023815f032a02bc38f403d805600fc0f580a30dd60672015c03f03d6000401c811b008e00f4034800f032e028404f811f02be032c2d6859308ce1574015812b090e41c40414069807e07ac034803d02ea011c7c0802480d300f402380012076057a01ec03d015e00fc0f58dd9051e065201ec047007a065c0ca829b000206aa015cd73004b057c000c039007e07ac07e802502ea0004014827704f2099c07a8127208a17e2000c029004a00ac03480010bf101a6014803f03d6046c0128ffb1b66067c0e485f30b3216740ce855d012900ae014803f03d6046c69e8b4f019200a40128db3215237bc0578d6d20761a72000c0291fe6097c0348ffb056a39b405a89ff000100960128081005200ac01f831703d6046c27682bb214607342ac882901da207c6b680bd05a63cbc4604081805200fc098892e805700940018029007e07bc8874025807e07ac08d8039001a00940c3894d140613b406b80470056014401b809f1fc601f43ca8088805700a40068b61038e2e142a88b7f214600ac873804d03222e02012c029007e07ac08d802516ca2e5c2a88007038a1d2c85182bb0d820572012c029007e07ac08d802516d607c40f68ba116f2179c0e38559090204b45a480030e96428c0ae4025804a428c0e6835d1041009682080810baa014404f813d00060c5c718812d168a1f1c091802480c73ab41974061839a017e38b86e4807f00a4031805f007e02f40238fe300c2021c07083ef07da032c1c2859105f6144415780d3001e0582043c063000600fc05e80a3062e039a01fc0470052018c02f8039010e06b438a869d08ce0bec288806101c6030406980cf001e0384080803e810f018c00180390b4a057c0a480b7022e02bc76f80f7071902060ca80af05320202031c087011e0484031815f032a02bc14c808100c604840af80af035503de03280f6824300a405e806302f6032415586eb05c9047e09c8172817b0a6c0ca40878052021a031c02900c6021e08480c880c7017c0bd83810a22018c05e808680c700a4064806b057614442f98569018207242bc8d6d02fe048408f84ad131a0f6c031417f8a221572031c06307ed05ee01480b480c7038414e806282e70db4416822d10a904e61b6862b0c22215a066c017001e0332071c0290aca15bc2f940cb8196215c42a86131095032e065887f0c5a21ba065c6150c4221b2058c02901c5000e058803b0005028e06580390b5a0a7c0c5817f03a9017e0238841014620c430a86210c3620fc41a883d1ad20fbc02f40a3832a02bc14c805e808f011c047405f9026207441980650101011e02f80470c060e0c18d8535089a028a08dc099003204e208cc05d026a355473a411784da09e419040ad839a019a042c62111bd01d648c88fb0c420692019c61312a100a60148fdb015a00cc27982b902ce01d41cf811b08d203940558135036101d61638407010a00e403a80f902f617a203ac07509e60ae4163840908d200a408b85f5031216441e9407589e60ae40b380e5058e101c204808501f60e7c01c809900ea079423a85ef02e63832019c11908d200e400680ad030200a453f8b87003e409c1b08cab00663fc20c3c759170607bc6364181830204660148ba30252046460d918518b50606056802d039a0d747e1847d20aa155436b817183262e4200fc1f7003d05be089816786163534083411b863e1a8405c89950032053a07bc0af039a204204ac0af0c69021e053855d070100a6234816f00523eec2d685730592060c1da8fd48053021c0068095081600a48a5835f1af1021e07b8ff10ab60b2404a8605081600a408d8b75063e021a08dc16f00523fc404a840b0ab617c421883a3030e073423c8147009644ca043c3cd06c204640438c3681ef3fc40b780290a8a40b204acff1092a02541274029805202b6234816e811344d40418003010200f47bd402981120d740e680291fe224ac1bd825f1fe2) (ReplayFast.packedGroup 6 0x44c00e8019002616cc03580d30161008e0048021000206b400d802b06f600c4851859101f203ec163801900d6073446240218052006c00480210ab600c4060859d0046036a010c0290072006c00480330af2017c06d82ab02260b5c2d980208067010c00d4031805200242ad87c480470aac010c029019243fc07c401b8002029c0e6804f000200342ac8031062e08dc341864f004200cc01e81cd0ab201140048031062e015c11b86830c9e012400d800d009a008c5c04049801a01241ae8b84809300a47e482e2806300a42ac81cd006600f4000800d008a012402d801b17022e4c230805d06f600c202ec35d11dd006e000845f003501360148b65009a2d9a02dc00103de016c02e801b8bfe006c48c405d805204c463c405b8052117c2308c788093016c01481eb0066012401c8b97025a2d2413d87fa80b700a40f7813118f9015e46a82df1191014e03a8008809f00a42ae800d0012467401984c9005200242c887c4808f00a40644045805201140068009233a00cc2ae8559039a241402984610281011609f800900ae144c019803d0092179c01c8509065610340e685ed0b0611c428680470ab2011448c829b08ce02140274057801217b42f38033007a012402382690002015c14a829b0542073409f8467095e156402e805b0a22220c0b4911880bb00e404d853920f1016e01481cd043a0c5c23088cf11ca236c46988dd118e148c0c28c7c80af07fc00485ed006600f4024804704d2000401c81cd00ae016c1bd8507201e079c16988c480b7145c755914507ae0d3a02bc0330092011c13484af137200cc024804704d212bc00485ed0bce00e4283824b2181012600685b10aca15c42d684991319011e0048d470012011c0d6803d03fe015a023c03d008e006402d805d0092015a02fc0290f1e002202ecd470011016e02380090bce17b401c81dd1a25011e01c803d0012011c02d85e70bda097c276840d0b06351c040804480b700a4075800900ba016c0e4405d88ce1a842ae85c6808f00e4068804680b7103c83c40478052016c023800900ba39340e4405d808e00f402b405b8052011c01c803d0012170c0e480d100af157423385c6808f13b400485ed0bce00e412585831a8e011c02240499ad60d1405240478072051c2528126808b00a400485e7007a00cc2ac81cd008a35b423b90dd2089011648a89190c32050201ec0090b820c148cf8de1007900fe288837c807b00a42d780091ace34f41378133001e005c2e08079007a0b8401f85790b660afa01fc5ed0a160d4201ec0091a7a09d46b381330b5e09dc13782670032049a019d0a3005500860148fc90122063a004c021022e02dc18f8009052e1a84142802b00ae01ea010c05d0002029c00680610042011c01f831700bd00860108001014e0124004402180c201740008047062e00f42308021001200cc02d8045014e00341bd81db12c60d7449f406180020c5c01e8461066900ce02e8001014e011c18b803d001a00fc5d080330aa237c42d1405d826200f2024c0c302b23be201ec03d008f0004053800900ba0184023802502da036402480c700e1009630281330049018609a8146807b0c5c01e805f806615644a9403380b60004053803900120dec019895112ae16bc3128955053e069c2ae8059029601bc12e405b8002029c004805b06f6156c01980590049016e00080a70042002402d903b0a3a0804851405b80e237c44ab862312a900f6030800d0002029c00481c3007a017c02d8ef9214601640128047053e069c69d4061801a00040538009038600f402f805b03fe008202fc1f701d100f6014803c80b700a4034403d888a2dfa010c029169e00a4010805b007a011c1f483ef1dba02d202dc05f0002029c01c800900b6011c2d6829f034e03fc13a814a80bf119c010c02102ae043c07840218042002400080a700b7036402cc27504ce03fa010c009000202ac2d6829f0b7215ac2ca80a7026a069c85180ff028e01b402d81af07b61e4c7ee83f2801300040538009004200040e6805900be246c319863111fe0dec48b405f8002189c315862d0d56245202cc0210002238447186230c4a237c1bd88d8808f0004055837b033100260048e2f008d0126221813a80130004004802b06f60c7c010806105fe01240124047800200ac0108059218e011c1bd8060808f011c022831e80b30024024831e808f002418f80470093053c00c80b8808f00a402385570aa22e840988cd2808f15740158021218e02b2015c0a700010026000809b006e0004015837b004200ac01e80090ab2019a01fcb8306b22e32004c02b007a0084004806500e5002601e8d6b0532000404d8009044a2214443860f111100f6223830a8057073417e802100be01bc12784f300490086015803f027e008405b829b04521b1c6b582f9020e011a010c03f027e00e400685ad009200f427980fb029e016402d80830ab6093c01082c50daa180c3a48153064616dc4154083805200f4024814f0032026402c810701f613cc00080a7007e04fc01c85ad0a7e05e46aa815305420a5408c841b05560054064403d80560df4024803f05260084012919f060a04cc00c81a90ab900860158001014e0084019803d08ad012601f802b0002029c0778049004a06c2024c03f005613cc00080a7049e07342268020807f))) (q (q (ReplayFast.packedGroup 5 0x8e00080d4804300045b6401d8052000463f401b80022e9200bc00d00022e1a00ac0011439004601480010139002e70e8003805200040058361002200540018fbb028e04ec09f83cf011602740148039002e17b4031401784023be408240038002002c1b080150006003400b8b87172200b46fe86450d4a43bc0174017826200a4000800b0006009c008800d19663354661800521ce335a00ac001005200441b0800b0006003400a8017003632cc3668cc2803704c400bc0010022002c0018361001a00545c38b6d03722e4200ac001005200e47dd8147027e00545d1804304be07fc13d814d23aa12aa00ac131000200a4001800d196600d463f40138052000451840118002002c001800d0aaa00445c38fc302e203ca008c0290002002c001800d0dfa19443538d1f026232ca001c0a70005003e014800100ed002e000800b1696002c0148001025a2e62005c131000200a40948c108013000415584ed00863fcc0f3900f18ed000618b80290012002c15d85f70b22358400080a7063e073400880290016000400482bb1ab639b4053800f2145004646d88e1099a2352007c029169e02d40208dfa8017002c0fd8029001e002c00480110b3a004a008c015001600046f78175034600440238fef21360aac1b5809b02290056014800f001600242cc80139b6617ca007c00b00121c6c007800b0402002400a80bf0e26002428680130002029c00680290ab2005c3998d2906ba0d6c0a381f916f9005e2ac81cd0e690056014825f06d6002c100800f00260004053800d001217b428b871106f605ac00a842106ba044200ac00b0402003c00485ed0002097c1b5851706f6029c01c85e7002a076c0bb80171e9a007400cc0410366056c07f40178002029c01c8047030641c200ac00b001e403c7a68ffb008d004e00080a7007200242d78d671a7a009402c87711b95003e0058201001217b42f3855b058e139c68680391f5e18bc0cd400b805200e4006801b0012008417082d90046004c16384e70bce17b47d7800b071602ec2c1800f002e01ac00a83eb007d005e014801b0012008416c802300260034163800b0716139c05d85ed1f5e00e42f38583001e144c6e2853b026e4594107801d0125003e01484e7000200ac0de853d0136128c7b090a3039a02342ac846700a5002e01480230036004c1638faf0042002428985ed09ce0b64170800100720034015800f002e06f484481030016044485181cd0ab20172005c0390015005e01482c7001201ac6e2853b05da031406490ff22c9003e0148017001e025c08682be802700a4011800900420b641708039003615e402f80f901f6) (ReplayFast.packedGroup 4 0x4fc0088019000a008c00581eb0002004c2ad900f003d004e09d83cf028e0df403f83e304ae0124023846f00521462005c009027600641ae80110e12002c23c8545098e0df41f184c9086a010c02c82011bad00260048011003200141ae8eb3004a015401740098022006400280130032153c005800103d60d7428f8011000a3acc09d813f201e0f3c12f80090035007e12f84ed1fde006e19b8044803300b40088015007a04b4018801f0032006c873854f004e051c24f86f300ae008200cc01f007a04b4018835d039a00b4008855b058e139c68680c30b8a07ac0d68019004e37f4025864909021a24010802b008237bc1028053009a14fc6bd81a0803304fc092803f009e0064851401f802a0d740e6802d002211e40258339004e1aa40a3813b027e1a2431e849f08de0f3c26e80290a8a153c00d84e702c63be406c81eb037a08140154005918600140988034803300e400c40038006007a02dc03900f900a601c81e2800f00a4003405780720632029c0290e19013e01480b280030004376404d8052356a024c0391d55011e01c8eac808b00a420b40438006255201fc00311a900f60148001173100d6000802919ad00ce0148001152500360068029000232ca018c001169500be0008cca8057000c117402780022e42012c00118ed)) (q (ReplayFast.packedGroup 2 0x407d80030076003c0988001000e00d2001c00900060004002805b002a04c401940038006001404f4009800200da002c001014d000e0288001800a000400180171f86009a002c001000600040028147093e03cc00b40058aaa0006000801702620032000c35d00323acc000813100390006004813b079e) (ReplayFast.packedGroup 0 0x12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25189 : (runProg 6 (evenMask 217) (s25189,get4 s25189 0) p25189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h24 h38 h52 h70 h80 h85 h88 h100 h102 h103 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s25189 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4704,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1139,(R Z6062 u70 70),Z1139,Z1139⟩,⟨(R u37 Z2285 37),(R Z7256 u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3251⟩,⟨⟨(R Z192 u100 100),(R Z4942 u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u91 Z1393 91),Z6580,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u52 Z2557 52),Z7558,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3545⟩,⟨⟨(R u108 Z607 108),Z5402,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1590 91),(R Z6838 u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2777 u38 38),Z3881⟩,⟨⟨Z896,(R Z5760 u100 100),Z896,Z896⟩,⟨(R u104 (R (R (R Z2060 u100 100) u102 102) u103 103) 104),(R Z6996 u70 70),(R u104 (R (R (R Z2060 u100 100) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u100 100) u102 102) u103 103) 104)⟩,(R u121 Z2944 121),Z4444⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4789 u8 8) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z1205 24),Z6104,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u14 Z2348 14),Z7310,(R u14 Z2348 14),(R u14 Z2348 14)⟩,Z3274⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z5052,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R u91 Z1430 91),(R Z6713 u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u52 Z2600 52),(R Z7732 u128 128),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3613⟩,⟨⟨(R u14 Z677 14),Z5424,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z6883 u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,Z2811,(R Z4040 u8 8)⟩,⟨⟨Z933,(R Z5786 u100 100),Z933,Z933⟩,⟨(R Z2141 u44 44),(R Z7034 u70 70),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z2981 121),Z4520⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4812 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6214,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2412,Z7360,Z2412,Z2412⟩,Z3341⟩,⟨⟨Z475,Z5300,Z475,Z475⟩,⟨Z1505,Z6739,Z1505,Z1505⟩,⟨(R u52 Z2655 52),Z7785,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3713⟩,⟨⟨(R u16 Z728 16),Z5552,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6908 u70 70),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R Z2856 u103 103),Z4220⟩,⟨⟨Z985,Z5865,Z985,Z985⟩,⟨Z2163,Z7132,Z2163,Z2163⟩,(R u121 Z3132 121),(R Z4584 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4869 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1357,Z6392,Z1357,Z1357⟩,⟨(R u16 Z2451 16),Z7516,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3388⟩,⟨⟨(R u91 Z546 91),Z5370,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1544,Z6768,Z1544,Z1544⟩,(R u37 Z2703 37),Z3816⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z5732,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u37 Z1883 37),(R Z6949 u70 70),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u57 Z2924 57),Z4320⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z6007,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u108 Z2253 108),Z7206,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3181,Z4640⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4720,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u24 Z1156 24),(R Z6077 u70 70),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u101 Z2310 101),(R Z7264 u128 128),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4978,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1397 27),Z6654,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2577,Z7691,Z2577,Z2577⟩,Z3550⟩,⟨⟨Z644,Z5406,Z644,Z644⟩,⟨(R u91 Z1597 91),Z6846,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2784,(R Z3976 u8 8)⟩,⟨⟨Z905,(R Z5772 u100 100),Z905,Z905⟩,⟨(R u121 Z2093 121),(R Z7003 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2952 57),Z4460⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4795 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1214 24),Z6150,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R Z2376 u102 102),Z7318,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3278⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z5207,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1476,(R Z6720 u70 70),Z1476,Z1476⟩,⟨(R Z2641 u116 116),Z7739,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3639⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z5469 u100 100),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6890 u70 70),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2831,(R Z4084 u100 100)⟩,⟨⟨(R u27 Z941 27),Z5805,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z2147 108),Z7042,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 (R u27 Z3014 27) 57),Z4536⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4850 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1329,Z6228,Z1329,Z1329⟩,⟨Z2420,Z7368,Z2420,Z2420⟩,Z3357⟩,⟨⟨Z501,(R Z5317 u100 100),Z501,Z501⟩,⟨(R u14 Z1512 14),Z6746,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u52 Z2659 52),(R Z7795 u128 128),(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3746⟩,⟨⟨Z763,Z5571,Z763,Z763⟩,⟨Z1773,(R Z6915 u70 70),Z1773,Z1773⟩,Z2861,Z4256⟩,⟨⟨(R u52 Z1005 52),Z5872,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z2194 u44 44),Z7161,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3142 121),Z4592⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4883 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1380 91),Z6512,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 (R u104 Z2472 104) 108),Z7525,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3443⟩,⟨⟨(R u91 Z555 91),(R Z5375 u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1551 u78 78),Z6776,(R Z1551 u78 78),(R Z1551 u78 78)⟩,(R u101 Z2732 101),Z3825⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z5736,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u101 Z1899 101),(R Z6956 u70 70),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2932 121),Z4348⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z6018,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z2261 108),Z7238,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3194,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4735 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1188 85),(R Z6084 u70 70),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z2317 101),(R Z7282 u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3266⟩,⟨⟨(R Z322 u8 8),Z5005,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1422 91),(R Z6670 u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2587,Z7699,Z2587,Z2587⟩,Z3569⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z5410,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨(R u24 Z1621 24),Z6853,(R u24 Z1621 24),(R u24 Z1621 24)⟩,Z2794,(R Z4008 u8 8)⟩,⟨⟨Z920,(R Z5776 u100 100),Z920,Z920⟩,⟨(R u121 Z2106 121),(R (R Z7008 u70 70) u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2973 121),(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4802 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z6172,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R (R Z2381 u78 78) u102 102),Z7347,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3282⟩,⟨⟨(R u65 Z437 65),Z5261,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1487 85),(R Z6726 u70 70),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2646,Z7757,Z2646,Z2646⟩,Z3645⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z5488,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨Z1712,(R Z6896 u70 70),Z1712,Z1712⟩,Z2837,Z4104⟩,⟨⟨(R u91 Z967 91),Z5849,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z2154 108),Z7050,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 (R u91 Z3040 91) 121),Z4552⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4855 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1345,Z6254,Z1345,Z1345⟩,⟨(R Z2429 u103 103),(R Z7387 u128 128),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3375⟩,⟨⟨Z509,Z5333,Z509,Z509⟩,⟨Z1528,Z6753,Z1528,Z1528⟩,⟨(R u52 Z2663 52),(R Z7836 u128 128),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3756⟩,⟨⟨Z768,(R Z5710 u100 100),Z768,Z768⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6922 u70 70),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u24 Z2868 24),Z4280⟩,⟨⟨Z1029,(R Z5956 u70 70),Z1029,Z1029⟩,⟨(R u108 Z2201 108),Z7178,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z3150 121),Z4608⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4892 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z1384 91),Z6536,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2523 121),Z7533,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3449⟩,⟨⟨Z565,(R Z5379 u100 100),Z565,Z565⟩,⟨(R u27 Z1559 27),Z6800,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u101 Z2740 101),Z3841⟩,⟨⟨(R u1 Z840 1),Z5747,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u37 Z1970 37),(R Z6983 u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2936 121),(R Z4384 u100 100)⟩,⟨⟨(R u24 Z1108 24),(R Z6028 u128 128),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z7245,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3204,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4777 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1194,(R Z6096 u70 70),Z1194,Z1194⟩,⟨Z2329,Z7290,Z2329,Z2329⟩,Z3270⟩,⟨⟨Z332,(R Z5020 u100 100),Z332,Z332⟩,⟨(R u91 Z1426 91),(R Z6686 u128 128),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2591 u116 116),Z7720,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3575⟩,⟨⟨(R u16 (R u14 Z673 14) 16),Z5414,(R u16 (R u14 Z673 14) 16),(R u16 (R u14 Z673 14) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6871,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R Z2803 u102 102),(R Z4024 u8 8)⟩,⟨⟨Z929,(R Z5782 u100 100),Z929,Z929⟩,⟨Z2126,(R (R Z7026 u70 70) u128 128),Z2126,Z2126⟩,(R u121 Z2977 121),Z4500⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4808 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6194,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2404,(R Z7352 u128 128),Z2404,Z2404⟩,Z3289⟩,⟨⟨Z455,(R Z5273 u100 100),Z455,Z455⟩,⟨Z1501,Z6731,Z1501,Z1501⟩,⟨(R u52 Z2651 52),Z7766,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3665⟩,⟨⟨(R u14 Z690 14),Z5496,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨(R Z1735 u38 38),(R Z6901 u70 70),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2847,Z4120⟩,⟨⟨(R u91 Z977 91),Z5853,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z2158 108),(R Z7067 u128 128),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R (R Z3100 u116 116) u128 128),(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4861 u8 8) u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1352,(R Z6292 u128 128),Z1352,Z1352⟩,⟨Z2435,Z7395,Z2435,Z2435⟩,Z3382⟩,⟨⟨(R u27 Z522 27),Z5366,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1535,Z6761,Z1535,Z1535⟩,⟨(R u52 Z2667 52),Z7846,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3810⟩,⟨⟨(R Z773 u80 80),(R Z5716 u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1822,(R Z6929 u70 70),Z1822,Z1822⟩,(R u52 (R u24 Z2877 24) 52),Z4300⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z5990,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z2214,Z7185,Z2214,Z2214⟩,Z3173,Z4624⟩⟩,⟨⟨⟨Z188,(R Z4900 u8 8),Z188,Z188⟩,⟨(R u91 Z1389 91),Z6560,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2541,Z7552,Z2541,Z2541⟩,Z3489⟩,⟨⟨(R u108 Z595 108),Z5398,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1580 91),(R Z6805 u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2753,Z3868⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5751,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 Z1974 37),(R Z6990 u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2940 121),Z4412⟩,⟨⟨Z1114,(R Z6038 u70 70),Z1114,Z1114⟩,⟨(R u108 (R Z2274 u100 100) 108),Z7251,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,(R Z3208 u128 128),Z4688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4708,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z6064 u70 70),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u37 Z2291 37),Z7259,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3257⟩,⟨⟨(R Z193 u100 100),Z4948,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1394,Z6582,Z1394,Z1394⟩,⟨Z2560,Z7564,Z2560,Z2560⟩,Z3546⟩,⟨⟨(R u108 Z611 108),Z5403,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1591 91),Z6842,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2779 u38 38),Z3887⟩,⟨⟨Z898,(R Z5767 u100 100),Z898,Z898⟩,⟨(R u104 (R (R Z2061 u102 102) u103 103) 104),(R Z6998 u70 70),(R u104 (R (R Z2061 u102 102) u103 103) 104),(R u104 (R (R Z2061 u102 102) u103 103) 104)⟩,(R u121 Z2945 121),Z4448⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4790 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u24 Z1206 24),Z6126,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2350 u38 38),Z7314,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3275⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z5053,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1447,(R Z6714 u70 70),Z1447,Z1447⟩,⟨Z2632,Z7735,Z2632,Z2632⟩,Z3632⟩,⟨⟨(R u14 Z678 14),Z5457,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z6884 u70 70),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,Z2824,(R Z4044 u8 8)⟩,⟨⟨Z934,(R Z5787 u100 100),Z934,Z934⟩,⟨(R Z2143 u44 44),(R (R Z7035 u70 70) u128 128),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u121 Z2982 121),Z4524⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4817 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6222,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2414,(R Z7361 u128 128),Z2414,Z2414⟩,Z3351⟩,⟨⟨(R u14 Z478 14),Z5301,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u14 Z1506 14),Z6742,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u52 Z2656 52),(R Z7786 u128 128),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3716⟩,⟨⟨(R u16 Z733 16),Z5555,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6911 u70 70),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R Z2858 u103 103),Z4232⟩,⟨⟨Z989,Z5869,Z989,Z989⟩,⟨Z2168,Z7134,Z2168,Z2168⟩,(R u121 Z3136 121),(R Z4585 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z4874 u8 8),Z141,Z141⟩,⟨(R u27 Z1377 27),Z6494,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2462 108),Z7519,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3390⟩,⟨⟨(R u91 Z548 91),Z5371,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1548,Z6769,Z1548,Z1548⟩,(R u37 Z2706 37),Z3817⟩,⟨⟨(R u16 Z783 16),Z5733,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u37 Z1885 37),(R Z6950 u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2929 57),Z4324⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z6008,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u108 Z2255 108),Z7209,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3183,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4724,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u24 Z1158 24),(R Z6078 u70 70),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u101 Z2311 101),Z7278,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3262 u128 128)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4980,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z1399 27),Z6662,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2584,Z7694,Z2584,Z2584⟩,Z3551⟩,⟨⟨Z660,Z5407,Z660,Z660⟩,⟨(R u91 Z1598 91),(R Z6847 u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2788,(R Z3984 u8 8)⟩,⟨⟨Z906,(R Z5773 u100 100),Z906,Z906⟩,⟨(R u121 Z2096 121),(R Z7004 u70 70),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2953 57),Z4464⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4796 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1216 24),Z6158,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R Z2377 u78 78) u102 102),(R Z7319 u128 128),(R (R Z2377 u78 78) u102 102),(R (R Z2377 u78 78) u102 102)⟩,Z3279⟩,⟨⟨Z406,Z5216,Z406,Z406⟩,⟨(R u85 Z1481 85),(R Z6721 u70 70),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2642 u116 116),(R Z7740 u128 128),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3641⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R Z5470 u100 100),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6891 u70 70),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2833,Z4088⟩,⟨⟨(R u27 Z945 27),Z5841,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2148,Z7043,Z2148,Z2148⟩,(R u57 (R u27 Z3015 27) 57),Z4540⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4852 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1330,(R Z6230 u128 128),Z1330,Z1330⟩,⟨Z2421,Z7383,Z2421,Z2421⟩,Z3359⟩,⟨⟨(R Z506 u78 78),Z5320,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1513,(R Z6747 u128 128),Z1513,Z1513⟩,⟨(R u52 Z2660 52),(R Z7796 u128 128),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3750⟩,⟨⟨Z764,Z5599,Z764,Z764⟩,⟨Z1787,(R (R Z6916 u70 70) u128 128),Z1787,Z1787⟩,(R u24 Z2863 24),Z4264⟩,⟨⟨(R u52 (R u24 Z1007 24) 52),(R Z5953 u70 70),(R u52 (R u24 Z1007 24) 52),(R u52 (R u24 Z1007 24) 52)⟩,⟨(R Z2195 u44 44),(R Z7162 u128 128),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z3143 121),Z4596⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4886 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1381 91),(R Z6530 u128 128),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 Z2490 57),Z7526,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3445⟩,⟨⟨(R u91 Z557 91),(R Z5376 u100 100),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1552 u78 78),Z6777,(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u101 Z2734 101),Z3833⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z5737,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u101 Z1901 101),(R Z6957 u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2933 121),Z4352⟩,⟨⟨Z1095,Z6020,Z1095,Z1095⟩,⟨(R u108 Z2262 108),Z7239,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3201,Z4660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4736 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1189 85),(R Z6090 u70 70),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z2320 101),Z7284,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3267⟩,⟨⟨(R Z323 u8 8),Z5008,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1423 91),(R Z6672 u128 128),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2588 u116 116),Z7703,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3570⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z5411,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R u16 Z1622 16),Z6854,(R u16 Z1622 16),(R u16 Z1622 16)⟩,Z2797,(R (R Z4012 u8 8) u100 100)⟩,⟨⟨Z922,(R Z5778 u100 100),Z922,Z922⟩,⟨(R u121 Z2109 121),(R Z7022 u70 70),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2974 121),Z4480⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4803 u8 8) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z6178,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2382,Z7348,Z2382,Z2382⟩,Z3283⟩,⟨⟨(R u65 Z441 65),Z5264,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1493 85),(R Z6728 u70 70),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u52 Z2648 52),(R Z7758 u128 128),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3649⟩,⟨⟨(R u16 (R u14 Z687 14) 16),Z5490,(R u16 (R u14 Z687 14) 16),(R u16 (R u14 Z687 14) 16)⟩,⟨Z1726,(R Z6898 u70 70),Z1726,Z1726⟩,Z2839,Z4108⟩,⟨⟨(R u91 Z970 91),Z5850,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z2155 108),Z7058,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4556 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4856 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1347,Z6272,Z1347,Z1347⟩,⟨(R Z2430 u103 103),Z7389,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3376⟩,⟨⟨(R Z510 u78 78),Z5341,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1530,Z6754,Z1530,Z1530⟩,⟨(R u52 Z2664 52),Z7840,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3757⟩,⟨⟨Z770,(R Z5713 u100 100),Z770,Z770⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6923 u70 70),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u52 Z2870 52),Z4288⟩,⟨⟨(R Z1036 u88 88),Z5962,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u108 Z2203 108),Z7179,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3155,Z4612⟩⟩,⟨⟨⟨Z175,(R Z4893 u8 8),Z175,Z175⟩,⟨(R u91 Z1385 91),Z6546,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2525 121),Z7536,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3469⟩,⟨⟨(R u16 Z576 16),(R Z5380 u100 100),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1565 27),Z6801,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 (R u85 Z2742 85) 101),Z3854⟩,⟨⟨(R u65 Z859 65),Z5748,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1971 37),(R Z6986 u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2937 121),Z4396⟩,⟨⟨(R u24 Z1109 24),(R Z6030 u70 70),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z7246,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,(R Z3205 u128 128),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4778 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1199 u88 88),(R (R Z6098 u70 70) u128 128),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2341,(R Z7291 u128 128),Z2341,Z2341⟩,Z3271⟩,⟨⟨Z334,Z5040,Z334,Z334⟩,⟨(R u91 Z1427 91),Z6702,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2592,Z7721,Z2592,Z2592⟩,Z3578⟩,⟨⟨(R u16 (R u14 Z674 14) 16),Z5415,(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6872,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R Z2804 u102 102),(R Z4028 u8 8)⟩,⟨⟨Z930,(R Z5783 u100 100),Z930,Z930⟩,⟨Z2135,(R Z7028 u70 70),Z2135,Z2135⟩,(R u121 Z2978 121),Z4504⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4809 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6196,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2406,Z7356,Z2406,Z2406⟩,Z3322⟩,⟨⟨Z459,(R Z5276 u100 100),Z459,Z459⟩,⟨Z1502,Z6732,Z1502,Z1502⟩,⟨(R u52 Z2652 52),(R Z7767 u128 128),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3668⟩,⟨⟨(R u14 Z691 14),Z5533,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨(R Z1737 u38 38),(R Z6903 u70 70),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2850,Z4204⟩,⟨⟨(R u91 Z979 91),Z5854,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z2159 108),Z7089,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3105,(R Z4572 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4865 u8 8) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1353,Z6362,Z1353,Z1353⟩,⟨Z2438,(R Z7396 u128 128),Z2438,Z2438⟩,Z3384⟩,⟨⟨(R u27 Z531 27),Z5367,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1537,Z6762,Z1537,Z1537⟩,⟨(R u52 Z2669 52),(R Z7852 u128 128),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3811⟩,⟨⟨(R Z774 u80 80),Z5718,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u52 Z1828 52),(R Z6930 u70 70),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u104 Z2888 104),Z4304⟩,⟨⟨(R (R Z1041 u88 88) u116 116),Z5992,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z2222,Z7186,Z2222,Z2222⟩,Z3174,Z4628⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4901 u8 8),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u91 Z1390 91),Z6564,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u52 Z2544 52),Z7554,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3491⟩,⟨⟨(R u108 Z600 108),Z5399,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1584 91),Z6829,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2771,Z3873⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5752,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u104 Z2057 104),(R (R Z6991 u70 70) u128 128),(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u121 Z2941 121),Z4424⟩,⟨⟨(R u85 Z1126 85),(R Z6040 u70 70),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u108 (R Z2275 u100 100) 108),Z7252,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,(R Z3210 u128 128),Z4692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4712,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1148,(R Z6066 u70 70),Z1148,Z1148⟩,⟨(R u101 Z2304 101),Z7262,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4976,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1395 27),(R Z6598 u128 128),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2573,(R Z7565 u128 128),Z2573,Z2573⟩,Z3547⟩,⟨⟨(R Z612 u80 80),Z5404,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1592 91),Z6843,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2780,Z3890⟩,⟨⟨Z901,(R Z5768 u100 100),Z901,Z901⟩,⟨(R u104 (R (R Z2063 u100 100) u102 102) 104),(R Z6999 u70 70),(R u104 (R (R Z2063 u100 100) u102 102) 104),(R u104 (R (R Z2063 u100 100) u102 102) 104)⟩,Z2946,Z4452⟩⟩,⟨⟨⟨Z35,(R Z4793 u8 8),Z35,Z35⟩,⟨(R u24 Z1208 24),Z6146,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2356,Z7315,Z2356,Z2356⟩,Z3276⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5056,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1470,(R Z6715 u70 70),Z1470,Z1470⟩,⟨Z2636,Z7736,Z2636,Z2636⟩,Z3633⟩,⟨⟨(R u14 Z679 14),Z5458,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6885 u70 70),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2829,(R Z4048 u8 8)⟩,⟨⟨Z935,(R Z5788 u100 100),Z935,Z935⟩,⟨(R u108 Z2144 108),(R (R Z7036 u70 70) u128 128),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z2998,Z4528⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4844 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1307,Z6224,Z1307,Z1307⟩,⟨Z2415,Z7364,Z2415,Z2415⟩,Z3352⟩,⟨⟨Z488,Z5302,Z488,Z488⟩,⟨Z1507,Z6743,Z1507,Z1507⟩,⟨(R u52 Z2657 52),Z7789,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3718⟩,⟨⟨Z739,Z5569,Z739,Z739⟩,⟨(R Z1762 u100 100),(R Z6912 u70 70),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2859,Z4240⟩,⟨⟨(R u24 Z1001 24),Z5870,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2170,Z7139,Z2170,Z2170⟩,(R u121 Z3137 121),(R Z4587 u100 100)⟩⟩,⟨⟨⟨Z161,(R Z4875 u8 8),Z161,Z161⟩,⟨(R u91 Z1378 91),Z6498,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u104 Z2463 104),(R Z7521 u128 128),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3432⟩,⟨⟨(R u91 Z550 91),Z5372,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1549 u78 78),Z6773,(R Z1549 u78 78),(R Z1549 u78 78)⟩,(R u37 Z2708 37),Z3823⟩,⟨⟨(R u16 Z784 16),Z5734,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6953 u70 70),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2930 121),Z4328⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z6010,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 Z2256 108),Z7212,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3192,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4728,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 Z1186 85),(R Z6080 u70 70),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z2313 101),Z7280,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3263⟩,⟨⟨Z300,(R Z4981 u100 100),Z300,Z300⟩,⟨(R u27 Z1400 27),Z6664,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2585,Z7695,Z2585,Z2585⟩,Z3563⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z5408,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨Z1606,Z6850,Z1606,Z1606⟩,Z2790,(R Z3988 u8 8)⟩,⟨⟨Z909,(R Z5774 u100 100),Z909,Z909⟩,⟨(R u121 Z2100 121),(R Z7006 u70 70),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2955 57),Z4468⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4797 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1219 24),Z6162,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R (R Z2379 u78 78) u102 102),Z7343,(R (R Z2379 u78 78) u102 102),(R (R Z2379 u78 78) u102 102)⟩,Z3280⟩,⟨⟨(R u1 Z411 1),Z5241,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1482 85),(R Z6722 u70 70),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2644 u116 116),Z7754,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3642⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z5474,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6892 u70 70),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2834,Z4096⟩,⟨⟨(R u27 Z954 27),Z5847,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2150,Z7044,Z2150,Z2150⟩,(R u121 (R u91 Z3029 91) 121),Z4544⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4853 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1331,(R Z6232 u128 128),Z1331,Z1331⟩,⟨Z2424,Z7385,Z2424,Z2424⟩,Z3372⟩,⟨⟨(R Z507 u78 78),Z5321,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1515,Z6748,Z1515,Z1515⟩,⟨(R u52 Z2661 52),Z7834,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3752⟩,⟨⟨Z765,(R Z5616 u100 100),Z765,Z765⟩,⟨Z1788,(R Z6918 u70 70),Z1788,Z1788⟩,(R u52 Z2864 52),Z4272⟩,⟨⟨(R u52 (R u24 Z1008 24) 52),(R Z5954 u70 70),(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R u108 Z2197 108),(R Z7171 u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3144 121),Z4600⟩⟩,⟨⟨⟨Z165,(R Z4887 u8 8),Z165,Z165⟩,⟨(R u91 Z1382 91),(R Z6532 u128 128),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u57 Z2493 57),Z7528,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3446⟩,⟨⟨(R u91 Z558 91),(R Z5377 u100 100),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1554 27),(R Z6778 u128 128),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 (R u85 Z2736 85) 101),Z3835⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z5739,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R Z6958 u70 70) u128 128),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,(R u121 Z2934 121),Z4356⟩,⟨⟨(R u24 Z1106 24),Z6024,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u108 Z2265 108),Z7242,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3202,Z4664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4740 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1190 85),(R Z6092 u70 70),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z2322 101),Z7285,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3268⟩,⟨⟨(R Z324 u8 8),Z5010,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1424 91),Z6678,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2589 u116 116),(R Z7704 u128 128),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3572⟩,⟨⟨(R Z670 u69 69),Z5412,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R Z6855 u128 128),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,(R Z2800 u102 102),(R Z4016 u8 8)⟩,⟨⟨Z924,(R Z5779 u100 100),Z924,Z924⟩,⟨Z2112,(R Z7024 u70 70),Z2112,Z2112⟩,(R u121 Z2975 121),Z4488⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4806 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z6180,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2389,Z7350,Z2389,Z2389⟩,Z3284⟩,⟨⟨(R u65 Z443 65),Z5265,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1496,(R Z6729 u70 70),Z1496,Z1496⟩,⟨(R u52 Z2649 52),Z7760,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3661⟩,⟨⟨(R u14 Z688 14),Z5492,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R Z1733 u38 38),(R Z6899 u70 70),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2841,Z4112⟩,⟨⟨(R u91 Z971 91),Z5851,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z2156 108),Z7059,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3052,(R Z4560 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4857 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1350,Z6282,Z1350,Z1350⟩,⟨(R Z2432 u103 103),Z7390,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3378⟩,⟨⟨(R Z511 u78 78),(R Z5363 u100 100),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1531,Z6755,Z1531,Z1531⟩,⟨(R u52 Z2665 52),(R Z7841 u128 128),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3763⟩,⟨⟨(R Z771 u80 80),(R Z5714 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1817 u103 103),(R Z6926 u70 70),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u52 (R u24 Z2872 24) 52),Z4292⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z5974,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u108 Z2205 108),Z7182,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3158,Z4616⟩⟩,⟨⟨⟨Z178,(R Z4898 u8 8),Z178,Z178⟩,⟨(R u91 Z1387 91),Z6550,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2529 121),Z7537,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3472⟩,⟨⟨(R Z589 u44 44),(R Z5381 u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1566 27),Z6803,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 (R u85 Z2745 85) 101),Z3861⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5749,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u37 Z1972 37),(R Z6987 u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2938 121),Z4400⟩,⟨⟨(R u24 Z1110 24),(R Z6032 u70 70),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u108 Z2272 108),(R Z7247 u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R Z3206 u128 128),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4784 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1202 24),(R (R Z6100 u70 70) u128 128),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u14 Z2342 14),(R Z7292 u128 128),(R u14 Z2342 14),(R u14 Z2342 14)⟩,Z3272⟩,⟨⟨(R Z347 u69 69),Z5041,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u91 Z1428 91),(R Z6706 u128 128),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2593 u116 116),(R Z7722 u128 128),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3589⟩,⟨⟨(R u16 (R u14 Z675 14) 16),Z5416,(R u16 (R u14 Z675 14) 16),(R u16 (R u14 Z675 14) 16)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6873 u128 128),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R Z2805 u102 102),(R Z4032 u8 8)⟩,⟨⟨Z931,(R Z5784 u100 100),Z931,Z931⟩,⟨Z2137,(R Z7029 u70 70),Z2137,Z2137⟩,(R u121 Z2979 121),Z4512⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4810 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6210,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2409,Z7357,Z2409,Z2409⟩,Z3326⟩,⟨⟨(R u14 Z471 14),Z5292,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u14 Z1503 14),Z6734,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u52 Z2653 52),(R Z7768 u128 128),(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3670⟩,⟨⟨Z724,Z5535,Z724,Z724⟩,⟨Z1758,(R Z6906 u70 70),Z1758,Z1758⟩,(R Z2853 u103 103),Z4212⟩,⟨⟨(R u91 Z980 91),Z5857,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2161,Z7122,Z2161,Z2161⟩,(R u57 Z3106 57),(R Z4576 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4866 u8 8) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1355,Z6380,Z1355,Z1355⟩,⟨(R u16 Z2439 16),Z7512,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3385⟩,⟨⟨(R u91 Z541 91),Z5368,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1539,(R Z6763 u128 128),Z1539,Z1539⟩,(R u52 Z2670 52),Z3813⟩,⟨⟨(R Z775 u80 80),Z5721,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u52 Z1834 52),(R (R Z6931 u70 70) u128 128),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R (R (R Z2907 u88 88) u116 116) u128 128),Z4308⟩,⟨⟨(R u85 Z1070 85),Z6005,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 Z2250 108),Z7204,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3176,Z4632⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4902 u8 8),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u91 Z1391 91),(R Z6566 u128 128),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u52 Z2553 52),Z7555,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3495⟩,⟨⟨Z605,Z5400,Z605,Z605⟩,⟨(R u91 Z1585 91),Z6833,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2774 u38 38),Z3875⟩,⟨⟨Z883,(R Z5756 u100 100),Z883,Z883⟩,⟨(R u104 (R (R (R Z2058 u100 100) u102 102) u103 103) 104),(R Z6992 u70 70),(R u104 (R (R (R Z2058 u100 100) u102 102) u103 103) 104),(R u104 (R (R (R Z2058 u100 100) u102 102) u103 103) 104)⟩,(R u121 Z2942 121),Z4428⟩,⟨⟨(R u85 Z1128 85),(R Z6046 u70 70),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2276,Z7254,Z2276,Z2276⟩,Z3211,Z4696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4716,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1154 24),(R Z6068 u70 70),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u101 Z2307 101),Z7263,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4977,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1396 27),(R Z6600 u128 128),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2574,Z7688,Z2574,Z2574⟩,Z3548⟩,⟨⟨(R u14 Z621 14),Z5405,(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u91 Z1596 91),Z6845,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2781,Z3891⟩,⟨⟨Z904,(R Z5771 u100 100),Z904,Z904⟩,⟨(R u57 Z2067 57),(R (R Z7000 u70 70) u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2951 57),Z4456⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4794 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1212 24),Z6148,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2367,Z7317,Z2367,Z2367⟩,Z3277⟩,⟨⟨(R u104 Z386 104),(R Z5198 u100 100),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u85 Z1475 85),(R Z6717 u70 70),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2639,Z7738,Z2639,Z2639⟩,Z3635⟩,⟨⟨(R u14 Z680 14),(R Z5467 u100 100),(R u14 Z680 14),(R u14 Z680 14)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6887 u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2830,Z4080⟩,⟨⟨Z936,Z5796,Z936,Z936⟩,⟨(R u108 Z2145 108),Z7037,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 (R u27 Z3012 27) 57),Z4532⟩⟩,⟨⟨⟨Z88,(R (R Z4849 u8 8) u100 100),Z88,Z88⟩,⟨Z1324,Z6226,Z1324,Z1324⟩,⟨Z2418,Z7365,Z2418,Z2418⟩,Z3353⟩,⟨⟨Z499,Z5316,Z499,Z499⟩,⟨Z1511,Z6745,Z1511,Z1511⟩,⟨(R u52 Z2658 52),Z7794,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3722⟩,⟨⟨Z761,Z5570,Z761,Z761⟩,⟨Z1765,(R Z6914 u70 70),Z1765,Z1765⟩,(R u52 Z2860 52),Z4244⟩,⟨⟨(R u52 (R u24 Z1002 24) 52),Z5871,(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R Z2193 u44 44),Z7160,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3138 121),(R Z4588 u100 100)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4877 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1379 91),Z6510,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z7522,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3433⟩,⟨⟨(R u91 Z554 91),(R Z5373 u100 100),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1550 u78 78),Z6774,(R Z1550 u78 78),(R Z1550 u78 78)⟩,(R u101 Z2729 101),Z3824⟩,⟨⟨(R u16 Z787 16),Z5735,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u101 Z1898 101),(R Z6954 u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2931 121),(R Z4332 u100 100)⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z6012,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 Z2259 108),Z7213,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3193,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4732,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1187 85),(R Z6082 u70 70),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z2316 101),Z7281,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3265⟩,⟨⟨(R Z321 u8 8),Z5003,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1421 91),Z6666,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2586,(R Z7696 u128 128),Z2586,Z2586⟩,Z3566⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z5409,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z6851,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,Z2792,(R Z3992 u8 8)⟩,⟨⟨Z911,(R Z5775 u100 100),Z911,Z911⟩,⟨(R u121 Z2102 121),(R Z7007 u70 70),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2956 57),Z4472⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4798 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z6166 u128 128),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R (R Z2380 u78 78) u102 102),Z7344,(R (R Z2380 u78 78) u102 102),(R (R Z2380 u78 78) u102 102)⟩,Z3281⟩,⟨⟨(R u65 Z434 65),(R Z5258 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1483,(R Z6725 u70 70),Z1483,Z1483⟩,⟨(R Z2645 u116 116),Z7756,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3644⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z5479,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6895 u70 70),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2836,Z4100⟩,⟨⟨(R u91 Z964 91),Z5848,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z2152,Z7047,Z2152,Z2152⟩,(R u121 (R u91 Z3038 91) 121),Z4548⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4854 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1344,Z6250,Z1344,Z1344⟩,⟨Z2427,Z7386,Z2427,Z2427⟩,Z3373⟩,⟨⟨(R Z508 u78 78),Z5329,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1527,Z6750,Z1527,Z1527⟩,⟨(R u52 Z2662 52),Z7835,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3754⟩,⟨⟨Z766,(R Z5671 u100 100),Z766,Z766⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6921 u70 70),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u52 (R u24 Z2866 24) 52),(R Z4276 u100 100)⟩,⟨⟨Z1018,(R Z5955 u70 70),Z1018,Z1018⟩,⟨(R u108 Z2198 108),Z7174,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z3149 121),Z4604⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4888 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z1383 91),Z6534,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u121 Z2516 121),Z7529,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3447⟩,⟨⟨Z560,(R Z5378 u100 100),Z560,Z560⟩,⟨(R u27 Z1558 27),Z6795,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u101 Z2738 101),Z3840⟩,⟨⟨Z830,Z5743,Z830,Z830⟩,⟨(R u37 Z1969 37),(R Z6982 u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2935 121),Z4360⟩,⟨⟨(R u24 Z1107 24),(R Z6026 u128 128),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u108 Z2268 108),Z7243,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3203,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4774 u8 8) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,(R Z6094 u70 70),Z1193,Z1193⟩,⟨Z2325,(R Z7286 u128 128),Z2325,Z2325⟩,Z3269⟩,⟨⟨Z331,Z5011,Z331,Z331⟩,⟨(R u91 Z1425 91),Z6682,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2590 u116 116),Z7718,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3574⟩,⟨⟨(R u16 (R u14 Z672 14) 16),Z5413,(R u16 (R u14 Z672 14) 16),(R u16 (R u14 Z672 14) 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z6869,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,(R Z2802 u102 102),(R Z4020 u8 8)⟩,⟨⟨Z925,(R Z5780 u100 100),Z925,Z925⟩,⟨Z2117,(R Z7025 u70 70),Z2117,Z2117⟩,(R u121 Z2976 121),Z4492⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4807 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z6190,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2401,Z7351,Z2401,Z2401⟩,Z3288⟩,⟨⟨(R u65 Z450 65),(R Z5270 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1500,(R (R Z6730 u70 70) u128 128),Z1500,Z1500⟩,⟨(R u52 Z2650 52),(R Z7762 u128 128),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3663⟩,⟨⟨(R u14 Z689 14),Z5495,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R Z1734 u38 38),(R (R Z6900 u70 70) u128 128),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2845,Z4116⟩,⟨⟨(R u91 Z973 91),Z5852,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 Z2157 108),Z7062,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u108 Z3094 108),(R Z4564 u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4858 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1351,(R Z6290 u128 128),Z1351,Z1351⟩,⟨(R Z2433 u103 103),(R Z7391 u128 128),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3380⟩,⟨⟨(R u27 Z518 27),Z5364,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1533,Z6758,Z1533,Z1533⟩,⟨(R u52 Z2666 52),(R Z7842 u128 128),(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3799⟩,⟨⟨(R Z772 u80 80),(R Z5715 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u52 Z1821 52),(R Z6927 u70 70),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u24 Z2874 24),Z4296⟩,⟨⟨(R (R Z1038 u88 88) u116 116),Z5986,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z2207,Z7183,Z2207,Z2207⟩,Z3172,Z4620⟩⟩,⟨⟨⟨Z184,(R Z4899 u8 8),Z184,Z184⟩,⟨(R u91 Z1388 91),Z6558,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2537,(R Z7538 u128 128),Z2537,Z2537⟩,Z3488⟩,⟨⟨Z593,Z5397,Z593,Z593⟩,⟨(R u27 Z1570 27),Z6804,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 (R u85 Z2746 85) 101),Z3866⟩,⟨⟨(R u65 Z866 65),Z5750,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1973 37),(R Z6989 u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2939 121),Z4408⟩,⟨⟨(R u24 Z1111 24),(R Z6034 u70 70),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z7248,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,(R Z3207 u128 128),Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4788 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1203 24),Z6102,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u14 Z2345 14),Z7309,(R u14 Z2345 14),(R u14 Z2345 14)⟩,Z3273⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z5051,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R u91 Z1429 91),(R Z6712 u128 128),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2594,(R Z7731 u128 128),Z2594,Z2594⟩,Z3593⟩,⟨⟨(R u14 Z676 14),Z5417,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z6882 u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,Z2806,(R Z4036 u8 8)⟩,⟨⟨Z932,(R Z5785 u100 100),Z932,Z932⟩,⟨(R Z2140 u44 44),(R (R Z7030 u70 70) u128 128),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2980 121),(R Z4516 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4811 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6212,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2411,Z7359,Z2411,Z2411⟩,Z3339⟩,⟨⟨(R u14 Z472 14),Z5299,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1504,Z6737,Z1504,Z1504⟩,⟨(R u52 Z2654 52),Z7784,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3708⟩,⟨⟨(R u16 Z726 16),(R Z5550 u100 100),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6907 u70 70),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R Z2855 u103 103),(R Z4216 u100 100)⟩,⟨⟨(R u91 Z982 91),Z5863,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2162,Z7131,Z2162,Z2162⟩,(R u57 Z3110 57),(R Z4580 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4867 u8 8) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1356,Z6390,Z1356,Z1356⟩,⟨(R u16 Z2445 16),Z7513,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3386⟩,⟨⟨(R u91 Z544 91),Z5369,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1541,Z6765,Z1541,Z1541⟩,Z2700,Z3814⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z5728,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u37 Z1880 37),(R Z6948 u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2915 57),Z4312⟩,⟨⟨(R u85 Z1077 85),Z6006,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u108 Z2252 108),Z7205,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3178,Z4636⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4903 u8 8),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u91 Z1392 91),(R Z6568 u128 128),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u52 Z2554 52),(R Z7556 u128 128),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3496⟩,⟨⟨(R u108 Z606 108),Z5401,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1586 91),Z6837,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2776 u38 38),Z3879⟩,⟨⟨Z894,(R Z5757 u100 100),Z894,Z894⟩,⟨(R u104 (R (R (R Z2059 u100 100) u102 102) u103 103) 104),(R Z6995 u70 70),(R u104 (R (R (R Z2059 u100 100) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u100 100) u102 102) u103 103) 104)⟩,(R u121 Z2943 121),(R Z4432 u100 100)⟩,⟨⟨(R u85 Z1130 85),(R Z6060 u70 70),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z2278 37),Z7255,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3219,Z4700⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25189 ok25189)
