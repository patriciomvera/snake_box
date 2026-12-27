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
private def s29404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087506460) (lf 57349) (lf 57349)) (node (lf 125906229436549) (lf 125358553464916) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559201) (lf 1080980472224153684) (lf 12953559201) (lf 12953559201)) (node (lf 7584211053) (lf 990882087370981412) (lf 7584211053) (lf 7584211053))) (node (node (lf 900812293645844612) (lf 954849991749959710) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1062952877965025444) (lf 9150666008041444212760) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1098999269653364932) (lf 98417029251104) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114816747) (lf 8781641049076476379150) (lf 17114816747) (lf 17114816747))) (node (node (lf 88520954929289) (lf 1008923973604081750) (lf 88520954929289) (lf 88520954929289)) (node (lf 11363716799950966136882) (lf 8264925058224903012382) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 69825364418591) (lf 1112492473865175088) (lf 69825364418591) (lf 69825364418591)) (node (lf 3318163) (lf 7231916400593078714404) (lf 3318163) (lf 3318163))) (node (node (lf 122606218076303) (lf 13423149096) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311917) (lf 6862999537914772619308) (lf 68723839311917) (lf 68723839311917)) (node (lf 7584145509) (lf 8781343808202534502408) (lf 7584145509) (lf 7584145509)) (lf 3260741))) (node (node (node (lf 1204363) (lf 1638595) (lf 1204363) (lf 1204363)) (node (lf 15503515783) (lf 126459138850916) (lf 15503515783) (lf 15503515783)) (node (lf 125907571875973) (lf 8486466160781729382484) (lf 125907571875973) (lf 125907571875973)) (node (lf 2023669) (lf 999906878811783236) (lf 2023669) (lf 2023669))) (node (node (lf 96217938911367) (lf 1026927928699289640) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221903) (lf 8412490002516081475612) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120967253) (lf 135804585345118) (lf 8120967253) (lf 8120967253)) (node (lf 139105067180221) (lf 8781388854094412939290) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 120407194837147) (lf 1080990367493259366) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466519) (lf 9297942731852075089960) (lf 1466519) (lf 1466519)) (node (lf 6510338141) (lf 1071960072789655603) (lf 6510338141) (lf 6510338141)) (node (lf 3195163) (lf 8781650068370359042084) (lf 3195163) (lf 3195163))) (node (node (lf 35736342732825) (lf 123156845821996) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557073053) (lf 9298113870836938735660) (lf 106115557073053) (lf 106115557073053)) (node (lf 893035) (lf 7231916385199915925512) (lf 893035) (lf 893035)) (lf 3195219))) (node (node (node (lf 11074117765) (lf 17047249022) (lf 11074117765) (lf 11074117765)) (node (lf 828759099802173604) (lf 8855139800492854706200) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925339) (lf 9298185957018279116896) (lf 1925339) (lf 1925339)) (node (lf 2007157) (lf 6051252710184853962766) (lf 2007157) (lf 2007157))) (node (node (lf 12147990675) (lf 1144008872681259052) (lf 12147990675) (lf 12147990675)) (node (lf 62125695672361) (lf 8486340029205837201436) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967070931) (lf 1071955127135223822) (lf 14967070931) (lf 14967070931)) (node (lf 17114718399) (lf 8781641055673546145818) (lf 17114718399) (lf 17114718399))) (node (node (lf 88521223397517) (lf 116558433779736) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416622761) (lf 1026930677478359080) (lf 12416622761) (lf 12416622761)) (node (lf 15772459235) (lf 1071978769118249054) (lf 15772459235) (lf 15772459235)) (node (lf 3162411) (lf 8781713125362212110384) (lf 3162411) (lf 3162411))) (node (node (lf 123708011454621) (lf 102266661453876) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341883) (lf 8265006131814288850990) (lf 8523341883) (lf 8523341883)) (node (lf 13429788191944845590572) (lf 8707863076682223829000) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3514795))) (node (node (node (lf 747680011046158471) (lf 878296495806578716) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 7315365933) (lf 7084387477402337886232) (lf 7315365933) (lf 7315365933)) (node (lf 12470404365078758055954) (lf 806232303356608520) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16443547829) (lf 7231916388498450808846) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 1008911878976176192) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 9298185919634883772444) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709890978005) (lf 990890335050367008) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980582593) (lf 8781442900588476366880) (lf 16980582593) (lf 16980582593))) (node (node (lf 8117414157133615939724) (lf 94568603549726) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1126004373065261234) (lf 9150548923247225389096) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 130307497435301) (lf 5903597689503081414664) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359031) (lf 8781713136357328388164) (lf 3359031) (lf 3359031))) (node (node (lf 55528894341157) (lf 139650460008506) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806208975238779568176) (lf 9298023803242437673012) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 69826572574827) (lf 882790198755754010) (lf 69826572574827) (lf 69826572574827)) (lf 3539315)))) (node (node (node (node (lf 286727) (lf 13087604776) (lf 286727) (lf 286727)) (node (lf 8412526037914533249156) (lf 138552693194836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953460897) (lf 1117010368754810966) (lf 12953460897) (lf 12953460897)) (node (lf 1657386792662171696) (lf 846773496364630064) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1171595) (lf 1080950781316562974) (lf 1171595) (lf 1171595)) (node (lf 8707709976289488437388) (lf 8412426952121298173980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 712727) (lf 135800693030948) (lf 712727) (lf 712727)) (node (lf 16846119099) (lf 6051252716781923729434) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715631349897) (lf 1117010364661170262) (lf 101715631349897) (lf 101715631349897)) (node (lf 134702859460773) (lf 8486466131094915432478) (lf 134702859460773) (lf 134702859460773)) (node (lf 140202833862875) (lf 999897535378866224) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227913) (lf 8781442902787499622436) (lf 3227913) (lf 3227913))) (node (node (lf 7010483411371519295630) (lf 125355600674856) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570745373) (lf 7822257251347178405932) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584145449) (lf 7231844327605877866504) (lf 7584145449) (lf 7584145449)) (lf 3211591))) (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 139653278580836) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026937276495052932) (lf 8486529211176512684116) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007219) (lf 1062970467734618204) (lf 2007219) (lf 2007219))) (node (node (lf 95668115988618) (lf 1116985075893731368) (lf 95668115988618) (lf 95668115988618)) (node (lf 1071961176731410598) (lf 9371720694350722990108) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1549304248956272724) (lf 135805524869228) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980484285) (lf 8191147086930162090010) (lf 16980484285) (lf 16980484285))) (node (node (lf 6862900449933387776138) (lf 1135039060579942512) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1368215) (lf 7822257249148155150376) (lf 1368215) (lf 1368215)) (node (lf 15101321437) (lf 999906881429028932) (lf 15101321437) (lf 15101321437)) (node (lf 3326235) (lf 8191201142220318539824) (lf 3326235) (lf 3326235))) (node (node (lf 10625756950164884652056) (lf 136350985551916) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7084401006900703232156) (lf 9371909854331165917228) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16846266603) (lf 8781442887394336833544) (lf 16846266603) (lf 16846266603)) (lf 3178845))) (node (node (node (lf 13221798021) (lf 954870333587488792) (lf 13221798021) (lf 13221798021)) (node (lf 828759099802157192) (lf 8264898033328603856920) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 778319) (lf 9150666050922397696102) (lf 778319) (lf 778319)) (node (lf 8389566565) (lf 8117288046444081840142) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147990681) (lf 1035935128356700206) (lf 12147990681) (lf 12147990681)) (node (lf 11216124826914795126824) (lf 8855301932278463594524) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16846119067) (lf 806241100657721370) (lf 16846119067) (lf 16846119067)) (node (lf 17114833145) (lf 6493992592248802672672) (lf 17114833145) (lf 17114833145))) (node (node (lf 14832345243) (lf 131951596797976) (lf 14832345243) (lf 14832345243)) (node (lf 12953526425) (lf 1135017068535447592) (lf 12953526425) (lf 12953526425)) (node (lf 15772442787) (lf 639588122027474952) (lf 15772442787) (lf 15772442787)) (node (lf 3309867) (lf 8781532987974186729532) (lf 3309867) (lf 3309867))) (node (node (lf 1008911880453079192) (lf 125356405981236) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575599) (lf 1035937877135769646) (lf 12953575599) (lf 12953575599)) (node (lf 132507057873069) (lf 720654015100354574) (lf 132507057873069) (lf 132507057873069)) (lf 3244397))) (node (node (node (lf 9740061028098481635332) (lf 954870333855924252) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59927477723173) (lf 7896161310237346398232) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698602707) (lf 999897532694511624) (lf 14698602707) (lf 14698602707)) (node (lf 2089207) (lf 8781442890692871716878) (lf 2089207) (lf 2089207))) (node (node (lf 10268893319) (lf 116561655914580) (lf 10268893319) (lf 10268893319)) (node (lf 1080969475564880040) (lf 9150666010240467468316) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 121510733455517) (lf 1071955128343183392) (lf 121510733455517) (lf 121510733455517)) (node (lf 16712081633) (lf 8707709967489032486944) (lf 16712081633) (lf 16712081633))) (node (node (lf 52229017165839) (lf 117658348077086) (lf 52229017165839) (lf 52229017165839)) (node (lf 1548349) (lf 9150593959243499175976) (lf 1548349) (lf 1548349)) (node (lf 1062975421309026468) (lf 8117206978352254140424) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3522875) (lf 8781713150650979549278) (lf 3522875) (lf 3522875))) (node (node (lf 95119098552483) (lf 125357211287616) (lf 95119098552483) (lf 95119098552483)) (node (lf 11806208974138999439392) (lf 954873084648259642) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 110621361578709332567834702) (lf 1071941383105658906) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 13087653934) (lf 1138821) (lf 1138821)) (node (lf 11342766243) (lf 131955757547606) (lf 11342766243) (lf 11342766243)) (node (lf 1859779) (lf 1117018065336205412) (lf 1859779) (lf 1859779)) (node (lf 1974511) (lf 1062946278478807088) (lf 1974511) (lf 1974511))) (node (node (lf 94567463469188) (lf 774711504212951080) (lf 94567463469188) (lf 94567463469188)) (node (lf 61026184060943) (lf 6862945485923151052828) (lf 61026184060943) (lf 61026184060943)) (node (lf 135254360342678) (lf 135801498337328) (lf 135254360342678) (lf 135254360342678)) (node (lf 68727329366109) (lf 8117288053041151606810) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 50031738707987) (lf 1117015862219309152) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104730989123072213014) (lf 7822194198753371848744) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699612319) (lf 1071955129416925232) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162383) (lf 8707709969688055742500) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140627843072142) (lf 138549740404776) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399665325) (lf 9150422824656682041388) (lf 103916399665325) (lf 103916399665325)) (node (lf 8120999977) (lf 8781370829800298774536) (lf 8120999977) (lf 8120999977)) (lf 3342663))) (node (node (node (lf 2483101701) (lf 15302418532) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824421) (lf 139653412798566) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490495625) (lf 9150666041026793046100) (lf 13490495625) (lf 13490495625)) (node (lf 2023603) (lf 1071986463082397804) (lf 2023603) (lf 2023603))) (node (node (lf 1269907) (lf 878304193461829676) (lf 1269907) (lf 1269907)) (node (lf 1071961176664227982) (lf 7084360458003596869660) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376104027) (lf 135805659086958) (lf 6376104027) (lf 6376104027)) (node (lf 139104127525053) (lf 8707709964190497603610) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1286173) (lf 1144052856904466556) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 7822284270745919422504) (lf 4362543157) (lf 4362543157)) (node (lf 15101321377) (lf 1071964475467087940) (lf 15101321377) (lf 15101321377)) (node (lf 3211553) (lf 8191237171017337569328) (lf 3211553) (lf 3211553))) (node (node (lf 10625756967207516209176) (lf 105564793733166) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298010295745849426076) (lf 9150620983040286703660) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1941613) (lf 8707709954294892953608) (lf 1941613) (lf 1941613)) (lf 3293533))) (node (node (node (lf 122887) (lf 1008913529116033048) (lf 122887) (lf 122887)) (node (lf 1342130966965370924) (lf 9150341748868272947224) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6375989263) (lf 9372081032898448162936) (lf 6375989263) (lf 6375989263)) (node (lf 16980582645) (lf 6493992582353198022670) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295670937) (lf 1080971125033140276) (lf 14295670937) (lf 14295670937)) (node (lf 97318524526761) (lf 1117002669220626460) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332555767837) (lf 1112511164086730778) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114800369) (lf 8191093047033168429088) (lf 17114800369) (lf 17114800369))) (node (node (lf 12684894365) (lf 13423050780) (lf 12684894365) (lf 12684894365)) (node (lf 16711622809) (lf 8486457129393218813992) (lf 16711622809) (lf 16711622809)) (node (lf 7315693605) (lf 792710509358350344) (lf 7315693605) (lf 7315693605)) (node (lf 3211569) (lf 8707863105269526151228) (lf 3211569) (lf 3211569))) (node (node (lf 11208532131) (lf 105565599039546) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 8855392014166615818286) (lf 12819325087) (lf 12819325087)) (node (lf 132507057823917) (lf 882783601685987342) (lf 132507057823917) (lf 132507057823917)) (lf 3162479))) (node (node (node (lf 110511187370119) (lf 1116978478823964700) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915728511117) (lf 8486466127796380549144) (lf 103915728511117) (lf 103915728511117)) (node (lf 6241820741) (lf 1071955126732570632) (lf 6241820741) (lf 6241820741)) (node (lf 136905708437688) (lf 8707709957593427836942) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10671546503) (lf 136352865214584) (lf 10671546503) (lf 10671546503)) (node (lf 417827) (lf 8412471989217083588638) (lf 417827) (lf 417827)) (node (lf 1008927827197329564) (lf 882803944261713956) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1144052860462170336) (lf 8707745996286051516448) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 105014166282395) (lf 136350046027806) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311931) (lf 8855473075661373751336) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 5903651732698609958920) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 125905692565667) (lf 14362935382) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691323553) (lf 8486457139288823463994) (lf 106115691323553) (lf 106115691323553)) (node (lf 132507192058031) (lf 882793497290637344) (lf 132507192058031) (lf 132507192058031)) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 13087752250) (lf 1138823) (lf 1138823)) (node (lf 11745419427) (lf 126458870415456) (lf 11745419427) (lf 11745419427)) (node (lf 178127595151364) (lf 1135039060915486832) (lf 178127595151364) (lf 178127595151364)) (node (lf 16175177905) (lf 999902480765272124) (lf 16175177905) (lf 16175177905))) (node (node (lf 1216014782356905990) (lf 109964250382376) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 97318524477583) (lf 9150341751067296202780) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167513) (lf 135802840514628) (lf 5839167513) (lf 5839167513)) (node (lf 14020088513050675216444) (lf 6493992588950267789338) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10404369013426366930962) (lf 1080989267981631588) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1515671) (lf 9297933724652820332584) (lf 1515671) (lf 1515671)) (node (lf 1144037465621479582) (lf 1062952873400696883) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293455) (lf 8191345250811324891172) (lf 3293455) (lf 3293455))) (node (node (lf 35736342749213) (lf 105564659515436) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021021) (lf 1080973873275338796) (lf 139100906021021) (lf 139100906021021)) (node (lf 1621361844068057128) (lf 8191093033839028895752) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3260747))) (node (node (node (lf 1122437) (lf 16644595832) (lf 1122437) (lf 1122437)) (node (lf 97318121808009) (lf 138555109113976) (lf 97318121808009) (lf 97318121808009)) (node (lf 876635) (lf 9150593984532266614870) (lf 876635) (lf 876635)) (node (lf 1859795) (lf 7231817309306648477710) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 1026927928967725100) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 7822257242551085383708) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967087323) (lf 882803942785318926) (lf 14967087323) (lf 14967087323)) (node (lf 14093884496544902398014) (lf 8707745992987516633114) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 51131384602653) (lf 94568200896536) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120705081) (lf 9298023796645367906344) (lf 8120705081) (lf 8120705081)) (node (lf 15101304993) (lf 1062970466325332060) (lf 15101304993) (lf 15101304993)) (node (lf 3195173) (lf 8707854091473201627184) (lf 3195173) (lf 3195173))) (node (node (lf 106113677910169) (lf 126455514972206) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592303) (lf 8264952088618760306734) (lf 4362592303) (lf 4362592303)) (node (lf 68727060930605) (lf 8781532959386884407304) (lf 68727060930605) (lf 68727060930605)) (lf 3244383))) (node (node (node (lf 10134560903) (lf 1116999920173121560) (lf 10134560903) (lf 10134560903)) (node (lf 4094042157) (lf 8412490000317058220056) (lf 4094042157) (lf 4094042157)) (node (lf 1835208) (lf 135799082385416) (lf 1835208) (lf 1835208)) (node (lf 16980549861) (lf 8191093037137563779086) (lf 16980549861) (lf 16980549861))) (node (node (lf 954862087519273106) (lf 1008908580441292858) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 132503030849705) (lf 8265105201110486532124) (lf 132503030849705) (lf 132503030849705)) (node (lf 12839366271999406669852) (lf 1112485875721568288) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114734785) (lf 7231916398394055458848) (lf 17114734785) (lf 17114734785))) (node (node (lf 12684861581) (lf 131951865233436) (lf 12684861581) (lf 12684861581)) (node (lf 94905178124558541550665754) (lf 9371900844932887904296) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 130307497681061) (lf 999876092217769992) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375413) (lf 8707854102468317904964) (lf 3375413) (lf 3375413))) (node (node (lf 1351717) (lf 126456320278586) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 9298276001523035996206) (lf 17114325151) (lf 17114325151)) (node (lf 1135039063399415980) (lf 1071934786035892238) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3309935))) (node (node (node (lf 110512261111941) (lf 783713205909569566) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304812884133) (lf 8486529178191163850776) (lf 130304812884133) (lf 130304812884133)) (node (lf 134705007206597) (lf 135799216635918) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114833147) (lf 8707745986390446866446) (lf 17114833147) (lf 17114833147))) (node (node (lf 1253401) (lf 1080980471888609364) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 8264916051025648255006) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 1071946878650048548) (lf 1826911) (lf 1826911)) (node (lf 1144050660901912768) (lf 8781641058972081029152) (lf 1144050660901912768) (lf 1144050660901912768))) (node (node (lf 122608365609119) (lf 95668786282536) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860077) (lf 9298239969427482083368) (lf 68723570860077) (lf 68723570860077)) (node (lf 135255904018658) (lf 7231817306008113594376) (lf 135255904018658) (lf 135255904018658)) (lf 3547567)) (node (node (lf 125905692598437) (lf 16644636792) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557171361) (lf 9298276008120105762874) (lf 106115557171361) (lf 106115557171361)) (node (lf 1080995317913796782) (lf 1071944681640542240) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3539327))))) (node (node (node (node (node (lf 155653) (lf 10604339230) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 126458065109076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115288670369) (lf 1117009269243183188) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129856946225) (lf 999889286625738788) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 900812294652502150) (lf 963857191004717086) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1062946280693858444) (lf 6862900449926877265948) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 87970326437920) (lf 1761367) (lf 1761367)) (node (lf 17114816731) (lf 8707863079980758712334) (lf 17114816731) (lf 17114816731))) (node (node (lf 10805780617) (lf 1008923977362178134) (lf 10805780617) (lf 10805780617)) (node (lf 12685090997) (lf 8412670147600688250910) (lf 12685090997) (lf 12685090997)) (node (lf 105785658228184424664186958) (lf 882803945067020336) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3547567) (lf 8117360116132747804708) (lf 3547567) (lf 3547567))) (node (node (lf 122608365592731) (lf 116559507521576) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723839311901) (lf 7084360466799689891884) (lf 68723839311901) (lf 68723839311901)) (node (lf 8121016421) (lf 6051252706886319079432) (lf 8121016421) (lf 8121016421)) (lf 3293509))) (node (node (node (lf 1335435) (lf 14228217940) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 131956697071716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 954873085387358340) (lf 9150548947436481200212) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2056437) (lf 1062957273595084868) (lf 2056437) (lf 2056437))) (node (node (lf 783713206178758790) (lf 1035935127954047016) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384938639) (lf 8486276978811053899804) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510256153) (lf 129751768203315) (lf 6510256153) (lf 6510256153)) (node (lf 16980549869) (lf 6936768489915630878746) (lf 16980549869) (lf 16980549869))) (node (node (lf 120409073885339) (lf 1117019164512288870) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564839) (lf 900818892795314216) (lf 1564839) (lf 1564839)) (node (lf 53332690051105) (lf 1071960077420576828) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244315) (lf 8781713118765142343716) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293661) (lf 125355869110316) (lf 53330676293661) (lf 53330676293661)) (node (lf 103915996946589) (lf 8265105209906579554348) (lf 103915996946589) (lf 103915996946589)) (node (lf 909419) (lf 8117360100739585015816) (lf 909419) (lf 909419)) (lf 3178841))) (node (node (node (lf 13221601413) (lf 711652313336627224) (lf 13221601413) (lf 13221601413)) (node (lf 792726454291169416) (lf 9150287705672744402968) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1794187) (lf 8855473108646722584676) (lf 1794187) (lf 1794187)) (node (lf 8389599349) (lf 6493974567954688507918) (lf 8389599349) (lf 8389599349))) (node (node (lf 14295474323) (lf 963877534318641198) (lf 14295474323) (lf 14295474323)) (node (lf 62126769446957) (lf 8855274910680699322396) (lf 62126769446957) (lf 62126769446957)) (node (lf 16846151899) (lf 1112519959374577678) (lf 16846151899) (lf 16846151899)) (node (lf 17114587327) (lf 8707863086577828479002) (lf 17114587327) (lf 17114587327))) (node (node (lf 121506840682651) (lf 117657945423896) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416622745) (lf 1035937876733116456) (lf 12416622745) (lf 12416622745)) (node (lf 15369789603) (lf 1071986461069115443) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 8117450201319434911804) (lf 3195179) (lf 3195179))) (node (node (lf 123708011454617) (lf 105565196386356) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341871) (lf 963880283097710638) (lf 8523341871) (lf 8523341871)) (node (lf 13429788193594314358828) (lf 8781650052977196253192) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3309929))) (node (node (node (lf 1122313) (lf 878304192388087836) (lf 1122313) (lf 1122313)) (node (lf 33538393350181) (lf 8264979098121896673304) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430150867) (lf 1112477078017802248) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 8117360104038119899150) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080579607) (lf 1035935129564659776) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607913) (lf 8855473069064303984668) (lf 132504104607913) (lf 132504104607913)) (node (lf 139103322218715) (lf 1112510064977739808) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980517089) (lf 7231970441589584003104) (lf 16980517089) (lf 16980517089))) (node (node (lf 1302559) (lf 95668115193886) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 8412724196293774934056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134705543946405) (lf 6493893499862860808200) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522871) (lf 8707863122861712195676) (lf 3522871) (lf 3522871))) (node (node (lf 88253503491431971867082756) (lf 116561118134336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806208975238779568160) (lf 8265105214304626065460) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 69826572574823) (lf 990876589812842522) (lf 69826572574823) (lf 69826572574823)) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 11543863340) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 139652204838996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7121298999747529801888) (lf 1117015866312949856) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16175194349) (lf 882802293383659568) (lf 16175194349) (lf 16175194349))) (node (node (lf 1269899) (lf 1116979578335592478) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 9371657643955939688476) (lf 1433647) (lf 1433647)) (node (lf 122609976631447) (lf 96766418903088) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372081034554964132026) (lf 6493974574551758274586) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 828750302635278472) (lf 1117010368419266646) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16443220149) (lf 8855401012569777553438) (lf 16443220149) (lf 16443220149)) (node (lf 123710025195679) (lf 1062947930162167856) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260681) (lf 7231970443788607258660) (lf 3260681) (lf 3260681))) (node (node (lf 8191075032088930599054) (lf 126455112319016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95509714830349899919622172) (lf 7896044227642150830124) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8121016361) (lf 8117288043145546956808) (lf 8121016361) (lf 8121016361)) (lf 3227975))) (node (node (node (lf 1597603) (lf 15033524320) (lf 1597603) (lf 1597603)) (node (lf 3288670245) (lf 131956831289446) (lf 3288670245) (lf 3288670245)) (node (lf 179227241136206) (lf 9298185950421209350228) (lf 179227241136206) (lf 179227241136206)) (node (lf 2056439) (lf 1071977666989375580) (lf 2056439) (lf 2056439))) (node (node (lf 783713206178758790) (lf 1116999921246863400) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071953480082833550) (lf 8855220867485170778140) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1549291054145634328) (lf 130851279847475) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980353213) (lf 8707655920994969059354) (lf 16980353213) (lf 16980353213))) (node (node (lf 8043492070650799079562) (lf 1144046259834699888) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2023591) (lf 8412553059507934543912) (lf 2023591) (lf 2023591)) (node (lf 15101321437) (lf 1062957276212330564) (lf 15101321437) (lf 15101321437)) (node (lf 3490077) (lf 8707709976285125509168) (lf 3490077) (lf 3490077))) (node (node (lf 87046201075363972919820312) (lf 138550008840236) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9298023808194401697964) (lf 8412724198492798189612) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16040943843) (lf 7231970428395444469768) (lf 16040943843) (lf 16040943843)) (lf 3195229))) (node (node (node (lf 1105927) (lf 963853892469833752) (lf 1105927) (lf 1105927)) (node (lf 3959808045) (lf 8412471985918548705304) (lf 3959808045) (lf 3959808045)) (node (lf 909391) (lf 9298240003512342544486) (lf 909391) (lf 909391)) (node (lf 8389566549) (lf 8191075022739054264334) (lf 8389566549) (lf 8389566549))) (node (node (lf 14295474329) (lf 1080959577409585198) (lf 14295474329) (lf 14295474329)) (node (lf 11216124835161333678124) (lf 9298023790048298139676) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9224371956933029675162) (lf 1112485875318915098) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114833137) (lf 6936714450018637217824) (lf 17114833137) (lf 17114833137))) (node (node (lf 103914386186381) (lf 136349643374616) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711688377) (lf 1144024267790204968) (lf 16711688377) (lf 16711688377)) (node (lf 8634112179769926238370) (lf 693631317556019208) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326251) (lf 8191345264005464424508) (lf 3326251) (lf 3326251))) (node (node (lf 1008911880453062808) (lf 131953475846196) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953575583) (lf 1117002670428586030) (lf 12953575583) (lf 12953575583)) (node (lf 139104127639781) (lf 738668413609869326) (lf 139104127639781) (lf 139104127639781)) (lf 3260781))) (node (node (node (lf 1188972293469052934) (lf 963877533110681628) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 103915728511141) (lf 8265096191712208519192) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134419) (lf 1112511162878771208) (lf 14430134419) (lf 14430134419)) (node (lf 2023655) (lf 7231970431693979353102) (lf 2023655) (lf 2023655))) (node (node (lf 14429659287) (lf 117661167542358) (lf 14429659287) (lf 14429659287)) (node (lf 1080969475564863656) (lf 9298275991627431346204) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709890928797) (lf 1112519960582537248) (lf 123709890928797) (lf 123709890928797)) (node (lf 16712081601) (lf 8781496943784004911136) (lf 16712081601) (lf 16712081601))) (node (node (lf 52228882915343) (lf 123155906297886) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026805) (lf 8486529186987256873000) (lf 35738222026805) (lf 35738222026805)) (node (lf 1099004218327990436) (lf 8190993954647226564616) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3277117)) (node (node (lf 99517145063587) (lf 131954281152576) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115691421873) (lf 1035937877941076026) (lf 106115691421873) (lf 106115691421873)) (node (lf 110620845065368920025317422) (lf 738678309214519328) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 12080734260) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 136353804124246) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 1080990367828803686) (lf 1613893) (lf 1613893)) (node (lf 16175194289) (lf 1071953477733564464) (lf 16175194289) (lf 16175194289))) (node (node (lf 94568470126730) (lf 878296496611885096) (lf 94568470126730) (lf 94568470126730)) (node (lf 3154436111) (lf 900812294920142876) (lf 3154436111) (lf 3154436111)) (node (lf 135254830145686) (lf 103366106644540) (lf 135254830145686) (lf 135254830145686)) (node (lf 68726792364093) (lf 8191075029336124031002) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10404224882845128286226) (lf 1117015865977405536) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1515699) (lf 8412490009113151242280) (lf 1515699) (lf 1515699)) (node (lf 140202699579551) (lf 1112519961656279088) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211535) (lf 8781496945983028166692) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140077751713934) (lf 139649252048936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021045) (lf 9297996777246626889772) (lf 139100906021045) (lf 139100906021045)) (node (lf 8121098281) (lf 6493992579054663139336) (lf 8121098281) (lf 8121098281)) (lf 3162443))) (node (node (node (lf 4630585349) (lf 15436636262) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 136355548954736) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490487432) (lf 9298276022413756923988) (lf 13490487432) (lf 13490487432)) (node (lf 2056419) (lf 5903651735997144842254) (lf 2056419) (lf 2056419))) (node (node (lf 1728659) (lf 864785695783780396) (lf 1728659) (lf 1728659)) (node (lf 1450033) (lf 9297969746852769595420) (lf 1450033) (lf 1450033)) (node (lf 8255152219) (lf 806229005224329230) (lf 8255152219) (lf 8255152219)) (node (lf 9335178535360133824700) (lf 8781496940485470027802) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537319477275) (lf 85772107743256) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825639465) (lf 7896071247040891846696) (lf 3825639465) (lf 3825639465)) (node (lf 15101321377) (lf 1112519962998456388) (lf 15101321377) (lf 15101321377)) (node (lf 3244321) (lf 8707746005082144538672) (lf 3244321) (lf 3244321))) (node (node (lf 88521357631641) (lf 13423198254) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298023808193998979228) (lf 9298276000423524368428) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 68726792478821) (lf 8781496930589865377800) (lf 68726792478821) (lf 68726792478821)) (lf 3342685))) (node (node (node (lf 188423) (lf 1035935126880305176) (lf 188423) (lf 188423)) (node (lf 1342130966965354530) (lf 6862963498122637312024) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7449731087) (lf 76974941167624) (lf 7449731087) (lf 7449731087)) (node (lf 16712114405) (lf 6936714440123032567822) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295670941) (lf 864793392365174842) (lf 14295670941) (lf 14295670941)) (node (lf 106114751783085) (lf 1135017067730141212) (lf 106114751783085) (lf 106114751783085)) (node (lf 68725987057693) (lf 1062947928685772826) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114800353) (lf 8707601881097975398432) (lf 17114800353) (lf 17114800353))) (node (node (lf 14832378013) (lf 116558702215196) (lf 14832378013) (lf 14832378013)) (node (lf 9150449853405299277976) (lf 8855392010868080934952) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6778560549) (lf 846753704886894600) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 8781650081564498575420) (lf 3244337) (lf 3244337))) (node (node (lf 15235063971) (lf 116560715481146) (lf 15235063971) (lf 15235063971)) (node (lf 17114325179) (lf 9150539919346505515054) (lf 17114325179) (lf 17114325179)) (node (lf 139104127590573) (lf 990869992743075854) (lf 139104127590573) (lf 139104127590573)) (lf 3211631))) (node (node (node (lf 110512261111943) (lf 1116999920441557020) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304812916909) (lf 8855401009271242670104) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510330785989) (lf 78074721230862) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523849851) (lf 8781496933888400261134) (lf 8523849851) (lf 8523849851))) (node (node (lf 14429708439) (lf 963886881576763476) (lf 14429708439) (lf 14429708439)) (node (lf 417811) (lf 6420241643651337650206) (lf 417811) (lf 417811)) (node (lf 1135030266232520860) (lf 1112496871106445348) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1144052860462170304) (lf 8781532972581023940640) (lf 1144052860462170304) (lf 1144052860462170304))) (node (node (lf 88521357582479) (lf 138549069316126) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504365) (lf 9150620980841263448104) (lf 33539064504365) (lf 33539064504365)) (node (lf 843875) (lf 6051225685288554807304) (lf 843875) (lf 843875)) (lf 3408193)) (node (node (lf 125906229436579) (lf 15034024032) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575601) (lf 9150539925943575281722) (lf 12953575601) (lf 12953575601)) (node (lf 140203907735727) (lf 990879888347725856) (lf 140203907735727) (lf 140203907735727)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 12886040640) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 136354475212896) (lf 15503515811) (lf 15503515811)) (node (lf 1459221260487139332) (lf 1135043458961997944) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16175177905) (lf 1062952875548573756) (lf 16175177905) (lf 16175177905))) (node (node (lf 1216014783430647814) (lf 954855489308098600) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 131403519221927) (lf 9297915703657241051164) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120967255) (lf 120958292688988) (lf 8120967255) (lf 8120967255)) (node (lf 14020088509751603462204) (lf 6936714446720102334490) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10404369013426501148690) (lf 1117018065000661092) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 2023609) (lf 900815594260381736) (lf 2023609) (lf 2023609)) (node (lf 1144037465621446814) (lf 1062952878165819452) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3326223) (lf 8707854084876131860516) (lf 3326223) (lf 3326223))) (node (node (lf 35736342749209) (lf 13423181868) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557138605) (lf 1117002670294368300) (lf 106115557138605) (lf 106115557138605)) (node (lf 1925227) (lf 8707601867903835865096) (lf 1925227) (lf 1925227)) (lf 3293515))) (node (node (node (lf 11074084997) (lf 16912572540) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 6198808653873847435288) (lf 101716168319113) (lf 101716168319113)) (node (lf 181426532859982) (lf 8855473100950141190230) (lf 181426532859982) (lf 181426532859982)) (node (lf 1859763) (lf 8117261024846317568014) (lf 1859763) (lf 1859763))) (node (node (lf 10537345171) (lf 1080958477897957420) (lf 10537345171) (lf 10537345171)) (node (lf 62125695688745) (lf 7896044218846057807900) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832853203) (lf 990890333842407438) (lf 14832853203) (lf 14832853203)) (node (lf 17114816751) (lf 8781532969282489057306) (lf 17114816751) (lf 17114816751))) (node (node (lf 1279055281669775386) (lf 95667712540696) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 3825541145) (lf 954873083440300072) (lf 3825541145) (lf 3825541145)) (node (lf 1843361) (lf 1071977664975962163) (lf 1843361) (lf 1843361)) (node (lf 3227941) (lf 8781641067768174051376) (lf 3227941) (lf 3227941))) (node (node (lf 123708011454623) (lf 131953073193006) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523358271) (lf 7084387489496965791790) (lf 8523358271) (lf 8523358271)) (node (lf 68726792429613) (lf 8191345235418162102280) (lf 68726792429613) (lf 68726792429613)) (lf 3277151))) (node (node (node (lf 11208302727) (lf 1134990678310223896) (lf 11208302727) (lf 11208302727)) (node (lf 7315267629) (lf 8855211858086892765208) (lf 7315267629) (lf 7315267629)) (node (lf 1966280) (lf 806222407751811080) (lf 1966280) (lf 1966280)) (node (lf 16980549845) (lf 8707601871202370748430) (lf 16980549845) (lf 16980549845))) (node (node (lf 954862087250788484) (lf 1116994971498381370) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 132504104607919) (lf 9371909845535072895004) (lf 132504104607919) (lf 132504104607919)) (node (lf 12839492374438441861148) (lf 1112492472791433248) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114603713) (lf 8117360113933724549152) (lf 17114603713) (lf 17114603713))) (node (node (lf 14832345229) (lf 136349911810076) (lf 14832345229) (lf 14832345229)) (node (lf 105016045559963) (lf 8265105207707556298792) (lf 105016045559963) (lf 105016045559963)) (node (lf 125909316706469) (lf 1062926487001071624) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391797) (lf 8781641078763290329156) (lf 3391797) (lf 3391797))) (node (node (lf 29140078370853) (lf 131953878499386) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 9372080992216517935150) (lf 1581121) (lf 1581121)) (node (lf 1135037413930598572) (lf 720660612170121242) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342703))) (node (node (node (lf 110512261243017) (lf 810734803673841694) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739076749) (lf 8855464059666025971736) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832804037) (lf 98416626597914) (lf 14832804037) (lf 14832804037)) (node (lf 16980599019) (lf 8781532962685419290638) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214797321) (lf 1117009265149542484) (lf 2214797321) (lf 2214797321)) (node (lf 1466515) (lf 8412490003615593103390) (lf 1466515) (lf 1466515)) (node (lf 69825498701911) (lf 1071955128611618852) (lf 69825498701911) (lf 69825498701911)) (node (lf 1135043461647171776) (lf 8707863089876363362336) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 87421577519247) (lf 98967321215016) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860061) (lf 900815594528817196) (lf 68723570860061) (lf 68723570860061)) (node (lf 1108016365720846502) (lf 8117261021547782684680) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178821)) (node (node (lf 125906229469349) (lf 17047289982) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559225) (lf 963880284305670208) (lf 12953559225) (lf 12953559225)) (node (lf 1144046262788374702) (lf 792723703766319140) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 10201686040))))) (node (node (node (node (node (lf 286725) (lf 13087522846) (lf 286725) (lf 286725)) (node (lf 8412526040113757855906) (lf 131955623329876) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953526449) (lf 1035945575461994582) (lf 12953526449) (lf 12953526449)) (node (lf 7584210993) (lf 1062939681409040420) (lf 7584210993) (lf 7584210993))) (node (node (lf 900812294652502148) (lf 1008893187278503966) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1062952877965025420) (lf 7895918118056491204636) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 712787) (lf 135800424595488) (lf 712787) (lf 712787)) (node (lf 17114816699) (lf 8781650056275731136526) (lf 17114816699) (lf 17114816699))) (node (node (lf 12416458905) (lf 1035945575126450262) (lf 12416458905) (lf 12416458905)) (node (lf 12416622757) (lf 9150539910550412492830) (lf 12416622757) (lf 12416622757)) (node (lf 105784551419033653416149022) (lf 990890336124108848) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178761) (lf 8191147092427720228900) (lf 3178761) (lf 3178761))) (node (node (lf 122606218043535) (lf 117659019165736) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570810925) (lf 9297969755648862617644) (lf 68723570810925) (lf 68723570810925)) (node (lf 6913040425) (lf 6493974564656153624584) (lf 6913040425) (lf 6913040425)) (lf 3342661))) (node (node (node (lf 1597579) (lf 14228676692) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 136354743648356) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 8412724220483030745172) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2007267) (lf 1071964472849842244) (lf 2007267) (lf 2007267))) (node (node (lf 86871016292486) (lf 1080956278874701864) (lf 86871016292486) (lf 86871016292486)) (node (lf 131404458745999) (lf 8855211860285916020764) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120868889) (lf 129754385711212) (lf 8120868889) (lf 8120868889)) (node (lf 16980549821) (lf 7231916395095520575514) (lf 16980549821) (lf 16980549821))) (node (node (lf 120407194820755) (lf 1144040762276560998) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564823) (lf 9297969753449839362088) (lf 1564823) (lf 1564823)) (node (lf 6510338081) (lf 1112519962461585468) (lf 6510338081) (lf 6510338081)) (node (lf 3277083) (lf 7231970450385677025328) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293657) (lf 126455380754476) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100905971885) (lf 8412679162496524402732) (lf 139100905971885) (lf 139100905971885)) (node (lf 16040960235) (lf 8191147077034557440008) (lf 16040960235) (lf 16040960235)) (lf 3211609))) (node (node (node (lf 1351813) (lf 774702708119928856) (lf 1351813) (lf 1351813)) (node (lf 828755251310133384) (lf 7822176175558769311768) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925259) (lf 9150621013826612281444) (lf 1925259) (lf 1925259)) (node (lf 8121131093) (lf 6936696425724523053070) (lf 8121131093) (lf 8121131093))) (node (node (lf 14295670931) (lf 1008913530592428078) (lf 14295670931) (lf 14295670931)) (node (lf 62126769446953) (lf 9150422815860589019164) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967070875) (lf 806232304564568090) (lf 14967070875) (lf 14967070875)) (node (lf 140204578824415) (lf 8781650062872800903194) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10537361549) (lf 123155503644696) (lf 10537361549) (lf 10537361549)) (node (lf 16711622837) (lf 1080973873006903336) (lf 16711622837) (lf 16711622837)) (node (lf 15772475619) (lf 1071986465699643500) (lf 15772475619) (lf 15772475619)) (node (lf 3244331) (lf 8191237177614407335996) (lf 3244331) (lf 3244331))) (node (node (lf 864779649745649816) (lf 116560312827956) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8523341855) (lf 1008916279371497518) (lf 8523341855) (lf 8523341855)) (node (lf 132507057873125) (lf 8781713103371979554824) (lf 132507057873125) (lf 132507057873125)) (lf 3178861))) (node (node (node (lf 1188963496369373188) (lf 109961632899100) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 59926672416805) (lf 900825488791437336) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698586323) (lf 806234502379896840) (lf 14698586323) (lf 14698586323)) (node (lf 1040503) (lf 8191147080333092323342) (lf 1040503) (lf 1040503))) (node (node (lf 10268893331) (lf 1080971125838446656) (lf 10268893331) (lf 10268893331)) (node (lf 1080961229026328744) (lf 9150620974244193681436) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709890977949) (lf 1062947929088426016) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980517057) (lf 8117414157129253093408) (lf 16980517057) (lf 16980517057))) (node (node (lf 18144022454287) (lf 105563719991326) (lf 18144022454287) (lf 18144022454287)) (node (lf 1126003273486450842) (lf 8486511172588747358248) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1099008066820260036) (lf 6936615357632695353352) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359035) (lf 8781650099156684619868) (lf 3359035) (lf 3359035))) (node (node (lf 88255274378863047984037892) (lf 117660629778496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208975238779502624) (lf 8855401024664405458996) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 69826572574767) (lf 999883789067599898) (lf 69826572574767) (lf 69826572574767)) (lf 3449251)))) (node (node (node (node (lf 1161947396767268868) (lf 13087637548) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 8412526040113757855876) (lf 123159664394326) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1614019) (lf 1035953272043389028) (lf 1614019) (lf 1614019)) (node (lf 16175194349) (lf 990888684440748080) (lf 16175194349) (lf 16175194349))) (node (node (lf 774704907278172292) (lf 1134993976845107230) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719375) (lf 6346436651858344083484) (lf 3288719375) (lf 3288719375)) (node (lf 135254830145746) (lf 98418102992944) (lf 135254830145746) (lf 135254830145746)) (node (lf 2072701) (lf 6936696432321592819738) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 1135024766928781398) (lf 1269787) (lf 1269787)) (node (lf 16443154597) (lf 9371909846634584522782) (lf 16443154597) (lf 16443154597)) (node (lf 123710025162911) (lf 1112518862144634928) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293449) (lf 8117414159328276348964) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627843104918) (lf 131952670539816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95509714816837451367415836) (lf 8264979109117012951084) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8121098341) (lf 8191075019440519381000) (lf 8121098341) (lf 8121098341)) (lf 3260743))) (node (node (node (lf 7158066364012550996100) (lf 15033983072) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 136354877866086) (lf 2751766537) (lf 2751766537)) (node (lf 179226167328774) (lf 8855473099850629562452) (lf 179226167328774) (lf 179226167328774)) (node (lf 2023651) (lf 1062971567246245982) (lf 2023651) (lf 2023651))) (node (node (lf 10109185075051814371347) (lf 783720902490964012) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1071961176731410574) (lf 9150368772665060474908) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1549304248956272664) (lf 130853897338990) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 139104664527069) (lf 8781442897289941483546) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8043618171440365453450) (lf 1135043458626453624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2023575) (lf 8486340035802906968104) (lf 2023575) (lf 2023575)) (node (lf 123710025212065) (lf 1112518863486812228) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522845) (lf 8781496952580097933360) (lf 3522845) (lf 3522845))) (node (node (lf 10625756967207516225564) (lf 139649520484396) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401697948) (lf 9371954890327439704108) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16846282987) (lf 8117414143935113560072) (lf 16846282987) (lf 16846282987)) (lf 3244381))) (node (node (node (lf 1006706695) (lf 963877532842246168) (lf 1006706695) (lf 1006706695)) (node (lf 1342104577880981538) (lf 8486258962213521129496) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 647183) (lf 9298276032309361573990) (lf 647183) (lf 647183)) (node (lf 8389566517) (lf 8707583856803861233678) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147957893) (lf 1116999921649516590) (lf 12147957893) (lf 12147957893)) (node (lf 11216124835161333678120) (lf 1035937875927810076) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1810525) (lf 882803943590625306) (lf 1810525) (lf 1810525)) (node (lf 17114833121) (lf 7231862355198526914592) (lf 17114833121) (lf 17114833121))) (node (node (lf 121508719730843) (lf 92369446043676) (lf 121508719730843) (lf 121508719730843)) (node (lf 12416524441) (lf 7896161319033439420456) (lf 12416524441) (lf 12416524441)) (node (lf 1876069) (lf 720652915320291336) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 8707854098070271393852) (lf 3408175) (lf 3408175))) (node (node (lf 1335331) (lf 136351522422836) (lf 1335331) (lf 1335331)) (node (lf 17114341567) (lf 1135017068938100782) (lf 17114341567) (lf 17114341567)) (node (lf 130307900350637) (lf 792711609138413582) (lf 130307900350637) (lf 130307900350637)) (lf 3309933))) (node (node (node (lf 1188972293469052932) (lf 1035913685531148316) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 97318390243469) (lf 9150539907251877609496) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043744303020015894674) (lf 1062947927477813256) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023639) (lf 8117414147233648443406) (lf 2023639) (lf 2023639))) (node (node (lf 10671546515) (lf 125357748936804) (lf 10671546515) (lf 10671546515)) (node (lf 434227) (lf 9372080982320913285148) (lf 434227) (lf 434227)) (node (lf 139103053717661) (lf 806241101328810020) (lf 139103053717661) (lf 139103053717661)) (node (lf 16711950529) (lf 8117450185926272122912) (lf 16711950529) (lf 16711950529))) (node (node (lf 88521357615255) (lf 125354929586206) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026797) (lf 8855464068462118993960) (lf 35738222026797) (lf 35738222026797)) (node (lf 9003074083391570215076) (lf 8707502788712033533960) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309885)) (node (node (lf 125905424130211) (lf 136352327729216) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115691421857) (lf 1135017069743407162) (lf 106115691421857) (lf 106115691421857)) (node (lf 110621361574202983892762670) (lf 792721504743063584) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 13087703092) (lf 1335429) (lf 1335429)) (node (lf 11342766215) (lf 139652339056726) (lf 11342766215) (lf 11342766215)) (node (lf 178127595274309) (lf 1117019164847833190) (lf 178127595274309) (lf 178127595274309)) (node (lf 16175194289) (lf 882808890453426236) (lf 16175194289) (lf 16175194289))) (node (node (lf 1171471) (lf 783718703467708456) (lf 1171471) (lf 1171471)) (node (lf 7449468943) (lf 8486258964412544385052) (lf 7449468943) (lf 7449468943)) (node (lf 6510272597) (lf 135802303643708) (lf 6510272597) (lf 6510272597)) (node (lf 14020088513050675347548) (lf 8707583863400931000346) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10404368998033204142098) (lf 1135030260728823904) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1564857) (lf 8486276985408123666472) (lf 1564857) (lf 1564857)) (node (lf 1144037465621479638) (lf 999902483382517820) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244303) (lf 8191237164420267802660) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 95669054717996) (lf 1318945) (lf 1318945)) (node (lf 103916399599773) (lf 7896071249239915102252) (lf 103916399599773) (lf 103916399599773)) (node (lf 1621361844068073572) (lf 6936714436824497684488) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3195211))) (node (node (node (lf 4630814725) (lf 16107724912) (lf 4630814725) (lf 4630814725)) (node (lf 97318121824393) (lf 138554572243056) (lf 97318121824393) (lf 97318121824393)) (node (lf 745551) (lf 9372062998708729348180) (lf 745551) (lf 745551)) (node (lf 2056403) (lf 6493947546356924235790) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 109962706640940) (lf 10403111059) (lf 10403111059)) (node (lf 26941189365801) (lf 7084387479601361141788) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241869851) (lf 806234502782550030) (lf 6241869851) (lf 6241869851)) (node (lf 2089087) (lf 8117450182627737239578) (lf 2089087) (lf 2089087))) (node (node (lf 51129505521691) (lf 86871619387416) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543145) (lf 8412580081105698816040) (lf 4362543145) (lf 4362543145)) (node (lf 1843421) (lf 999920075568562268) (lf 1843421) (lf 1843421)) (node (lf 3277089) (lf 8781532981377116962864) (lf 3277089) (lf 3277089))) (node (node (lf 106113677910173) (lf 123156980039726) (lf 106113677910173) (lf 106113677910173)) (node (lf 1564735) (lf 9372080991117006307372) (lf 1564735) (lf 1564735)) (node (lf 68727060930661) (lf 8191237149027105013768) (lf 68727060930661) (lf 68727060930661)) (lf 3162463))) (node (node (node (lf 319495) (lf 1080971123154092056) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 7822194189957278826520) (lf 1417261) (lf 1417261)) (node (lf 16175079625) (lf 98415687041032) (lf 16175079625) (lf 16175079625)) (node (lf 16712114389) (lf 7231862345302922264590) (lf 16712114389) (lf 16712114389))) (node (node (lf 810733705035399300) (lf 954865384912748602) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 132503030849709) (lf 8412670146501176623132) (lf 132503030849709) (lf 132503030849709)) (node (lf 68725718556701) (lf 806234503990509600) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114800321) (lf 8781388857392947822624) (lf 17114800321) (lf 17114800321))) (node (node (lf 121506840682637) (lf 123155772080156) (lf 121506840682637) (lf 121506840682637)) (node (lf 1531963) (lf 9150539916047970631720) (lf 1531963) (lf 1531963)) (node (lf 59930162274341) (lf 882782501905924104) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309873) (lf 8781713131959281877052) (lf 3309873) (lf 3309873))) (node (node (lf 15235080355) (lf 123157785346106) (lf 15235080355) (lf 15235080355)) (node (lf 12819226783) (lf 9298167915131978907694) (lf 12819226783) (lf 12819226783)) (node (lf 1135039063399416036) (lf 999877191997833230) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3244399))) (node (node (node (lf 92919001325701) (lf 756691608145297438) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304007577741) (lf 9150548914451132366872) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832804051) (lf 98415821291534) (lf 14832804051) (lf 14832804051)) (node (lf 8389615675) (lf 8117450176030667472910) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 1008922877850550356) (lf 14429642887) (lf 14429642887)) (node (lf 1482931) (lf 900814494077648926) (lf 1482931) (lf 1482931)) (node (lf 1135028616763703452) (lf 1062947929356861476) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1144052860462039232) (lf 8191345248612301635616) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 105014166282383) (lf 139648580960286) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860085) (lf 9298194933431208296488) (lf 68723570860085) (lf 68723570860085)) (node (lf 909415) (lf 6493947543058389352456) (lf 909415) (lf 909415)) (lf 3440961)) (node (node (lf 99517413531813) (lf 15302459492) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575585) (lf 8855401027962940342330) (lf 12953575585) (lf 12953575585)) (node (lf 140203773452463) (lf 999887087602483232) (lf 140203773452463) (lf 140203773452463)) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 13087801408) (lf 1335431) (lf 1335431)) (node (lf 11745419399) (lf 138553498501216) (lf 11745419399) (lf 11745419399)) (node (lf 125908377215173) (lf 1144050658216755320) (lf 125908377215173) (lf 125908377215173)) (node (lf 1974449) (lf 1071960074803331132) (lf 1974449) (lf 1974449))) (node (node (lf 1216014783430770703) (lf 1008898684836642856) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 105015240155279) (lf 9371702679952213475356) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510272537) (lf 135804451127388) (lf 6510272537) (lf 6510272537)) (node (lf 16980598973) (lf 8117306067439661121562) (lf 16980598973) (lf 16980598973))) (node (node (lf 87421711769747) (lf 1135032463510175844) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564851) (lf 7822203205952626606120) (lf 1564851) (lf 1564851)) (node (lf 1144036915530088606) (lf 1062952874139287612) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3490067) (lf 8781641061171104284708) (lf 3490067) (lf 3490067))) (node (node (lf 53328528793625) (lf 116559775957036) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557138589) (lf 7896161321232462676012) (lf 106115557138589) (lf 106115557138589)) (node (lf 7449976939) (lf 8781388844198808289288) (lf 7449976939) (lf 7449976939)) (lf 3342667))) (node (node (node (lf 13221568645) (lf 16913031292) (lf 13221568645) (lf 13221568645)) (node (lf 101716705222793) (lf 6862891440528599253016) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794243) (lf 9150621006130030886998) (lf 1794243) (lf 1794243)) (node (lf 1728691) (lf 8707556835206096961550) (lf 1728691) (lf 1728691))) (node (node (lf 12147957907) (lf 1080971124496269356) (lf 12147957907) (lf 12147957907)) (node (lf 62126769446959) (lf 8264979100320919928860) (lf 62126769446959) (lf 62126769446959)) (node (lf 16846135515) (lf 999897533097164814) (lf 16846135515) (lf 16846135515)) (node (lf 17114816735) (lf 8191345245313766752282) (lf 17114816735) (lf 17114816735))) (node (node (lf 10478164998020239958042) (lf 105563317338136) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8120639513) (lf 963880282695057448) (lf 8120639513) (lf 8120639513)) (node (lf 7181492323) (lf 1112519964609069148) (lf 7181492323) (lf 7181492323)) (node (lf 3309861) (lf 8707863098672456384560) (lf 3309861) (lf 3309861))) (node (node (lf 106113677893785) (lf 136351119769646) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228341807) (lf 8264979110216524578862) (lf 4228341807) (lf 4228341807)) (node (lf 13429734148749317144620) (lf 8707854069482969071624) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3318163))) (node (node (node (lf 10134610055) (lf 711654512359882780) (lf 10134610055) (lf 10134610055)) (node (lf 4094009381) (lf 9150359763266782461976) (lf 4094009381) (lf 4094009381)) (node (lf 1966304) (lf 806229004821676040) (lf 1966304) (lf 1966304)) (node (lf 16980549813) (lf 8781388847497343172622) (lf 16980549813) (lf 16980549813))) (node (node (lf 954862087519223940) (lf 1135009370007896122) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 106114751766697) (lf 8412724189696705167388) (lf 106114751766697) (lf 106114751766697)) (node (lf 12839492372788973043740) (lf 882803943993278496) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980582641) (lf 8191147090228696973344) (lf 16980582641) (lf 16980582641))) (node (node (lf 14832607389) (lf 138548935098396) (lf 14832607389) (lf 14832607389)) (node (lf 138001394393243) (lf 8486466136592473571368) (lf 138001394393243) (lf 138001394393243)) (node (lf 134706081079493) (lf 1071933686255829000) (lf 134706081079493) (lf 134706081079493)) (node (lf 3424565) (lf 8707863109667572662340) (lf 3424565) (lf 3424565))) (node (node (lf 55528357437477) (lf 136351925076026) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738221944865) (lf 7084387492795500675124) (lf 35738221944865) (lf 35738221944865)) (node (lf 1135039063399366828) (lf 792718206208180250) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3408241))) (node (node (node (lf 756688309476966532) (lf 837756401438113822) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304812884109) (lf 8855473066865280729112) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443482325) (lf 135800021942298) (lf 16443482325) (lf 16443482325)) (node (lf 16980599003) (lf 8191345238716696985614) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805780631) (lf 1135023663659057236) (lf 10805780631) (lf 10805780631)) (node (lf 11363464596172608782372) (lf 9371720695450234617886) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 53332690001951) (lf 1112519960850972708) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162371) (lf 8781650066171335786528) (lf 3162371) (lf 3162371))) (node (node (lf 122606218076311) (lf 102265856147496) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738221977645) (lf 8486285994806401679404) (lf 35738221977645) (lf 35738221977645)) (node (lf 135255434215590) (lf 8191047997842755108872) (lf 135255434215590) (lf 135255434215590)) (lf 3195205)) (node (node (lf 125905424130181) (lf 117661971955796) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115557105825) (lf 1117002671636545600) (lf 106115557105825) (lf 106115557105825)) (node (lf 1144046262788341934) (lf 846766899294863396) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 13087473688))))) (node (node (node (node (node (lf 155655) (lf 11275427880) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 136353669906516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953526433) (lf 1080981571735781462) (lf 12953526433) (lf 12953526433)) (node (lf 7584194609) (lf 1071946880663797796) (lf 7584194609) (lf 7584194609))) (node (node (lf 1155211) (lf 1026907585788018718) (lf 1155211) (lf 1155211)) (node (lf 1062952877763625100) (lf 8264852999531353325596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 778327) (lf 98417297686564) (lf 778327) (lf 778327)) (node (lf 16846250171) (lf 8781713106670514438158) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416393353) (lf 1080981571400237142) (lf 12416393353) (lf 12416393353)) (node (lf 12685058213) (lf 8412679154799943008286) (lf 12685058213) (lf 12685058213)) (node (lf 105785658228184424395685918) (lf 1112510066051481648) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211529) (lf 8707655926492527198244) (lf 3211529) (lf 3211529))) (node (node (lf 122608365592719) (lf 123156577386536) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570810909) (lf 7084387488397454164012) (lf 68723570810909) (lf 68723570810909)) (node (lf 8121098343) (lf 6936696422425988169736) (lf 8121098343) (lf 8121098343)) (lf 3162439))) (node (node (node (lf 1335443) (lf 14362435670) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 138553766936676) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 9150593983432754987092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2007251) (lf 999920072951316572) (lf 2007251) (lf 2007251))) (node (node (lf 95667109314694) (lf 1080971124227833896) (lf 95667109314694) (lf 95667109314694)) (node (lf 855780697969049742) (lf 9150359765465805717532) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8120967193) (lf 129751768293484) (lf 8120967193) (lf 8120967193)) (node (lf 16980484317) (lf 8117360110635189665818) (lf 16980484317) (lf 16980484317))) (node (node (lf 120409073901723) (lf 1117024662070427760) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023615) (lf 900822191330246696) (lf 2023615) (lf 2023615)) (node (lf 6510321697) (lf 990899682174271556) (lf 6510321697) (lf 6510321697)) (node (lf 3293467) (lf 8117414165925346115632) (lf 3293467) (lf 3293467))) (node (node (lf 10625612834976808796184) (lf 131952938975276) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100905906333) (lf 9150548925446248644652) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906726115) (lf 8707655911099364409352) (lf 15906726115) (lf 15906726115)) (lf 3277145))) (node (node (node (lf 1613957) (lf 864774700667502616) (lf 1613957) (lf 1613957)) (node (lf 828759099802173576) (lf 7895963151853741735960) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 128657491771530) (lf 9150666049822886068324) (lf 128657491771530) (lf 128657491771530)) (node (lf 8121131061) (lf 7231844330904412749838) (lf 8121131061) (lf 8121131061))) (node (node (lf 10537345157) (lf 1035923581135798318) (lf 10537345157) (lf 10537345157)) (node (lf 11215908654132681343016) (lf 9297996768450533867548) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698569883) (lf 1112477079225761818) (lf 14698569883) (lf 14698569883)) (node (lf 9408965512754617893054) (lf 8781713113267584204826) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12684861595) (lf 126454038577176) (lf 12684861595) (lf 12684861595)) (node (lf 12953526441) (lf 1117002670025932840) (lf 12953526441) (lf 12953526441)) (node (lf 15504007331) (lf 1112519965682810988) (lf 15504007331) (lf 15504007331)) (node (lf 3260715) (lf 8707746011679214305340) (lf 3260715) (lf 3260715))) (node (node (lf 1008911880453079196) (lf 123157382692916) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953575611) (lf 1026930677881012270) (lf 12953575611) (lf 12953575611)) (node (lf 139104396091627) (lf 693632417336082446) (lf 139104396091627) (lf 139104396091627)) (lf 3195245))) (node (node (node (lf 1188972292462395396) (lf 109964250284060) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59927477755949) (lf 1035937875659374616) (lf 59927477755949) (lf 59927477755949)) (node (lf 14295916691) (lf 806241099449761800) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 8707655914397899292686) (lf 2040055) (lf 2040055))) (node (node (lf 10671562903) (lf 1135012668542779456) (lf 10671562903) (lf 10671562903)) (node (lf 1080969475564880044) (lf 9298194926834138529820) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 139103053766869) (lf 1112518861070893088) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980385985) (lf 8191201133424225517600) (lf 16980385985) (lf 16980385985))) (node (node (lf 52229017165851) (lf 116558836432926) (lf 52229017165851) (lf 52229017165851)) (node (lf 1126004372998078618) (lf 8855446054063609479208) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1099008066820260004) (lf 7231763262812585050120) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391803) (lf 8781713149551467921500) (lf 3391803) (lf 3391803))) (node (node (lf 88255274414894044026257412) (lf 123158187999296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238511067168) (lf 9298023806540972556346) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 69826438291503) (lf 1062934183850901530) (lf 69826438291503) (lf 69826438291503)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 11678081070) (lf 1106053) (lf 1106053)) (node (lf 3154452519) (lf 126458199326806) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 1080989268317175908) (lf 1728707) (lf 1728707)) (node (lf 132507192107185) (lf 999895883695505456) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85771370446980) (lf 1144001176099864606) (lf 85771370446980) (lf 85771370446980)) (node (lf 7449485359) (lf 6420223628153316507676) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568553951382) (lf 96766419460144) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727732019293) (lf 7231844337501482516506) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 32437673631771) (lf 1026943873429831776) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002857885867424759972) (lf 900814494748737576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202833862815) (lf 1071953475719815216) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326217) (lf 8191201135623248773156) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627843104910) (lf 136350717116456) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557187765) (lf 8412553061706957799468) (lf 106115557187765) (lf 106115557187765)) (node (lf 7584129065) (lf 8707583853505326350344) (lf 7584129065) (lf 7584129065)) (lf 3293511))) (node (node (node (lf 1089541) (lf 15301959780) (lf 1089541) (lf 1089541)) (node (lf 3288670217) (lf 138553901154406) (lf 3288670217) (lf 3288670217)) (node (lf 179227241070598) (lf 9150621005030519259220) (lf 179227241070598) (lf 179227241070598)) (node (lf 2023635) (lf 1071978766501003358) (lf 2023635) (lf 2023635))) (node (node (lf 1237139) (lf 878300894926897196) (lf 1237139) (lf 1237139)) (node (lf 8781505959783715618958) (lf 6862999529118679597084) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794139) (lf 130851279921262) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 8117414153830718210074) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8043618172539877081226) (lf 1144052853146370172) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361316282518) (lf 9297996775047603634216) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1843423) (lf 1071964470836232243) (lf 1843423) (lf 1843423)) (node (lf 3178785) (lf 8117450194722365145136) (lf 3178785) (lf 3178785))) (node (node (lf 10625756967207516225560) (lf 102266258800686) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9298023808194401632412) (lf 8855473077860397006892) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1126030764565946594) (lf 8191201120230085984264) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3277149))) (node (node (node (lf 73735) (lf 1008889888743620632) (lf 73735) (lf 73735)) (node (lf 1342130966160048162) (lf 8855193843688383250456) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7449862223) (lf 9298276037806919712880) (lf 7449862223) (lf 7449862223)) (node (lf 7852564533) (lf 8781370833098833657870) (lf 7852564533) (lf 7852564533))) (node (node (lf 14295441541) (lf 1026927929504596020) (lf 14295441541) (lf 14295441541)) (node (lf 11216124835161333661736) (lf 1080973872201596956) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 68725987057749) (lf 999897533902471194) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114833089) (lf 8117306070738196004896) (lf 17114833089) (lf 17114833089))) (node (node (lf 10805813389) (lf 105563585773596) (lf 10805813389) (lf 10805813389)) (node (lf 16711622825) (lf 8265096200508301541416) (lf 16711622825) (lf 16711622825)) (node (lf 7315693637) (lf 738667313829806088) (lf 7315693637) (lf 7315693637)) (node (lf 3178801) (lf 8781641074365243818044) (lf 3178801) (lf 3178801))) (node (node (lf 303139) (lf 138550545711156) (lf 303139) (lf 303139)) (node (lf 12819325103) (lf 1144024268192858158) (lf 12819325103) (lf 12819325103)) (node (lf 139104127639725) (lf 846754804666957838) (lf 139104127639725) (lf 139104127639725)) (lf 3342701))) (node (node (node (lf 92919001325703) (lf 1080971123422527516) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304007577765) (lf 8265105198911463276568) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 1071931485487259656) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 8191201123528620867598) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 126457260564582) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 7822176178857304195102) (lf 483379) (lf 483379)) (node (lf 1135030266232520916) (lf 1112485875990003748) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16175079617) (lf 8191237162221244547104) (lf 16175079617) (lf 16175079617))) (node (node (lf 88521357615247) (lf 131951999451166) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026781) (lf 9150611973642008690728) (lf 35738222026781) (lf 35738222026781)) (node (lf 1099008066820014244) (lf 8781289765007005958152) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3350935)) (node (node (lf 99517413499043) (lf 138551351017536) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575613) (lf 8412670162993851039802) (lf 12953575613) (lf 12953575613)) (node (lf 132507192090799) (lf 846764700271607840) (lf 132507192090799) (lf 132507192090799)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 12483387450) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 125359358771296) (lf 15503532199) (lf 15503532199)) (node (lf 178126521409540) (lf 1117024662405972080) (lf 178126521409540) (lf 178126521409540)) (node (lf 1974509) (lf 990895281510514748) (lf 1974509) (lf 1974509))) (node (node (lf 1215997190170861574) (lf 878300894658461736) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 91277957943850287122137102) (lf 8855193845887406506012) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120885333) (lf 107764153155652) (lf 8120885333) (lf 8120885333)) (node (lf 14020088513050675347516) (lf 8781370839695903424538) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10404369013426501156891) (lf 1035953271707844708) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1515687) (lf 8855211866882985787432) (lf 1515687) (lf 1515687)) (node (lf 1008928926708973726) (lf 1112511166368432188) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3260687) (lf 8707745998485074772004) (lf 3260687) (lf 3260687))) (node (node (lf 18144022470681) (lf 102266124582956) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021037) (lf 9298023798844391161900) (lf 139100906021037) (lf 139100906021037)) (node (lf 1621357445350457384) (lf 8117306057544056471560) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3244363))) (node (node (node (lf 9463472261) (lf 16644137080) (lf 9463472261) (lf 9463472261)) (node (lf 101716705222821) (lf 139654083887216) (lf 101716705222821) (lf 101716705222821)) (node (lf 876623) (lf 8486511197877514797142) (lf 876623) (lf 876623)) (node (lf 2056371) (lf 6936669404126758780942) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 954870334929666092) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688749) (lf 900822190524940316) (lf 62125695688749) (lf 62125695688749)) (node (lf 6376087579) (lf 806241099852414990) (lf 6376087579) (lf 6376087579)) (node (lf 14093884496544902529086) (lf 8191237158922709663770) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 51131384569883) (lf 92369177608216) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543129) (lf 9150449844055423057960) (lf 4362543129) (lf 4362543129)) (node (lf 15101304993) (lf 1112511168515915868) (lf 15101304993) (lf 15101304993)) (node (lf 3326241) (lf 8191345257408394657840) (lf 3326241) (lf 3326241))) (node (node (lf 123705863954589) (lf 125356003328046) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592315) (lf 900818893197967406) (lf 4362592315) (lf 4362592315)) (node (lf 62129722662957) (lf 8707745983091911983112) (lf 62129722662957) (lf 62129722662957)) (lf 3211615))) (node (node (node (lf 9597689991) (lf 1116976279800709144) (lf 9597689991) (lf 9597689991)) (node (lf 3288703013) (lf 7895981166252251250712) (lf 3288703013) (lf 3288703013)) (node (lf 16107962568) (lf 76974941724680) (lf 16107962568) (lf 16107962568)) (node (lf 16712114357) (lf 8117306060842591354894) (lf 16712114357) (lf 16712114357))) (node (node (lf 954848893111255172) (lf 954870335869190202) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 106114751783081) (lf 9150539909450900865052) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839492374438441861204) (lf 806241101060374560) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114734817) (lf 6936768493214165762080) (lf 17114734817) (lf 17114734817))) (node (node (lf 121508719763613) (lf 125354795368476) (lf 121508719763613) (lf 121508719763613)) (node (lf 4094124059) (lf 9298113868637915480104) (lf 4094124059) (lf 4094124059)) (node (lf 130307497681093) (lf 990868892963012616) (lf 130307497681093) (lf 130307497681093)) (node (lf 3326257) (lf 8191345268403510935620) (lf 3326257) (lf 3326257))) (node (node (lf 1017911383462019235) (lf 125356808634426) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114325167) (lf 8855473078959908634670) (lf 17114325167) (lf 17114325167)) (node (lf 1080994218402152620) (lf 1062927586781134862) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3285391))) (node (node (node (lf 110511187370117) (lf 774706006654812190) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460010125) (lf 9150593950447406153752) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916741) (lf 78074721787918) (lf 14295916741) (lf 14295916741)) (node (lf 8523833403) (lf 8191237152325639897102) (lf 8523833403) (lf 8523833403))) (node (node (lf 7895918115861830975622) (lf 1026937276360065108) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1532083) (lf 7895981169550786134046) (lf 1532083) (lf 1532083)) (node (lf 1135030266232471708) (lf 1112518861339328548) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1144052859925168320) (lf 8707854082677108604960) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 122606352326799) (lf 94569274638376) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064438813) (lf 9150666016837537234984) (lf 33539064438813) (lf 33539064438813)) (node (lf 131407143526567) (lf 6936669400828223897608) (lf 131407143526567) (lf 131407143526567)) (lf 3522881)) (node (node (lf 95119098552453) (lf 15436677222) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115557171377) (lf 9298194943326812946490) (lf 106115557171377) (lf 106115557171377)) (node (lf 1144046262788374758) (lf 1062937482385784864) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 1638539) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 139653010145376) (lf 15503581351) (lf 15503581351)) (node (lf 117111478853765) (lf 8265105231896812109908) (lf 117111478853765) (lf 117111478853765)) (node (lf 111830139851395718072385586) (lf 990899679557025860) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9961593105864873598982) (lf 1008913530189774888) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131404458762415) (lf 900814493943431196) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120885273) (lf 122057804316766) (lf 8120885273) (lf 8120885273)) (node (lf 139105067180253) (lf 8707601877799440515098) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 102815008792731) (lf 1144039662764933220) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466535) (lf 8412499016312405999656) (lf 1466535) (lf 1466535)) (node (lf 1843297) (lf 1112518862949941308) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 8707863092075386617892) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293663) (lf 117659287601196) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472885) (lf 9150539918246993887276) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315742819) (lf 6936768480020026228744) (lf 7315742819) (lf 7315742819)) (lf 3162451))) (node (node (node (lf 1155205) (lf 17046790270) (lf 1155205) (lf 1155205)) (node (lf 6789194545579406164104) (lf 8486204919017992585240) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925315) (lf 9372081014206750490710) (lf 1925315) (lf 1925315)) (node (lf 9224480056518695862450) (lf 8781343811501069385742) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295441555) (lf 1135014320024813612) (lf 14295441555) (lf 14295441555)) (node (lf 35737416605737) (lf 8412553052910864777244) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853147) (lf 1062947927880466446) (lf 14832853147) (lf 14832853147)) (node (lf 17114718431) (lf 8707854079378573721626) (lf 17114718431) (lf 17114718431))) (node (node (lf 10805813403) (lf 13423018008) (lf 10805813403) (lf 10805813403)) (node (lf 12953526453) (lf 1008916278968844328) (lf 12953526453) (lf 12953526453)) (node (lf 15504023779) (lf 1112518865231642718) (lf 15504023779) (lf 15504023779)) (node (lf 3326245) (lf 8781650074967428808752) (lf 3326245) (lf 3326245))) (node (node (lf 123705863938201) (lf 138550143057966) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228341791) (lf 900825490267832366) (lf 4228341791) (lf 4228341791)) (node (lf 13429788193594314407980) (lf 8781641045777941495816) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342687))) (node (node (node (lf 11208351879) (lf 756690508633669660) (lf 11208351879) (lf 11208351879)) (node (lf 7315234853) (lf 9297933715856727310360) (lf 7315234853) (lf 7315234853)) (node (lf 16107962568) (lf 1112473779482869768) (lf 16107962568) (lf 16107962568)) (node (lf 16443547861) (lf 6936768483318561112078) (lf 16443547861) (lf 16443547861))) (node (node (lf 954862087519273092) (lf 963875882702389312) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 132503030833321) (lf 9371954881531346681884) (lf 132503030833321) (lf 132503030833321)) (node (lf 12839492374438441811996) (lf 1112496870838009888) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980582625) (lf 8707655924293503942688) (lf 16980582625) (lf 16980582625))) (node (node (lf 121508719730829) (lf 92369580261406) (lf 121508719730829) (lf 121508719730829)) (node (lf 855787295844221082) (lf 8855401018067335692328) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 134706081079461) (lf 5682236760618164142088) (lf 134706081079461) (lf 134706081079461)) (node (lf 3522869) (lf 8781650085962545086532) (lf 3522869) (lf 3522869))) (node (node (lf 55528894308389) (lf 138550948364346) (lf 55528894308389) (lf 55528894308389)) (node (lf 35737953509409) (lf 9297996781644673400884) (lf 35737953509409) (lf 35737953509409)) (node (lf 1957999) (lf 846761401736724506) (lf 1957999) (lf 1957999)) (lf 3506547))) (node (node (node (lf 900803497552822404) (lf 864777999202385950) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 846773498580074636) (lf 9150620972045170425880) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16443416773) (lf 87970325880864) (lf 16443416773) (lf 16443416773)) (node (lf 16980598971) (lf 8707854072781503954958) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893321) (lf 1135023667417153620) (lf 10268893321) (lf 10268893321)) (node (lf 93091568025198314593337380) (lf 6862972508620426952734) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825498701855) (lf 846775148047990832) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227907) (lf 8781713116566119088160) (lf 3227907) (lf 3227907))) (node (node (lf 105014032031887) (lf 105564391079976) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311925) (lf 8855220876281263800364) (lf 68723839311925) (lf 68723839311925)) (node (lf 135255904018598) (lf 8707556831907562078216) (lf 135255904018598) (lf 135255904018598)) (lf 3227973)) (node (node (lf 125906229502117) (lf 123159530176596) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559217) (lf 8855401031261475225664) (lf 12953559217) (lf 12953559217)) (node (lf 1974385) (lf 882795696313892900) (lf 1974385) (lf 1974385)) (lf 10470121500))))))
set_option maxRecDepth 524288 in
private def p29404 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fee41d808b010e3a8c1ba83791026202c13f81f503fe1f1e4038591105d06ee7f78817011607040dd87ff10060dec0878ea2876b0a9c10f85f68337063c0438dec831f063c41d902b03361b9422e41a58e2606763f487c6833706740cd8827032a022c044844303161454079818907a20ed427c882b103620fc40b81a3034a199433b87ff0ff61ae43fc8ff3202d209e0c7883b108e066c04581950112062c28686df106e209c3fd4847833a20fc0cd819501160224073818907a2205c33b8665076a062c27c86b90a561fcc81187f50ffe1dc480b484381160224806419b833a110c0cd85192036401c43f419ba03a066c0c781950116021c29785352036408c443888d204a217436f81611116032c0648369110221ec1f086450daf3fac180419d832a06747fd818f0d9a14bc80d888c833b11740c781950116022436586d711ce24540cf885b1fee22320c7d02b1086063c4708a6d2056063c0ca819d0d1a110c04580891096062c81480e7031214541938846831f0654815819d08ba022c04486d9031e212e421902b0886221428c901a90870674815868d032a110c04580891086062c81480e703120c9c36183cb0a2a211e37a86710c4e1242421c8032056110c80d85192056067c425881a833b40ac42188471fca0674425c6d908b9211e421902b108e213c480884b11c21b5424f8910909740ac5368842908f210c8158883109629b442386d50936215a441c843034a129c24e89090daa237a421d02b032a110c0458089200214540c5901b1106221424e8842a003400481581950886400c28c902ca007022c04483cb01e60622800d02b0d1a0654221808b00220084044819d031640a428a866d0dea19c432a865701b506760ce88e12002213a0cec19d2006211a0cec1a5033940b60ca808b0112062c8164827893e209a80ed01d10fd40ae815852f205b406c40150238116021c8118ddc86b30bbc1ac502b832a022c044852f031540a60458089204f0c6418a8188910f022c044852f03160cc419c833710f6222c4218657166121d681280870ebe1b5c369887d1112222c33a83710672190c1f087770ef21fc434b85930b1a16c42dc8875110e21dc0fc8282a04b0edc1dd887d0ebe223a811c1351c1940863b8901f8fea1fca80ec52f2037022c044901b1d520594732501b811602240b381691c69406625b816b0229405e045808901ce03240c4881307a20f2c40b8f6b10351df63f4877ca02b1e1c3e25013894e1fea808c0f3201f118c248500d87aa0a9c1948188a0171e2c3f187148be702242f950098eee1de43f84a6d832a022c01280230022006404490070316144c1ec818914da20ac0d287faa00f200c0cf882a8337200c0cd87faa00b1f943ae47658fea1d92801c19f108540060cd81a51109216e48a81a510b53ffe10b857c9ffb084c1534ff987ae17e23afc3d31ff11c0e381875e86030bb41804ffb81160224287818a9ff3022c17b868506cd06760ce887e8be717cc1554fef81160bdc7f74ff781ce0f640c4418f81ce0f2c0c4418b83160c940c74ff58fd21cc27f2c3d91fc93fce38187769fe314fc2b24fef878e0d7a7f2c08b011203cc7f24fed8a7e15f27f5c7730eb71fbc3ad4fe9843e17c42bf4fe78c6e0cba7f2c51303253f8e17b86690d0a18fa7f0c2f5061d0ab604382ad1fbf097c70842ad810e37ea155c2ab06460ab27eec1d104453f6e25f812a9fb30bdc1b0862b065d2da617b867f06c92cde333865314e92cce32c86b30c66159a454c2f706bd22763338fd89137196c3594761913a22a4250889a87cf0ee41f383110ec21dc2598c66716d115be59b8b33092e2cc22b4c5690c4a15ba7ecc34f0caa19c25d5c315064609125d2cba509362eaa7ebc65f0ac93f561a682469fa701047da4fd1829e3f327e7c0cb1f9b021c01f808e9f97042c0bc832e9f930d240dc810a8f8710141f9832e8e031c043e14091810e09ec02080909f8f3ebc7d88fc58f921dfe3f1877e9f8700fc0ad808e8f4b1df43f487a49f83010c2124fbf810e010c0484fbd8c4618d42404a7784da0242124c6bf0a5e17ec22085148487090c18b824894eb0d3c3384a6d81ce039428b8443005929ae5358a6d14ea125453b4b6986a219c2537ca6f16c22da424a8b5494df29bc5ad8497169d29be24d84a1169929ae5348a6f092e29aa534c49b094229a27ddc089014d3ee610f853f0af53ede3038fae9f6b021c0484fb38fce1d027d8c54f006610627d7c54f0b793eb64d489a30b1a269a7d5c7d70f5d3ea62aa803508313e9e32c863e9f4b00c411680668e931c043a44fa38b4a111a7d0c10301a93e7e30d845c9f3b00d420c81e71f371e0c39ec7bd0e793e6630685a50bad1d0e3f487429f2f01447cac29101351cee39d87429f2713142234f91809e019a7c7c5a3051e093a7c6c08100fe3e2e1a682408f0f1f9c3c34f898e721fa43834f878c0616f27c2c5a10b792c663498b188ec31fd43b04f83847202027c0c05101353dfe306845a9efb026c7bdc437049d3de63f387109eef04041974f758fce1c7a7b9c7210e771fa438940c78fc61cea05dc0bb018e00b27b8c66b042e0cba624c3d30d0a0d8a0fec1ed03fa00b25b9cf711892163c5b94f718b0216145bb4f6f8b02305a7b6c2170af53dae198836b07c107de0f481f70059) (ReplayFast.packedGroup 6 0x1d563358f6c8af719ac2bd457f8cd615fa2a5c4110a95109e2068426884b103421241d785f2075a054c0890151029604480a4811f021c047448d8cda1232247c66d091d124e33684928c6318c43aa4fc1881a3f023ddc7d70f7541863be8706a09312f482440a3820640cc11e8235075e028c0e247cd81121f3282fc487087610b43ca87e90f11417614c832e8fb31ef43ec40a3875e02241f882d7065e0174051505b82a6040c0e550598806415282bc045040d415602c805b065d16562ba85948e1f10647e285bc87cb10341f240858ede1c3a041c083001e0212829c53508b9414634984daa09f03ec29381b0841b013c8154205841a005410240a78112017c15180a6a09b1194265504b82f60cba824c4bb0c7d411e00581188ec71d24393431186221de43b148818dee220437c47218fd21c82801c06b0e6b400c39a5045868e102a7fac4db03621eae7fa87aa88471034211503b811213140c0903a9bbf37bc6ef81351c2d410e117806aa08307e4121503f881a01242124c4985ee31223d7c7af0fae1e0281ec4b909e140ee095801b014940e671381371bc91f360b787cc92031a4c2df474192021d0281bc3491f92042a81ac0fb1b7540ce02b9031807201f2817c6c1054a17ea816c87f09e540761e5901d03210d8e17b83d106c540ae07d8064a05340a409981391bc540a66f981371bb5409629780e0a0470bdc1b1501d8632102a80dc63f116610442235017845e0b3a809c3dd05951d5e3b78756a01b403408c5011807e051405880dca01f0074103500d8016094a803c54d0b79400e3eb870a8853103421450018a4e13627fdc22f1fef03ec0354ff382ce149407d81a89fcb007c22347098ea601b63f1870900d701b4000806a9f930c942054fc3810e3f0a469c7090fc61d4a23cc40d11a613ba239c47908e622ca536c40d14d92b260738fc894db011c21448d388f211cc46949158cda4042248c5150cda03cc24849018fce1dea473c213055123863be873086c30bdc1b048df94823f24564471f8e3e1f9c39748dd86ae2a0a46dc351065d236602b8fba8e6f1dbc39b48d39166111a460c66d201d22ce2d685ab0c7d223e1ee81ac911b0824182832e9117096c2df48898a6e1162443c0f901ad221631286330d65220e30886bf0bf5220632886b290ff19fc1b0487d882218fa43dc52501f606c243cc28d059521de1a4840a90eb3ecc3e2485b8a76038242bc40d08620f92427c52f08b91dae3eb876a90971f5c39a48478e821f9c3a748458fd21eaa41fc4c1102f19b424848139f56136a403c4b90d7e1fd629585188eef021c3bb47f38272136a3f2c08b0f9b02c47ed47c781121dde02b80a482ab02240aa808e8ebf19b4334851c8ebb19b433485148eab0c7c31d857a8e4b1f5c392469b8c2617ea338c5bf0be70e443d8440787ea101c19743e985f60be401643e78f7a1d521f2c04708f6108a1d7c17302ea0cba1c8c7bd0f990d7e1a6810a866f03bc247430f85ee0e44187835f008a07bc058802c855b0d3c12342938ce619942f286b683770bdc40b40e18c221172010c18f010e004401081311026038418180d5020a37b2070c81306d2066c0c7808901c20a4c156887f111a409444583e50ee21fd43f983370dd221d4444888f0cca19cc35b85df0bca06ea19bc0e1055a22340988443010e13cc44284d31c190ab614980e1100e204c098819b0886043c1d782ad0a320cda156c6690ebe0eb446d830b0ce10a4e0708807033619bc1f3829310fe043c1d782ad11a50f9e07088070336223408783af11ba0ab63af86f48527204c1b4818f06720fa43bb87790fe21dd43f2875d0cde0384403819b0c860c04149875f0dea0ebc43d888f060e0e4433988770d2e16c415643af831e021c6f68533066f021c0448dcd02d6383a149c0e1100e204c1b481310336063c0438089075e0eb418382830b621a6c34b84d30cea37b46e688d910fa05ac2998e0e81c30cdc409819b0262021c0c78ded0be620fc07083d9064e0c2c14943379026066c0988087031e37b42f9883f060e03841e883af05060c8c193830b0ba2090433887c7106d0386409819b0262021c0c78ded0be620fc18380e1075e0a0c044808b0326185c196830b0ce214ec37d4293833619c437940e1811217cc045819306520a9c043818f1bda204c0cd8131107e0c1c222875f072203842fd85d9055a230445d88ad0bca384a070c19b0262204c043818f1bda17cc41f808b072202240c980fd06520a9c0708307191e322c6e682930c2e0ab2149c8b3108a22b419b829307cd20fe0458011004202241d680d507a203f40c945f3810e063c6f688130262066c04581790be618a4311830b06ce0eb22f9c5f3104f199c338480f81320194388c7110fce1c122f9c087031e37b404380891b9a066c29986fb0dea17cc35f8e13052a203a3cec79d0875204e403818f010e37b42218131010e204c40dc53909e5205e1e8835e9027383409b8e08900f022c0438ddc8ff71f8c38441bb855621e20cdc19b08023fbc22280871076205c0dd881b036a200c413837506f2204c405827f050a07fc2ea86eb106e201c3fd4827900610040dd8443011602247518e5f100e05ac41b8f290daa146240dc82b1076110c27987ff09a60dec7934807880206ec4158fef102e043c3ff81bd2025)) (q (ReplayFast.packedGroup 6 0x105a877c44b21dd46ce0428066a36341748d7c185014946b639087432323464408a51ab898613048be441b806a155420d51a9896a40028d3c051089a0262849c471218a000c84951a58f161e528d1c7a92001221e019841700ca11bc44351a1a0021ea43d68f750efe04540018416a33f14940b4845100a2121c28287bf233b1c6c898519b83fe3f8289cc0fb227146663bb83d511b1465e0c38776a32b0a34126424f8b42096c12751938b42093a862d0c5082d4646005824ea18b1ebc8624f81852a3e028c7c329055146363cd87a8a3170f4409651898f4e1a5a8c3c2751f6946163d0878ca30715240eb5181852a42928bfc4c9098e45f62ab855d0c7d45ee7d5843aa2f311348bbc165205944e60269138a00311c48004f878aaa3e1a8b7c05720ba1fa48b75175807211ec83480d701ba19840838fe0a2e705ec0bf87e922e30cbc8b7c107206545b607984929f0f16747c347a5882e1e942555093896a452c2918f75212545ae32c8566a2d316847db5167896e459622786fea2b7015c8ad915ea0bb029482e8fbaa2c70a8c152832ea2c311d4885515f80ae41b28aec185030e0cba8adc0a51f76041c07f905d87aa41728acc03b00ae3e0a235c46b102d431629190c4a2af05248aac0b10259425e0278449090e425a8a9c447025a1a1c1b05151897213ba245c48b08d9453e0f9802ca29b0c540c6514b82ce12dc08a51498b46093a8a3c05f065d451602484c9098e41fc2145077889641da825c17f2095450e8858446a28312d40b281150e3e06a2853c4b502ca429c08a513f820e415289ec01d041144ee4598f92a27305a42929131226f06a489ac84b0e2d44ce3828f79226311440b48098a25f1ab423e84f4a25b16947c9c08b1f2544ae27a812d22530f443b751278ac2432a892c22d1f21448e1a1810aa0df03ec8374f7d851a073c7be5121806e023a88fc27b0082023288ec4872219446e24391198aea301288bc45102d6027288ac08b016203540f5802c8cc7035433180d6a22705dc3e35111875e1f1a887c3411fc1443622585750855442e2d491098b4e18fa883c0d501ae44163318fe0a2071764223868d095e1372880c10320d943fe217828b0ae217e287ec68d09ad43ee3c587aca1f3121c21650878b46073c84350f7a09218fc2d48446a1eb1e4c3db50f3881a111a878c44b0aea10bc3c490ef8b461e4a85ec44b217943b60238424a1c7114487150eb816611b206fc42f20163e0206cc0df00260362874c5570aba107482484f50b97172c22350e7898e18fa872c3cf0edd432e2d2826f2195438e0b58098a1c3158483450df8bd61f4c3ea87430f163e3c86ec009085d436e02b81b302ea05cc86cc7e900f9435e35385d4a1ab09d47df50d38092158421450d18df61be4342c6790d8d0f4e1e986850d8d433e29f857aa19b029402e832ea197183c2eb4f9588a63e52864c7250875431e117806720c2105a862c4b109b13dde0848f76a14312c485050c3a182105a85ec553217943063c3877aa17f154c20c50bd883215d43bd8787085d42ee28290b98f761e3285bc7870e0942d6019877f210942ce01f80dca1630104136808ca15f1afc28a50ad8d120d8a855c0ed01e200b2854cf790131429e39287170131429604f873b049d428e0e7824ea143148426c509f8cbe159a84ec46f0851426e14690990e26026a84cc5a10f25425e38287870859425637f87c4a11f423c12750938f521362848d05500f9423e3a5879ca11b010c0474f95809a3e52845c6c70de5422609f906aa10f0a54127508588e2105a841c4b5022d1fe623b863e8ed31da43fc45bf8b7e420621c84da9ed704fc7b5507f8ab6158c31f507d8a7e159a080c1010fd141ee3ec85eaa0f312d437f50778aea10ba83ac42f20e717ac838c7d90f1d41b601d906ca0df0134032506d847201f2835c0b1025541661f89058a063040c8185069808e11ec214506785423eea832c4870fcd418e2d086fea05b013404c4fcb81fa04141974f6f854202a25bfc28f16fd3dae05880d694ef0a3404e4a698a3221fe34283d306c11fbe1488f808fdb001c04c47e9846a08f419747e780a210b23f1cf790fc30a347c047df809a1f5e146809a8fa30bdc81647cd81ce3f2a3e0c2571fbd1ef60438a768d73129c53446658cca1ae235bc6650d6d1ed62c18f6e85fb0bb417e42ff85da0bfa1dbc3b71ed51de609f87cc8edf0bdc43f47698ef21da2396c7790e591d2e3b7874a8e7f1dbc39f47298ede1ca238dc76f0e3511863f484608f271fa43c947398fd21ce2056c7c101591cae3e0872a8f4f1fbc3f647678fde1d9a3b6c7bd0ed91e863eb87a6801b1f8c006478b8fc61e2a3cbc7e70f2d1bfe3f386fe8dfb1f9c37e479f8fce1f423cdc7e70f69187e3f0861e8f331f7c30f44618f4211823cbc79f08c110ee3cc843a8f2b1e5c21d47938f2a10ea38ec79b08751bfe3c9843a815b1c74056400d8dfe003237ec6fd001905060a0808e9f0311347c04fff807a1092149c3c305253fb63358ffe866f11ac19b4fe98cd63fa27edc66b1fd93ee60458fda94eb199c53a4f6d8cd63ee2094c08b025104b6045812c825f022c09740ab811202aa1b3c2f706cd0d9617b83648d8f19a4363412b811604aa236c40f08d9024e0438092811b021c046457d8cd615f22bcc66b0af1) (ReplayFast.packedGroup 6 0xb361668e229e2f051404642cd8c3a3ccc78b8e79059a3e54961c6111ec149b6228926c859b00fc95f8f471e2e39e41668ef1029e023a166c71907ce187479985ff07ba18447b08291045e0b32960c28d23c31f5c8f082c8a56f010495b415f82be3f3295fc1591f993c5e8448f171d7142260a28fcc9e2f42247a38f172497010413b8fb4a11342247e88ef10c3a3ccc1ee8fcd02623c5c0208fb504aa492c3a8874f0e424a2e25a83570232002c94552bd8082023a95dc3dd0272413a95bc27701194ace02f82a8a447168c911524b8c3a3ccc2ff9016a0271fec7fb4f179fa24adc78b8459007e147c30e8f331de2023c7da92bb0e1a1c2c1f3884b2026492c95952bb9de200c410652b98a62116295bd2b70c3a018c12185691e2e388c30e8f3304523f447788989257201ac38683e7257625fc1ee81a31e8e05644a652bb8c3a3ccc2ff83db059e095413181e101263d1c1ce897aa57303ec77852b78c3a018c1218f170c3a3ccc11492b588aa261a809c61d1e6617fc12a9013059208a478b52b38262223c0ac8f46a027187479985ff04aa09dc8098f46a563014483b52af8b4641e2956c43f005942267e18f589f7302c484484c71f72198c24080d69f031e4438d8f80a01f003c807512580624492217c44b085d41ce2259073085d4aae2f5874b0fb5286e22a8a1a8f7f14fc2bc40998f7e1c6c04c52a9807e3ed285bd0b700d14a9e46c8e78a54b00dc7da52a3809e3e4485b9076835b05440e5416d8e92094a08cc357026e046204bc165035a1cc439787211ef2027404b8435000e045205ac0b502da04aa950c139111d4a7e1838202a53b051c81d529b846607441015299815e03fc06d52978abe156431f529585de0efc18847e7889a1f9a8e1c5a1238543fe0288f790f0e43fc04d5293840e08140e98309861218fa38ec5a104c20d5c21d871d0e4a1d2408c800b24614a4613e8092a33b4194028919d0f214a3e0278487217610b2946c4b5026a0452828c1390a4612c4828528b9eea3ecc08b824d2497058c8f747e78f0e3de402887e70132120c92545c78882171c27a442f809e10ba944c22900cd4a1e2948458880f105c3d784d6839302940e4805d00be101a942c0b908d94a0e297861708ad4a063d6927f8efe105293ec6a90bb90fde1fb823705d547a625c852b23d149ee0218428802b009c00a80daa4f300cc837527786c204b293ac0eb102d49ce1928315021544f6007913ca4e3009c104526f889a1f9a888c6290c424442936c16b205939569368e550a9e396a936c5530aa239e2067c0cf017e00b2929d07f215301242144b47a4a62d1c2c38b42972f09bc9094b93809a42a40334b8798f6327c0b58c74970b296c7088b8384c238225c0cb81172e2e141b58b9297032e045c3837517052e061b8837f170149ae20081c681cb03a4072802ca4d326242c98a22a4cf32d40268c64a1670bd417d90b2a4cb055c931c6ab09ed49863059212a4bf162c4fc4a5b94b6386c92ec2631c09496e4d0899f093626a292cc67324321a643d387f6a4af0c4c413409f80a2113404f4a5b84ca099c6fe4a5994be296c2da8a58a4ab110430585d495c7162c57147658eca1faa929c5930b123052928c441218f19ac33485f6a03301340334f73808a0352613c0af01a9308e01990c6983f153c2a88cf094d73dcc80c46b994d61ae460f849d0932309a60fcc23094630e235cc4a50d72127c60f51cf808a036406b82f5239d2d065a09251181e164460b52518b1e164c6084b41968a2d1c2c68b40a49f121c707524d8c22115a34dc6bf0d35492e0b185168fdb1fb408a42c787ba0b1a924c47109ad491e028842ea48b0f54154524381e2039c03f4f8b80fe02041098f8aa4833eac26f523f806e461a91ec34d048948ee3d784dca1b311c4201c4170f5e13621fec10300720fc41fe8403220e415405790d8a47305bc052523782de1f1a91ac10724670c0c06a52318b42094a917c04f085948b601683e904320cba915c67b0cfa111a914c3c30d6d489e007801d0415489615281750151488e1478250a4432cdc44e8426a43f1be437b865114e9487629b845ca43719dc1ac5023878e408a90cc6730d6d485e08f8362a42b48545a38b430b062d0290ad2150b22162c6065215982a161460852138b4a1762908c4b9088d483e30785f8a41b15d42cb520b8d7e17f22cbc5970e021e3a904c3d90d8d481e236910a8f7b01043de518ba31641aa902c4b90a2d480e22085d6a403110427851ff80ba1f0a8fec03f02b602328fdc47f0ff147e626291f7828a41aa854d0a90e0947d621d8fab09ad44262ee85d70cf644228f9c177014947c631c85aea3df0a2c05451ed82ca026239fc73f0f9d47ae83b859d234947a635384eea3cf073c0f251e5896a1e4a8f1c1771edd47867bc874ea3bf14ac27951dd8e863e3a8edc77b23b33de48d351d7898a06428eac0332109474e3be8416a3a316942fd519b8cc2466a8dec22d2379473e057832ea39b45bc16880e72065472e3a280c703c941ee83d871ca393002403351c786c21a1c22351c5a1ea14128c8c28f2321470e3038fc6a18b11c486251c18cfe408a8dfc6ff234546f60188551224a46ee7c481e4a373121c28251918b421e74394874b23213e6e7cd81e4a2d3096c8b451b7806646d623890010f5e))) (q (q (ReplayFast.packedGroup 6 0x4de29c2c15d09e14e0e7d487830e924e062d0825f214521d62a785a104b621d4002870ea34311c425a813523414dfe25a81370e3921d68b48875049d4df61e782a8a6cf09649b353638b464d8a9bdc02704054de6099888ea6eb155413283910b424dd47c2537784ce24027c2c25b1f094dd63a4873d23ce0aec851512b896a4dd2808c1b10f56137a1d2d011028a12fc8fe83a522554dd609a84d8a2f745ec8285373a5de1ea48285371897e13d27bbc28f04b63dda9b7c25902660d5c911876326754db61c885c0a6d7059c25b85048ce341443498670a6d306743a8536787ba04cc1ab82cb04a21d3a5ddc3dd06ae2eea9b2c0b1028e3dca8e2c4b10a4647127bbd14910ea3dda973c4c525cd4d8e14785eaa6c30f2c205535f828a4b629aec1390a4641443d5888ea2af12fc8ab535b80ae10ca9acc29d01520f2c173514f8402453a9abc2f505f2082a9aaca2114464d4e2c38a24a35f01748d75351888217629a7c05f20b94d3614e80a88b8f17742e385da82eb118c24040ab853a05d4055534b896a12c46be5349820640ca9a3c2730d6217729a2c5532687073c7cd534184e626ca8a4c1cf22914cfe225922ea67b12dc37f51658962168c8b251b180ae46c299dc4b702ce045a99cc2fb05ee04b299bc54d0ba94cd60c080a4a667185c90e533186ce0f3c7dd532f8c2e1772996c0b1028e011418380dca1cf1324873532b82ee02a2994c57520e54c9e00b802b04054c963308fe0a647188c319856aa19b0ebc866532180be3eea98fc66d01e60cba98ec3ab023e0eca98dc6590ad54c6607f90329f3700d47cd4fb9827e3ee2853c135214d44560229114a28304d48a04f7d84ae3df2947c449251d4676226919ca17b00d485e4119896a04620bcc53302f141962269064a387096c8e15235807248d285fc61d20a532ae01a90be85e700c485f40ad85e602b2124c611049115262a48caaa53300e494c529b80764a6a923c44d248d4c5e32a8826a4cb14e4932521b8782486a966c39f25994c560218422a53f03ac46043378cda0cda8cac61b0bb13fe618382049f0f168c1294f6b81ce06426a1c5311f3d34ee35384f29a5f12fc0a184f29a431ac40804d0f8f8a170267cc4b10a0932ae34385ae86a7090c1a94c6f8072040c7b547e59ff217da006c00d195514b629f875485e314b427842ef808a4a7a006c00d25510bb6021808c801b0bb4637804d1f0e343c655825505e60bbc178826d04ea33e46a180310b42094c00687448ed705243f242ed9f0e343c1768caa871b10c47ff42ed84aa0bbc17882ed247e09c41368d431a4233e491885510e8a1d1c063876b03ce00d46978fc3211a34ec098869307193e1e12a8f870e921c643f04f8785de0bc48ca4f7784ca3e1a080c4bf029a13d202dc05b00fe0404040405b80b601647bb87e901054c4e13e8fb4a623149424384490a094c3e294845ca01714c422e4f9780a211348058f969f0700ec7c152458f8e491446c530d818e1d12985c47121414c2611792a2a60f018c2198458a60b02f401644e389c6111a898c04d22614c0e0318432a603111c43ec40f10f944ce026913320554bfe11791b31f614bf68c7818ca257056c05884bf225647da443c0b1110d40ee0a2903aa5f721140ce84d9087216f297cd0ff0e094bde3c392f5809e41da979c57513ed4bc630a845aa5df12c422486fea5db1ad42fb52eb809e43e2878c04f21e14ba630d845aa15b049c8564f9b9f361062972c22904ae013401892e4813305a4228852309620262973c0b1025d4b960338f7d8e0a3de438387431ef93dee1468f7b0fad46ce8d98784a5c7118c24652e18962459296fc61525bb10c422d52db80ae419a872c54d20d1114e02b87c708a623621cbc39721c94b660588128a1f3112487c52d78a76117296ace8d02d63b9a34cc6750d31193e32486750b6a1a5a180c64f06014b4e04580871bbf40a46ef43b5888a02241da82aaa5a30c1c10552cf8c9a0c02966c33f259719747f052c7810e0a1411c8286a453179433b9228a08f19d41ac475b875a0f3c1b34759879e17ea332c6531661025e09a809687c719cc1dd87590eb61c0c80f87730fe219941f185230d3109467d98f7504a2093421c904690db162c4364b978d5613ca307c60f172d195e32b8345104d4b0e1a286571fc143fe22690fe874b0e9427a52a78c2a4872921c28b05d128663538284936b186435485d893671ac42ec482d881e49d2415c82d105600b2229c3d500fe0204921810704260cba166c6111ec20b346db861d1e66114c1458291254d114e3088f610aea26cc7ae852f08a626d47f48a1888a726cc7ae852f0c223d841668db70aea4b0c77885ff08a639e404488d91fd2112c41985271eb212e4223859b0bd61f543c5910d0906126c28a86d11459114e308845293674b0c77885250c223d841668db70aea4b1c73c88d91fd2286422a89b2a58f11249618ef102d24b1c04e52c38c220b346db92c31eba444c73c845388a63d82964c655166105e636181790a3126ce4d98fe913ed114e229861d1e663e5c028900ba01641da963c7150f16419204cc0990a094b0e24392c7221a4b0a963c2cd1b6e121c22484f90c3a3ccc3c8871b0c223d842ba8f971cf2015c05288d902e63fa42498a0ea58b12c48dc4f95839e3e3a3fac4b90fe9) (ReplayFast.packedGroup 6 0xa2c9c18c89190e45c42ba854f0c020b646214235a5b6236414c857f02e6104c2b482351c090456243816726d612dc09987b70f721c843c5944102292ec63e987d50efa1e2c20c800120ed288622a8c368d5b0984a0441138ec6044a11ac5750aa628820b9c057247e1ab4055817322024d246448c87047a08d4866417380ae1ab40559113247e104c04481d911b21f1c30d8f9f246e0a640b9921d0a3e06dc01c934928ba08f416885a322224f245d7927d2602113c25b83e90d1a028c8fa8c9c975f31f463d832e8d5b48fc209805711b2029414e8c290c362ebc11c945b0d5a2ec25d7c8d905324b6c2bf861b18520a7402b80a5175e095491f90332632472c083945d22de4c7c333857516ba121c6098ca096bb2d7461d8593187930a601c88d9053a0a6402b80a5175e095491f841325b602240ec861b0d5a15fc93e8bb107d251748b786210c5a18bc64e856b0902154c2ba8471185149f6208843f0bb24c6c2eb51cb990e305e01d941c975f48fc20988d90f8e186c145829d175e089411c86ad17625174a2d81cf229200d42a991ca976300e491f92db235e05ec60b927c975f236414c92db0afe0a2c30d923f263251745d7874128b52ebe91f931928ba00e4137941d22b6199c2ba8bb1162a164c5d7545d91b20a7496d8cb1195a45baa2dc8d9053a3224643916ea8ab18b40eb53418a76072a980c5d90bba169c2b5527da76e06340b08319220f039c8834c1787fe513c93e86a9166e4c8c84546ad8f8e236414e9437276e3e7c30d93410d5a039c083818d0292305a356c039206608f4168910728aa13ac06d469f8d3e1ab42e79300971f0d5c5c754599a8a351c1975457890e10aa8b8d31922e133966728ce7065d4d06139815d2681515699292cb0bb9514e4168514a89f09cca2745e98fb217a2a28c0e70319513e30c941e8e831d04655511b8926446a9b8c6ab26e13f9e3158fe6982f015c25f812d26720d84315905c982714bc7cf4b47968e305c609858b168951360898117001610e4129544b882e11bc1785449a3ae04b2a23c44d101d08c611b8231065d511630e921ca8871e2c3a25441800e43e2a1fd22d043a0cbaa1dc317287550f630d921c886b0d5c21a47e78a521f9aa1dc315056110d621a843720190bc625c815305e150e61aa92e6a86f14a47cf527d84e649f282cc44109e90ff6081905907f94d1e228880ea6831ac49a3934126a2169c897856aa07b14a481e5435a0c247521c9c39301b950ce3c28085205550c635885daa85f18bc24045c78d62171a89fc039010244fc041542da83a50ae3e182eaa8530cbca0b82e9284f0f342fd5425850e0b92a0bc29b282d508e8d88319062a45baa10c14720d5117e297845ea83f0ffc175541d85ea0be4101541b81fe4242a0cc163234d505e14f832ea82b18842b25413845a479aa08c43308b5503e2978ef4911b01149d2801d00ba2232894c76b22ae44a494c53e385ea4f8aa06c045060e3fe4177802703a63f5c06e540b839e48c2a04c3572462002c089530da61a479a9d8c6210c5619a49d850d1a1a2487c53a86230d8d501e2ce854f0c021c3a3a0c741229150163009328a80710cc97853b9a7724752a00c555278547d623891f4a7ff114437f52438e921cf42aa9242a0db3eac26e5059a0b241b2407c04d101d4ff633485fca7f708949d553f9838611723f3c4b90fcd490e9c0924323cd3fe61358ff8a7ef187496b53f58f0e41929f9c53b08bd4fc638a878b20c94fbe14f86c10bf94ee69dc877aa487089492153898a6a49329b8c4bf029a13ca9b2c30726c94a660a49370a2a314a48a84463a7121234313846327324a640a88fe0a7db14949c9425186ae0942931c15d24c53ebe2ce86011f5d4ede05793b6815b02b43cc53eb82a613da99ec44926794fa620881d300594f9e10f857ea7cb12fc09753e3867e0cba9f0c5531f354946928875ea47348e40a053df88e248ec8ea53dd81661202911c357244541ee2ce907aa7b717cc2e15239801e48e29ecc0a50036035419f81c4860b0c1406c53d785164e0a9eac5751e754f4e33686690a354f4613386930b854f3e14785a3039e423a9a1c55304ae4d0a9e6d0990f6d4f2e349813709b54f266508c9f075d4f1e1e482a8a78b16842e053c388323f142e053b98f0e4baa970c59d25c14e1e34990108e3f04cc9dc871f270d452e390914a8f2716742258792a39300cc7d4855504ca08a43c28f9b010a47229e0c4b5236d4efe02e818ca51704dc9455241a4821e029dec68706c94eee09993b986ae4cea9dbc0b103194ed63c280851fed405e0e9854a9117168444547a581f61e92384c22f0e12405a0d8c1330361477e25c91de8b7f099c34981390b7d4ece1ee828f04b20b2a8aac14522a94ec635986f2a75f12c498853759f524dd43c148758c0e21d29c7c107271d43d625b90f526d54eb60018f7525194e8630393a0a31f0c948c7424f9f66093a9d5c5551f354ea61e583a108151e9623887a4a74f12d484753a585ea0be410453a385f60bd406d53a1851621d29cfcf55273b0564046539b85ea0be4314863b0aca08229ccc03901fe02bc06b53638aea4d8a119c23b04660cba9cbc47d0c7d4e560a3812ca727121c9b5539181ce0cba9c7c3051ee54e361e883aca7171e1c83b538981fe02bc07b538782ce)) (q (ReplayFast.packedGroup 6 0x17ae30085750b3a112c2f5548b896a14840b590baa9133f5c32f86390901521e9cf82a8a90b4f949eb8232a90718f440b548180a23742a3fd47b059a51f62a88dfea8f7153c2a98e04a8f300e47dc529182b24a421d2c47b074929de3898a76a8ef12fc0a484f0a29313248a45475a1f242e49885175807a02c40a4847b22ea04061c9810090371a9c40d54738a9a49ea87ed27b0baa11bc87e5471807a3ffc211865f28df15042b3546d897214a434fc08723fa056c34f53858a524e12a35c63f08ee11b2a34c4312571519e2e8845aa8cb10c49435463a66a06047c3805f26fa02a2a30c59d0c064ddaa19d1d5274f00cc026943288e711cc9d3545f8d524982a2ec0372625516e297924ca883212c827542f8a521ac625c86b102ba13caa11c1311f991a7e34f84f2a813183422e540782964ada2a3c21b0a8e15f28d3c165234d420684085c087270574058839322ad4f3e12b93cea177114424390bb24dd49de058938f01164f949eb8fbd0076415493b80d101fe0cbc11981d1041200b432f887ca4ef02c47de866326ca12042329276a7cb1884a1753d78c7a18a424053c98ac20e32968c04525a1245664d8521193d03a607380e90149152e2d3854a900f12e48578915100d4e9e2069210a73f3eec1ea80a4a72b142422350a78d4e4982806c04d02ca429c001880e8e9726344bf82bd12f11ca6394874b20194dae02b831f063a0aa47dd534985ee0bec0b7813f02514d0e314863d05ea0bec24080dca67300e424093389f4300e47d0533b84564d0a8adc22d0456319a0a1c14322b54ce608193a2a6370c7c18991cd263609bc12351eb85ee0bd413991eaa63f161c2c9898aa6370be417a856104114c662a69412a6031aa413f4f8f9f1e0a3c423c8470591118e044846287c719341f182fea4fb0a3c93e52db84f20eaa957c07500de00b2955c12102c149f61468cc0a46f0964649520f809209e48e651f58452095c4bb516f86260c8417a82fb22dd27be39d93809387270c4e8837513dd42ce23d90b2a3e3021c206804307d1305e17b82fb27c909b61368c16a3af0c7419082f705f604a48eb9338a3d71aa41d551e784de305a8e6c2f905ea15841054c178472305a8e5c047005946c615085a5241d45ee0b384b7251d42ce0ad90b288c7015c23146d786d61b5c1db4acb95960dd455a5173829a456a8b8c3130642042a4f3c285132d271e4ea89c706d6279a8b7c10b01a9457e13e808ca2b712fc99c515981ae0d0c06e44359eea098421a92aea1eb148c87a514981620d749ca4cf3827233ca886c63523e13ebea038faf00024e2c3e250a384ba428a2f4c5e90f1d30a601f8c28a19312dc864933aa20309846f74517898a060428b50dd8f1a1eec28150db8aa615d4116842ea16f13140c0812aa02b09d49544f8783024b9a69ec0311a793d8605893949e47013c6a3c44b23d534f611692a29a6712c4696d1a525d5349e7d890c125e9165e2ba8601045a1544217c597085d024e138814b01253496027822d216e41da67bd077202a16f2679c69309bd30e62a085ae8fab12c494740ab890e30e2051c0a322b210c4055414f8b3a112c2f587d30faa1d0c3c590dd232502ae055814f01461ef464c4ccda21650c2317c00121f102ae02b80890156028c11c803b22b65074137939a8157118c3a040a3829e4b6c05180ab0c5e34ca055c0ab0c5f028c316862108620e3497485668157028c0a788d919e6199c31686210cd615ac64c923f254a34b416882d50c5d028e0a7805725b6022405580a308c634c2051c74101452e960a2908c814702ac0a792db0072508c0518f5f1de611247128fc3247e30a47ad8f611e9212c42d0917a815702ac0a7808900ae118c678844b0072236414585a3039e325c7e1808f1f6a349c0a28255274e3332231c40d007a0fa2055ccf7015508f6846803900fe032c98a40ab974a028ea11803900ae02ac9a480a30fd208f486d8462974b1d040a78df111b21f1c14c829d02c645bc8b991af1bc22e947104cfd8aea121c5074c3d893e251a5d2c4b7115d2e862d192ab229122be2439311217244323a0c03d0862114a317c5510c022db4621858b188d0b6645781df117108d6075849282e7073c7c3414fa5b6104c0b9814f047208d416c91010c4218ac3178cb11a8e3f0c925826d0d66120469e8d2508e21a4c1308ba085b31ef46564235829e457c083823922b200e40b9841325b623643e387bd05320a742bf939b22024c7c310862d0cce32a42b2854f0c0215d47fc8c43188a325422a82d504c22e920a7c03902e64b6c11a8fc3029e1d0416c8ed51e4633f467d8f1d0b42440411e91b11e424bbc3d490511e2630a6138939c85b31d040b9805725b630f461482d91a8d30f661e8d44985300d411a8741007205cc96d9101044a30a42a78fa90f06444e39e911184be479a614c1cf27c2095412e939e829f053c8904741846a00e40b9841300ae4b6c04487410ad230a4888866b11b24a942a786010aea0b546214c298c620fa42a78c28a22333dc11a510180ae40cc98c810720b933de46c87c7254a0a748e64c3da7ae23623a0c23502e623649528299053a0b443a08cf719ea45c23a0c25505161d02614c575122d08d696d823500ae381c0b98e3105b34f5c7dd4235846a4b6c46c82990afe05cc2098569053a) (ReplayFast.packedGroup 6 0x19ee064865d0d6619f433d844713d3116c00f840d00fa10ca4e4c9db106a191c4e5865d24561aca323c3390c8d1b5e19b8339185218748448b690f7a0acc45d86d713b6191c4e546d78f7a30a445d833706723f0c01f918721122da4159858d1666275c4e486478c8e1b5a19bcfc3185200fc8c3861d1f6a1ef419b82dd13d646944f6858d166627a219bcfc3185200fc8c3861d0f7a0cdc4bf898d0dc2263c2c68b3313110cde30e907d13d646942c989ec81eb0cdc01680f50925469636f845ca0fb1874373845c944f018c08542df85be28e430e8a3520fa26442c68587144e28bc8c5c53f1fd941f630e8a3505be164c51c42df8f7a00fc7da918720fa264416f8a35231628bc59b8581144d462e7f6862514e941f683e8a270b1e187451a507d8ca641f4517861d0b1228d28a9c8a906c202c42648db0a11f02a41458449211d450e1408fb4a28300cc97f50738b4641ca874c7290f9d41ce3029072a10f444439f8f84a01310348d591429fbf05640474f958e521eca0d4c1352282059400181a90e6a41ba7c0c4c523ee45540c19407238d3dee23b847f22113d560b187c69ea708b49a24f4d8b4a43ca7a3c047081a10c41c684230cbe46ac23b914297bf17ec2fb821f0af92eb609a8ff29753011c8be8424974749cca284afd88623dfa179d0190e0e1df417948cb87224f12151c2a32095193e1b883e12012193a3b2c6750d2e0d663b2835891770d0496548ad8bea3db2452c2f506820cba342c3d70d090e161c2837917b922567ef8dfa856b22b415a8895056e229215ac2c1056a232a456c8bb11220aec456437d86fa2e8c57c850117590df61be8af709f62bf21bec4fd09fe2ea21b6c36d07020df45ef4f2b80b6097c6fe4f11862e0ca40854ee9845e08ac6ca4eb180924c6a0dac1b527510fde13583f69ce3095c7ca4e1b8162462a3a0c049239919561ff91ea88d7118c3a041758caa05d2077c0ef08d536c604591529a3f10348744d1da74a4a4a056c5a3234a4bd202dc0ad1b62016c795822f1a3e01ac382878725ea3d5468e8f809a3f386c0568db101f63d4a68ec0ad1b624bac3c8808500b6410c7954d1b848625da056cd1f015a3d1c68d87411ce2386c0289121007a10c4211949909d63d3468e87ef090e02647a94d1d815a3d1c579c52f293115ce21884b38c22116a242c2a715e502b670d80ad1dd23f0c7a684851b62448409885731ce212cc68cc165091115ce89081311dd21f1c0b184890967422475844898a4e11c425a900108064eb43d444859f863d340568ee921123f3475881312781079e058918b24ed02b67e88e1a80b7016c7a38d1d1a323dec6d880a31ce2014470d91210f7a4a940988f1104aa00d40e78fc31e9a11c420b87830ef61e0439e87490f0e1bf47d5908721f2491c9378f550fde12242428615201611742a98ee90a3e15cc0f3900109be193425a84b30159446e21992869ef7013c031805b1e8e386c3de8f11086642f49788f5480b7016c7748f7b1b6203ec0278e1b0f7a3c4411680311a4a01a47aa87050f0e4bac7c0d0250fdd34960188d249ef74b7c7aa838d08621efc979405b9f0239c402d8db11ef61fbc298932b23c611741458f550bfe168c9944f7b9ef64bac7a687890a4212c494781631ede43bc7aa4f819f02216c7aa4f8180b636c47c092f480b7347c68d803d08620e3496f946900b63d543f783250646433c88d50fd817a080a7c7c0510d7e037e2fd85f7051615c406f4f7b9f86386a7a9cfd11dd13d46053922521993d2e29787ee9e8b3a8c0518e369e5311dc4594f0f800200147bd4ee780624a22737c0312376406270cd067014e47fa6d7c27b0bad345e3038f848fdf38640438f2929363d2c8fa82550fde3d4404886171e1e08ac0e7845b08ba147c68a8f530b4a4cec7a2843121e636bc257912500621c1c4228739263243f268ac6051f1d1fbea528f451c323b9c218931508de345c68a87411cde0e342a6908d02623ca430391f504aa526c7a5845b08b2184428f8f5325f61c4c3f74ee79e5236bca528f450c0e386415994a724f64c2444e85a120e63d4c308885b1466288c773858301f628ac4a482171fa941ce2ba828f20e54c26794822f0c0e47d412a898d0c223d4c8eed30925ea00148ee8788a94f3ca46d7822f23ea0acc820898d0c223d4c3df8575131552962a78f290c0e526c7a591f504aa3864a528daf224204c423884150f061e041c88fab294e16f428f843909b1529e8fa82551f5e03847a954a5a3863ca28face191e520acc9528fd31b5e090c8fa8f0ea9471f94153524d8a764932a50c431228f14ec22c4f299e5240568a38f51202a38628a3d1471e1e1ef470c5147a7ee3b9c12f91471e8a4eac2188daf045a1544a4fc031009e03ec7c4c0691f12504a9d5c61d08b5451e8a38daf014639bc9c1c0350aaa097c2d081cf1f524eac38792438ef61e1c2c49246a28f00d430e825f27ee3b9c68b8d1527063ea414587832486527c20283f31cde02a47dd80f1228d527ea4d94331e95527629d8f9ea9373f0c70c5499886211622f8c5f11ed91f460a484bf22ae02c48c585350fa1525e7c092b0a21f07ac8875495862a0a9a1d7c2f506820ebaa49c2c512ed52464d389ab0b6a268aa47c3a9076619fc1b341c5820605440e2548d8d6a140a838d2b120e2)))) (q (q (q (ReplayFast.packedGroup 6 0x3b5e4ae8955099e254a4aec95d1412134450e4ebf83a23f62751d14f2649397e06693048b8f08542e34e098cea0f0490c87f704b646223a6c7670e99367e9858747a1f643e2244ce0909121d1a680c49d24dd1d8e0819478891338242448fc31e4d122670487631a0210c479284891cbe448484481311a323a8a680c4891cbe367c07d844d201a3a8c8448e088ec71d8c74f87ee8ec7122472f852382d2148c39dc4b12175122670484890fde34043b18f2508d61cec6cf476389121fbc8448fcd1d4604c48494489831e3b5c7928f1902623afc75184b5236e1d8c2444ebf9d7e4cd278ccfcd1c113afe00f8ebe9daf063c680840d08d6367c75f8ea3096a40948788f2c9d7f4cd40c08f87098a017c054937d079e0d842d684469d3f14bc22c4e9d88fe494a741c553045a3e6a04cc04d01311cee2588523251e38240b3873a9a6705a49a34c298c2e016a4e6c44d24de3e3c2418441215d1d8e7aa8d9e8e8f3f4476b473ba1123a8a391c5a5014e0a848d88fdb0bf61c6636685d481bf014422680de8b8f084401645b385660c64194840b047e1d2a22bc15d0b8d05b62d0816c886f183422b42df81123e8a16acec91dbe447c6f64173814a01742494117822e3c0c1178d96822f08ac1168da2822b04540b982fd05be045c3498fd1007e461c6148fc321123ed412a808f026210dc3de861d109e16841ab82d51e32112486442d586ae1c8c0e78e7d2462059422680510e8a1d2416a877f0e323d948bb92f11b7610c47d48f56822b05cc17e82df022e1a4c7e8803f230e30a47e190891f6a09540478131086e1ef4051861d08ba147c42785b3022a3c622d9c3570e46073c6dd9035246200c402787450ff616ca391c3572776073c3b1923082e70bf416f81170d263f4401f918718523f0c8448fb504aa023c09884370f7a3a7430e884f1d7a05cc71d80a31af603ec0518d7b00623af4975804f0f2202142d9c22d00d105ce22d91391af610c475a906521823ea208bcfd1007e461c6148fc321123ed412a808f02620b7c17e8437022e3afc30e845d109e147c76184b102e638f42d990ba82e712c43de8e9f014635fc07d928f1a4a058c7b78ec6822f00fc8c38fc32112023c09882df05fa3f446148fb504aa10dc3a389cd022e3d8c12a81cf0e4639fc1ab80a31b7a40947b381730e8a1e2c97a472382ca113402882d5204a3d9a04fc09f0e76093216ac5a32301045e0e7835704aa021c25a82d5022e1c9c39187490f1605cc12682530c3a0a2c2cd8e831a66491c2b885f9109e3da2741c45d01520cdc7dd80f10a1606348178f6885ab0d5c12a816302ca34cc05480a51ede0a2c16a804b049a1d143c5884f20ee3da2699ca291d0527363de8a291e3d1d1e17e803f230e3f0c844808f02620b7c7e88c291f6a095421b872582ce4eec25b87210f6e4c4208ac449022916ce76181691c7910de3de85b31da63a544e68ef70c3a213c77d861d096a073c22e851f0e4a420c39387210e921edc129843723711c960b1816b1c9a028c0548d8f05160934a2192ea8b671ef43498ecf1d22187442785a1039e0d5c77a8253096e1d143a3878b0e4a045c0b58e4901464bac6c542fd807e023c0988fb504aa42247e18c29230e1ef47e8805b0b663b2c7728e8d0b42073c25a861d109e405417e8ee508b6117428f8d331dc63a6e01a90d89a6710c49478d8685fb058c84782fc8e1f3f3c98a45b38b6600fc8c38c2900b63ed412a90891f861ef4159870f1d5e3a6c2d0861d109e405459a8449090e35dc8e281691e891c3e2d9803f230e30a402d808f02623ed412a8fc30f7a34cc8108f431e1a00d42d08f0b0e1e1fbc2ff884e9a6716cc01f8c291f86461c02d8d33230e016c7da825520da2cd46d680a325be39b47a7829520e13c2e29284b71e1541b60478131204312d4293861d109e3c2c80a4feb97564efa785c16708924e4ca3a87b7000e452a699c7bd1e1a168430e884f1fd640522d9c03f230e30a402d82df011e04c48448fc30f7a15342d9854f0aa23c2c7868e9b071a49ec25a846f1a66149c30a884f09b2405499e87a89fd7112424390f49fcb10342194d3380b615447868e9b1e263654621c4b51e452dbe23f927a8a87150c0eb4b6d8c7218cc2654b6b908a06748404b35845a527a518c031282528a630e884e93b341b43e549d786ae3a3a4e6c05b06ae3a524e4c4712502137a409cfa90dae1e0421c88128daf00d4a00467d8b4219ee2248d328cbb18e431284808c8f16242c08b34876f16245b743379fca3eea180c301066e2db42c18b70866f16442c58c428603164c2c3858d16d50bf696a8e4485bf422401f8fb51f8630a48c387bd0566021c16f8b690c3a0cdc32383010d660bf441a922a85fb0acc18086b304aa0bf416883b686031964328865d13ba28941988300876f18cc33c867b16663fb433e858113b226e41db8a308cfb275c4db8a29076f0edc81092288cf722ec33e42fd87b6187415982e905fa197435991a5107248aa32ec6510cba273217ec33105fa1acc32c865113ba2894180c3b706d63fac18042fd86620a2c33d83b706d61dd402d900506020bf40e791930b423ecc687467b903248aa323c3371f8630a401f91870c3a42245b4808f0566021c36b89c90cf6191c2c9897c8cf72da44e4867b0b2625ea33ec8152455) (ReplayFast.packedGroup 6 0xf3447c83f503861bbc373850d0262006489092728a1b04c46ef90590bf6143486b919b0bb10fd60988019079623e41e68011053203441fa92d9121a377c27b92010d4e1b942fd850d850a1434496826112ea37a44888ddc92eb09840998ded122237e2496c48904b63874488c60316fd1436286805a89a3244426884d31855244661284d518810c360e9863e84470c3405e80cd05ea397c9f4843d087e20b4111490d82620fd41a1912102152426146936690d704c4435895c8db3122409b8ddc87eb0fd400c4501894228e227dc4a112e10df6280837d12ea13ec4b444fda0721fba1bec4fd09fe285200cc3430022102c9f18103053206e40de92d903860f34068801906fa1b647e18c9486fb18847f093d30cce19b44848cd118be332c12c837d03ea08bc5374909a7a604dc48486d90cda3f0c27b86a719523244142826706f924266508fc31a6d00669e986670cda006247cc3cd00220a6406883430792186420593e3038606e40de866d0cce4f4c96c82a911f2006436ccfd10db123e627b92010dca17da45bc0a5054d21ce1e5818c90d30f2410e93e2803321a4542801906ae33420f7c1b903dd21a655c8ac509422af23ffc61d08b9081e0e882068db30cac1938c9d175e04dc64a4501943e2834280896a878f199c33486f08023195c00842e185c20f0c54a8587152d0f0e2c98ae285c32a64574858915c90b6e2ec9351240d07be1e583c68033146c54287ee8023006400881f30ffe07bc43480c910e603443ff86e509ee1b6420483f305c200648588343017a0b6c0f782990216028c03888b71fba377c0c493e30cda4f4c5428ca085c321cc06482db0ffe0b840f780d111f21ad448486e50785242600c80110a7e24247c18343121923e647c87fe921b10240854909844215f247cc6d913f522ae549858b159921ce37787fe844711b4345863e802300643ff82e1044607bc00880d105ea03340648207216207443778a1710e6128456a487388121f0c37284f715b10f3633483cd27c51ffe16d801903de0b9400881ff24d2088a1dbc0710152018216dc22303de0b6c30c83b70b261d862c58a2a876f4c7c4c6422383de088c16d8619076e0c0230cc3c90cd6087c9f143b784460b6c0f7834305ea0edc4c78a3307e3162451643b78cd6505c7b642238532277411183b713510f1e45b8188876f092c4de42e38386042a111c1ef002200641a182f503fe0b84417891b060219ac3f4857d0afe16aca1441ef803208e4891801903f60b8c008834305ea0fc47b8935480230064068834305ea153400882e3047207bc1f88f710c3242a421941ef8022006411c912280230edc008854d0032088c0f782d305c20c0433583c71cbe1fa403893e300c20f2c05443c78a9a22ac1e34223803201142a68019076e088c22a820703a20c04335942c844700642a6820703a2088a286cde7026637da111c2230a9a006414c80d105ea1f0c335830101921b9485884f715b2143447c8c94844700641f8854d01a242a49fc82e104450ede4fc85911301088e0668103040e07449f1866b08664852008c54d0032004401180c910e6081c17080c9088603449fc92d309e21b9c27a401981a20d0c17a93251fc24b0c96680c90c420edc00c8023088620bc27a87610ffe21cc18092d305b60fc41118fca8fff034496683b70192110c27a82e327f24b4c3ff476181a24b341db80c9088613d41a19325105e11147f086250c4e4b0c17a876105c60b5c7b894270ea91d8606480d110e64b4c0e187610b22244447d8495102e2422439c8710b22217a1dbc3431fc2188417a83b70f851ed630c8c11181a161c60746198f6a27da286caa70b062a8a1dbc0cd01920d0c99292c3017a0bd40688299259a3f843108625076e171c3f4830105c202341918873121a186449685830b221432496cbb3154e0dec5c846198c32016c2a88dfc921b23e430c8f2a91f323e41bc83891522164456248f991f20ddc54d859115d523e65fb8585165d21ce204830105c21bbc30c84f70216028c45b88731e56268a45bd449025121ce8148ae1157e0de455047e9843621ca1dbc323076e0b8c7b887e9081a10cc47687b511dd0ede015801f076e088c16d8300876f087c2bc8615087e17541db48ab8b22163445343c79156249c2c7891a876f3f34a12429986860f1c14c8f191fc10c061808b73188e0edc62248738442397a409c13904d21a4c4094299878e0d0c17a80c9150e0d84315829920aa2b22435c4d509a627fa286ca95162a0e245ba43c390d627dc2c58ad1179630746018c0b1736306c26983c30bce192c286486b931e262c58d8b3f15262d245a58b0f16760f0c2f384d10c8614361c4925885330a641a183c706c23f9c545840b05ea18ac11886870c6621fc75f82230a1a21a617086130f7e415a286c5fb0af10a661a183c706c23f9c545840b0d0e21fc3b780c9150e42b475f8fef01a20b4c10e82db0532397c0c885d928a61bb4286886910d623fc4868497125921ae41c886b116e23e41c485b900b521ae24b882890d321ac434849710e52b666428c9d02723252545c1b9037a2a1e1e38a8720d622a2543c43d22a52a165428a8715b2140456f4a8789fe13f456d4a85950e2a1427d8a8a9e5b017c0524f27817a03340688e5f105620944168f25892a20a278cc62306c1)) (q (ReplayFast.packedGroup 6 0xffc1a182250216162c1e184d5180201c461643c3844a1b6c377801107de0ffc0e18358877f1bbc008865707360e741c78343084e0efc55283c304962aaa1e1c011073a1bbc1a18657077e2ba430c83c3152e0bb456743bf868600441ce839b0cae0efc5538593151a0bb454f43bf877e0d0c0088369073e0e3c1ce865701a21bbc213844309f62a6c1768ad2888719d42dc86970c8a190c56b43bf868600441c7839d0736195c3778427077e0894221859304962ab430c82e089f7089436d86ef00220fbc1ff81c30cae0e741cf835915d5110e2c98aa6877f1fac80f82f5068600441cf838f073a0e6c32b83ef0dde1b6c2138443077e2aa454683c124323dc42f18aa288872a6c5768f71078219dc35b85e315cd0efe3f5901f068600441c7839d0cae1bbc36d842708862a741df83c1243218642f18a9488870d0c008839d05da2542213cac3158a164c54882ed156d0efe1258a8e86fb4f8c11083be86ef092c5ed435980220e7c1a185930b163064625810b00e301c41df42ed80f60b8a16dc2db00220ffc0e1839b073a0d0c085830705da134409e42ed80220c1c37783ef0386034400c866107360e741cf834320b2042c4d982ed0c5a159a176c011073e0e741bb8307017a033400c8661068607542b342db802202f406686db0dde034432b839b071e0e7c1b4834310160df440689a9133a085c24b866d133d07be41681ee856b4a44176856c842f0f24434922c83df103420882db0ad900660688018821f096c7144021851a025a00cc0cd00220e6c1ce808d06b20ad4213830700420e7c00c810f03de070c10841ef9bee37c42aa8dea821f00840088307056a0334213839b073a023400c810f06b20e7c1a182f5032a08441f786ed0dde4f8c085913f042e1ed2087cca91912155464c401980220e7c1ce83590032070c066839b011a0ad42138307017a0e3c1a1810b088607bc96c84fb1be2376c2388ad51606043c5f744fb940211c46f08dd1026a05945444359856a27d415a80cd084e0044183835900420e6c1ce808d1c52387c2aa8e0089a7096c44a44d1806e0232221c0a300ae3e2c7dd42b58cae0ad21fad47b28fa388a1e6c66b060100662688018856b0d64010801107360e741cf834308020ffc08580cd060e01ec03882b5079a0ed404682111c52099470043cd87360e740468307112a0ed64d089a90942267215ac01107de0ffc36d86ef077e0c020cdc19b076a0ad21dfc011061602f4066839b071e0e7c17a866b0c324f8c10d83b7077e1a2c43e87e9056a066a1dfc44525590ede221843d00590df61be8995077a265a1bec995134e26ac4d489ad0bca190c92c43598a6a0d620eac41105ea4f8c82a81d500590dde22184f486b300441ce839f01a213da178c30703ae397a14cc0110802448a111c32b269d08566a8822d1bf508464358ed683e70f043b2413d9c1a095c700402180220e7c1cd932e80332b8456a84cf15b90046008834300320c8c20581c3004203441088215019a02f432b813d005a20ac41b84a1104504f60128f2680430d0c00880190646102c0de81b903860a6406881f300424b2c36780cd017a4b6409e848905e2088c75481371e6e3f0c70742f1a5b23f3417886d91c1904f6191840b037206f40e886e50dc21b3c0e1813d04460d6403ac0750a350d661ac92d9046a1fbc1bb8fd109fa286492d422389f208d41be4201906a204415d8808827b0c8c195821d076a20ac9168825094220e2010c1f30686004400c8323081606f40dc81c30532034427b813d25861b5437592d904020084111886b076d088e0e88323065608741da8222876f0d641bd8eaf021e258c4af82bb12dd0d664be89db057626ba010c34300220064191840b03a206f40e180d109ee0cac14c848900420dec1118869044217f443589e113b626bc2f28f3a84030d0c00880190646102c14c81b9037a070c06884f703e6277c100895d06b1080600c813d25860744375820113210d661db810f12e5080605e80cd00320cac41e883b146a00b415d8869137d04f6100813d053227741a1801100320c8c20581c3053212844ea413d84020d0c00880190646102c0e181f303720efc26a864b06f60d643f8872d032a04f408784fb12d50efe1a1801100320c8c20581c3143a140410043b7a5b23a9a100c0d114120d0c00880190646102c0de81c301a213dc4ff81f30686004400c8323081606f40dc829901a2134c1008b0517e6043c1bd92d91d5d08060f984d30686004400c8323081606e414c80d10c8608042c583b706f6122411781031b590ede06888d711aa1fa45f8435986f61a62100caef16520efc087837b0cea0d6434c41f38cae004400c83430646102c0de81c301a224444aa4075902e130428c40198cae032405e83f5002200641a182411faa01d4037807b03d62194433802c803303241fa890d019224b41fa801907960c9c47c83cd053208047ed885f076e0d0c99281f301a2088a42fc87110da217a100c3430cc24c94100919b125a03241fa80d1084622ac7f89261219d24b61fa80c906864b2c3728953125a256a4a9c1fb1fb60b82488c91112a5255e244825b00b51916322864b15d524b64ac858d12ad2446250895a915722ac568490d92ae256c2c8894c8a1b016c12c8e1087eb00641e5829902624b641a180d10022) (ReplayFast.packedGroup 6 0xc02101cc8d254a456c7df8d03039e0c4c0ec831f0482055431d8629063a0bdc20985530ad62cac7cd85d7049616941548b1e82ab081430b82f90c3a055412a831f0626096c646820319d90be630e815504aa0c7c1898cf5194a080e10192a5048d081630b861d02aa081412b8d0a840b097c0aa42038c7618a417c82f504060814024856482ab18740aa42ed8f7a33d20aac61702a90ad615480a8815b112c25a80ac82ab18441768155063a0c7c154863b0af632b4147839e842f15448434155842e0224308863b0c6e0c7c18e832126d60aa42d78fbb01520cdc007808f02420cc41ce815505690e7610b831d0c220c7c15480a91f76003c0478121026212bc0b182ed0c6e18f426581770a220efc1da8c71073a31721dfcce9073a33121dac217063a184418f82a91f76003c04780a906263ed40da863b0af60bb4123822f12f225fc4c5899307ba179c95f8d22873b112c8c84331842e0c74308831f05523eec007808f015218dc31d85af01120cdc0908131095e058c176936b18da3514669828f0b4646b43c492f485db085c308831f063a0e743088c8d0bfe319c17683b501220cc21dacc670c22085c64683b519da342c2cb8d10876b342c68880890c7618dc18f831d0082492c15485af011e33fc0548337026212bc090844b0e3a33221cec2a911b10cc6676915b1a220cc42174377a5ee1f12176c2910c2e342a15ac4b903190a462a6831f062615442a78ced1a060e3412382b4842f18441bb8611042e185c65b8d1120e2342a10bc31f063a18441898321042e0a4430b9458852318441ce927d063e0c74157839e842f1844176839d042e49f418f831d055e0a441cfc57513710a462d8831f063a0abc1488cad006e44849cd843108460a4e0658082852316c431d86290ace33ec1158551163d085e176831f063a18441578217045e0ddc4bc4217842e185c63642178c2217fc10b8c7518aa08bc02682911959085e30885b105da0c7c18e82af0c7618a41908293042e159403091f0852718442ff8293073e0ed42a88cfb24ce0a421dac6110b6218a431d8567052649f458f439f9982316c2cb8cb4873b1844318438f82b244821bec28313290bb63088313063e091c120803b063a0abc31482f905f60bb422a807300f6209c1bb882b137a129c49d43318aea3442176c2ed063e184418e82af06620dde93e8d11052a32da198c313063e0904308863106622dec5e58bc903f20dda198c36903b20bd437586dd0da21ba45db8bbf179e2f345e2833107c50bb630b82ec86ef160c5e34359918e23241f442ed8c220c4c18f8247048200ec18e82af0c7618a431e832105f60bb422a843100e61594413881726ae4b1c0fb835924fa2334462849b11850bb6308863106260c7c120831d055e0bb40fc83771a2232dc2ba829516f90dde0fc861124fa2652176c5ff0c220894189831f048e0e3417683599a22340c7d78d0a85db0e341bb82ed1f5e0d621bbc38d063e0c74189832128b234c42a789f485db0bb465c435985da32fa178c2f505f63e82176c0510523113414891e0834b3e140d287d685b715444c442b783f21c3c04142b580924e9214cc98f1316160c4c44293845e08ac632421780824e92108c28d177507be4e7836b13bd075614689ef0fc10446088923080331574804401185320044183801883871d84519413d84b6382a00cc0d10032004493181c307fe195c1cd839d073e084409e83b4838700441cd839d09a1066e2e2946e819b0c8c1204071898a3d82037c4310ad1006600c82db077e01bc26a80710db600441ff81c301a2195c1cd838f06d203342dc819b03de0754594859317e5075610b8643186a075490d8c2f0ece18643fb829317a5085e3b283c1186a164c5ac41ef826a37b49488ede83370b0415b8b5516b22ca458e86430c3238242f18b50819b2c442c98b9e8033070c1a1810b068600441f782f51ee20b6c1df806f09aa03445018011073a0e6c00c80bd019a0d0c17681fb07de0bd416d83bf00de135403886db0dde070c06886570cc20e3c1cf836903364f8c0f785c70b0e23ea0cdc4d109aa066c5058be903ab0f042f1921b0ed248620cdc135190901be00883ef07fe034400c839f0686066c47e88ff03aa2d5c0fd80cd017a171c9f1823f0c5a01bc17841d580220e7c068819b0cae30cc2c98070833701c40088657071e0e7c0cd8bf903aa164c59741d580220e7c1c7819b06860bb45f6419b8db600441f78657073e066c62881d527c619b424b8c3e83ab0cac008839f125e24c41cd8bb50686033405e821706ed066e03883bf05b61b6c377801107de0ffc0e1801907360e741b483c10cee0d6435b87f70ece486c09a837d03aa4f8c0cd8213019a17f40468df883ab19843168c85060e0ad20cdc011073e0e6c37786db07de0ffc0cd81c306860cac0858011060e02f406686db0dde0fbc0e180d1003219841cd839d073e0d0c17a81d503de0ad410b85fd1bf10df636d86ef00220fbc1ff834305ea19ac7b8837c86b3195c008839f0bca178c1e1822506b22f6430c8c4c878700441cf8343145e0bd430c8f71164101c61df82db0dde034432b8011073e01c462784d5186101c61df82db0dde0044068839f068601c41e184d516a60bb460043c38dde2de41768c1880e300440e180d10dde0efc16d86db07de))) (q (q (ReplayFast.packedGroup 6 0x9844ab4837807a108a203c471080d208e10983c2901709e46664741a0d2140483f44f5897a48ac27a430d8d421abc869856108ee0c343a047f7860e09e41d945398a722e5a3f5c7bf18091fa62bf8fe904423eea2f4c5750bd24bd23eed06120851f5e18c831503211ed618a8319036e047c0c6476987562e042444101808e11ec0804767a3563d323b2c5a104be16f23b0c119056d1d0613c92d08e770c8c18a82468e5b09d4046472389624ffa38ec5a127fd1b86262812a8db308c417446d7829212fc3b58e1b03211ade535926c8d3319dc12c805a8cef09546fb82571da601049ce4501816601140ae830708ea0372247c4c1088d0ade15b848f1d16096c12c8ddb0a023a52322c61120a518f69cf818c8af71834a0842b78af6376c15b8e8f091e3a2c048933b1d1115ee2bd8e948c1301348a0457b856e3a3c2478e8b238621d46b8828b051a236471944e9851a21d215bcddb091e3a2c15b84311ae2013c2748e331f2e3a5c3048e950c1a169487f87051f4a15ea304c48f1d161134027822f0c0e4b02274c48f1d160adc2188d7109d241cc74b44e98086023c15b84311ae2021c05384e91d2a18342d290f3281212bc272851f109e3a4c5b6844925d6121c2be878d0bee1eeca4644e98086023c09882b7086235c4043848f1d16331c66286070c1249ec23784e91d2218c48128e928c634bac87d90a08c13010c7da848f1d160adc2188d71045e4104308845d0a3e213c8298e931d2212c4947848702c605cc5af42b780863f0498a854d08de18c42ff82b71ae2013c04784591f6a04c428f84eb0ba23a4474a92fb0f1241dc31e42b78c6217fc0218cc7198a114c71982b71d12182431ec6111d2d1826226848f0c123a2a15bcfc1056e4a92318c48f1d1618c411792dd1ae118c696e8fc1091e3a2c31886070c0a3a547bf8e968c632e648208b448c3318342fd46098aea0a3c5d0414f8aea0a3c0a745e7896242841c184d68b8b1a4c8ea8471248115ee0488e888a8b211c73845318b42098448044e989d613a4276847885e708b41794501a5223a3227ec59d0c0233da27dc18d07b217f42fd84d58a8a15f2268c5611ef6434a247c1151bb5110e30d87231f3d10be1a687cc884f3eec02e82e526b208c21f1c94d12b20b144a743c387aa4e421ccc39923810d66237947284db035c06d830702c1081621c8521249106fe0df845c8327168c225879c82db0cc40398155282101e613081cf0aaa16847d486d71f3a1e0c1ba816c80e7064c2ef86310c7618a4198826d0ad6055403983370f6901ce102831d0326177c18f820301460ac4318807300f20f0c63a82950aea0d62102c1930bbe18c431d8629066209b42b58155062608120c9c26d02aa064c2d883310c7618a418f83130ada307c413857d26a9064e1988193040634ac91f8c96832705540c98203261e18f4198862909020f8c31d831f0afa09b42b5811502aa4c3c6568c9b190e329423885531f3e169447b882f272a17da1f1c26d066218ec31485b10ada307c1e18155063e0c4c413857d190e32ac18080350f06089488943c3822a080a176c6931391064e101819301460cc413683c31a6233046a0906505da33ea1e1c203066218a431e92a7267109b6198820323ce08e401d939a83270c84101831d0662055431d8629063e0c4c0c98cdd190209b491f92a50ada335467282550afa209c18081cf27f50bb63c4877d1955064e1018193022a327a0c9c3c302d218f4190848f0406028c18e8191066218ec3148193192e09b491f84870ada34ac60f8b0683270f0c190820301460c740c8820302d218f4190848f05da48fc85f819285db0cc4101863b0c5215941f18ca505da154c2438b0687c7121c2a78b068787080c051811518e90f061e0816902ce32ec60b8cb2878332f469a8165182e333a1dfc6bf11010e7625894748663050c10142f9945a30f45074291a1de1e220a1d0bf022a050c0aa845d0a3e0cc42188c55009e0c8431e88170c520c4c413863b063e15f464d8291193e12c487c8487251e1e3c0b187d901520a2c1508cad0aea17ac5ae8ca5048a0b443a04143822a0cc417c8321062610c4206831f063a31d4030814319360fa40458baf29160a4464f42f988620c7c18980490842091417c429182aa213a0c9cc9b193e245439d4143822a31d419883210c7a205c2188c550c760c7c2be81550c6e0c749878c9f20ca121c3c8871b226232049538143195a1b1c0c98b8716162c342f18b08840718a418988270c76080c676831f0afa0e740aa8c8d0122342c2b2829126a90ed62c38834873f15d42438b5c873b080c676839d1d62342c63380490b420c4c18f8247274a055422d845d083a0e7c90e85311a0a19ec684439f85ea0bec8b880da873b10c4198c15508b5080e101815525ba07640aa863b0c520c7c18982410afa15ac1024203863e0764189823f040618ec314863d0642456c19885670ad6174c1ce841d104e205c5378c6706260c8429d852f19ae042c68480fb090e291a1cec6290c76159c2d8831f062608fc0aa82f705ea0cdc5a386310bbe2c8c5938b451692193433a83750c121a5c3d387dc866f18a492b4331863e0764189823f05f3055431d8629063e0c4c413824b8afa0c02101c63b063e15f4314831303b20c7c120863b0406159c0aa8205904e) (ReplayFast.packedGroup 6 0xc2470841b5a5ae076c19f894d08160c9400881dc81c70784404883d03b607841dc833f129a10fc21e8017003e20d410082c107922034436839b233617541368831057a016c324881906f619d440088ef01a606d40de81c1104a201403e87fd09de133c19d8dbd0d2a34e411380e30fe10af600b88a902820a12151c809106a164c41c41db906a0a8c0ed8838854707842c9880883bb078400b89e883b707840ed81dd03bf194c00b801f067107767f2845a83b7076c0f0802b002e082421f85d5129a077415e8f0683bb07840ef41db83c200ac00b8209087e17540ed8369129a0ee41a586d50dda0774142808f036a0a8c0efc809102a077c41842a3887e175415182bd84da20f2151c43d0a32007c015801700523c7c420882b09fe20120eec1e10056005c104843f0baa25347da81dd0545076e0f0894d087e0af42ec93271156077422e81db1e0e1bb41dc42bd907a10fc1bc84350baa117433381e1129a104420786d30dda0ee40b6848905fe0af431f8641004a15e443183331142256445143338666191c47143338ce60cd41dd887d0ee21dcc80f87a724321a5c2f185b5122d009621f8017004a007c01488690a8e17da15ec94d087e10f400b82bd0d150bfe45388d112562394199864d0ce60eec1f087750ee640143d382ff0d2e077c2d8856d12310ee64048835058a20721bcc1e10056005c1048653003e116c7f28339966201f2184c8350b72203215ec395011e0a0a151c80d00b64974708420b8cce19a437941e18b6e103422d8433081e16dc22e852f091a0af4109845b0672253403d820b04820d3c0f088390b0e241424f885283c3249c0f0890684db20c42da8834841716dc22d807b07720af4109833920a6117429d894d087e10442068017003e00a429690c70fca17dc35d88b70da60a8c92583790bb2082c0fd8fd7263a09b2105c4110056005c207820b26ae0c22296d24505550a8e2db83b9057a084c19c86f305460de60fc852d0ac90a8e15e8213003e25341eb88b7054e239c43f86690b6e116c03d883d20a6117429d843f087a005c0148fb50bb20a8c09683791bbe21ba151c23b081a005c0b0817b054652149d14379887a00a41bc812d00b6377c2dc88608acb24844938583123114b649185810b0e246a1dcc5b708ba0af41098339129a10fc1e486db0bee0aa219cc4110af90af62db843f057a17ec19c88351066160441885650b0e20e215ec2bd0db61b542dd433988221d5215ec83d0b6e207442482bd0da6117215ec811106a0af41dc843f082220e419c8fed0bf10ce619c83d31032193c418852d0b0e20ca424c84f0b6f089420786170b6e1154297848d0dd220e43748411081a2264475849711d23f5c47646d186320ca412345b78b6e212436889129093214444e8859109a22f4424485990b222f424e88f490b3240c25188f290a3214445f8903094e242a428c85110b2126c4264913887a103c24680f3902e03cc28c45b78b6e116245fc49f093a244a45ec499092a2142368c6d10b7700ac00b801f0052254c41545b780f63f922b2c43f0822103421a865303f217642b241dd83ba22fc2dd88bc83bb07742dc85b71239253630e840d282210444a68fed1066187441a82390b0e160441c843510612536404894d1072164c30e883492b7018ca08494d9012103400b801f0c3a20d422d843300fa2cc4329858f106124a670a86931c3d23c66f986931bdd10d6208840d11e10ff609b843485e30bc41fe48478146211a492c259244514e60ab8538891f103c24743c182c60f021e6c27313690e1633383cc85c70d24171438187020e1248fc44927d923de25c9384906f10c441b48b1889a3e3a082c10527b1225e7ba928a886b3ecc21a488d80be2232449c1351a31201e295880690ab199c9d841e1893e21520edc1db1142225c0f0889290c724ac4928581123d0e260b582b686f30de4430837b11610de61c4837910c523be4a681c1100122662088898919f0e5443f48b98b42425444548ab88221034455456d88221034329856c827b04f4711479d8792509a2ddc5b511710b6639b879c83bb24642dd892883b70b640ed81dd119d0a5647b8295051e398244cc8ef1fda2262491c9230b1a245a4acc5810b0a229a4abc5751c4923c6329856a91db23b42c188f08d5b1c843a186ac92a7103c41c84a709361ff493a882892a312dc85d494d8056005c00f8029105524ee0199435041924c695f8280925f00c440743a1802e3ed41d0808e925b19642b2405980b2205a48ad18509552446565836b06fe2b1a30cc5a50c3124361379194920303649ee80d491ff185c96b48fd809a308a47dc8691fb617da47cc4c3252d23de79a828d1cf5235ea4989a691ab1734a388568919b195c44e80da91931144258909a918f4c547e0846f0a9a4f6c26e48c5889641d2411c34d1045230e1ed85ff058a1d2a33fc67f0d6522ae3298564912b096c6f646778cee3b7a3cad27f0f29220620e865f09c21206232848087970f2c1e480a890fb0b141f044ed89da226a1ccc11f07a20e620dec1bd10ed21c61a382dd081521b619f839b081513ce25c84f281c7038c94a486ba04e4d82434c5f7043e17ea433c5610bad09c613892a48a8f151c2be84110059219623a847d2035217e9868e70908f236410992448f83134c3e08e049077)) (q (ReplayFast.packedGroup 6 0x26ea482c441097a12ec94b85d4915323b4454808b08691d669de87588e8318149b145e9a2e61d0216ec44b0bd1007e16e801e829f096c0a7430da41e0c32111c31f0445240e30993ee8613022c184448b8982122a2d9c3250b6520ee2d8883a89a716c4269414f8c06053a111c329044516d604585b485770aec4d8448b816e122a47cc31b0656091a3cec639102d0a9e3ce82a691eb23d473b8eef02ca3ada47ac3891c8e059c71c48f3898223e2477c9eb13b60dc451a401380264dea46dc6f70df61b0446d475990fe1d64454485392222abc5598371156104b605890e702590f665de8bd506ea2ee21bfc85303bf077c2c9858f14490a9e43482a70bf507be4e181ef06e20dfc4e043d587b20f542fd43818d7e14cc37c437386da2e041c08be106e62f9a1b6c3db06da2e020f3c0b1008a079c06e47118dce1b6c47d9254867742cc19d43e588e20f9204dc04d08a24064388809a8237096408d48ed8d120d82475c87f0eb20d82474c03f1e2d23968ea90611dcd238e0048ee691a31b6c3a548c7a16a1d1231ec63d01491fb6398872f0e423de43f645dd84fe1772126cfdb0bf903f6022830702a203f461340b582a6040c01d84bf016202d470d938f049922fe85c90f88b23164412048bd897e0b7a0b8c03b020631bc09f8fb902e249da45bc039283522ae292871e819b0c74066438982d20e22453c051114d0bfe0b782fe914f4fc487148a382c6228622484870a4233e22f3c5210bcd227e8fd842891331124a2b487da6462db426586270ad52126424822b1a9d21be18f8fdb10c1219e12081dc816702cc05884ca90c7022c058802c90c3528c2fc4227845e04e41ee822690b309ec41c43f1811645fc21a4305845a3c1a0e1c1c30b260fc2062cee9091103060e98045011222349f482090b060304062830490a726344c4858d131d2146a20870a909b1afc2978518909308bc10a484186260c7c123941c907b00cc8d98418907315847cc48358b4a09e44334833811602c41598331009209ac183882b27d2156c913483184d65032416c30702a23dca415d14923f64cb2186d0d308fe11dc8858561061920a6a438fba904b000420b4821a3d2207623e91608e8314049969149272d1a5623d8101225113d623d84f50e81182e30586948d8b1b1406f4819893e27e240ac4b52795204600992708fcb16a43f2454783c2151a406c487142120261aa9230838308bc0e0416b8a5605aa05cc0b9025d201e25a88c6900b12e43ae847285e700cc1794801916610d21dfc773077d1ff60e78e6e8ff3016c08c8e3c860b0c148e7440f8a9e103a3f9c57125d901e672b8e6d00f239d23f2c4c308691e9e7ad8f1d00f23d3a0c9c13703251dd6309920a8ee7130c2d684348ee31cdc95d475f86b233ca3aac1451c7d0626196832703121d7a37fd19d1c591bf68ce8e028dab073c12f92308677021c19d46998e421d0ca2646958b4a435a345c77711b2466497e426984d21a4c09c8b6a8ceb1a4c3f9466b828a19a6058864f9c36133a324d27b16de1fe20d8c3dd036119063208f648c8f04e409a8d768c83058c0b291f91d81178e135941e8b97034410445c78a8a132a00bc0170b9513d600b84f489c7005c27145bb802e42aa2dcc017287d16de00b92ae8b6b005c7c04591802e171a072c01701c9160e00b8e5e8afb005c75142df802e0b7a07ac01701e915b600b912c8acb005c87b40cf802e033a1f4c01707d1151600b922a8a5b005c90844ff802e48b2267c0171b61123600b913a888f005c881443f802e3e4a21ec017222907f600b81fc886b005c22340bb802e02ea0fbc01703ed00b600b802c861b09e418685da8823096414785a321bd00460089090881f11c420a440d9956490c9f04111806a04421f2d23b08290f860f0857c87770d54038424d8466424208dc28d023505ae40384f082370d5c25b816b222e1c4c3908743049a046a1dcc37f09b50936005824c86cb1a241b241938b4612d41ab872903250ed633593fc8743121c6fa439b84aa28c21bcc08522490d2e12d8698867f15842ee433b87ca056c68f9068867300cc6f84335828a0ada199d089056d004607f8010861f0a3c11482570a890c2600b80b123950bfe09f92d88583056c8fe8087097e09b2088c5a1039e3ea43c1877b0e921bfc08886fc857b147c2ff845c854712d444b91a284db005c058803f22aa04ac70d81910fae039c0788663061e0352113c0fb2006413a110c7d7220e064210dcd21225108061ab82b683c3005c10d82210059077e5118591146507765a08fdb168d076e258905e838308ac6ce414b8d761bca071c3191f910336189816d0566102a015c14b22bd007e1a3887103f2033200bc0e3003e00ac00b86e30769038e01580170dbe20e200fc02b002e1b34371801f106500ae22e80170dba16ea014c2670d31009618d83270815007e20880250af1005e0f08017003e070403e80e3105a00ac01486e903be076c792889f0b0a243a0edc1e1002e007c0e0807d00524b244124029805220e2015c0e31066104430885788053076c0f081c1005600a400b801f105601f4416849b1051076e0f08017003e0704040845501c507067f28820836b3a9c3928f3681c7038c0ed81b50cae1bca0dac45d03c21b4c15140e3887e076c0da839b0bb20e84071894d107a) (ReplayFast.packedGroup 6 0x18a422683c9144a37a40b1808b098a2a2c83592e70d0e19fc28e836104c249cc52f451d8d0e233c1b085af0a3a0c943ce4975a92e271c7158dbf1eca010c4ba9138938f045429394971c5e35741ccc1690fa903264a28955143a29a406483991592271a134c5511f4a09a43834ae38ee62b8625f808b10ca51da56fc431275519868ce8dba8acf022c072843f0ee612b62d591fa81cb29b402380b1087e16ac2b3866101b63c442a180e4885b10b43c687a109592b760a38286813f024404a8ee313ae3b340e7809f11ea2b6e30b884e95af185c22e486d812a0f6647481451f864a4489088ed025702c40a2803f04da12049398f6b0255060e5348bc1242e060c43683d895ab05148904ad387ba3aba4fbc893028a3aaa476d2910cd5193e058864e86fb0aac3e0837c903f4a941c6843128cd0536952838d106e10c47e7808303f224c2095c145016204ac476935e801300246bc4073829a1f42008c2b300e609bc30d801088af50c440e84568b6f10c441b80bf259227dc40f85b693ef10c44c0925f13ed0046022823900212b46415805a959f131c264929724052b36419936515970cb418d810a81cb022c0728862958f13140b18183144a04c42674a69898a29a49734a25a26e40b21e4c13514490ac64a4893f08aa2512008c2eb05ca0f24a1d82b10656004494d42ed8a9e0bb2268c26f09a10066247801893b3518434989d893eb021c4fa4a178cda285a1adc30d06b5044612f811084a7018c1294997828e265a4efd23f13bd21e6024887884db05141364abf88924b1245bc321116d270e15989c28e83112c3a046298c522afa41ac60d1069088e18b82229587131c94241db8892076a136c08b04d9030631680c08823112c2084abf8c42189c3118e9c81cb0394030445f8c3a117a55bcdff08e237fc47e8d4e9567185c8054a978c2e4fca50fc7150f164baa342c61d2015102630d853b08122a5c1748a1f0d091be62ae847f14d91a1637c86850df5299e2ba9119182a127c5334ab19ab2165c716479588e2153c3ca49b186d206540b2896310d626c2149d121254a10c441b838d03f20a4a16dc22d05b52a6e8ce8f04901f059440746b18d622a6a551caa31aad2abe21892e8955b46747134aab8c2e414a554ce1506ae3782553c0e50215270629a93708d6342fca4b8dcd154e112c4e085750896181429484110d62373a553cdcd029e375a552c16902ca3792004c13300112a8e9d38fb0936712fc4d9406d80da1c52550d31509d6423254fc48717852a6ea4b8dd293ef0e3421887bf13ed206e30b881a9383270454d42f182a60bc254ec4870fd52a6e958911d1ba91fae41b8431071a4b8c3f549cf8c02153c4e78fa89533153c5d84a979756434254ad33b1bd50bc6178905a9527058ca1c4831828e20c2547c6af09111ebe3d7840e93c304e423889e0895711c425541e7828e079a471c25b1bb913d60ae84f48e7f1cfc3b241a5851a06947c241e591c60792546c4b520f52a2e2628434951308ac0e782571a292a1e15987c1050608bc1218b16950b0acc3e08283045e346a08dce751eae3d0c08d8eb48d333b8c1318ecc84a70acc11782431319044e34683b2820b0294007810480130d5c0b286990e2647b400480070226094a323c6471b5a362c0998d7a8c8f280c3238d8694ef16848318d0e94d7463c31e46ad8d5a1cc2357c5a10d5d1e9601987a4947312c48784a2f896e51d2516c13302ca47b43568712944b059489b9176943f50ec4134915a5d6121c48a46bd8d7a1bda50cc0312265285e46092528d5f04d425a82610d5d285683f8d1c926324c47df4a0b8cb229b2501c139026e0ada4fccd531a964dfc6ad46898d0e1a22454c55d13f11f361b086871151035e06b91591e221f32500c7432145193e262864e93f747943c449f9a2160fc24fac54509da2ccc93d46af8d5e19d24f7c1cf04ba46ea335c4c50cd527ae2d089528d5f0d5c7ca46898d1210d21adc30704f24cb40a381e724ee1974873835b0d5e0ec20f3c30703cd265e4cb942093d3153c2b4896c93c31a4c2aa841b13c21e0c21c936c93c348ec20d49df80ae02248cb88d91f9a0aa44739033043202ea4eec0c30059275634c87888e371c6ca0c4233807608cc03e49cf9f8a1d9205ec0bd1021270e12d850c8903198c24080d6842f08ac10b41ad8a66100408181ac93831e3c3ec8740937f2524508849f093228cc44e8a04937315d42438c3a936b121c9718c0690371a9c482881a936705244ac49af806644ca4d6c0011b3d26a63d48814933b14944ae414d897e05343b589979c363dac9b249758262023a4b9c607059d257622884b702661fb49bc48b7865a22da4acd06b1c364e640c84953889234b2127c321063e01841f441a5834a1f14004824e8fe71fcc281494d806a24ae2388927a1864192492c4b108a205a484c8a7692470d549af49218cea17cc9e8491d80a2112483281db21f6081248dc5511cad05ce8b68172915b22b437942918522447248cc57516e1245e0b4935c8f271e4c3c4911c9227154478a491182ca4de2428c04f02720f744288ee6861f180c187490f8cae2274104490b8e7a1c3403549078f8a3ecc73848798d66226c2b184288eaf0f7413385310f9e1d5c43c433f84de0cfa461c74912490aee3a5890711860aea483c9eb0572))))) (q (q (q (q (ReplayFast.packedGroup 6 0x534a4b8e13025635440ee90251c1d04ae0a68c91292e384c0c78203000a04ac0da8e0b08e620da0dad4971c2612e40c7852d0b561dcc6488e110406104c2a780d710ca37748a888f7125a2da4244828517062e3a095c005029a525c7098203012a383c2928169025625446ee41aba92e4674717402380a2352c0118d52832312fc0a480b10ed6455c70d84cf03220d74196853515c1053685f80048257022c25f814901621dac8ab89591c36133c0c8835d065a2192088c4870859035e294808b15c503266ac8d4b096e467a04cc0fb1269008e2268a2c8027154412f8a30800b525c04c800500263cec709908911263ab2009c0050132004c0119089257e122481281b4804702640028013004603244fb91208193149c890813102b20bb42444023813250cc00280131b4e00fca198527082602544498d75028a02340118d9304ee16d40954023807e051404682551f52204c3c1877b09121d242d081cf0e4648c41dd8da48027104c7068e110a4e50cc2388d5111263774207877b0f023eac67984890026079c25784c50e3a383a009ce0d1126377423885271bf6004c01a84c5124e383a009ce111bf63ea4409878309121d247b083550f82502a002c09902da104ca4b80c901ae00147b38e2b0f7a09c43d34005822a38a4064854f0072185464e844d00a2004c70b8023047216841308111083200148128e270a4a05a483290a50f121e34145819d0e86212c17485c124620f6c1f98405212203e41bd81aa82231dec3c390f9204a389a011d3831c01004e028844d0072185464e8e29029a378c0888e0104720fdc135830705de0b94009801d00460a7c45b84fe829b104c71493831c0208e441840d7822a02640b680c9292e035c4498de9029a07362918e2e829b38c423885270826131420787830f021d247d58cf31c3a01c40f383550daa381a06bc09902da035c812814281af409406484710a4e224c20787811f5633cc249840f0f060e443bd87870a9e00e404a844d20ca491c6508de50ae202c40a39063120648d42579055132e218c70181cd04be10343b240c9819204545518e2881930454a198d5b0192356422884b10b421e52064d43318b2356c23885270826224c2078d4b0f0213140648fab1a9e33cc1928d528193356c20d881304be073c3c18d530e9220247b04099a92e032404c8f3b1e5e15cc06480991b46035c0ee8f3681af02640648e0d1e5e525c79d8da3009a3ce422680d70b6a492c7538a2d0911035e2268da31a0e080c04a8f03022e159c0188b9302ca3a9a04cc0c9292e026406b814d1e6a40942918f3081af026429380c9012a035c7998da101f600fc16d8f3108a244e489883c9026204e43898ea5011a12243a180b104aa09b4a0384811e0249cc0e78f6b124648c216dcda11e66149c1b08f010ad2090c16d43618b6a492c5478ea481af149c1b08da701ae0e6479e40d79b4e03eca4b8f411a1a010c293818f04061dcc0d48eab01622a2c0a291f9095a035a1b0c48d06c210bc07d924b091204e4293913903522e947544361885e01341b08a9a891b010c2939497204a36a407d81a91d5a16d40a28f09011a08b42a882550ff9122e07d81a888db151443c442f8a46369204cc0c9292e382c7098099049a148c707424d8862516a04cd4971c2635448128e0f249e0262064c0c9049a525c08a8e2b25be387a126c24d019109a62d685ab113d093608a949715be389481280e58a463882064c0c901ca045471440e5822a03247118d5b01f6525c71885270352379c07281438a4638b2072c08b1ab632a465280950ee62a2c2d591fb01ca1134419824c8193050c06481151c3d032608a814302da35540648e2108a244c425890990e2503266aa80fb009a326429381a91bc209a41928e15125204e429780c8864b13149b2942110623c4421742699bfe51f40188fa5045a0c920a1c11504d2355c0a18e2703bb287c898414384d2355c07d804d193a147430a81430e3618a428992731e222cc40ee8e170f9a11343628a2d10f2378c246824d25ce11dc245851f1592236a0eec0471aae327430a8143060e20cc1358de3089a1b148bb87150ff61e2c035926f044a120c7fc81dd142a004c20e84c108d9144e134851d1aae03ec38d8629008e013464e861502861ce470b844d0d8a28b443c8de301621314246824d08ee11b428f80db14d2195c28986f08e7314741348d5701f61c6c64e86151066378c22691770a5e1c543c589cc8e37355c64e8143012a38040188567089a203c6f14269822a147413486150dfb1afc29788b1139a11043c8871b0a311b162d686c48cff1a4c7a54361806219fc7d24323a1fe1ea2126c61501162a2c0588ac70ee616ac92892e723f621fc1b08a6d06460a7c126426984d21a1e2918d5884d3149c07d82690d0e2b3429181a91bc91a1e37e803120de19fe1168551064b1c1c39c911084d3149c28e8615028609a41928ddf22721fbc3578de4864b18a419284938a461fba192c0b1011603ec2938139227232842268a2502c619fc22085ad0b5604bca358361064a124a33fc43521fe12bc3d4867484d303ec02685270dfa00c469982690fdd1476a4b81151c56525c6ae80fb1962149c4ba851d089a0f246f484c5284220cc0b1892f1c0d1476a4b8d5d01f6013429389751c3a04e434982691c0e) (ReplayFast.packedGroup 6 0x1c400494971c62357470e80fb07ba099c0b48e2f261e17fc384416981f614940b49131226a06ba03ac0710012001403a816b292e38c47158de91c3a149c192416b8012001442b94971c6213a471240f1a92e016c763809d1ed101d60388009000a525c03a80f11c6238ac70e85270d26099c09c816b02fa137a0b5c13907ba1ec43d9876d0e6e0e2c54992a081e301c43e8407580e20024002949700ea38c40b58e2a80eb01d40388095007202c40a4876b0dae26cc06a87d701e2441421e807c80eb01c40048005292e01d471880f90a4e387409c81b502fb11bc23888371c4905ae70e89171c5d01d60388009292e025407f8e2b097e05248ab86d71c361dbc8ef4071a57e002403a8071292e001471594971c6237a40afc4b5089a014484d414d8a5e25520a1c28d12c501c60a38fcd00e24d940048143000901c60a391490162022c0048005012a05340af80710dc205f4564810b06be0c0c0b58045151616bc2a48541041105ae15982830f820df44cc82b912ed057e04a8009000a0acc0a692731e220abc7b5828d292e258c0b48e2e829b45240458009029a0e340af8c391515057e0a68075001200141599497106e02640688431071a051c22d89f30dde1b8c1d9828303e216da0a6d149011601d4004814d0cba06ac2d78a8a829b0024002932d02870acc04a828d06f9046e3039006813314942938f6480eb057c04a8009138201cca4b806f031614d44b585251c5d01ce0ae86ab23bd01be0b281691d8901b6308852f077d008e071886b0d7e14bc03a4009a04a0014036800900e6008c04c8ba51f8603ec0378f63085a0406226900c80df02540c587ef07ba04040b2806e82030f0475e40c990964aea04cc00900460324080800500da1fbc0399089013104060318f5d28660fca064c00500da008c3f7807300120254160809901f6018c7ae814d07e902663048eb70c0e2422039c009004601cc06480990d2a389a064c00900c605aa04cc06301920012039c00500da008c3f783dd001201cc3e88e2728663882039c005012a062c552806f80c60acc4b290370131008e0ee8009800a008c004857300de37040ea8d9880df002403785731f86148c330406f804601b400282b314b60a2403780731b32090c115897680df0014011806f1c5a0754701406f800a0acc036802314b60a24004883725c6215c03783dd012a080c243901d172901be2918e168013008c036800500de046c00487ef1b8236d46cc826713c236ec6e08db51b32155415980950582062c6be82430ad205940804009804601bc08d806d000a025429281690012366c02d8db7006a25746bf82c11b7a04e4862411b80da001404a9121023604c40ad8145096615a40c581430fde063c29382ed122623d44b6418f9eae3af40b289e8828714940b48607083101be011806d000a0acc52d828900de3564039c2b3012a05a44b0901d13320f746a9406f800a0acc036828914b601bc716806d012a148c71487d1031601ca037c06d00de46743f78e031c42389c293881280df0014159806d0512296c04a87d1031601cc7018e21154a155457a806f15f501ce29281690a6a2be2011c02300e615cc8ce8dc080e701b4011805b000a01cc08d8dc11b6e4224292816912ba063a08dc06d00b60014890815b028a10b404e8f5d11263d8a039c02300da001415989c3050a01cc0a18e2880e702540398095031610bc216402380da001400480230ae63f0c1e0866080470024036800502360f0433086950045046e42b83c11559002603680050322046c844825b001102760b2899c80130a3400488751b69002614685a102d2114404e8713033a45a40048daa823744840ad814507820254274811a880b099c6a9419180da00140c883c1924a1fbc3038756832301b400282b3050a0a3412d8095083606443e8831d063e0f040c58484832302540c88095031601b400282b3050a096c202842f82ca25821fac18f1d710fce6de8f59135e3d8a080c22b15e101b695f810100da40940b5c0050566149c259868701f608bc03587051ef205ac89886071c5905ae1588f111faa4ad44c641018ae601b4002816b012a04046f08e23290212d4226909a8203224c08041e7881a2a948d080e482d701b42668005056605ac26281e70f8215a414183f5134505ae036800501ca13a437f410187e6379a036c005085e04040b58d571bc603ec117806d22f105ae217816b012a04040a391d7193a4674713843f0ace16ac415410182d60014217810102ba11ec81e80c9812a062c15980c9154a02641178f111faa257a217c57302d5063e76189af1afd05ae0c78e2902ba05aa216d19d1d8505ae8ce816b1c59063e0c78005083713a470f418f831e147c070418f82ba05ac0c74419883625aa0c7c09501ae02540c5818f02ca106220dc45512dd063e04a818f0316106629a896a881b46746f24405800a0fce2748de0831f05a46f240d7897e45cc0c8818f01ad0f2642286930ebe2daa1ddc165096a244422687ec8733469c38a87170f16212c9bc8d01034d0d864cc89a10dce26aa1aec735034d0d5623884df0fc61ea2192c8150f56244216dc96f12be0b144b2416b897205aa14fc529097212443fa420382d2121c57b41b587ba4e1a0c7c5290eb905360198165288d04ae6d08f3114323c02002c0051f86)) (q (ReplayFast.packedGroup 6 0x1be0a1806f0042001404a84b901ca00fc0ad916f0a52062434f414380de13e40048021000a02747e1923f2522525c952912104f604c40a18f351e920f740c74143a92e050c0f08893035e3d3a0f0d33b1d41050ea4b8ead11263cea04ec0210012525c04e80e580120014010806f01ca00240028021097250bc2949497028614646248095055637a47098e1d02ca0a341ab8afe8287002404a8005285e525c010886b037602541558de91c26084470e40e5a92e50dc04ece25292e37a44498e2a80df0014010800903aa045494880950316050c0f0806f013a056c072409da92e4a4488f809d02f901bea4b806f1d763cd47af899d1e91027607d8033013907860f081d481cb525c04c806f012a0aac0be80e5160250cc14a41e18a3e00140108009022a4a44a4b80950316050c0be80fb1f8606ac0d480e48287045404a82ab292e01bc890815b028604aa0eac0050c2e117400485350291002600294090a5e00220e6c1c102c100260048005004202540e681d503bb169404384350c1a431c19d8b6d022a00fc1278bdf0d7602cc32481dd03c23f6a0eac005281200140e680211f8607520eec5f70bf2218435d821d043202cc01641d58b4a021c21a8b6d0c1a06d45ef827b0d9a484a0e6c005281200140e680470df20254010818b0012169430690c70a6a2a944018435049e2db45ef86bb0da647ec31f897112ce11a424b8968839b00242bd800480130014306802100122bf40c180912812213c0dac5a5010e10d43068b6d10fa01c638c8bde80134094004402b8c1a1694285850f086a210c8e84009800a18342d2800900560e3421893c925be10dc47d86cd04fe484a015c005036a0254010818b0012377c0b085a50c1a00e49a190c7081a059442e843516da2f7c35d86c1099602cc232915901ba01c482a857d0ba9002600285a50c1a431c04a800900560e34218883708ee23ec35d886f175100ae0da802a838318342d28f99074e1752015c02b155906d60028535281106aea4b8ec11d7650cc6c0417d9b5205f46d941a78c161a9c29a9389083a13da0c8c6590a7e15aa064c5a5010e032421a41838b4a021c21a912101931394a0440758b8e10d2038c60d0b4a2db45ef86cd281100ae0f38021800a008403a8071008600ac1d28145223e1cb489088ed292e04ac0b481c102d603eca4b809d00d600c438580c91e2505aea4b85231b8505a6a4b8f4f07ba06d2095d4971e76148c79f407180e201d2072d49702563d6a04ec04d292e34cc8158f3f1efa3c8203ac0210116001403a80e5013a13140588a8b0b4e1f9437c9497196232b46ae946b23f6120c869844d245e381c0afc3790f210396002807501ca10c494140e581ca00840a4d497039a38aa072c00500ea43848ba40758042525c07280751c4a525c71594331ab904ae4d78f6481e312fc0458435103a086a072c0750042001404e80e5000a022c54584c506d219a43f28021292e025471585271826384c15583dd04b20a344ca85cf0a5e060a072c4c5292e32c46568e2b1c4a38741ad94211c0e058c01a91db2109027601081aa80eb12fc002808b012a10d42d3814922ae086c89791d708ea20747f1832d053e1b5a010c005012a01d41b48021013a010c42c808d8b4a022c21a84c90ada1834058814511d6023204ec02100e321b40024021800a15b42d2809d00e201d409c802101ca149c30690c71ab2327c1f885d50d1a43fc38287a9041a137c017909c81cb44e4343409d800a15b42d2808b086a12bc03a8071000a148c09c860d0b4a3884191900080eb00142d2808b086a13242b6860d012a02c403a929107b200fc0a288eb10b202369af83d5044101d600285a5011610d430690c70ada025403a80470042093c1f885d5011a1aa43f7408d895e467a03ac07500e2001404e808d28be09e455b933b25ca355204ecd5328663852046c0050ada0024a2f8279025650cc6a8407580e200142d2808b086a12fc30690c70ada025403a87ef028e475c1ad808d01ca4cec701408d800a1fbc0048e0e80eb148c03840218c1a4f24557843100420c4c18f833710cd01c600285a5011610d425f856d155900862d2860d218e0fc41c640098b4a0f32002d497000a0024038807502d602340af83dd03220274078852702d2008476341698272149ca4b8267064a3604a1992bb03aa3aea078c4f907ba525c6df8ec11ece190407d81330d5a069a04ec3dd292e03c404c809d036a0c940b48ec483230014004807100ea05ac046815f292e4484098819109f206bc29381dd07763b1a0eec527224204c41928af30d26149ca4b83551d7506be1ee94971d8219041cc419180ea44840988009000a01c40b5808d02be525c0378099111e4764397415fa92e3d3c759815f00b5023603a8071028a193c03a803f028a02340c88005035e0f740b58009292e025404c81b504da12bc0ee8dc502d23da20eed497122e19d46e187710f6507561e48730836b525c6df81691ec906be0b5807500e2002400294971e9e016c492866b0fdd064656a8074831f02541558ebb052a26c20bec2b3012a0aac1ee8d81051a26c204ed4971b0202746e1416b9f8601d60b58005056601d40388009292e38c47158d5d1c3a149c34980fb28664aec1ee826702720d848088e250e620a242378b6b0a9a42a20b5c00500ea) (ReplayFast.packedGroup 6 0x21a4a4a412b86ae3a9a07ed3bd06ca10d2072c4b5026e4f7a06fc987131e128424d84a71306261494f8936811708bc303825b0115035e2a8822d04be3e2204fd21d0009026e29d800481170a3404540998fce1deca254067840a1c8a032c615201500862388005032a12c4495891d1b3e076ca459065090e000c34986910d1e04ec2cf878908c21cac3cc4019a04a38b200ac103008a054407e8307105a4d0c06c890100364f9432d823307da4e340e2400b90b60012004c15124650016a4b8005001600540048df921aa3b8400c8d9101224b9476a4019a92e002c0028015001237e486a8ee1010e33a46758095071a10c441b93c9254a0aac46a828d00323bf49718a9e8013525c002800b002a002477c80951de600846c8804d23aa1dec3c280851bf204547708ee71daa447c92583d902623bac15b828d04b20942010c015000a525c0058df9247e0244770933b1da90056002949700163bfc0108d91002a019c7704015822a0052010c021292e001400580151dfe002477c843115be44849528ee10262095495f8ba50c0e3bac15b8693100d008600a8005292e002c77f8ef3000a525c005802109d23b82010c7bd27063b5200ac005292e37e4005c0650132013430685a500164be47d2400b812a002c00a80650136001404c885921aa0084021860d0b4a3b2422690ff045e1f7c38290190e26000c3909291011a1d84765409b813201942d2860d00160014a0480df21fe1c148928deb0ac21c6204cc099002a0014032800b21aa36143f087150f16419406b8d8c80cb0194002809b013e039408a8ede81cb001422687df0e2a1e2c97580d71df5027e04d800500ca027c08a80671d92073c12f91bc813f001404d8067000a002404d80650f7a027c2d0867b1dba035e30886fc813f3b6c033c04d045e0a34303834b05921d443a787530e863de43fd8f0f00cd026e00280151b1e001400a80091b1601442d081db204a363204cc005002a3532032c065002a409400280091be602646fb8005009a37b44648df480cb185437e8015001200146f9809900ca00146fb4065800a16840324099800a00246f98d8f01323632032c67b1be9008600480051b16008476d401580162bf400592df002a24c40058293002b002c00292df071a15346fb8ded0c0e11340d2400b800a0054043800b00ca16943068435013e500c76c8d89051a337466f822f25ca3b3413d911f1b5e2b3c09888f3056e3bbc35b80030135027e03280050016005404a92a5247e517412a8ed9051a0f6404f408b85921d443a787530e863de43fd8f0f2031019600580051de216840048eed00a20392010d2e51d9d002e00a80870012001401080650b4a18348638435095e500c0458471001623f406b8119a676360a06bc60d0b4a09ec88f8daf242604c42a6868d07c9002e23880870b4a10d4257860d1b0a47543bd87811eea3eac06b8edd0ada0adc948848914060464223800b04aa09ec7418ec881af47543c08fab0f061cf4238860d0b62148498584d702621a3416a9213013b154c1cd408b9db633846c5828d00664b941178ecf013636bc4798ef480cb008400a8005022a0194238808b09d223f46c7408b802a008408a8065010e002400280951b0a3b7c8ea85a10ef61c8c76e82f31d9201b692585b5004601b2010c015010e00240029121254a04c401085a504ea0244a2e9409086a147c257808b013a11c420184d9000600d43d48ecb1eea046419a409da6763b3a045cedb1d363b22010c0150042019404591210262001427480511b3e409477d408b80ca4484098800500a2367c8128edc8043045400ac0051be2005400480051be637b4238802111fa3532010c005002a37b454a80210116014400280091be6320430685a5218e14842588d9f217604c40b1838920d60d6c96c84c911d5019600480051db613a477b4021802a00140108df6802b005400280651be200146f580351256022e8128df4802b0014159816d0c2a002404e801500ca37dc2d2860f04de432c863868d002e0adc25a83cd1bbe37c49ef8d4c802f022c567801680cb00240028df2802b027406b80051be209ac00280090b6237cc207854f1a9a1e140268339107a02141128065060e3fe417780f903a63f5c00a40d7800a00246f980d71be10276002809d1bee040611c86150b4a3e7c13790cb11f61b6c175409d800a00246f9861500a2027408080d7a202035a080c5a101cb076c8128eee81af103c2a788f111961e0a04ec5b104720acc0b6826b07ee0bac17283eb05363fe417788b703a65054197409980a2025e2d081da80133f0ca4b8005001237e2037c08b097e10d2004d025000a002415b8005114e37d2010c4e91bd9002604a80d70fa10016a4b8005004200240378097013a039494890d5013213e4080812b0a4e122c86a9291292e05f2095d0d52522525c79d8f4f026606ba080cec11b023acc1138eac8133525c86a9291013204ac0b4816b01f606a42918ec481cb00840048097013a525c6f48d5d020238aa04ecfc300de001423d91e903a9025e0378005103e025c0378005001210c49418148812f215c037c00900420014a4b8095028601bc0d5809d252204540be80e51eb63d2479a852707ba0a5404b40e5a866525c0728f3a820303ec08040e582ca525c6df8f4f01f649e409983dd06b9))) (q (q (ReplayFast.packedGroup 6 0x39a21b0c0051c9d0d760028e8086b700147354355800a39121a5c0051c910cde0028e7a866b00146b34325800a3982191c0051cc90bce0028e4a85e300146b542ef800a39da176c0051cf90b960028e8685ab00146e542cb800a3972160c0051cb50ae60028e40855f001472b429b800a39d214ac0051cb10a360028cc284ef00146394275800a31d2138c005198109b62b1880084a3094452b8ba7094a2e72128c25114aa127c5cf42518932125c52e424f8b0e16245b0423993c627b424b89e4844327f450984a51285085e10b8a07093e250210bc499092e252a0b8c607042d043e00d800f01a902f605382a10eea135434d4079817a043c03c80051cc605c479c85df044207cc706422182e223fc79c4171800a398c683846b1e5e2364145817080f3001408780a3044208e403c40118146004211cc0a3000a177c2ba852f153a39f2110c10f2932001408780a300f3374c00280a30f7a48fc13880791cfd043e05e8da30ffe00142978dbb017a368c2438d6902e608846de82230bbe15fc2ba8601021e4462110c221000a36ec6b48173000a02f46d184871ad2088c2ef82338afe15d45074221817a304c6d1421f8446412c0bd82372855087624390dd21f107ce4ef81e4836f06dc22e41e5a1121a2a0d9c4f90a4a121c8b68c37021f115461d410d8f8e015c89080370366211c03e40bd829e0794302810f017a04345448f1a821b087405e88d90c0a177c9f38575134a15d4208805b04ee38a205ec21d00ae0acc2ef88d9108e4e7c8c782a9043e02f408685751349043646c82b30bbe015c9cf82a9065611ac3e380890c0a08cc21a8221264617442e9845d08b628d40db850b110209fc363887d140a0da451b810d024e192c0f989da8443177c15988d900ae4e7c154821f108e185c110423391b2015c9cf82a9043e211c2e685c9044328ac4c68585144502f646c8219063e0cac02b939f0f8e022401d8233005a088411c84350b9a02f211cc233017a23cc81893b6844300ec87e421d800a181473f86170566177c155828f137506de7e680570f8e23640db918f13be422431e41e58c0a07940a78dbc83cb043c0f2828f05961d3c3cf874083cb08746d681e504f23f4c6ab41e58566079210ec3dd11fe362a087c00504aa087408792a51ba5043e1108255254a043a110c5df11b24f9c2ba86171455087612a92a91aad086e31c86250ab2202a10ac59d0c020b72079c635098608540798514842b130c108c6810869083631c85af091d081634686930df60ffc6a94203a5ea35320b8ca990bd502d605a817083cf1aec5ef41df888219a20e1c1df0f7e070a0f2cd971512368a0f0d2090de9075629386ae838b33cc2f99460836b15d43028410835f12dc4a941ad8aea2d920d5d2bb11c247520d4d46107fa1f120d2c90728c1063e4638e70831308a401887fb018e07920a9c60328c24da49d9409f87ba1a5a04ec25f14ed026e1338972813309cc7cc40958b4a431c1f8408d9b1e318c63085a507e1022e6348c6b11523702033c091036a5022026c849042900867d88e10801b4a4401f88e904f60232005c81913e100160028fd1292e002c033809b1c2600349728e06801b00147e894970016003401080671962026c709822f089a1be402680950ac20c3470e82ab051a09644db897923c2163453a89bc80cf0084006800b000a525c7e88d5d08622a5a010c00b000a525c04c808b004201340058005292e019c04e8fd11c0e2394709409d80ce022c0108471001a002ca4b809111fa384a033c08b004247543c08fab0ef61e0c39e800d00160014a4b861b1a86027c7e88e2f1c0e12c49ff80670b361a3404e85d8813f00340028d430016525c0488e2f09624ffc033859b0d1a243204dc005293a003204ccfd11c49022e045802100160014a4b80991fa2381c9728e12813300340058005292e3f44a1e8e2a811700340058005292e02447158cb1195a054c40d4021804200140068ab3011600147e8800b292e3894703894d1c5d022e0028fd10016525c6ae80051fa200842668171001a002c00294971bd2522c5598e2e804300147e8800d0016525c9998e2a801b008400594971c62003404c800b292e35740458e1281330014342800b001a525c6ae8005288a38ac33e8e2e80a31a7435e400d800a528400680219fa20012006c00b000a525c7128caf1c620144715809901360034717861d0041026e04c85ff0016525c0288e2b1c4a38c404d868d1aba47543c183910c3a222c70940998016525c0288e2b1c4a069471840518016525c7188e250136001429b81891c2601446ae809f0dca416a028d4970016001401991c91c0e054c0228051013238ba028d4970016014483288a70f121e446f4877d010a221a0c4d4970016001429b8cb105e206aa04dc18900160014a4b8e25195e38c404d8e2b0c3a384c0068e2f035200867098e310bfe153c2078783035a0e449e88e1c801b0144a4b800b001a008204dc00b292e026c0c780048357002ca4b8d5d1c4a10cc7d892870ef64fd471741a98c1235720d2c00b000a525c207877b0f0e41948058e2e831f34bc6f488a71c5e054c2794189813611720bec60d0b4a431c210824f0ecd05ae319867917bd05a636782a682cb08d487541499faa172a0a1c6bf054e0e0209dc6a30c1a169436488270c32) (ReplayFast.packedGroup 6 0x53c08a924b07c902ae05a80ab022a0f92055c7bd09121ef430080ab00ca167413085310ce21f1419183fd0b6a0fca05ac0ab00ca0154030815307b102ae0328055016a02ac02181410792040415c87bd280e0f041aa837728c1040602a80b50156010c0a083c90202024c18783c0820302d405580430282040405a80ab008605041aa81a500c902ae7e883bf022a0f040558fd1022a0f0405a814500ca021c925835503be518454587c525c20bca080c115078102d608080b48223470c1df41019fa2019402a8c43079102d67e882b681573ddc15c40998fba3ec2032c1151f86053c21e405580aa018c7e18079224204c47e88159028a045404c847100ca0d5415b83c1096a276204cc35b083206a419240658a4e167423880990896019204cc3f3038a106a032c4b5237d01562188fc1262a1c3c11e8477010601648c58b3714cd00567e882b8802300441c08015077601540a7839a80ab1874427801507760154217801107020df4258879280c3096c8ee40178a8a1bd43418210802b00541c480110702005c96f839b0c0e20dc21880e10a5e0df430889b4802f015421780e10a5e0df42588011070227ac1d2401180c2527403280110776018400b81010749005e239801107761834032806121960e6413a860f04de005c2068055085e04d425a912707121a349ef406180220eec0308389002b01542178015204a0df2030c0110776169430680652792434c2b085d50276026405a80610b1a0dfc368873b11823ff4124861906fa1b3405540618132015400883bb0c1a169403285610baa434c0b5839b27920e94117804904ea0e64417843523f6074c80b8577029201845b18a4b0a7603ec239406188ca1b4439d8a1700c23ff41248309209902d604c8011077618342d280650ac2175441a90d302d623ac1cd93c9074a08bc1f68839016a0df49718169090e2d7c5fa8bff03ea0dac5f240b58a5e1afc5b382a7243d026602a8011077618342d280650ac2175409d842f0a4e1484239814306f900460328011016a0e249e48099074902d630b8055085e11c42098011073618142ba85df051e0aac5e88bd70cba15e2008cf9f04ea0e64032861b002213441c440118bbe019402a8011074a10bc8ea877b0a5e45941be4099a0e60e6a02ac4cd0c8a0152034c4490221019603483bb00ca0df405a838905aa04dc1cd92df013104de03483bb00ca0df424380b507120b541158137106e10c47ff803d25c62cf4910918b181230142c38611180d04de16a806506fa02661d2815f25d501a6032837d090e02d41c482d50bbe1ac42ba87eb0a420e942cb822d1a4a0e0407d861708e61be429d84090736090c3028b6680cb01941cd82d5204a2a241dd406585aa019412f813707010196032819708e6026403483a4813302d41c4843108bd01a616a804f006203ec59a8d2501ae15341dd80990701019605a838905aa0fb4034842f0d620eec12e817d28ca01941d2847321ca2cd20bec2d507da02d41c484b904ba14a413a8399073609fc11590a7070215440be852d08f220142d5883722d6090c589417d916a2244218824280d30fb405a838905aa083c2378837074a011c53684230a9a08b40348473032e0e6c121826304ee09fc544889102fa0eea13bc2d507da0e6c13184cd07020a245998b18832f350c0cb838080d30b541168031009e03ec4f78068841f0fb405a838905aa28a41cd820f08e6214457983a4841f0b541f68a290736098c05a838928d24ae41d282430452083c5598380841f16c42a88289162610745884197816a0e2416a806528d20eec2cb83a4826f02d41c48aaf074a0b548128d3d077502d605a8197002a0df409b8c13070104de16a80b5026e11cc0cb8527002a0df401a90850f061cf43a484710f023eac895820f139e0eea107c40d056600d42ef856d0702155440981cf0b42097c888923127024f0c10783bd208e1d3414b4197816a42fc2174137816a04dc1dd81970702350c1be80150d61065e09b83bb139e0b5209bc0b5254e10bc00a806506f902d61cd933b05a9015635883ba802b11c429084b104ee1214243840300a6105c00a800108e643e4a3a878d032e1e842554053890e1124238852109621dec3c087870f361e847d590f908562afc28184a90956135c003805300aa0f143398643067a4bbc3cb83110a7a187a00ad3b9074a11c42908403090e112425884cd0826105c01a82d5016a0054206813707d902d6209827507321d8c05a816305aa141401a91d30f6d100e25889ad080509e61959454843709e410d84570a02157c2b244a58c260a8483380a91c3201740bf86d88927168429884b521d112461af8932800b001448d448f800a1d52246c0050ff1122e0028e54890b001463b4473800a3722235c0051ad911a60028d6e88c3001473f4451800a38ea14bc005052d11360028e78888f0014733443f800a393221ec0051cc510de0028d62885f00146e9442d800a39ca20dc0051c6d10660028e38881b00146e343f5800a38fa1f9c0051c690fc60028d5e87db00146e743eb800a39b21f2c0051ca10f660028d6487ab001472943c9800a35821e0c0051c850efe0028e46877700146ec43a5800a35221cdc0051b990e660028c788717001471e4389800a37421c0c0051bad0df60028dd486f300147424365800a)) (q (ReplayFast.packedGroup 6 0x1d1c26f4183a44a3d4405383f902a23f2c9a0416ba82205ac3088db882d705ac0c58adb1b6d05ae6aa8335034a065c03c81831b4236d4227816b1b6e1674301826728c219c43e28035247241e46bc416b8352185c22e853b02d506d63f492f2835342246aa41a59b564afc6aa41979f8635520c5c183029e36820c3c32900ba20a20c1c61d282105ae0b58d5482fb061c9a6416b8a5e36d40b581151b4105ae6bc8035257e4dbc6d5415f801a0e920a4d11d0f1e1f643a0403582ae05246c680351b222aac0a08d8a82b7113c2438575223a1e3c3c687d90f76140c283843902c647bc2f6415782ae362c6c781491b1a12c401a87931b21055e01a8d91029236341e4853508ba1fa40b98cfc829335347e683c9207605240b192bf02b60adc6c38357026200d46c88d8b2106045439388c31b0905261e4903b056e00d405480a51e5a003c7da8255022a0aa41eb87f51b164afc01a8d910326361a01acd4d211200d2046c4c50302213201ac08d006a353408cd2bf007e04548a140bd9c323eec05e80a91fd603d2046c2b7011a361c01a8d8f04c20f24308905301c2362c28f8897135102369258d4c806b057c1e482df095e169430680891b0602343468d4d00ea11746c4851f09c600d42038d8a811b360c04685a50c1a17540a48156811b0f242d2860d011a17542eb815f0d52110c844827e811b0f2416f84c70992110c6c285b118c631840469297023236220afc0911a99055e1e482df0c1a055c8298d8a82af133443e80751a9905261e48089088636146318c610ece4cec6c4414189620a4209dd25505bd03d630a82e881670d5c249408782ae14dc355853923be100425e808703c2071a043c1570dd6072c964926480eb2e94059927b010e3f0c23b80f50b4a18342ea884f00e903d6021800d011e02cc93d80d308ee1be47e880c506d2021c07e90d515b602ac00e805f0afe03242a58327063a0f2c31f854503dd02ce7df85d1109e02cc00690891fa2021c7df85cd21e6174422d845d1102010c2ae881f0122435406283690156052400d805f015203245d18315027502ce0628369010e010c006908901fa3f447df85d108b61734879845d1102023c272851f095e174c2a6825521aa207c0488243014e23ec2a186b50a121b6c34180f501661b4c016804b0282054c7828edd166a36920a9c449043905060a08239058a23ba0a0c56f12fa0dc44c840c58282010c9898141001a43542448091103e090c0628617155611744278f4b02e6054c2d282df02be05ac36985f5090e2d741278b5e82d72f7c5d28b6c82d31694388415f91a217ea0a9c141103e003430b884f25ae024486a80c5048612240a485b301521d2c5d288728293003430b884f15564b5c40f80431f7e023c04890d5010e050c79680a505524f1c00d831524e60f5c5d286f91fc2209c06d86f308ee173c03a4143a31e028431e8829023a086401641418b62021c0a085a9029215140a18c290ba9050e0a18140829316a413e86a10bb6050e048932282833f0c01140ab94d63eea011d291004613e430b8f4b08b9008e94880230fde02ac0a0810d032a02442d282b302a6050c15984b10122052422793cf1b29054e2d2800d254a17240db4149801a07cc6d9414382863d2499d8f128287181430b8252828302442d28f0d1e9e04545448488815702ac47f8ee481571694055410d85fa1222055c10d01561fba086c00d247e04340f240ab9fa23b8c9dc8d8680e3482436383d70151008e04880230c4e18e430b845d015615ac03840ab810e02ac21a413b9fc2036a064c82900ba063415a4023810e10d401180ab815600343bb9121247e015c46c810d13be048453540ab8866185c22d406780f236fa011c00d1efe5024221860d010e10d484484cb201600ac9ad80a4801b003405580870b4a1834033852d0ada402c1a58451252204541f5843d07ba1d641ab802313a1019e00680c91f860bb2006c0ab019204ec94881151fa200343f7832305e6019c178814103560bba0a0c13b019202ac7e8800d00ce0bc4179811506464a443f7885910a20a52033cafd00cd04ee055860d109d04ce08a832481570324055828d06f209c494881151fa223b4216836506c20fd4099813b066e51b41ae84b5015646dc23492a504f64cec165413b81563f441b0811506ca4a44216808704e20a3419d8f4701220d7423488510595032605580c902760cdc0a090d525223f440488365085a0d84165813910a23c2c234848f224104ee0648143022a04ec1928195001a106494888ab06b504ee27c8195001a04ea0a1c0c909f23f4400683bf02772bf40ee40c9827603247e88fc30695032609d80c90281019e0c1806681934a440648143032a0034099814881934a4406481439f860faa064c60d25220654006875909f2062c08a814307e610f40b3835701922a0a0a1c195001a050c0ad940908a2147c38f41438c1a4a440ca800d0eb213e40c5814302933f0c228414382ce23720a0c0ab1f860d7209dc0ab02824a447e8842d06c204e409d846922421c9424741419fa213e420984cd001a019a09dc4b1236d02ae08a80ab255104de39d90448203021c0448010815709ec13e80ab036a2a241ea40ab84fa09542448fc3211210f40c983f280ab053c02a8115086e165c05540b58272149c2e240ab8156) (ReplayFast.packedGroup 6 0x154017815900b610fc08a8227088d0276008800d012a0d7401781151fa20d8429380fb020a02741b080fb06ca0b94216809b87ba026a082cfd106c204541b2800d05ca04c42478159096a10b434983dd1fe90276008811506ca00bc00682e5256e0b2c0188170813708bc82188d3013502567e180108117181c4d34067a73e13fc7dd403583c24d240b7813f020a3d42017c0950236355c01780351ab6168403381490116352c1c987d08117025401a8d5b0b42046c6ab81490d1a02746ac84490116354425b843b11721eec2ff891f243a055a0a4c09d012a35642248067006a4a646a584b708761eec48f81570a6e4faa08dc095006a356c2d0808b1aa2096c04e8d5918a6315c033814125de05ac3e2811b14d900be04a80351ab6022c6a8802f008a011c6a7937502d502f63d7930a812f12c405e406780ce07640b54067812a019c01a8d5b013a35640a48d5d0b3a076c8b38d4b012e11bc2a784150f060e447db89c10809076e04a846f006a356c0ec816b0ef6153c20a41d988f6019e04a8149013a356403384b1012a357404e8d59006a1e4c6ad40978116025a0afcb6d03ce4132093c3d1024e06320a4c0950c2202746ac80351ab6022c6a8860725c620320a0c05303b2421205cc1810171027681280951aba022c6a8814f006a02546ad408b806a022c04e90bf1b7902760458035013a28a46e0409d806a022c0a08dc5006a022c23582a10152058c833804b0c2a117428f88bf157d022e85f80951aae05240ed815f0962022c1118035012a316462a8d5d1a9e112430a82a10aa2386407a8245069e07d40ab853b040a02720fac08b054202a40b1906700960e720f9cadd021d076e0af8149011600d404a8c5918aa357422486150542109c054826b0b42354c4fc937302de055a0ecc00103b5057e51480951ab1052604582230bbe15fc07bc5750c02187451540b780a6103a045c095002101363448366806b2b6c01a804d04de022c04b8095016e357201ac035009b01340f9403583b200d40458067012e03dc302809518b20a3c2d185750e82104446287d31aa600043be9085061a05aa07bc08b03e902de0a48d58806b057c30d845b086623fc01a861b26b207646098f9f0116019c11182b3012a0cc419f90d30ac21a8c37392e305d608dc0fa8c591ab20cbc88484b100ba03a405b80f702c622ba0fac0951ab907ce04a8d4e83b3013404a8d4f012a14d430b8c550d4e0f1c48286a70a6a13bc30b83c7012a004440e808882b7088c3548273079a0ffc0fa944e809b185c02681d9012a00446a9808b0d5207cc0ad8273079a0ffca27822303eb4d642d48245069e422a0adc0950116056c6ae41f3812a022c6ae852f0ffe056e5448096809b0254008808b012a35740268f9f0c36088c28f857f0a5e02546ac8173223a056c4dc87890bca1784500404d812a35741b481d9012e090c02682630c0a185c13f8b1683cb4d6c22d41e182de02a4796937d05fd07762a28fa6811740940af808b0af502260448434821b1f340bf83cf0151025e6a88095812a025c08681151b4e0314048807506d2364c0b58fc31b4609747e89089006a191c1518d74821b3f0c04a81151b463f4495f9089007e00d408686471aea3ed412a80b3057a1aba04bc095022a10da04acfd1012a02440ee8fc31b2e057c03a816b018a00d4a1190891ae6096415140959fa200d47e192bf211200fc32380971f6a09540f084b5012a079402d8dc506ae168c39487db0e81079601a92bf1f8642240f08527012e0254357814f1b65025601a8fc3257e42240f08097012a016c81287251b81025601a80970c8e40940ea809483c300d404b80671b5a40943928dba83bb07740ec811883bb3f4455580c504c6508c03a81dd0af6019a0eec03500ea05ac062815f0546422404b41d3845e4ed48ea41c99bc2149c3d241c7845a08bc76441c58d7e184444182490bfa11142d580ef07c105de0bb81b79fa200420dacd5b1c0a349471841ad8d262cbc592836b167105e6117830482ef05dc29993d3035a3cb48d79483039220fc0bc8fca835b1a148f9853302ee146c361902525664caa0d4c347114a0dca0d2c89b14161aca05ec52121b1025e04b845b0c220fc40da8d80812f10cc1f88c5f18ba02f40d28d750446187485f87ff1af614bc6be8173012e13446bf409787e206a4833804b012d06a66c0857f034f18044dc41a5817a352c03a8fbf249635fc12a8d77034a35ec322814f1b0106962d0860726ee19c43e28d7d0f3e40943a08d80817b02f46ba81a51a9601d46bf40bd87e2317c62e819504461ffc29781731afa121c05e82331b0102f615080bc834b35cc2a881a51af60acc303822b0486352c0d3851f0a5e4d2c49092bf1aed069e1f8845d01c2360429387e9035906967e18d4a831704ec9808f98812b35dc78587ee8117022c30685a5218e0b7c47f8035012a12f425d90d7034e45f40988c5d1e1631a204ac08b11fe00d403a8d4b1aae356409a8f0a81170b7c2d284430c1a022403a94091efe022c0528125012a04ec7cc86cd0d5217dc13f80490a8d0256306809508420fa2045d4090a3e0b7c26384af0c1a16942d8804b0316022c47d81978d6a054a0c5c04b001e006c30685a5117a40bc28f8075027610a434686cd0d521dbc2378619014204a40988d571ab2)))) (q (q (q (ReplayFast.packedGroup 6 0x28c17586ed05c6056208ec8cd0de5024e001816f044615fc30e845d0a76147c014817305660cc485f815b02ae0524051811d0152049409382e902520cbc118834f02f6024c84689f502421bcc044868100e105ee017812d02f6380a096c48700d229cc2c38a7081af00c406b41298006028c18d885504d60912093c57f07fe1bb44388158824b000c05182e306be0ba208ec003020a006c0b782230afe187422e853b00520acc198815b02ae052405180a105a20b4c08e8125025e131c26481270216032c08a81470636494c1434127926e25242c48946824b000c1ca810c823b04a41e983970de6082c1978351148228fc2c48a3a820b000c0b782230afe187422e853b05660cc485f802902ae028c0178fbb024a043408e87bd020a0b4c42a8101009202c4184862927d207dc0f88a6d025a11bc09880cb024e03ec6f986311be9041600187bd1f760294111857f0c3a117429d82b3066242fc0ad81570292087c18d866710aa2b6408282d701120484170411d800604940b782230c3a0acc19890bf0052056c0ab811d050e0c240eb862d0c4a18cc44287c300e20bac53a86f2823b040400180a5211a010c090811d005a460c0444125828e04920bdcab11c5d049e0bf817d149a163c53c412580061874092812702de117436f85e3044615fc18485430601049e00183ff014a18740b7845d0a760acc198802902b6055c0a4822304160cbc093808902f63d82093c00302b613240938071075a0d14379417f94fa293c2c28a7a82fb16042c48a4a824b000c1ff8fbb014a05bc30e845d0a7600a40ad815705a204941d48127011205ee2a48308824b000c052815b02ae052411180a3068204141228089009207ac09283b682e3214c1c1838706f62f720b7c0030c3a028ca08416b8a4a1f52034c04f00d1056e001805d02f602920acc1591502293c2c58a7c82b30564526858714a105662c4859314fd055e00181490c3600a40ac817b02ae000c97480a30866000c08090bf02b205bc7cf851f25d2186c11182b3066201d40ad846f083a1be423b816b02624aac879910b0006199c18d84430afe01d4051802f0602091419f868d193a137c3d4878725ea32c20b5c0030c36056c22182230afe4ba420e80b1083e3e7c051866903be480c2ea826f0dbe0c0491e88bb01a9056e058800302b200a48b6822305660cc40b792e9014629b40808ac321a610842a188a90aba056a0acc00300524ba47cf861b0886088c05182b3014a02a42bf801b001e00740ac810d025e10cc19888ff02e21584440816a82e304bc22085d70baa0b4436f830082d7040437c842922fe056e18d8fe1154e036a0acc003014a01740a4861b02af000c22180a302b61954a2786a907fe082c118414980060a740bf80a8811b00a404640f580060a8407a4133805201b4046411b88aa046c50d8495140d046e24b849b13fd044624a8a46820b000c1118fe70b5e18b431d905c817b252449e82c5126d02d602683aa813b08bc6f64095a076000a046d4630005020e41d850c80db02340014065a35e205a02cd29d0005015644a86768053000c0c08015098a006c0be90b7025e051c3e64015a66a000a008c01102ee3f0c0398dee8027040431a820c802304040bb82b706d20d5c07e80111f86279a008c26100523b7a006c59b266d001622484870f0e1e6c3f988988007000c00680108007004c0018011012a019402a8005049a00ba002c003012a11840088115087a004c03280550c0e0054157822b000a099402381890ea60b2414581c480ab00447e88003012a0d2c08a843d00ca004c2b982ed005e03ec84b9042803f02ec06784f0802b05dc080806d0021004e0018013012a06dc1a540138022004c00181151f8610f2009c011002600bc00191211f864224098811b08a23c2c81282ec8027000c009801100060412009cffb0e0e1df47d880111f860a6a001c0111fa20054001802f003e004c09983bf0c0e149c7fd8707108a06742df835b2496122c7c24013803e0054001802f00223f4408a81111f621e1404287830e7a045405a8ffb0912492c00983e4803f0054001802f00223f4408a8447087e074c2264003802a00447e8838f22424224098801f087e11341c584b5235246d43d480031eea123200fc011254a0954890813121120e3c00a8fd100aa016405e801f0cfe1a4c070842c80b30efc1ad81d50831007e2a789c9057a170c00f87c9096a1dfc2078418803f170c3e487cb0efe3eac20784db0a4e0efa00ac011002a0a4c08c4015803e00447e88059005e00541aa8115078200a4303908d211204c405982b6802b04547e883c10c0e492c0a4801480b300bc00f8011022a03ec02c808324960f94009822d1215020e02c8527003e004408a8489022a422435783f280b300bc07d8527013a007c0088fd1022a181c11782b11e223f54308898c803f00447e88115088e10fc00f802f045e3fdc385884b25764afc02d401f80223f4421f8115088e00fc1c792a5086220dc1c6823d00b61c3c23b805907ba020c910801f17f62ff424f8a64822310fc08883c080cb00341ae806508c105262a8873f002504fe3288826823701e41ae41059f86118204ec011020a4234082809d00aa0034017844d022a3f44223843f23aa06ac3c2805b010a4adc7fb8229058104167e8800d013a) (ReplayFast.packedGroup 6 0xc5415480a908ba0fec95f83030506034c36e931d0169034e01480d6802f00a498b92bf01ad002600e80490012005c183807080cf000c080806680e3000c0148209227a07444144017800600a400490a90092007422e87e902aa005c0608071011e0a14103900f105101c60018071273e034c89e40c1800600a40c3407180060404197805f1fba030c27f4017800600a4004801d062e0c5444688288013000c01481012152012400e838d0da21cec44e88c1020a3f544528247068e002408a922704aa04740548285002e000c080908d026242a400e845d0bfe0e3401784ed0dea1ad403881770a2e144421a859b20d2049c07d80c0824f0adc16e81239dd63be40598efe823b00a41c6873b020a007415441158052000c082801d10510416001805f04263eea004c0030052492c36888c1113a1cec0178317068e0d041a688290036489c0048105074e04a2082c6f50d6a04140148e13042a3842082c0c101f637e40a78df681f308bc06f40f78052383424481391bd9035e14187c124b503064a589450936250a021c32d064e063200ec0e101823f44001810100520304846927b09d63f0422a80a71f7e010c03a9025071a4afc14080f708da034c5d280d7020a007489e890f0e7623e443880f8820b000c0148ba524f6029431e8093065a038c98b80f982961922060c003204a41a442d8047084a1154536846f01f2034c098851f071a03047cc82df0b4a07340e0813b025a095425781210d1a0294054913d05160894014802f020a404c3a987ad09be385c1638e0c820b37cc6fa84df000a1ea2060c00300524094834885b008e1094053845501f20e3406086e70db61bb408e8105028e0fec06b82470495041600180290796029c536838d026e102c012828501060c4c8fd9491024d03060018029204a41a40238425014e29b422a80f901a60e3409781150cce227436f86d3262e09a418a808917be057c09181270182134c14181050ed104560018101071a011c2128455014e04bc536847f20d203e481281490a8a1acc0a380d7022a47ea0a4c00300520e34023842508aa029c097902520d203e453680d30196082c37986bb0d8247ec13480d70112051c0ad8121050a0cbc052922706a504be19880f7020b2a1401740f994da00a4308853b071a03e4023916f020a09a207cc00301121194308902f218e14d429d9025071a116c053841f02be056c264847f22de02c431f8129018204b407c8126825b000c014818a825300a41218fd5114a3dca093c003005200bc06082830f8205e44bb40f9800600a481780a7218e107c8b7832f01f2049c9648fd506fd049e01485b101aa0c0c0d282850106296207cc0290b6203e406a8303034a0a140419490824b115487640d7800616ac06b411d8c6616b45ef40f7805203da08ac029020b23e41c240f78626091c9d240f58052071a067c029050502b600180290202118c01e805708a60e3441b832b00fe3e340f680ce8147040410d4029822a000c05680a3054202a40b190670096110c42d8615076a03dc11180291bce32946fb915d145e38b2056c00301460a84054885b005228a404940a3822a02b407b80a327ee37da051c00301ee02b4051802f0052379c71892f50f1a1eec48f8a291c5902b660990bf1f3e147c0568e2f11fe03d2056c0031f3e147c01480a3005e02b47138de3096e4a3c0b393f71be502b60018029014600bc0568a391bc903de9fb8a29000642fc082861d022a00a4051802f1c4e379425a80f71e4638ba082c0030c3a13e407b8115023a1674092816301520a2c0824125800600a408a90bf014600bc0928de302d60ada092c003022a187427c80f7023a167405181af005d04766fc852501e9041600180a3280a00ba07bc003044600a415090670152017427d40f5800600a4051802f1bd245ec6fc40d796da0222050c6930b420d5c39487cf0f6617041ac84dc81270c648a64029800600a40ad861d02de117429d82a1024a0acc19883b5094a088c3e182e7029203d4452800320ce055c08a81f28053000c0ab90bf02de1874082801d0096024c098908d0446056c159833108ba14ec08e81270142003c01480a3036a15fc01780f701ae381a014c1010006056c11182b30662052419790bf0c3a117429d8131211a0474014815707ee11b43348003098e1324038914520fe243c37941278006088c0ad816f0c3a117429d809302624234082804b0afe147c014817302ae028c017831b0c5618b408585af011212bc09380fb025204b469f41299962069c650412799ce351c675411d87fe2b643e14093800618740b7845d0a760acc198815b0446028c017809301f6045408e8c850f850476001861d08ba14ec04980a3005e03ec08a8c850143000c0b78115020a0acc198815b0292088c19780a101f2003c00d814724650286001816f020a006c30e82b30662056c0ab8149021a049c050811d025e0bac26384c9050e41fc446412785d20b9c1188286812704a40a380030c3a024c22e853b0146056c111857f0922049a094c0030c3a05bc22e853b0146056c111815705660cc42bf8093024e0d7c082810d023a02a417383db0f861bb4315862d0b5e022409088df147e161c521411d8006187422e853b0146056c1af800f003642fc014815701420b5c09784c900e2069408e41278006)) (q (ReplayFast.packedGroup 6 0x1f1c001418580523f520c0c0291e8105fe08081fc82fb00a4647417b8052322a02fc05f000505e60148e1082df00a4799416b80523cf20b3c0291c15057e0148ed882b300a46484157805238320a9c0291e7d053e0148f30829700a47974149820210d205dc101017504ee0148f34827300a4154413780523a92097c0291d5504b60148eac825300a474c412780523772092c0290509048e0148280823700a4144411580520902087c029048d03d6014823e80af015c00140e18052090a06bc0291bf5034e0148f08805b040401640a98152000a052c0a50005030e7dd8002815b060400140a1830a000a04ec0291c1d02260148e1280bb00a46f6400b80ba3f4402e914700ba14ec22e85ff000600a4004805d10b61efc29d803d005e05dc0b9841d0a9a002c9278e13021e0072005c03d005e08bc001802900ba05dc0b98009083a00f4092800b020a0ab47ea924f0441017601e802f00121534050845d0bfe017404e80891bf2483410140898142038202ec0290006028422e80090112158c02e841d015a05cc30880c30d72209c18b831521120322061c003005200f47889273174a0322056c1010052002401e8fbf20820224050845d02aa15842ad856300ba107401780f3015a184400940ad8052019431f8071045e3362050c52f00ba115405080030052022401e802f00ba00242b081730f7e158c20e80ad022a030c0698edf0c0a3bfa069c0290186181c3008ee0818700a4061822f1dba26e477040c396a62d7c24c8497149e2cc45bb40ad805209547df88951bed0286001802900ba05cc22a80090112158420e803d005e02846f6809d1bee0e843038b5f112a0452050c0030202017400480a71fb605cc22a851f011215842b1841d007a00bc7df908d249609540988fc3174a11b415b80250d6a013c0568ef5096a0282056c4b702a5028677d8ef501421fba012c0030bfa23ec152844121d6009410586f324ae22ca012c029004a102c18988b2811302b4044407194de194c59880d301ae01c45a74065800601940b940898112185c0148089007a00bc0278ded048603d4004845d0a3e030c3df8df90c0a2462061c1010006155c6408c850b4a1d9c16f8bdf1bea12bc0cb4089805200f40178ded1bd637dc3038a87007a00bc2cb80c280bb011c014845b007a00bc004805d048607e47df80291bda41cc061405d800600a4044800900be3f6c22c845b007a00bc08d85610dc6049c7df8aa1249607fc02e832719b2339c671802519b61f3411781ac80bb040422d80090846197c0aa8129086a3ca4001845b0112002402f8fdb023611642118561024e42340988fbf04aa492c550805d118217fc3748fcf174a0adc53381228253000c22d80890012017c7ed811b08b2108c32f8561024e42340988fbf04aa492c550855b00ba23040aa85ff21ce0adc7e784b302461ba4533411b80060224004805f1fb6116c01e802f01ea046c056c0750231022600180090846197c22c845b014a058c056819b011212bc28584e1025201d4846909f02422db2094c03d005e116428f928f1be902b6001845b084602b40048fbb0be2049c0808fbf211a07c44ee4127807a00bc04e811b968615d4061c6111bf102b6001802902024e7c004865f02aa00f447c8105048607e40fd86d1048e07f42ad8fbf068e119c061863f03ba0ecc34481a91bdd00f60018057086200f405680808223046c50689fd0942284a005c003005205dc0b980090222049c4c08105166e3f54005893e824f000c014817702e6002420e8125020a2cdc7ea8247068e1ae410b823908aa0b0c5084111800605dc0b980090222107408a8125930a260c24a811d8a76261a08ac029020a410459b8fd504a1044601489812082266a087c5750f1e30dc61087010942165205ac15124d50276014809c80e312645ad401da5d64bd471740098052002405a903f08aa007407c8049215201c41c68301020a3f5418090a902220be44df858126a501c632b889d00e102d60018029001214bc29d811d022a0e34121801d01f20c0432b86ed0dbe29b498b8319062e0c5405a92bf174a12240c680a926fa07ba05ac0030052002429d852f023a0e34121801d01f20c0432b8115008e29b49649317062a043c18b86df0dda0ad401487b50126051c2ee827f016a1da2087c003021e03549db80a4823b0494004411580520e34121801d01f2002408a84550dd2485208ac00300520e34017822f0486007407c8301022a4e7c7dd82a9062e4c5c5364115800600a400e80f906020024007805f08524c5c376831505521d2a07cc00327ce4c842bf4009805200741c6802f0012199c47c811515ae03e40148d1319de165c68641158052000c854838d001223e4333866d003a11743f4802f022a344c30b85751a1a1674a02828b1f7644f406882f8822b00a4001838d001223e4333801d08ba1fa4017822f0531002622e86170011044600188c1235e4b8a069c0d31491035e251849d1699034e0888a44816b00a45c2401786a20f0a004c04700520074060838d0012117421488c1002e0a047df8083016a0c543e6925b0052020c140802f0cae1bac36e8a850ed102d698b925a802f04040018029003a030421488c10012005c7dd882904320c5c01693170186023c06b4017800600a4080805f003a002406088c1002e) (ReplayFast.packedGroup 6 0x104c01080251fa24afc7e69089007e04c47da8255008e10cc22d804901223a7c005804b0155012603180e1008e03e401292bf03b2422401080fd009206d408b812b165901260278047004a00fc7da8255257e0764844803d00923d4c0694049807a42f40c98128808f018c01e8413086612ca012c021007a055c01293b9013900960bb805d0042055c01e804700da0092023c17700ba00840ab803d011a009601293c1024d008601e8fc300c6011c02480210ef61e1c209911b25d60272023c03d0826018ca0885ff1f8605640b68089008e03e42ba90db01e2035c09380a303b203f41ab843317d5012601e84130af5011e01e80891a4e05e201ec009007a052c7e18166807b00f40238049015a04dc02a813b1eea05dc0af8163251a001c9c54055a04a011a024c0a5001e011c01e8167012a3ed495f813704aa06940ec4047807a1e6c3c3814f0a424bac55f802f02c6061a01ec1670f52011c0b7803d257e076201ec049029e414401e404982ee02540af92bf026e149c40a81d8808f011c56d814e808f031447f815f21121c9409b403d9fa2057a012c157026a049a00ec1db041900660f381d6802701341d6400b83b217fc004801900260a2c054816300163f1c0a580b3026d00662d08181087243c2009c01326520602009cfc7280a04ea005c12f030241dc1ab89d48013007403a8119001200747df908d00ea006492581ff03b2004c102804708ba002c36d88cf03dd004e7e1801c8017002c0ca8013003a002401e84b3083a492c03a82050ac6029c7ed81730049011e308803d802605cc024803d005e013c00e8fbf04aa01d400980190012153402a804702d50156005803d005e03ec00487bf003a42340988fbf034e00642928069090e2454785866f08de04b41cf93150aea2882024cba50039011e27e8152803b004c00c800b007a00bc004809d01f6149448a846f003a1efc04485751a4a035c0248561084605e42ce8601280a06cc14580a8803b0064009809d001600f4017804f21f21e343dd891f024e1e44042852501f62454237806902b205b4004912500d6035c2c99145056205941034013807a00bc00c8013204a02240ac816d0016002407d8d2501ae14bc2b080548027409400c816d0016065401e800900ea3efc0e38e9f083a4afc0098123102e14bc07992530cce2b2c35c4019807a00bc00c80e1045e011c00e8982808f00f40178019045e0384004841d13010076237803d005e006411780e10016065400481011e2203a40858fdb008e0d444c58423131e161c0418252803300f4017822f00160654004854d01f6410c3868701003a149c0308599056219bc788818500321c3c4c6808388aa037a00cc0090a9a00f4017800b01f6410c03087050f0e1c1c0ce85611f0a00f4017804f20ee4bac00c8e3080c30184005803d005e03ec821870b1096007495d80090ac21814303805b2496379c7188bad00310186005803d005e03ec821870b1096007495d8527001215842ad804900c2020c15881f5015e181c0fb8ad080c3002c01e802f01f6410c385884b003a4aec383819d001215842ad8563032a153456591711056439c02d81490c0e166c12d85bc803b002c01e802f01f6410c38287870012156c2b1819500c22e9408091711596439c0a4882b016200bc05c946b041e16b40e6801c817349cc93a82350f9a02e2080c03d005e002c07d8009015e2cdc49f894b231610744a389410b0e128415840af807a00bc00580fb045e24da041c00b007a00bc11780fb0012069c49b4061801600f401780fb20861c1c0ce80090ac2156c2b1854d010602bc6f18de718f631f4303825b00c241242e18de90d1a14d40c440af801600f401780fb045e06540048fbf211a492c0d3893724e606f47e18ad312fd020e005803d005e03ec821870b109608bc0048563010602bc7df908d2496069c09889371fe62cc47a580de815f002c01e802f01f6410c38287870e1a0f9c11780090ac201240578e290c0e096c03082c91c560a2c0e292eb1c4d02be041800b007a00bc07d90430e0e0674004854d1a2e00242b0805b194a32a40fd4083801600f401780fb20861c2c425870d07ce08bc1ee825903620af4167405581e6004c83f401b803602bc0f940298052020a01ac02900a900460148010803f040400f4003800600a401a40c98052032400141438052000c0808142815700a40558002841f0404344404d82020132086c10d0005083601488290005060e0c1800284174cc400140b98172000a0f2c1e50005082608087e481e704040794207820209b20b9c173000500860148020805700a401540fd820203f2095c02902550816080846c840700a447141fd820214b20fdc10109e907e608080290b2107de01488f883eb00a442041f38c7a000a09ec0290279038e01480e283e300a447341ed8202151a0f5c0290f8106f601481bc83cf0f2c00141e1820216ea0efc1010b710776080858283b70b7c00141178052045a0ecc0290911075e014887683ab0ebc00141d38a2e000a074c0e9000507469cf8002839b3e1c00141c7a35e000a0e0c88d000506de8b18002836b00a49ea41afa19a000a0d6d04b000506ae9ad800283531de400141a7805241020d2c8970005066e08083e8832f04042a2418b820213fa053c0a7000506260808478830f))) (q (q (ReplayFast.packedGroup 6 0x7ca002c6070c0a17fc03a847100aa015c0528c8318fe37dc6fc9409005616940ed851f1bea0e842578053000a10543d1858d095102e60049303035603c42f781fd00de07ca03ac05f00ea015c0598039008e0414322820c810f00e404340978072011a03ac03500bf23fc0208075032a05dc0078e2900aa329c7168ca31952015c0e880390166011c08281af00a6017c6558e0480eb025c005807502ee3f4404e4097832a16c40208055274203c203ac07500ae02940b1840f0ef61e6c45040898b62010203ac5b1032a01d4020805480eb03c414580698b62010443a815680ab00fc027806900a9016671493b91c59015603a8059001200d402a93031efd015602a8e2880eb016401a8e2a80b31334004808926064932027c04f007e37d401990f90f220214035403f806640940bb80751bf1008e02c8010801f055422e8535001d00660488040801f00fc00c800927ae055431b800f08ba025c011853b06260c84513894101f6320204bc2f713a60bd44e2836b06ea278c3738a08801f0104652816d00124f5c0aa8019140a180c01f800f026202e40198c9b195a025c8128c9e8173002464b4019803200fe02b803903350066004800f27ae0554189832105ea0bec00c804501b606fc513401980124f5c189832105ea0bec00c8a2701b600fc64d8471192d00667e88c9b02ee0c4c18f80e102da00242388d2919e21484114811c801f00249eb831f06260bd405c8fd12686036400780450072029407081b9192e00642388c9a803305b40aa8a050032260a05cc00927ae0c4c19082f505f6036406e8a270071022671593b91c5d021e059804680c7018c90e885b010d017e01d805e80c706a40bb80410052049407e81731c422aa42438b8a80bf037c02640419f860464044804100124c0c25940418112002405c930308b6116437480f901824af47e9924b00823f440a2801b03e6017c0648315144e018c90a919b2912036a05cc08900124c0c74f4089a57a010402b80f103a202247e9804100ae029403081d11fa24094844818c814f00cc86c4089841a07c410c80bb008d01b6069804d8172011a01ac00926062222014c2552552002409e8029009a02246528ca91c5201b401a8177030638b46538ca31c62168c0a0406d801204f4044804d1c52329c6518029014201b46f38e3100b2168c0a08e2c80db01340448e290a4e06546548009027a00a40f582550142379c0368e2d02b612c4022830726ca051c058806700660404089840680cf015c0698066814312d48d0813502c646dc02b80a481130134004813d014200d40bb825b0b42055c0bd817d011102860268009027a096c2d0815702f605f40058057014a058c8d08203002a02260a0809c809b00a40f582550d562704183815d07660ec41f7804c8103083c1054061863203b407381e1008e07a40fc401f82b6029c1974019858a278a008c13302ee00440b08ddf01fe006402b80a502c6007c812800901f22b044ab85751c5637e48d08de8803f015c0dd80a48033004400f8061003203d407d81571bc6385c0d887330ff6022200cc011003e018407d817702c2377c29381571c2e0f7400c4061989200240bb8ddf1be637bc15b8df1067212d407290d90d1a23c428f8df70412185c81186f6803f00240bb801102c2377c07f801f147a03ec6f982b71be20ce425a847121b22ae424e84a7157605d4562401f802200240bb81611bbe03fc00f8ab500c2289c0508a830102067c2978abc810305846ef8df31bde0adc6f8847101ca2ae4068808080c305dc0b08ddf069a0094548401f81c60402008c0ff02ee12e400f852903fa1d74081801101f6018406593bd019a2074014812514a503360b68c93019a0f745304061803e004407d81fd0a5203fc8a88197021a042c2e7810900c203aa085c0ff003e004407d8529021504361b18c490fe903ae0bb80ea821705dc014812501fa03ae5298b8d171203ac51384a106a22e42084c4b90eba20840fe4011897214a43ae81fd02ee32044108010820712e400f85290eba07f40bb903d020603ec640881d0021040e81e8109253e07f49de80ff020614a425c8a63147a29840d18d3b0021042629484f309721454365845c820f04fc98b915081ff03fc083801e81d702840759204820f4a1c0049302803f12e402b80f10a52071c0e8875d0072041c069801f004e062a083d30f01e207f42f7805703a200e40f88046820714ac81e84f308ea1b3c14f40ff81fe378c1ab8e1682030d24513401982ee24cc00c894e81ff05dc07a82011bdd03d629381771bbe05840a640f3862e0c5409c40f180ae030a017c049104600ba031c063021d038603180f48097018c070402f809600ba024c049005d011e023802e81bf042401740d781fe00ba069c107005d02e611d802e80f701ec017407780ee00ba059c103005d00de01b802e807300e4017403b807600ba02bc057005d02be22a8110815b1bbc0b440a384ae217a04cc69900790256129800a811b0264005401b8162006a00bc667002d00d601a8028811300947fb40838a421f52040c68d02e101fe08680fc80fb410c0054075804a4a8a035c0251f2100ae0bb802a80d341cc0054061a46e05b202ad1c30015012e02b807e8093015c040404780ae01f2012c22f001500866f08df1026a387a005c063007a) (ReplayFast.packedGroup 6 0x44004801300b2388a008c0130012010471180551c52008c005c0a11bcd000e00181950032002c00f83dd002e010400181950032002c00f83dd0072015c0ac8025005a004400d4025804e002c01c8019003a025c014802501a900a6009800b004e007404b80f10432000c0ca8019003e0f7400b8057014a074401c800f0012058408f815b035a229402680db02363ef4276836c804b198c887401d8072035c03340178026015c052803901e2003c004861715b6116c00d802b03da00b407b8219003a4aac240807b002e0b8200fc0130016015c052803901e200640048003032a0f6c0ec801f0c2e031456d845b003600b410c801d2556120406b806700f62b641f1401f8032002c02b803901e2000c0ca801f0c22010400880ca803f006402d81d904b6018c045400b8006065400c800b07ba01bc30b8c290082002470a80650119006600492bf003e0064005804b045e009430b856928fe2622012c01f0032012c0058003032a0f6c0178029004a010c01a4025803e006402583db00160aec04a822f0012009401b858706fe262c0c888ac804b006400f804b00164afc01280190016007c117804b00060f7c1b485b10d522b5c4c886d30c9a4b3c4c987030ce61fc404f404386060e8c1f1819903420b6c04780bc806b010c005402f80160afc161898c8053235c00540258052033c46b401980ae02940e8803901e2007c0018195003200940a38035008e00bc05d403580ae02940e880f1020a07c401a8114803303c400783030032011404b81050229011602b80a503a203c40ee802fa8a20864812820c804b004c0128057014a074401c80f1003e4afc0078009000606541ed890101a60064a288adb019e523a00cc03900ae218c13c8018804b00e4310830b004a02c40a3815b00ce0352012c30b0d4a188c02b80a50072007c95f8003032a0f6c10583ab019e018456d81f2803f4afc0018195003e0194017893f01d2289c1a68024808725ec16289ca806f002c4c782c5146500d68128092805f0024981801f87b600dc0148307008a003c001819500ae03c4036802f0086074400c801f027202ac0f88035043214bc023881101de02ec05f80710cca14bc0578051038604fc3ad401f80ae02940e880f1001e002400181950c2240940db801b28a201840608097119a3eb200cc05703a2007c00c40438026015c052800906564f94021820c805f004c02b80a503a203c4022800f001200bc02493e503e2010e9969025008500de004861703ca0c1c35487f7028e020496d40318026387c0468e288033015c064820c800700647e880130032017c004853b11fe01cc01880131932000c6f081771c42387c29092eb01061e240b18845016a205470a40318026002400c805f1c3e14ec0bb8e21096232641ed805701e202cc0438031014a05cc0e5821303aa148424387b7026205445f1884507723852018c0571146029200cc01906d200c403a804e8063004c00c8031001237c46f980f1006e00149d08df70c2e2b6c0b983a1142100de00c800b00ba00c601b8fde80330064005805700622b6c015805c8063010402e401980fa01dc04d80190062013c009851f0082024404c80a300fe3be2051c013006601fc76782290aa6028a04cc099014e14bc0c78ed0814f004ca0740998a5e3bf203fc4b1014d00c600980190136147c00480771dda3bcc2978eef096202a40188ef10d2651843e58fab2112280c26d40318152002400c8ef300fa01dc0488ecd013201fc01882291ce2073c3a280c703c60dac05b40a9809e01f200cc07d009e02a403e861100ee116c03f80410032076c0048ecd04520f6c0d5804b014a25f41b789d702420f8a054c07d009e01dc03e809b0a3e01fc0548333002601040488ecf04520d5c05bc04b12f902a602081db095e029e01980a70706101a04dc07d00124c1a03ec07d0026026c0208df28137026c0208df6813701040048c7f190637c400880b71be901f603b809b00ae0024052816300fa37c400884711bea179c8c688a080fb015c03e409b8026015c6f9807d95b600aa03bcdef00eb0314020406f8012256a012c0251301018e0208124806b015c01c802d04320832009c0630016018c03a801301720232009c07700c602e47e18075002604c4555806f00b60f74008803500fa1cd443d40758026057403b806301f600f40048aab0a6a01cc7e1809b1c2901ce00482cd08b901be0ae8012806b018c555808d1c59004e01a8063155601d40748a27069a004c014802512ed004e03a8063006a03a45138343062a0c6c0808fc31556030c0678501008a01cc009903d00360372009c00f08fa22cc0a4806f09ce004a039c063006a03a4513834d062a0c5c18d8139041a0704054807328a201bc2a085e881873f0c555812480eb01d405cc06301f601de7e18035009e018a03ac00900c64c0c49f406581f6013a01ac03500c72aac004806500ea018a032c05701e2030c07490530a6a116405c807700ca032e10680ab0193086443140c38a6a03c402b81d1014a2aac020845d08b201940b980c3019e00ec0308047017207c2061c029134224e424e899e80cb11745558029008207f42f7910d01e601cc0328107024a496a060c0570ad205fc01d8046811f039c513404f8012013c6f8402b8186029401b808f1f6a050c03081db0242)) (q (ReplayFast.packedGroup 4 0x6699d802e801f056c0018019002223fc56d800e8003008c23880050002105c3bd879b275d0006011800500020e72007c06d0036003a017c0090006008c47f8adb0056001401e817d02f602742388053104a0e7200ec0390036048400e804c801b076c24380ad008d0016004800311fe2b6c01580490012000c30b8adb02e623fc0158ad71bea017463f8c83005e11c400283a100a6011420a81410dce0032011c163002d00861458010803300240e8401780120292008c00301e1002602b8003803200240018023007d000e004852f02ee006481280170906000a004c011001247543c28085006601aa008c0110b62010400880090cfa009a001c1d30022002402780230052008401284b50896000c2ce82d8804724ec0044017802e00440048023004a015499f844b0b3a27ea00bc177009d002600c80110b62005c07d800880330224008c0190021002600480308027004c03440218026002401040598012255a02ac009039101460098078809b00240098480801f003c0ef40038006413a025c0091c4501260048df0808f000c4f2404580062ffa021c0131c5500de0098e28806b004c0048e1e805f004c6f9402d8026389a014c0091bc1009e0048e20804b0024712401f8012326200cc0090c2e256a00bc0090026015470f40118082) (q (ReplayFast.packedGroup 3 0x40108003000a0054812800700b200f402580250052181c2258a8c800f00240008005000600540bb800d000e002c6fb400d8012000c002801502ee01740508126800f4e840084005800e00140108001013a009c43a8e2c800f000402040058002008c0018005009612c422493cd11410016001802311421edc3dc877d0f1618bc84240038002008401a8013006d0006004800315ae2b6c47f802b02e60004028802d001a010a000c0090046005c00188ff15b600ac0028001003e009c25888a1073a22bc3db8007004a1c840ed928d003a00a2000c009000623fc56d802b000a02840008ca11bca0064701803b001d) (ReplayFast.packedGroup 0 0x80410012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29404 : (runProg 6 (evenMask 217) (s29404,get4 s29404 0) p29404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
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
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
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
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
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
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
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
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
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
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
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
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s29404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3980 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z929,(R (R Z4870 u8 8) u72 72),Z929,Z929⟩,⟨(R u128 Z1648 128),(R Z5757 u36 36),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u52 Z2860 52),(R Z6953 u6 6),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R Z190 u72 72),Z4218,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1143 u85 85),Z5051,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2164 u108 108),(R Z6042 u6 6),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z3142 121),Z7161,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z596,Z4622,Z596,Z596⟩,⟨(R Z1330 u10 10),Z5228,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2401,Z6452,Z2401,Z2401⟩,⟨Z3326,Z7502,Z3326,Z3326⟩⟩,⟨⟨Z765,(R (R (R Z4789 u8 8) u36 36) u72 72),Z765,Z765⟩,⟨Z1515,Z5431,Z1515,Z1515⟩,⟨(R u52 Z2648 52),Z6777,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z982 91),(R (R Z4889 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1754,Z5791,Z1754,Z1754⟩,⟨(R u121 Z2930 121),(R Z6996 u6 6),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z343,Z4292,Z343,Z343⟩,⟨Z1184,Z5096,Z1184,Z1184⟩,⟨(R u44 Z2235 44),(R Z6084 u6 6),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3193,Z7318,Z3193,Z3193⟩⟩,⟨⟨Z648,Z4696,Z648,Z648⟩,⟨(R u91 Z1385 91),Z5338,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2436 44),Z6525,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3443,Z7559,Z3443,Z3443⟩⟩,⟨⟨Z789,(R (R Z4806 u8 8) u72 72),Z789,Z789⟩,⟨Z1540,Z5479,Z1540,Z1540⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6819,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4048 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1037 u116 116),Z4917,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1901 101),Z5841,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2946,Z7068,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z491 74),Z4366,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1214,Z5133,Z1214,Z1214⟩,⟨(R u101 Z2313 101),Z6162,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u128 Z3246 128),Z7386,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z699,(R (R Z4742 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1422 91),(R Z5376 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2519 121),Z6682,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3517,Z7685,Z3517,Z3517⟩⟩,⟨⟨Z819,(R (R Z4826 u8 8) u72 72),Z819,Z819⟩,⟨(R u27 Z1566 27),Z5535,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2778 u38 38),Z6875,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3763⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4132,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u21 Z1104 21),Z4991,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z2086 u33 33),Z5970,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u121 Z2981 121),Z7108,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z512,Z4526,Z512,Z512⟩,⟨Z1242,Z5181,Z1242,Z1242⟩,⟨Z2356,Z6326,Z2356,Z2356⟩,⟨(R u128 Z3303 128),Z7432,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨Z721,(R (R Z4769 u8 8) u72 72),Z721,Z721⟩,⟨(R Z1495 u85 85),Z5394,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2586,Z6733,Z2586,Z2586⟩,⟨Z3572,Z7766,Z3572,Z3572⟩⟩,⟨⟨Z901,(R (R Z4848 u8 8) u72 72),Z901,Z901⟩,⟨(R Z1628 u64 64),Z5606,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2808,(R Z6922 u6 6),Z2808,Z2808⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3988 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z933,(R (R Z4874 u8 8) u72 72),Z933,Z933⟩,⟨(R u128 Z1652 128),(R Z5765 u36 36),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z6971 u6 6),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4238,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1147,Z5067,Z1147,Z1147⟩,⟨(R u44 (R u35 Z2179 35) 44),(R Z6048 u6 6),(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,⟨(R u121 Z3150 121),Z7293,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z608,Z4638,Z608,Z608⟩,⟨Z1351,Z5287,Z1351,Z1351⟩,⟨Z2411,Z6474,Z2411,Z2411⟩,⟨Z3353,Z7510,Z3353,Z3353⟩⟩,⟨⟨Z771,(R (R Z4793 u8 8) u72 72),Z771,Z771⟩,⟨Z1520,Z5445,Z1520,Z1520⟩,⟨(R u52 Z2654 52),Z6783,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4020 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1001,(R (R Z4893 u8 8) u72 72),Z1001,Z1001⟩,⟨(R Z1763 u102 102),Z5802,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2934 121),(R Z7024 u6 6),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4302,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1196 u85 85),Z5101,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z6092 u6 6),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u128 Z3199 128),Z7338,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z665,Z4716,Z665,Z665⟩,⟨(R u91 Z1390 91),Z5354,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u104 Z2463 104),Z6550,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3449,Z7638,Z3449,Z3449⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4810 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1547,Z5487,Z1547,Z1547⟩,⟨(R u101 Z2734 101),Z6827,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1041 u116 116),Z4945,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 (R u35 Z1969 35) 37),Z5863,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨(R u57 Z2951 57),Z7076,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z497 74),Z4404,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1224 u8 8),Z5144,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2322 101),Z6246,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u128 Z3291 128),Z7399,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z4747 u8 8) u72 72),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1426 91),(R Z5380 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2532 121),(R Z6713 u6 6),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3524,Z7695,Z3524,Z3524⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4832 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1584 91),(R Z5546 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2783,(R Z6886 u6 6),Z2783,Z2783⟩,Z3813⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4156,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1113,Z5021,Z1113,Z1113⟩,⟨(R u121 Z2102 121),Z6010,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7116,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4556 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1252 u72 72),Z5187,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2362,Z6342,Z2362,Z2362⟩,⟨(R u128 Z3307 128),Z7441,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨Z733,(R (R Z4776 u8 8) u72 72),Z733,Z733⟩,⟨Z1500,Z5400,Z1500,Z1500⟩,⟨(R Z2590 u116 116),Z6742,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3596,Z7846,Z3596,Z3596⟩⟩,⟨⟨Z910,(R (R Z4853 u8 8) u72 72),Z910,Z910⟩,⟨(R Z1632 u64 64),(R Z5663 u36 36),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2827,(R Z6930 u6 6),Z2827,Z2827⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3996 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z964 91),(R (R Z4879 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5776 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u128 (R u104 Z2893 104) 128),(R Z6979 u6 6),(R u128 (R u104 Z2893 104) 128),(R u128 (R u104 Z2893 104) 128)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4254,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1158,Z5076,Z1158,Z1158⟩,⟨(R (R Z2220 u99 99) u108 108),(R Z6056 u6 6),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨Z3175,Z7301,Z3175,Z3175⟩⟩,⟨⟨Z637,Z4662,Z637,Z637⟩,⟨(R u27 Z1377 27),Z5318,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2424,Z6486,Z2424,Z2424⟩,⟨Z3382,Z7519,Z3382,Z3382⟩⟩,⟨⟨Z775,(R (R Z4797 u8 8) u72 72),Z775,Z775⟩,⟨Z1531,Z5451,Z1531,Z1531⟩,⟨(R u52 Z2662 52),Z6791,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4028 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1016,(R (R Z4897 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u104 Z1857 104),Z5811,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2938 121),(R Z7034 u6 6),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4324,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1200 u85 85),Z5116,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2278 37),(R Z6096 u6 6),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3204,Z7350,Z3204,Z3204⟩⟩,⟨⟨Z671,Z4732,Z671,Z671⟩,⟨(R u27 Z1395 27),Z5364,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u104 Z2470 104),Z6562,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3470,Z7647,Z3470,Z3470⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4815 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1551,Z5500,Z1551,Z1551⟩,⟨Z2753,Z6836,Z2753,Z2753⟩,Z3747⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z4096,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4949,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1973 37),Z5872,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2973 121),Z7083,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4456,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1228,(R Z5154 u36 36),Z1228,Z1228⟩,⟨Z2342,Z6276,Z2342,Z2342⟩,⟨(R u128 Z3295 128),Z7406,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R u74 Z709 74),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1430 91),Z5385,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u52 Z2554 52),(R Z6719 u6 6),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3546,Z7724,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4838 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1591 91),Z5555,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2792,(R Z6891 u6 6),Z2792,Z2792⟩,Z3818⟩⟩,⟨⟨⟨Z176,Z4178,Z176,Z176⟩,⟨Z1135,Z5031,Z1135,Z1135⟩,⟨(R u44 Z2128 44),Z6022,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7125,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4580 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5202,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2377 u102 102),Z6362,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u128 Z3311 128),Z7450,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨Z753,(R (R Z4781 u8 8) u72 72),Z753,Z753⟩,⟨Z1504,Z5408,Z1504,Z1504⟩,⟨Z2594,Z6764,Z2594,Z2594⟩,Z3614⟩,⟨⟨Z916,(R (R (R Z4860 u8 8) u36 36) u72 72),Z916,Z916⟩,⟨Z1640,Z5675,Z1640,Z1640⟩,⟨Z2839,(R Z6936 u6 6),Z2839,Z2839⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4004 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z973 91),(R (R Z4884 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z5784 u36 36),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u128 Z2900 128),(R Z6987 u6 6),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4276 u36 36),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1180,Z5085,Z1180,Z1180⟩,⟨(R u44 Z2227 44),(R Z6064 u6 6),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z3181 u64 64),Z7308,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z643 u5 5),Z4680,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1381 91),Z5325,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2432 u103 103),Z6521,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3388,Z7552,Z3388,Z3388⟩⟩,⟨⟨Z780,(R (R Z4802 u8 8) u72 72),Z780,Z780⟩,⟨Z1536,(R Z5469 u36 36),Z1536,Z1536⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6801,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3666⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4040 u8 8) u72 72),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1027,(R (R Z4901 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u37 Z1885 37),Z5820,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2942 121),Z7058,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4348,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1206,Z5129,Z1206,Z1206⟩,⟨(R u101 Z2304 101),Z6130,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3234 u64 64),Z7359,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z687,(R (R Z4736 u8 8) u72 72),Z687,Z687⟩,⟨(R u27 Z1401 27),Z5371,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u128 Z2477 128),Z6663,(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3489,Z7675,Z3489,Z3489⟩⟩,⟨⟨Z809,(R (R Z4821 u8 8) u72 72),Z809,Z809⟩,⟨(R u27 Z1558 27),Z5514,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2768,Z6846,Z2768,Z2768⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4112,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1097 21),Z4960,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R Z5956 u6 6),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2977 121),Z7090,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4486,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1234,Z5165,Z1234,Z1234⟩,⟨(R Z2351 u38 38),Z6304,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u128 Z3299 128),Z7424,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4764 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1470,Z5389,Z1470,Z1470⟩,⟨Z2574,(R Z6726 u6 6),Z2574,Z2574⟩,⟨Z3563,Z7756,Z3563,Z3563⟩⟩,⟨⟨Z883,(R (R Z4844 u8 8) u72 72),Z883,Z883⟩,⟨(R u91 Z1598 91),Z5584,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2803 u102 102),(R Z6899 u6 6),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3824⟩⟩,⟨⟨⟨Z183,Z4198,Z183,Z183⟩,⟨Z1139,Z5042,Z1139,Z1139⟩,⟨Z2160,(R Z6032 u6 6),Z2160,Z2160⟩,⟨(R u121 Z3132 121),Z7134,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z565,Z4608,Z565,Z565⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5215,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2382,Z6393,Z2382,Z2382⟩,⟨(R u128 Z3315 128),Z7477,(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩,⟨⟨Z760,(R (R Z4785 u8 8) u72 72),Z760,Z760⟩,⟨Z1509,Z5413,Z1509,Z1509⟩,⟨(R (R Z2641 u99 99) u116 116),Z6769,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3620⟩,⟨⟨Z922,(R (R (R Z4865 u8 8) u36 36) u72 72),Z922,Z922⟩,⟨Z1644,Z5705,Z1644,Z1644⟩,⟨(R Z2855 u103 103),(R Z6944 u6 6),(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3982 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z930,(R (R Z4871 u8 8) u72 72),Z930,Z930⟩,⟨Z1649,(R Z5758 u36 36),Z1649,Z1649⟩,⟨Z2863,(R Z6954 u6 6),Z2863,Z2863⟩⟩,⟨⟨(R Z192 u72 72),Z4222,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1144 u85 85),Z5061,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2170,(R Z6043 u6 6),Z2170,Z2170⟩,⟨(R u121 Z3143 121),Z7164,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z602 74),Z4624,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u74 Z1345 74),Z5279,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2403,Z6454,Z2403,Z2403⟩,⟨Z3339,Z7506,Z3339,Z3339⟩⟩,⟨⟨Z766,(R (R Z4790 u8 8) u72 72),Z766,Z766⟩,⟨Z1516,Z5432,Z1516,Z1516⟩,⟨(R u52 Z2649 52),Z6779,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4014 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z985,(R (R Z4890 u8 8) u72 72),Z985,Z985⟩,⟨(R Z1760 u102 102),Z5793,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2931 121),(R Z6998 u6 6),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z347 u72 72),Z4296,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1193,Z5097,Z1193,Z1193⟩,⟨(R u44 Z2236 44),(R Z6089 u6 6),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u128 Z3195 128),Z7332,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z654,Z4700,Z654,Z654⟩,⟨(R u91 Z1387 91),(R Z5342 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2439,Z6526,Z2439,Z2439⟩,⟨Z3445,Z7564,Z3445,Z3445⟩⟩,⟨⟨Z793,(R (R Z4807 u8 8) u72 72),Z793,Z793⟩,⟨Z1543,Z5481,Z1543,Z1543⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6823,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4054,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1038 u116 116),Z4918,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1902 101),Z5853,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2947 57),Z7070,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z492 74),Z4392,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1216,Z5134,Z1216,Z1216⟩,⟨(R u101 Z2316 101),Z6164,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u128 Z3247 128),Z7389,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z701,(R (R Z4743 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1423 91),(R Z5377 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2523 121),Z6701,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3519,Z7691,Z3519,Z3519⟩⟩,⟨⟨Z822,(R (R Z4827 u8 8) u72 72),Z822,Z822⟩,⟨(R u27 Z1571 27),(R Z5543 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2779 u38 38),Z6876,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3799⟩⟩,⟨⟨⟨Z141,Z4144,Z141,Z141⟩,⟨Z1106,Z4995,Z1106,Z1106⟩,⟨(R u121 Z2093 121),Z5972,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2982 121),Z7112,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4536,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1245,Z5183,Z1245,Z1245⟩,⟨Z2358,Z6328,Z2358,Z2358⟩,⟨(R u128 Z3304 128),Z7434,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z724,(R (R Z4770 u8 8) u72 72),Z724,Z724⟩,⟨Z1496,Z5397,Z1496,Z1496⟩,⟨Z2587,Z6736,Z2587,Z2587⟩,⟨Z3579,Z7834,Z3579,Z3579⟩⟩,⟨⟨Z904,(R (R Z4850 u8 8) u72 72),Z904,Z904⟩,⟨(R Z1629 u64 64),Z5625,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2811,(R Z6926 u6 6),Z2811,Z2811⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3990 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z934,(R (R Z4875 u8 8) u72 72),Z934,Z934⟩,⟨Z1653,(R Z5771 u36 36),Z1653,Z1653⟩,⟨(R u128 Z2887 128),(R Z6972 u6 6),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4242,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1148,Z5072,Z1148,Z1148⟩,⟨Z2209,(R Z6053 u6 6),Z2209,Z2209⟩,⟨Z3155,Z7295,Z3155,Z3155⟩⟩,⟨⟨(R Z616 u108 108),Z4640,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u74 Z1352 74),Z5288,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2412,Z6482,Z2412,Z2412⟩,⟨Z3355,Z7512,Z3355,Z3355⟩⟩,⟨⟨Z772,(R (R Z4794 u8 8) u72 72),Z772,Z772⟩,⟨Z1524,Z5446,Z1524,Z1524⟩,⟨(R u52 Z2656 52),Z6787,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4022 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z1002 52),(R (R Z4894 u8 8) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),Z5805,(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,⟨(R u121 Z2935 121),(R Z7025 u6 6),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z352 u103 103),Z4304,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1197 u85 85),Z5111,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6093 u6 6),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u128 Z3200 128),Z7340,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z666,Z4720,Z666,Z666⟩,⟨(R u91 Z1391 91),Z5357,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u128 Z2464 128),Z6558,(R u128 Z2464 128),(R u128 Z2464 128)⟩,⟨Z3456,Z7640,Z3456,Z3456⟩⟩,⟨⟨Z800,(R (R Z4811 u8 8) u72 72),Z800,Z800⟩,⟨Z1548,Z5488,Z1548,Z1548⟩,⟨(R u101 Z2738 101),Z6829,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3743⟩⟩,⟨⟨⟨Z88,Z4090,Z88,Z88⟩,⟨(R u21 Z1044 21),Z4946,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 (R u35 Z1970 35) 37),Z5864,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u57 Z2952 57),Z7077,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z498 74),Z4406,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1225 u8 8),Z5146,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2325,Z6248,Z2325,Z2325⟩,⟨(R u128 Z3292 128),Z7400,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z705,(R (R Z4748 u8 8) u72 72),Z705,Z705⟩,⟨(R u91 Z1427 91),(R Z5381 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2537,(R Z6715 u6 6),Z2537,Z2537⟩,⟨Z3525,Z7718,Z3525,Z3525⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4834 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1585 91),(R Z5548 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2784,(R Z6887 u6 6),Z2784,Z2784⟩,Z3814⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4160,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1132,Z5022,Z1132,Z1132⟩,⟨(R u121 Z2106 121),Z6012,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7118,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4560 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1253 u72 72),Z5190,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2368,Z6344,Z2368,Z2368⟩,⟨(R u128 Z3308 128),Z7442,(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨Z739,(R (R Z4777 u8 8) u72 72),Z739,Z739⟩,⟨Z1501,Z5403,Z1501,Z1501⟩,⟨(R Z2591 u116 116),Z6743,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3602⟩,⟨⟨Z911,(R (R Z4855 u8 8) u72 72),Z911,Z911⟩,⟨Z1634,(R Z5667 u36 36),Z1634,Z1634⟩,⟨Z2829,(R Z6932 u6 6),Z2829,Z2829⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3998 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z967 91),(R (R Z4880 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1712,(R Z5779 u36 36),Z1712,Z1712⟩,⟨(R u128 Z2894 128),(R Z6980 u6 6),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4256,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u21 Z1160 21),(R Z5078 u36 36),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2221 u99 99) u108 108),(R Z6058 u6 6),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨Z3178,Z7302,Z3178,Z3178⟩⟩,⟨⟨(R Z639 u5 5),Z4664,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1378 91),Z5321,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2427,Z6488,Z2427,Z2427⟩,⟨Z3384,Z7520,Z3384,Z3384⟩⟩,⟨⟨Z776,(R (R Z4798 u8 8) u72 72),Z776,Z776⟩,⟨Z1533,Z5452,Z1533,Z1533⟩,⟨(R u52 Z2665 52),Z6794,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4032 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,(R (R Z4898 u8 8) u72 72),Z1018,Z1018⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z5814,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R u121 Z2939 121),Z7053,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4326,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1201,Z5125,Z1201,Z1201⟩,⟨(R u37 Z2284 37),Z6106,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3209,Z7351,Z3209,Z3209⟩⟩,⟨⟨Z674,(R (R Z4733 u8 8) u72 72),Z674,Z674⟩,⟨(R u27 Z1396 27),Z5365,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u128 Z2471 128),Z6564,(R u128 Z2471 128),(R u128 Z2471 128)⟩,⟨Z3471,Z7649,Z3471,Z3471⟩⟩,⟨⟨Z804,(R (R (R Z4816 u8 8) u36 36) u72 72),Z804,Z804⟩,⟨Z1552,Z5506,Z1552,Z1552⟩,⟨Z2758,Z6837,Z2758,Z2758⟩,Z3749⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z4104,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4954,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1974 37),(R Z5953 u6 6),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2974 121),Z7084,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4470,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1229,(R Z5155 u36 36),Z1229,Z1229⟩,⟨Z2345,Z6282,Z2345,Z2345⟩,⟨(R u128 Z3296 128),Z7408,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z4759 u8 8) u72 72),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1446,Z5386,Z1446,Z1446⟩,⟨(R u52 Z2557 52),(R Z6720 u6 6),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3547,Z7725,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4840 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1592 91),Z5556,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2797,(R Z6895 u6 6),Z2797,Z2797⟩,Z3820⟩⟩,⟨⟨⟨Z177,Z4180,Z177,Z177⟩,⟨Z1136,Z5032,Z1136,Z1136⟩,⟨Z2148,(R Z6029 u6 6),Z2148,Z2148⟩,⟨(R u57 Z3106 57),Z7126,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4592,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5208,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2379 u102 102),Z6364,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u128 Z3312 128),Z7451,(R u128 Z3312 128),(R u128 Z3312 128)⟩⟩,⟨⟨Z755,(R (R Z4782 u8 8) u72 72),Z755,Z755⟩,⟨Z1505,Z5409,Z1505,Z1505⟩,⟨(R u52 (R u35 Z2597 35) 52),Z6765,(R u52 (R u35 Z2597 35) 52),(R u52 (R u35 Z2597 35) 52)⟩,Z3615⟩,⟨⟨Z918,(R (R (R Z4861 u8 8) u36 36) u72 72),Z918,Z918⟩,⟨(R u128 Z1641 128),Z5677,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2841,(R Z6940 u6 6),Z2841,Z2841⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4006 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z977 91),(R (R Z4886 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z5786 u36 36),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u104 Z2901 104),(R Z6989 u6 6),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4278,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1181,Z5086,Z1181,Z1181⟩,⟨(R u44 Z2229 44),(R Z6078 u6 6),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z3184 u64 64),Z7309,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z644 u5 5),Z4684,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1382 91),(R Z5330 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2433 u103 103),Z6522,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3390,Z7554,Z3390,Z3390⟩⟩,⟨⟨Z783,(R (R (R Z4803 u8 8) u36 36) u72 72),Z783,Z783⟩,⟨Z1537,(R Z5470 u36 36),Z1537,Z1537⟩,⟨Z2700,Z6803,Z2700,Z2700⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4042 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,Z4905,Z1029,Z1029⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z5828,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u121 Z2943 121),Z7062,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z486 74),Z4354,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1208,Z5130,Z1208,Z1208⟩,⟨(R u101 Z2307 101),Z6146,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u128 Z3239 128),Z7360,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),(R (R Z4737 u8 8) u72 72),(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨(R u27 Z1402 27),(R Z5373 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u128 (R u104 Z2481 104) 128),Z6665,(R u128 (R u104 Z2481 104) 128),(R u128 (R u104 Z2481 104) 128)⟩,⟨Z3491,Z7676,Z3491,Z3491⟩⟩,⟨⟨Z813,(R (R Z4822 u8 8) u72 72),Z813,Z813⟩,⟨(R u27 Z1560 27),Z5521,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2771,Z6869,Z2771,Z2771⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4114,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1099 21),Z4962,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z5958,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2978 121),Z7092,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4502,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1236,Z5171,Z1236,Z1236⟩,⟨(R Z2353 u38 38),Z6308,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u128 Z3300 128),Z7428,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4765 u8 8) u72 72),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1476,Z5390,Z1476,Z1476⟩,⟨Z2577,(R Z6728 u6 6),Z2577,Z2577⟩,⟨Z3564,Z7757,Z3564,Z3564⟩⟩,⟨⟨Z894,(R (R Z4845 u8 8) u72 72),Z894,Z894⟩,⟨Z1606,Z5586,Z1606,Z1606⟩,⟨(R Z2804 u102 102),(R Z6917 u6 6),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3825⟩⟩,⟨⟨⟨Z187,Z4202,Z187,Z187⟩,⟨Z1140,Z5043,Z1140,Z1140⟩,⟨(R u74 Z2161 74),(R Z6038 u6 6),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z3136 121),Z7135,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4610,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5216,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2388,Z6394,Z2388,Z2388⟩,⟨(R u128 Z3316 128),Z7480,(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨Z761,(R (R Z4786 u8 8) u72 72),Z761,Z761⟩,⟨Z1510,(R Z5421 u36 36),Z1510,Z1510⟩,⟨(R Z2642 u116 116),Z6773,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3632⟩,⟨⟨Z924,(R (R (R Z4867 u8 8) u36 36) u72 72),Z924,Z924⟩,⟨(R u128 Z1645 128),(R Z5709 u36 36),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R Z2856 u103 103),(R Z6947 u6 6),(R Z2856 u103 103),(R Z2856 u103 103)⟩,(R (R Z3974 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3984 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z931,(R (R Z4872 u8 8) u72 72),Z931,Z931⟩,⟨(R u128 Z1650 128),(R Z5763 u36 36),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u52 Z2866 52),(R Z6956 u6 6),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R Z193 u72 72),Z4226,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1145 u85 85),Z5065,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 (R u35 Z2172 35) 44),(R Z6044 u6 6),(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,⟨(R u121 Z3144 121),Z7165,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z603 74),Z4632,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u74 Z1347 74),Z5282,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2404,Z6470,Z2404,Z2404⟩,⟨Z3351,Z7507,Z3351,Z3351⟩⟩,⟨⟨Z768,(R (R Z4791 u8 8) u72 72),Z768,Z768⟩,⟨Z1518,Z5441,Z1518,Z1518⟩,⟨(R u52 Z2651 52),Z6781,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4016 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,(R (R Z4891 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1761 u102 102),Z5796,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2932 121),(R Z6999 u6 6),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4298,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1194,Z5098,Z1194,Z1194⟩,⟨(R u44 Z2239 44),(R Z6090 u6 6),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u128 Z3197 128),Z7333,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z657,Z4708,Z657,Z657⟩,⟨(R u91 Z1388 91),Z5350,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2442 44),Z6528,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3446,Z7633,Z3446,Z3446⟩⟩,⟨⟨Z796,(R (R Z4808 u8 8) u72 72),Z796,Z796⟩,⟨Z1544,Z5482,Z1544,Z1544⟩,⟨(R u101 Z2729 101),Z6824,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3726⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4062,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1039 u116 116),Z4943,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1903 101),Z5854,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2949 57),Z7071,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z495 74),Z4396,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1219,Z5135,Z1219,Z1219⟩,⟨(R u101 Z2317 101),Z6234,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3251,Z7390,Z3251,Z3251⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4744 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1424 91),(R Z5378 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2525 121),Z6702,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3521,Z7692,Z3521,Z3521⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4829 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1572 27),(R Z5544 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2780,Z6881,Z2780,Z2780⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4150 u36 36),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1108,(R Z5002 u36 36),Z1108,Z1108⟩,⟨(R u121 Z2096 121),Z5974,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7113,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4540,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1250 u72 72),Z5184,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2359,Z6338,Z2359,Z2359⟩,⟨(R u128 Z3305 128),Z7438,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z726,(R (R Z4773 u8 8) u72 72),Z726,Z726⟩,⟨(R Z1498 u85 85),Z5398,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2588 u116 116),Z6737,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3589,Z7835,Z3589,Z3589⟩⟩,⟨⟨Z906,(R (R Z4851 u8 8) u72 72),Z906,Z906⟩,⟨(R Z1630 u64 64),Z5628,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2815,(R Z6927 u6 6),Z2815,Z2815⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z3992 u8 8) u72 72),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z935,(R (R Z4876 u8 8) u72 72),Z935,Z935⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5774 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u104 Z2888 104),(R Z6976 u6 6),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z294 u72 72),Z4246,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 Z1151 21),Z5073,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2217 u99 99) u108 108),(R Z6054 u6 6),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨Z3158,Z7296,Z3158,Z3158⟩⟩,⟨⟨Z618,Z4644,Z618,Z618⟩,⟨(R u74 Z1353 74),Z5291,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2415,Z6484,Z2415,Z2415⟩,⟨Z3357,Z7516,Z3357,Z3357⟩⟩,⟨⟨Z773,(R (R Z4795 u8 8) u72 72),Z773,Z773⟩,⟨Z1525,Z5447,Z1525,Z1525⟩,⟨(R u52 Z2658 52),Z6788,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4024 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 Z1005 52),(R (R Z4895 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),Z5807,(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,⟨(R u121 Z2936 121),(R Z7028 u6 6),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z429 u10 10),Z4314,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1198 u85 85),Z5112,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6094 u6 6),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z3201,Z7341,Z3201,Z3201⟩⟩,⟨⟨Z669,Z4724,Z669,Z669⟩,⟨(R u91 Z1392 91),Z5358,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2465,Z6560,Z2465,Z2465⟩,⟨Z3458,Z7641,Z3458,Z3458⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4812 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1549,Z5493,Z1549,Z1549⟩,⟨(R u101 Z2740 101),Z6833,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4092,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4947,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z5866,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u57 Z2953 57),Z7079,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z499 74),Z4412,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1226 u8 8),(R Z5152 u36 36),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2329,Z6254,Z2329,Z2329⟩,⟨(R u128 Z3293 128),Z7401,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z707,(R (R Z4752 u8 8) u72 72),Z707,Z707⟩,⟨(R u91 Z1428 91),Z5382,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2541,(R Z6716 u6 6),Z2541,Z2541⟩,⟨Z3538,Z7720,Z3538,Z3538⟩⟩,⟨⟨Z830,(R (R Z4835 u8 8) u72 72),Z830,Z830⟩,⟨(R u91 Z1586 91),(R Z5549 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2786,(R Z6889 u6 6),Z2786,Z2786⟩,Z3816⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4170,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1133,Z5026,Z1133,Z1133⟩,⟨Z2112,Z6018,Z2112,Z2112⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7122,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4568 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5192,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2374,Z6354,Z2374,Z2374⟩,⟨(R u128 Z3309 128),Z7447,(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z751,(R (R Z4778 u8 8) u72 72),Z751,Z751⟩,⟨Z1502,Z5404,Z1502,Z1502⟩,⟨Z2592,Z6745,Z2592,Z2592⟩,Z3603⟩,⟨⟨Z913,(R (R Z4856 u8 8) u72 72),Z913,Z913⟩,⟨Z1635,(R Z5670 u36 36),Z1635,Z1635⟩,⟨Z2832,(R Z6934 u6 6),Z2832,Z2832⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4000 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z970 91),(R (R Z4882 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z5780 u36 36),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u104 Z2895 104),(R Z6982 u6 6),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z300,Z4258,Z300,Z300⟩,⟨(R u21 Z1164 21),Z5083,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2224 44),(R Z6060 u6 6),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R Z3179 u64 64),Z7304,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z640 u5 5),Z4666,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1379 91),Z5322,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2429 u103 103),Z6514,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3385,Z7526,Z3385,Z3385⟩⟩,⟨⟨Z777,(R (R Z4799 u8 8) u72 72),Z777,Z777⟩,⟨Z1534,Z5456,Z1534,Z1534⟩,⟨(R u52 (R Z2668 u36 36) 52),Z6795,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4036 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1021,(R (R Z4899 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u37 Z1879 37),Z5815,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2940 121),Z7056,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4330 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1202,Z5127,Z1202,Z1202⟩,⟨(R u37 Z2285 37),Z6114,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3211,Z7356,Z3211,Z3211⟩⟩,⟨⟨Z675,(R (R Z4734 u8 8) u72 72),Z675,Z675⟩,⟨(R u27 Z1399 27),Z5367,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u128 (R u104 Z2475 104) 128),Z6654,(R u128 (R u104 Z2475 104) 128),(R u128 (R u104 Z2475 104) 128)⟩,⟨Z3472,Z7650,Z3472,Z3472⟩⟩,⟨⟨Z806,(R (R Z4819 u8 8) u72 72),Z806,Z806⟩,⟨Z1553,Z5508,Z1553,Z1553⟩,⟨Z2764,Z6843,Z2764,Z2764⟩,Z3750⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z4108,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1095,Z4957,Z1095,Z1095⟩,⟨(R u104 Z2054 104),(R Z5954 u6 6),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2975 121),Z7085,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z506 74),Z4478,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1231,Z5159,Z1231,Z1231⟩,⟨Z2348,Z6294,Z2348,Z2348⟩,⟨(R u128 Z3297 128),Z7409,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨Z712,(R (R Z4761 u8 8) u72 72),Z712,Z712⟩,⟨Z1447,Z5387,Z1447,Z1447⟩,⟨Z2560,(R Z6721 u6 6),Z2560,Z2560⟩,⟨Z3550,Z7730,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4842 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1596 91),Z5570,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2800 u102 102),(R Z6896 u6 6),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3821⟩⟩,⟨⟨⟨Z181,Z4190,Z181,Z181⟩,⟨Z1137,Z5033,Z1137,Z1137⟩,⟨(R u74 Z2150 74),(R Z6030 u6 6),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z3112 57),Z7131,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4596,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5212 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2380 u102 102),Z6390,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u128 Z3313 128),Z7474,(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨Z758,(R (R Z4783 u8 8) u72 72),Z758,Z758⟩,⟨Z1507,Z5410,Z1507,Z1507⟩,⟨(R u52 (R u35 Z2600 35) 52),Z6767,(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩,Z3616⟩,⟨⟨Z920,(R (R (R Z4862 u8 8) u36 36) u72 72),Z920,Z920⟩,⟨(R u128 Z1642 128),Z5683,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨Z2850,(R Z6941 u6 6),Z2850,Z2850⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4008 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z979 91),(R (R Z4887 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1752,(R Z5787 u36 36),Z1752,Z1752⟩,⟨(R u128 (R u104 Z2905 104) 128),(R Z6990 u6 6),(R u128 (R u104 Z2905 104) 128),(R u128 (R u104 Z2905 104) 128)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4286,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1182,Z5087,Z1182,Z1182⟩,⟨(R u44 Z2230 44),(R Z6080 u6 6),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u128 Z3188 128),Z7314,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z645,Z4688,Z645,Z645⟩,⟨(R u91 Z1383 91),Z5331,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2434 u103 103),Z6523,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3408,Z7555,Z3408,Z3408⟩⟩,⟨⟨Z784,(R (R Z4804 u8 8) u72 72),Z784,Z784⟩,⟨Z1538,Z5473,Z1538,Z1538⟩,⟨(R u37 Z2703 37),Z6804,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4044 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,Z4909,Z1032,Z1032⟩,⟨(R u101 Z1898 101),Z5829,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2944 121),Z7065,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4356,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1210,Z5131,Z1210,Z1210⟩,⟨(R u101 Z2310 101),Z6150,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u128 Z3240 128),Z7383,(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4740 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1404 27),(R Z5374 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u57 Z2499 57),Z6668,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3495,Z7679,Z3495,Z3495⟩⟩,⟨⟨Z815,(R (R Z4823 u8 8) u72 72),Z815,Z815⟩,⟨(R u27 Z1564 27),Z5525,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2776 u38 38),Z6871,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4122,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1100 21),Z4963,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z5966,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2979 121),Z7093,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4506,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1238,Z5172,Z1238,Z1238⟩,⟨(R Z2354 u38 38),Z6310,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u128 Z3301 128),Z7429,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨(R u74 Z716 74),(R (R Z4766 u8 8) u72 72),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1483,Z5392,Z1483,Z1483⟩,⟨Z2584,(R Z6729 u6 6),Z2584,Z2584⟩,⟨Z3566,Z7760,Z3566,Z3566⟩⟩,⟨⟨Z896,(R (R Z4846 u8 8) u72 72),Z896,Z896⟩,⟨Z1620,Z5587,Z1620,Z1620⟩,⟨(R Z2805 u102 102),(R Z6920 u6 6),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3827⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4206,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1141,Z5047,Z1141,Z1141⟩,⟨(R u74 Z2162 74),(R Z6040 u6 6),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z3137 121),Z7158,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 Z592 74),Z4614,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1328 u10 10),Z5221,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2389,Z6396,Z2389,Z2389⟩,⟨Z3317,Z7481,Z3317,Z3317⟩⟩,⟨⟨Z763,(R (R Z4787 u8 8) u72 72),Z763,Z763⟩,⟨Z1511,Z5426,Z1511,Z1511⟩,⟨(R (R Z2644 u99 99) u116 116),Z6774,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3633⟩,⟨⟨Z925,(R (R Z4868 u8 8) u72 72),Z925,Z925⟩,⟨Z1646,(R Z5714 u36 36),Z1646,Z1646⟩,⟨(R Z2857 u103 103),(R Z6948 u6 6),(R Z2857 u103 103),(R Z2857 u103 103)⟩,(R (R Z3976 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3986 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z932,(R (R Z4873 u8 8) u72 72),Z932,Z932⟩,⟨(R u128 Z1651 128),(R Z5764 u36 36),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u52 Z2872 52),(R Z6957 u6 6),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4230,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1146 u85 85),Z5066,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 (R u35 Z2175 35) 44),(R Z6046 u6 6),(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,⟨(R u121 Z3149 121),Z7170,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4636,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u74 Z1350 74),Z5286,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2407,Z6472,Z2407,Z2407⟩,⟨Z3352,Z7509,Z3352,Z3352⟩⟩,⟨⟨Z770,(R (R Z4792 u8 8) u72 72),Z770,Z770⟩,⟨Z1519,Z5443,Z1519,Z1519⟩,⟨(R u52 Z2652 52),Z6782,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4018 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z995,(R (R Z4892 u8 8) u72 72),Z995,Z995⟩,⟨Z1762,Z5799,Z1762,Z1762⟩,⟨(R u121 Z2933 121),(R Z7022 u6 6),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4300,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1195 u85 85),Z5099,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2242 44),(R Z6091 u6 6),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u128 Z3198 128),Z7337,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z660,Z4712,Z660,Z660⟩,⟨(R u91 Z1389 91),(R Z5353 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2448 44),Z6546,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3447,Z7637,Z3447,Z3447⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4809 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1546,Z5485,Z1546,Z1546⟩,⟨(R u101 Z2732 101),Z6826,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3729⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4078,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1040 u116 116),Z4944,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5857,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u57 Z2950 57),Z7072,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z496 74),Z4402,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R Z1222 u8 8),Z5136,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2320 101),Z6236,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3263,Z7395,Z3263,Z3263⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4746 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1425 91),(R Z5379 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2529 121),Z6704,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3522,Z7694,Z3522,Z3522⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4831 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1580 91),(R Z5545 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2781,(R Z6885 u6 6),Z2781,Z2781⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4152 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1110,(R Z5016 u36 36),Z1110,Z1110⟩,⟨(R u121 Z2100 121),Z5982,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7115,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4546,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1251 u72 72),Z5185,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2361,Z6340,Z2361,Z2361⟩,⟨(R u128 Z3306 128),Z7439,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z728,(R (R Z4775 u8 8) u72 72),Z728,Z728⟩,⟨(R Z1499 u85 85),Z5399,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2589 u116 116),Z6738,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3591,Z7840,Z3591,Z3591⟩⟩,⟨⟨Z908,(R (R Z4852 u8 8) u72 72),Z908,Z908⟩,⟨(R Z1631 u64 64),Z5661,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2824,(R Z6929 u6 6),Z2824,Z2824⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3994 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z941 27),(R (R Z4878 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5775 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2889,(R Z6977 u6 6),Z2889,Z2889⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4250,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u21 Z1152 21),Z5074,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2219 u108 108),(R Z6055 u6 6),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3166,Z7297,Z3166,Z3166⟩⟩,⟨⟨Z621,Z4652,Z621,Z621⟩,⟨Z1355,(R Z5317 u36 36),Z1355,Z1355⟩,⟨Z2418,Z6485,Z2418,Z2418⟩,⟨Z3359,Z7517,Z3359,Z3359⟩⟩,⟨⟨Z774,(R (R Z4796 u8 8) u72 72),Z774,Z774⟩,⟨Z1527,Z5448,Z1527,Z1527⟩,⟨(R u52 Z2660 52),Z6790,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3649⟩⟩,⟨⟨⟨Z35,(R (R Z4026 u8 8) u72 72),Z35,Z35⟩,⟨(R u52 Z1008 52),(R (R Z4896 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z5808,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,⟨(R u121 Z2937 121),(R Z7029 u6 6),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4320,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1199,Z5115,Z1199,Z1199⟩,⟨Z2276,(R Z6095 u6 6),Z2276,Z2276⟩,⟨Z3202,Z7347,Z3202,Z3202⟩⟩,⟨⟨Z670,Z4730,Z670,Z670⟩,⟨(R u91 Z1393 91),Z5361,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u128 (R u104 Z2469 104) 128),Z6561,(R u128 (R u104 Z2469 104) 128),(R u128 (R u104 Z2469 104) 128)⟩,⟨Z3469,Z7646,Z3469,Z3469⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4814 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1550,Z5499,Z1550,Z1550⟩,⟨(R Z2748 u85 85),Z6834,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3746⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z4094,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4948,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1972 37),Z5869,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2955 57),Z7080,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z500 74),Z4448,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R Z1227 u8 8),(R Z5153 u36 36),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2341,Z6274,Z2341,Z2341⟩,⟨(R u128 Z3294 128),Z7405,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4757 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1429 91),Z5383,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u52 Z2553 52),(R Z6717 u6 6),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3545,Z7721,Z3545,Z3545⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4836 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1590 91),(R Z5550 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2788,(R Z6890 u6 6),Z2788,Z2788⟩,Z3817⟩⟩,⟨⟨⟨Z175,Z4176,Z175,Z175⟩,⟨Z1134,Z5029,Z1134,Z1134⟩,⟨Z2117,Z6021,Z2117,Z2117⟩,⟨Z3052,Z7123,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z554 91),(R Z4572 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5199,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2376 u102 102),Z6356,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u128 Z3310 128),Z7448,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z752,(R (R Z4780 u8 8) u72 72),Z752,Z752⟩,⟨Z1503,Z5405,Z1503,Z1503⟩,⟨(R Z2593 u116 116),Z6746,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3613⟩,⟨⟨Z914,(R (R Z4857 u8 8) u72 72),Z914,Z914⟩,⟨(R u128 Z1636 128),Z5674,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2836,(R Z6935 u6 6),Z2836,Z2836⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4002 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z971 91),(R (R Z4883 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z5783 u36 36),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u128 (R u104 Z2899 104) 128),(R Z6986 u6 6),(R u128 (R u104 Z2899 104) 128),(R u128 (R u104 Z2899 104) 128)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4264,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1173,Z5084,Z1173,Z1173⟩,⟨(R u44 Z2226 44),(R Z6062 u6 6),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z3180 u64 64),Z7305,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z642 u5 5),Z4676,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1380 91),Z5323,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2430 u103 103),Z6516,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3386,Z7528,Z3386,Z3386⟩⟩,⟨⟨Z778,(R (R Z4801 u8 8) u72 72),Z778,Z778⟩,⟨Z1535,Z5462,Z1535,Z1535⟩,⟨(R u52 (R Z2670 u36 36) 52),Z6800,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4038 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1026,(R (R Z4900 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u37 Z1880 37),Z5818,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2941 121),Z7057,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4336,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1205,(R Z5128 u36 36),Z1205,Z1205⟩,⟨(R u37 Z2291 37),Z6122,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3233 u64 64),Z7357,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z681,(R (R Z4735 u8 8) u72 72),Z681,Z681⟩,⟨(R u27 Z1400 27),Z5370,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u104 Z2476 104),Z6656,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3475,Z7673,Z3475,Z3475⟩⟩,⟨⟨Z807,(R (R Z4820 u8 8) u72 72),Z807,Z807⟩,⟨(R u27 Z1554 27),(R Z5511 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2766,Z6845,Z2766,Z2766⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4110,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1096 21),Z4958,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),(R Z5955 u6 6),(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨(R u121 Z2976 121),Z7089,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z507 74),Z4480,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1232,Z5162,Z1232,Z1232⟩,⟨(R Z2350 u38 38),Z6302,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u128 Z3298 128),Z7423,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z713,(R (R Z4762 u8 8) u72 72),Z713,Z713⟩,⟨(R u21 Z1455 21),Z5388,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2573,(R Z6725 u6 6),Z2573,Z2573⟩,⟨Z3551,Z7754,Z3551,Z3551⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4843 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1597 91),Z5577,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2802 u102 102),(R Z6898 u6 6),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3823⟩⟩,⟨⟨⟨Z182,Z4194,Z182,Z182⟩,⟨Z1138,Z5039,Z1138,Z1138⟩,⟨(R u74 Z2152 74),(R Z6031 u6 6),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z3118 57),Z7132,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z560,Z4600,Z560,Z560⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5214,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2381 u102 102),Z6392,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u128 Z3314 128),Z7476,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨Z759,(R (R Z4784 u8 8) u72 72),Z759,Z759⟩,⟨Z1508,Z5412,Z1508,Z1508⟩,⟨Z2633,Z6768,Z2633,Z2633⟩,Z3619⟩,⟨⟨Z921,(R (R (R Z4863 u8 8) u36 36) u72 72),Z921,Z921⟩,⟨Z1643,Z5700,Z1643,Z1643⟩,⟨(R Z2853 u103 103),(R Z6943 u6 6),(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z980 91),(R (R Z4888 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1753,Z5789,Z1753,Z1753⟩,⟨(R u57 Z2929 57),(R Z6995 u6 6),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z326 u5 5),Z4288,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1183,(R Z5092 u36 36),Z1183,Z1183⟩,⟨(R u44 Z2233 44),(R Z6082 u6 6),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3192,Z7317,Z3192,Z3192⟩⟩,⟨⟨Z647,Z4692,Z647,Z647⟩,⟨(R u91 Z1384 91),Z5334,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2435,Z6524,Z2435,Z2435⟩,⟨Z3441,Z7558,Z3441,Z3441⟩⟩,⟨⟨Z787,(R (R Z4805 u8 8) u72 72),Z787,Z787⟩,⟨Z1539,Z5478,Z1539,Z1539⟩,⟨(R u37 Z2706 37),Z6818,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3697⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4046 u8 8) u72 72),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1036,Z4916,Z1036,Z1036⟩,⟨(R u101 Z1899 101),Z5837,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2945 121),Z7066,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z489 74),Z4364,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1212,Z5132,Z1212,Z1212⟩,⟨(R u101 Z2311 101),Z6158,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u128 Z3245 128),Z7385,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u74 Z698 74),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1421 91),(R Z5375 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2516 121),Z6680,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3496,Z7680,Z3496,Z3496⟩⟩,⟨⟨Z816,(R (R Z4824 u8 8) u72 72),Z816,Z816⟩,⟨(R u27 Z1565 27),(R Z5532 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2777 u38 38),Z6872,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1102 21),Z4964,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z5968,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 Z2980 121),Z7107,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4522,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1240,Z5177,Z1240,Z1240⟩,⟨(R Z2355 u38 38),Z6312,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u128 Z3302 128),Z7431,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨Z717,(R (R Z4768 u8 8) u72 72),Z717,Z717⟩,⟨(R Z1494 u85 85),Z5393,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2585,Z6732,Z2585,Z2585⟩,⟨Z3570,Z7761,Z3570,Z3570⟩⟩,⟨⟨Z898,(R (R Z4847 u8 8) u72 72),Z898,Z898⟩,⟨Z1623,Z5596,Z1623,Z1623⟩,⟨Z2806,(R Z6921 u6 6),Z2806,Z2806⟩,Z3840⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4210,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1142 u85 85),Z5048,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u74 Z2163 74),(R Z6041 u6 6),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z3138 121),Z7160,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4616,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1329,Z5223,Z1329,Z1329⟩,⟨Z2392,Z6450,Z2392,Z2392⟩,⟨Z3321,Z7486,Z3321,Z3321⟩⟩,⟨⟨Z764,(R (R Z4788 u8 8) u72 72),Z764,Z764⟩,⟨Z1513,Z5427,Z1513,Z1513⟩,⟨(R (R Z2645 u99 99) u116 116),Z6776,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3635⟩,⟨⟨Z927,(R (R Z4869 u8 8) u72 72),Z927,Z927⟩,⟨(R u128 Z1647 128),Z5728,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2859,(R Z6949 u6 6),Z2859,Z2859⟩,(R (R Z3978 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29404 ok29404)
