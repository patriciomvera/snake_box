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
private def s43325 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 846766896207855652) (lf 57349)) (node (lf 55528894308389) (lf 125355869110316) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557171361) (lf 9298239971626505338924) (lf 106115557171361) (lf 106115557171361)) (node (lf 69826572574823) (lf 1071964475467087940) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 110512261243017) (lf 3482023) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094009381) (lf 139653010145376) (lf 4094009381) (lf 4094009381)) (node (lf 14698586323) (lf 9150666041026793046100) (lf 14698586323) (lf 14698586323)) (node (lf 16712114357) (lf 6936714436824497684488) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671546515) (lf 1080971124630487086) (lf 10671546515) (lf 10671546515)) (node (lf 12685058213) (lf 900822190524940316) (lf 12685058213) (lf 12685058213)) (node (lf 123709890977949) (lf 98415418261512) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104127525053) (lf 846753702068322316) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719763613) (lf 92369177608216) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311901) (lf 9371810772940340330536) (lf 68723839311901) (lf 68723839311901)) (node (lf 1062975421309026468) (lf 1071955127135223822) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 9482770504547611443392) (lf 6936696432321592819738) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1335431) (lf 3342661) (lf 8781713118765142343716) (lf 1335431)) (node (lf 125905424130181) (lf 105565196386356) (lf 125905424130181) (lf 125905424130181)) (node (lf 1459221260487139332) (lf 8412670162993851039802) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 9372026984762366017742) (lf 135805658841182) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 94568470126724) (lf 3539327) (lf 94568470126724) (lf 94568470126724)) (node (lf 103915460010125) (lf 7822176175558769311768) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443416773) (lf 9150612004428334268512) (lf 16443416773) (lf 16443416773)) (node (lf 2023639) (lf 8781532959386884407304) (lf 2023639) (lf 2023639))) (node (node (lf 101715631349897) (lf 1008913531800387648) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023615) (lf 9371954881531346681884) (lf 2023615) (lf 2023615)) (node (lf 69825364418591) (lf 806229005090111500) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153061709118619838) (lf 8781713105571002810380) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 105014166282395) (lf 105563585773596) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021021) (lf 8486466136592473571368) (lf 139100906021021) (lf 139100906021021)) (node (lf 7584145449) (lf 1112479278651703328) (lf 7584145449) (lf 7584145449)) (node (lf 3178765) (lf 8707709964190497603610) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 9445804925813288452156) (lf 13221568645)) (node (lf 11745419427) (lf 126456722931776) (lf 11745419427) (lf 11745419427)) (node (lf 876623) (lf 9298167925027583557696) (lf 876623) (lf 876623)) (node (lf 16175194349) (lf 8117197971152999383048) (lf 16175194349) (lf 16175194349))) (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (node (lf 131404458745999) (lf 7896161310237346398232) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120967253) (lf 9298276032309361573990) (lf 8120967253) (lf 8120967253)) (node (lf 16980599019) (lf 7231763265011608305676) (lf 16980599019) (lf 16980599019))) (node (node (lf 837756402579759250) (lf 1026937276360065108) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622837) (lf 7895981169550786134046) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313249) (lf 1062926485121556492) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889590849) (lf 8707583856803861233678) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 53330676293661) (lf 116558836432926) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564735) (lf 9150666016837537234984) (lf 1564735) (lf 1564735)) (node (lf 15906726115) (lf 846775147242684452) (lf 15906726115) (lf 15906726115)) (node (lf 3326235) (lf 9445795899922336022554) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10134560903) (lf 3228009) (lf 9445804943405474496604) (lf 10134560903)) (node (lf 101166412513416) (lf 125358553464916) (lf 101166412513416) (lf 101166412513416)) (node (lf 7449731087) (lf 1080989268317175908) (lf 7449731087) (lf 7449731087)) (node (lf 2056371) (lf 6051225685288554807304) (lf 2056371) (lf 2056371))) (node (node (lf 14295441541) (lf 1026927927893983260) (lf 14295441541) (lf 14295441541)) (node (lf 1466419) (lf 8264898035527627112476) (lf 1466419) (lf 1466419)) (node (lf 16846119067) (lf 693629112828510216) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672658419772) (lf 6936696424625011425292) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10478164998020239958042) (lf 1135030264486920288) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325083) (lf 9297942731852075089960) (lf 12819325083) (lf 12819325083)) (node (lf 1876069) (lf 1112477078420455438) (lf 1876069) (lf 1876069)) (node (lf 141304358904033) (lf 8117450176030667472910) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 123708011454617) (lf 117659019165736) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325087) (lf 954873083708735532) (lf 12819325087) (lf 12819325087)) (node (lf 132507057873125) (lf 135802303266876) (lf 132507057873125) (lf 132507057873125)) (node (lf 3211569) (lf 882793494203629600) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 90119) (lf 3244349) (lf 8117450188125295378468) (lf 90119)) (node (lf 88255274378863047984037892) (lf 138550008840236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 1117002670428586030) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 69826438291503) (lf 120958292312156) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7379454317793297612932) (lf 3252619) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7315365933) (lf 136354877866086) (lf 7315365933) (lf 7315365933)) (node (lf 14698569875) (lf 8486511197877514797142) (lf 14698569875) (lf 14698569875)) (node (lf 16443547861) (lf 8707601867903835865096) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429642887) (lf 954870335466537012) (lf 14429642887) (lf 14429642887)) (node (lf 9002857885867424759972) (lf 1026930676673052700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103322218709) (lf 1062924286836965384) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513899808129212) (lf 8117450174931155845132) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121508719730829) (lf 116558433779736) (lf 121508719730829) (lf 121508719730829)) (node (lf 95507501207548606221221916) (lf 1080973873006903336) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1892455) (lf 806232304564568090) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 8707583863400931000346) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3260743) (lf 8707746011679214305340) (lf 1597603)) (node (lf 8412526040113757855906) (lf 116560715481146) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 954873085387358340) (lf 9298276008120105762874) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1974385) (lf 1071986465699643500) (lf 1974385) (lf 1974385))) (node (node (lf 94568470126724) (lf 13087473688) (lf 94568470126724) (lf 94568470126724)) (node (lf 1062952877763625100) (lf 9371702677753190219800) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 778327) (lf 9371981940512506298464) (lf 778327) (lf 778327)) (node (lf 141303956283577) (lf 8781641045777941495816) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 32437673631771) (lf 1135014321366990912) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361316282518) (lf 8855473069064303984668) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664121374) (lf 720652914179440652) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023841401) (lf 6936669404126758780942) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 105014032031887) (lf 123155772080156) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557073053) (lf 8412724196293774934056) (lf 106115557073053) (lf 106115557073053)) (node (lf 8120999977) (lf 1112492472791433248) (lf 8120999977) (lf 8120999977)) (node (lf 3293453) (lf 882790195668746266) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1351813) (lf 3277149) (lf 9445723865418042146884) (lf 1351813)) (node (lf 15503515783) (lf 139650862661696) (lf 15503515783) (lf 15503515783)) (node (lf 1794255) (lf 9372026958916594040896) (lf 1794255) (lf 1794255)) (node (lf 111830139851395718072385586) (lf 9445363544462503018504) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1728659) (lf 109964250251288) (lf 1728659) (lf 1728659)) (node (lf 4362461225) (lf 9150548914451132366872) (lf 4362461225) (lf 4362461225)) (node (lf 1549304248956272724) (lf 9372081028500401651824) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 17114816731) (lf 8781289767206029213708) (lf 17114816731) (lf 17114816731))) (node (node (lf 981886983952621714) (lf 1008923970718318603) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416524441) (lf 1008916278297755678) (lf 12416524441) (lf 12416524441)) (node (lf 141302345474209) (lf 1071933684510515212) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926621089889) (lf 7231862345302922264590) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 10625756967207516225564) (lf 126454441230366) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523358271) (lf 9372062974519473537064) (lf 8523358271) (lf 8523358271)) (node (lf 16846282987) (lf 98417297309732) (lf 16846282987) (lf 16846282987)) (node (lf 3178785) (lf 8117306070738196004896) (lf 3178785) (lf 3178785)))) (node (node (node (lf 747680011046158471) (lf 3178861) (lf 9445804952201567518828) (lf 747680011046158471)) (node (lf 15772016813) (lf 138552693194836) (lf 15772016813) (lf 15772016813)) (node (lf 15101190345) (lf 1117024662405972080) (lf 15101190345) (lf 15101190345)) (node (lf 9224480056518695862450) (lf 693629115714191368) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 954848893111255172) (lf 1026927928028200990) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 417811) (lf 9150341751067296202780) (lf 417811) (lf 417811)) (node (lf 53332555816989) (lf 806232303356608520) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180253) (lf 8707583855704349605900) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682651) (lf 1117018065000661092) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026805) (lf 7822257249148155150376) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693605) (lf 846775145766289422) (lf 7315693605) (lf 7315693605)) (node (lf 141304224751841) (lf 9445615749340171108366) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1008911880453079196) (lf 131952670539816) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114325151) (lf 1117002670294368300) (lf 17114325151) (lf 17114325151)) (node (lf 130307900350637) (lf 1071960077420576828) (lf 130307900350637) (lf 130307900350637)) (node (lf 3326257) (lf 990879885260718112) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 9445615761434799013924) (lf 286731)) (node (lf 99517145063587) (lf 13423198254) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027620096901280) (lf 900822192135553076) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 140203907735787) (lf 1071977664975962163) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 122891) (lf 3375485) (lf 122891) (lf 122891)) (node (lf 59926403915789) (lf 139654083887216) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241820741) (lf 9371954913417183887446) (lf 6241820741) (lf 6241820741)) (node (lf 2023543) (lf 8117414143935113560072) (lf 2023543) (lf 2023543))) (node (node (lf 2214797321) (lf 878307492936286266) (lf 2214797321) (lf 2214797321)) (node (lf 1515687) (lf 1135017067730141212) (lf 1515687) (lf 1515687)) (node (lf 1135030266232520916) (lf 1071931486091722760) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70927023726687) (lf 9445615748240659480588) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 52229017165851) (lf 126454038577176) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187757) (lf 7896161319033439420456) (lf 106115557187757) (lf 106115557187757)) (node (lf 1108016365720846502) (lf 1112492472388780058) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3547567) (lf 8117306067439661121562) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 8707854098070271393852) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 131953878499386) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 179227241136206) (lf 1135017070146060352) (lf 179227241136206) (lf 179227241136206)) (node (lf 8657969263) (lf 1153052358504087662) (lf 8657969263) (lf 8657969263))) (node (node (lf 9961593105863866925062) (lf 13087653934) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 7449600047) (lf 900825488791437336) (lf 7449600047) (lf 7449600047)) (node (lf 135254360342678) (lf 9298276029010826690656) (lf 135254360342678) (lf 135254360342678)) (node (lf 136905708437688) (lf 1152996279988240392) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85232590957989897410068490) (lf 125357748936804) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362543145) (lf 9372026939125384740892) (lf 4362543145) (lf 4362543145)) (node (lf 6510338141) (lf 846775145632071692) (lf 6510338141) (lf 6510338141)) (node (lf 70927023808625) (lf 8707556835206096961550) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 855771900802187406) (lf 136349911810076) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 139100905971885) (lf 9298167911833444024360) (lf 139100905971885) (lf 139100905971885)) (node (lf 1621361844068073512) (lf 1112510064977739808) (lf 1621361844068073512) (lf 1621361844068073512)) (node (lf 3244303) (lf 990876586725834778) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006706695) (lf 3211615) (lf 8781713136357328388164) (lf 1006706695)) (node (lf 2751766537) (lf 15302459492) (lf 2751766537) (lf 2751766537)) (node (lf 1925339) (lf 1008923977697722454) (lf 1925339) (lf 1925339)) (node (lf 2007251) (lf 6936615357632695353352) (lf 2007251) (lf 2007251))) (node (node (lf 12147957907) (lf 1026927927625547800) (lf 12147957907) (lf 12147957907)) (node (lf 7583670313) (lf 8264852999531353325596) (lf 7583670313) (lf 7583670313)) (node (lf 6376104027) (lf 135805524607027) (lf 6376104027) (lf 6376104027)) (node (lf 9372081034554964132026) (lf 6936669403027247153164) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51129505521691) (lf 1080981565829988363) (lf 51129505521691) (lf 51129505521691)) (node (lf 1531963) (lf 8264916056523206393896) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 1153019920293822476) (lf 6913040483) (lf 6913040483)) (node (lf 116061638510497148122693696) (lf 8781388847497343172622) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 106113677910173) (lf 139648580960286) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228243487) (lf 7084360466799689891884) (lf 4228243487) (lf 4228243487)) (node (lf 1941613) (lf 1153019921904435236) (lf 1941613) (lf 1941613)) (node (lf 3326241) (lf 9445471644047699640352) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1188972292462395396) (lf 3309933) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15772016803) (lf 131955757547606) (lf 15772016803) (lf 15772016803)) (node (lf 131956429406408) (lf 9150548947436481200212) (lf 131956429406408) (lf 131956429406408)) (node (lf 8389566565) (lf 6051252706886319079432) (lf 8389566565) (lf 8389566565))) (node (node (lf 954862087519273092) (lf 1008913530189774888) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1466515) (lf 900814493943431196) (lf 1466515) (lf 1466515)) (node (lf 68725718556701) (lf 738665113665699848) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719069) (lf 7231862344203410636812) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914386186381) (lf 1117024662070427760) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064504349) (lf 900825489865179176) (lf 33539064504349) (lf 33539064504349)) (node (lf 130307497681061) (lf 1112496869630050318) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224555201) (lf 9445723835731228196878) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 11208532131) (lf 95669054717996) (lf 11208532131) (lf 11208532131)) (node (lf 8657575997) (lf 9150548925446248644652) (lf 8657575997) (lf 8657575997)) (node (lf 139104396091565) (lf 1112510067393658948) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522869) (lf 1062937480238186528) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 9445723847825856102436) (lf 1204357)) (node (lf 99517413531813) (lf 136351119769646) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 8265105214304626065460) (lf 1613893) (lf 1613893)) (node (lf 140203907735759) (lf 129754385449054) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1206988890263601156) (lf 3359103) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15906218149) (lf 6346382606463792283672) (lf 15906218149) (lf 15906218149)) (node (lf 14295916741) (lf 9372026971011221946454) (lf 14295916741) (lf 14295916741)) (node (lf 974935) (lf 9445579717244617195528) (lf 974935) (lf 974935))) (node (node (lf 88520954929289) (lf 1116999922454822970) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466535) (lf 9371909845535072895004) (lf 1466535) (lf 1466535)) (node (lf 1135030266232471708) (lf 639588116323221516) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304358887615) (lf 9445723834631716569100) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 86441664369572614550798358) (lf 92369446043676) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 103916399665309) (lf 9150539916047970631720) (lf 103916399665309) (lf 103916399665309)) (node (lf 7584145509) (lf 1112518860668239898) (lf 7584145509) (lf 7584145509)) (node (lf 3227913) (lf 9445471640749164757018) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 1071960072789934140) (lf 4630814725)) (node (lf 11342766243) (lf 116561118134336) (lf 11342766243) (lf 11342766243)) (node (lf 1468229559387799558) (lf 8855401031261475225664) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 925805) (lf 5903588682303826657288) (lf 925805) (lf 925805))) (node (node (lf 113260302033030) (lf 14362894422) (lf 113260302033030) (lf 113260302033030)) (node (lf 12819226767) (lf 963880281621315608) (lf 12819226767) (lf 12819226767)) (node (lf 5839167513) (lf 9150666049822886068324) (lf 5839167513) (lf 5839167513)) (node (lf 8389615723) (lf 5682236762817187397644) (lf 8389615723) (lf 8389615723))) (node (node (lf 120409073885339) (lf 138551888470140) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639513) (lf 7822176178857304195102) (lf 8120639513) (lf 8120639513)) (node (lf 6510338081) (lf 990890333708189708) (lf 6510338081) (lf 6510338081)) (node (lf 70927023743041) (lf 6936696425724523053070) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 18144022470681) (lf 94568603549726) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808194401697948) (lf 9150611973642008690728) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7315742819) (lf 1071944679626792992) (lf 7315742819) (lf 7315742819)) (node (lf 3162395) (lf 1062934181703303194) (lf 3162395) (lf 3162395)))) (node (node (node (lf 122887) (lf 3342687) (lf 1071977664975978588) (lf 122887)) (node (lf 101716168319113) (lf 16913072252) (lf 101716168319113) (lf 101716168319113)) (node (lf 909391) (lf 1144031966519083094) (lf 909391) (lf 909391)) (node (lf 2023635) (lf 8707502788712033533960) (lf 2023635) (lf 2023635))) (node (node (lf 10537345157) (lf 878307490923020316) (lf 10537345157) (lf 10537345157)) (node (lf 1369155862459154472) (lf 6862945485923151052828) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 14832853203) (lf 630578722608611336) (lf 14832853203) (lf 14832853203)) (node (lf 70926889492541) (lf 8707556834106585333772) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 33537319477261) (lf 1026943873429831776) (lf 33537319477261) (lf 33537319477261)) (node (lf 105016045559963) (lf 9297933724652820332584) (lf 105016045559963) (lf 105016045559963)) (node (lf 15369789603) (lf 693632415926796302) (lf 15369789603) (lf 15369789603)) (node (lf 141304359002337) (lf 846754801579950094) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 123708011454623) (lf 102265856147496) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575599) (lf 7896071249239915102252) (lf 12953575599) (lf 12953575599)) (node (lf 13429734148749317144620) (lf 1112510066856788028) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3260709) (lf 8707709967489032486944) (lf 3260709) (lf 3260709)))) (node (node (node (lf 92919001325703) (lf 3244399) (lf 92919001325703) (lf 92919001325703)) (node (lf 128655344124076) (lf 126458870415456) (lf 128655344124076) (lf 128655344124076)) (node (lf 16107962568) (lf 9298167936022699835476) (lf 16107962568) (lf 16107962568)) (node (lf 7852433461) (lf 720650713478463496) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893331) (lf 1026927928967725100) (lf 10268893331) (lf 10268893331)) (node (lf 11363716799950966136882) (lf 9297933718055750565916) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12839492372788973043740) (lf 882803942382665736) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224522429) (lf 8781388846397831544844) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12684894365) (lf 1144050657881211000) (lf 12684894365) (lf 12684894365)) (node (lf 35738221977645) (lf 8412580081105698816040) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307497435301) (lf 1062927584633184270) (lf 130307497435301) (lf 130307497435301)) (node (lf 141303419248833) (lf 8781713106670514438158) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 15235080355) (lf 13423181868) (lf 15235080355) (lf 15235080355)) (node (lf 96718788228421268288241696) (lf 9150593961442522431532) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135039063399415980) (lf 1062957276212330564) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3473719) (lf 9445795903220870905888) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 8707709969688055742500) (lf 90117)) (node (lf 55528894341157) (lf 126455380754476) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197728417) (lf 9298276000423524368428) (lf 141300197728417) (lf 141300197728417)) (node (lf 69826572574767) (lf 1112519962998456388) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 756688309476966532) (lf 3391859) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3020201997) (lf 131956697071716) (lf 3020201997) (lf 3020201997)) (node (lf 14295916691) (lf 9298276022413756923988) (lf 14295916691) (lf 14295916691)) (node (lf 16980549861) (lf 7231862342004387381256) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642899) (lf 1116999921649516590) (lf 14429642899) (lf 14429642899)) (node (lf 134702859460773) (lf 8855274910680699322396) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103053766869) (lf 135798813605896) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345131228) (lf 8707709956493916209164) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12684861581) (lf 94568200896536) (lf 12684861581) (lf 12684861581)) (node (lf 68723570810925) (lf 963880282695057448) (lf 68723570810925) (lf 68723570810925)) (node (lf 1099004218327990436) (lf 1112519959374577678) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 9482761497348356702400) (lf 7231844337501482516506) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1597575) (lf 3162439) (lf 9445795905419894161444) (lf 1597575)) (node (lf 125906229502117) (lf 125356405981236) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 8486457139288823463994) (lf 125908377215173) (lf 125908377215173)) (node (lf 8855513644349823500462) (lf 140749501890654) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10470137988) (lf 3178881) (lf 10470137988) (lf 10470137988)) (node (lf 130304812884133) (lf 7895963151853741735960) (lf 130304812884133) (lf 130304812884133)) (node (lf 1098999269653364932) (lf 9298185957018279116896) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 991349) (lf 9445615746041636225032) (lf 991349) (lf 991349))) (node (node (lf 828750302635278472) (lf 1035935129564659776) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1368215) (lf 8855464061865049227292) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664186958) (lf 1112473779751305228) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153061708850118846) (lf 9445795892225754628108) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 88521357582479) (lf 13423050780) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557138605) (lf 8855401018067335692328) (lf 106115557138605) (lf 106115557138605)) (node (lf 8121016361) (lf 846764694902824992) (lf 8121016361) (lf 8121016361)) (node (lf 3195149) (lf 8781496940485470027802) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155205) (lf 3178845) (lf 990899676470018116) (lf 1155205)) (node (lf 15503515811) (lf 131954281152576) (lf 15503515811) (lf 15503515811)) (node (lf 876635) (lf 9371954901322555981888) (lf 876635) (lf 876635)) (node (lf 17248952559) (lf 630578720930889736) (lf 17248952559) (lf 17248952559))) (node (node (lf 1812127763) (lf 16644595832) (lf 1812127763) (lf 1812127763)) (node (lf 1071961176664227982) (lf 8265096191712208519192) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510256153) (lf 9372081023002843512934) (lf 6510256153) (lf 6510256153)) (node (lf 16980599003) (lf 8117206980551277395980) (lf 16980599003) (lf 16980599003))) (node (node (lf 981871590655615122) (lf 1080980471888609364) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526441) (lf 8264916051025648255006) (lf 12953526441) (lf 12953526441)) (node (lf 8657838113) (lf 1062947927746248716) (lf 8657838113) (lf 8657838113)) (node (lf 70926889525345) (lf 8781370833098833657870) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 53330676293657) (lf 117658348077086) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592315) (lf 9298239969427482083368) (lf 4362592315) (lf 4362592315)) (node (lf 16846266603) (lf 882803944261713956) (lf 16846266603) (lf 16846266603)) (node (lf 3490077) (lf 9445804907121590779930) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 1071986461069115486) (lf 11208302727)) (node (lf 101166412497032) (lf 126458065109076) (lf 101166412497032) (lf 101166412497032)) (node (lf 1958095) (lf 1117018065336205412) (lf 1958095) (lf 1958095)) (node (lf 1859795) (lf 6936669400828223897608) (lf 1859795) (lf 1859795))) (node (node (lf 14295670937) (lf 1080971123422527516) (lf 14295670937) (lf 14295670937)) (node (lf 434227) (lf 8412471988117571960860) (lf 434227) (lf 434227)) (node (lf 1126020867820241050) (lf 806229004821676040) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 114852675792889672658288700) (lf 7231844329804901122060) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10805813403) (lf 1144037463741677664) (lf 10805813403) (lf 10805813403)) (node (lf 16845856923) (lf 6862999535715749363752) (lf 16845856923) (lf 16845856923)) (node (lf 7315693667) (lf 738668407637180430) (lf 7315693667) (lf 7315693667)) (node (lf 141304358904001) (lf 882783598598979598) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 864779649745649816) (lf 123156577386536) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325179) (lf 963880282963492908) (lf 17114325179) (lf 17114325179)) (node (lf 139104396091627) (lf 1062952878165819452) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244337) (lf 8707745996286051516448) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155655) (lf 3277117) (lf 882795693226885156) (lf 155655)) (node (lf 88255274414894044026257412) (lf 139649520484396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9445602264933595545760) (lf 8855473078959908634670) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 110621361578709332567834702) (lf 135804450750556) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 900812294652502150) (lf 3449251) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7315234829) (lf 138553901154406) (lf 7315234829) (lf 7315234829)) (node (lf 8043744303020015894674) (lf 8855446079352376918102) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443547829) (lf 8781388844198808289288) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 963877534721294388) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123072213014) (lf 1035937875927810076) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890928797) (lf 1112518859460280328) (lf 123709890928797) (lf 123709890928797)) (node (lf 9335178535360133824700) (lf 882782499087351820) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414157133615939724) (lf 117657945423896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 95509714830349899919622172) (lf 1117002670025932840) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 909415) (lf 1112477079225761818) (lf 909415) (lf 909415)) (node (lf 3252619) (lf 8781370839695903424538) (lf 3252619) (lf 3252619)))) (node (node (node (lf 873787397950718084) (lf 3293511) (lf 8781532987974186729532) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 123157785346106) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 963880284305670208) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584211053) (lf 1071986461673111660) (lf 7584211053) (lf 7584211053))) (node (node (lf 1171471) (lf 13087506460) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 7822194189957278826520) (lf 1433647) (lf 1433647)) (node (lf 712727) (lf 9150666047623862812768) (lf 712727) (lf 712727)) (node (lf 140754200477940) (lf 9445723832432693313544) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 85232590831888008332066826) (lf 1144021520621748288) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515577) (lf 9150620974244193681436) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424395685918) (lf 1112477078286237708) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023841393) (lf 7231817309306648477710) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 7010483411371519295630) (lf 125354795368476) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472877) (lf 8486511172588747358248) (lf 139101174472877) (lf 139101174472877)) (node (lf 8121098281) (lf 882803943993278496) (lf 8121098281) (lf 8121098281)) (node (lf 3326221) (lf 8707745992987516633114) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1613957) (lf 3293533) (lf 1062957271447486532) (lf 1613957)) (node (lf 1384489) (lf 14228717652) (lf 1384489) (lf 1384489)) (node (lf 1925327) (lf 9298276011418640646208) (lf 1925327) (lf 1925327)) (node (lf 2023669) (lf 5682236760618164142088) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 954870333587488792) (lf 10403111059) (lf 10403111059)) (node (lf 7583686697) (lf 9150593950447406153752) (lf 7583686697) (lf 7583686697)) (node (lf 1549291054145634328) (lf 9372081032898448162936) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 17114816699) (lf 9445372553860781031436) (lf 17114816699) (lf 17114816699))) (node (node (lf 1286173) (lf 1008923977362178134) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 8412670147600688250910) (lf 16711622825) (lf 16711622825)) (node (lf 17248821409) (lf 1071955127001006092) (lf 17248821409) (lf 17248821409)) (node (lf 70926621089857) (lf 8117306060842591354894) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 10625756967207516225560) (lf 131951999451166) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228341807) (lf 9372080988917983051816) (lf 4228341807) (lf 4228341807)) (node (lf 1958123) (lf 1062947929356861476) (lf 1958123) (lf 1958123)) (node (lf 3211553) (lf 738678306127511584) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122313) (lf 3195245) (lf 1122313) (lf 1122313)) (node (lf 12550774947) (lf 139652204838996) (lf 12550774947) (lf 12550774947)) (node (lf 16174932169) (lf 1135039060915486832) (lf 16174932169) (lf 16174932169)) (node (lf 2007157) (lf 8707556831907562078216) (lf 2007157) (lf 2007157))) (node (node (lf 954862087519273106) (lf 1080971123556745246) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1482931) (lf 9297915703657241051164) (lf 1482931) (lf 1482931)) (node (lf 68725987057749) (lf 1112477078017802248) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180221) (lf 8781370831999322030092) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537361549) (lf 1080990367493259366) (lf 10537361549) (lf 10537361549)) (node (lf 35738222026797) (lf 7896044225443127574568) (lf 35738222026797) (lf 35738222026797)) (node (lf 6778560549) (lf 882783596854009870) (lf 6778560549) (lf 6778560549)) (node (lf 141304224751809) (lf 990869989656068110) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1008911880453079192) (lf 136350717116456) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581121) (lf 7896161321232462676012) (lf 1581121) (lf 1581121)) (node (lf 139104127639725) (lf 1153024870713393212) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375413) (lf 8707854082677108604960) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 990882084283973668) (lf 286739)) (node (lf 125905424130211) (lf 123156980039726) (lf 125905424130211) (lf 125905424130211)) (node (lf 1614019) (lf 9297996781644673400884) (lf 1614019) (lf 1614019)) (node (lf 132507192090799) (lf 1071977669606621276) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 221195) (lf 3391869) (lf 221195) (lf 221195)) (node (lf 59927477723149) (lf 138555109113976) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852499029) (lf 8855473100950141190230) (lf 7852499029) (lf 7852499029)) (node (lf 991351) (lf 846751503045066760) (lf 991351) (lf 991351))) (node (node (lf 3825410057) (lf 109964250529850) (lf 3825410057) (lf 3825410057)) (node (lf 1515671) (lf 8412670146501176623132) (lf 1515671) (lf 1515671)) (node (lf 1008927827197329564) (lf 1112519958971924488) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 115457138711704186634747966) (lf 990868890144440332) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 52229017165839) (lf 131951596797976) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187741) (lf 8265096200508301541416) (lf 106115557187741) (lf 106115557187741)) (node (lf 135255434215590) (lf 1112496870435356698) (lf 135255434215590) (lf 135255434215590)) (node (lf 3383707) (lf 738675007592628250) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 8781641074365243818044) (lf 4630585349)) (node (lf 3154452519) (lf 136351925076026) (lf 3154452519) (lf 3154452519)) (node (lf 179226167328774) (lf 8486457142587358347328) (lf 179226167328774) (lf 179226167328774)) (node (lf 925807) (lf 1153057310265835630) (lf 925807) (lf 925807))) (node (node (lf 9961593105864873598986) (lf 13087801408) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7449468943) (lf 8855301930079440338968) (lf 7449468943) (lf 7449468943)) (node (lf 16510541974) (lf 9372063005305799114848) (lf 16510541974) (lf 16510541974)) (node (lf 140754200477880) (lf 8781713103371979554824) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 102815008792731) (lf 126457260564582) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543129) (lf 9298275991627431346204) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329693) (lf 1112492471449255948) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023808609) (lf 8781343811501069385742) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 855771900802154638) (lf 138548935098396) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139100905906333) (lf 9371954888128416448552) (lf 139100905906333) (lf 139100905906333)) (node (lf 1621361844068057128) (lf 135800424218656) (lf 1621361844068057128) (lf 1621361844068057128)) (node (lf 3260687) (lf 8707854079378573721626) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1543577607) (lf 3244383) (lf 9445795923012080205892) (lf 1543577607)) (node (lf 466985) (lf 15436677222) (lf 466985) (lf 466985)) (node (lf 128657491869890) (lf 1035945575461994582) (lf 128657491869890) (lf 128657491869890)) (node (lf 2007219) (lf 7231763262812585050120) (lf 2007219) (lf 2007219))) (node (node (lf 14295441555) (lf 1035935126880305176) (lf 14295441555) (lf 14295441555)) (node (lf 7583834157) (lf 8412426952121298173980) (lf 7583834157) (lf 7583834157)) (node (lf 6241869907) (lf 135805658841139) (lf 6241869907) (lf 6241869907)) (node (lf 2072701) (lf 7231817308207136849932) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025421) (lf 1080981571400237142) (lf 33537051025421) (lf 33537051025421)) (node (lf 11585104751533025091634) (lf 8412490009113151242280) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 7181492323) (lf 1152998479011700748) (lf 7181492323) (lf 7181492323)) (node (lf 116061638510494949099438144) (lf 9445471634152094990350) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 123705863954589) (lf 94569274638376) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341871) (lf 9297969755648862617644) (lf 8523341871) (lf 8523341871)) (node (lf 68727060930605) (lf 882808893070671932) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178789) (lf 7231970441589584003104) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740061028098481635332) (lf 3342701) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15772115119) (lf 136353804124246) (lf 15772115119) (lf 15772115119)) (node (lf 15034073288) (lf 8412724220483030745172) (lf 15034073288) (lf 15034073288)) (node (lf 8389566549) (lf 6936696422425988169736) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080579607) (lf 1026927928699289640) (lf 2080579607) (lf 2080579607)) (node (lf 1482805) (lf 7895981168451274506268) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441861204) (lf 1112479277041090568) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719037) (lf 8117306059743079727116) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506572230797) (lf 1135039060579942512) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860085) (lf 7822284270745919422504) (lf 68723570860085) (lf 68723570860085)) (node (lf 125909316706469) (lf 1112510063769780238) (lf 125909316706469) (lf 125909316706469)) (node (lf 141303956250849) (lf 1062927584633536526) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1351843) (lf 98967589650476) (lf 1351843) (lf 1351843)) (node (lf 70922862567457) (lf 9298122878036193493036) (lf 70922862567457) (lf 70922862567457)) (node (lf 139104127590573) (lf 107764152778820) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359031) (lf 1071944679627145248) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1062939679261442084) (lf 1335429)) (node (lf 95119098552453) (lf 138550143057966) (lf 95119098552453) (lf 95119098552453)) (node (lf 178127595274309) (lf 9298023806540972556346) (lf 178127595274309) (lf 178127595274309)) (node (lf 140203907735727) (lf 135805524607070) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1206988891270258698) (lf 3383707) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12684992653) (lf 6346436649659320827928) (lf 12684992653) (lf 12684992653)) (node (lf 134705007206597) (lf 9298276023513268551766) (lf 134705007206597) (lf 134705007206597)) (node (lf 2040055) (lf 8117450172732132589576) (lf 2040055) (lf 2040055))) (node (node (lf 10805780617) (lf 109964250579008) (lf 10805780617) (lf 10805780617)) (node (lf 1466519) (lf 8412724189696705167388) (lf 1466519) (lf 1466519)) (node (lf 69825498701911) (lf 806222408020246540) (lf 69825498701911) (lf 69825498701911)) (node (lf 140204578824383) (lf 1062926485121908748) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 86441664369572614550765582) (lf 94568469331996) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139100906021045) (lf 9298113868637915480104) (lf 139100906021045) (lf 139100906021045)) (node (lf 8121016421) (lf 1071941381091909658) (lf 8121016421) (lf 8121016421)) (node (lf 3260681) (lf 7231970438291049119770) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 1153024867290562620) (lf 9463472261)) (node (lf 11745435815) (lf 117660629778496) (lf 11745435815) (lf 11745435815)) (node (lf 13490495625) (lf 8486511185782886891584) (lf 13490495625) (lf 13490495625)) (node (lf 8657969261) (lf 6051162634893771505672) (lf 8657969261) (lf 8657969261))) (node (node (lf 113261375774854) (lf 15033983072) (lf 113261375774854) (lf 113261375774854)) (node (lf 16040583343) (lf 1008916277895102488) (lf 16040583343) (lf 16040583343)) (node (lf 8120967255) (lf 9298240002412830916708) (lf 8120967255) (lf 8120967255)) (node (lf 8389615675) (lf 5903597691702104670220) (lf 8389615675) (lf 8389615675))) (node (node (lf 102815008776339) (lf 139651400097918) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526453) (lf 9371702681051725103134) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329633) (lf 1112510063635562508) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023611969) (lf 7231844330904412749838) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 35736342749213) (lf 95668115193886) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401632412) (lf 8855473075661373751336) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8255283307) (lf 1112519960582537248) (lf 8255283307) (lf 8255283307)) (node (lf 3195163) (lf 1071941381092261914) (lf 3195163) (lf 3195163)))) (node (node (node (lf 188423) (lf 3514795) (lf 1153042459476607068) (lf 188423)) (node (lf 828755251310133384) (lf 17047289982) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 647183) (lf 1117015866312949856) (lf 647183) (lf 647183)) (node (lf 2023603) (lf 8781289765007005958152) (lf 2023603) (lf 2023603))) (node (node (lf 12147990681) (lf 109964250284060) (lf 12147990681) (lf 12147990681)) (node (lf 1369155863667130412) (lf 900812294920142876) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 16846135515) (lf 1112466082901360648) (lf 16846135515) (lf 16846135515)) (node (lf 70926889361469) (lf 8781343810401557757964) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 51129505521677) (lf 1035951072684589152) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685107355) (lf 9371720700947792756776) (lf 12685107355) (lf 12685107355)) (node (lf 15772475619) (lf 720654009127665678) (lf 15772475619) (lf 15772475619)) (node (lf 141304359002305) (lf 8707709957593427836942) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 106113677893785) (lf 105564391079976) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575583) (lf 8855301941074556616748) (lf 12953575583) (lf 12953575583)) (node (lf 13429788193594314407980) (lf 103360401735731) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3309861) (lf 8781496943784004911136) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110511187370119) (lf 3285391) (lf 110511187370119) (lf 110511187370119)) (node (lf 128655344107682) (lf 131956428636256) (lf 128655344107682) (lf 128655344107682)) (node (lf 5839167571) (lf 9298185950421209350228) (lf 5839167571) (lf 5839167571)) (node (lf 16980582645) (lf 8707583853505326350344) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671562903) (lf 1035935128222482476) (lf 10671562903) (lf 10671562903)) (node (lf 103916265447589) (lf 9371720694350722990108) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839492374438441811996) (lf 1112496869227397128) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664527069) (lf 9445471633052583362572) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14832378013) (lf 1144052856904466556) (lf 14832378013) (lf 14832378013)) (node (lf 35738221977629) (lf 8855301938875533361192) (lf 35738221977629) (lf 35738221977629)) (node (lf 134705543946405) (lf 1062947927880466446) (lf 134705543946405) (lf 134705543946405)) (node (lf 9482770506747171700960) (lf 9445795893325266255886) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1859747) (lf 116559775957036) (lf 1859747) (lf 1859747)) (node (lf 106115691421857) (lf 9371954890327439704108) (lf 106115691421857) (lf 106115691421857)) (node (lf 1135037413930598572) (lf 1062957272185798724) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3522871) (lf 9445804910420125663264) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 8781496945983028166692) (lf 155653)) (node (lf 88253503491431971867082756) (lf 131952938975276) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197695649) (lf 1026930677881012270) (lf 141300197695649) (lf 141300197695649)) (node (lf 69826438324327) (lf 1153029268759904324) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 900803497552822404) (lf 3424627) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7315234853) (lf 136354743648356) (lf 7315234853) (lf 7315234853)) (node (lf 14698602707) (lf 9372081013107238862932) (lf 14698602707) (lf 14698602707)) (node (lf 16980549845) (lf 8117306057544056471560) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546503) (lf 1135014320159031342) (lf 10671546503) (lf 10671546503)) (node (lf 16443220149) (lf 9150422815860589019164) (lf 16443220149) (lf 16443220149)) (node (lf 121510733455517) (lf 1062924286098300936) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345131196) (lf 8781496932788888633356) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14832345229) (lf 105563317338136) (lf 14832345229) (lf 14832345229)) (node (lf 68723570810909) (lf 1026930677478359080) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003074083391570215076) (lf 1153019920428040206) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162371) (lf 8117288053041151606810) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3211591) (lf 8117450201319434911804) (lf 1335443)) (node (lf 125906229436549) (lf 138550545711156) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111478853765) (lf 9150539925943575281722) (lf 117111478853765) (lf 117111478853765)) (node (lf 9372026984762365821102) (lf 140754065293406) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 11543879812) (lf 3277185) (lf 11543879812) (lf 11543879812)) (node (lf 130303739076749) (lf 8264898033328603856920) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 9150621011627589025888) (lf 1761367) (lf 1761367)) (node (lf 1056889) (lf 990866691121184776) (lf 1056889) (lf 1056889))) (node (node (lf 1269787) (lf 1080971125838446656) (lf 1269787) (lf 1269787)) (node (lf 2023591) (lf 9150611967044938924060) (lf 2023591) (lf 2023591)) (node (lf 105784551419033653416149022) (lf 720652909616037900) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1148555360443678910) (lf 9445804899425009385484) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 105014166282383) (lf 116558702215196) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557138589) (lf 9150548923247225389096) (lf 106115557138589) (lf 106115557138589)) (node (lf 8121098341) (lf 846775146974248992) (lf 8121098341) (lf 8121098341)) (node (lf 3244301) (lf 9445579727140221845530) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3195229) (lf 8707854102468317904964) (lf 11074117765)) (node (lf 11745419399) (lf 136352327729216) (lf 11745419399) (lf 11745419399)) (node (lf 1486246157188972554) (lf 9150666030031676768320) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 17248952557) (lf 8707493781512778776584) (lf 17248952557) (lf 17248952557))) (node (node (lf 1237139) (lf 16913031292) (lf 1237139) (lf 1237139)) (node (lf 3154485289) (lf 9150539907251877609496) (lf 3154485289) (lf 3154485289)) (node (lf 8120868889) (lf 9298276037806919712880) (lf 8120868889) (lf 8120868889)) (node (lf 16980598971) (lf 639588119208902668) (lf 16980598971) (lf 16980598971))) (node (node (lf 981886983952629915) (lf 1117009268907638868) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526425) (lf 8412490003615593103390) (lf 12953526425) (lf 12953526425)) (node (lf 17248821469) (lf 1062926485860220940) (lf 17248821469) (lf 17248821469)) (node (lf 70926889525313) (lf 9445453619753585475598) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 10625612834976808796184) (lf 123155906297886) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592303) (lf 9372026945722454507560) (lf 4362592303) (lf 4362592303)) (node (lf 1941739) (lf 990890335318802468) (lf 1941739) (lf 1941739)) (node (lf 3522845) (lf 6936714450018637217824) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134610055) (lf 3342697) (lf 1153051255569743966) (lf 10134610055)) (node (lf 11745468579) (lf 131955623329876) (lf 11745468579) (lf 11745468579)) (node (lf 1695887) (lf 1080990367828803686) (lf 1695887) (lf 1695887)) (node (lf 1859763) (lf 7231817306008113594376) (lf 1859763) (lf 1859763))) (node (node (lf 14295670941) (lf 1116999920441557020) (lf 14295670941) (lf 14295670941)) (node (lf 483379) (lf 8486258964412544385052) (lf 483379) (lf 483379)) (node (lf 1810525) (lf 693629117391912968) (lf 1810525) (lf 1810525)) (node (lf 141304224768237) (lf 8117288045344570212364) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88521223397517) (lf 1035953271707844708) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224227824150620029082) (lf 8486313014205142695976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852630117) (lf 806234502782550030) (lf 7852630117) (lf 7852630117)) (node (lf 141304358772929) (lf 8707745986390446866446) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1008894837821505688) (lf 125355600674856) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12819226783) (lf 1035937877001551916) (lf 12819226783) (lf 12819226783)) (node (lf 132507057873069) (lf 1112518862949941308) (lf 132507057873069) (lf 132507057873069)) (node (lf 3260721) (lf 8781532972581023940640) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286727) (lf 3309885) (lf 8707745998485074772004) (lf 286727)) (node (lf 88255274414894044227608580) (lf 102266258800686) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1153027620231151776) (lf 9298276001523035996206) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 110620845065368920025317422) (lf 1062970470351863900) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 900812294652502148) (lf 3187075) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33538124849165) (lf 136355548954736) (lf 33538124849165) (lf 33538124849165)) (node (lf 1744981) (lf 9150593984532266614870) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 9445471630853560107016) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 1080971125033140276) (lf 1253401) (lf 1253401)) (node (lf 1515699) (lf 1080973872201596956) (lf 1515699) (lf 1515699)) (node (lf 139103322218653) (lf 1071931485487259656) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872510601273245884) (lf 8707745985290935238668) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1302559) (lf 123155503644696) (lf 1302559) (lf 1302559)) (node (lf 95509714816837451367415836) (lf 1135017068535447592) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 843815) (lf 806234503587856410) (lf 843815) (lf 843815)) (node (lf 3318163) (lf 9445453626350655242266) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3342663) (lf 9445615774628938547260) (lf 1089541)) (node (lf 8412526037914533249156) (lf 125356808634426) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 1008916280579457088) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 70926084202605) (lf 1112519965682810988) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 9961448981879698046982) (lf 13087604776) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3154436111) (lf 7895981166252251250712) (lf 3154436111) (lf 3154436111)) (node (lf 16510542034) (lf 9298240000213807661152) (lf 16510542034) (lf 16510542034)) (node (lf 1153058410315284664) (lf 1062924286098653192) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85232590957989897477251082) (lf 116561655914580) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543157) (lf 9150666010240467468316) (lf 4362543157) (lf 4362543157)) (node (lf 105785658223678075989245982) (lf 806234502648332300) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 70927023841377) (lf 8117261024846317568014) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 720663361889681550) (lf 126454307012636) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 139101174472861) (lf 8855446054063609479208) (lf 139101174472861) (lf 139101174472861)) (node (lf 1621361844068073572) (lf 1112496870838009888) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 3162383) (lf 8781532969282489057306) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3342685) (lf 1071964470836445252) (lf 13221798021)) (node (lf 2751766537) (lf 14362935382) (lf 2751766537) (lf 2751766537)) (node (lf 1794243) (lf 9372062987713613070400) (lf 1794243) (lf 1794243)) (node (lf 2056437) (lf 5903597689503081414664) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 963877532842246168) (lf 14161240211) (lf 14161240211)) (node (lf 7583834159) (lf 9298239960631389061144) (lf 7583834159) (lf 7583834159)) (node (lf 1549304248956272664) (lf 135798813253640) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16846250171) (lf 5903651734897633214476) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143888236557) (lf 1026938375871692886) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 9150539910550412492830) (lf 16711622809) (lf 16711622809)) (node (lf 140752589652128) (lf 1112519959240359948) (lf 140752589652128) (lf 140752589652128)) (node (lf 70926620958785) (lf 738668410522861582) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10625756967207516209176) (lf 136350046027806) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228341791) (lf 900815594528817196) (lf 4228341791) (lf 4228341791)) (node (lf 1925347) (lf 1071946878650048548) (lf 1925347) (lf 1925347)) (node (lf 3277089) (lf 8707601881097975398432) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740061028098481635332) (lf 3244397) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15772115117) (lf 123159664394326) (lf 15772115117) (lf 15772115117)) (node (lf 16175079631) (lf 1135043458961997944) (lf 16175079631) (lf 16175079631)) (node (lf 8389599349) (lf 8781343808202534502408) (lf 8389599349) (lf 8389599349))) (node (node (lf 954862087250788484) (lf 1116999920575774750) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1532083) (lf 9371702679952213475356) (lf 1532083) (lf 1532083)) (node (lf 53332555767837) (lf 738665109102297096) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067049149) (lf 9445453618654073847820) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12684861595) (lf 1117019164512288870) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311931) (lf 8486340035802906968104) (lf 68723839311931) (lf 68723839311931)) (node (lf 59930162274341) (lf 882803942785318926) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224686305) (lf 8707854072781503954958) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1008911880453062808) (lf 138549740404776) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4362592289) (lf 9150539918246993887276) (lf 4362592289) (lf 4362592289)) (node (lf 139104396091621) (lf 1153057306910392380) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391797) (lf 8781641058972081029152) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 9518673074317735018500) (lf 3547567) (lf 8707854084876131860516) (lf 9518673074317735018500)) (node (lf 125905692565667) (lf 126455514972206) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728707) (lf 9298023803242437673012) (lf 1728707) (lf 1728707)) (node (lf 140203907735783) (lf 1112519964609069148) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 12684992677) (lf 139654620758136) (lf 12684992677) (lf 12684992677)) (node (lf 121510330785989) (lf 9150666042126304673878) (lf 121510330785989) (lf 121510330785989)) (node (lf 1040503) (lf 8707709954294892953608) (lf 1040503) (lf 1040503))) (node (node (lf 10805780631) (lf 954870335869190202) (lf 10805780631) (lf 10805780631)) (node (lf 2023609) (lf 9150539909450900865052) (lf 2023609) (lf 2023609)) (node (lf 1135030266232520860) (lf 1153019920025387016) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138711704186634616894) (lf 8707854071681992327180) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52228882915343) (lf 136349643374616) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472891) (lf 8486457129393218813992) (lf 139101174472891) (lf 139101174472891)) (node (lf 135255904018598) (lf 1112510064575086618) (lf 135255904018598) (lf 135255904018598)) (node (lf 3178761) (lf 8707601877799440515098) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3260747) (lf 9445723861019995635772) (lf 2483134469)) (node (lf 6912548903) (lf 138550948364346) (lf 6912548903) (lf 6912548903)) (node (lf 179227241070598) (lf 8265105220901695832128) (lf 179227241070598) (lf 179227241070598)) (node (lf 8657969263) (lf 5239505895649074839560) (lf 8657969263) (lf 8657969263))) (node (node (lf 96217938911367) (lf 1638595) (lf 96217938911367) (lf 96217938911367)) (node (lf 11745419407) (lf 9150449835259330035736) (lf 11745419407) (lf 11745419407)) (node (lf 6510272597) (lf 8855473108646722584676) (lf 6510272597) (lf 6510272597)) (node (lf 2056315) (lf 9445795890026731372552) (lf 2056315) (lf 2056315))) (node (node (lf 120407194837147) (lf 131954818703472) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120705081) (lf 9372062967922403770396) (lf 8120705081) (lf 8120705081)) (node (lf 53332690051105) (lf 882803942651101196) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023808577) (lf 9445426598155821203470) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 855771350710796430) (lf 139648446742556) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7084401006900703232156) (lf 8486529186987256873000) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1925227) (lf 1062947929088426016) (lf 1925227) (lf 1925227)) (node (lf 3293455) (lf 8781641055673546145818) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617319431) (lf 3277151) (lf 9445804930211334963268) (lf 2617319431)) (node (lf 335881) (lf 16107765872) (lf 335881) (lf 335881)) (node (lf 1695823) (lf 1080981571735781462) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 8117206978352254140424) (lf 2056439) (lf 2056439))) (node (node (lf 14295474323) (lf 1080971123154092056) (lf 14295474323) (lf 14295474323)) (node (lf 7583834153) (lf 9371657643955939688476) (lf 7583834153) (lf 7583834153)) (node (lf 6241869851) (lf 630578718045208584) (lf 6241869851) (lf 6241869851)) (node (lf 68727732019293) (lf 8117261023746805940236) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51129237069837) (lf 1117010368419266646) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124558541550665754) (lf 8855211866882985787432) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15504023779) (lf 1153057303689166860) (lf 15504023779) (lf 15504023779)) (node (lf 116061638501487749844697152) (lf 7231970431693979353102) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 106113677910169) (lf 95668786282536) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341855) (lf 7084387488397454164012) (lf 8523341855) (lf 8523341855)) (node (lf 68726792429613) (lf 1112496872717058108) (lf 68726792429613) (lf 68726792429613)) (node (lf 3195173) (lf 8117414157129253093408) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188972293469052934) (lf 3162479) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 102266259734690) (lf 139652339056726) (lf 102266259734690) (lf 102266259734690)) (node (lf 16107815112) (lf 8486511196778003169364) (lf 16107815112) (lf 16107815112)) (node (lf 8389566517) (lf 7231844327605877866504) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838675991) (lf 1080971124227833896) (lf 5838675991) (lf 5838675991)) (node (lf 11363464596172608782372) (lf 8264916049926136627228) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12839366271999406669852) (lf 846775145363636232) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224653533) (lf 738667311011233804) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121508719730843) (lf 1144046259834699888) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860077) (lf 7896071247040891846696) (lf 68723570860077) (lf 68723570860077)) (node (lf 134706081079493) (lf 98415820914702) (lf 134706081079493) (lf 134706081079493)) (node (lf 141303956250817) (lf 1071934784022495246) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 15235063971) (lf 102266124582956) (lf 15235063971) (lf 15235063971)) (node (lf 4362543137) (lf 9371909854331165917228) (lf 4362543137) (lf 4362543137)) (node (lf 1135039063399416036) (lf 135802840137796) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3408183) (lf 1153009474127773728) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1071946878650400804) (lf 1597573)) (node (lf 125905692598437) (lf 139649654702126) (lf 125905692598437) (lf 125905692598437)) (node (lf 178126521409540) (lf 954873084648259642) (lf 178126521409540) (lf 178126521409540)) (node (lf 132507191861423) (lf 130849266450483) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 9887652997285959254020) (lf 3408255) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15906349229) (lf 6641584554839210524696) (lf 15906349229) (lf 15906349229)) (node (lf 14832804037) (lf 9372081014206750490710) (lf 14832804037) (lf 14832804037)) (node (lf 2089207) (lf 882780300064096264) (lf 2089207) (lf 2089207))) (node (node (lf 12416458905) (lf 954870336271843392) (lf 12416458905) (lf 12416458905)) (node (lf 1564839) (lf 9150593952646429409308) (lf 1564839) (lf 1564839)) (node (lf 53332690001951) (lf 639588120886624268) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153061709118619886) (lf 1071933684510867468) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 88521357615255) (lf 95667980976156) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399599773) (lf 9371900844932887904296) (lf 103916399599773) (lf 103916399599773)) (node (lf 6913040425) (lf 1153019921233346586) (lf 6913040425) (lf 6913040425)) (node (lf 3293449) (lf 8117414153830718210074) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122437) (lf 3178841) (lf 8781713131959281877052) (lf 1122437)) (node (lf 11342766215) (lf 123158187999296) (lf 11342766215) (lf 11342766215)) (node (lf 13490487432) (lf 8855446067257749012544) (lf 13490487432) (lf 13490487432)) (node (lf 1056881) (lf 6936606350433440595976) (lf 1056881) (lf 1056881))) (node (node (lf 113261375897743) (lf 15302418532) (lf 113261375897743) (lf 113261375897743)) (node (lf 16040452239) (lf 1035937875659374616) (lf 16040452239) (lf 16040452239)) (node (lf 6510272537) (lf 9150666050922397696102) (lf 6510272537) (lf 6510272537)) (node (lf 8523833403) (lf 6051171644292049518604) (lf 8523833403) (lf 8523833403))) (node (node (lf 120407194820755) (lf 963886881576763476) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416622761) (lf 7084324430306089467934) (lf 12416622761) (lf 12416622761)) (node (lf 8657838173) (lf 98415686696972) (lf 8657838173) (lf 8657838173)) (node (lf 70926889590897) (lf 8117288046444081840142) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 35736342749209) (lf 105563719991326) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298010295745849426076) (lf 9150620980841263448104) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13355992209000642732130) (lf 1153019921635999776) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3244315) (lf 1153006175592890394) (lf 3244315) (lf 3244315)))) (node (node (node (lf 319495) (lf 3178857) (lf 8781713149551467921500) (lf 319495)) (node (lf 101166412513444) (lf 117661971955796) (lf 101166412513444) (lf 101166412513444)) (node (lf 7449862223) (lf 1135030264822464608) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 9445372551661757775880) (lf 2056419) (lf 2056419))) (node (node (lf 14295474329) (lf 954870333855924252) (lf 14295474329) (lf 14295474329)) (node (lf 1369155863667130408) (lf 7822176177757792567324) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 14832853147) (lf 806222407751811080) (lf 14832853147) (lf 14832853147)) (node (lf 68727329366109) (lf 9445426597056309575692) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384602653) (lf 1080987068958376032) (lf 51131384602653) (lf 51131384602653)) (node (lf 16845873339) (lf 7822203205952626606120) (lf 16845873339) (lf 16845873339)) (node (lf 15504007331) (lf 806232303759261710) (lf 15504007331) (lf 15504007331)) (node (lf 141304358969569) (lf 8781496933888400261134) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 123705863938201) (lf 13423149096) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114341567) (lf 9298023798844391161900) (lf 17114341567) (lf 17114341567)) (node (lf 13429788191944845590572) (lf 103366106267708) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3326245) (lf 9445579730438756728864) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110512261111943) (lf 3309935) (lf 110512261111943) (lf 110512261111943)) (node (lf 128655344124066) (lf 136354475212896) (lf 128655344124066) (lf 128655344124066)) (node (lf 12470404365078758055954) (lf 8855473099850629562452) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16712114405) (lf 8781370829800298774536) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893319) (lf 1080971124496269356) (lf 10268893319) (lf 10268893319)) (node (lf 12685090997) (lf 8855220867485170778140) (lf 12685090997) (lf 12685090997)) (node (lf 123709890978005) (lf 990890333439754248) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104664527037) (lf 7231970430594467725324) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914654638221) (lf 85772107743256) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311925) (lf 9150449844055423057960) (lf 68723839311925) (lf 68723839311925)) (node (lf 1099008066820260036) (lf 1062927585371848718) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 9482770506747171700928) (lf 9445804900524521013262) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 1351717) (lf 117659287601196) (lf 1351717) (lf 1351717)) (node (lf 141300197744829) (lf 9371972904725949218860) (lf 141300197744829) (lf 141300197744829)) (node (lf 1135039063399366828) (lf 1112518863486812228) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3359035) (lf 7231970443788607258660) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3178813) (lf 9445579732637779984420) (lf 286725)) (node (lf 88255274414894044227608610) (lf 136350985551916) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 869299194305118368) (lf 1035937877135769646) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 69826438291535) (lf 1153057307447263300) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 900812293645844612) (lf 3539315) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4094009357) (lf 131956831289446) (lf 4094009357) (lf 4094009357)) (node (lf 14430134419) (lf 8412724221582542372950) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 738665111987978248) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429708439) (lf 878307492533633076) (lf 14429708439) (lf 14429708439)) (node (lf 16443154597) (lf 9371810766343270563868) (lf 16443154597) (lf 16443154597)) (node (lf 139103053766813) (lf 1062947927477813256) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345000124) (lf 9445579719443640451084) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832607389) (lf 13423018008) (lf 14832607389) (lf 14832607389)) (node (lf 68723570745373) (lf 1035937876733116456) (lf 68723570745373) (lf 68723570745373)) (node (lf 1099008066820014244) (lf 1153057303823384590) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195139) (lf 720660609083113498) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3227975) (lf 882808887366418492) (lf 1597587)) (node (lf 6641602578041397330052) (lf 105565599039546) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276696404162) (lf 9298113878533520130106) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9372022478413690945710) (lf 1071986461069115443) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 11544002701) (lf 3309953) (lf 11544002701) (lf 11544002701)) (node (lf 130304812884109) (lf 9297915701458217795608) (lf 130304812884109) (lf 130304812884109)) (node (lf 712787) (lf 9298194964217533874272) (lf 712787) (lf 712787)) (node (lf 991289) (lf 8707854069482969071624) (lf 991289) (lf 991289))) (node (node (lf 17044376608787) (lf 1116999922857476160) (lf 17044376608787) (lf 17044376608787)) (node (lf 2023575) (lf 9298185919634883772444) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424664186910) (lf 806232303625043980) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 2105473) (lf 5903651735997144842254) (lf 2105473) (lf 2105473))) (node (node (lf 87421577519247) (lf 117658213859356) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472885) (lf 9298122875837170237480) (lf 139101174472885) (lf 139101174472885)) (node (lf 7584129065) (lf 846764698862321696) (lf 7584129065) (lf 7584129065)) (node (lf 3260685) (lf 8117450182627737239578) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221601413) (lf 3244381) (lf 8781641078763290329156) (lf 13221601413)) (node (lf 15503581351) (lf 138551351017536) (lf 15503581351) (lf 15503581351)) (node (lf 1695939) (lf 9298239982621621616704) (lf 1695939) (lf 1695939)) (node (lf 140753663541484) (lf 8781280757807751200776) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1269907) (lf 17047249022) (lf 1269907) (lf 1269907)) (node (lf 7583686701) (lf 8265105198911463276568) (lf 7583686701) (lf 7583686701)) (node (lf 8120967193) (lf 9372063014101892137072) (lf 8120967193) (lf 8120967193)) (node (lf 17114816747) (lf 8707502790911056789516) (lf 17114816747) (lf 17114816747))) (node (node (lf 981886983818403986) (lf 1135023667417153620) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711688377) (lf 9371720695450234617886) (lf 16711688377) (lf 16711688377)) (node (lf 15101304993) (lf 1112518859728715788) (lf 15101304993) (lf 15101304993)) (node (lf 70926889394241) (lf 6936714440123032567822) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10625756950164884652056) (lf 125354929586206) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592287) (lf 9298275998224501112872) (lf 4362592287) (lf 4362592287)) (node (lf 16040943843) (lf 1112510065246175268) (lf 16040943843) (lf 16040943843)) (node (lf 3440927) (lf 7231862355198526914592) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3457387) (lf 1153052355081388126) (lf 11208351879)) (node (lf 12550791341) (lf 136353669906516) (lf 12550791341) (lf 12550791341)) (node (lf 16040714383) (lf 1117019164847833190) (lf 16040714383) (lf 16040714383)) (node (lf 1728691) (lf 8117261021547782684680) (lf 1728691) (lf 1728691))) (node (node (lf 810733705035399300) (lf 1135014318951071772) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 417827) (lf 8855193845887406506012) (lf 417827) (lf 417827)) (node (lf 68725987057755) (lf 1112473779482869768) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224768189) (lf 720652912501719052) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 103914654638235) (lf 1080989267981631588) (lf 103914654638235) (lf 103914654638235)) (node (lf 1548349) (lf 9297969753449839362088) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 738668412200583182) (lf 7315693637) (lf 7315693637)) (node (lf 141304224751857) (lf 8781532962685419290638) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 8265006124671624773784) (lf 126455112319016) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325167) (lf 1080973873275338796) (lf 17114325167) (lf 17114325167)) (node (lf 139104127639781) (lf 1071960072789655603) (lf 139104127639781) (lf 139104127639781)) (node (lf 3309873) (lf 9445615759235775758368) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 8781532974780047196196) (lf 155659)) (node (lf 95119098552483) (lf 105564793733166) (lf 95119098552483) (lf 95119098552483)) (node (lf 1153027620231119008) (lf 7084387492795500675124) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 110621361574202983892762670) (lf 1112518865097424988) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 106507) (lf 3219847) (lf 106507) (lf 106507)) (node (lf 59927477723173) (lf 138554572243056) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241820755) (lf 9298167937122211463254) (lf 6241820755) (lf 6241820755)) (node (lf 9298276040562678857908) (lf 7231970428395444469768) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1677910025) (lf 1116999922052169780) (lf 1677910025) (lf 1677910025)) (node (lf 1564857) (lf 1117002669220626460) (lf 1564857) (lf 1564857)) (node (lf 139103053717661) (lf 1071955126732570632) (lf 139103053717661) (lf 139103053717661)) (node (lf 2089087) (lf 8781532961585907662860) (lf 2089087) (lf 2089087))) (node (node (lf 18144022454287) (lf 125354526933016) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187765) (lf 1144024267790204968) (lf 106115557187765) (lf 106115557187765)) (node (lf 135255904018658) (lf 846775146571595802) (lf 135255904018658) (lf 135255904018658)) (node (lf 3326211) (lf 7231862351899992031258) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3162443) (lf 990895278423507004) (lf 872488965)) (node (lf 8412526040113556504708) (lf 126456320278586) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 1117002671636545600) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211053) (lf 1153051258992459884) (lf 7584211053) (lf 7584211053))) (node (node (lf 9961593097067773902854) (lf 13087637548) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 7449468967) (lf 9150359763266782461976) (lf 7449468967) (lf 7449468967)) (node (lf 135254360342678) (lf 9372026976508780085344) (lf 135254360342678) (lf 135254360342678)) (node (lf 1153058410315284664) (lf 1071931485487611912) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85232590957988797898440714) (lf 117661167542358) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825639449) (lf 9298239962830412316700) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 1112479277309526028) (lf 1843297) (lf 1843297)) (node (lf 70927023841345) (lf 693632414249074702) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 855771900802187414) (lf 131951865233436) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 103915996946589) (lf 9150593959243499175976) (lf 103915996946589) (lf 103915996946589)) (node (lf 1621357445350457384) (lf 990890335050367008) (lf 1621357445350457384) (lf 1621357445350457384)) (node (lf 3211535) (lf 9445615755937240875034) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3162463) (lf 1153029265337073732) (lf 1105927)) (node (lf 335909) (lf 15034024032) (lf 335909) (lf 335909)) (node (lf 1925315) (lf 1080980472224153684) (lf 1925315) (lf 1925315)) (node (lf 2007267) (lf 6051171642093026263048) (lf 2007267) (lf 2007267))) (node (node (lf 10537345171) (lf 1008913529116033048) (lf 10537345171) (lf 10537345171)) (node (lf 4362444841) (lf 7895918118056491204636) (lf 4362444841) (lf 4362444841)) (node (lf 1794139) (lf 135800021213210) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 6051225687487578062860) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537319477275) (lf 1035945575126450262) (lf 33537319477275) (lf 33537319477275)) (node (lf 9150449853405299277976) (lf 7822194198753371848744) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1859683) (lf 1152998479011143692) (lf 1859683) (lf 1859683)) (node (lf 70926084087873) (lf 8707601871202370748430) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 88521357631641) (lf 138549069316126) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341883) (lf 6862999537914772619308) (lf 8523341883) (lf 8523341883)) (node (lf 2056427) (lf 1071955128611618852) (lf 2056427) (lf 2056427)) (node (lf 3293473) (lf 8781388857392947822624) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1188963496369373188) (lf 3260781) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12550791331) (lf 126458199326806) (lf 12550791331) (lf 12550791331)) (node (lf 16175079625) (lf 8265105231896812109908) (lf 16175079625) (lf 16175079625)) (node (lf 8121131093) (lf 9445426594857286320136) (lf 8121131093) (lf 8121131093))) (node (node (lf 954862087519223940) (lf 109964250382376) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1466531) (lf 7084324429206577840156) (lf 1466531) (lf 1466531)) (node (lf 68725987057693) (lf 806234502379896840) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719085) (lf 6936714439023520940044) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14832345243) (lf 1135033563021803622) (lf 14832345243) (lf 14832345243)) (node (lf 33539064504365) (lf 9297996775047603634216) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307497681093) (lf 882783600276701198) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304224686273) (lf 8781641049076476379150) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1335331) (lf 139649252048936) (lf 1335331) (lf 1335331)) (node (lf 4362575905) (lf 8265105209906579554348) (lf 4362575905) (lf 4362575905)) (node (lf 132507057823917) (lf 990899682174271556) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506485) (lf 9445723845626832846880) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 8781641061171104284708) (lf 1106053)) (node (lf 125906229436579) (lf 131953073193006) (lf 125906229436579) (lf 125906229436579)) (node (lf 1859779) (lf 1135017069340753972) (lf 1859779) (lf 1859779)) (node (lf 132507192058031) (lf 1153057309057876060) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1206980094170578948) (lf 3539325) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11611185293) (lf 139654889193596) (lf 11611185293) (lf 11611185293)) (node (lf 14832804051) (lf 9298239994716249522262) (lf 14832804051) (lf 14832804051)) (node (lf 974951) (lf 8781496930589865377800) (lf 974951) (lf 974951))) (node (node (lf 10268893321) (lf 1026927929907249210) (lf 10268893321) (lf 10268893321)) (node (lf 1564851) (lf 8265105201110486532124) (lf 1564851) (lf 1564851)) (node (lf 1135028616763703452) (lf 1153057303420731400) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304358985967) (lf 8781641047976964751372) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 52231030431759) (lf 86871887822876) (lf 52231030431759) (lf 52231030431759)) (node (lf 103916399665325) (lf 8855392010868080934952) (lf 103916399665325) (lf 103916399665325)) (node (lf 1108016365720846502) (lf 135800021565466) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211529) (lf 8781388854094412939290) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 1062952873400975420) (lf 4630618117)) (node (lf 6912598055) (lf 13423345728) (lf 6912598055) (lf 6912598055)) (node (lf 179227241136134) (lf 8486466149786613104704) (lf 179227241136134) (lf 179227241136134)) (node (lf 8657969261) (lf 5682227753418909384712) (lf 8657969261) (lf 8657969261))) (node (node (lf 95668115988614) (lf 14228676692) (lf 95668115988614) (lf 95668115988614)) (node (lf 16040452263) (lf 9371810764144247308312) (lf 16040452263) (lf 16040452263)) (node (lf 8120885333) (lf 9150621013826612281444) (lf 8120885333) (lf 8120885333)) (node (lf 8523849851) (lf 9445804897225986129928) (lf 8523849851) (lf 8523849851))) (node (node (lf 102814874558611) (lf 136352865214584) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825541145) (lf 9372080982320913285148) (lf 3825541145) (lf 3825541145)) (node (lf 8657838175) (lf 1112496869495832588) (lf 8657838175) (lf 8657838175)) (node (lf 70927023743073) (lf 6051252710184853962766) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1318945) (lf 92369580261406) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697964) (lf 8855464068462118993960) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7449976939) (lf 1112518861070893088) (lf 7449976939) (lf 7449976939)) (node (lf 3326223) (lf 9445723842328297963546) (lf 3326223) (lf 3326223)))) (node (node (node (lf 73735) (lf 3318163) (lf 1062970465587019868) (lf 73735)) (node (lf 92919941079177) (lf 16644636792) (lf 92919941079177) (lf 92919941079177)) (node (lf 778319) (lf 1117010368754810966) (lf 778319) (lf 778319)) (node (lf 2023651) (lf 639585920185647112) (lf 2023651) (lf 2023651))) (node (node (lf 14295670931) (lf 1116999920173121560) (lf 14295670931) (lf 14295670931)) (node (lf 11216124835161132335144) (lf 6346436651858344083484) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 6376087579) (lf 806221308240166920) (lf 6376087579) (lf 6376087579)) (node (lf 70926889492573) (lf 693631314737446924) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51131384569883) (lf 1135024766928781398) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819341499) (lf 9150359772062875484200) (lf 12819341499) (lf 12819341499)) (node (lf 15772459235) (lf 693632411363393550) (lf 15772459235) (lf 15772459235)) (node (lf 141304359002361) (lf 8117414147233648443406) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 123705863954585) (lf 98967321215016) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575611) (lf 9297996777246626889772) (lf 12953575611) (lf 12953575611)) (node (lf 13429788193594314408036) (lf 990895284127760444) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227941) (lf 846764697184600096) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188972293469052932) (lf 3211631) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 128654538801314) (lf 125359358771296) (lf 128654538801314) (lf 128654538801314)) (node (lf 16107962574) (lf 9150593983432754987092) (lf 16107962574) (lf 16107962574)) (node (lf 7852564533) (lf 8117288043145546956808) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838725143) (lf 878307491996762156) (lf 5838725143) (lf 5838725143)) (node (lf 93091568025198314593337380) (lf 9150359765465805717532) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839492374438441861148) (lf 1112492471180820488) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224653501) (lf 8707601870102859120652) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805813389) (lf 1135043458626453624) (lf 10805813389) (lf 10805813389)) (node (lf 68723570860061) (lf 8265006128515753967656) (lf 68723570860061) (lf 68723570860061)) (node (lf 134706081079461) (lf 135799216259086) (lf 134706081079461) (lf 134706081079461)) (node (lf 141303956119745) (lf 1152999578523123726) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1368227) (lf 105564659515436) (lf 1368227) (lf 1368227)) (node (lf 8657575969) (lf 8855446056262632734764) (lf 8657575969) (lf 8657575969)) (node (lf 1080994218402152620) (lf 1062957271447273523) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3424567) (lf 8781713116566119088160) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1153011673151029284) (lf 1204359)) (node (lf 125906229469349) (lf 102266661453876) (lf 125906229469349) (lf 125906229469349)) (node (lf 178127595151364) (lf 1135017069743407162) (lf 178127595151364) (lf 178127595151364)) (node (lf 140203773452463) (lf 130853897093214) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293049477) (lf 3441023) (lf 95118293049477) (lf 95118293049477)) (node (lf 15906218125) (lf 6862945483724127797272) (lf 15906218125) (lf 15906218125)) (node (lf 16443482325) (lf 8855464099248444571744) (lf 16443482325) (lf 16443482325)) (node (lf 2023655) (lf 8707745983091911983112) (lf 2023655) (lf 2023655))) (node (node (lf 12416393353) (lf 963877535526600768) (lf 12416393353) (lf 12416393353)) (node (lf 1564823) (lf 9298167905236374257692) (lf 1564823) (lf 1564823)) (node (lf 69825498701855) (lf 1112467182681440268) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881521099734106302) (lf 1152998479011495948) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88521357615247) (lf 102265050841116) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021037) (lf 8265105207707556298792) (lf 139100906021037) (lf 139100906021037)) (node (lf 8121098343) (lf 1153057304628690970) (lf 8121098343) (lf 8121098343)) (node (lf 3326217) (lf 846761398649716762) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3227993) (lf 9445795918614033694780) (lf 11074084997)) (node (lf 15503532199) (lf 125357211287616) (lf 15503532199) (lf 15503532199)) (node (lf 745551) (lf 9150593972437638709312) (lf 745551) (lf 745551)) (node (lf 141303419363565) (lf 7231754255613330292744) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 927837191354310790) (lf 15436636262) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131403384938639) (lf 1117002668952191000) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120885273) (lf 9298240003512342544486) (lf 8120885273) (lf 8120885273)) (node (lf 17114833147) (lf 6936615359831718608908) (lf 17114833147) (lf 17114833147))) (node (node (lf 120409073901723) (lf 1008922877850550356) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622745) (lf 900814494077648926) (lf 12416622745) (lf 12416622745)) (node (lf 6510321697) (lf 135799082041356) (lf 6510321697) (lf 6510321697)) (node (lf 70926889590881) (lf 720654012013346830) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 35736342732825) (lf 13423067166) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808193998979228) (lf 9298194933431208296488) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16040960235) (lf 1153057305031344160) (lf 16040960235) (lf 16040960235)) (node (lf 3277083) (lf 8781713113267584204826) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9445795936206219739228) (lf 9597689991)) (node (lf 92919873962120) (lf 123159530176596) (lf 92919873962120) (lf 92919873962120)) (node (lf 6375989263) (lf 1035953272043389028) (lf 6375989263) (lf 6375989263)) (node (lf 2056403) (lf 5903651732698609958920) (lf 2056403) (lf 2056403))) (node (node (lf 12147957893) (lf 1008913529384468508) (lf 12147957893) (lf 12147957893)) (node (lf 1369155863667114024) (lf 7895963154052764991516) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 14698569883) (lf 1112467182413004808) (lf 14698569883) (lf 14698569883)) (node (lf 68726792364093) (lf 6051252709085342334988) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569869) (lf 1117015865977405536) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393243) (lf 8412499016312405999656) (lf 138001394393243) (lf 138001394393243)) (node (lf 8634112179769926238370) (lf 720654013691068430) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358969537) (lf 9445579720543152078862) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 123708011454621) (lf 116559507521576) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325103) (lf 9371810775139363586092) (lf 12819325103) (lf 12819325103)) (node (lf 13429788193594314358828) (lf 103362079735868) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3178801) (lf 8117450185926272122912) (lf 3178801) (lf 3178801)))) (node (node (node (lf 92919001325701) (lf 3342703) (lf 92919001325701) (lf 92919001325701)) (node (lf 1417261) (lf 138553498501216) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 9298194957620464107604) (lf 14430150867) (lf 14430150867)) (node (lf 16712114389) (lf 9445453616455050592264) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429659287) (lf 878307492130979886) (lf 14429659287) (lf 14429659287)) (node (lf 12416622757) (lf 9150368772665060474908) (lf 12416622757) (lf 12416622757)) (node (lf 139103322218715) (lf 1112510063367127048) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664395965) (lf 8117414146134136815628) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506840682637) (lf 86871619387416) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311917) (lf 9298023796645367906344) (lf 68723839311917) (lf 68723839311917)) (node (lf 1099008066820260004) (lf 1112518859862933518) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 9482770506747171569856) (lf 6051252716781923729434) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 55528357437477) (lf 123156845821996) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744801) (lf 9150666019036560490540) (lf 141300197744801) (lf 141300197744801)) (node (lf 1957999) (lf 1071964470836232243) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 8117414159328276348964) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p43325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6403ac077000201d290cc49122bd485e18f8406a42b1e6444487e2a3ef01448fb520d882648342885213893a483e209920ea4231e9c8e181cca41f012c217520d89361254901520b83e608b2904c8190f95481e20b85cd08a548162e785cd0cd11ee63dc888d0f9146ee15e91ba8fa3203c3e85203a402114a88dc6a1223548062e485c70cd147fe1f781c8a3fb09f401080bea3f714f427951f98a8e11ca84ad09510d547de12a8070a3eb009c22951f383f609f28f8c03f0242096404651c5808a47128f7c4170cd147b62e591e8a3d7043403651e9852e447a8f3c1f304e9479629c81110399478e0f98226a3c305940514b6796de0da45b351df868a101a8eec53309ed476e2a59176a3b3046c04251d78042469a8eac019028d474e209843b22fd474614b90f8a39f123427c51b3808a07cc8d951cd80be0362405c87b10151eae40787aaa3971234074810d00dd4726179810d01cd471e01080baa38b0a5c05451c390f61f328e0c7e105b546fe2e5919984fa466413c51bd911e21128ddc5cb0c4946e600b80b8a36f431c27b51b58b96114a8d9c297044d46c615e91af8b96447a8d6c15d09ed46ae063870ca353017c05c51a78b9609f28d2c17f0145468e0178098a34307cc015519f863219942c8486390c6107a8cec02f00e1466e1ad81448f7f21ec3df519983e60aa28cbc1f304f9465612790d8a327013414a919183e608aa8c7d1850131463636f829302be176c83f809aa317176c8c4c871109510161ff84050651461e17882ef0055461683f85daa307093410250d7805e095486b5181857a02ea3f3c8570fcd45fe025849d085145f60d181a5065121c642b8870a2f70d2409147618d921a743b0871c8c2318643088452895f040c25747f38d3a0f8c3f947218d3a1c828bcc34b04c145de32184768f5b1eb44468794a2eb0c4c18781b4907320e422251738f4a01c48b8c8890f3143be34d90ee8d671a6c359516f911e21aa357c34d0d5d0d56172812906a945b6172835491370c4c18781aa9133226c44c46ad8d360d2c356516b89ae06540955169863e103a8add15b0131459e3d78819911e20628b2c82310d1458e3808514a2c3420c3d0515f806e025c8aec41d22b71eac4078820a2b3209c44487b09027204c40a88968ffb226c3fe515782aa397a8aac23f0b25454e34d86aca2a31a6c357514f8d0617b4381514d8d360d2c357514b8cbe1c1a8a4c3e70c4506c634181b0a1d70d0c3f8c3dd081106660cc830b21d61f1a3c8c7910fe10be617182f8a28f1a7435f871ca28b17c438451438d061c1a0d8c5ed0e0906b60d6831f036145060e3913f8f4644f644787caa2771a0c2f6857d0cba1c0a89cc6870e0d44de2aa857ca26b1a6c33e913106221ab2899c69b0d020d0435651318aaa164a3f6c8950fd91fce36587208f271e4c3f9830aa25f091c30b8594a25b1984194512b85da1a74365866886130bac18451298796449e35d835385ca0d4a892c6bf0e3d448e2e2911ea24305ec0f6511f83e609da386c4dd02851c26386864d0e11447635080ff223711fc2574ac58d3619f456251198d061c2c88bc65d0afd438634d911696fb1a143854b7396fa2dcc2608b768b0f1a6c87045818d3e090c2ae8590882316043278586881b1044187840ca22f0d2c33f86b0a22b310c657874b1965444e6228cc50e5e331a888cec51ed6057c7ac510f82f61274289510d818e050a885c04701454426344857ca20f1d941ee8720a20b0d241305103824644060bb90fca1ff037487ec0430145218e40f85af0f1b1e3443150fb854a43e602280a4a1ef21b440dc889103543d61a1826121e70c7420450f18086061405150ef868e1aca876c047085543ae44587f6a1cf1a6c87350e9808e0292873c34b0d6543961a1834903d52b2e350861108a6121436484af063e1c82564c64d0cbe128a131c23f0b29097e12f831104c52b161a586b095872b0c5628ac9096a2b2a871c34d0d6543861a686b0a1bf2b1c5d28baf096a2e62563cac7173e12dc5c94ac7897613045c84ac395822b1c25b8ac2958312ec2608ac0a1bb091c2aa8590a1b719f435550d9806a0a0c86bc09921ab0b64869c7a3111e1f82868c6392195433e2b38033083d433604c878b8f4a1e2c40d841ea197159c2ec50c98f4e431e43d8848a18b15b401c841ea1871a0c33450c18062094403850bf8b8a114a85ec5bf08a542ee0fd8668a1730a7c2fb50b78236039a85ac81f0fb7215c3ed435986b206840a050b382be13da858c6410b7e17da857c059215b0acc05850ab88ca11d283ec03520fa02660478098a15300e4853c24d214b015c03846af8cf61aba851c01b053e0292058c0910161428601c824f0ad6082284fc087010a42761a4825ca1370d142074883912a220a411c88d1045426603890978faa42564478796a12718bc2ec509186161fac44d87f2a11f0164058508d8c82422e231847497cb162c5f250898f42421e44687aca10b04641945083911a1ee2840c7bb111e1eba83fc87110ae1ea283ec2090f4a1f5e44487d681b3119405d40cf819e0364015507b8d3e08fc194507987c61b2c1b250778426088401550758d3a187c2cbc2470b2d41ce8398cbd0b4e2ef2839c5990b3a2f02838c59918d141be11f8590a0db03fc257506b889e086e107821b0055) (q (ReplayFast.packedGroup 6 0x25a996c41d2657208c40b53298ad6107a993c7a522e24292992c2ab22454c8e1ef924ea643149498fc855105142ee09c84df09c242ec13d531d8aea17ec3429222a6371a14383531990461e5298bc033262b206c97053138d9e0d92988c329261f0404082802aa61b421c05747bf8f7e1ecc057530b8dae18ec2ef5309803e0212983c5690b5d4c1692791f2a60710a4980c6890afd4bfe29884f4a5fb123491152fb8dae18ec2ed52f9a1524bde961841ea5eb03a43458223067e0c22979c4a90f2a208c21952f1908613d2977d2af01054bb602180a0a5d7014485652e982c64432973c49108411ffe1fc87ff10214b962688838a5c700dc970c49108394b7e26a812c914312643344805900a228296ec5db25b7110c27b52d982c62b0296bc5730af619a221cc58908714b1602492c4a5ab21f430652d389aa1fda968c58b08694b3e21a92658c1a495643e882aa45300bc04b5219823649928edc0370839470602880aea3770a2c8d1516b822a0474194515f88ce02f2838c05100dd2b2e02880b09583031c07448a789b2136c2b98668914b002c098489580b2224e2548432911f0acc847488d832a216c445c00b015d222602c8432910f119c8e0488585da48a230cc6191595220632a925490f7023c90c4875811e457a433c46323b5216e049916a8e2b131c56046958d2a1c52389c6950e2504c60498130825f024c097412d812604b2419c59b20e104ae049812a8167024405942f585c60bd217bc2e305ed02b604880ac815f02440574097811e025a04dc08f01350276047809c902b119c8dd4805902a20123e2c8150f89203e44588328f0f222c3c3478f901e1e3a3eec80f0fb91f0640787c08f6f203c3db482f911e20ba00ac88f00291f5644787d48f87216c3e145bd910216f2430c89511251ffe44a87fe90af215c453480d90ae2032427c87b1149210643d88408f1322243c4483f9112218241dc889107d209e444882688fb223423e47f7911a1fda3c2c88d0f0920de4468874906b22344274649910e1922419c8850c9116f643385bc88fb20ec23e4445906a1112418c833088920be41884448ff320dc22247f7905e1112185c7f906151e1e3fb830a802b1e1c00a478f8f1e00523c4c78900291e163c28014a11f116c048908ea33f010421546af8d361aba8aac77521dd12be34f9154890f121c25751258d3a4492897c69f225d44c634f9130a1d71d8c87551078d3a441a871c69b21c5436e34d90daa1bb1a7c86e42638d3e098a38ec69d0e391c9634e87248e3f1a7438f448b882a122a358c69b0d611aae34d86aa8e471a7439145938d3e164a2cbc69f0b2d163e34f858ea0df1a7c83745918d3e16422cac69f0b29157e20b855e884f104c213442d882610b2215c413085541b6350906c895b1a8425644b38d4212ca217c413085d0afe23382be8cb7196c8cf52cd88ca46a2965c7672299448e14c9122a1db104c87652c9891a144a42ac87b10a909ae012826b028d4b1e35285b2a58b0ca408e82ff01cd4b0e40c8796a4c702643d1c7a3111e498a217c04d093615ec217529589b64a52960c03f23414afe2ac802aa57b12a422284331062223c41252bb8892144a43ec85710f94ae60bd811b03d94ade024822aa56b00dc148856d21994ace362827aa56302443cb87af00de02bc086818d03c94abe0308063065116b62c585aca55b107c87b85d8a55705fc954c03b01454a9e2b38efca54b12e4037517f882645fa951c06f0f3f203c3cf408d8d4a316a045c08b002e0232950c6830e094a7e2a28476a53b1b7c27b529b80ae4672441c1110a7e07323fac057247d08c6185864911061fd2114c231003608a215fc067057e02ea94cc48109c54a5e0d38328a52b13643345293806e4332948d1890bb91fee18588150ff51eee44787baa44f01d43e6d2270f9947ce2e691f2a27b019c15a80be908b44f44224429882610a2947d28f1dc23b440a88efea51f4a3c0a6815b1f394a3e7ea81551f014a3612a8074a5171e5c944c88f0f454a1e6eb8dd906514a1610e825ea5070fdc36b8a46a5031054229527fa43e28f293ec413009a10aa93dc02f245941e617690789093212443d881ca4f3130c27c5277868607b293ac01f017149ce9398f1302ae3b5a939c15302be3ec2938c6c90e4149be36f85da978f2f1c5d88733179549b686982daa4d70ae41945269868a485c091526780be499601e8082a4c71e5c03752618d42019425952298a2a144c3628685245149261ed924903650d9617683e106c9497e1ed8407062606ba92ed25d02b2053c0ae8ed4a4bb49740af81571d99497677281531f09496e36d8a46a4b31b7c5235257a3a2097a92ac65d0b92164c3135253949228f43998a44a4a3150427b524f85da0d92926c2bd2497172c13b52498626101a258c6a10961491e36c86df1fdd491612a82dea4870fbc16d52418f46223c3cb923f822201ba91ec5cf0cd148ee1368452a4730a5c91bc1f304f548d62e582788fd3203c3f4523383d207941a28408a4630bfc113522f84b2047c041522d84aa4292915c5cb232d47f6021816b018e03ba8e0c2bd0b9647f2435c86b111e4702914c497240e19a2913c87b0f35489601b85672199488e209842ea44314fc27a521f948611bc51b521d84aa486e08880748f3304440e340779112) (ReplayFast.packedGroup 6 0x18bc2ed5449a8921e9a445c88b02554c5698a87a4a9f7432427a54f980b210d2056c2db0fc21f7c94490870132000405654f7829a0a2c04d54f588a204fc13e54f3820a03ec04254f1806e522284ec085010e08ec84e54ef88ca11caa76c835102d46168c2809ca9d70a7ca74c5c504f5539e42484f8a9cb115c254940aa9c71244a70c41d109213d2a6fc19f017153760cf92cca9b7047ca6cc2fd01cd535e0a394d5804a09eaa69c49109e5534602b8432a99f00dc04b54cd818e532e1ad8146a99344cc11354c78e461c74187864d22a5441e35f9106a98b00ac8c3824106511b0636086c308a5530e00b8021045d0b0616081a50179530656290e1085951ee01a856928f552fe2a38476a97b1af48b654bb87ae493aa5cc6b70e2552de7ef86d71fc552d634386c5249e0c3c1ef9123061152ce326865109620c7c39054b18c2a1c8a308c6110e3d52be0998364a95b52b45c58b870b362e12a56d4ad0b52168c62f54ad98ce167463154ab8b7e17e2a54c6bf0e41477626891dca94f00d41488098a94b15a483e54a38b1652862d7878d1055527e1f48724a93b122c9d2549b8a26146426786d329331fdc43485daa92f16fc2fa5433a8664432a4ac4510bed524e0b484dd0a255246155908ea91f1144289548d8086061405448a189422282a45c02f2913056c04b5487a61a1e52a42d0c709e5520e3c487a4a8534bfc2689428a9030aac05e547fa5a216dca25547da2de1762a3dc5d928f341fc04c547789aa20baa3ad0870fbd51ce2b38639255951c6843944ca8df00cc970546d8f5e51ae40c841ca8d316fc31252f5808e4bd29f2c68b27c94e462e59390a8bb0944a2e5467818a0ca2a32c7d70411518e96a87f8a15300cc85454618d8a493aa2fc03125e551760188569214e425e84b8208a87700e4a1d50b5a16a0822a2dc03309225166910945790921072a2ac79f00e1511600f80eca15351148545453801601b2a28c8710ff1513e01c856d0841513602c845b015d512e4138830a39700cc8e5841ca893431c9105447a442210c4239083103604ac002841ca88b1e5c2b68819083d510e29c819308be0164254852510b251063db93dea5eb031c8fe92f501514f961118308a15b04449f2446188c242b2a1fc6d70a8213eaa1ec18d025550ee99490b5214150e641a8842a86f145428986850d8219a2a1ac48d08390f8e36583e30e3d50ce1f08146a8634624999542f908220a2a16c4e109be50ae2b785750cd150a68638444a84f4ccc9ef87b71099509625a8432a7cb01449f2542389523152a10c4d524431244910541f8ada424aa0ec03d093a484c07480ef0d16047c184541b89521492a0cc7ab0139505e194811f24cd505608384b2a12716dc849541388521a242ab84952479504626a93f50a6a420c978540f8d0615faa06c45d0fed502e0a684d70322149442888530f76209c095800b086550263c5809ca80f056c43d5405892e4e929bdc1f326f549ae15a926aa80712e40e353338a6a4ccaa00c2ab01754ffe0b780c7028d4ff69fd87f4a5e71fd402b845725e54fee3cb928924514fe610b802aa7ef0c3c0d753f583224fce26b812aa7e301940338328a7df013427084df25ae488a968c45925a14a5e0d492968f7313540c7812b0f72071a920c05124811efe26a818f0f7e04aa9f6c11f255d4fae010822ca7d34a2c3fa53e7831a02ba9f2c1930a724f7c0e393e3a3861eca9f0c795210e4f7a560c16f15814f7e22f8193015d4f7602c845b031e05349edc0af2112025a9ecc6fb093e145a9ebc33f02454f560889070a7a700dc2b393d18f16025a9e7c27704f608ec9e6c3df05854f2e29984f2a7930a7c05453c78f5a01c29e2c28301314f0e0fd855ea78312a49d453bf8b16314a9dec34304b94eee22f819501654ee606380e7042200aa9dbc0e70d1a03a29dac4a918ad4ece25492ff27324ea29d8c05f275f119c8c053ad8a9214529d5c33d06114ea622c858b08614e8e01b828327454e9e3d7928901314e962e185c10cd14e8e8ad9328a743039c074939f8d1a0c229cec1fb0b054e6e21a82ab0b12188a9ccc827108d4e5e3c685b2a72b1a9429b8c8ca7274a5433485c308a54e4615e827ca71f20bc428538d8826114a9c5c4e106c6051a9c4c45f15954e1e025842aa6af117c9ab53858192122a9c1c25f13b94e062bc927ca64b4c94847537f886a4564847537d805e0a0c12691a30f521e943ed91711036467403a841d001a043424680f1840a0bcc075c0f1003203aa9bdc29904554de626d84dd249d4dde1419375849a468c9b9d28b23394dc613f85f6a6df09fc04c536d8ade15d421192950a2e179e2f38452a6d7137c3345369a51602629b3c2bd22454d962fa93638df64a063749295250219a29b0c19f25d14d6e9ad927aa5474a8c416535fa516025a9aec28321524d6e94591a2a6b345c40375357832a02ba9aac57924254d4e2548b82a6a312a4526534f904a4a2404e534d8dea17d29a5c7af26934a2404d534780a201c29a2c24d25354d0e3d0809c8f0701342bc92228f031e0c3c086bf0e494d061f186cb0e494cfe2aa8590a67b1d5c383533b85560b628b9d17301394ce605c806506514bae23092eaa66f095403892c308394cd626a812ea667134427a50858242421297fc4d125fd4cc6410932f8f56))) (q (ReplayFast.packedGroup 6 0x56ae8b8806b2a0549160b590fc8f6b58cc7f196311f5656ac7b29245201a0114b0b905125d60acc3da87e72c2605ac0545617a48a4034b198fe30c52190c82983f704aa585416e961d0fc5585615591eca48b58cc7f196311f5656ac7b280510c520934018961520a2190c82983f70086585c92287e322e258d6088806cac2f09fc14080a902e240a2b0ac031049a58cc7f195ab1eca014431492eb05661ed43d887b30fce45c48e182dd00da0fdc0e181bd20a65854b0b5633ac623eac0b280a3008a4e0e806824d040601ac9c155f1abe2469ab18d62b2b563d9487890452c624bac828864322023f8c206925aaad3117cab45631a1e24114021962b205256ac7b296311fc605dc05156318f66470c3da87e70c52063c1f795dd0a82414c32190510566095416e562fa8ea0b62b12c0452c4958b60c48043053602a2b15c18321f9585e02195ab1eca190c05490510566585a150c04505420292b14c44f0c4d589e1f78882ac4b0a840545623910a051ab10c343081d56ae8e895aaac3f08ec130561da2e2486aad5d101040640342328473008614bc2328fe301460294b0e879d0f361f9c8e196172b565852b0ecfe300621fd2b0dc76f03d9080eb0d806b04be104480682031e1a00c41268629278a43643d282ab22e201c4027805101b23d92101c24d22023f8c4f2961d00ea1e743f3820313b60fbc0e0902903062662101c62907d60b7c13f82810406029c81483a513ad586e035825f2c364032b0ec1111fc5586e126961988de278ab0bc62904fe584c16c824d201958560a591ff030640a2b09c62904fe0a849219028ac2309fc88f560f8b96189ab06c05925a1496e272902920a61c241f9925aac17113c0155609895229b2a43d48700dd581e08d808aac0b031c97484df0e1a580e9db84a301d1580618083beabff1c4452d50a78062429aafec4592b49499622c92652b4957ee2378a7cabf315542c755f790b21edc05755f58d4a295aaf9d31900e557c63f98626abdf11bc52955eda39a3d92af5c03b014957a602180a4abcf015c852931925a1579615990d5a1aa026aaf1c17903d957860b992a8abbf032c0ce8142abbb05748ff55db8602089aaecd5d904fe0a0c88f900cabb3026404d803502be403481495d7852a447aaeac17908060efaae9c25703e2089aae8c0c5022e03b2ae7c155025557361db83b50da6052c27b95cba192026aae4c2a30b8a56a2ae3c5770ae219a2ae2c6df0b6e4612ae1c3ab0e1157061ad8278a3eb13841af91f4ab7f1c042a381810bf614542bb8571252956f614c9236ab7716fc9388452a73701648438823273602c2adcc2a7014d510644a8059288220b2adbc05709524c8421955b589aa054409555b382ba14d4268929cab6300ecad7c29b014956b60ac809cab570634a4055a983e60d6c13d55a788a2178c28b55a580ae10d2ad1c28b013156862b78575252a1442964c14b2591567e017815b27f9567620e884909e54b9e40d92e6ab3711fcaccc1070961565e0ad959589ee4cbe997884ca9f753ec04e5593908e206c20d55918dee17f2ac7c15b2b1b53ec04d558b957e06caabdc3f12af556260a9888cab0f011c911558580ae01ba02ac0550f25560e0f9822eab03482c154557f80664f52abec543039955ee1fb8fd88aa315441185579829a533aabbc31f061e048aabad31900e947d68fa8146aae726c44d284b7134d498e0289262aae326c426089a8aadf0124076956d804a08b29f5d3eb0105511601e9445010555ae22d888880ef01dc3d25569832a4702ab3c29701495596146809caac7119405c55618e021bfc2be555f830e03aaaaec5090d0a1c0aaadc3e90e4554b6a968f490ace3d3aa96c56b0ad23d92070c0e101a600aaa8dc4b115852f7696b8bd7809a488a5ead51b1716167c5c34bd380a2521c0384bd1aa5e54b25e7cbcf17ba2f4c1b48bd6979f2f3c5ea837317a12f3e1b6837d179d556612a90dea4c700bc9315557a0f21892aaac40303d1554e6168c2f097630aaaa8d0790c4d553e07e80f9005555360bd849d009603baaa5c037013155266b2805119dd551e15b82bb065155160c095438df21462aa0c24f176d54fe0bd8518aa5f0a2ca9752c1889a4b02a9ecf6520963eac446d083210e117c446553b8ace107aa9cc63f295554de2b093d0aa6b4b0c85253d1806e4f42081c103005554ce17781fb252954c634f869d0c4d54be1438283200554b67778f0305023bda55fc3e507c2469a55dc67f0d61227635b94b90dc62186430889c95732ae4a968abb09762afaa96c4bf097a316a55ccc511572131c62b552b861a1ac2a94c5932959549e1439518aa4b09541278e889ddf0a2c14282891ddd548e1459518aa43114431f85f4aa3f168c594551d8ffa2242a8dc5ab0b42319aa8cc03722b61072a8bc69f0d3a1882a8ac4510152006c13d551382a6026aa88c04901cd543e06280e6a66f00cc99b550d889a0c6c0349186aa17159c2b48dc2a1030b6ca3a908e98ef421c847485ba102216a561cac318de31c663884bd097231da638cc7109863232637c4c50e2a12fc6375509a11e35eaa33c04901d603a41759466aa0f10a42c25505aa0a541c63085a918d1541e2d385ab18c554165c48b8b0b4a2e12a81d27b1d3d54063d08098a9ff118c3218470a61b4c343d054fd8516) (q (ReplayFast.packedGroup 6 0x212a06c4d12819590621d908aa64f4c9c04c563f850602728cdc05f259a466c8e64713879e1af41a988050e254a3e06381409127115c44946e38d761b8a92ed25d251d449e2ea86e090271ff489343f98cea0be219ac3350cda0db435d83f910261b82b1ec33b2c771a1c18456398ed60d1c8a848998cf61aaa408c6bb22d91fb61f387228f233d7c0ca903a87931adc1e487eb0fda1e4444c8811112e1a541fc85350dc558dea418098ac670f9ca5455cf89aa573c8b0809aac631be428a56178d7a1a529fdc02f00a24fec03856018d025802b09c3db081558061a086b0abef0d043408308a737116c9cd55ed8762145aa9ec80b0f4d533621f80aea78f1bdc2fc525b8a8e144a8b1c7010bf1434e0c091629bf310548364a11917600aa3f8c75722a104ce1a3875f0fe1004e6fc8dfd00263a7c9e38fe31422414c1fb81331eca017c96691cd21a6466c23785430d4a28f48aa8a7ca3370f94042808729e6047c11d8328a1a7004c01e8e9e840b0b6c869809c826702ac9e38fe31422414c1fb904b032614ec92d8f0d02663eac0a681c92a7a1f22099c0ab278e3f8c825819324b63c34508905307ee04cc1029029081a0a1c4fb4205826602ac9e38fe32096064c92d8f0d1422414c22b83f70c520d6c102919b05064034ad491c988a2070a102c2ab056609e42e59050826702ac9e38fe32096064c92d8f0d1422414c29d83f70c5209fc05682ab05664144099827f278e3f8c508905307ee18a41ad8295234e403401281ef003600d412782df0fc21f9494487d52386027410281cb02964722099cf0d278e3f8c508905307ee40a420691bf02b226f409989a0a4b74f1c7f18a1120a60fdc0098e9f0076028cad880a523d6496c4de904502e606b2508c64320a2004c74f8a1105560accaf64a11a0964f1c7f185390c8641440098e9f0b1653347b291cd225e29e42378a10a99b115c9e38fe30326533405953c7a78e11947b2846320a2115485794cd2095511635590e7226619fca2255e594fa12f44ca55d985be434c04d53c7a78e412aae6c67f0b0d2846508912f14a545668ac92d0a78f115c9e355ab84ba022aa81ca57287b438c873808aa78f4f1c8fc90450a6212a4a1e8f6500b2533423090510c86414c3528a4d14ae12cc18986b2a99b1ec44138894a99757dc29254538f6e2162a1ec0131d3e017c05c94dd03463eac2598a6d03a64aa44d381551e194f1e237845709524f1c44a93a908663d94828804f0172068c32184b320a6506e29b8a6ca78f004c74f84a908ae20b43db93c70a6e414c32190510b1642bc7b2805f017247340d1912f096629ba9e3c82910aa12a422b846f14da4f1c25984ad1f56041c24292e8a78f004c74f84d70a4a06340ca92cd1ec94f161a48328a707439c8718082a3d70ea4206519b816651d416d4dfb89a2506a6fbc15b01351f8e01f82fb04b2089a3e3d029050e3c323dac1892c4919e6143815f013519de01a93c483cf1374a6541bd8df2100c0c0960080271f8c3da8f0d005e18a412a801320520a1c16f83f120a6190c0de4013a706004c15582550f6a3c3401781f3052a09dc2e581bdabce4142009c0130fc618a43da8f0d04aa0b741f582d904fe0a0c80681bd1eca46c432386f9030e58020dec7b51e1a1f8c12a862905b20a0c806827f037a41442e595a91f56079c82542038dfe19a20f3c255005e117c0ca8bd2837b01443da8f0d04aa00bc0cdd3c725d503ce0a68096818713740ba919a80ab0ca4935835704e9004e3da8f0d002640a414391a32b561e92029c35b0281004e82282030026093414a900c80271ed478687e304fe18a416c82df078a0aac8d187a7218e1e948b887a121061ea43ed8367005e023c6fd8df7052a403402a805303863eac0aa84d503ce09f48d3844b0b6a4144af282af1eca004c036804f001650f405f401389aa420c19980c30f0e1e4c3e387eb01e60814009812b0fee06f422e819a81e70be433c867509f1030e06180f30255070e0b694cc80a70d9c0178dfb1bee00940f7801b20fa0814179832d0cee0be43f5805300da04340e180e709aa05b47d54055852a403413f8367005e37ec6fb8451099e079c13e802503de006c83e820505e60cb433b82f90fd6070c036805380a601520e1c10d01ce03b40a58179091a3f8c0e1958c83cf0fac13f802f06a20d6c1cb839d1f560554096812f031a002c036810d037a03ac7f1848d03ce4366297958c84071ed47869045005e01ac314820308a247ac02b945321b24034ad48fab02aa540aa29c7b51e1a47ac3f1802f0c520aac88f82772bb2403401281ef00361ea43d282830fb645c416f820500da514c8e451eb8496093480683010092478a101c7b51e1a41143f1862923d64034101824d0506436416f9453299a3eac0aa8af0a8a700bc9e287a522e21e84841824d029605b40bc8fab1fc61354ae68351025a04bc0de9452ab9b0fd401793c50f4a45c43d487db07d60f141558283049a0d9c6fd8df704ea09e40f785cb04120814828867705e60be415795cd0fd6070c3c9805300d947ae3da8f0d005e01ac8f5814b2a07025c3d291712a0547ae02481f30602089c125822f0f6a3c34822802f299a3eac0aa84d5012e1e843d2908322e2584c1a8812f0182002c8f580e6ac270ed41de876f22751f8e3da8f0d0fc6) (ReplayFast.packedGroup 6 0x1e3c105843b233e0104170809b012e00d46e6828b0af2389a170ccd305c2052c0aa815f02b6366c6f38db9018e0d6408d94db255e02123c7c0151a1a010421d8429091a30446a4809105d20b9c3d087a7218e474c70880590f0a00d46e6878f02963c1a3c7d2ff1c39082e8bf8e10802b116c6088d49005e014404882e905ce520c6088d491f4a3844017809702aa057c6cd8de71c3a134400a4053818e014a00acc111a9200bc028820b01220ba417380150f1e20e43d785b515960aacae04fa598223524017805101220ba4173845b0f0a00543ca923f1b72151c0bd92b09ebf0124aed4f0782aa057c0ad8d9b1bce36e406383010236544274cd1db2592533a60bc6450bf1304610595e89017011c05447d382de46aa1c6c43b233d082e13f82e705c6304414d829f052e379c7138dcd182e34342b4820b007237fc8e98e110dbe0e3412782068417304414f8e27052e373413f856901220ba417382e304161f4c3ecc0590f090e363ec880b05ca0b8c1c6814b2551305e0288031049a426460b4c1184fe02446a48c111a1a014474c87a923453a66017827f0fb6305c6e682991e0e389a60bc2e705c6460a608cd4904fe3a646e682991c4e0a546f3809100b23c1c60880371bfd304601f8cd305c20b94171843b0852467c111917f0932384496b86df18221b1460b4f0785d20b9ca4195a29d33024417482e7006a0164b1b4deb8c721762444c285283d1e4626e81750a2d0d660b38358887f17141ab8278886f10dc74c843f205a010421d8429091a1e44783903b1bd640d47d288891fba4ccc42687ab0a9a025c000942729de3d7a444d03b086e3a6421f902d2c863d7c22f8deb206a3e94020843b0852123497f84a91086208c4444fa5886e3a6421f902d0876467c02084290d121e44783814b02b605547ee8fa50236031c04580e7043e4eaa6f5c4371d3210fc8e9902c887f10dc74c903f200e10fc81d84a909ae3e946f58817104622249d48f5f2762410281fc4371d3245647ee818d259a3d7c0c9903aa00f45647ee94211f4a37ac40b8835207637b629c84a908ae14926f5c0c7086e3a6401e91590f223c1c01b8ded1bd64ca420f91db200e159c2468491207e40d40b784dd01de03a43868147067e045c1f0832903660ad48915421a2b23f743c88f07006e053404b87a12106208c095800b112640ea8acc7911e0e00dc21b8e991bda37ac8ac8f5f259a473481d84a908ae046c933823b22fa096480393290506205ca1d8823001a10ca8ecc03d23b145663c88f072746401c8ac92891032476ca10967ca2b3116c4128895207542be02c845b22b242bab41c34d22a559662c58862a84310dc74c803f0f223c1c6f68deb006e533c20f95a30132052c2b0903f04fe448c0f985c504f608ac11785fb296a0f7c12c825709ba577c19447918f2210dc74c843b205a43c4a109035108e124440d841b0ace15acb4154218f2210dc74c843b205a4aa40a596591f4a44048788fdd284240d2b41d03f21f6401a3c8d6591f4a10dc74c803b1bda37acb4192ab206a4aa48cd903b0f2214c44df81d3149d5a0e7ee96591f4a10dc74c803b1bda37ac8cd8f5f031e06b44df565982d65962b40c29f2bd5596621b92a91d3159260a1844901714a969528432886f10dc7ee96592c9159fe24892feacfb124481a567b81a200aab3cc4ff08a559de98b87a4aceb1234a8c567380a24f7a21bc437205a00cc979903aacdf134427b566b84aa579ab32c28b2449597622991ef882a47bab0ed61d0f4958d697093e190421e7c3fa523b80a24f8491f51cb84aa5154867417382e6137423280a3014e006400e923b028d2b1ea4681850086031c26e91fd01d2145c343833f052e0c224c7c0c7239510deb32806b2cd60954b378ac71ebe0afcb1a90ed2b0e55d4b2e8261220a0c4c88d8437151a29cc23795e4886f10dcb39846f132612fc5384437886e131c4c75673931a12fc536565d93d227944f5846f086e278aabac67f0d5510de02b859b0976131caba8436ac6b599487482552cd6011c03596350852436c94289e913be27ac23784c113c558d62b09665158e3d7c874827f008e028c0a5966f08c60954b35965d207e37b46f5848d08461a24a77852f240640d48f487970fc20b6415580bb017a013c0e98fdd2c6a277410e9006a3d346f48b784f508861762563c0512cde118c12a966b2cca011cb2e903f082601ac22d9673214a1e743ca87e70f1a208c8f48433200e097c252856913d227744f285b308de108c5635673acca442c0a58051000a4404878816b1fba40d43df8fa4ac6b00c4b1a5615a7361e528f4d1e92c2a0b628f4c27f0152172c8da91e924720aec3678139249d59be12a966b2cca597403586472cde4744803567184fe43e2b37c1fd2cdb097c4f4566bacba18e481f5669882646d2901c413092a13f49015665acca3c1ab33c58b14a55996b2e903f2cc700bc93d928b2b45598626884570fed597e3878620acbb5964783829f21d1596e02b8892acb340ecb2bc057112620b43cf927aacab015c3d096539046224ab28c5c504ed4c4e09f9312a16b42d420f4831899e20c2a65c19308be14d426894caac9f031c0a4564d88be02bab25c48d23b55156a2a8820ac934404783564781220164a3f564588fe12b2b21c05f259a010421d94ef03ae)))) (q (q (ReplayFast.packedGroup 6 0x5e0e3d595a2af0321ccbbfc7ab0ced5df620b81f500555dee29d977987ee072abbbc35b055136e631d8db8964716a45915775848e1652bb9c1810a315dc62e78276aebb067cbae576f86760ca2bb6c56125255dae17682ef234d5926b2491e0aed3539c86257678922539ca37576595922df2bb1c45d2d1d5d8606484a2aebf11748fe575da0760d6c0b38451028954d601990cf04aa54d2badd1890bbd592600b8019033e0594b2457598172007c073833b03c55d5e17f80eaaeab0a2436f85deaea7005c9d75751833e0d6c443574f84fe4c8aaa8c2bd03e655448d8574d8dbe055c27b574ba0f246faba4c16700a55d1e3ad9124ae8b0efc13383b8ac8f00fc0909646ae8708ec12e574187b21022b9fc41f21ee1772b9ec0c500555cee411965aae7316dca065737831a1f4a9fac7bb27e95cd61ae8668ae670094a8847f78b6e11643fb57318b6e1164417572f89aa516ab96c77908195cae14486df23f95ca612596d6ae4f290c548872387ba1c8aaa8c2952aa2469a8c0c467009e4602b92c19109ae14a2b91c0c7035d5c86410879f24355c7e3dd812cae3b0634096571b8b6e176a8c8c045052e464296ec2890dbe057496e5719845a0094077571781de00941175715a20a039aab7c2ff2add5c4e40c841f2e231584ac1570f83e60a5417d822ea393472481d560f88ce1a7434f82bd2c1d5c362db862f2df54b5622c92d4ae1713446f6570981265c22b71c11f2dc55c2626b938f23a9594e0009652a5ab162c2b3862f0b6e107c9568863103e0b1496a5707800a420cada5459892213540a89458ae0b23544b884bf12a55c0e40f88710bbd5c062b690b4adff0f6c1d48406adfb198c2be40cb819600aab7dc0390ada0a1495656f985d60bbc11656f785e20bac07656f5800a56d2b79c11f24d55bc617582ef0ca619942be822caddf00f408b80c501d15bb62548430add70c740d756e984b2095c19456cf82da051a917d22f2d9d5b9e25491d4adcb03ec19456e385fe5442921c28924855b5e0f996d6adc30f841dc56df80025b7641192d0adb700ac062926aadb3045c062810a827702ec223844b005609f405b810102755b5e14a8f5eadab0644b6356d3852a46c2b68c5cd0f11511e24884d502a2511ab67d4db035d5b360a591fead97123420d522f807e017c9179296a46300fc12c9230ab070a54ac156c98602557ab63c14f23fd49be144926eabdb1354b635499839a211427d51fd8b6e18bca4c4ac7a3fa05ac26e948d2bda2b1ab63c15109e95b161fb853b03915b0e063816d01d15afe0f996bead83137428b56bf86b60a5413a551590e217728eac19109ae14928c5d5b30dbe462a0b8c29b06b605c4a8a91d501515af68b787e0ad771c4462456b9818e05b4a8856b790aa1492b47c0932d1d5ad62b682850bb150dea1b8452ad672afc0d7413b87c204ec0d756b182d64a3ab57c3f705bd5ab60ae85352b6621148ff56ab82b207229ffc4dd27fd5aa602f803f230d5a9e02f843ca7f308949fc56a58b3e2a12b27d64f03155a8e01b81552d3e5a86864809cad3f13540aa84f6ad3b11442fc569b833e0512ad3c5fd2b4e17eab4cc159205d5a5e7ed815f1fd911fe23f84a2a2bb457404e569589aa134473456938236499ab48c15b26655a3e26b87f6ad1b135c0c8812cad170bc41768146ad13040407d9510ad0f3f240aa8f7ead0b15842fa553d8b8a17d293ac09d2a7a0e22386c169033e49d4386567d83e64c8ab23c259010558f63d390c72cfd58de2c595fcac2f061c28b560589ba070aaedc0c702da012418080eeaba713849b5532384f64c8c13b55d1845e40b42fd47bd8b8a1ef2ae7c025028157162e285faab7b11442fd558380920c04ac155b7809208ba932c58b24c956b622585faab531a2c18455458c9a19742c15339a2fa4ce2a00c04f2801041e35081070651544e37b94a8aa1b17dc2c186830bf153e62e2827b1f4a4e72a6dc11724cd42d601c90b4a99b1164b2354bd82c658121e4c72d079152d614995c48f7f05443df50bb88a242ea9dcc04927711ee60a887b8a817115ca0552d381264b4aa41c1552b9d0cd63a08334a8f7115cadb544188b65102a24c29128f54bd697a9586a8230544a085421806648fa8c6c08f2319225622d8894a83f00bcad653c38526544a637c10d18dd4ca601e94daa5930c64a8651ab80724ca28c1c031265110fe14e843ea29300f4ae85099807e574a820c45b29f140fe1e79616a0770a54ad450358a925512816c39b2969401e1e794bc8583119c1604fdd874e58f27d2c5c52b793c1e02384289c4f17349e144878d42121a70ec67d0d59384622585f89bff2a545248741152d379e07d81b29b9b13740b485149b730fdc16d4d9b87b20b0a6a4c33b081d334e38085fa982318bc3064acb8b8a17e241cc4d10a491f660ad944929e11ef61ad94d502811e3e0c680528f131a2c2be42e9807a046c96c42e7a2921882170c4a904171a9462b40159822352404882e905ce00546ff80370416533c3ec87a0841730446a480151bfe00dc04882e905ce01643c487b104160634057845f1c39082e1058d9b018e30446a4814b0e1a4a3c708815f06b6379a105cc111a9200546ff803701220ba417380590f121ef43d8820b032a3872105c2e905ca533409840159822352400a8d0d0876) (q (ReplayFast.packedGroup 6 0x63c3df8005290d639e2328476ac9b0144b2649d593d2276c16689d4b1cb0bb4178819f02c60502c71c6530cce0bac17884a301dd42de01e90b6b1c31c04bb958df801a4282c6ec2ef05d6012411658cb8546632ac6dc17d2b7163660b4989cb1af05549e858d585560accc6258d3849e0b62c68c5ef29d1633e1768fa4b19b0bbc175857904595f7e2e297deaed70aacbb558cb85da0bac38081810779632618c830d05de0bac13f82851a5a01341308226b18f0bbc1769390b18b0bbc17691a71c51375e15183b69b1b62746c64d8f85da056c0a68dd727fe363ac61c1350315630613f94e8b153013415198a8b17f0a74a74c2ef05da53a2c5ec2ed02be054c6d793ff1b1162ee1f788b2b1730fbc47b58b7852e62d618c831705de0bb413a827b0b960b0a513c2ed05d628865108a2706e6291ac59d475248553ae17782ed29d562c622184f8b15f012c24e96f6b15b0c5c18d82ed05e262ae0d98140b1530bbc1758579045d629e15591a6b14b1b4c27b58a380be6192c50c1753139627e186831b0245627626e968ab13700f48c3589981d20cfc07757c1af823a42c4bc6a50ea962562b0848d08595b3e063835f2d9d61c60ae9870b12750343d058918da6463ac47c48d2bb5623688d85168ab7156c2c8588ba19213eac44c0010139593e1a8964eb10f4ab4bc380012dbb5b74434458184c657e42c0822ab10b031c0c55883829a3e9a305c60b1055620606480eeb0ff104c0c3870122fe1274909936d0892145abdec34502451d4636c97bd0ea2213c4375853b0a61e92c3ec5c5271961ee22c84a92cb61c44c3cc82910aa148ac3bd02d01dd52862b5858b04a25282af3c0312bcd61d606396cea8ff1164a3f55e784a2579aa0cd41910e561ce268944ba896596ac1fc6d9307d5f4636b97d0abfb162c31582510ad25286a5095fcabe7015c12895f325a161c636f84faa5e3596c78f52d3a5a64bc2c37c4d128f54da61489368b0db1a942548c8cb0d71e342d85869897616c2c33c16b221561962098041230d2196885803d010a037478347dd8b5e1f744325565806a5592c31c0011125618629c84a91911617e2c584a914dd21662ca8a868f831f0442c585d897e26429a7d34f2781616e2548ded263e4ea2c2cc0410876466ac18c00d25a103fe07f84b2825712a40c891d509ae053c42888530f76209cc18812a90f321dc43c8819104e107c00092d09a43348c6908328aa1b105c227950cb0af162c3528631197961562b59658b0a7206c21058518b16280ac27c53929c93ece0ad8fb2b09b056cb43584b829a3ed2c24c0fb2741611e7148e2d0651452e328914aa82f536ca0b58459b6a36dc194569982b65a62305c87d0c15610e07d81aeaf331c04bcc58418df25e62101c6ed040544b632a912cb047608c79e81591ead5c5e24b80c901d1455e180971698d3455c0ad814d1ccd2f565ea8c6918ca168c5c4571780925c5abc4d7891f4205647c4583f87e60e2ac1ec3af01d960ee22d9486b0731234a365837b06e05640af8feab06f3f640ad9030ae2f107c20e8561091a5c5ac1ad4411f7160cea388816b01f603c2fb58318016224ac17d4c5048a0ca2a9bc5fd2d3a54dc28a582d86b60522c15d7e71129603e2e2980eb05305544465827a5664c8ac12c43d08f1608e0ad815f1e71608601b815f2d42607e36d91dcb03b12a4c0dc5370e223242c0cc4510a2d605ea208eacb02b208cc04581383ee09f2c08c0370fe954de0a59536b01f0d6c2fc86fd29f13ece0a68fb2b01b031c0b180e6b0173fac0aa8f8887370e6c0775809897255aac03c11725dd60163cf923eb00719642515157a2ae39dac00d3192b495ffe3888522ab4f1c04ad357f7a10e5fda9f6c03d010e4fb404557fd87ba1892bfdc16d22195fe617582ef044d5fde3e9818d2899079e0ba81e6afeb05640ad8e90afe7118c2e5939aafe310f423a576f85d65dbabf7c79f20e15fb63e9818d2fd70444a4357e9849608a2bf3c8230f415f960e184512b815f8e38792530e6a1cec53e57e1806e4ab2befc2ed05de09f2956c5b70ace18ac95657bd8db25ef2beed7a528dd5cfe2b6973ea8f351e42ef57db8042006c0424445888a5f6686384f8afaf197c38157d58d061c0abe9c39b04f55c0eb81841eafa316dc31685d6af9f151c28a548780a2521abe6c3012e655f2e012801b01dd4ac6a3592b0af931b5c54757c785d60bb41da57c5889211d2be1d6752f755f062688e92ae675ccc7af5315a62a0272bdfc56d2e064312bdec62d2e355eee2a394bf02f64aea945d1a3251641c2bdcc1ed2c721462866c56121995edea3887a0af6b195c2be57b3806e51e486557b1883210f2bd7d5d302915eb62a58478af571ec44138894af5300dc248815f22b952d60af94b4af4f1244a8c57a5ae76205abd1d28910323a62bd0c44708ed5e7e2a294fea4a3056c928579d829a0644b6252518dae4942bcdc0370a221454246814b22b95e6626e81750a295e5e01e919aad730c04b5c52a580ae4a92b60c16f2d8148f613e91f324795e560a6953681e300340785793a0f2221a03bc24d00ee19dabc8c5392dcd500e25a9402af1f0a2c949578d82b659be29a966eaf17061c28c578982a605347ec5543830e550abc3c5b70c56432aa9dc0372a755c8e0629722ad1f115cb47578590e6) (ReplayFast.packedGroup 6 0x5cc817815b05161b5c31c8df7086e1ea443885d92126110c81c99132b195abe6f08ddd1f3e409cc2c8f590876467c2b08173205e55f481b828b0dae10dc43395e1a07231de84982b318ed55f66f08ddd30b23d6421d8c4d211a400481c8633056646527cfc173205e1064abe951910ea4e8c145814b02b6055480090371fae3e7c7d2836123420ba2abec173092240baa6dc44b0be951b631e96aea82712440ad94f10a7e622aa07d1011e014ff686d9575241d4db63528a92a6d30d447d252b1853e40da8dcc465275e172c15e80210046114c05e9313234d05ce8dc8fd70a8e37846ee91011e0205cc7ac846524ce3a4c9589369204e40e4c889665206d499e232854724cd4da68dc8fd722023c04975c02f2cd5499e08d91a9239a499c95c81a3034a0d0cb749742a56305cc7ac846523723f5c2a394ef22023c040bd8de11bba104c909936d22b3598c81b417388b646e47eb91011e0205ec2a38173091a1274813803722b23a4c08d81e5031a0164a365159a3723f5c8808f0102e612748138037091a05ec2a38051256105ce8dc8fd722023c040bd85471bc23774a9f92bb0a26113426d84d927fa3a4c0b9802f204e484c8bf8bdd26da400481b9369214d05ce02884510da646e47eb8173006e503c3d487a10f4a215c843917110364bac058934720e2476c81c82c90596131426188670eaa4562a07d1a30cee09fc80081f3304d4ff62a3817b0a26136408d96ef2f72546a8dcd0f11e0246e47ac81731f3e4ff4813803727b94ff68dc8f5902e63e7c0c7917f0876116c749802f2fd546e60b98f9f029a37846ee91b9204e6164749802f27f946e60b98f9f029a533c3d391c3036e46e4749803d239a4b3402f83e5031a50549e888752e4606bca0188b90ad6123401594db22920844800523f87ee0444abe51b982e63e7c0a694cf0f4a45c4c085111887611ca6edc50b1e0d0cde30b90dc82e705bc26e91111eb211946f093ff110a151421b852f0fa606346ed902702e63c0401b83371fae46e47498057022248fc3cd91c32ef146e621b8fd71bc23774bcb846f081a0fdc31e8a42a223376c813833709ba02ac8888e932bc23c0401b87d3018e05bca19818d03665134c1c96eea223116c6ed9027066e3f5c01997ec9bb713746ed938d2222172c81c5111866e3f5c8888e9300ae46e47ac81731e0200bc91f93e78f2a208cb1b51b988b2444474980572c1a20b43db93e70fa5444626e8ddb271a37846ee8041071a10eca094ddb88ca118c7ac90390b16376c7498ddf871a10ecafc8a529bb7583441687b725d51c362f6940e866f05a419b443588ca1c3219bc4dd0a8e144c880849d26c23c0481397f71eb106668138e9309ca056c0aa946f10421e7c7cf8fd7012a409c02b80330332116c0379111021a46e20cccf9f1fae409c02b80331bb6377c40b8821210e208c3cf8433086a01bc8ce80f5021a08d419b91b91eb2423ca2683d1033146e6232819f237252f29d5c21127554c2600c9308a46f0a5491b4be197c22fa425b8be2b2c30bac19e917cb2bf0b544e941e3823605e40f1595d8c7218f4829595ba266039acacc15f2ac9655e01a8098b2ab0a1cbd459538e1e148aca8d60d24ab4954306c62b0b1616dc22c860cb29f1354298994d832a4c82ca5d1090d12198c2515949872609ea98ac0372629651e30d83e70e3d6516010801b010d31de63b8868b2870a0c1459014b2830a2c009511387be09ea664cdff3286444c6649940b2871cc439c872b189533263a58735199165063988729188d33263a08cc8b27f0c6c33384b0b27b0d0cba0593b80b23b02c29c03730a60272998c03726621082c9cc013050a3bc2c9bd933002664d62b48ef0b267159c2b58ef6ac5f58bc0585931807a52f2563c49d158d64be26e97a2b25b1194c95c43d23f164a620081ecb24f02e405e8017048a45acbac9338b24b13740b78512a9db12a429892e329da20e2a13d69102b6509c42680010f565222405c29b10155b3e27096cea63f224c98f8deca83b0104063816f093a50741cdc39b0f214eb637a93acb2471584ac359218082467c214868932354f2602193c882ef010c0bb93c8b23f19a424c848ab23b1714c8dc5cd0afd64662db862f24dd51b6a3680aeb22f052c87e5805a8de00cc02898051041645637b9538a5f71c242068a46a4a30a2c6fb87a90f4e21c486392fb08864942c89c52f29fd64463208476b21f158414e85fcb21b00bc979590b881a27dac84c5392da9641e14f95e8b20b00bc04e455d848615742c95903831e5132b6dc09b0f521e9c43890c725b74b6c2ee439b830e031c1cd93feaad707ccb6d532188be12a4990956ab2031dd48a958ff8d561acc32783110b2163f614382831ff9468606396e3300663ec564803f255e4684071811706525ba40f8822d00561a248f751a1818e600cc7d8ac9276e47bc8d058038c96600ac7dc6670ca6128ac7cc1a300be5a4c0d2819f2c8e095c94396e91b2305546c84c4d8af20e32621cc43189a30fc39c8cb2989b1cdc3a78c4c98871d2c3a48731188563de0248301045d63d607d80fd017163ce3948a468b835f8c540455f8b82157abfbc03702d2144c246841d2fee205ac78c0bb07ca02e235ec6bd06a563be01f822b067a5ba495780cab1db055404b58eb82a60a1c04e58e980a2))) (q (ReplayFast.packedGroup 6 0x56fe0a6888d0f4255e2abdd6730f62209cb2d552f88764232a8ed62b237154361ed8408a5a70634c165183853610da8b6c29130a5304e2e2967c981f120c240814697f713540a892d297eb20648c14bef8d761b845a3d51d22d9187e30f90dc87070bac19e832886eb0e0c1ba8c0e86f30de45f78b430a422fea1bcc3791682146c5a343798a3a147c5fa436b86d60dfc1bc8c12a8670c441918122a5eb104c2b79392a4cf61ac415525784aa093c740503d88c6644281bc4132a1931c60e896fe8f7b0a743de433587860cd2637cc6f18e140c60b592f4a053118cb345027868e6402801c0c72865363e0ac8d8e9fb30134c6646bd879e1af27adc15931793c0ec5198589d330184b6c447f8cfe11fa74ac2a32b7d378e3638452910b221474c8172910b378c4428e95022240da74cc8851d2a3796b2d882d0f3e4a326f1cf031bc622149ad8e949bc754bc13f88851d2a00bc6f18f5b236259ac81e4de3aa5e221474a825504fe00bc9a38795210e495a442c885205237946f198591eb63a647ec9001a88205ca7d0c53f2b193a667d08e9920793e8644290290876219cb574e999bca22148148de330b242bc7ad4885a0063c0c74c8fd9110a5e24a6787a723861e948b887a110463e8443a803727ba1fd47ad8e95239a4b340c6940327520af481e48859d32400c7818de52062052cc1b84dd27fe409cc928885091a119480050279d32400c7819031306e151421b840d2af6409a818ce991fb2400c78194cf10ea1e9c2468491238640c4c9287d30a8a06340b996c5086d400e74c8fd921e240c48018e952552052caf98f5b24ce40e60c79038abe74aa40a58fd9259a063481c9267a48a3e8281cc53f0922135491094e12e0e210a801d0f120623a647ec924521fa3e840a5972e9d3357cc81890392be640c42a392671eb63a6474a803302f6400c24699250a2605cc7d084cf08be0654ab494870f66130c25c96b6a007499c800cf5b23b65cf440b4e99a4ce3d6cbbc95f320624aac7818037274642bc801903d007e5cf43d0881701323a6413f844d09ba4002b9ec823112a05caaf9d2671eb657cc40b88232e7a583421b886720795cf624892671eb61a9429e973d02e557ce97195f2ae7b12a4b9e8894aef314bc2a3854b206205cc21b849109522254352973da85e1322b57c4372bc31a94a815267a4ce05cc81895e12fba3a52af9d1011e055786966818d02e6440478194ed88ae53b2933cde51bc657849338e94abc301ac23297b123f155f689f94cea8a300c4af9537fa482522a97dc4dd009612743e9910f03ae4b62958c18d0285495e847888f055646bc81e50978c4a1884155858926fd40e68788f02a06f44047ec502f857e0b0499c50278c7a487a800c5cb03e6447cc5a923126460aec15b8655225a4abcb9e4fd7ac02546a7acc0c925ad3c060189097268d3a4ec1385fa9bc316dca2890929bbb198c2bf4199850a08220b9c1991e024bec95892fb04fe37846ee9037204e3a4c1c698590ac23d640b984632bc105ce7eb8437206e409c0cc8f011d2610ec783848d1bc23774c2c8f59071a1584885814b0c724bec13f8173205e11d423986430a5e40e48f487af111d3a4e749863903323c04abe925704aa066478089e50ad24002abece9304aa3f5c21b92fb250a27a432190392bf2503e2c589e6a6bf43b494289dca06f159c31c8173205e4bec13f81991e0240dc74992a90296124420d881f103a21c4863935f0bb214bc22184f4a6bf3f5c21b92fb04fe621c81c917788c645da81bc1991e0242a4800d1d120013f5e0b9902f0e4e3f5ca0790370e121b5c9af540f83323c0414f92fb833257a47804fd78c7a06647808173205e3f5c36b903721f6400412792fb2bd6097c4f4846f13b94bee0b9902f1fae1b5c81b8199053e3c027ebc1991e024bec88081991e0243ec800824f0c7a1c9c7eb840d07ee291c4ed8a430be257ac12f52fb8e4e05cc97d8199281d4bee7eb83f725f54d7e29e8a7ea5cf18841739270a2b300e4444856d25ce21b2852c2972bd53e7e36b8a588bbb09fca8c41998bba3a4c0b9902f04aa3e7c749802f214a06649af4f9f8bba3a4c7cf9158a64f152ca7f4f9faafa3e7c81c86410b7e17747498255005e15e42fb827f264d55f62ee8e93200219dc3d2917124f54db61fb84369f3f17749758e928bbb37846ee8f9f0bba40e4319936d206e0a2c86c85b710d2463c8438001006e118481398591eb14db69b685dd207218cc7cf8173205e55f4813849114aa2964525864529fb2b2498d536d8bba40e47cf8173205e377421d90272746504c857887b20023f5c7ac98f9259917767cf8173205e118c2ee8fd710ce10dc31e936d0c8255f454788c1204e1b0498d849114c94db62ee8fd710ce10dc7cf809502e640dc384828b14120aa4a7e91f10d664db2a7ec28b0876489481345dd82e640bc0ad94fd206e177421d93d3204d53f60b9902f02b63e7ca09853f204e10ec0208c4d08524004246988b0ced17761458f9f02e640bc0ad8df70f521e9c43890c70bba504c81350d98b6e53f22eed19f0082158421485dd091a62c27cfcf9f204e10ec0208429091a37846ee98591eb2467c2b0841302e640bcb578fd702b65de481b8c4d20020a0c127867720fa1e84006908708c240e42318641236a11c426790d8aef3) (q (ReplayFast.packedGroup 6 0xc2420397412ace1d8c690851925761dbca5f51e183aa35ce1ed81ae966f0f64122976e964307546b94b1f8e662cda58ecb1d163e1ca4590515f82b2054c7c14d9183e208aa690cd211a6636446ec4d3382be054c6ca4d21864a0c8469d8d2102ae34ca896c775226541ceca2827496572a04536852113892b965958fdd15ca167c5734fdd8b56547a595cae9165a16845954ed18bf25a74a4e4d7387b606aa585c5190362136c2894adb95b6168c5854cb780f62ee265ac48b0da219a2648c69d07ba5dba63ac07b00d2457c2ca4c638b462a1a630c3d90d3e091cbb74c5f8b422a220d5d8ab03552ee60f08122976b2f5c21e4ad58e522eca568cadb0b522c3a419c83318c6317c2cf8c60906720cc529494984862522567cbb520e632e45dc8cb684470f5c111833f0612192cbb7864d03ee52ec06d80df1fba56a4203840903aa4784886844d08a259ec1228277055219142fa4949849259ea09dc1f700ce04ea46fc15d051e1b7c65a480989e213bc52f480789e213bc63a47638d361a84ab9422387ae088c19f840687130a4c36f96da86f30de46958d3b02ba34ca1bcc3791bb205646d8437982b6057c6d4422387ae07cc0f081d503b60c1c1bc8ad10ec60e2456782232ede471469f422382e6038c0f081d532e6076c11194bb0d8a4714789880732d6659a403c8df163e59ec36f824522463c6a1c4c37901c607840ea9973060e046c06f81db067e0f5c0f98ad10ec60e24bb7912d297644348f0844d1a7634fcb3d853119b61a7c03491b90952115c6a68c9119122524302987287132b441bc80e303c20754cb981db067e0f5c0f982eb064a088ca5d86cd0d8a4714403977124d60914b3d92331012305c1c4480996323c4a403d1c50532099ccb183891d863c4c76a81950952270a1c4c389070f055c1c3817287133b64cb48ed0870f055cca78ebe84470c9418382eb221a113436784df1ae659ec33482230492389a1bcc0e303c20754cb9811b03b607cc086809525460de41c3838902be054c939910d089a35cc56a967a8713038c0f081d5023665cc951837906a20fac08682f32496201c1c48ea51012015c0179358900f038c0f081d503b6046ccb992a306f20e1c192835107d60bcc175924b071249d44038005006e00bc8418e9d266a39a49f7910ca497038c0f081d503b665cc9518379070e07cc13f8d73221a52ecbb88245115659ea6b9c44d08a259ec122911e870f0f5cbb786a10d36382c0af957286f34a8c07181e103aa65cc183811b03b60f5c0f9810d15a21d8c567815f02a60e1cbb78cff1b2a00bc8868449050e0de413380bd251635ca1c3cacf02a6057c183810d24960914cbc8ad506f20e1c53f89cf0a3e2a5a56ac30705d6088c56a524bacf62c6625488b895ab09fc192806704922b54367910d1cce498c7964ad5a9764434713936a8ec70f5c175869d0fe641e4365876324965dbc8f7826704da6594b3d4ad183b60754c894acf959e2b4458b852116412b4628f851d16312b3e5688acf0a362b52951c0e303c20754cb9811b03b605cc9518e910a62644cb0452a382e6043401780572546596acbcc6c522461c2acbbc6a51961558e0339562b2eb124474759738fa654fc36294bab2e3034406f80e32cf6284445b8df932df12d445c596db2ce26a4cb5c4eb134965a636f9967936629a42768a7eb2cb007c12481430892188c9a0596380ce02da3e3c7c705120a2c77e5931850e0a2478d59138962197c242910d2975492e1eb833b05d61a749a0976f03ee551c92553f9a7f256a2b3dc0df2cf55fb611e97ecb22359fc9cc8892b203046cc98537f805e4dfac7cd2a92bd6052c13f975b09f563360c9853509a24c8293cc4d524f25a7ac5ec53d0dae5a7a8eec6d723b96296a48911eb11712b4628586b831a5932c1cc465297d4e9e01b93a727bd60b63228884b023171414c8fa503e617dc2fc85770ae2609c36291ef0cd2137c229478b80661e2c8d1509780b2116c84b57f78d56436c33d85f4a423522c0ad9210afdb08e401557d98d8e1c72bd8c4a90a6e13228b6c56d22d95e5e3208470aef308ec1615419806e5064bc350bd88ce42f2930d261017108362e28278840f00c40364007841a001c103573f8d9e4c8ab9ec24f04aa3a12995c89526564312095c45702555c1e7dc81931e615b9e87f8f06a7eb14e426b819108ae5b9c98f885100164fd2b7fc4130879445e32691168cc7198c32e84e2a5b746f48b792daab275f6443751b78922564c27d4cb5a18a32d440e8443236d32d601c973e9877115cc394c378cc6193c2514c33987630cc25a8c36977316845dc4bb5976a32d45db859b177532d62d485a319692ed62d5859f0b4a2ed2b6cd6c51f9a15ac7f156c58ace15a47e356b7890e00ac08484b2ab73060cadc47cda2023fd43e68e7f21e24914b158fef1f1a10dcb408ff90e121b7cb5b8f45035a06544e756b7a20243c47f7962b086e5a047fc86df2bd609fc6de8dbf30b247447f38fd10c725efab57c52f31491f36c8391010f9a44047fc824d03fa43c403596af21523f9ab57d1011ff23fbc7fa880b0a9a10dc38485310dbe097c5d851cb8066472ab34c4d50dbe5d9a3e6d1d11fa11ee60a887b9031e00140e387cd27a9202e0c1880aacbb1ba42f186fb2cb957ce3128621048e164a8d4c19f2351) (ReplayFast.packedGroup 6 0x41b4242988c8d2b27c45028a09140e282c301866d0e5622722adc55b067e1a5419081e10a8a103a44bc46f159d1a562ad80e300fe0e941d3869507ba1d9493885168d2b01fc182807f074e0e94071889730320e8c1c7833f05d61a5406f81f911b70f6413c41f9882e0bacbb792af03f200aa44bc55b10c307849eb4695a52a32d22adc07f074a0e9c07185188613095c6c8413380fe0e8c1d2813301c6569a099c07f074a0e8c44b83cd061204ca1e6c03b01510c2603f83a7071e0e8cade98748267156c175807f074e0e3c1d283a30266324444b88db06ce35cc1848997161226cc4cf89ab133626d44d486bb079a19c4396912710c21a52184c07f074e0e8c0998c9105d60e3c1d2889711b635cc03f81331922156c4d283092edd26963508a751a7e382c0aa8d968ab70cfc03f83a7074604cc2fe877922660c04320846f04ba17ec2ad94ac91b756f40f081d507f6421420181450ef5225e0998c9100fe0e9c1d195bd074a0e3c9eb81e103aa0fec201814510135dbc3bdc69b0d4229d46cb8e250ef61dd2337c40f06130f6421f41f1b1063f7a099c1f100fe0e9c1d182232b5a17f41d2838f06ce0cfc896830901c6569c06f80d1060204cc590821780ce085a099c5fd063a04cc2e887c52e7a26644f689df13d6278c4ec89b70cde1cfc1e6812917dd1f16404996c8613038c03f83a7074617f419f831d061218fc08d840e8ef71dec3e2812913521cfc4d947c5946a1cfc515477b938a1cfc4e74775936228cc09489cc844b22443fe8225200e2a549518a80844b28cc1128a288c2326644d581ff13350c2603f83a7074617f419f831d074a04cc89683090c8a103a10bc31d064a085a184d5a7063a088cad685fd03aa100c89e85fb08a2170c308830901fe55cc4048f6b215e41623b1c53d0d8714c478f4223889e17ea10bd4c5017507c603f83a3047608e41c78274826707843bc840e81b72c9c58984eb163501fe19f807f063a101c0f080db047208f4cb840db867e01fc11180e301b604ccb1d80df01a20c7420381d503b607c4204876b0eb6078410b8309251e4404939948f04f90c2607f8a74842f0c7419282451422531445b81b18982230a099c0db067e01fc18e840703b607540f084090446038c28c81b12bee04cc3ba928f042e1b0c40483088d8707c419282452a3d0c2618483771f3a04a44dd89b70596272a184c9d914620b2c5064217867e01fc18e81b12bee07c4204877513da034406f807f064a2314547802b05962cdc50d41b18362085c1118a33067e01fc18e840703c2088c112c4c11455085e0d8833f00fe0c7420381e101b6102439381d5044a13c43398377042e225c3e2830886ab0f341aa4309836e05840948b2b1389089619f807f063a101c0f08a7f26b206c60718a69067e01fc18e840703b60784071851914be036c19f807f063a101c0ed81d50446038c27781b1169a30940948377251e3e720d8c0db09de0cfc03f831d08121c9c20381d50446038c33681b10b4608941bb825502363a42112c0e3122a2524611421786ee1b8a0d8cb3916d20f3409483770d762d1c37140dbac0201fc19f831d080e076c0f080e3134a26a203fd60101b6034463d81b1067e0974882807f00f2020410888db005506c606d8c7b232e06c4184876307b60c849258c910446089410b807b08d602f40344217867e56a410b80e32a3d0ffe2239628844b0cfc34595a9044a4f941848ca30362036c63d80e308522b6c89b933f2a72103408d83fe8613036c63d833f06121b0cad4430998f6036c572833f0ef60c2432785928ef731ec06d950515ca038c5eb81b10ec60c84648822301c60cfc3bd8cb70aba547a3bdc77b081a046cc1241b198f6036c19f963b03621b0cab889b08d87087c8988ae4836352ec06d80d118f61d8c1ed83212496038c3b7840d15a206c42f686c30a261c22568c33f0236098456896ff01be0cfcb1d868701c60bac585846b0d8244e205bc05f016d2c2e28992bb2f7611cc26d929516161c14bbe81f518ea157aa5dc1e123331dc420649a5a33226921ffc0db01c631ec3b1833f02460ffca5d591380d6048ac39c2c513315cb63378673166555c64d785a5135552ee4d291332ae1466626089b0961f1cfc3968b3495b72b6c5875197935626c42d489989a4313742884ca383c25cb2584c9a9132e147c4da4ad195a22c2263dc76307b6088c0a5928f067e038c111924b18f6078420687790ee2645c0a5925d303246649a693e50bf131ee0a5876307b6492c11180e3067e465c94794bb24ba1464a478d2098e731cc27684ef18f531ce63984f11945559e0fa8668aa3f0c1c06880df05d659ecbbe844d089e37e465a54bb8296465c19f92a9024520260a5880932cd52767338e4102a63a42945cb9309e22ec28cbc2231922492c3b183db07fe465c89980e325154d662608a92a517052c947928b220249ca945ca7520da194432f8707251628ac52f89c514fe04a427883771f394a2e945851f152a4a8e2608a6aa5172704595c4c1139929d65958a7513a2146c4e15273a4e605ca8cbc14b01c6523c19f85191a43465cb1d4a758a3a147c53a4763a496088c071833f080e5dbc0f081d503b6192c18480df251e07ccab3827d0ec6523c690524b8446038c19f83d9080e07840ea81db01be0f64bb7864b251e))))) (q (q (q (ReplayFast.packedGroup 6 0x19bc03f43cd8e5227ba1e5c0db17a9085ec0c916283ff0f6420741f983fe07e41e584ed09e2156c3b2807f0e4e038c06d83a3071e0d9c10b82d1058e2e745b48b5d18c21c4c3008b94842f2d3c2d58bec83ff078419f8123067e01fc1fe82eb20f607e41e584ed09e2038c531807f074a0e8c05080d101be0cfc10b821f07fa0bac0fc83cb09da156c3b287790e4e0784071868b071e0e9c1b383cd2ede07fcbf643cd879a13c42e98a6b183a0f3c3009007100a52e22e9c15102aa34aa276c55b0eca01fc1fe872701c60e3c1d38367067e0bac2768c27190a174c5cd907b18fe180438945d380fe0e9c07184ed01b6320c2d5855a89db156c03f80db071e0e9c2768c290ba616ac5b745d380fe0e9c1c784ed067e085c60f44ed8eca01fc1fe80db074e174c66584ed2ede1a8425b8c9c89db01fc1d1838f09d9174e2ad87650ef201fc1fe872703c20d9c38980db00fe0e9c30186010ba61a046068c611981174e03f83a7067e2a2c1758c6120f62d822adc3cb03f21de407180db00fe0e9c2ad8cc509e232022adc3cb03f21de403f80e3074e0cfc2ad85d309e22e5c10b8c4e8ba71de45e1821718d5156e03f81e101c61de41e581f90eca0ff419f81230b46174c2788c4f0ab631f22e9c7650ef201fc1fe81e10d010f2e3b2877900fe0ff439380db074a0e3c1b3833f0da20f2c59888e30ba62bf4389860916521a7c4a4976e8ba701fc1d28779067e036c1e58b2d18c23f74573821716190f2e19f807f074a0e8c06d83cb15ee16ac56b821715e10f2e1e5833f00fe0d9c1d3838f074a036c07187270ef21b442e986e315d6085c58845d38d76174c370972d0cda2c521e5c33f00fe0d9c1c783a501b61de436888910ffa1a5412586e30d7616ac1e58aff18c22b92371c7650ef201fc1fe81e101b60e941d3868116651a5644887fd067e01fc1b3838f074a036c3bc87650da21a5419f807f074a085c4d146d196062c142d58ad9042e2c0234ac6bd15d90f2e1e583528d0301fc1d3833f0b56168c6358cbf0246156e03d86d0842f02045dc41f9842e01fc1fe81e107460e941c7833f0246037c068830103f20f34112976f1b8e0a0c69d41f980fe0c043b2877907fa078407180a10d160e8c1d283a7067e6064091916303f2195c2bf41f980fe0e9c1d2981901a2037c050868b067e0bac0fc9295133d085e03f80d101be1d943bc80e301b60e8c1c783a706ce0cfc10b442d8852160a10bc89d115e281c4fd8217096e1a844fe41ff9bf207fa06dc07f01a2037c34d83a3071e036c89941f183e23c22184c3dd0e41085e1ec8b37298907fe20984171da21612050c0e3014104ce01f830881b70ff434a40a181be01fc1d183a501421a040ff842d0602156c09983a701b6085c37181e10f891b8e7748ee30ada3b7a10bc1330ab601fc18081ff01be10b41d183a50142036c3718681074e0cfc17581b70f8a085c1fe87770ef25dbc09193ed047e20ca10bc33f00fe0e9c1c783a5074604cc0ff855b0602037c21686810142036c37182eb01a2085c4048ef11da63c347888151050a1b5c57c48099346054476c856d1d9d1b8e6a38d2f0ada34da06dc07f074e0e9434080db03c2037c1d180a103fe10b418080d10ab60e3c19f81230dc62c8494788091dc63b342488b13169604a4610480994c212447698ec102a2063c5694217a51e61d459092970892113410b46119f66602a2adc33f0c22078409181ff00fe0e9c1d283a30d02202430881e10ab604cc1c7833f01be034418086e316424a3c4d1815b309a0a44c0548099412266c27889fa816f0f6c1ec80b68dc7017c043909d04ba02ec22397ec8d0307fc52881ff2c02295c03f83a7074607fc4fc880900fe156c09986810dc60ff482f468183fe01fc1d189f900fe0e9c52c85d50e521b8c1ee8a5a8c23580403f83a30c2201fc1d283a70f8a1a02404c5d514b11a062ad81330d0201fa371c55b026601fc1d1838f1c1e1b8a276c0df09d91a0604a8301135507fe03f83a3071e0cfc0ff869b0d02454c1fe86e381be13b4bb74695844a5dba276c0d10449036e63980da844b26c40fb824504e907fe2ad813300fe0e8c1d283a703fe078406f830101420892275cc9110110f061e086e309de13ac56e43c197362ec42768aea844b18443e289aa83ff08942ad813300fe0e8c1d2838f074e0d9c19f8123081e037c068830101020f041ed83dd07b202840a0869503fe26ac3e289bb08de27c4c39899c93e313c453285a514c126ee4f682c5143526aeca189ba8d2b1a543e2846f140a281c2d589d28d2b18442378694844b156c099807f07460e3c19f84030246037c068808100f626ac11289b1192126ee78a82851de508961d183a50602100c1c783a706ce1f1411249b3b0ea5b3c9b549b183ee582c13d46e3a5162b82112c0a1044a3c5477982850c2108961128fc9050618464ff8a07098227ea112c727071a26c4308814d044a0a0c50489f5140e19b437149b1a02a599480449ab80fe0ff43b28779159e1b4603f830501a2037c1c783a705d61a7cbb78243134a582c36891ef12912696226802a8eeb0f64a6241ff952627ac54287750baa07fc7ca499f80fe0c1406880df071e0e9c19f82eb03f203fc65a489d8d2a27c41e589f48ab701fc1d180e3074e0e94c0c838f29aa01fc1d283a70ab6) (q (ReplayFast.packedGroup 6 0xc5c333809f0046218405e826908a607e4203964902fe138a0fcc507063201f43e2830d04b607e4513871513b507e6283831900fa1f14186825b1122174c0fc45078cc2194c283870a912302b403e87c51bd233d4448888490c302b403e91d106321f14186825b18e21994329857f0ba621844ed85d305da0bac4f289d913ae20241b48de9112357f46e048619a0e38a4af38dca813f027c18c87c5061a096c8c385d311591f1633286533146017caf5803b230e0a5c2c288bd0f8a542c6e547c5aa1615ac00945598ab2249c49486d18e5224aa275c5ef2ff101f603e8319062e02b416186290cc2194c186831b10c222443e284eb129226c4c2386450e3e454c3688e30936342bc3e249498c5202b403e886111221f142758319062e0b0c4a4858b1429267e4348837906e18324a4c5d106320c5c16182ef05da267c4d8803f2ff209f42da8948936300ec95496f1087610a406e808a933f174433286530afe373c127856916bd13ae18c831705860bbc17682b3316a5f7c13e98c50b6a252427598b71c025bec6e749499a9651246e7803f052a5bc46f4843b231a45fc70947c5912201f418c8317015a0b0c6c097df1af61f14c438d6d30ca013c471d6dd2125224618c8317015a0b0c44888e32fbe35ea471c89106320c5c05682c30c520c3418d88e304aa014434097df308d238e448886106320c5c05682c30cc2194c1868d0f1a0e0acc322871f22a63454368c6d108de284c50c87331439224603e80ad0c52224447189491a1e202466b85b70bb221a443990870f5611844cec0010131252612a80510d02598c6a548e39b0233743e28d1b11b7468c44ed07f2125224603e98b7015a18a42e98891113a15a46e795490d0122762e886530cca15fc2e989e49123360466e95fd1ac9218618c80ad0cca164203ec30d063209741768fa500f91b466038bcd181217bc2cd8c0480fb02b4186831904c2097418b82c30da201f444846d1861a0c6412e86d1043a62d2368c629015a092c186831904c20e3444e86d1310e218244ec38d06320c5c186831b308e38042b38a5091230bbc17682f1316a41ac13e46d18da235b2430c6d11af51deec518e008eeb0bac17890b68e2b37041268cf48e0b1fdc3d046d180b21a0622d82b32c5d07e617682eb16ce0bb4175836d06fa2d8a056c0ad29d607e22acc3f107ee36920fcc6430d0202b433283190b260c34329915304c207e42ac86038ba61b820fcc30d0632098432991530cca164c33083170cce0c6c2be857f0542102438281f904aa1b444f5846f0846180c88184b10e2907e668a81f919e91b46874825526bd1a063328319015a164c32986410c8657ac275857d214a0a6c186831904ba194c8a98661062e102438286e1049e21840fc8dc089d757ac3328653071a10ec2bf821d2dce022a056c6810c861904c6386290eea02b412584eb061a0c6412e824b05de0bb48d386d1052a0aac86a8f5b1b1e3692275c2ef05da354468d8d2707ee0b7c3ef91a7210e5242056c629318e190432186810eea02b417782eb0ef600fc113822d0ac2224417782ed234e0a5415584eb1b7a10dcc59908e89d713ac6d2908f28ea36e2448c2ef05da36148d38295055613ac6b4477b8c52631c32086430d0202b432986650afe0e343bd886b1a591dee31498c70c82190c34086530cca15fc1c6830d062e1dd4207877b05de0bb4c5391948ef7194c332857f1aa264dc693824f07ee2de23bac0ad0cca194c3bd824b0eea15fc1c68891049e34b2448c24f10d748946e14861849e37423bdc6610ca60c5c18682eb05e200f408d80e7029605ec0bc870308121dec6a881f91a611dee17782ed314e4352056cd431af638bcc6a91951b9602b46da877504960b643ef90872a111dd601f96f10876581a056d8d507ee02b40c98e188d03190c32098c70c521dd46a186811af6635486b4775861a0c64130877b0eea335c68a976b232a13ac6778cf5052a1b423bac2ef05da21843ba8d1a90c3014417782ed04aa629cb1782d9088251f43f04833ad7a0b623bdc77b101315842b4856719de1b8c67c47c58ac215a42b38d650dc635b23bdc5610ad2637417782ed1a5a1dd6c5390d68dc70134b7c46e193d6279c2cd89e48da3631cc5a4695a552444421d8dda8d03190468345d384aa093c6774559808a5be2275c6d907e221ac2ef4225944a0da451a41f987e2289a050c0a1067e01fc09140df94fa29fc3948a8080ff01fc20183fb03aa07e41d183a5071e0e9c06f80d1251e089427540a1823602821fec063010d028603f83010141036e6318a8c814301fc1e583fd01421a2c19f82eb01c6037c2ac80db00f64abc32b842c8ab3104c20b858281b7028419f80d101be00ac2ac80e303f201fc1e5954301b61a2c1d183a5071e0e9c21680810d021dd42e946818f8a1a846e3824f21bd19be1c792368c1300dc8ad8420879701fc18083ca816f02dc207460393c6168c53c46018bc2646a2e9d91d04f1156e34e877a879701fc1c7833f01420e8c345840f323a236a0fcc1e1067e02840fc83cb043e103c1e7c31d04b90f2e19f81e103f20f2c0ff807f07460e3c430846f20e50f2e050868b00fe0e8c1d3833f06020f2c5dc83cf09db10ec20843cf8bf210ec2ab8582879701fc18080df01c6028434583cb0aaa541c19f81f903c2) (ReplayFast.packedGroup 6 0x3e1c256942294d310ec0208429091a0e342b088771f1228747c34a358c323b3443b8f892cc6397c21d804108520e3481484812f3e13f486d8f87095a3e3429b986c90ef18647668d8b10ee3c0c9ad8e5e90ef3c9c43b90af1f1521de79386410b7e21dc72f8c4d1efe28d4231939a946b186476687a10ced28ce24a92f490ef118c79386191d9a1a0612a802f13e11866340843b1cbe015c30c8f27215e3e2c23188771f1219042df939b0f2a430443fd0fb1efd21de8578f8b08b6015c12a86392c5e0aac8f685cb1efe51742b490c103de1e5c3ce827722de1f543f3829b0bbe001c53582de8c331a0421d8e5f04aa011c05286191f1618ccb1b858b10561e348e8829f0b5e3dfc2b48f888c33011c05184650d0210ec72f82bf0c323e2432085bf271a40f426785010a5e3e1c33184572cb612a42c988290c422154ca94619808e028c0a584650d0210ec72f8d8b1b1218e430c9587091a28647c28f870fd3596c9cc92fe8c33011c05284650d0210ec72f8255250a186423b852f0fd24a7c7c38f8509a251ec254818d24c22e8a3f4cf8d21b61a945e04619808e0294340843b250a108c0518e5f04aa104c23786431f1a47ac86d86a516e6437c5d786190e762f22340c04721da3c1c2b0848d146618a43f48e5f00ae1a047938465014611cc052814b0a5e142c2f78f851f1247a441292d11f16190c51a46818fd2397c51990ed1e0e1a0451a47e994d228cc3148f07091a43b42b080471b1636248cd95eb1e4e17bc7c490a51efe1fa47c584630c861a548888f8d1f0a14bc36b98f88fd30acc306887710fe45bc3ea87e92b62177c00382d714d70df47c04a33946629a612a824f14c7397c8528f7e946743b40238d8b1b1228cc8cd95eb2c823c9c7c595f90c66162c1598bbb1816087411d825d14c30c3c1614a33a1da28cc31c86331f1242347c5468180a2095431486430d023e2a51ace5f04aa3e34aba86a517164a145f44a3397ce4a145c44a318c821892515c467143128a626892ff070213ca513c3f1243d28969cd9500833701440cd4a1d89a24c2c36b8533143752144374a198a161414287920c942b126c9014a13a72e207a506c62b289127d601080d893e3015cb0a8070937700dc0aa84d529c126c636f9594935f15e4ac14999933226bc16a89a0878f0124ab542f785c60f1c84882f692930d1c8a9440b8816584c1eb814492570c04024971891230f94988467587ca5b9217bc67506fa0bda084c67f2d05040e084810290d70e84a304861afb2451c2fc4809891a648a3e2c0e901da0c040c5477b888614c4a69471f8a6e61ea38ac6d32b291b8e23297f08ccb4e6c3d0465b892245b2301c6df236d174e3ac85f48b23064c4cb4559a1125932283c14d031e265a275c4d1263d139e544985d14dd10b6352863709523252177c59f118107e6329952a815b0124113407d80fa09fca7481f900fa09fc18c830d05de0bb41458283015a372a0fcc07d04fe0c6418682ef05da07e421684e709d634b4056d8b504f602b422796a904c113ae03e828904fe0c6418695eb04c202b4b158dc089cf01f413f8319061a372c6a180ad2bd60982216d8c100f907e603e827f29d201f40fc8d43050258ac44241f9850a01f2056c6650ca60bbc1758227045201342be409f89ce1fda03ec30d013e19143299153015a196c18c82ed00fa3e94a74825d0bde00f4301407d861a0c5c04f8645085a103c32991530cc202b438f807d0cca07e4c51805f319e160c8c394e9317e22f42f885591c0a15ac6e841f9861a027c322865322a602b432d831904c207e42e985070dc110b604f830d0ca619148a9807d08ca0c6433382ed09d647e42c882610dc602e400b8fa529d210b42f7842b09451b8e232847323f2198433382eb05e2067c0e981d709c61b8c073442d8cca194c18c842d2a511b8e00e90be8b2311942398319061a4b34c6781d72b5513ae03e809f061a0c6427598cf04ba5a4a275c6670636027c258846f061a194c32291530632098421e8fd90ba6141c275842521bd141ec68809e89d701f404f96ff230e10f42378645062e0c3491197df317e02d4204923301ba07aa0fcc4eb2df1027e04f81f91a8602b4714807d0c52199418c85910b164bac68391cd117e0aacb5491951b9507e618d86670962027c28381f90dc601f405686650ca61c543bd98a300be15f47008e1f0ace12a44a6989a8e2b01f431487c5239a628c15587151056621c9e08df28f8b0c6418682610b6e598c40485d910d2208c9e08d008dc702b432d807d0ca60c6418686670636352c693854b310e162c69a964319ae098435884b104aa2ef45d084bb175507e6056865b00fa07e46a58319061a621c2c58d353146335c130825513cd07e6056807d03f21f140db807d08ca11cc2db80ad0cb601f431494492cca194c18c830d0cce0c6cb31858b117e2184c51826119de1ac425881230dc6108c561486199f25aa443547c5acca3804c51877bacc6343a38ac87d0c1907e603e80ad0c5214bc3bc854508de07e43d487a10f4e21c441190c70e2a056c96e87c52cc64f4c3bd8d0e8f8b16dc3e28173289227e414a8dc88f8b023ca0647159c264f047044507815a191a0fccdf729ee655c04d814b1b1e5f1c14a8d8d1b8905fe29a8838813f58acaf490fd00fa0c348e884650cc2))) (q (ReplayFast.packedGroup 6 0x57dc15589270e7a2bf2368cf391e8a0fc4206890701f209fc58686db1e7a1b647a084131e76113420b841506a20a7c75d803724ea052c28b849f226644ac36840f99e723d141f8840d161a1b6c79e86d91e82088c47b80f9291a3aea368c6d1124d2c367a28f39081a0fc44944b0b8dd61bf48f74b0989a21b5c9e541f783ee0ad4b284b05863a0c3c1304b03806e1c048b185f5160309fc8664aff87b606ca57ec3f105020b6a578c5bf0c825fda575c6d72eb64772506c5b714191186145909310d221cc84387ab08c20004ad14ae182de13743e9900303652b762db944895b7609c2fc4ad982d64f221aac6bb06a9298611d8a6104c12a2e2d6827f1dd22a2c442828121f23f32545c5ad2c563ba22d6c5ad05160a1c44282831f9a560c07cc28b0b5a0a1c44282831f9a0d746da8db704fe03e47f1804d25ae2a2c73d802f2cd649ec7fb87952362172c84398a51e812a2e6da8db7087661642148f41090240a48578ff681f32a2c01b8561051616b4143888505063f341ae81f31b6a36dc13f80f9091a1a2421091ef0cd220842ab879f246e447c1ab80492dae092c56c9231253639ea56cc23b1b6a36dc448984504c2040c74c40f984fe0a2c2d68287110a0a0c7e680f92bb6186207ccad9029607cc092861100920c04b6480ef01f20d5c13a83d9076903e6b6b80f91b6a36dc4e4917a95b300dc2b094cf0f421e9440d8421091a2b642488fea95b3576c30c83012dae01248418db51b6e061cb6480ef06923fc400f8027018222349f98f41031a11941e380be951710642d68a798ca25bf24e4d6d7018a5ba21aec5cf06ba48da30ec0c90092061c180849701dd16b613f94e90b8a187414382830b5a29e488f8fa50af215dc2b882ab06a23f4c6d6903b06ba1864ae391ef1fc2272494a84891fbe2a2c79d93671fca2b5c9758e7495af017c9604a8b82aa4eec0ca87af0f764b7a4e4cfe10c32114c23284631e7606b47f290dd032a162c4e44a79a9d236847e28fc70ade15d453c8f37151640a432094ab099e4a5436986eb0dee3f2c7e4942b1fa2137c29986192d0e13dc4468842951729e479b90af1f9d29e66d08f031ce200bc53c966b1f9d29e632082bd2956205421f95128b5b09fca7485c50c3a0a1c2d68fa50aee29e481d83631b52571c8f784df08a611942318f39215e3f6a53cc5c503e6158401b841f102e208c5458a790dee305a545c5c5304e17e4320817327823f6a53cc56127a218640aa8fa50b8a447c1ef85710aee07cc0a5841929d20d7402496d7060208ec54595611b6229e4ae391ef2dd21f8c06488912a9e040c030810a95170efc53ac34303fd16b630e856104fe0a0c14393d1029617147e285ad0d061a2c3448c17077e0ef41eb840f068a03aa2d6c561006e107c40f878d27a210642e294f906b65a1c8b186290c8a19047e88fcf0d4a16b230ec27f0b8a17ec545828304fe0a1c30e8a750dee3f4437e86eb0da63f246d094e90b8a2b4c30c968709aa2b5c13d835115a21354002802d006e4cd47e390832446210c8e74ad79b42006c0fd86690a7a565401b8fc70932488a569c35b04f607ec4d94ad18a7a5652545c27f05060a1c30e958314eb17147e285fb03e656dc2e285f71f4a1b14322913894c753cc0d9487f88a24f64a02461d8b8a53a42fd8cd30bee1ba437d8fc51b5247bc88f81f31f4a609c1b084dd217e1874739803f31de08ba30ec61d25d63f6a30cc61904fe29d472f887f1f120a2caf58ecc90ff298c7bf81f30c3209fc53a8e5f10fe3b341438f810fc63e9489183df007e362c6c48a8b1e4e0ad493592cd261e041c45c84a91f0d2a2e30c827f14c63dfc4358f8310fe3b341438f8115161ebc9924a8b806e4a2440c94cf0296455a531c61905063b341428f890502298a544c241058529d653a8f8300d6186413f8d8b1b1221fc766966505060a1c7c48f7f1f0229e67d2835d03e6448cac18f5f06021584ae3823b27a20324882814b2a2121fe30c8a791f020a24140887f1f1129e630c8a791efe0a14adc8f8894f359c430c4a758c3229d47c4828b05123b344058f8094eb186413f886b1efe0a0c1408ecd14c756e47c0486b8b8a3e940f98579009a574230cc6191f0621ac7c4856714c6397c3c58ecd23a242a47bf4a6394c63c9c4358f890c323e0c8e682bd310e3e2a531c86b1f1218647c1856725263b3453a80390066298a53ac6191f0621ac7c4856725263b3431c92ad083e3e2c40f882110e21e7c2ef8a7523ee397a53ac46310d63e24ad88f810db21b7c7c68f85146b190c94f486b8c323e0c4358f2714ea3e2c23186410b7e289451a8ecc944b00dc5124a35946a29d47c5829f216129d643590af1e4d29bec7881ae90d728d430c8f8310d63b3453782991efe093c2b591ab216a1e2c40b800d1cbe208c8e682bd25a23e2a537c5c5146a17dc2fd86290c823e2c53791231f4a07cc155902d045e435c01f8e5e94df18647c180371efe29ae127985490d7171414f90a30bf6029c13d886b06ae609a51aca351d9a641c535487784aa00cc43b4a6b946a3b3430c91d1082129a602891ca946b1864bb68f8290ef4bdc9a346198c323b3443b8f891b163624b318e5f30b20e347938561146a31dc7c54a358c323b3443b8f892cc6397c31c843b008210a48148481146a3e145348f8d0c86) (q (ReplayFast.packedGroup 6 0x201e403848d0296085c30e8e671cd60a2c314808f0ad2177c434886f09d2431cb4a84f2900f00d40a582170c3a399c735828b0c52012c214920f08de158437d947889d314f42748e6f0fee190c73646fb8dae39bc3218e6d2bf2162c403461d99ce338c04785470c3a39845af862916ce3994909849d0df61584a9f8e691cd61b4c22b82910bbe526c43485b710462d8c73688932302392a5b3cb5f0c521874730854705062d9ca9f86d316d239ac5b7c56d2f02177a5b4ce690c8a19042f885ed1cde39b48a3856b0e222ff25b3cb5f0c5218747308035091a2d9c73586451cde15ac12786a51427284c2104b67891a3984141856d0c112d8e41188951cd12d7e2a384792f761fe624e843c8df7151c909849d221e15d495d84d925e918762a38ce719c6187473188a71cca0a1cbe186fb1cd61874731828719c6339c2a388a71cca00dc31487f9169a54fa3fcc6290df639ac30e8e63050e338c6738547114e399401b808f0ff25f3c5a6c6d31223159cb8147f9899e140c73487f91cda190c73795750db214dccbb47f98c5216dc22e87f910e2432a37dc61d1cc60a1c6718ce70a8e229c73289110c8a1904b3a8e631cde0fc4736804919ce338ca9f85130df617c42f68e69228e4a5438881f517be43d411549118c3a398c1438ce319ce151c4538e652cea4aecc0848a7a426443c21788a68c3b339c67189111cd618e414a861c8ddb00dcad1461d99ce338c4888e6b051618745a686d30dda080c5a581f51cca63dc01b85612e052d3618097cf077e114420096d72c3e447a10bcce719c6052c30c8c6902b2398c5af8301169a39ac38082a3077e0ef41eb82170c8a103c1a183452e65085e3808216969b5c445a6978f1cc92d7e7318b4d1cca39842b58b4d16be39925b0c48d0c112d7e01b841f16bb5dfc4104b4d8c32339c671841324261274c3f85611cd639a4a208e4b08ca21fc5a58b4d1cc12d3e2378c94969b0a44cab87a11046224c006824f20f92d2e909861d25ad21fe26d86c10a2d085e8b1887f042d2d1e18097cb120d2ce637586fd0f0615e424c9567120d2cde18082a3077d2cc6ac192d709326202595c35d2b8d2ca66558cad0e8230f2593c5492c612c8686d957524452c6eafc8c52962b49549e04b118d4a5ec2586c595225e092406c460b8b16182cb1b4b01852a46ba48bc5c5053a458a488c7011d2a1144be748fd892a23ee94a943691f31a9429b84cc91ef1c0437c864691d3136426d942b0be92386961928c91b34a5424a92012719226e189830f0365222638082168ddf60f4074439b809612741cd45858dee0a74a9c43858b1657e465e42a789be571a07cc4131e760e142b08b1501f20a6c07c82a7089e00a400e9949015103e679c801d01f23aec2c280a481f303e47a08289070a158420992931e75161646c80f91e820a9c2098f3b0052431440f887111123d0c3378585080d19be1eb83d9234d16161c2841301f2105c0fe85850d161a24153801d004e0d140764385854e007401186ef070a3cdc44d866f080e477c1a188f3049a020c726489b88263cec07c8f41070a3cdc862881f10e21bbc153844d005200740138d611aba0a1444488f91e860ea41d18391234e23840a38917056e186409488e9113619d4073438591ee0a541c248f7803a00a415388f70cde101a47bc33b068608b2337c2a7089e00a433746ef88263cec07c85671e8119be1eb83d904f90e16153844f00520074337822e81f3104c79d88f71d7600dc2278417088e35846ae80f9083e20843d583850dde17dc2fa936504fe2c2c47e46ef870a113c20b8029082a35846ae88fb0bf21a0c37748fb88263cec47b8ebb006e03e420f88210f564dba1c2c0f911ee3aec20b86411e86163c2d6858b11f617bc4b240f988263cec2b08911070a191411180f905462c021c2c2a71ac23574585838492231584153844f1ac235742fb85f507560e161c2840c91fb608c04e48f7853e2442153c4131e7623dc79b8039161a0a9c47e8ebb053e57ac97c8e4c91fb2c342098f3b11ee3cdc01c8b10854f2c6c7a08b0d11ee3cdc45984131e76105c14297bf16423aec153896711fa161414d868b1e720df448642a796423aec7a08b1b11ee3cdc2098f3b050a5efc36990c5103e21c44448f430c86104415380f896433d0447b8f3708264ad479d4b1b8c723d02153cb0d11ee3cdc6b08d5d054e3d04142829b11f10a9e58582a704452c362098f3b11ee2c062b58f3691ef23dc58682971d76104c79d803716012c3645988f70ac2104c79d8b0d162b3aec589c0371623107c41087ab0b5a0262586cb0d2bd63932586cb0d1e82104c79d801d0152052c0c1948d02d63ce479e96690c312c365868f4507e256e479c4b0d889e35846ae8385182d23de45988f71d760a5c488c01d014923de47b8d5d1ac22bf479c891107e23d1257ecb0b0546088a488cd611aba0e1414c8222920f0a8cc7b48f788263cecb328f4091b30a5c79b46efa56619a2368c68509450e1637286ef23dd03e679c8f45161a1b6c79e840d07e203e4368838511b2061479c8f45070a09fc36c8f4108263cec75d8037013a1e9440d88f705323cda47bc41323563cea368c0f904fe3ce47a283f1081a2c3436c8f4108263cec2278029120e1b444888377053e3aec01b809d0f521f9c14c827d1e6e) (ReplayFast.packedGroup 6 0x1b0e2098f11074e3924019848d083a205c41192f0874f104c20a83a70d86151c25688ab2202128c78f8c7501ca1a14254817903be242c4ab843706fa247a455c6c30a8e31d463c84150d8612b41d3801d004632040ee893d0106232c87384bf12891b0e1d384131156440436148d1803a008c9c146c3928231cc1d38f1911a21b0c49f48d1888e0e9c23b8417003a008caba811b11a2020c32084af1e4a162c5af494198e6111c23b83a7082e105495589412aea23443208f250b1e162c4ad896d098e12ec469906d129d234620b8413082a3c8c884856712b225a426384bb11a241b44a649419aaa01f422684170826111c288965d1e46159c4a086830af931ce1d3848d18f212446408c7318fd3206248817b18ff440478c4c79874e104c455d1011e210e9e455841318f20e9c20b801d082a008c0ee8085010612b4827846f21ce12bc254895312aa167c4a748ab9156104c63c904918fb104c20a84ad209e12a4298894a98f30e9c0bc8c7898f712444dd4c79874e31e40ee801d0046020c8738415095a22a446184bf117131e61d3814b003a008c08d808321ce00dc014801d0046009c605809d0f4a206c8ed81b183622842455c17b074f113400e8027115610dc63a97cf0a8e046c07383a7257131de25b84c5119931d6209801d082a009c08d960298e7113492d48ab915630162268413004e054c0af8c73180a31d40a1818d18ee412402c845b006e0a1c986809898ef009c226815302be31d40a3968b08265f3c2a386c50a26123434291ef2a4e381a63ac44f089a105c20984471f5e367c7db8d9d006e5f3c2a38513091a127c8ed928110425e0c7e04c7382be054c22684130046111ca6f8faf1f6e151c289848d2a4d30162268447004e3dc46c38f350a8e588a258c2eb180a5cd49fc406180c212c2638c31322d131aea1784ca968f061c5a34c6182ce3182631c02702860e740a44c61833e1ef2627c35b053a535a518c5bf08c628c2095c539025530a628880e50a29309e075976101cd307e3228c1e984b16fc23186412735308e17880cd2b8d30860289336983f152cc734c1d89a214ccace4c0d88c6147e12391310c41147628e851f18b1302e14384369813657c5024c078d4a150c62d4c05882e4afa2f4c5e932421042601d60121c203b25ffd65b2fde20b25fecf0721da12342b0975b09f12fbe23382bd16d12f9e22c92ce8df70d2437d4bcd87d618a416a89d48fc707cc14a87e2920b19f42be4903920a1d0448140cb80c2032a5e4c393295d2e76211868909fa2e6e24084a2972f0f6c1ec80bc972b4e3c2944b8b8a1e2df25c4c34308112de61a1840687470cec1d1840696e719f481348118c86159c7f34803902205843e1880296cf204c5b34b69a7e202fa5b3c32f07f12d8e01291a696bf25b44ad84c711a5204e40987ea96b30cec1d184088143045405042478c42091c3124b578af217da598c035051a026256ec55d0b26105c0154acb81f64782375c6450bed18768228569201113a61f781592bb11186020842887831124239428f89aa055c147975b09ed085e1e086290296085c30e8e6702be398c2748e6b0c8239b42308e4b05664654730804906020a8c8f18a612245118673684611cca00dc0a582170c3a399c37584f1083a205c41193c11cd11bae232821708c2399401b814b0c3a399c3758807887a11ca375c52f2d2a1b9e248959c87831184732814b042e1874733815f1cc60f0473786eb1cd60a2c01b86e70ac215b4ac18e608dd71184732814b042e1874733815f1cc62b2c3758e610506187473385c5053a17dc2b088068dd71bac6738ce300920c0415191232b06478cae3823b01925c52565c14b042e1874733815f1cc62b741518aca95bb1184732814b042e1874733815f1cc63984141990f100f124430443c188c239940a582170c3a399c0af8e630a9613a473586f709de398412f856b0506093c304848d078113be37b830105465752274c14b042e1874733815f1cc6118473280372b461e9440d80370922513c21097111cc111860a582170c3a399c0af8e6308c213a473584ef100e39bc2a598e71c96219c73696952999201e40382951cc1201e7338e6b0dae07f439385690d4a18dc9fe8cb9198a445cbea46e7af0a4c2a277c4ef05161b9a37dc23b0ce91b9e730825f0c72093c5aa44ef8516012c30e8e6719ce338c18084ef0df639bc3738b308df71c9c352863727fa2ffa277d5d51cde4ff436b86a5180513a6230814b042e1874733815f1cc6339c67184e90af22ce415185fc89d3052c10b861d1cce057c7318e6109d2097c141824f053a2d4429e84ef1cde1bdc5ac44e99cc2118410b854b1cde4ff4352863d049e097c5e044618096052c10b861d1cce057c73184610c8a39bc9fe853d0d4a26bc730825f0506093c5ab8baf0bde11bc21544618c52012c209814b042e1874733815f1cc6339c671808f1cd60a2c4038e6106021184214920f01de03ac235846f0ac215ec2b986fb0192121c2c385df0cd221a436084e91962323c25b8c7888c339ac209861d1cce12342508add08c239b423186431cde4ff436b853d0d4a32c4360870288c3560c2b0842308c253bc7254add9cd60a2c025861d1cce152c2378e6f1cd210ac2b08a1c900f39ac314814b042e187473388070dae39bc3218add1cd9)))) (q (q (ReplayFast.packedGroup 6 0xccc0df8803025223b44a0959b0c36255445480f5046e1e1c400912886ab0e040a5801d004e243c073832d07f21fac3fe835511da075e1f481d730850b8e34b80f9128e0fac1818741082610542518ac90d1a52ccca3890f12aa22a4171832d07f20f1411b87eb0f2603dc47683e90e41234646896fe92bb25744b9874f12c125763a2874712b925e620b841520f20c14895444d889a009c3f98146928f251c3a0873512f525de34e86bf00fa47ba4bac413082a128a482c41708262412493c46f1169248618189270e7e2484237891a9247248c07c496f882a12b2473c67f0945239607c844d003a009c47385170e822394084995a92db12e44a94965889e00a44924963889e111c1ec97fc92136504c9c4617882e24222cbc4170c2e165a4abc95712f61cec4b049578e8e1cbc4b1491f923e25dc3a68960929b0ec4be9494792f21cbc4bb494181f21d04397955b12f124de1f883f71fa524a62048925872a0eac13d48079c3a201a491c7411185247e3a0874712bd247622780292e8210241eb827c922b24cc25788ee921318542c74903862243ca47fc96d0b4a2592479c5990b3a23d246ec69d0d7e47ba1ffd93d21d60ffa377c6ef126122aec7e8efd05023bc2454c90311fd223e2c58f0e900f105c2098029003a53243e6c67d0b051bbe2cd89368d8725bc4b687411245177648d89370e8224e2181c30312e625c43a08924874f0e9c39c874512f50e9e4ba872f12e50c0e18189290e7a249a181c74b0e8a25da163c0f911861cf44624223ad4213da0cdc1551f3503e620987cd03363c442ee8ea3074e3f9c18190531c0e381407c844f0dde2c2c2fc864125d641520cdc5dd0f9a066c724803306063c8c6aa8d5101f2113c20a84472cd63c9432090b10a3e17e481b86bf2b8d066e2ee8303074e11340cd86c304463ad47fc927b058e1e5cbd1928929e2417a361c0f9181622ba111c5dd274601f418180f9082a201c11186c316164bac3208e32900f4e8c01b8561083e20843cf922d1a2e2cac746419b8bba00dc07c844f033617dc2fc8561083e20843d5879f2a9648b46058d171a2a2c2a0cdc5dd060603e475a880704aa4bac0cd906923623dea409c19327b519c61258f5e860717743e683a70826204c7888eed1c9200cc181856127c2107a181c7cd1026177472484131e2242a477d8d551aa203e4014801d045e19c414484370606223a338c0f900521f341d38eed31ee19c2447c35d23dd204e14580f9115d1bbe605867181f20e9c37784368bbb19c42ee46ef881a62e2338c417116a11bc46888c1118616ac2cf88ad095e22fa163c0f9074e22d4457846f11820b4c16382d1116622c453a88ac8bbb17744688609882a230c26384bb115241b445c45dd80520074011802714210be6019963481f303e420a84ad0f9a2c6478f40f981f20be42ee848d089a0074013987502da0e5c07745dd8bba223a17cc2f9111e247c07c42f984fe223caa587a51036592c455814d04fe223c07c83670dde182446e83b3075e0ea41ce89471212247448a8671065a0be41e188128ddf223c01b827f2a961e948b8801d004e03e4377810d2b0a22ac0a6844d082e10544a688f31a2e3aac68a894091e7007401380f90dde23cc455827f111e552c3d391c3082a41b4966818d280622e24a6c88f1156053443d49418406585a479c8f3111e03e414e82951ef64ad47a948f3915609fc447954b0f42421c01b80f927ba51340c688f3123f0a7414a8fc1256a3e62479c44d18c522ae1d3827f111e552c3d2881b115654ec7fc48ab853a03e2447c0f9111e104c3e68f1104fe026c20980f911563da413f829d08261f3478887a522e249ec75187a90fce65748e688c1055644bc46882d9117e168c46148ab81f223cc447c4130f9a3c4470383a71fce38140ad814d111e41247d791ef1156127c3c848f38826016422d87cd1e220e9c7f380f9089a009c14a9011006a4f749ed92d31f5d223e20987cd1e220e9c7f3844f088e052c0a691f51f5d204602c93a681f310dc3e683a7081a204407c83a7081a10dc13f98bb074e104c7f3954b0f4a45c43d090870c52111c23a88b305aa0b3494d9519115a423c73f90e71e8a4b3404088c3282a31da07cc4370f9a0e9c20680f9102362ec77640f991820e9c2068437082603e4c5d8fe681f30e9c206843704fe00dcaa587a90f421e943f390871036107c45983ef01f209fc20b802301b20aac16c93af0b2e167445f40f9874e104c07c888f1ff619044088ff88f9b0e9c3e6801d014602948f588b2833700cc227844713e2066c83447cd91e61f3421b48f3803a56ba3e6c3ef0f99201e209841104be247c40388f2923f09541278e8c900f159c2b59022874f0e9c403490b898613145d743a78a8e242c1d38415095a247c58c905a923f124445b490b882a12b42098b19209d22ae20b8413082a381470382028d87345c75a8afd1d190e9e36183a70826111cc9546c3a2021b0c2468413003a10540138ac909461a14346891f276e242c4a088ab100e07844a64807874e104c2238806929b17741df48ab886e30144554941874e11342098447004e050c0eb88069217113420980272092242c0aa8faf0286075c63e491f8826052c0bc816311564124485c3a708263a8c3f4904e9157113c0148037083a20843d5974f0139) (q (ReplayFast.packedGroup 6 0x2304163874b118619ec46e830d0fe10b1e0d880f9003a22cc4608739118d06c616381b1004603d43b682ee858f008c07a8769118506c601180f50eb21db40d888be848f054c30c40278d7e19ec99e4023af42008c07c80f50ece13c2011c01d004e22cc01188ba804f03d433d802682530ecc8a24027804e22ea014c2891515009e00e88b301ea1d3c39d88c112ee231a011c74d1185007612380f5025222dc342801d0052008c01389750a1228441a982c7061e24721a9c029004e007401183c301e90b1e12380f5025222dc34280f908120c341a388dd11861ccc463424792ca03d20ddc3450ce906c620b82470b1d04a609480f5082e00a400e84150046009c0d880f903761a7435f83dd06a628441eb88c1058e1d24334867b11850f5e07a86bf0d3a105c20a807d0cd219ec304435381ea441c0dd42c781ea0c341688409075622ba0ddc1b101f203d446382c711821cc40dd42c783620b1c49388ba858f03e407a8733037758e446141b181ea00a400e8023004e1dc43b581b0825303d4014801d0046009c4568129058e231c0dd88c106a60f0e3b8876b08f50d4e07a80f90e62453446141bb81ea0b1c463876f259603e446188b50e6611bc45d4129915a03d42278417005204a4257876f124a0ffa094c8ad048e258c1a180f5089e00a43ad892881eb06ec094801d00460f0c04180f51bf20f641eb877306a6104ccb788f10b3a2562209c129003a008c1e1808307ae573445b43d787ae230a1ecc0f5037622fc20b86430b1d0f5e1eb8129078600a4013801d004628440418df9097622e21ebc129003a008c1e1808708de03d21e1d6ff116907860f0909a81eb23041e180f511850f0e09485ab11590e3e01b940886a719f400e802306a503d646297a1025203d43bb838e848f113c00e8023088e009c1238add0c410e3e45688c105aa22ca1a9c58701050b361e187ff06a504a60948413088e11d421e8415025212b4166823b088e11d42308081071e09741a597051186167c4a784bf11a50e3e12c8129088e11d4040838f082a5e8446280f5095a0b3411d8461253e152c22784130052008c01383d707b21df434e83e70bba09ec17686cb249e5ba408594af2342519a2eec21d0bba25ac4b8859b12cd177647f85990b3e25a21ecc01d004e300a1ebc415095a00a400e829507b21df41eb9601045d0f66227923706ae0bb481d82950046009c34e9341065246c40d6810a871f04a4bd088c501ea0b3411d844708c2152c227802306860f643b284070c42366c05c825d246e40ec1ae8bc9071e5a240d74461882e164a166c129088e113c166862508c2230445f8599117a0f5c2cf88c2859b231407a82cd0eca1d7c2784461882e41ba166c129116622c416688c082532314125841501ea1914230846f095a04a21fcc37d07f104a607a8773118603d43b98417082604a449784b7125a4424377459786260c8c130446188c225bc2ee90e10c2e23342cb88ca8c2f185c2cb84bd127d185e4a584c31279177630b85dd1296131c4aa4617919e235c25d88cc88c3111c23084728c2b01ac21e45dd897e12f44af4597897212d4467455187be3e92278c029003a008c013847a86a71aec1e1836d06a511ee3048a1088c30204b7f43d7889e105c20983d70cfa08742fc857c889b3b9436f8ee087af105c20987cc8797171462743c583022c9a1d3c07f079504ee15a813a86ff0d145dc437586fe0dd21aac4572f210cce01b841e86630a64435430388ca537a17bc4632f2d0b9621d846085c71214acc42c787ba5d1a07ac6d301e908deb49922e846b0474bac420182a240e20ebc28b319106ee46280f581f203d40dd8029003a008c01388c30e7e28420ddc8b508de06ec07c873d118106ee07a82c712e103d687781bb01ea234448d41bb81f203d44904109832a186207bc3d706760e3c20440f581f203d439788c481eb03e41f580f50bba03d407c891f07d611bc18140f581ea234449c40f581f21d1c49180f701ea255c4ae99470c9a1ab410040f581ee042449181bb03ae08dc2378597127625bcca3864d0d6a1b2cb4186ad11de24b449888c9125e244c4998331046a19cc07a869908f60b941e18550846f075c07c8745082e0e9c4b3907512d6439c47941d781f21d1433e968303ae250c46a896f12d903de49180f901ee08dc87382e3074e11bc49d42e381f21d1422784472ab62344171913503ae188a171c93511de24c430a859d126508de07c8747046d03de49180f90e8e03dc11bc95712ba439c100c20112b2075e0eb8806840323c430b859d12b506ee20984150cfe06ec47284a281ef249c49180f90e8a2404475896f12a61a6407b820112ce387416488f4840303e43a290e711ea44cc1988233121a080417b41d78bde24120ddc413082a142c4734129882e2452084c0f90e820fac00e802702960e040848303128e11340dd80e711ae4edc0748979037e24641e1812911da0fa4a5882368253104c20a81291006139425141bb829603e4084891f128e11343a081d711da06ec07183550fe624620ddc1bb0702052c00e802701de25144bc84f112320f0c09488028213052c00e802705c6042489980ee85c7052c00e802732b508de36182e30d2e052c07c891f128e11341f5830307021d0420b841509ca127c895891905ca0f0c1aa80e311ae) (ReplayFast.packedGroup 6 0x421c44548d9893623626a1c03d12ed34c602793a6967b103459e4d2f87de5aaa696d645157105fea01817e9a4f093c9634cf585060a1c7a34ce785060a1c7ff4ce380920c040bc81152a1d216e0bd811b007e137406395df20065b8c42d4ccb82be5594660d0c925fd203e0af81551e51124eaa282e70e42147a247c493091e203a65bc56b071d32d6468825c99471b0489c4c9d89aa0554a7d4c9191da0af440a93af20f2475a647c4dd1191321601f811b05d2058ca5e81a12341320e01e9806911b204c44680052685320620689bc91db16fc9d7829d11d931febd5944c8213064c08449af80b226ba63ec15524f131e60f984a9118e293263bc2a314ea0094c7b4c75833e1ad2639c6c11141318e1fb8541039126bebd593568d8b063431fc457095214c441c45f78b7e15e43c189af1f4a0a642fb85fb0d8a18fc98d4a298a6228a262fc4572dd9313e2468c2d82b63e825bccb790f513016aa2866309c619442c14bd584aa093c71d446184ba11825e4c0c9018e138a35fc6bf0eb21c1a3adc70f212d1ab631e83f10db614f4352875b0d5a1d52304c25502ba0fbc30442a5854a2c6235dc6c10d761c1a5dcd42d08a52de63f3946c8eb718f43ad40db81b616ac62f4b698a6212a45cf4b63809203b4c42893495d32b9c57185a515d12d7e4f489e50b4a27aa5abc01f02812d2eafd8a8c9673172c45f81f30ffd2cae186831904c25fe2593c03328aa107a173c31d22620b9a58cc57921612c2e2df82a316ad2bf610b815529392b760aa821695b707a437d81ec9513234c5b44a75860205e4a884a6bab92409250ad38524092846b6788a12bb522be3c184a109324e942bc88ae93e3056c0ac9032933f560c442497b8296533a4bcc1f312ef031c0154975890e2b0a4b9c49d10fe2d2a4b8c4d92b8d1b760f988d486af571c085c2a319a5040e180804903e6172c14a92370fc6575c84c83572a8e224495789c9119e040c085456583e60d74ac18f5900550fd636e85650bad094e12983f505bd25be3528c9492d7172c4b5496d897e295a4b5c4672aa125a626a974c86bf12a453884b303e6040a0a2c16706be05124b3c3df2ef24ada099c29922463e9409993cc80330064ab646a784922b72351c485095908c635386a3046125962e2896491db00844764965853a57024b1c27f013525862b0833292bf136c229495d838622124adc8d50365256600c81e692af5e4c40a42cd86da0b324aac6df316246324a9c4a914e1253e0af981e92031384480494b89561fea223c255088d0f0e14283c2928f13545fe490186c624024a2c2ab052e46448d996d1223d250e74185691d3d25060f987be90270164409493f853e17148518e92927b0a1414088849277133c22949238ace248a49cd16b126b5d5ca334933912a415a498c5892cbd24be36f8436925b10344778a36925306e42654927881a23bc51e49258b9640ea404c80930e1248e248841a92430574b13491f88ce22fa48ed4411e35246e3e98eda879713741e5491989ba22da48ac5c5053a334a1e5c1750795244e26e88be921f125c24f9204921b10344778c2c920b1cbc5484901a89a423c0c682ab16c6052247fc3eb0ef923f6405888491f71b7c0238f07085612342b0929130e123d636f91ac91e7171414e835b263a26ca478c5c5217123be1f7936c91db0af413b48eb812651da473d349104908b6071822c91cb1b0427144b1843a46c200ec01d0961032e00e80ca8bcf00742f3487f803a21fa46ec01d11f5235e00e967891ab00749874891803a2242469c01d305d040e00e810291a30074bf648cf803a553a466c01d2cf5232e00e93f89193007485e48c7803a5ada1e3c01d078d231600e96a8918700749c940e1803a0382460c01d2b7522fe00e91b4917b00748c346c1803a1b0245dc01d298922e600e93b8916f007485f48b5803a41da229c01d08a5033e00e80ce8437007410d402b803a00aa04fd18f013e1e82459c1550c3122c61ab82b904f122be1518b390bf522b637e8ad291534e6c40b48838ad60a341c7486ba9ce106a42dd6e925dd204e42d9356900f135cca648038862166c264480186fa13da3ffd73f04f51ff613d83e515111b0e2b4824f0d851fc612793068fd700e453547e5803a10bc233842b085215cc5158a1511f91f3614d91b88f7f171456d479389523b9a3b5c79f214d1d7e0af8fd28eb70fc416f46ef805e00cc77146cb82be4a72361c5df000e0df416f46bb8ca2138a35ac163251d1ab642787e48d33171413e4697847e44c233fd303233d19ce2d6954a8c430614a4684dd04d50a3e36f828e84d7007406380430286400c0d9826b261d185e39787351525142e2858509077d182608892271105177602c845b0f7e00149ee45a9913661240d9459d867a087cad44249803a090c124802a89e300749388de30e4111ee54185a915191186a82913117a9113e26892bc888f093c7454417832a14dc9904413829a104a20ac4cf2051104e9a5990287ff267c84943f986b6059cae7827c87bb09f41cb8276865b0cb41fc43d984ee447c9ce43d78756101a1e7c02f22e50f0e1448ffc86a7056c40942ef8c7218cc82e42c78626485a0d8c3150642102207cc1792bed03d61a18b79043a0f3a011d44f21ee5ad200ec8b5003a11bc011401d836203e400e80f51166))) (q (q (ReplayFast.packedGroup 6 0x45ce2468782a2b7456c94b51698d06483a8b1c15d02ae18621b1c18d06c5457e02691230af20a640f98a61045544be94487bb2dea52227eec1091fb91b36366912ea2bb1974982515b818e012c9c588a1313145360fd8276a26f574c974492f8dae24ba88cc293224d2e2e3608b8b2232561a768c2931da144d612597cca25f1b3c229512d8ace10444e3512b8ada513cbb4881f088654521b1c3632f5d44a606a802a92ab057c143809b0f521e9c43890c712a9449e8c684431da1152637a8549222b1274a9f51098dbe1ea43d38871218e62c4937495582be5d54c4a8954a20f00fcb748082a207054c58e50f78f6e41cca2650f5850e0a2c44240d181a2006250dc6df143649ba879d0f72ea91016202877ea1d74edc5cd80e8a1af1db4b0d50cd8b8a0a749e750cba1c651124b7c4a912dd42fe42b989685670accca850bda1c644cc87390db27d542e63528569197142de2b4930aa16b1c24b678702a13b159cc9a486b8dbe1354248856710d5426e0b381e8a133159c1c75091806e2442844c5cb2aae46fa842c99314e212fc25c8a8d21c2299283dc58b0952324a83bc0352c7d41d6254964518a941ce0c699008337066c81281531f4d066e0af819a9b3f367c9bd506faf6e026a0d9c16f036541b6019923aa0d70004c884e01891a3802834d889112540e644993990d9540de15e974b102940be0a6915f1f35409e0d68a9313953bc6142828b1de1256e0f9895b0fa5401eac487a127853f7672681911c953f6608480ae9257061c4954fb78a72053a7d9c4dd02ea1f4c8018de72d71256e26e804902de400c4ad488b8c720b7a0a7c45f09ae053c44596c6804716dc0114c83864e320a531d00314c506ce88690032dde06ca361c6390d853e8622b944a9f3b0c6c18c8069117924c649885229f3300e47c54f8d8922509a7c5c491265a22523e0c1512e4a1f04b464f898922513c4248e009f0f0d44b584f8591ea4624baa4f83aca6210a3bdc0590122115c44a844f27321dea7c0c35b07713a5631c8e949eff117c1a94f5f82c607921a9c02f06a51b0e14486c29eb715a47274199849e15a40cc4f59a82a498230fc61f0ef923fe47f81c89e4f48149e74df9890e37e40774565809a1592768c15f2b961b2a6eec6511bb93b363608b7c9d33162c5dd4e958ad25502749c1932d59397e08892629c63528c9e04e2f8b6e624a709d731104a4f021fed1310d2e0ff2700c4d10a621b7c2794dff89a230b26fcd11d01cd03c608680f09bd300bcacb4de3acaa46ea6edc5692015374636f81729b9f063cb634dcb8516093ca5248dd893e125c46e4dc985165e9a6e0c70b16fa15ec9114db5823629d2657c7110a6e32ba6d8c5792b5132be3938caf0e46451ca638b289b535cdcb554da5af3a44fcabc4cc7806e565a64cd7d90e3a1b242294c49881a23bc61e4c43895232625e6d7d9228e17d2598d26d2a951fb614e85c5301d15662ac91a2841b4d043f6820c942f2cc4864894e93ab0dd43a546bb8d76114a1bad14712f10b2e621837505961d3439d8cc685970dd46218c490e663112050c17b2e2e032424b80a101dd0b264ea82c9179a0b2a164ca430592285a6d0c5c5053217e26cfd1231b3b1544bbc4c4baaea1e0a39bcc4b0e6e2a343998a9098972a0453e873114f53106233902e983711249734afd812a2bf24a0c2991281182e22c860a93e327c4b4b4bc785da306a5b3c451178d22bec5488ae8fff11443ff468bb18e2d9a00ec68b003908de1f28236870b17fc1c247c580921f125f7c07d2cb913a614384e893930bc44e44b67ac1e2fba507c37316cd0b2e1658a0e987f23540da464f8c9e197438349a5862a0c9413043a7934a122a107c05f017263c401f8313064e63d446a820f25dd095e01f83230622095c84c83a725dd306e36784890cd12d7e19d8228964b2c9452c4a9590761322549c1191ec63f840c78fa88233042479d81911e5501fe08c807f213242123a5cb5f152a1d143a58a92952b291439e8a468e9f44cc87382288e871d0c3a74335866a27aa2e0d2532fc617043a68a94982b436c30b4749951a2a443948a8e8e6f1d2439b8a94978f1b3cb3e490594862414547497992f22f1c3a5873915292f3e26289fa978f2a3439a8a9096bf2a3c546874114850cd619a89ec8e9f1d243a78c4a96532ca45af8cb10e9631025afc7450e861cf461f433593b20cd44ed46179bfe185cc798a4496670794a8681ec879b27b41e689ea95ab2f1c56a8bae963f0fa42784b1d806e4572587cb1d161e2c7c5994b23844a2c8a592ca570e52296a591ca21086d2a16024937a94435f8c6ff4a1faba6062a4bcca43148a1cc452445ab809225e22d3cb5f08f711ec2d585a715090896510822506da0df450f4ae983e60a641174211842200aa312c3e907ca18921bacc43222a32ac39a8c3c86df2ba41b785ab16450dbe59685a716490dae1b58bcf06ea30541b78c1a86d70fac1b58bce8ecb1dc43b2851f2a41366e248886a8f5b014422f93470f5a02c26c5cd8b16ed36461f494a89b1b51bc96190c09b172ec43978bb29b1300348604d85acee468a6c0d295116d35ce1418d69849e0a744e94d659142483a6aecbb90be90d4e028835294df29bc05c4d4b807251620bfc7a7218e470c3d0883502b6064c22f817f2d21222e3e587c90f76) (ReplayFast.packedGroup 6 0x4f9e69e8d3f25ad4dbe31c936ea7cb0a2c72f53e19dae59947dc53d9a15e510478e53d78f124f3c088803330754f3678f93cd1db925fe088897e899b12a426653cf9c8638dc9e6c4d72885444621d846321164e748884dc18d8237029e5d8cd1e3932ee31b8cbaa7874cb466253bba736210a9dcd8cd1c854e9e29f90af1e3a391c0c9986ea74b510482b937f1d59244e2318912a73b190c2a65399a6fe39a29cbd0af28823eec757814d248300bc9208096a727574c8145141a282026a9c7d0af26fe3aba9c5d44120854e0ea208ea4a6f7012c1b052b1a10e031c0b9939b289a05b422892b092cb510475744cd886620a442084cc8ffb171414e835b12ca1ff43de537982d64aa257fcaff07714dbe52f8a6508de292a9b6d2af1a854daead88884a2f75edca5340c98096472414a96d72b060d745958597134a15cc96b917b114203243e249b3818e05b41ad98ad13660c9c19098aa8b5357ac1c682e50876087487f808a86c358143e993ff018e05bc1b085a8a6cb0fdc908414987420522908c1110a7e48429afd241283d4d6604a815b03e14d5e44e809aa697056414986d923094d269ee8e68a65f379c87552f7935e3fc2936c4df09c2571ca4a5113a5ae49f2851c327062a048a6cfc9931b3b261c237898c8c07159c301493fb19a3c2a466d32f25fd089e02485c505323e9489181f31b3e0f7c6ce85710aee49b416196d7044e0c8c1928311048a233446589770192035c5e3894125ee546a0b2d8db0b8a0a7c85190e9014e594413d81652226493caa2893e8b47168c4ee5343a2ea2cca657c5ff195d4cf6c8c86df2b2530462db8c10a26b043489a5191812a4642078c03101e1284e01c8a12a3ef01ac8fb4c49836e31226e0c04d1b8123ce02588f284d705ac135520d809248327ecc45f1fb14786c7291e0a35b04948d650bd807e42f26fdc4571bf5320e18d8c829183118c4604203a1c6080a609c2991825306e2288c1a9923190464853258ca64c92585c64116152c8e23194688d271dfc59142318d2608c2479d8bf11e5113e22b844e846f231411b47e5809a1f92107c31b041d1fae31987eaa66b055458e4db588760e348ec811b003e022c6da821d21ea27e2996c6c10e054c9632586510c9a12845ee5311aaea436c5eb43858c620e12987c4d10a623b42986cdb5003e4762983c16303d105162708144a60b16b4bd35303a7463f7a933c58b24cd4be6ba4888492eb080c4ba80e8a5ef11b422952f58c8a5eb2978c28514394346172964500820e3421d911702364764984808b00c632d456293bd061e0cf455c872501ce60342a58179249e191c15490d0a5cf09544ee4c5d88e23174360914f0e061a1421352d3831a64047d752cf8a621344ca7932120e63e3a85cc6a50e222a34a638a908e0b1c1404e4cbb8dae42e42b4889919754b2e8c497d0a58715d4250920ea5831a94afd52bf8b164efc63384bf15794af65468899151d4ade38f8f10a56714c4268947b329e06349748edca547390cafe8f1a987730ec78f44f989f2509427b406f8dbe31f4037529d8a7a26ea948c18d0fa60422937c4fd116d080e899957501d50336066820293930a4c04e42b385662722921d4411e250ace0509243056642bc937528b8c8a4a7a940d4411e1549e664c95fea4df38d4088825527ce01d2936d601158a478a91dcac3119f233c09150d1a542324e664836b086d24362a298408b0306dc48642b3807e42bc15986330bfe162c762923b095220a442a83551d7207cc14c85c509ba231c2c08453192611ac9df42b39d8e16dc31985ff0b163b1491d84a9104a20ac58d916f10fa0acc868860d0ace0b147184789832649b2115c1f323c61e2411552438142490c8578e350222514475e526d831e3b5a92dce451c7e4cac7215243a15e3af412786330bfe162c9218ec10ad638c4762525589ba06ca929d20711b9008e31780229f43024c26b85b71f4102860509253215e3cf2929c0a1220227268578ec2814302844e452278dea305a4e4d0f11d76583441687b7289a06343e981091dcd02868808547014242bc68d8d1f1c6a59acaf3803324a502860bd8547007a474c95c811b014207941ed90af1d822724763924b21de3b2c2568ec50d4a12a453949c99a3e18cc08d85b7310e5bec9138ebd139229d2929cebd114e3b02659cc991965284e127856b1425492e32293ad089252fa921cb1b09523b12159cf0d05663b0291dd60d27823b1258dc2e508760e34b228b1a90f3159c43c5231a18a106c2488ef2a45f003400087d503311f8e01f81f3056a1f8c44844cb8922132a913c2891d7d40fe02c8f66891f123c44f4973830e25ca402c805207d485e14b90e8a41b07cc46682269753250c1278ba892373c749ab891a9b135b144f242099b120822901c5cb2be1081e0278206a3ef0954b3651f59dfe0a0477951efa4863a428f4c5610f1547860cf86b526c2058c1b08449324d08d605c80170469475e0a68216a19b3e9489188b707be4de2078c24d218203c403a4bdb83e64334b6b45eb8bd62f6a574c2991f4a448c9bd8ae903ee0f7c1c151cf922a22dc1ae8970a36b054c10b51ada93a05540ab8e3ca34301248918ae905fe0f1a8cbc56b1f2946460a5915724b90b2e20682ca98d7596c2548c6aa31f0c8cb755187893a5e2a8c0c49d3249)) (q (ReplayFast.packedGroup 6 0xe341728689091a126410086031e36105482b460382e6158423186030a7e05741c48ae315de34f469f92012176114a301d0131e26529c3d488710fce1f6c3614201923a053c172964501960aa45e882010c062212100c91d029e0b94b2291d301960aa45e882010c070fbc0558b41095249245ec42018326633477f917b1ffd053e065891d0156053c100944102e63ab474e8e870512164475286211cd2640c8b390c48b231b7c0ae84912255080648e80ab255208040a5818502d610440d6944102e6164429f86031bb62a4c4e34591a0863ec40c7912c829f032c48e8bd10552053c1b08e431d5a3a7495a8e8686c302ac0c989b9035a492448989f707de38f49f58e90829f24741548bd1015600f43d988850b223c6c80d904b02b200d4a03906f27ba053c1b097068b23247405598cd029e244c0d685908f6724741548bd10f6651040b983ef11be056404d87a90f4e20348e18b3d0a7e1b7c5778ed12bba0e2c267818d2c9d2cf680990430ada0e3a46fcef51e163c4c29f88de8f6724741548bd10156244c0d685910f6651749f047b39dea3c2c3c4856d167e13b45a245918a72064c5a1854511de2cf2065c0cb0b221ecc34a98168f6716440659817264a474c1c6857328d2633478d8e191c364e4c91b4591923a118c57c85908403247444292a9030a05acc1a893f2096080482b4591819624744428591029e633478d99552095053e442814f21ea490a2c8c91d110a244cc1a893f1e365184825414fa0ae3c548228539032634bc89f954a819724742318af9019624740a7902903e6133c2c8853f26de3b4495845918092231c0558f9d2706127448984d909b606b49e78bdd0b220c5434d85012475053e99291d3071a0b942468499205207cc267814f0f6643d461647b395c61384c6693e6829f15cc0a78e0b1c123c4cae993d6829f14e40c987b3273a4f5c0a78efe8f67064c2678d43009e4f7c3d988551bd9032e48e846301962be614b81f3238a22fc0b587fe927f063c7db40cb923a032c57a893f15f237dc0bf817327e63a7257cce431d2638f249fc91d01962bd402481f3127e2be40a5902e95f302ac0d6934925012bd614582891c7916462838590927f244c4bb8e411d3634c475240cb809224740558af515f24434840814b03e6032cac5853f127e37dc0bf940502e524fe29f893f288a159c0c98dd1236d420657a910d09ca02ac840510d89ca247492e902ea10307cc02480c71a86032cac5910d21d601ec84550279bee05fc0b94af595ea247457c90270296244c817c0ab035a247457c8639205e4f4ca12502f95f2118c3c494450a72150c0b98f1f07de190c84082ab21112bd648e8af915ea409e9c5924295f30a248004af59226515448e9423015606b4a259225205d2bbe1f786df02ba2bbc57c919915e92476b158367204e24749f292b182b61394231937f274a0a2c928809b0f4205fc75885dd0c864ac49cc53e5923a409c9b7c53f09ca422c9dc811104aa01d43ca908726de59cc31c8f1aa6df367ca1991052c3227a2997d37f1d394906be5827aa46f17747dc4415882a30b248ec91d204e13948884ae38a7e1e2457195ed28e2210a571d8cd1dad2476813891d15c648dc2ee9240a46f056c43d846324a248dc32185dd1f5d48de0ad85cb0516199404d4c378b9648dc176810295c7409c48e80c702da4ca401e94072392104465a8ae3319a412a571c15b0516026c0bf900b1bb6093c571491da04e2474a178789288e24fa57fc16d06b64cbc9474a6382da00f4be28a632ff52476813893f123a05b4063803d0a7e1394055849126de30dc0e1835b136643ac94783050d0a045c57f5241a80e3eaa813d02724824f94a33d3a50516397c9c153e5a486409e81380ab24820e6c0c381ad286a141cc1a93e50b23085c2c88e68a86b02ac0d693cf0f1225fc12a9433220a26da920d241204d4f5e1458413273b51047d852418876474c845c46308e64e748455027a04e4f5ca1a94671d4e3c543089240a8cf519ca3a86ed006e1e948b8957f27ba399aa3ace41006655fc85487972e263bcaa1ad4351d4e3c5482293a300a24054c479336a86b50d4a33cf0927ca3a6aa1ad6651c8200ccabf90a90f2e3bcc40c94352bb54f5e0558187122606b494093d72692519a940c0ab035a2a4c4cb9281029a3994c868fa8a6934f5c14580371cbe4d240c995bf042e265aa33c913030e02ac0d685071f7241b47355027a04e519ca34d44120ad519e489891d28ce3eacc8187b310aa0d5482554679226518601b93dd3069409e813924305164e2a997c16d018e172c0e18625265d4e2e912938aa04f244c81394558a724f84a2a945d8516104a9f0d3e11f51515629785430a7245dc78f50278156244c0d690270516512e3c494458c7250264df93cda8122712813c03d030e50dc4899445015606b4813818f029a27142a293cd137e18eca04c46f1395409e055942f281206b44e289c30a8a080c4e684b72a3226fccae846f204d51164898187284550de25680ff2e2d50bea208ed6a84b02ac549906ea84702ac0d68997031e50260c993e1152520268de86df10124b6aa02c639224d4fe64fb89ff233228229f9c6df282521164b488451b9d4fc634380eaa7db1fcc30b469588c61a5488853eb82fe37da93fc54324fd2d060c984a91681) (ReplayFast.packedGroup 6 0x17d4369939b0f2a210c3fa84fb005a4bf2059c053215a02cc9dc41cd82fe02a402985bf08c6114c26e84cf0c82545c0e294431c123c4c7528bb9005e42c413f935e82ff014c2df846308a6133c05481f902ba14fc0bf83ef050e563404d87a10f4e208c8e19809039905fe02998cd02ba118c32085bf1e164eec91040b3832614fca13817f016652243e480012806532a0fcc0530b7e118c22984dd01525104789904302b2533c61287a08167117c3209087106a02cc29482ab0e1e2c8a054c05315b2014c2df846308a613743209517015602a402581c51f3a2ee42fa81f902e61bdc06541f9899e510a054c0a900a616fc231845309ba07e41008173207a1534c8a827f06a65e9c99743539c866014785420183f202a402985bf08c6114c26e8201207a09ae2c2854c8403117c100942706a665d2100ce3d300a3bf20fcc0530b7e118c22984dd0c8202ac01e8413319a02a602985bf08c6114c26e84cf0c8208040e29383015200bcb0a93d4838b1904626843b038a0c3418c81f908c1080602985bf08c6114c26e850704d63a940b98f1320860804065426b80a616fc231845309ba141c32080ab032609ac23a903d0a9a645437b82a32a422e74b9e825f136e277c31282e31bce278425c89808a0f014c2df846308a6137432080ab007a5104209caff02e509ae748906d20490806c8a86f704fe47a4a9041c58b7e118c320951717720e32065c54d207902a6a218f1280a7032c0298201015226e40e283ef215e26cc301850713e221142098fba838b0714954814b0196014c10080a9137242bc1d1860323fe51c43e440a9838a010c0b580a91172271c1f78201019642bc055860313e209ac26787d11d66104c83147d1a15e3a4c47a8eaf109a1f4449049f1a15e3aa42099058938f080402980cb137342bc81998cd02e522e69bc81c48a0f42bc736893f1d5d080687881c58a0e032c02981c51172056487a809b0f4e470c1f78507137202ac0e28053019642bc0d683a32d56080429c8eae9373032c02981c51372271c52783ef215e27c487a809b0f4e470c8578603039a5aac08881931d5d293e857903326fe3a5a4e3c1c500a6032c8578f211e2e391c782853f0dbe0444c02892107de0a240ae93f929323c3c3e582a9091a4b6c2b08bd69373141c0658053038a22e40ac83ef21ea42bc04d87a7238636a429c8e5f1d5d22e687a90af1cbe3a5a283c1c500a6032c8578e471e0a0fbc78e8413822214e40c9967327c6072a0e2c053019642bc45c81c5137243d4283841320ba3efc29f818f225e1f2c6e74413a15e032c02988b9038a26e487a850724ba026c3d391c3138e14fc20949c7a15e373c7da86df0712504c2b0838d1f59141e8198fa30a7e135463d8c2d0a0e40aa4dcd0af1e423c5c76d8f050a7e21120e2c8b900a6032c85783a323a626e487a89bd07de056404d87a7238647fc0e28539098621d482649bd9f4605ccadf902a937342bc76d8f05127e3c724d9d0af110a3efc49f90629173014c06590af117226cc87a89f1137226f482e93eb20c526f6857860301361e9c8e190c723fe064c82c9871091a1244172904c937342bc813903293673c844dc8f16917326cc02980ab007a031c0b787d315c24954073889b020a4e7c45c8082936704344d98053019642bc4de89b91e4126f629f84e500a6032c85790f51bee4fac3d3817323860fbc4f881cc93733c147498f1c9367043402980cb215e02ac08b8ae11e2e237c81989f107de026c3d391c30c060732408c9c50a8a23bc6404053ac56014a283c48d05c9014e85780cb0a0e014c20983e5136617741d18810936742bc9e544139e2e237c2098fb490233efc145906e87cb0f940a8815b1db50f96c258f168357056c8a0405382e205b406380cb0156014c0e1835b08a24a3c0d591f304fa26cc00d93b683570f940d58323058507ee063816d265262b41ad89b3251e195c0fd91f307ca4db2029c0ab102255dc0b68de700a5204640880ab0a0e032c85782e50c06038c21d816d14c6191c52787790eda3e02408c507019642bc9ec899720b2237c4089046932f501c4bfd0af319a413248ed0af20b24174823932b202d237e82e828b1e2d20269c790588f6710ec4c346038a7214fc82c4507ac5a032c0559605035a1ecc85783a3030e265c30188df0a0e3eec4048fc291bf3c7479288098a7218eca0447b38156032cb0290af074606b40c386f90a8a461c2a289c5132e14e49f0814d1e3918867e190672b7e4152301cf21029a3efa1d1c18f03263eea1c5c4dd02de031c801899b23be0e8ca8882a886c318e431e8eb4829f062c92e89a081972474065811106c2053c87886030716415c3108fb887172474065814f02e60a241c5462188b663a2301c04321e205cc088816b015209fc12a838b00ea415c3cd91c312410e2e1f7811104aa01d43ce87e711150d86065806b123a053c0b999310c060d84489838a8c0724740a7817307de032c035921126dd0e2ea338f1286c301ac72f9434840301ac4de926912fd053eabd80cb923a053c0658695040205cc75683ef051240a426790f11d4a14fc0ae86df11ea202442587af101a5134c81838b031a3e1c7344201829e032c34a90f1319a4e0a065c0cb123a2f44154820106c23a1c20ac25f049e274a100c91d01960aa45e8814f23a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22fc0a591d1099e5b64029801d0ba612446cd841b103a431c27a852f0a7a45dc7fc9247086d174e029801d1fd63f249958fe88b07014c00e85590b06248c40b882110461eac33988951dcd160e00e8ee915165e9a2accee51fd616b491245079cee19cc02880ca88271b5c77643a389aa00741d18155082639d47f3802f15a1104ebb38037092239fc60e8e7887473b8c71c8eed09221bbc60e8ee686c71b5c31b85d6859746ec065c25526e5014e8788053003a42bc7f990af003a014c77580cb1cfa4a442d68558819742bc00e8053019642bc00e80531dd63fccc1586728197474c7f2405380a6032c165846306c616fc320868086c7014c06582cb00a20074489861904aa46743cb87952512421c8dd95691fe10b2e00e8e7912260074100c9af0c3107e6a8c9263302a1e820e6c6a50c7a2a32059c27f0165071673a96651cf5032e8e980ca82ff137422940cb8196244c029801d0c3205fc4d78fe082ff19042df8463003a16b451240cb80a600744898619019636b47f18fe1200e3f4c61b8fc7294e372c3d0800d210e3f62065c053122600742d692930ace007497b861880a7244c00e8619135e3b9a00ec053003a032c0bf81cd038a42bcadc860303f2080408887b9319a3eea0e6d0f1038b0074065817f272e05fc06581cc82ff05fc00e80cb087642bc05581ad06c506ce2e2893a82ff032c00e8053038a56e4b4082cb279206140d9980502fd0b2e85783a31f5a41347db902a838b0714029801d019642bc1d180ab035a4f644cb817f0b06179c029801d019602ac0d681c5215e11242e993d9132e05fc28385610b0611442f98b032fee104c64c82ca8b0742bc1d1852f0a8a140427f84130406160c4df45d3a15e0e8c7d6904d289a514c1aa4507a15e0e8c01b9833083d0d8e1d189be838b014c00e80cb215e0e8c05581ad06c6071428385dd0ba656e402181850a2a1bd444c843d081a23bca1b95528a0f014c283864521e21532283c8f100a50716029801d019642bc1d180ab035a071428385e78c8a179a283d0af0196014c00e80ab035a0d8c0e283a327b2265c0bf85070be74d342258476838b014c0e2846d116d071606581c5215e032c029801d015606b41b183a30a8a141e20989cb0a0e2f344e845078e621cac4e68899139d07160e2899702fd0d8e029801d019602ac0d683630a0e19142f795e9215e0e8c2f3c4130a862712283c363003a032c85783a3015606b428385dd087a06cc238811108aa2d24a438539006641322eed0af255206142e9c6031389141e1b1856100a6007406590af27b2265c0bf85070be61bd4380886121b60b2c2094507a15e144428a848d0296061c99889bd1f5a24fc8264363a15e032c00e83a3015606b41b1843d137d0d8e0299681215e032c00e83a3015606b44df90af003a032c29783a3015606b4029846906c6151486d84130bce160a209c6211e490d8e9ec86250bba05fa135c463117d063e3b5818a8197014cc838053207a014c135804b258602ac00e81ad019616fc23186412a2e0d8c0c7854d08a63e7433195f30e2e1d744508669139a270424284b713850d8e029826b08c619042df92130a8a147c17388c084d7032c0298193887a4232065c053003a032ca97850721f640f423185bf08a619043318c050a9a174caf940cb86c6014c23186410b7e00740658193071a0b9424c851f0e2e138c45f419380a60d8c00e826b0316032c2df864108c600f4c71951708a6198caf987170e32138c5e48481313203bc0c992af119617d2135c36300a6104c21d826b05ed1dae32085bf21620ecc2fa473d88c619042df839709260a8ca554625a85e4e74a0386248827014c1b180cb003a014c23186410b7e1bdc60b85f50546104a1b1c05308c616fc1b1805308c6190494f436386c6114a312d4411f51160e9e689cf0e7a2732294c6830aaa160a283c5bf08c6114c95485012079118647284528327118c32085bf0cc657cc3ac903c831f063c0c9878927323ec2209cc0508a50e5e28f82e729510d8e26d84630c8216fc1a985f509fe40f21a9c51f0e42306c18e9130803b014c56c801c840342bcc668eae83f342bc81983ef13e106ce857896481531dac416401d815206cc00e81f9288242bc40441f9a15e4e9c78b401d803a014c055935526f507368578e472af63c720d9c1b3003a014c05490af189a0e34172856f0aea0714063845b00b251047108e1f20b24074450815b006a0d8c9ed41c5a15e4f2c78b41b380a600749aa941c803b02a400e81c5215e06cc0e69047209a3dfc75041cda15e0734c02906d20b107368578eaf1f1a3aa20e2c7d3031a42bc054801d00a606cc48c8455038a4134abd8ea0838b42bc01b94412fd63aba0d9d0af1c8e3c3c8368f1c82ff42bc0bf401d803a02a485793d9036625fc82341b3815242bca03817fa882416200ec0ab09ba00741b380c702de1f4c01e90031136379c4ad93a0803b137402980ab02fe112c063816f27fe1f4c01e900303662b8444d8de7092e0c9c08280e7003a40041cb8cd282ff137445b8052815302a456c80528167158485840a98152014c2df846308a6133c0bf81cd02ba071405981f90b7e118c320951726fe34045dc939b21621e844b141f980a616fc2318453099e05fc0e680a902ba0714059853f0c82545c7218d3d1772) (q (ReplayFast.packedGroup 6 0x5e9c43a90f5124a2b72084c195038a042400e80cb21ea078eaa587a110465e9c49941c5acca0652084c01d007e07cc0844195832a39140f9803f003a071478a8c851db2653c78d41c5803a04260558108832b065400e81c51c82336c2b386391246207c43897551c7a05e458095832dae0adc15d9105329624d20e2c463003a244c43388bf1c6e390c72484cf082d065600e80ab03e600fc08480cb190a06547898ed702e649cc4354195912a209440c87bb22de159c491841f1dfe3b5400286390512135c0ca88130bbe0ddc09841098236151c0bd8913257207943378c3e8197046c024817919c60c0453a98e301d6309c00f98030d0a441c1fd96e103c5014e0bc94d8803b42bc00e81c50462014c77580cb1cfa095422d90fb1f9e00c45e98ad902123fca065d0af038a007411882a500a7007485781c500a639f402885ad0196468a029c01d00a642bc0e28fed040208c46dd838d05ca31342b0856f091a3f3c2d6824f0cee41f43d0800d210e3fcc6658fd911e63f6a100d0af003a071411880531fda02ac7f282011cfa0144a3788210f3e43041138fce840308c400e90af038a0804152d6811dd508c600e90af038a3fdc0298fed04620a9417b8e7d00a2202c7ed83d923a23f3a1ecc6390ad2430484a975485ef0a94857801d038a08c47fb80531fda10ec95495eb029609fcb1598670c723f6c30c86df128d0a96118801d00a642bc0e28fed1fee3f9424882a5184239f2152c01d00a642bc0e28fed1246207c43885670c725d54ad88fda8463007485781c51fee3bac11882cb1cf908c600e90af038a3fdc77582011fca18e40298fed008210ec4aa8fdb215e00740e2838d05ca1a242d680531fda02ac0fd861902aa22347f94201803a014c85781c50bba3fb20e2c2310b7e118c320951705ee071410083d9008e0a949c6825f053e23c4a7594ab263a15bc36083972be619a43ab875909021214aac43d9840208c42df84630c82545c0e28053003a40f484b939b0f2a429c93d8edf0af222bc96186bf0be90e9e14e8ad2840308c42df84630c82545c17b81c5003a33a41d388f11772080473c43a785ee007402982310c8216fc0e284631c7217dc27c8e70846308c40e2902905ee007405583d900a20e9c2208fcd21821e54411965b1fe1110605581c505ee08c481483a707b2014400e85cb08c6014c22d844104aa18e42558569050a4304b178f010f2e1e5415581ef22de4e6c13b930b2eaa190c8c144ab87b218e412a801d00a60bdc11885cb0156071481483a70882097c2558fd10dae43a488589e9025227b2255c64323ed129e2988bac889b445cc3384e28883116c028973d1f9200c42b482850c7248b4780962f0f2e1e740f782ab22de1f543f382770d860a6c7ea43a78b96011c7ce829723da07cc91c91c5056e1b3c09c8b67073246cc1178597134a15cc2bd92d700d22f1c2408485074d0f6600e82f7038a40a4267823100a639dc73d845b00b218e427a8e710ad2442cb15814b088239ca1e8d5fb18d908c617b801d04623ba473d83a38b5a4d6a118c3a305960e8c00e81c52052133c2e584630122349422d83d91dbe00c41288569214e2f4c3cb879d0f2a20bc3c6908710464e6c2dc85bb211e5344ad2862907a2129c255858d046216ca1ecc01d00a60bdc0e283d90052032477043d9803a18e41d1825508b6014c7728051038a118cb1782ab16023b842268dc10d5a2a3c3218eec8747007417b85cb08c6014c73b8e39074639c41488569294e1ea43d088710ba64e6a1d1c2f7003a014c0e2804d03e618e473b908b1cf2231c29884a914da11bc53842f780a644440e2c01d038a0bdc73a84630a0e0e8c1508fc70062093432088f1053e52ac34185cb07b20aac3d68fe08747141c00e81c505ee39d402880531fbe3b8c1d185ad26ea3f1a283c01d038a3f8c17b8e7508c6141c77182550542104412f8d888a0f007417b81c51cea0b2e02882ca85ef00740e282f72d023b8c00e81c508c60bdc6d585591f8e19042e584f98cca19da17bc01d038a014c7ef8fe308c618e417b92a92b6222fc0a591d11fa6133cb62845b00b2110636f975510d221bc41190c709f10bde0e2801d1fc618e42e580ab1dc60bdc7e38677289246546e587a108820aac00681ef210e09f413b80af05520d6c54942f7803a071477185ad1fc618e40298fdf0b960bdc3d487a710ae431c28386431fce14f4a5b86a5317a1d5430c903b126d141e00e81c500a63f7c77185ad05ee5fcc3d042f79b5a026c0af8c371fa507160e286410a0e23c414f94ab0da61584af58463117e133c029801d0b06124420d881d218e13cc297843d05ed160e43b8e768a0f160c029801d0a0e124461085dd1c710e8e0558463117e172c3209517003a0a640f98da1316a49b43df86d30c3216141d145078a0e3b922c1c583038a19042e58463003a02ac2eb85dd1dbe22a48d545dd803a4c122ebc299316a15622c1c1c500a60074772801d00a636bc231855926063f222acc5cb0c82545c61b981089eb118c150c2a115f1071623181c5117e13d42e58053003a1564248858304be1044b6c841b103e21c46108e7b1ce20a1474a85d3a616190c73f4583852e48e48e2813905422d9a2acce7714d23faa0e2c4f500a600742ac84911842071471c44f588c600742c192a92b62) (ReplayFast.packedGroup 6 0x93c3d487a110e21f9c3c6939b0bbe0b7c2d986430e823ac217bd0290b9618e46808d0308c60a2c00e82f7090a39a456e809b0f421e9c9cd90c70c8662f47584485851624949f78173091a057c884809a85ef340468182f71d4910be0468463021200746da8416856f04246f182b685ef151c45342b7811a0424231845f051600740488639056e1344298912705ee105c02c84a9089e4c8421989af0b6a0634412882d25121edc33b80b11cc23a0415583f885ef0a2c00e82f709520164026853109a2118c22f8091112a113c4128829105a16d494488550f6e026c29180b115ba1c3c155976b212e189ca9884530aba137c27088c7222611bc53642f78516219c85e842e856f02340848463003a0adc20b82f71d0a60ac33b42f7803a244c2a38463082e40a443384d9095a0bda20bc04108760fecc90867f02364764045806304ba114c19e980d0cc50ade046810905160adc9888417085e3aac25486a5090a26bc733448583e601342318925118e3a446e086d9193510be026838d08760ff44fc8a5714a608742d14417809a118c00e854707f6244c0f988c705ef12a44d7941b1cdd07e6352853714f9042617b84e5011a118c00e81090c7201640fc8e43082e1d8c78f86a50dae10bc77a8441a62213d220bc08d021218e402c801d05ee07e472190290b961394231854b0c86425c9cd87170f2a4a3491690c1021a00b477a8bc9264a07cc53a870b118e05cc36f8c97097a32b20fcc4e508c60e3421d8867287a11d478f86a50dae11040fc8c6c8213023417b8485021214c431c841704be12ac12a84f90d4a4b9c9fe95fb178110be2179095218113e677d80a9112912ae7248e3b112a45942174417811a0bdc24281090c7214c42728463262212ac20b86d70d4a13d65a58440882f00740488d551aa230ec20b88950b6a4acc81d882527de10dc8de8e00895714c466d8cd71c92225440388251c6e46f48148b09091a4fba084c2f70a621344231864308be172c254810911291216046847f85ca591421d935088834c4493e8c6d0af64cb2217c285216d0bde0468463003a0bdc69f8d3d1e26151c1fd8e4304aa40a443384d9095a127445393fd04be437a1fdc43b23f10bde0468463003a117c17b83fb00a210bc31c82550952596c4d7882b105a3b543f3879f0f6e058c063804b21824a340588ef3021a0aac96c96b92a22172c8d796112c8a3bfc6e0821905be2e9c1c08ade885f023400e8547056e244c909910f082e14dc217825504be278a217c0ab009a10bc2b992c9252a26bc69141e3b1b2078a20bc9af1db90fee231801d1c82336c66b854703c626bc71b42f788c610ec1728867287a47e478c86a52c8a4ed215dc63715d507e688b914e83c7524c0b3c17f0b8e2362084c4ab105102360fc8109003a02348258895135e20b47d5879f0f6e49eca2690731d3d02360fc810903c60aec046801d07f665741658e9b05ee653c26891191cca4c8474781670f1d0fee046801d0a96190c16583fa811b023415dc2cb1d39023621e979f003a151c15d808d2cc63a8a046c5370119078e0848463003a13d427c811b082e18e423f904f088214f436b81e288ff152c3218a7b1326131c26184bd151a299423f8a70882f118c29882b7082e225441291bd23ba052c24286a5040657eca8141e38d4a540c23781e289f300748218895135e20b487b8fa689eb00742a3886702f6046c01e9437040607940c68c7f209e1a94af28a72895721543ad85228883007408d8485209e14f435286370dae110482790bd21b632ec8054485803a046c29884170d4a18dc36b8485088311046554485803a42f486d8cbb259d110666287090d821c0c0bc955d27e1105e29884d1003a653c969932087f73a6c17b828b0c7244645fb8e8f052a10444a18c9e86ef656486486ca85ef3a742988e9a83f30424785801d112a20a442a81f91e1214c4ca78dfb1da6063417b8f0b1e1214c4254990125d210f426f988a85ef3c2c0fc8f090a6212a444a882910aa116c26885230e1e37ec0c680ab3276024422785b5329e3b4c231801d25d2137c84b84ad08de29320fccf0b003a151c0fc88671e2107e644a88291082007429b8b11091a524c4038ed283c729fc44c8a7c821304241bb81f903c60bdc0f183fb26ba406a1fdc03308be0fec3d787b1103245c441392a523b50feeab4964d031a1f4c9ae8f9483c700cc00e841703c643d41ec817910420fea20bc01d0a8e105a0fcc033051607e4ad143d98f5625ec1ec441780660074024817b07b220848ed848d0a2613641fd9263021a03a407580c51fad0fee13f915721e90f6601987ab0f3e468c9a3907104fe44d487a437782120ddc78d97dd2cb63c5441687b703890dde5348108856f219c00e41c5aad2244c76c41098212071415b837727463a221bbd665056d0aee0bd8202856f04240e2925b1c7507160e282b705760bde01b81e3050626ac7c5901a85774e8c80d8913135e3e5215bd665038908c6bc18820838b07141188ef6854b1a9431e85b2846346ac40b8823112a3c6a100c6d723f507160e299332462007431c88670329071600e84630a8e52fc43399330c5222fc26c84ad003a065420d848d023605ecbdc8ac2832b207c40b878d1046225477a8d271e3d04260ca8109038a080475389131cd626bc75642018922))) (q (ReplayFast.packedGroup 6 0x24401e801d023600542a3817b249607941d88974812300f400e811b00b2440400a808d215e3c5c7878ef90a8e05ec01c924b1e4a25d42b5863d091a0654210406980b20074880808d215e3c3c77c8f991e39016600a808d0156089a00ac231011a42bc0348f2107b23acc01780511c5238b47158059002a007404890632cb62ffc4d78825105a0434089810f1f7e012c97d91bd0f3e1edcc0692d920ba4d1cb2693890d1a123429884d1089e08cc0c68197226e13cc35c830b0a9e16f2165d20502fd01a61af83d900b20b2c046801d215e02ac6878d131d5e0a2c31c889509f2209494494a71d164bec0348ea91d2e14c4893435f80b20f6404690af06be391a034cce32dae159411e806886bf0234857835f1e2e012c00e8f1d09a214c4124994f28f620944168edb031a46f43cf86b5251a0d6c0868f051c024b621afc08d003a42bc97d835e87f3123458840b18a6202c21ecc059011a42bc21d82e52c8a141c1ec801d00b202341729645091a0e34344843b215e02ac21284df07f2388470f811b0932022cbed8db505523c9a1fcc425215e00740468059071a10ec172848d2c8a0f6426f828b0d1243448f8811b0d62022c9848ab90b3a14bc2a595110c8e052c1fc84d12b19137e2b08f1d1e0a3c5c08d8289143a022c7928ac50a962ae2212c01d00b2023421d930d21a10f668e980588493023485784de80b30164118d1010039016602c808d215e08c412483d9084a414475091bb0f4e431c1458051208e1b4c00e937724c6403c0868c7d00923eb496c96b92ec91096369808d215e599421243d987b242bc04682490ab90f6612482310da6023485783d9084b41743bd906287b3599402c424980b2023485784250492023485784f51d664d7483183d9204113d600e85470dda0a2c3d0951910461234a4984f93012498a212c231011a007485784f520a205ec01e8425286e413431c895289eb007402c8231011a13d4212c547084913d600e854702f6046cbdd81e5076312340c6983323b5016604690af00b23c5c78784f51e41016604690af1e423c3c118801d0a8e016472383b1084b4ae43b7864680b342bc046801d21523be40bd80491e3a42bc0468059112a26bc412882d1db620643cf898e876342bc046801d1e3a2254412856710325b2cbdd4231a15e023421283b1046209261248ea0846308c41d88559215e02342aed047209a023400e90af0a621344ca7932120e63eb22acc08d215e00746e68fad135e41321d8c4250462023485780370762599421243b18ab20ec482e4559811a00748578dcd1f7e26bc83144f9811a42bc73689af1d5d1096118808d215e3c3c79084251e2e13d604690af1246205c41184df912a3c72212c08d003a42bc6e6835f9db626bc78e4231811a0074857835f0a8e152c23784df084a0234857803709ea13e42488a4b23b659141188507949a12a483144f5a15e023401b84f5215e023482c891d007e31e21afc08d003a42bc2a5854709be0d7c823905120aa18ecbe4435f811a42bc01b835f09f212448ed88170462208c759965b20c513e6857808d1d52416448e83d987b220b444a435f806e0234857835f09eb37241d8cf8b20c50d7e04690af20ba41641d8891d007e0d7a26fc08d215e3c5c7878f211e3a3c9436b877a884b411c0098f9f20a90fe604690af14aa0ec631d90608493023485782cb20a10236046903d09be0fe4046801d015603f6846854b0c8216fc231938d1836151c1cb80fd0ed6193caf98593063a52a207ec5bf0c82118c2a3854b271a0e5c8588c1b0aba10ec36084f526364a642128bc9076225dc12480e701fa01a227ac54b08c619042df8397241d137e046903d011a00742a586410b7e17d423182e687f30fe4046801d207a19042df854b2fed12ae13387f3146108b6882822c87f302341fc903c88ff1a245cd43f9811a118c32085bf003a151c2a583f902c605e423f86bb0be912162b58ef288ff0074046854b08c619042df8493011a00741fc81630c8205e44a0445f8d0a2e6a1fcc08d0c8216fc00e845f0bea42c42a5854708c60fe414e94fd194603aa1fcc01d011a046c1fc845f011a190412f85a687f3023400e83f908bf152c217c4630c8216fc17343fb8d820a7438342e78a3e0b9c27843f9853242c2046c01d2202023217bc25503890ade3528a12855b159c30e41e39c4e35920e2c9e313d6130425d84c713be278488e8980824f110c10041098ca25f5a058c6df052627248c287a70886431c365408d83c604240468f1b005e118c028801d0122116c12a927b17a61e5c3ca818d2512421c411908f20820aac2c485cb0c4e4e6c32187f304fa46fc91a81ef07f209fc3c28fb9024e0272046c1e32cae078c084845f00a2023400e90af1a8a3504254965b105220b442a879f0f6e095494681c52ad2470485380b1021a044c0878f151db2065c0258ef705560ab426885310b9624048e491af03e64b64c0687870a462df44429611118e086444f86ad29722e9a0f1c109011a00740f18ead0876219caf0906483c70424046801d056e078c23f8ea7112a26bc2688531104a39ac9909289031a19e497c41e388c600742a383fb1a16078c4d78e6a856f39141c6843b05ca219c86d964505c23c8a084c1092cc6042404682b70516118c21786390b960bdc74386770ad2) (q (ReplayFast.packedGroup 6 0xaac5988e9a8183005472a807f0bfe03047488131054604dc73b8c1f1d563e941f18a0b0e223a9209bc0c11d220fdc2eb8eaa826301fc74280c11d220a7420a40c1802a39541f883ef1d56307c73b40b7853e105203fc5ff00fe02dc09b8ea701823a1414182811c823a44c6d85d71cee0fdc75540c1802a04dc7538e5508ca33f467f83eb04fe43e472082870cca3a440fb85c51f4a175c45883e31d560fdc2d6933906920d2c4bc86170bda31da05bc27f026202dc167813100be09fc2ff95eb018234e469d8465259a4734c7881bb007e5dd42c589e70dba5ba20ddc27f059e04c4af58d3b1e063c242428e311e25030613f813100be0fac14181bb19ce030423285d703ee171412e98f12032114c1a583f724e225e42e085ad08de47620ddc5c51f4a06ec12bc465259a4c4c22941bb86ba572401f805f03e600ac2e2846508a612242714131802a09fc2ff813080ff005413f85ff0b9a01fc098d5eb1d860a1c14582831eae3db45ed8f4a80ff09fc03f80b7abd64b348e689ab118a02dc87a828b1c1e1f8a05bc27f2bd626ac46291cd259a3c5469d82890fc63bfa03fc07f0506017c13f80b7018200fc90680828183017c23298f104fe63046e381f7282d02de8e682ab00be1194c78807f050609fc125823b05ba1714a7487e108a61eec05b8ce7277a175c938901914921c4480940b788ca171422984cf239a08ec966818d007e09640f98fa515ae22441a8813f018204c46ca407f84fe57ac02f8d391a763c0c23292cd239a63c403f823b0b8a114c05b96e902022b5a05bcf09090a47d412e93bd0bae0d2c5218a3f1e3244ec938861680ff017c13f95eb08ca63c469d8f031e1247349668d3900fe276c4f486451e3202dc24285c513ca114c2f68b7324e20f3205bc03f04ae06ec041407f80be17fcaf591cd1a7234ecc78824f1de600fc04197750b162904543807f068a191405b45cd84fe173432e82dd04961994af48e408ccb0a1c1418e912dae3a1232ec015026e3a9c72a846519fa33fc13f87e1251257a4720828705063a44742835d2b9207dc2e2839d1cce114c4588e9b2af2533c2d6814b26724a6408e89348b9b005409b8ea71caa119413f82ab238e594209bc27f05160a1472090f91d0901e603c909f196a5d0c09b981284eb4d0c0f2422b83e617341158a61160a09d4bb8924e8b9b19742e693228c9f171414c911f1f4a07cc4b34625a59650fa305c5b70c56182a310d68126d505962e881b709ca1c2420688ef25060592301c4d128c517ce31690b88bcf097c5ea8bb3298e451c3918baf17621d045bb45dd88764bd22ebc6450aa1174e31a96ba8aa3171414e93c6848b19142e291231f4a0a646d085510dd61bdc372924f0092308c12245bda40a453433445b3813641fc86c45a3a27e318a2cec85b190916365359008848b448c0f985510056091416145838096483c7ce942c88f75c9c54883eb228e531c3a540db88f657e406d4565abf2098ca82455da93e1dfa2acc35d2225155629c8191299e1e843d3883523864754a0188748a9f00d414845079052215441c44f982be26c2148c2910ad2227404e44f5b232462447a44dfb0e24624c8c44a5899e1c54b4e44718a7e1e6222dc58b175510ce143941e884b16b4a8c4417822201da1ecc921241251ba104c30100960d74ac196d7052a15ec2b98b2b134a19a445098808063093401891710fae08221d8c49119950e762bc835f809246840328ae88617118c20b42498aaa480a119d0290b9610a4213801b222e377413b91a72eee138a118c289111502be1a880ae83e316fca8b8bb8832f19040094165a4b210da057c159307d02aea788672812302540f89359116502360ad88b280e309340034069a19e3c5202cc9171c7901461ce8ae6803b39bc36c8e62802b02ac857808d002a02bc0488051005e016412a80710f2e4a2400e98ed0cee4fec7cb814b02be059200ec0af01220144857808d002a01a4017805904aa01c43ca882300d6097c00e845b0866596c25290590a8e12742a493fd21bd0246057808d215e0164048801500d2007421d82e502364bd4b2293fd0f6606564b68a4c821f19142a58470815f023400e90af015e0144880810f1df243043ca88230491043e046801500d202bc03580ab22bd02be0348015011a007485791011c8e10ec17292f52c8a55d478e84a904163c92034c08d215e01a4028810f015e01649bb900e815f02bc087806900a2005404690af015621ec0a5815502be089c9bb8f9702cb1ff4802410f802a023400e90af021e05dc787410f815e01a4028808d003a42bc02c91011b1a3be2057c069011a42bc0578059021e403c126929b0f2a208cb2d904c821f014404690af021e4ddc80b410f80a2023400e90af0a8e4ddc80e965b135e2094c978f96815f0054046801d215e016405781651e1d02be02c806900a2023400e90af0066440478b8ef9049a4d1c3ca90871e3a61ac48d4069811a007488090af00d2391c02c80919d1619dc3d08823112a3aba034c059011a007485780ab012201a4087900f207e116c33b87a1210e02bc0c699011f5a60a4826410f80d2024402c8491006e043c5ae91da821f02348578f8b203901a60348091803a046c04690af0122411c2a3817b03ca41340c68c7e8123024402c808d215e043c9d19016821f) (ReplayFast.packedGroup 6 0x134440b881d104620d442090c7112610c46fd85230992132c27980090016016c02e83d50d6e19b419c966108fa1fec2a98648870f5f743d984910a622504254845709a2139420c841d00721b942ce80cb070e20da2cec4190b721ebcc80859d031a1b94292803928d621424a0c4d120d6538249fc15128220014a7049338ace433c31c90f2923b1a245194015802a3d6a407c015101d246e00a8cf492030054c1148f5802a54b2479c0151aad23c600a8d5891cb00546be48d9802a35e2465c0151af5231600a8d7e918300546b848b9802a3472459c0151d7522be00a8d749153005479a489f802a396244ec0151cb5226e00a8f6c912b0054796488d802a3d92445c0151e8121de00a8ec290d700546b74861802a35b242cc0151eb9211600a8f28907300547954837802a3ae2419c0151e6520be00a8e4a902700547974809802a3afa403c0151ead1ff600a8e548fe7005472847e3802a337a3efc0151e911f5e00a8f468fab005472747d1802a359a3e7c0151c991efe00a8f448f73005479d47b7802a3b223d9c0151c691ec600a8eca8f5f005468f47ad802a3cc23ccc0151ee11e3e00a8ec08f1300547634787802a3b123c2c0151ee91dee00a8f7c8ed700547a14763802a3dba3aec0151ea91d6e00a8f388eb3005479e4757802a3da23aac0151ecd1d0600a8e528e33005479f4717802a395a38ac0151ec51c1e00a8f6a8ddf00547b946ed802a3dda375c0151ef11b9600a8ebc8d9f00547a846cb802a3d3a35fc0151e6d1ae600a8f528d6b00547a546ad802a3dea34fc0151cb91a6600a8f608d1b00547a6468b802a3372340c0151abd19e600a8d828cdf00546bb4665802a358232ec0151b0d189e00a8d5a8c4300546b545cd802a358a2ddc0151a3116e600a8d1a8aab093c31982de87bb0bf493583dc860f11742aa4019860e0062044c041298219f42c380888b6716cc5568bf1098a2faa2d9c5b3155612fc5f645b3897212dc55744ed8dea5682274ca39148a12dc51d448f891e299c25f8988891f12e425b8994871705bc1c589a0890b135c0c88355263e48bc42844718e1210345bf41378c6604da21cd60f318e4a5c3454415a3e60504c09915a87c7522c3d391c308e10dc600f801701cd0da60109390855b023c11b809c84af0af42e58457095214c423384d1104620d46fd8523031a1c3c05f8627009e10e211bc457095214c426887a10f4e20d4b3090c71bf6148c2dc85bb25fe477427b83d5091e52e2107c28b0b6504ce42988272781030675585371d4902de2549879112501fe2378c58800f02dc003862f00fe04cc02f846531e203048e692cd118a00fc85281f3056a23541078d3b046d083e0608133055a00fc96681f311aa473415a805f08ca63c4462820f04ae591c8d493391a664a1a156d1cd259a231414a87e30d3e614212bc03f259a07cc46a91cd056a429402f846531e223141bc8237add208da107c03f00be07cc01591cd055618bc04d90d50f52092c4388083212615840684133802a17fc12b40c18c5e16dc06095eb0ba2083c099805f056a0a7c20882ad1401030600a85ff01820aac8e68257b10e162c6ef8f608267473410740c18c5e16dc060820f04ae04ccbd98ef284af15a412788330bb1083e00a8f4b28923b0a060c015310e18bc0608f4b049e0b6441b87de818300ec02f88bd0ba217fc96691cd02660ad41328569049e427c14f88d5005613b46f8926b090e5dd44f2858b06920d2c2734007816e18cc03f80c1000e383c78191cd208a0aac10790150822093c2b582d91402279415a82670fc209749de833d145a4a2451f8a232a960da43108f14841f030400391cd00be1194c788e0f1c1a17fcbba858b1406083cb799106800f03043198007053a095a14fc0410876427a12bca050bfe2c34c2840078b8a030400382571f49001e06096810c66001c8e682ab053e3bcc7ff954b0f521f9c16d83f107de406460f8fc8853f4734155824f05b21f843ef81bb8faa208cc1890a0826f093c2744007818218cc2e2968108ca114c09980071bb23c0c81241339b8e3c0c8044007a39a0aac232824f05b21f8494487d5000e590c8d48f09033641da003c24f259a4c4cc618007071a3c247ef815920ed001e8e685ff0ac24374003858b145e0dc44d640c1802a18cc7b680c11ec20e3462685611e96093c7188f6a818300542ff96811d8600dcaa587a510361fac7a5841f0ac204ca05bc633002a395423285ff018211dc05b858b00ce2162060c0c11c82005472a85ff161a162c8e8973d04be279a05bc0151caa030472080b71d4e036415581370f9e1f9c880962b23de39da09bc0151caa11940608e410172063429791012c5643f473b96cd1d2104c6132802a818302dc75385b70182512474240c1802a02dc7538e5508ca01fc06087a90f4221f4411860d28024b42060c6ed01363a6c00a814b19fe395410497f515fa478473b40b780fe030400a8e5502623a1405b8e41026e0a7c3d487e705b60aac0dd429f9cee171467e8cff2a9641dc74d97f518d24b0c1d341bb88ca17142298415017a036414e81ba826f00540988e851caa02dc720803508ca17142298415053a3a4409b82ab017a03640ddd31300421a6209bc0151caa33fc16d87e125124784c758e668263005467e8cff1caa43ec891839d1c82)))) (q (q (ReplayFast.packedGroup 6 0x17a658696668ba754dc13f954b2f361e94228881b12c217d22a8d9070f6505ae0448e790ba639f43e7846502d611dc3228e7f0e2214dc2a8416b811239e42e98e7d0f9e11942f487111cfe4a2c73b816b320e38e22f4c52f0aa3174c73e8e790f9e1194295c45d0952162c9e0882b105221f442a85230a56110c0c694810c1d02262f48e7b0ba639f473b8551011238e22f4c5d31cfa39ec73c87cf08ca17dc2f985e908ed17ce2e98e7d1cf211bc2a285f31cfd17de73c85d31cfa1f3c23294ef0a8a49e473f45e9961a3d64c2f45dd8e4e1b5c31b86a50d564f0a2e9c7cf0b7711942dcc8bf0b3b0af49d780bd0042019455f94f5035d164e00492e28aa3154473c45539502296c2378a908aa317fc27287cf08ca05ac73f8c990e2214cc2a68a8082d7154c73d87cf19d633a40b58e752782209494485d7073a39cccac8e7082d7154c73d86450f9e119423b852f09a200dc24894e102be154473940899cf2117487e81852c5605ac73b8e732d2a02222a9c5531cf1157636b91fc8aa713440478e12899b119464c44cb965e311c8f58c00895b37dc059d0c92cdd011612a935b01660112249d9150e7a42c2243d52111910ff61fb840f0ba5027e298846508c61e14243805b0a7a1bb4249809f0dde19141fe827f050e384437b817287fb121c02d83fd26b61c5a1fec48700b6177438a97a90fd605cc277868c813f11942318785090e016c145809f0e2e5f842c58715163610ec1c682e5008212f425d83fd0d122af42c38c66813f0a2c31785b7011e00bc04f449388ca14c429f8718813f027c8dd4487b20e0034377447d88de32321e2c1810a8e191c47b83c50806136c220855d03d111060c0915503da438cae69034816f115c05b44318b7e1d921f3c3e709e10f5641d88528733527c39283e701790b1656a89491b150a7e0038ea8847b164c60d422bac561d720ccd62b0eb5049e47090ce81a714e42a186ec815b20e4095871481131864049972a80f3024ca14405da2021afa022c057164d003631785b70ba217fc2c5800d25a22f9c41582ab0f1a017402280790112158490b88c1128a0a5c0f991c5214a165c58291e7045e0e0c1cc823d12ee08aa044c58b0b6e18bc0068be725a220ac3c6882522de16bc162909280f3162c31798870ace0b142d7405d8c5e162c00692d110561e343f885b717ce174402e88f50fbe16bc162988680bb18bc2c5800d25a220ac3c687f1104a45bc2ff805d0b5e1584ac3962b093a1f5cc8c86b480bb09546ef87d4801b162c31785d1009e000402b92d523a200343ef87d5008e57ac95495b1071a10ec0438085053e17a488b8349063a08ecc098079249d0036000800d049e15a43ee819880b7016c09387b707aa1e3c02681f300ba013c02b802b0f66121c1c682e508760224afc80d3257d017602d80ad0f12049c3db858b0c5e11642db805d10ee4b445f38825055645bc4759919106e5afc40443d5824e1edc056878900ba21dc1b1c92325aa5b7c40b412786c61e3c0568789024e18e4172843b08621e1c3219074824f017443b83d50f0e13442978127116602b43c4805b0f6651ecb2d8191104a20dc8de95b3124a2022218c12707aa01742a643d5815a0d8c3c783d529fe118c3c4805d10ee1ec436b81271166150462e43d580b60d8c3c781271166017443b853f07aa190c3d8931125810f56231847686c7049c459805d10ee02b43c4805b0a7e248c248881d218e61c4af68809124a20da093c463015a1e2431c886700ba21dc05687890f620f543c785671246124440f881d10e2431c093836287ab1ec4352805d10ee14f405687890dae110402d43d1a65a0f42128cbd724fa0f54237825119610f566558cc50d825572128c685265908864248922815b09443db846300b616e43d782210c8207cc14c8fa5117e3684936902d0159088612887b70c82118c02d85b90f5e0f5414c8fa5117e604436090b124da40b41d086fd044215c4ae38bc7090203ba1eac5bf0c8252ac10e85f4870f09443db805d0bee016a128c5ff044e016a02ec4e500ba0e1c12887b300ae118c94f94bf08ee1ec445987870a5e1a94088845709990e1e12887b300b6190c12a838721ce0acc9888787087a4d4a1c3c6430f621a9452b86430f621a94afd85370f0d094602d803f0f0e12a412886410c861e243d885370d4a42f41c3843b08de1e3c6468567095a29e4650438798ae03fcbed88c6856712b4259865106261ac2128c7870952118c02d929f297e1ec485e88b30d4a18f41fb8c95188a31c425941b98c82525a054c54522ed016e0dc87b70f0e12a402d878f0dca093c05482e50876467c02096451706530434b8c5718a61a942cf87b10c863152054c6e50f0e1ecc054965a83731e1c254805b0f1e1b942ff82b30b162c6c29884d10f6657f412894510e3e1e2408887b10c8a22cc2a5825f0c662eb202dc38708c6016c20c86e5037215ac32085bf10ce1ec457884930d4a18f465c43878f6e1fac37243398c66528202dc8b300b621dc15987b708c606e42df864102fe20dc3c3812b122e20220dcc6e50f120a14862943b102e003441188930f0d016e02d878680bb0acc3db400f801e5ce2018c03110d9016e248853109a216ec45c84a91282002420e8387000222cc449931f105206e442084ca801312a422b84910a62) (q (ReplayFast.packedGroup 6 0x398a129c82f31ce45dc736853f161a116a0d9c05121e238da0c7d9071c6e4d540288e6f320e38dc10b8e610506093c5bc907680a3007473580271cce085c41786450a8a1bd42e9819726aa398412f9077049e1ea43d0878d104605a473686330b164ea4c348bac803b007410b828b01361ea43ed87e710e218e4417818f1cc2097c2a7824f1b961b0c73681ef1cc6190c92680512721063e00e82170516026c3d488710ba2009c7338095105e02bc73693572f0e15849098196815f119432182bd2da6422200ec2170516026c3d4880d0fce20bc7378db928da0aac125824f1cc2007473696d3245602bc731401d842e0a2c04d87a910e2083c9ab9787003a15848c98196804f009c1298e6a804f085c417802704fe0a1c1418e631cc24d9c19885d7224607cc73681971cde0aac31994cf07ee1ea43f3867105b9009e41784651bee1ea43f380271cda063c73081b30561063e127813728da398c2eb8e6e804f37dc3d487e709ca085c04a882f036e190446484cf0562398412f824f055e51b42b08e6f090e063c1b786f7004e2052158d407185a45cc0cb42af8c8220bc127946d20fa39bc0f78585102a41e49c84253905e11940db82530b7239b2129c28b0c7237dc3d487e704a61e84411887d10e2501c0cb853f042e338467285b7041e28349ab83f50daa39842b0856317ae1234ac784d30c1a4ea432482b1055e252a1c3ce6327ea05ca11ec15127e905a64648465013e167207ec70f016d027e07e8c1f013e1904464823d30720fe4331409f813e03f460f846502d23ac475786310b161a94198825f1d0e093c2d8885d10464b4402780bb2eea4ff45de4169813e03f468191e081fb1c5c04fc387092a03f42248463113a027c3fe854702d23734a4993ad228e5914254981b0d3d027e24a80fd0952027c231889d089211541c392e9031a141c9e040fd892a1f8c345838730fa114426784dd285a1ff41d386410bea1b4c07e85310b06591424684a909e6322c64388470b4a2a521d3c495070e61f444e855109ba1ff422887e30d164b0c2c1848d2766057c1d387f2892b1194c3e8c1f08ca0e1c0cf926106060fe403385950e7a125422897f70f11125621a829f08ca307c2af8c6109490fe632088c9085e52542558c74870f129c24a858f092a129c2328c1f070e1cf414f8add094a157cc73852f07f23adc9d993c1091a20943c1928932b23a321fcc4d1129e285c4218847106a20ec36d8e8b07f21e0a36dc45d0e2212a4291455f961a18a42328f590a62157c3b28eb68abf14c436d894f1096215c1f89896894b10dc2528e96892b129c2328c1f3072190464c84950a93345c68985370e811256253846530721904586807d0a8e12542a4845109b61364a1592230036157c9b1953e8a93119424dcbef0a21125624d8495123a389c46144a7894e1ff42a383870fe6152434f83f10a6e1a9431e8729113a1c443a988a30f0f208c9e047298c822bc465544a78aa20e1c3f9882f236a0a1c26b84a7113a19042df86858a62563404d848d0f42115c254920f106a148c3878c0c894f15441c387f306621f5450b869f0c8a152c12f8633049e129a2c7c68511911296298852a870f12942c7860f053e0e1c232987c8c1f151c8694387894a20bcc838387113a2b7430787d50f0612349d9460f8a62641c1c3828320ee1e9c863829d0bae05e49fe969f041a1a7c57d872915ed163e2528787113a163c322869f0e22112464c9907070e1a9429b860f000e151cc7095751965183e34f86a515ba05e49fe8b348b1f1e1c3f18451094a183c2728663113a18cc351858f20f51e1e2288449094a307c3c398390cc63d64bfb858f0f131e2475b863d12dd1e26319907a8f0f12942248c1f19323d642528b0d00fa307c3c385370a62345c75b987f000d1e1e3b28eb70d4a12a43c3938104be111c5c1478788de32348aa90e7189622642238d8a8ecb162c2548c8908de4efa3a0c7110c52154a39ed9071c8e307cc838e490a6e14ae388852a894b19043a084a50e7a15423a0c5bf08c64e32252c4630c8216fca8b84a50c1e1cf6c1c86858cc608f2307c68b0ffa1c0447444a589ca2b74331823d094a161434f44a596161f5401a86410a660a74252423d8c82307c15f823c832f1d043078ea10e7a23b40b8c73d2c561cf40cb860f1d421d0467d8cf902e205acc1c85f38582310415f8527880205e48b586e50a9607b20b8ce9f1c7e3a740b88e6529ee1e8441a835482e31cf40cb8e9d0c1e3a843a0881502e25b4c489835b0e1e38fc7418e9b110e13440c6819f02d614d433b87a1106a12a429341978c1e3a843a091b90c1e3a8432181971d361d0415f864119f633e42f9816b05821b9462041978c1e3a843a0868508de190c751846519f633e40cb816b05823104278873d080211042e0473d8e82183c8dc8ea0832f183c75087410d0a0afc23786431d46065c74e846519f633e429d873d1c7e4744342846f0c1e3a843208e8304be10445d4473d87ee06dc1458a3d13fe10346388b9707560ca4278834701bd1b96200846502f245ac17e81ed01d60dc456480bb2aba5d122f9c60f1d42190c75185f3032d1ade23291f88d0b1d042328f5926a23a722f9d2510be519b63888b808c6f1c442a9460f887a17fc3a084650bd211d22fbc545078a639a2f9d62b1c7d) (ReplayFast.packedGroup 6 0x9dc13f809b0f521e9c3f391c328da093c0bf801d2f3a11c614c8e8684ef05ac232846d0e2e14ec1bf41379d6e04dc0288e4904fe027c0cb8cb704ed116eb1e809c826f0144724816b053a10dc09b827686ff28f48f589a8858f18f43198eb6856f0a7447742b1988a47ac59641cd821e014415b869f1c9203cc158816b013e42acc739839032e5a9c297829f060613440e642b1821e0adc75b863305620a744778a42856f043c15b816b07ee0b1c44e8eaf08ca14e431e8c9906fe116a163c2b702d60fdc0878635058e119464c837f0a86116e90f8c3c86ff43bc20683ab0e910b1e1d2847a856f09fc087809f0dc6227431a809f032e154438b8caf0a6e151c14f84d1304207343f687f2856306dc14e840c84f354640cb427785323a320c7c6c12185043e087818e839b00dc56e94e2821f027c320810f15e21b8c0e6869e821f027c231843d021d064e2a286f50ba5063e0c7816982d2064a0c7c16b08c616fc38b908d207a14e413b854d0d3e05fc31e818e84ef14e4345855108c619042df951725161ff4a0381970952502c0d98bb92162483c13f84aa842f1194229418f8e2e06b47ee93cc80a3641c880805102d643c4b159245003a09dc29f84d5031e47447448e8109ea3a2a0c7c043014a01448e887cd0fa90146878805082e30d8415b405180a21ff4a8e829e80a344040288197007205ac9229459003901460b88217220205acc8381fd008e58ac9228051237204ec29f8eb304be165412786330b162eec2378baa80a3085c02890aa82e358ac13c8171031e065c8dc91591d2d063e0b88279050a44040b581fd008e442c0a591b902763a5c31c818f04be495c2ca853f08b5063e74b818f08de097c92b85951d31063e78390ed091a1584849943102e505c613c8285220205acc8383ef02ba1b7c8dc863902e21c2432384ca82e309e4c8382b102e207f48dc863922161b7c2328285220205ac29f818f04be2e2c5d8844709ea491426a801c831f14fc36f83ef031e11bc12f8b8b188e2f0c163837f0eee111c5668cc5098a137a0c7c6df02ba063a158c285220216440b54279850a44040b5962b0fe61b7c13c8591032d09e6880816b0fe60fbc1588463320e07f48858b8b04be18e412784710c862f0a13bc7fd23720a7a05fc4cf08a209dc13c802106a25c7405f44ab891a37fa253c641102a0af42c2843f24e11296b90946e892b15845424459a1ce42f4c7f87df049e2eaa22ac155262910be01b802f02e10fe65f785ea86d70d0c1c1836a87eb2df48b4870a874f19ec38143a58d3e1c5c388889c86df15a42b59052857714c4a7142418b8a433445b835d043725c408540f38dda3894079906504363ac48e68f030556413c15e906708b2162c43c8c10843703cc832821b2cc63c7a10dc0f320ca4404878962b1fea059482d40f38dda11947128e23057603cc758803d00be4b348e68f031eb263c4b91904f00561a9c120941721ce1becb408f1f2746139c80f858b043622d4858906681e703ccc838f1e81e70aec7fa86ed08ca00bcacf87f520b61e5c48c928901e63ef215dc3a520b6440478f86ed074e639c29783f51d620dbc7588f1f05764d6c217937087eb1bb4a6e96431f7a31ec82743a7a2021bb42328e251c46190483382bb1d62046c02f92cd2c8663c40d1904f220e1fac80f43a5a2021bb47128e233072151c32082bb1d624ae496691cd2d26068c1a1926a87271b4c663436f86de13942a68ff50a7e567c78f962b124d0dbe8808f1f0b8a598c83242bb8576419a198c5ff06620ccc8d585610c9e1ae2198c81710464f0437642bba5d63c7a158c217001a2272157d6d31c7508f6314823d032e1c5c26b82af0f66003444e846308e614bc2b390f10ffa3e14b1587f2855f05346d2828b0d3e190ca0c889c847b1c5c3f1807d047a1ecc874910b1e0e43b4006827f0296158444e84630c86286434f82bb0ff908f626b828b22fe012c3fe8c4f0851009e2e88645004e065c9c0825f047a53bc3ea824f01a6278a11ec051004e065c32281b722fe1532028c01d113e53bc02886430a8a0a7c11e8eac80a33ad41fb86a5146e43bc52b4027803a009c32282af29de227a013c051003a06dc013889f00b61a7c0a683f713464e8c4968a3707263e943ea402780a200740db84650562391475a8027029a0fdc9e889a3125a28dc2b083a507522e5c207834304510ac68468b0d0562599c75b42b1a11a2c3423281b707ee28dc5cb840f068e0d0ca77908d08ca52b42f085ed08a61d8459242af8a5e15143228643053e3ab426a8491127d085ec83889e80a3641c8e880278832097c20895251d1215ac5c2401d804e38dc15785d10562009c71b81b7105e42ac00e8e6700a2190c73786d707ee58ac384840d1861014641785e91cd9009e0db8217004e065c43a83311cce12349e885610562159c028856b1cd639bc730854307ee18f45a38581081a487a198c0270922065a158c0270879063e47d844317f9009e0138e6b105e11947348f590952063c733801da1e2007471b418f836639bc2a183f7004e39ac0db84e524a2153471b8c3521d247ac8854027b20e063c71b80271ccd094e315907a836706cc02891d11c6d06ce0d98e67004e094c71b82afb20e39aa129ce610ad206cc73380270c72093c12f8e3704a614bcb4a8f852c56))) (q (q (ReplayFast.packedGroup 6 0x1194087810b0bf6027c29a80da8217009c14c94e9017e0e740cb8fa506a200140b585c5042e043c2b88577252a574c14f801d18d253c48b0968c813f009c14c85c5017e119408785fb013e036e14f8701219902fe08780b3004e00140b587e322463e941ef824505861a7c1d2831107ee07fc52440b3804e4d047d240598b86085a013c059000a05ac3ea81691d1611943198e87004e175c64c8e8d0e2214ec2a9402780b200140b587d502d23a2c31980511c76097c740815907de0a1c0598027321502ce232864508ee290c4f4877701b5027e002816b042e17ec2678392800b043c00280590faa1f8c04f82450d3d027e002889d01661fcc38b80590faa154439387110532448c7d2820d07be0b0c14383f112062f7a002c16904ee02fc04f819709ca02cc02c80512d2a042c7218e3b1c6e46b4b3f82bb108600148419369025d042eb4a84e5183e027c0cb80b315fa042c7588e6909224a72085c037057502fe232809f032e01440cf830302c64a3c06398e5017a08d400b806507be234c3488cdb199a164c68140b380b2014405f8e430e2e3a1c6808d03013e02cc23282a301e6065c8e78ea50602124429e89bb1cd2067c181814526c20a9ca6140bf816602fc380860f08a2136426d810f0e3a04dcc6582a302165a742a495c6826f02fc2a3860f089211440c080590faa33cc677829d03ee22c499c916b325102fe04f819700b202fc7428cf119da01442c98e3a817f043c05f8bdb026e17b42f1807d08ca3184230865906bd04de04f86e2817f0a8cae28da10c822f6c23285e1042e01f415195c922460d740fb88b109c6196499c840105f605e4ba240b380b2307c27787d480b3016432280b303fa043c12f80bf1d2e495c31989e8817f175c02cc051017e392402c8e411c8614cc02d81691c8e1c442328c990c6207f412f8bd50bce2f142378b8e817f02cc0fe81370bfe02fc3f983a504be0a0c127829d041a2d6a013c02702d502fe02c8137000e02fc83b87a7218e07f412f84650b8a114c26781b302de073423b96af0bf106ce14180b31ad205ca0b7c059026e001c05f90770f420a0c23285ff1932023c586816f02d606cc013c2b7004d06ce5018a0b0c0a50320b7c059000e02fc83b87a7218e027cb3f8196826f00d402c81fd0506043c44e829f1d6e111c05f809d0f521e943f3881b026e51b40b54137813e065c2b58332817f056c238816a80b302cc0fe8051026e05ac0b7816900b2391c74b8447006a0a0c2eb8eb728da1f84944809d2a96475c1cd819680b302cc02880bf0c8a01640b780bf0c8a119409b816b016617140bf91d7122e0e1a05fc16f02d2119409b816b058e06cc0f882810b8a0a0c01a817f08a6475c00e809d0f521e843f39083049e4cec05f428182d6179415b802702fe475a0f8c0b300a238f414e8051016638f40b7816908ca04dc2e2816b00a239241fb81fd17aa097c0bf84531932390c00e87110a7606442f38b81167622c427e840f15960cecaaf41b382de05a416381cd0166245c0fe825f00a238f4141925716a905be05987f30aa207f412f8d72826f07f40b7810f04be04dc2a88283049e175c14e820d074a2d6a09bc1fd02de183c224825f021e151cc70848d09b61c0404f819700a2307c1cc82c72aea04dc7238e4317aa3924509871117961cfc56a413783fa04da0b7c0b303fa01443f98e3d026f05a412f813706fd02ce140828d036605bc32282df10ce05ac0ac8cb7032e1c5c1eb815908c616fc34581f102fe17d43fe86d30166656216fc1b305020a3401a871705be05ac0ac8717269e227216fc16f05020a3404f81970ad60ec414f854b0dea2d84a9f416f83660b7c231889d02de05ac04f87eb032d05be16f8463050206cc34f8717142e0a7c1d2844906ce06dc0ac83f3095a2b849ff816f06264d042058b06895b1c5c1ebd3f500390b7e08781b30d3e0a0414681fd04be093c16f816b0e2e0e9450b829f02f6246464c91b515d90b7e34f83f1036e056401389d283670a042658197013e05ac0ac816908ca0a3401a81fd07de02743d487a70fce470c1eb8d0f1a263abc223946d05be3adc31485c5013e06cc0b543d7850200d42658197013e05ac1468159013a1ea43f383ef0aa906ce0d9829f0a8a4d3448e84ec8367056429a84ad2daa1b4c6ae81b28503014402d816900a2132c0cb809f02d60d9c0fe828107de390c0288e470c662f5412f809f08ca162c1eb86451c923264206866c87af2d545bd8bbb2bf21654a9e8311063a0f5a0ddc6330ad6162c2d7885f03762172265c4cb00a2043c3f58e46899707f4087825f099605ac0ac8882899704dc8d5837f10420a7c3d5995889575a9c8554471813e065c087814b15ba057c0cf87bd0fd63a5a1bfcc1f058e119464c828303fa027c0cb98390a8e0dfc7578eb7088e14dc5a8437f850600dc047824f0ad646ac5a98b5b10c6206c2f086050c0e20c422941378506027c0cb810f026e0dfc13bc277053d0dfe56e8cb684ef027cc96413788ca067c05e826718e9009e08781cd0bca04dc0b58277113a3abc232853b08a60dfc237802709ba153213bc10f026e014413b8e430e22016c2328c99149247ac4da4277839a043c09b816b04ee09fc16384ab053e15046fb87a90fce51b412784710e2232642a944ab839a043c2f2813702d6) (ReplayFast.packedGroup 6 0x5ac26e800500a239144ae839b050e0fbc0ac838a819b01440eb828b002a014466d8af50f2203340f340798882437a011c0151d5e424c2b08bd70a9e3a1a00ac023091a01e40cb9523000a3ab400a8eb3004601e40cb848d23b61e1c40b4023800a0514044805100b6008c3fc86b6828b014400a8e471c86117401180051c8a16dc02d846519ae336c29c84a92e12127c24b82cb1c6d01e624e8023802a1234028829f0046390c72384d100f205ac29a8145107a210c99984a91252616a0a2c02300a2005472387871c8502fe001973880f3014400a80231c8e390c14f84d1000a391431785b7091a14c450d805100b6391c72180051c8a02cc71b80931c25008e00a829f000a023c03c802302b62b740af808901661c5c26893c1104a5cc444f40b398ea47841ad8cf6804701e405980230c5e0a2c00a829f0b6e05ac2468dff231a05cc61684cf03865a52011c16b0046065c246800500a207c487a828301923a22059c079002a0a7c246800501664ecc75640b3851601e400a829f091a02cc04e87a7218e4bfc145809d0f5221f431787a1296a023c0b982910c1a1fdc74382ab2d7e5a52059c079002a0a7c047800101661c5c68191e12d2a51fa059c5b7091a1174a144079802a0a7c24680051d663abc1458dff011201e497f8843109a208c3d590688047005414f848d000a01440118eb31d5e391c01b828b1bfe022403c8cc1013901e644e8d1300a2391c14f91e115b9008e00a829f000a01440118e45113e342c0ae800500463ab400a829f00a2391401b848d1199008e05f85b7091a008c00a829f000a01440598e431c76134422e933d1c7a0514044805b002a0a7c0288e4319b612348f080791c6d05160288e4308ba14d45fd8144816702fc317848d0046005414f8037051602cca5a98531d0e5c440b940bf802a0a7c0028051017e390c38b8d0302bb056c56e91e1011102fe22e8015053e134402880bf00b6023c14580c18ace378205fc015053e16dc246802300a202fc71d80c102d605740a88e3d028b472471b40c180a2335466d8cd9002a0a7c8f08e37012604da05fc4650296005414f8419000a056c56e808918ea0c0c0cf98e500ce019405e823507be600c19440b389a211742db808f006e4b94b9c84450f56205c04e85d50841005605f849d002a05ac0d980bf0166118c0ff848d03e218e40608dff028a059c3d488710bb216d42ce821682cf12340d981ff002a05ac05980bf03e218e40608dff19fe33f404c809b0cee00b463497f51d0a5ae4508857302cd051600a816b0a7233fc67e81b303fe12340f880bf0ac215a4742804d08ae12a4a05801d028a026cbfa96b91422059ea1981f5045905163d087a5104620ec40140c182d607fc0f88d011a063a9429f8c2d2232110c26796952f82512410b8e870b8e2842059c1b303fe123413c801502d6118c24681b303fe1c5c6ff87fd0d161f8c0b380b2817f06cc0ff848d04f10056433801505820afc23381b303fe123400280bf032e64b4c0198fb1882149c58e814b15fa067c11a40bf802a02fc24e8d151a2e0b0423384f1057e128424c920108a60af48f08881253102fe0028361002a0b0423384f1102a02fc29e849d018102fe35280152c8a55d42338005093a02fca7782e11d5a3a9436b8144817f1a942378423191a328425480051d5a3a942b486d704a23a1a00ac1b303fe123438b8463002a1ff451a94bf0a8e1a7c31495750a6e1a945fc80bf0d3e001444f909102e21b643ea82950fe5005623181b3000a227c38b81ff091a1344433869f0c76080450e884710360052106c593032d00562b08005113e1a7c36b87170a621394aba801512461a94128819683ff001413f828b113e46c41418e8883e300147568dff1d4d07360028ead1b4a3ad209fc3e1027e06ba0d9c051036639243218e43000a391431c964512a506ce02880051c8a06cc7208e4300b612345848257108506ce05f8051091a06cc72081cd0c8607c209bc009026e4b820f8c0511c8614c42688cd519b2016c40a870f00124b8400080b6839b01440028e451c92159c0288e43000a391450e8af500a2390c0028e4500b64bc415741b380a2016c0d985450c86639a0d9c051000a016c2468e4902e238ecb6991b882df26a451e83ad14fd05a60ad9314828b012c23783d1094210a209bc001089d009e0028eb10dae14f4352812f08de009a097cca711323292087c009124501fe03f981a8217094c2168eb6817f12740cb40b3905e1c5c028805b02d6475c9fa409f82d6014402d808f003a3f7426b8b94804f177465f867b1979001600280bf08ca043c01380510b8a0a647d2821703ee53a4366810b292a4cfc04f85d7244e304cc0881390d3626941bc8ae4813f042c05f802722460ae408780b3000a05ac04f83151a2e344c1fe8d028217009c891810f016600140b58645013e0c5468b8d131a0607fc1fb80db8e22292204fc0bf08ca009c7d286cd053253a42e28217021e027c06d829f0436433206dc0511c8600140b58e490a760fdc0878e470e2211740138fa506a202fc2e2821701661f0471b95c9027238f4206815d160d027e013829929d202fc1ce8197000a171410b810f01b603cc085809f0ae215dcae9929518d221ec14f410b800a150c0b540db804e0a64a7480bf073a065c2e2800502d6)) (q (ReplayFast.packedGroup 6 0x119406d4027857a014400e801b1c82390c2688465275e02f4010818d033e4e442988dfb1c6e0d44b8f8850803700740608027032e033414580b31d0a15b41c7801d01660a7c15e85cb00f200540a5810b18d20d6c00d410b803a02cc14f8cff19fa009c03c80050be502ce03c80050216056c56e80b32ea20222085c0c1019a0a2c0138197000a10bc04e87a7218e042cb3f8e8682170304013865b032d006e0639391110e604c00d9899035210e206dc2bd275e167405e802100ca070cb5940cd80f2560c2b096d30166009c9e88196804f03040478079003a0144066829f004e02cc06d8eaf1a22343411b90771d16032606481790411036e31785b705160aac04780150a9e036c5eb856126ad036e74384570b16180a059c01d053e01e41b3800502b602cc56e4027802a483c00e80cd053e030423280150ac2036c10b85b50b9e036405e83992bf2007c00b804f031a10a4a0a848b022a009c085862905161764434811d11c63aba08ec08f2cc1042e23b852f0a9605ac0ad828b1bee5b6c3d386d3238623fa013c29f000a191c0858eaf0b1618bc01341158d3619f4358830d2409036e00e8079000a1144aeb8ddd222e138c1ad89f504f903362328015057a40a49d782bf0b3a005c0108867244644c490140c1800a00747538ead1a12341410680051d5a030475981ff003a3a9c03c96d31d1200d415e85cb1a16341c00a9029241e095c3d08ddd222e02742718bc902960d6c20a40c1800a00747538ead00f200540608197241e15843198e3104965b5ca9240c1800a3ab426880c10fb205aa060c0051a16478456e8037000a3ab4049c4d1057501e600e800500f2001c060819701260454066888502be001475688e72781033608a808f002a0334be0817308ba483c2b08de0817f1b7c2db94b50bb602fc43440cd822a001c00a920f0ac218aca5a800111c5024e003800500a2024a060c01d00f2001c00280510182024e7228cdb1c8638f42db84d108ba2bd4317972b2316024c04491e11c6d030600e8079000e00140478115006e0304066809d02b62b740af80b381660222066c7a90f4221c4b9c991902e5030601b8115003a01e400380051d5a22140af845a80f3001403c91b91d6501e600e91b9053e3a5c0288e4702be0a2475784d11a1a34441568531000240e2011c2bd237e119415f80bd033e41e44408364803b0014011819700f2033400e84350182045406d8e971d6646d484c4115800a43d206dc023032e01e4066801d086a030400280db110a46d41c78561196e3a2400e86b7002a2ed206dc4352fc2030600280511c8a390c7238e3715ea117404984d701810076066807900461194002805102d604542978545099a23bc206811d003a39147238e491c7a2bd431787110ea100762a2811d032e001421780db1d2e3acc75b8da50c764d2c00e85b502fd036e47780050276036c75a413b8c5e487a08ec00500a2390c75681731d5e03cc21785b70c5e4d2a08ac0cd00f2008c00a800500a2045410b85130a22052c369811d1c863ab41078eae823b005428886d30a2605ac08e9925003904760a585b502d6001404984d7023a10bc87a809d0f421e9cbb191c30275047600280511c8a391c57a975e822b05ac06680790046014426784dd003a045408e812b1c7904760b580cd00f2008c0cb8005085e053487a809d0f4e470c08e813bb2123a5a08ec16b029a0c1a08ac093000a01447218ead1d5e10bc0a690f50e0903368dc807988ca00540c3887f005a01e42a398392ee6523c289807d019a1a8434e960f1a26340cc0e8d16819b136437f9533129a557c08e8115028901e600a802d2c0a008c0cb805102d6007403c80cd1c86392429d813a828b49ac0a2839f0b7904ee0288e4308ae065c25483552e1221442db88191c8e431415740cd8046065c00a802d02d6581400e8079029a613c9e892b50ac2560c7434079800a01440e68e44805b1514aa1402388ca00540028051005a008c7228d071a163ab4735804b095201e44b9818704be0334a92943702d6053456f4079800a3ab42548d0b1a0e0144722846521ea22140a9812b0112151c0bd88a71eb20aa45794023805a01e4145813b02ba05ac00e814d070e46e4a7b87a723861ea4438814d3212008a0aec015241e158409d802d00f20a2c0478465000a151cc1c817b221e54fc8dc862900fa21fc26786d325421a0c86b85df0ede047408a886903d20d940a287f71a25051626c953324d648f209dc015000a483c0c382090276151cc1c9773019a195c386413b805a01e40b5801d029a061c104825f002a012c8bf920f027644c40a2854508de2c845724145830e119423b91870a26167447b40cda41e11942a39839206a5dcc88783c50dfe1c3415e9533049101e60168465002a00140288cdb19ae390c71b804b22fe12a431c80cd12e6061c71d8bd504be50dc2428ba3011211bc03c40cd80a200540168e371c86335c66d8465000a38f409580890a8e60e4a9f88a71eb246e412f86470ece2f5486f402d88ca0054028843509ba481c0a28639019a0e6c0168cdb19ae483c06387d32d82063ca0a848a805b10d40b5846502fe16d426e8015000a01440ae88730f56568c04d802d029605646c79223286e145c67b9385031d05762ec85db0ac21b4c5eb84271a420aa42378a04828b) (ReplayFast.packedGroup 6 0x2cc38c85310e3213442d682e509421234272958d011b24040fd808c8167046c2a5808b261259146018ab8816302c4081940702b6061444687df016600d483b87a910e223d40f387150c4221ac0ad82ac830b040c0db82e5071a123425081ff030a07c44428c2d03f607a20c2c561091a14fc0ad828b185a133c81481848207501c058810308760b941c6848d093215840ff820d051637dc61687a9088621c46f5420d919623142ac888483ff1584246853f02b60a1c1c48dff0ddd040e446828b1bee1ea43d38871218e040c3ae95b30e29040e43088c12b06040c2b081e70ea907c614186ca83d313543d641e78516424a006d9070ec6003444d41d7915e19bc33441cd8cde643433241b38e6e451c391874a80a30144955876a8353118c14b8913167106260c492a900061ed485486be832f599402d415d8c4e1a040ae87b8830b026cac687a909a221c437790930f09060e3bd87eb0d7102b63dc80ad0eb905c62788cc882d705ac03185ad063a0c6419283232a9659949d187a511161afc40d96e9092a0cca031c54700c60c74191817b023648640f282391a8606d20b5c16b0832018c6a181710472124490c813a830305d443d416b82d605c40bac155102623cc478859282e3018c18e8319064a0c8c3ac811b220e4e8c35a416b80c60c7418c832506464f4443d856b0eb21ad408d910682cf05340ac884482bb164c38c4145912a613c38340cf807a08fc12180630106051402d80cf255105160a282e500c608fc90c87b90486350c41c814d27ea1c520a2c23f0486018c01e80e1010504ee21287b8823b001c3b1410ba1de55d41598899298e63fcaf78c3302161d1c39d8cc2821730cc653872f1951001607d990700b619e400286a502161e142548537023a1dac2a3813b217a0acc86d86cf0ad6321a09dcc5b191a11acb2286a309350476c83805b0f0a14dc00294e5274620cc3678919217a11ac2368c06821703ec31e86a50f0a12a429b810b0ed6151c64582b31955042e3c285370c7a641c02d8005036e53949d188330d9e3ecc92a93ff18921034aba850927d903eec83805b06621dea06dc4490a22108ca6d40cda1e2226a064c02f2c6e4c643fa40c182b60f8a059c2830fbd02c6acf800280f301e402d809f80064bac02840898d9a48f203cc079221601e4028800d320e000c4469101111651bc1ec8821110a1e7cb12921b049a1b2a03cd101320e0144006800303062214304888a80a3001402d990700064404b15876b02221bac42c83ef04aa4a3490a8230802b001402d80152c56216200ac003000a016c00a8755030a641c37590a9238a1b3a00ad1010ed62b1c419812b0f0900163c29657000701e404485450006014402d8005113e0a2c0478717002a027c0bd8867113a16dc317845d2935027e03c80890a8a0054c92802d00061c5c0b58fdd035a14e440840898006001444f863900061ff438b805100b6001444f828b01122b7404f8197085e116a04fc0510006016c56e871709a201e4002889f0516023c00a920f0ac2115c6f0889d0b96190c342408980061ff403c805100b6001444f828b0e2e02243f986df017e2274321809f032e40a435184e109520fd464b409f80a2000c02d815f0e2e001444f803701610226001835b00f200548e480c702da1f540a08089032e012ca0a96c301de626412f80fb2c02048c127854b21bd0226001805100b600146e4889e80f3000c028805b000a227c14587170d3e18ec03c87f30166065c04487fd0dae14ccb51882f23922dbc3ea4089800a0144001805b016610bc0cb80790fe6227c34f863b05161c5c00a809f122620bc6d280890a8e2d34bb9409f800601e43f98005113e1a7c31d805100b60a2c0478717002a22742db845d013e061ca4d409f80061c5c44e845d000a227c2db83a50166014402d842f00f21fcc34f863b051600542978547013e62443c840b3800601e43f98005113e1a7c31d8015016622741d280c101921ff42a3816b08f611bc11e842912b220ba064c0030e2e1174002889f00a2016c145808f0191030600187170166227422e869f00a2016c002889f0516023c06087fd019313442ae40c18182000c38b80b3113a1174002889f0b6e0e9403c87f30d3e18ec028805b0516023c00a949b02ea060404f40c180061c5c29b869e8167000c34f87170a6e02cc001869f20521c5c35193fd30d902ce2e58015009602cc23784288167118c173920e80f3000c002889f0d3e01e42db889d0db218ec028805b05161c5c0598197085e60842b387fd0bbe244c43991b50f562722059c0030d3e01e40018005113e16dc44e902908c616d434f8717002a012c90793fd0d4610a417384a90a6e1a9423e4079800a000c44f86d907e218ec028805b05161c5c2ed886f109e14dcc4b4027b1e222ec06c401d818e02e405e928f002e019417683df31322a2200dc1790a9626a2008c19f2135000e028801b000a391400e8e411c86335466c8003021e065a001c051003600147228639003a390472180150a620044001825f17aa391c15e823320521a8c2548ba308de2e7a008c0110296082403c401180a2001400d8e45003a39047218079004e391c00180110192065a008c2212cfd000e02880051c8a38ec1428e4308ba13445ea856921263784436801100065192013c02700f2))))) (q (q (q (ReplayFast.packedGroup 6 0x11bca1e8c66815b0034320809f0c8a1164652409f819e1652029c00d0c82641c02d80530876027a029c00d0c8a4ff40258641270210acafc85ef001a1914320990700b6014c3bd86cf0d4a0a0c5f44053801a1914c83805b0b162f9463386a505061ae2028c5ff00630034c83805b00f21a649d182270d690036028803100a6474c001800d2cae1bba029c00d00a200c48e98102806300c438384a900a2014c00182e52c8a04741c6843b113618e462a864321b6082c3cc40a18516236a029c0310e0e00346f1889a801b016c880803100a61d6400680510d2a1c1c00181111bc901863b5883306aa1e1202ed6c10c31014e878805a80a300c4029806100a2226c3ac9101032d0146030805300a200f4878805b02d600dc02e854702f6046ca1b92b901161b4cb1c8ac3091a107440f88170fb6208c05688c50dde028444986cb03e2637a056c0370c720a2c48840a18a8e4ae40bd811b03ca0f6c3ba803d10b645d40da8c83255e031410896888117151c95c817b023607941ed8775007a54fc6e697cf22ea06d42248c83064e031408288dd2efa4ef202ec88b21e2065a028c06100a600c4001808b1116433c41087ab2376016c0508051031206a4854805c8117000c2a3817b015a1bbc058808b0d5902c60bd910100b64df43658049118a232c2a380b12a9654643d2848d22e254fc289802d324a4a343789295110a1eb426184b903ea054c4638b16816309fc0de90f4815b440402d8003011f433c41087ab2375022e10181f880c3014c0188699111a1ee438a8061000644040d0805a80c3440402d808f02f6151c01e8063095250dc145806110ce1d5c101939480c3115c31c88c110c21d542ca85b71c2641ec9df949b099e11ac92940538116016c03096650c72014c00181b7015a02c40188699007a1c5429c84a9016610445288a8308de29da059c187036e0c047d98df9107205344d340b180621a640c3803d11ea0c0438a8fb31bf212a408c81ad138502b6018808b00b60184b328699051606dc3ae815907de0e2c056408b80a6000c01892a921e249140a5889527ea1c1a030c053000600f4018889b111a43c4018889b00b64e8c01b86cb00c20264a8c87a90f4a1e9c24687e71036470c19985610162092c495805b01321e9c8e1803111362214905815907de0bcc93a835127fe022a058c48d0062226ca3686ad0a8a00b4c92888501171eb4c8486ee80c300c444d81b721ea256cac197950f59014e018921d0f2e4a2440c8053111a018402d8333086615844cf88f480c300c40664053a43a1e5c40c92892376433c02d90f10d3100c6029805b220200c40308003011602c43dc86390a7e48743cb91bd22de4b7411540b181160184001805300b644040588933033102c686788210f3e4872045c03100c2000c029805b2202222c17c888c80c300c4029805b22024914030888b111a1eb46a591d10d950186029805b23a2014c02d95eb04fe4aa40a592452b6200c488088f501161b7c31c85df00c221b426a881b124620e2045c75d0eb61f5c6a5884480c3177c436886f1036431c49184f70a7e1ee2018c05300b6010c88080312b6216a421d867f248a5b9c984808b196a0c3c8ae86952ef100c6030805300b64404001807908c602c431c880b0eb600a4150805d0ad200c4baa40b18006044429f807900c2014c02d91010c7209546cf9433220a02c40b2864313d102c6029880b00b50186029805b2202222c030800304aa486c3cd91c3124223f2030c05300b6440444580432b6257ac21d82e5071a219444296e7093201841f7808b298203d46158c2f097e2ac2046c24d0949014e058808d016606140298003033a06866f18714833b02c404680b3030a014c001828b1b09014e01e828b02ba046c02987151182218443586210fbe134429883770eba05e40d081551072031c1ac819d2652234497741a1806a023c83b8e2f055906760bc811b007a031cc80980d06b24ca40ce838325dd014e0ae828b02d6014c0bac68d0fa217342c940538922046c01e84e50ada513c8b6881f0296057c0ba887131c6031cc8082e9301a4c2c0d0819d30065dbc1c192ef03da014c2a58436830b02c404680b305160614bd387b8830b061404680b3051613940f48c8503ce203c26a90990e2a1d7429884f91f0625a20f4c08d01660a2c001842f03d2124438a930f0eb907a60f4815f2a321d720f4c09d0f4a1e9c40d90c728de4bfc38a41e789ca3214407909910710616024808d01660a2c0bc958306024724b6b82951bf22b140c297a7107106160aa8af315ee12fc25b84bb1532327408d842e8167023444688d911ca164c377408d8162023444586ef030a000c21d82e5071a046c24c808b2c8a12a40f380b3043a2f8a059c08d030a000c21d82e50162222c08d808b0496012c05986ad071a1584377830b0dd618d471841e7850e08340f84185811a01ac01781e72346025c87a814b0309079eb2a86ee830b08240f8408d811a040eb318002811b02c427282e5071a1234250856102061b5c29e81850b5a4c2c43790c7011a13ea0c2c38d0876046c045824b0ac20a2c985863b10da20fc9634103871a158417284a1087602c404784e502061efc145811b01e6022c984964509a2115c2548de10ef6118c185932d14ea08744978bf2820702c4025843b05ca) (q (ReplayFast.packedGroup 6 0x2612081c02f013a522c3af40fb9fe261bc7f540f59dca1fa477340dda5463c7204fc53109a2027a06dc54d0161034e2a185371fd10346352858b025d01fe38884a900fd033629b863681973f8c825990d1e19032685580048167001403281a7017102c6c73800480b300142708058815b057c04fc02f0445022e9b3800480f718742b3856b202901e603c836f204501e62b385692021018e76f8eeb06723b8a02dc46f00b657ec25a8a6680b712dc25d8a5e80a712d455140519326261416a8980808b1e8cc824015802a00c600285bb000a4ebc002846723f21064b534015800a0054a8e8f12802b001401890570516159c3c58014806332440024015a762000a006d037000b00340298419000a00543208031001a00543208053000a641c02d8037083201ac08e805100c6032c642804480c7003400a8641000a01ac031811c80a30034c83805b00a600543228641030612443528629142605d2022c80f012665540b9401580a61064006990700b60114bd3887b04fe057c00a800300f25f742498172802b0034c83805b002a014c02281812f4e001420c8c85050605d2022c00500a610640228763023a01ac0284045800a0054383805308320034c83805b00f64e8c02286b50006032c642880702a6225203dc00d0b7e0054029990700b6533c9e887a10ac2208c2fa8c5f0da6219c2cd85992579018e0298419001a641c02d940702b901862da9684802b014c006990700b64e8c0028015091a12443ac86b50e0e051429c80612bb6118c2df84531202133ca6780cf0f410186002800d320e016c3b180c902390056029800d320e016c9d18005083204ec43a94071202053435a91c91129001600a806308f21514006908d00c2014c00280fb0b1618c42b28c6480c701ec2a3801500a6106421e808b24aa02b4058809f00c60334030800d0d4a02cc28694ab0bfa0e1400240b3807a50dcab940b1801a061c44440ad802a014c045800d320e016c05681870e02606458140ad84fe01ec2a3801500a6106421e808b24aa11a4297806300c20034c83805b006e033404f809d071e1e8441180ad0d4a02c4409884518be0fcc2cc82b08163027c006990700b61a94a72817307e618f415840ad9046005400680530e3218649e084d72d1e00142da80ce813f0034c83805b02ce091c3ad408b80f611a4937800c80f7014c00a806300c2003481e81b301f5018e00699070326016a030c01500a61064006990700b6018421e81932195018600a800d08f211d42a2844b2fed0056029800d0c821914030846f01f6018ca1e810b0b160052031c053001a1914320806108da03ec2378c99164a178c46b4061813e022c031800d0c8a432c030406389661a8cb228c292291018605684730116027c030808100f6018c28a80dd0a21018e029800d0c8a190403180fb013e1a94002858b007a01f426c84db193260743f5868d0cde1c64ae380d101a61a9c652406180a60034322864100c603ec045990700b62b0c24691db102e208441188350f5602c426e80610d4a57949d440b1801a641c02d897b0a2902b6045809f001a1914224846b0a2a1444a1e80dd1a59022e031800d0c8a1c0420688990c82451c02985c101f5018e04f803d001a19140bd811b00c64ae4045870104ea2ccc19d980c813f0034320801500a6106421e8003001a641c02d83c12f462094b1b4053801a014c058807d013e4b0c8e9921322fe12749aa80030ade1c3423791150a22040c94a409f801a02c43228641320e016c3aa87570b164bac08586a50006027c633846f015a14dc38a40b180a6003405880b30eaa036c2a3817b0e2a4f044148841297e112495d93ad091a2c443ab40db80a602c405987b900a602c405987550b160034c83805b0e2a12a4c8685392816000c41c809f0fa62464a0a8c5308d26182059c00d23a64d5400180db0a8e15149bd93fd020602cc066840d06ea03d2059c0b330fe0032081c00d320e073402d40f5819a10343a540dba2fe003407a80db08ed03d600692130ade474c00a800301664b0c37486f50e024ff407a84cf09b24a540eb871f0cb903d68c0910f03660332058c053001a118c2df951701624b0c909856f01663602066c6ed11521efc0958436816712748e9804b05e20bac18d830d2dee553409140b188c6014c05894bf0f7214e438a40b188c6003402985bf02fe20e438a800d320e016c254940b297e1ee2029c0530162033434c80b3001a641c02d85bf08c61c5449d80cf108603d4a5584930da642cc3ae40f580a602c4231800d0b7e033434c80b30e2a24ec067884308ae12a4c83805b04fe03d441488551bf6148c0c6870f1462147c2fa86d304ce13dcb4f814b251e20e207ac463001a16fc05987151276033c3d0990700b6267444940cf88ae12a441188351262317a066c00d320e016cb20800308c616fc06780cd04fe246ca5590b10dee0e5a067c00d320e016cb208003163209fc9ad40cd801a641c9ad805a8163014c05880cd04c657e42ca920f06222aec2d340cd801a641c02d80cd0ec64bac08e40cd809601e421d82e5019a12a4b228b1b18aa16842cf8b832982315a066c0790f0a10ec2c5863318c902c6029869900f2027c05840b38a621c52058c7550b1618cc5434053801a190432280530eaa1a6402887570b161a9429e809f015a) (ReplayFast.packedGroup 6 0x2e1c2c58eeb0c82190c0d08ee91dda1b5c5c64199800a53bc008868908ca11d4300821709fa1204c83844c81c3001400884290d1253bc2328475017206340708601042e133c27e8199320e442c98081350cc506660028041000653bc297819728f63b9a070c00508ca11d421480e10022036419b868929de010400181970af206640d0818f9a56063a0d0c76d0a124cb20ccd0e922160854894418f800a00442bc807d0082000c0cb82551dd22e345c3858b1dd61f9432184131dc90386002846531e20044344807d0082000c0cb89a50326097c10e821f0b2e098445a857321d20d0c24180d50cd2063c1df86cd06d63b82020c00500be10ec02080e1010d065e1d1806b04aa065202dc05b14da29742608a72832b00142328f590022065c0cc89dd03262b148828195130d066600284651eb2004421181a103262b14882826106862b0c24784e908de0b4c5384197800a11947ac8011032e108c0cc81a193c2277c25a84b9096e278c4c089eb0a96438a0ccc193250a2b1488285b2832f277494289f883132d3c62b414f82f2555209ec4b9173d044eb2d96371e39037693580048023004406e927d08de0624072804d17ae044c1c68acf032644145678bd72c8a139c84285992d49044eb0090e1241503ee20688ef029d038e002837101ce5c8c05c40dd871a097c0c480e5002203742378427295a1dccaba40dd871a097c0c480e500222b3c07180dc81eb18cc8fb40e38b8a54f43b497f681bb0014232838d04be000c12a80dd0312004407180f5017206340728acf27fa14bc2a58545033203ea07ac18901ca2b3cb00838d0006004400b804f24461234ae695750a9615141b8814b01ea16b41e740e5800a5dd42ca806701b1038ec8395872c8a440407186330c723fda071c2551746038c2548fca81c73a547fb8089097e514206ec38d0006095412f8011000a06dc0018465022227744c0846f31ea048c1a685a6802300141c68011134a1a6c0c4846508ee2c3400182550dc10046002818908ca11dc03e838d0022191464c839d000a1914586800304be09544f189ef0dc2580487786b30d5622644eb89db065619ac4f6832d06fa0f22044d2672c6d0046002818908ca11dc586838d0112483cb22801121d2038c072825f0006044c09d80dd1e4212a42c58ba082770a0c4e941139dee4bac81040e5800a11941c6818908ee2c34044801121d2038c12f80e513a60a2ca078ef881cb15a41428b5280230e3400880e384aa000a008c01101120aa4880800508ca11dc0c48b0d241e004404482a92216052cb22848d071a097c32387270006044c36686c10b9e085c26d86c921fe0394071813b02223fc45b48fea8277044409d8ff30fd23fb209dc5b70276162c30583d316da2d945078bbe82270014232847700fa062458681e281c704f45538a9f06e62a72008d20f2c8a0e340018255000a0d9c907818908ca11dc5868e27071a022412f86470e4e01f400880e311421b042e782170d92044c09e95cd31ea5ef43bf4113800a0e3412f818908ca11dc323872713c600142328477071a000c0888113097a131c5d38b6b174a0b348aa8b74827b2aa45528aa3153e146c40286bc81c70014907818908ca11dc5868e2700fa1b344504011800a483c0c4846508ee191c2fb84030022038c13686cd2532085a071c0050312119423b86470806578c002818908ca11dc3238403241e2c340718179000a389c03e846518e60ee205ac4c3097a2e42013c00508ca009a044c005016a2f5c026818908ca11dc586807d241607cc71382ff000a035c044802b00ca49aa05ac00508ca02d409e802103122f5c23b8b0d00fa389c044c4990942022445040b5800a0e342cb8b0503260e0c09e94c3003e06240268bd704c25c3c2328477161a01f405a826923a2389c8728217032e14142508a1e832f0e340c98b050b2e065a09ec005071a064c13083430b2e2c141c18bd7009a119423b807d017203640f9822f005609a406a821715b604f45374193800a019c11d80d8831300141c681890342639c15f807d0326097c4d2910504c22f5c8728343033e07b4515812f095e25aa0c9c1a10312219c1c6800305ee064c00240539542014c55241a1800a06740c4838d08ca45dc81e8f592426483c25093fd091a4cb40da81a9021a63d4bde8a21034203ca0d4c1b5207a483c250932d27fa000c0d48255000a3d640028111035a28840d98b97081e0d0c26384bd174906d60028b1f07ce02f20d9c00514420b145cb9620835b3bb4b318ff8835306a40024193aaea064a0d4cf59132a263425d898a834f0c9c19081ae8343000c0d0853118d506867f785392c110676a8e8004833318e44f441898b96001410b818908ca152c2ce419784be44141c19510831306242379386831300140c48193aea6488a097c0050b8e04ba0c4c1890a9a001427e891e8313001423282c109e220520c2d24d0009060e1dd8d490779038600298a30082017c8cd838d05ca0c94042909f042603820c0c5ad1dc505d628081cf158501fe388807f188505ae2378c6682cf583c002415d9dca5f747714159afba134495b8f0e828b3bf40b997dd1dfd04ee3159264825f198c10b412b86264fda08ec7250d8e257a08ccb290e8604643a3873f188904663a18c470e9a3312085d57d038d04164be898d0382))) (q (ReplayFast.packedGroup 6 0xa090c1210005045e08b8002823f047c001423784b2000a040c0810005046e08d8002807700ec001403d807a000a01fc03f0005017e02f800283330c5411b40cf8332033a131c45107f1095e224835281f706dc07d4253876e324a0b8c72702e1016e237805a849f1de421841758a0a05d211fc537047d022612a80888377093c0dd40bf852602fa128c1992be509262b3919680ff031c03f423d8a6261ba11cc449047108c60088230844f02d494542138a06117a103c0b5253d07160cc8622810b017c042408780be021a041c05f010506be0c7843e835700447014113822626ac046972f1d9d048e77482851dbd044e4d58151011a3b3a062c09510ea2422057c0b5047a173c364821680ff007c062821c809b02d4393862d0099014e09e8f5e809b06d403f404b8b8a085a023c53f291606ac3d2818d22e2081c05c40418c66013200ec033234654643d087a5104645c495240118082000c00e825f04aa004402389de80230104001801d04aa097c008842313b9011e24680410006007412a825f008e06dc00880b5015e50cc0f481232262012c1a689e7085227ac2cf805323ed03fe0db88ef081a276a029c46f038900760238041000604449468795104600442b9857b003a06dc05a805330ce02bcc4f90a32ba6114c063800301fe647c2e48112815f01040018047022200440578ac5130e265434b8423132226242cf84c11b3d02be0208003008e044412a898080a74744023804100060444946879510461e743c68255002215e400e856100a60a9479180af2c6e3c82029c0470082000c088928d0f3a1e3412a80110ac218e42d7858904260104001804702224a343ca8823003a044a016d65b01e50076020800304aa08b400e849d008e0104001802f036e004405a8249035e043403a87970f3a4a243f384332b46428cc4f8227110a014c016839b050641dca36814d1f81089e24e856f0aea094a0d7c22d003a12740258011016a2b04c5782270ade15d40d7825104a74a549c288c284a3012c02381b7002202d419383151b6203b400f821c835f62bc025849d1582011c0db80b530fe061c193832101d206bc00f80b8844f0074c57804b093a0104124825f008e000c0088251030e557c0748305004a03142bf86570aae089a128c09521ea0aa40888a9a849308b400e849d0096011c0db8041000600442bc81f304922b04b6482512cc65e22128d0f5005e587404e4249802215cc2bd849d0096011c0db8041016a233c18a830d252a2854229422d816a038200ec011003a15e40238041000600bc916879725125224116990d202508b60238041000600bc9168797251252243ce87e72cd60074141907728da517c02380b52d3261f42eb822d20c1007600e80470082000c017921b0f2e4a24a44990d20ad0076020800323761e948b8921b008d001600e8004848f478400242458dca0012121c4cd000908fe2958004847b0e6400242398b3a001210bc217000908de2938004846b1adc002423386d20012118c4ab0009008e0118004845b129c002422b890e0012057c0af0009089e1ee800484470d7c002422198c2001210fcc750009087653780048437323c002421592ae0012109c96b00090846b698004841f307c00241f783ee0012106cb970009082e89e800484130c0c0024203a4c200120ffd563000907eec1c800483f3658400241f5886a00120f8d1b9000907a6c7a800483cf639400241e5b1e200120f1c3c70009075ebae8004839b4ebc00241c7a67200120ded297000906ceb538004835b5a6c00241a9ac9200120d2d4ef0009015602a800483470b0400241a1857e00120cfd17d000902ee05d800480cf019c002406580ca00120ccc4670009065e15a8004832b0af4002418f8572001202fc05f000902f605e8004817302e400240d981b2001209ec19f000904560d1800481fb069400240b588ca0012029d90d2035013612a804c808f01040018255008d0136a519636808f011c0208194808f001402380410006065c05a825508ca03f423b86290022013421185611eb23b9c0298e31043a084c9268eea81fb0014023846f002201342bc80410006065c2328f5901fa57e48e88ee91dce094c77540fd800a011c2328f5908de004402685790082000c0cb80b504aa3ba43c9863909622e8a05ad1d1009b0014026951d000a011c00884230082000c12a825f08ca0134c8380e100a611bc88b83990022641c88b8ddd000a43a414d990700221194878903107ea15342718453022a09a43be925f0179014e86f867d0b0e014c05a813d172503867ac8004809b010412f800304aa00440238423032e3b7c02680e108de19143208eed21b63bac3528b9912165142070c005009a0104001819700ae097c12a801108ca11dc29780e12bf23bac3198e9881c300142b785bf119257cc77384cf01f9013600280410006065c76f84651dd257f42dc8eea808f00140208003032e0044232847501c2005c023804d01b2095412f8337170e162c9d78eea81c300140208003032e004421480e10042019c03291312236063c12f821d220a45e4874924d257e3baa0c7c00501c20044033913108521a24a77846508ea06642bc81a123a201040018197031d066600280e10022019c89884290d1253bc23284750082000c0cb82550c02085c27e81991dca) (q (ReplayFast.packedGroup 6 0x46c01e80830326017c05a80b9031a033424880b500be02e40c681e5008604cc69f8f1d038e1fac0908ef4826718fc1ea8b10819b03cca768f25026618fa049c08f036e440403493a30126124402b93368127083c00880930412091c0d9869b2bea385a049c0b5041e06d402181990d4a18f4049869b15e255d435990e721b60c44187815d202e03348094199841e406470b819925d641820ccc20f008602d40d181a104d6190481e908d042245ac1188b9d03cd024e008861514ad023e880808f036e010c05a80931e2a01a46a28f1b1a82351c02f81e5007a046c0418193038e002409091ab1ded024e0478043002202d40498e0f038a43d4033808b033107160478093038a415cb2a91a2838b017c00381cd20b9024e12881c500be082404984550492048401f82008127023c13c80b500be079401b804300ce08640aa81c70242024c141901a84f30a4c70d421980be082410c8248838b12440db8011016a094c87a80670116071430a8a4a84a30044c6b825104f20a9e208808504aa279213cc08f016a017c05c8209031a53b47dc4251811e635c24881b7008602d4033808b0432094c87a8875038a075c0a58d991271086605a808b00ce010c02f8121041236640e3412f8b7e19040978250842316fc85881b905461aea0eed1d10422008a047c08f092206dc02180b503ba474413c805f04c2048405c81150432073406e83631a9908660db808f092207748e88279007e04841458201806e017c10480b503ca1244021811b0106064c20e8b1d038e05543488d97199e00220e9c0b500be02e408a81e5007e048413080430022019c06e81070d36600c08d8083158616cc10c81d301d507760478491036e0774880820104f301a414582528403023c05a805f017206344918817106a18fa0f7c05f0d8a02e20eec491008602d40ee856d050a513c40f8871261603cc2a5820100be098401e811b0106092c0c9825d277a5c04070831506962b6c0f791291585080614281b72a320802129d51900d1077624881dd1f2606a4a918ef483bb12448808ef505164cd2047c1b703ba023c100d10100d1079e0f280b903a624d2047c08f03bb02d402f8261000e02e4104818d03ba079c0ca91db103a210440b88351046420c04a85d120b23ed415288df09ae42645888457112614b40a987131149079e02f8007039a440478b41dd84c2001c88081dd032a3c5a0eec261032a001c02f80b5023600f40418193220207942e880431c2a237c0e3812103ba12342e8801100f60e3c0a5803d0236020c0758193067a09720eed1a3256a1e84b9d9012838b010c00880b5300606660cc81c682bb45acab7408985b24674155804f01b101ce171820280d3018c019806904aa18cc02b80892c6e209441688190f3e1074262807281fb3c54bee8f1a8117063c07e80bc80d305740458011052e01a430a908c80d33c4cbd2806882bb022c14b8f168117139400897dd28de12441538615103a4234863808b264e03ca060c53d0dcd022e78d8201099e09aa031c08b2a6a3ba40608eeb002202d403180410ac2171414c8cd32199022e04595351dd10306773801102b9022e32085bf1dce115c02b808b032a3b7c0e290c10b12600203bd6770ce5010e03e80b100fa010c0fd86610ca60c5c186831b05da0bac05a85450e42454c20780c100be01dc45e821d007e1374c4e98a1009614341548252818301f402181fb0a8a0c5c186831b081e194c8a982eb05e202d40608dbd02e2143428482b08183004403e804303f6151418b86610e420304019830d081e194c8a9897925e603ca060c30d0636644c18b840f0ca6454c03e8dab1c0a04441fb8ab715661cc455a407780be00ec45e404380ee0044c7d807d008629940f38319062e0c3406080b123a209644ef827905a2077c20383a913f50306021807703ce052c060803310ea34e40498d3c81830044021807703ce052c69a8def005e23346f94043808601de02f803d1179010e00881e731f601f4186831b05d60bc4021804901da644c0ee80b080870044c7d830d06360bac17880b500ee644c0768017008602e40c682af092234d40608daa855f34e46e284171b5d01de186831904b2079c8808179327e0abc69c8dc5049a01dc25c89e0855f0c3418c82590022124469a8df31b86374c2988a17049a278c2a58e0483cf0044c7d866106320c3433382eb016a0acc88081e731c603ac2718017009200f4086804b017209640ea82af04f212447068d39256a371213cc07d14ca09e44ef42b3802263ec186831b05d60bc4158c0eb01de644c01e406780ce065c06c42af9a6a01dc6e142ad832601aa153cf172fba3c72152c4a920b1048601f8120823b186c08e4121824208da150c03329c50a7e08f8237846e020a14bc0110c2a08d2149c69119a2164a148c05f023e009a146c0b509aa511c0a8818d28b6017c05c4149868601aa0a1c14902850a261a6991285033facb868fc884fb085c02586130c8d09e616a8a3884ef02d448c40e78022185200cc01900922f44154899a803303ac0738c270d120064ac08bd1133509d61a2991284c302d402f80ba84bf07cc7d285c500562f1c10b425b88ba14ccbff413180be00f409880ba8007021c37d800280d701ac130425980d6096a042c06b04bd000e0428002810f021c00140838106) (ReplayFast.packedGroup 6 0x4df47e640a180fa004408e80311fc65b6405040cb80ea43c408e807d00c609fc00880b500620aa40f881050c3201fc02480e9091a54640658fe51f423f8202ec05d0029041605a84dd02fe09b41348147003e02ea061c01100fa18544c340a78c2a069203ac07d0022047401880a700ea030c4c187c721ea01a40828545131a14e4c988172820b10344778984818701d403e811d014e00c40a490f5018627cc4cd81750022041420689f706f622149128fd2820b047400880b50a8a081c0d289ff036602e42638a070312145428c84dd02562aea061c07d023a029c018814921ea030c2a289ff2c020582061c07d023a029c018814921ea05d400880b5081a44cc4fb81b5140e282c39a8fe7098a066203ac07d014e01d4082812505fa030c4e9819306020962092c07d023a029c03a8149020a064409281fd049a021409d41918a8a081c37c89ff077e45540b0c4c7140d04960538075020a266c0ba89f309ca0d9c19782f50fde1f0c0b0812503220efc37f81a122a6281c26389ff0a162f3a0d0c0b5023a06844e9834b140e12fc4fe812b0405068612586ab069d064605a811d02660d1c50384bf098a27f44fd959b040505d6088807c80eb01d44c14105823a01f408281498222018a082c07d023a04442d6407580ea030e12a807c80eb25f403380a700fa04744c080750516018c061854502920412061c063016a035c4c282d30382367a03ac97d0062029c03e811d151605d403a879b2386064476c890d01863c6c791818d2ef506460188f1b032214e4bbd8d9d040e3c8a0bac11d00622a2c05a8283029a58147ca830100fe544208ec29700fb00f403e805f016a07ec2a3826101720794a0a811d034207140f381dd03da1dfc0ba827c83bb00c4008807d038a020c0c98261055603340fd801300be02d40f288bd277a0d0c0e381dd1bea2c540d541e7838a01f402f80b5017250542a381a1158609840fd85030a1e435c13e41c5823601f20d0c07d00be02d405c854703f606240d095cd039e14620d0c07d03f6151c8aa9120832f00fc36e417b8b5a048a06fc0d713a901f613080b500fa037a080c03f046d037e02f80b503ca02e410e984302560c9c08082610086017c01e81e3196a020a03ec17f04e64ffa018c011006201f430a80b501c2293432281a501be1714025817f09fa1404525817b0626087400f8017313105ee35984b714ad037e14b807d8342037c2a3803104c2191400880b50c8201f43148197038a079c0fa8915023600f40bd85610106473c1258e31035507d621b823f2055079e0e280b504c2065c0d080df0a8e00c4008807d1bea05cc8e7817a838b02d413081970342151c1b390cd02f7046c01e817b01064ef40f641a1838a0a740fb8915035e0f2c2e2805f006201f405a82170172087426d84d90256610c19395c70341071602f8277016a019c05c81e5219a04ac0dcd843034309740b8c03d0105054e7858f0f047e3c42039cc7104e900c648b815300e6089c47781b7081a02d401886b302e203cc07084a91475054e03981b70626032400880b5036609dc10e407380e6054c0584171816a05c466482430e3616fc13582570371054e0fd8545081a02d401885c52fee05fc0b88cc907d208541214073816215140fd8011016a00c427284371fce641c0d089190c32054c4418da11fa1018e00880631dc500c605884ff0095005606680431b6600c47f88073016a071427280151fe6171410b84db09b2079c1ab8fcb0b5a06ea0f3c0cd016a01cc0188ff1038a18640b98153219a220c7e541c58b5a36cc26e821b02fe5e64bcd8ff302e61bd4079840d0c6a0fc41314031806203342d6803703cd01ce2728037019a16b40398ff1038a00540f3d2ad1fe5071606680731fe216b401b80b502fe16d4a394073819a01cc0188ff280e717142a280f3019a18d40398173081a289a039c21709fa03342d68545016a245c48a829d08de436c0398be080bb033433987a910e216b4317971b0da616dca8c848d0f425d8c02e41a3acb63fa20d0ceed0a8a3b92067c6390c6618a40668491034234a46928ee91dd640f42df826b0a5e3b9c3c984cf0012033c20d883d0b4a13220d0c0cd2609066606680690b5a094a0c4c767113105de290851d18a1057611c826a826708342074107808602d40f281070171035e1069620819b0044047854703f6033402f80b50172045406f8133023600f40bd971703da45540418193277a010c0f28343038e195c325857d04960fac13082ab03ea546c2468629039a07ccac186470056035c117827f02ba60b46cc91031a8d05762b3841b103e1f9c16b41338076469206fc0b5019a017c0f28261011e151c81e8133041e08d487380810326092c0bb81fb023a18a4021817b03da4ef4c9e81f30482241c47b856102ba037c7188e3282bb34fc71080372cb1037e29b80de82670334097c03d0236020a054c0b5015e02a427840cd852e023a049c2ad069249da047c08f0126017c10480b5041e06d4097817701c202e40c680cd000e41647da8f1720c20a9426b853708ae18f4352852510a2214c01e811b103220ec04191db11f2439c246818918dd0336047820f0126017c10480b5017206340da812f02ee033429e8011007a046c04181930096133c099803729c6052c8758bc90caa19340fc8c268267)))) (q (q (ReplayFast.packedGroup 6 0x56c2d194ce80e7006413f95e9002a02f4050801904fe03bc00b86d30e4e030c02584cf019600e40608ee51e2e150c31a8007029205840398d9e8197005476f8ef31df2150c1fb84910c6a13cc85f884a8187005405e80a1003209fc07780170da600443938bd10212057409189ab023212440618ef71df2032cc998624819700540a581511d9e42d40e1835b0d0e114492040c380ce006402180b500720234142805f0172030c0a581511db200f406398990379030e248854328ae13ea05ec0a1017a005400b86d3003205eca0989aa817b028400c827f01de005c02180bd002a1714369827f050e0a0c2d69413029a371c7ff88ad1f2102f600b86d30032005414185ad299e504c3d39017238648fc00340a1802a005c369801900221c9c0c088ab07ee028414190090a86056c2a6816e8143006413f80ef0022005c00c81810a861b4c393889900221a94787872701ca223cc2b816b01a1005e00a86d3003209fc00880b50e4e023c05080bd002e01d407782210096133c0a9801500320044141900b2012403c7c7853d02aa13dc42188350952096a00bc7270032028405e81d7002a1c9c00c80a1017a010c00880b500ce030c00f801701961bf40258fa517360e84c3b40cb802a0d74045815d0e06071c341970e818700543938019014202f403380b50116010c00880c302ba09140e340c3802a02d405c81150e4e006405080bd06ba019c045804300963e9427183a10cb2122496240bd802a023c13f8011016a22ac36091392286530c1048104814309fc0d492ed02fa041203ed2990095014e05a81b480330054065807d0e4e02d41068b590142023c008910101a6014c2e8863b2b8602f400c8391043e030c34d869d1be234dc6c98155161d030e20080b5041a010c03381c6803300548808b59081206c45c48345048e047400c40bd802a440405a820d07d6023c008814b075207445c480bd025e008c15580c31e1205647854053802a1c9c05a820d16b2034c047801100a607440b181db0172007c00b80ed01622b2494c804b0025014e39380b5041a2d64069804300a607541a281e90172082c919801f06520eac1c881410ab5014e00a808f002202d4075805315924a6405880130bca114a069c20d03be07640f083710171032e06580b50e4e06d430b80a10e4e02d40da80cb01a604948738129120a27b416a8a4682531c9c09280b5036a24143a2872b1491049632686510e4e02d40da812514b2296c3978a36824b005400881b301b20824271827c81a71c9c35540cb802a028403e8043002202d439380cb0d3619ec8a883fb002a0c3c18882450e11032e00a8727016a028403e80d3025245141cf80cb024a098400a85f1021209a42304125802a0284393807d01a604a48a2839f0196004414d85f1011e004c0848629016a1b4c23085b50bb621a443988230f5646ecb2d8f0a8233005436840d38e4e02d40ab8978814301f409d80a1002a0a6c05a87270a9a06d40bf81468143005409d807d0e4e02842a680d302fe04640ba8a3c82330054393854d02320494510417f802a451405840d38a7a00540694175802a0044393893711de0fc47ea84910331028609d80a100f905861fb927e824b00f4092415d802a192c32a87028143028400a87270a9a004405a85c1028e19ec357913322a20ecc1cf831301d60dc410e8c0f0945046605a805f04c2079408c4157ac66364405e4147828e2924523872d1479051e0a38a970e8e2a020a3c72f0e7629fa09dc72700fa02d406b840d075604cc1a38345027605c412a83cc8277005405a8133068a0d1c63880110a9a0c2432f8ac92a350496359834d0696020a08cc015016a1c9c2a68c992c661c8430d864d0d56046208ec01503363c2476981571df9041600a80b50e12452c2e2846080fb028403e8a0a814302d439381b480fb1c3c050807d140a11bc4fc407d8e561cc439c807c81df061401081cc819704f45ab80ca81d308cc0e640cb835a04f422480b8818700bc10240bb862a0c8420740a98b5a018a050c9ff14161ccc39d872d00fb281c4fb9639141101d67788f0d0506403202ec639110900c62b48ffc801b190c00640158142005403e90f100ea00cc02e814b00621fd497987972512533c78d40a180fa01d40938175002901d602e8187002a01f403a805d029600448788efd1e160fbc8f2973b0f91025e0088013016101d600a807d00ba052c0088031012a00bc03a87c727d2641203ac18700b9005600a8011023a43c40c0807d00c6468c3d088232cb63f8200ac11d00fa00cc02e814b21e2018c04b80150f42208cb2d807c80bb047403e805d016a01fc0f49913067e0c54021807502fe4ffc487827301de005c05d4075823a01f402e80b5014201fc03a81e932260c54021821d002e0084c4c87ff121e085a050c07500ba01f408e80b503d2644c19f830f04ea0ed41df960500fe0874c218017017a626413980a080eb01d402e807d023a02d40f49913067e0c3c13a9605043a610c03f8017017a626413497450143140c229407580ba01f408e80b503d2644c1a6833f061e43c413a803105520414024984300fe02a405e989904d2099c229850309fa1a4a02ec0c300fa044403a90f1023a01f4031801101960a5402e80a102ba3f92050c06302ba4df47e7405d80fa047401880a100ba) (q (ReplayFast.packedGroup 6 0x7401b80552c56018a02ac5ad006e004402a91a30f4a45c405393451f8d029e2d6803723461e948b8801d2e524a6a03bc0150345015600a80370b5a552c3d0882300ee068a01bc01d006e0154050c00300e616b413080430142175c6df8ffb0376028c7e840a1802a40f42a686f7045615845894073800600442eb8fe680ab00dc008801d00aa3f8c038c5ad04c20aac00881951fca0ffc2b095832d89015601b8261260a065400a80071fd900de00a8003003a00a477680111dc63b9413080b5019e00dc774864501c21e4c5384037802a3b941b181951dd500a601d95ae803b00a400f803703e201c403980630ce61e9440d801d28de028200ec029003e00dc0f8807100e6018c2d6852f00aa117400e4055802a0152039d90700e5015602a8fec814300547f44073a3a201cc7f88ff3002a3fa4c8c931710d901ce297801500e63fdc7f68f891f9d01ce00a828100ab134402a4071802a07c401b852f0022007c7ef8fe51fc2134403880731fc61b7cc8c886f218e49148b184f680e7641c038c003002a00447ef80371fce3f84268852f0052007c03181811da202b40818fe30da60df43d486450fb654f46d0856100e23f1a02ac03305420e043734037805200440534029803e017c02a8029002201cc05081cd015236dc6d68dbb006e18bca5a40a9812a0984021801101460aa420896d91401028e01e805f053e078a050c01500be0282039c01500be01cc050c007039a3fb2039c011005201cc7f18ee923a207c47e681bb1fed01ce05a807300760246052807f026101ce0088d251a523b8c0878ee680b3017c05a80b904c200ec05280a304d204d42294055803e014c02a805f016a004405c818d320e3b8c2488ee7145250e431f4055802a641c7724053802a013400381f11fd901362d6815f009a017c05a8011017206347f0863f10a2214c944882720d101362d697a8803f00546d38fd51b4600447e9801f1dc2164c0b9401f80223f4cc83888523a207c47e2970d1fb5006618e830f00d5005e00a847e8007006413f95e9002a005c00f804d0006006413f85c50bf6004402a404d802e01640398015016a017c05c818d0032000c00f804d02f626ac050828d00a501ce02c80170032000c00f804d02f601cc141828b203636947ca4073802a007c00c8003009a044c0bd40539db20a147674017803209fc001801f009a1c9c00b8bd12fca0d6c0c7816d0305008600a864701b5005e00c8003003e013405a87270b8a008405c81e5002d008613f802100be09ec042825506b603fc05440178006006413f85c50bf61c9c029804b016a02cc00f804d002204fc09a94f9030619f4206801680b30064001801f009a09fc00880b50e4e01d445585c5009606bc02c835b04f6060c01081350171016600a80110032007c03a800304fe17142fd8055980a012a026c01504fe0044047804d00ea22ac2e2804b044230142fd404d802a004404799072c560f0c49e900c803f016402a801904fe010c05a80670116007c34d804d038e0d2c114401f8e4e014c001801f0c2d016602a801904fe000c05a872700b2014c30b813301ae2d7a02cc055003209fc393874e80ab000c3938053003e3052026c69b0682071a00fc01500ce006413f90f90086004405a8727041a012400f80d70686023c0e384091a6e195432c81d70516138c0258dfc803f005405a820d0e4e006413f806701de010c00891e3067603dc0998fa5011e071c6fa81ab0d4201346fe40178006185a002c20d2edd000e001801904fe01cc00b800503e6019c87c8043016a018c6958054800b1c9c021801904fe019c03981f3003e001202ac05f04c200fc05c829f1121007e00a831f06420c3c0c780552ca21c22002c01507ee006413f807321f2005c393801f00b210343848fa50096001409c89a080b3005405a801904fe03bc03980170e4e57241ae83a70e061a0c34382290c8e037a00fc015003209fc0778727224a01cc87c80fb002a01cc1ae8017016a1c9cb6b958301ae453c70e89788007005400c80170da602d43938003051616b40488059014215046f4818d099e134426a80b9003e012c38481431f71016600a8017003216b41fb828b04fe01cc87c872701de07cc05d805901f618441f28fa5120e18d41ca85ed1485016600a800523921c22002c015029602d47d2804b00b25724989931b06f2001205dc015002e00642d683f704fe01cc87c87270176103438480fb13423e9409c804a817700540488017299e1ea43f3801904fe03bc2d683f700e643e4393835d01823e948f388df0e060aac31a86830d0e5fa416e4091802a006414380170b5a0fdc145807303fa004405d9025208a16347d2809101830e841ca89a081770064001801726ca16b2001c01904fe01cc87c80170da6004405a805f0172063400181810176056c63187cb237a5e346fa8043017b02d402f80b9007e09840cb829f01b902ee00a800701de411a001c019002e16b41fb80110e4e226405d8543000502ee00a86a10176600c2744003802a01cc00c80170b5a0fdc05e848d008600fc13080b500be02e40018727113200dc0c6827f0182072c08587cb1032464405984b302ae153402d873681830434262808301ae291205ec0b500be02e40c681e5007e010c8ed881d2386072c08680830202064c0cb83288143) (ReplayFast.packedGroup 6 0x4400a80fd1e19003600683ef002d007601280e3276e4eaa00cc03d022e0a4200bc015016a005c02f80b9007a007401b8011001a06dc1f580190c8a641c064807f0096630c8758117052202041bc89988033005400b803d00be00340db80b5003a02e400c807f00560984138802d031604d410b402d816a003400e801700be06dc00c802d007a01fc01581f3002200544428eef082228044cd92a702b601ea016c015007a098402f8043002202d40db81310552031c14f80670146062c92e81070d36600cab94019807a02d40484017803a00340db802d008e00540c98011010a0ab400c90f9009207cc18a833d069208bc5b1994b002e012a023c02d001a06dc00e83ef04fe092c04291d105322214028805d008d00b6001800d036e00dc00e83ef005a0fac164805b181201ac4f4819504ce276405789ef0c661c4a035c015001a00741f78011049a01ac03e80832b3e4092041c00d003a0fbc01b81b7005a0934035807d005e016c9f4954a80fb0054008814480d70054008817323a23ff4bee8ffe805b00443148645305a00b48e8805121ea0954023405180223bf40a48126808f46ec3d487a50fce45c4044401d802a00dc008800d2c5601ac00e808504aa011c314864508222794c9b807b2916056c3d487a50fce45c4044801500f664dc03a84910189011e035801d010a0fac16491f704aa00dc0088051008e167c2d389e70a52187a028c01d00d6021402d8c0907d600341648255016a06dc13389d900fa01440f4828880fb016c604800d07da0fac0df8999075e0ecc4eb8a0f13d9016e16782d313d1007605a805f017200f4130806b006e010c00883eb0bae019c208805b0c961bcc182974500fa009406a88910d52007203ec03d00be00ac098826f076d016e00a8011016a017c01e800d036e016c189811f05fa309c0b6821c80b701ac00880370bae1044130819500ce02d402f80b903ca00f4021810704ba1ac404180872eea19d444b80150022600c01b83eb00b61e02035c0370086004402485d72b0601ac02f8261053e078c32597b480d75b5cac191c900ce00dc2eb962b002a004405a800d036e01acca5834900fe1f12023c9eb05aa2a3201cc6452b2100de00a8003001a0044477962b00aa00dc0238f111aa6353c78c8efb092200e420e800901e5011e00a8003001a0044477962b00aa00dc03690110506412405a807d02220934023407d802a000c006801111de58ac02a803700da412480886770f4220d4049406d80060054a0393a32031015600180151aaa381ca038e16806f005400688ef006e0a8c1808049008602d41f5805500da375c366804b035e088cb6b81f70ae215dc5e4825f01da01949e2406d802a00dc00688ef036e560c2f680da80ab00540088ac900aa01f401b4055802a00dc00688ef002206dc1f5816d2bb6153459b8213042e178c0584037801a23bc8e4800d11de0054001962b0086004401b80552092381cacf80bc80ab000c00a94072cca417a01bc015000600447888f19051a3b72018c645016100b64428085082209544f285670061008e29f807a803b1bcc347400d803a00dc0068023002a000c008808f1c0e412407980b5048e3ebc0aa8055104620d40f78003005901563d0884325fe123491480b500be046c09780b901d6064c0fc4023802a000c008801d011e00347039049006e010c05a83eb029605e41238c0b086e008c3d09959320a404402f812f024202e40c9819e804700540018011011e10dc82480f3012a0154829802320aa18bc05f4055802a000c008808f1c0e02d421b808b0086019c0e38313020a20d42e8804b00aa40440368097049a089407c83830669025e00a8003011e0044824809381e602d40f7406d8d9a493a02acfa505322d9a006c037003a003402a80150022010c047820f04c202d402f80b9022a01b40e7809502f201be00a80b501c204bc0c9805f01720454130854b041e010c03781d32e8602bc18a834b080a3b34561406f841e008a036c095051601d46fe812101b9015600e800d0a960fac022c11b03d9003600e803707d6003412a80150a9607b40868011011e083c017809313c6003c8dd87a522e2015c036400f802a412c2989044801b00541f5801d016a00440478037041e152c022818d00aa052c0bc922921ea1ea43d088712106025c0068fab110a411496f836d013d003600a801d0022023c10783eb0a96015405a8037008a06340a5817924521ea443887a12106025c0078fa7204a135c096836d21b20034823400f802a0074008808f041e0fac2a58055006e052c0bc92290f5221c404a800f1f3664640118fac801f005400e8011011e083c1f5854b00aa02d401b8045031a052c0bc90f524521ea443887a12106025c3d390c70f4a45c401794830016003c006806f2055003600e8037041e05e41f5854b00aa02540064097802a410c8258fa902e64b7cc8c835101d24132022c055005e02540a781eb017243d408e810d009e011202ac13d260d00de00e91010006005400e808f00223c442a5820f012e00dc00a80031a6e091c7698f0b1e223c24298965b047a20940c691bd029e25a477e403780060054008801d011e3c24788854b1e16134469b80b507d6017c130811b025e07bc05c80e103da08ec0fc8531095221440a58179183246f44008efc803b))) (q (q (ReplayFast.packedGroup 6 0x2c04780d7019a05a46db400b802e001402140098022002c0098009039a3c72004c0010022002c78d803906c60022008c017000a0094009803b014a0994880805911aa03a2005c047002e0024005863f10a6209c0ca93c10065002e00480470c7e21444298819104e618c97040098026001400381cd0181000600180050062641c11680110002001c056801f018100060018047004a0014107990700220024000802b0072134431f84eb30b6214400580330f7609acada80210111000600299070022002414680011a7e3b5c0168ef5007e00a2016c0170022641c00087eb032a3c72014c0b3000600140178017041e00a2000c04709220024000841d102e20d4b854001808e002400084ea80530a7c03f80e2804300f403f8135003203b2008c003008e0024018852f041e0044010815b0156008e89f800c8043005c0028011000e008405c93a3008601f2010c013039900460028003045a00c40088007017a026400fc26b095203bc0644011808e000c00480310a5e056c00687cb251241dc04d82870bae005c002806701aa010a004c003000a083cc838009012e034c039804d00b50026001820f001200140508053003d00260018645045a083cc8380311dce349469480bb0922033c3c9800912a2031420d81370ee20182001c017000a000c0668021012a008c02180110095008e01080290006033403680808043005c00280290042019401180428053008400b8195000600a40588629005a1fac01b402d8506010401687a90fce020a016d54b000500a600180cd0185008600b819500060334c838020800700140498003005a00a406c91d12202017404f853f320e0164065807901be0a3c0434003804a001400b809100060174024809f022a048406d4049808e000c02e8049012614fc00687cb251244bc6fb808723920392027c53f0019000e0238283012600d4024809d0f4220d431f80028093004c049815b02aa027c1048086808f063401240418556005a017c01301b900960098046802f0014130401380be001600280250082005c8dd87a522e2004c9a2805c802f01040128005002e0194854802c802f00bc0128017000a58ac0b2402f804a00bc0ce80492202027a024c041004a001406680812e1a022a020c0052cc64744012802f008200b2012c0052cc6004c027802501ce005c01c80572cb608f4268853103e620b405b879f0e1e012490e88c700c6152c0bb404f804a039c00285d101a209540428b852cc603aa012c0e723a20954042802480830be400b402f80d200b200bc0050ba2598c00980bf23a2067403d80410179004e02b91cb000b004c002990700aa005c088853f005e51bc40e882123861e7c0469421031a013c023402f802e0154016921d0f36470c49085d7005d0156c83806900c6083c016401d816a0072008c01100a9003e008800e8087010c05140f18022047203ac01100e9005600a81d280ff02d403f40b3816a02ca001c00301e503be05a824e800f005400340ed8022005487540eb80224272074c0b5043903960018c0a80f7004400a807a81c7010c46940e1802a26aa06fc01132b901e6008800300f1037605a81e481b7010c06e400d801a072206cc003086d035e00a8e0e81ab00446ea40d380223b8a068c0110821032e008800320a503260068a3a818b003461c40c3802a1532060c0151e2d02fe00a80111e1102f600a8011208d02ee00a8ee48173005470a40af80223f82056c0151e2502a600a9012814f00447f1409f8022000c7f34099802200548214097802a00447ef40938022005400190488123000c0088e06811f00446fe408d801a072a045c0031ff502260088ed2810f000c0088fae8107003416d408180063f4203ec015202d01de0088fc680d70044805406780223ff2032c0031df5017600880032021016e0088fd280a300547e4404b800636fa023c0b5017100e60088f0a806f000c792403380223c3a017c0111df900b600880031e2100ae0088d368047000c6aa4017802e641c008801500d23c2200bc011002a641c784803325e63c4a002c0150006004400680b50026005c107808f1c0e03cc82480e10a6208f4254818d14da28ec06980b903fe01940024017802e567c1d140178022005400b8fdf0ce65f9c03b40178026000c0088015005e1fd43cb92890866005c81285d72091005e0088003002a010c01787f50f2e2064944990d012a4d74aa594cf083e09fcb4c856100720154111901880270054009802f002e03340158feb0fea1e5c94484332a96533c011888480570054015801321ea005c0669837262900ae00a802b002e033400993d10ac2560c016887b1fd500b600680150026484420b90148057005400b80cd002618440a5802f00460264a8c87a90f4a12343ed91712bb603c47e6815b2029008e00a8611012a2a2c0ad91c91355005e0018011016a414c00b8fe30a96412c00780e12c11005e00a8011001a004c90890448027000c0088017033a47442088255010a004c82980790c8e00ac5db40138022005c0ce91d10046414400980f480470044006801723a2021412a80cd004a06cc06c82ab005647dc237802315163f3416b8bf50fc1008e00a8011002e47440428255054e008c4f1402b802a033400b819d23a20bbc3198ff7011a4082012c00d019206943bc8b70802f) (ReplayFast.packedGroup 3 0x1244b3f98531fe215b47e54015801600040088009008e533c3d391c302f6013c070400f8166000a005c00300260822001c0050006004400a80cd0a96002c0a580f108060112005c015001600840008011000a000c0668075001e006a010c00100220014001800b002a033403a801f004201ac298801a80430004004801100160054066807520ee1ea43f380208037046c00d806e8043010431c98d2803f00140098007039a02f200bc009008e14fc011809a802b00940178005001604ac8c781b8801700940028017003e002c00a81a6803f0a2c00440178002002400b800b011e035c6cc80cd051a16b200bc0090002)) (q (ReplayFast.packedGroup 2 0xbc01e8977018e0064013817129b20072000c01f0002002c002800902b6057c00d80a6801b003400a80110002002c002800900ea005c0538077015e00d4268853109f2006e038805a802b007c006c009299e1e9c8e18015003632dc00580470152014429c800c8037005400480010016533c3d390c7002e) (ReplayFast.packedGroup 1 0x4c00185ab0012011c005800d02960004002815b001e53b46d94005801a052c0028007001e059c05c400f8006003c00980050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43325 : (runProg 6 (evenMask 217) (s43325,get4 s43325 0) p43325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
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
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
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
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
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
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h35 h36 h38 h44 h52 h72 h74 h85 h88 h99 h102 h104 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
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
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s43325 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,(R Z7517 u111 111),(R u1 Z3 1)⟩,⟨Z898,(R (R Z4807 u8 8) u72 72),Z898,Z898⟩,⟨Z1644,Z5504,Z1644,Z1644⟩,⟨Z2811,Z6562,Z2811,Z2811⟩⟩,⟨⟨Z187,Z3830,Z187,Z187⟩,⟨(R u24 Z1106 24),(R (R Z4888 u8 8) u72 72),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u121 Z2096 121),Z5811,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2976 121),Z6795,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4408,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u74 Z1350 74),(R Z5128 u36 36),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2359,(R Z6010 u111 111),Z2359,Z2359⟩,⟨Z3204,(R Z6987 u111 111),Z3204,Z3204⟩⟩,⟨⟨Z713,(R (R Z4735 u8 8) u72 72),Z713,Z713⟩,⟨Z1516,Z5372,Z1516,Z1516⟩,⟨(R Z2590 u116 116),Z6162,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3315,Z7296,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,Z7564,(R u65 Z26 65)⟩,⟨Z925,(R (R Z4827 u8 8) u72 72),Z925,Z925⟩,⟨(R (R Z1737 u33 33) u38 38),Z5674,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2853,(R Z6684 u111 111),Z2853,Z2853⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3886,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1138,Z4943,Z1138,Z1138⟩,⟨(R u74 Z2163 74),Z5840,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6846,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z608,Z4528,Z608,Z608⟩,⟨(R u91 Z1389 91),Z5177,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2401,Z6038,Z2401,Z2401⟩,⟨(R Z3260 u111 111),Z7034,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z753,(R (R Z4757 u8 8) u72 72),Z753,Z753⟩,⟨Z1536,Z5392,Z1536,Z1536⟩,⟨(R u52 Z2654 52),Z6296,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3372,Z7350,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,Z7732,(R u65 Z65 65)⟩,⟨(R u91 Z973 91),(R (R Z4854 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1880 37),Z5736,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u104 Z2888 104),Z6725,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z406,(R (R Z4036 u8 8) u72 72),Z406,Z406⟩,⟨Z1194,Z5021,Z1194,Z1194⟩,⟨(R u44 Z2235 44),Z5866,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z3136 121),Z6891,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4600,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1424 91),Z5214,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2451,Z6089,Z2451,Z2451⟩,⟨Z3277,Z7079,Z3277,Z3277⟩⟩,⟨⟨Z793,(R (R Z4775 u8 8) u72 72),Z793,Z793⟩,⟨Z1553,Z5412,Z1553,Z1553⟩,⟨(R u101 Z2732 101),Z6358,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3449,Z7396,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,Z7842,(R u65 Z116 65)⟩,⟨(R (R Z1040 u88 88) u116 116),(R (R Z4870 u8 8) u72 72),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u37 Z1974 37),(R Z5775 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2941 121),Z6765,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z500 74),Z4168,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1254,Z5081,Z1254,Z1254⟩,⟨(R u101 Z2322 101),Z5965,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3180,Z6935,Z3180,Z3180⟩⟩,⟨⟨(R Z694 u10 10),Z4668,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u85 Z1487 85),Z5338,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2541,Z6112,Z2541,Z2541⟩,⟨Z3298,Z7131,Z3298,Z3298⟩⟩,⟨⟨Z822,(R (R Z4791 u8 8) u72 72),Z822,Z822⟩,⟨(R u91 Z1591 91),(R Z5464 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2780,(R Z6516 u111 111),Z2780,Z2780⟩,⟨Z3546,(R Z7448 u111 111),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3601,Z7525,(R u1 Z8 1)⟩,⟨Z906,(R (R Z4811 u8 8) u72 72),Z906,Z906⟩,⟨(R Z1654 u88 88),(R Z5548 u36 36),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2824,(R Z6654 u111 111),Z2824,Z2824⟩⟩,⟨⟨Z191,Z3854,Z191,Z191⟩,⟨(R u24 Z1110 24),(R (R Z4895 u8 8) u72 72),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u121 Z2109 121),Z5818,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2980 121),Z6803,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4436,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1355,(R Z5151 u36 36),Z1355,Z1355⟩,⟨Z2367,Z6019,Z2367,Z2367⟩,⟨Z3208,Z6995,Z3208,Z3208⟩⟩,⟨⟨Z717,(R (R Z4742 u8 8) u72 72),Z717,Z717⟩,⟨Z1521,(R Z5378 u36 36),Z1521,Z1521⟩,⟨Z2594,Z6234,Z2594,Z2594⟩,⟨Z3321,Z7304,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,Z7694,(R u65 Z33 65)⟩,⟨Z931,(R (R Z4840 u8 8) u72 72),Z931,Z931⟩,⟨(R Z1760 u102 102),Z5705,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2859,Z6702,Z2859,Z2859⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z3976 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1147 u88 88),Z4951,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 (R u35 Z2175 35) 44),Z5846,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,⟨Z3091,Z6872,Z3091,Z3091⟩⟩,⟨⟨Z621,Z4548,Z621,Z621⟩,⟨(R u91 Z1393 91),Z5183,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2406,Z6043,Z2406,Z2406⟩,⟨Z3265,Z7057,Z3265,Z3265⟩⟩,⟨⟨Z764,(R (R Z4761 u8 8) u72 72),Z764,Z764⟩,⟨Z1540,Z5397,Z1540,Z1540⟩,⟨(R u52 Z2662 52),Z6308,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3378,(R Z7357 u111 111),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3746,Z7758,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z982 91),(R (R Z4858 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1895 101),Z5749,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2929 57),Z6730,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4084 u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u24 Z1206 24),Z5033,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5871,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z3143 121),Z6899,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4621,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1428 91),(R Z5270 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2477,Z6093,Z2477,Z2477⟩,⟨Z3281,Z7085,Z3281,Z3281⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4779 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1560 27),Z5416,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2740 101),(R Z6382 u111 111),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3469,Z7405,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3810,Z7852,(R Z139 u99 99)⟩,⟨(R u85 Z1072 85),(R (R Z4874 u8 8) u72 72),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u104 Z2042 104),(R Z5783 u36 36),(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u121 Z2945 121),(R Z6774 u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z507 74),Z4232,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5085,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2333,Z5970,Z2333,Z2333⟩,⟨Z3192,Z6943,Z3192,Z3192⟩⟩,⟨⟨Z701,Z4684,Z701,Z701⟩,⟨Z1501,Z5354,Z1501,Z1501⟩,⟨(R u52 Z2554 52),Z6126,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3302,Z7136,Z3302,Z3302⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4795 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1598 91),(R Z5470 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2786,Z6526,Z2786,Z2786⟩,⟨Z3551,(R Z7474 u111 111),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,Z7530,(R u1 Z13 1)⟩,⟨Z911,(R (R (R Z4816 u8 8) u36 36) u72 72),Z911,Z911⟩,⟨(R Z1658 u88 88),(R Z5588 u36 36),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2834,Z6665,Z2834,Z2834⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3873,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1114,(R (R Z4900 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u44 Z2128 44),Z5822,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2999,Z6833,Z2999,Z2999⟩⟩,⟨⟨(R u44 Z583 44),Z4472,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1380 91),(R Z5155 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2376 u102 102),Z6023,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3219,Z7000,Z3219,Z3219⟩⟩,⟨⟨Z728,(R (R Z4746 u8 8) u72 72),Z728,Z728⟩,⟨Z1528,Z5382,Z1528,Z1528⟩,⟨(R Z2642 u116 116),Z6252,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3339,Z7314,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,Z7720,(R u1 Z38 1)⟩,⟨Z935,(R (R Z4845 u8 8) u72 72),Z935,Z935⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),(R Z5715 u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,⟨(R u52 Z2864 52),Z6710,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z3996 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u24 Z1157 24),(R Z5002 u36 36),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R (R Z2220 u99 99) u108 108),Z5850,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z6877 u111 111),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z644,(R Z4568 u36 36),Z644,Z644⟩,⟨(R u27 Z1399 27),Z5189,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2436 44),Z6058,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3269,Z7065,Z3269,Z3269⟩⟩,⟨⟨(R Z774 u111 111),(R (R Z4765 u8 8) u72 72),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1544,Z5401,Z1544,Z1544⟩,⟨(R u52 (R Z2672 u36 36) 52),Z6328,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,⟨Z3385,(R Z7383 u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3752,Z7766,(R u1 Z89 1)⟩,⟨(R u52 Z1005 52),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1901 101),(R Z5761 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2933 121),Z6737,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4100,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u24 Z1214 24),Z5066,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u37 Z2278 37),Z5942,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3155,Z6921,Z3155,Z3155⟩⟩,⟨⟨Z675,Z4633,Z675,Z675⟩,⟨Z1447,Z5320,Z1447,Z1447⟩,⟨(R u57 Z2490 57),Z6098,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3288,Z7093,Z3288,Z3288⟩⟩,⟨⟨Z806,(R (R Z4783 u8 8) u72 72),Z806,Z806⟩,⟨(R u27 Z1570 27),Z5432,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2753,Z6398,Z2753,Z2753⟩,⟨Z3475,Z7410,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3816,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1081 85),(R (R Z4879 u8 8) u72 72),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u104 (R Z2058 u102 102) 104),Z5793,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R u57 Z2951 57),Z6779,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z511 74),Z4288,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5092 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2348,Z5975,Z2348,Z2348⟩,⟨Z3196,Z6949,Z3196,Z3196⟩⟩,⟨⟨Z705,Z4712,Z705,Z705⟩,⟨Z1506,(R Z5363 u36 36),Z1506,Z1506⟩,⟨Z2574,Z6132,Z2574,Z2574⟩,⟨Z3306,Z7162,Z3306,Z3306⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4799 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u24 Z1621 24),Z5485,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2794,Z6548,Z2794,Z2794⟩,⟨Z3570,(R Z7480 u111 111),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z7556,(R u65 Z21 65)⟩,⟨Z920,(R (R Z4823 u8 8) u72 72),Z920,Z920⟩,⟨Z1712,Z5625,Z1712,Z1712⟩,⟨Z2840,(R Z6678 u111 111),Z2840,Z2840⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3880,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1128 85),Z4906,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u74 Z2152 74),Z5834,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6838,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z596,Z4504,Z596,Z596⟩,⟨(R u91 Z1384 91),Z5171,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2381 u102 102),Z6029,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3246,Z7026,Z3246,Z3246⟩⟩,⟨⟨Z747,(R (R Z4752 u8 8) u72 72),Z747,Z747⟩,⟨Z1532,Z5387,Z1532,Z1532⟩,⟨(R u52 Z2648 52),Z6284,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3353,Z7319,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R Z7725 u111 111),(R u1 Z45 1)⟩,⟨(R u91 Z964 91),(R (R Z4850 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5728,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u52 (R u24 Z2872 24) 52),Z6716,(R u52 (R u24 Z2872 24) 52),(R u52 (R u24 Z2872 24) 52)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R (R Z4020 u8 8) u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1188 85),(R Z5013 u36 36),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2227 44),Z5857,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z3110 57),Z6885,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z654,(R Z4584 u36 36),Z654,Z654⟩,⟨(R u27 Z1404 27),Z5199,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2442 44),Z6078,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3273,Z7071,Z3273,Z3273⟩⟩,⟨⟨Z778,(R (R Z4769 u8 8) u72 72),Z778,Z778⟩,⟨Z1549,Z5405,Z1549,Z1549⟩,⟨(R u37 Z2706 37),Z6341,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3441,(R Z7389 u111 111),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3757,(R Z7835 u111 111),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1029,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1029,Z1029⟩,⟨(R u37 (R u35 Z1970 35) 37),(R Z5767 u36 36),(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u121 Z2937 121),Z6745,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z496 74),Z4148,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5076,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u101 Z2307 101),Z5955,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3173,Z6929,Z3173,Z3173⟩⟩,⟨⟨Z685,Z4652,Z685,Z685⟩,⟨Z1476,Z5325,Z1476,Z1476⟩,⟨(R u121 Z2523 121),Z6107,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3293,(R Z7123 u111 111),Z3293,Z3293⟩⟩,⟨⟨Z813,(R (R Z4787 u8 8) u72 72),Z813,Z813⟩,⟨(R u91 Z1584 91),Z5456,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2776 u38 38),Z6512,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3493,Z7441,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z175,Z3821,Z175,Z175⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4884 u8 8) u72 72),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z5800,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u57 Z2956 57),(R Z6788 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4348,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1330 u10 10),Z5100,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2354 u38 38),Z5990,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3200,Z6957,Z3200,Z3200⟩⟩,⟨⟨(R u74 Z709 74),Z4728,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1511,Z5367,Z1511,Z1511⟩,⟨Z2586,Z6157,Z2586,Z2586⟩,⟨Z3310,Z7170,Z3310,Z3310⟩⟩,⟨⟨(R u65 Z872 65),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1629,Z5491,Z1629,Z1629⟩,⟨(R Z2803 u102 102),Z6558,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3577,Z7487,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z7519,(R u1 Z4 1)⟩,⟨Z901,(R (R Z4808 u8 8) u72 72),Z901,Z901⟩,⟨Z1648,Z5506,Z1648,Z1648⟩,⟨Z2815,Z6564,Z2815,Z2815⟩⟩,⟨⟨(R Z188 u72 72),Z3835,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 Z1107 24),(R (R Z4890 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u121 Z2100 121),Z5814,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2977 121),Z6796,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4412,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1351,Z5134,Z1351,Z1351⟩,⟨Z2361,(R Z6012 u111 111),Z2361,Z2361⟩,⟨Z3205,Z6989,Z3205,Z3205⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4736 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1518,(R Z5374 u36 36),Z1518,Z1518⟩,⟨(R Z2591 u116 116),Z6164,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3316,Z7297,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,Z7565,(R u65 Z27 65)⟩,⟨Z927,(R (R Z4832 u8 8) u72 72),Z927,Z927⟩,⟨Z1752,Z5675,Z1752,Z1752⟩,⟨Z2855,(R Z6686 u111 111),Z2855,Z2855⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3887,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1139,Z4944,Z1139,Z1139⟩,⟨(R Z2164 u108 108),Z5841,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u52 (R u44 Z3066 44) 52),Z6847,(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩,⟨⟨(R Z616 u108 108),Z4536,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1390 91),Z5179,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2403,Z6040,Z2403,Z2403⟩,⟨(R Z3262 u111 111),Z7035,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z755,(R (R (R Z4758 u8 8) u36 36) u72 72),Z755,Z755⟩,⟨Z1537,Z5393,Z1537,Z1537⟩,⟨(R u52 Z2656 52),Z6305,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3373,Z7351,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3742,(R Z7754 u111 111),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z977 91),(R (R Z4855 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1885 37),Z5737,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u104 Z2893 104),(R Z6726 u111 111),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4040 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1199 u88 88),Z5022,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2236 44),Z5868,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z3137 121),Z6895,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4608,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1425 91),Z5215,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2454 44),Z6090,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3278,Z7080,Z3278,Z3278⟩⟩,⟨⟨Z796,(R (R Z4776 u8 8) u72 72),Z796,Z796⟩,⟨(R u27 Z1554 27),Z5413,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2734 101),Z6362,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3456,Z7397,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R Z7846 u111 111),(R u65 Z117 65)⟩,⟨(R (R Z1041 u88 88) u116 116),(R (R Z4871 u8 8) u72 72),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5776 u36 36),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2942 121),Z6768,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4176,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5082,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2325 u111 111),Z5966,(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨Z3181,Z6936,Z3181,Z3181⟩⟩,⟨⟨(R u74 Z698 74),Z4672,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u85 Z1493 85),Z5340,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u52 Z2542 52),Z6113,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3299,(R Z7132 u111 111),Z3299,Z3299⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4792 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1592 91),(R Z5465 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2781,Z6522,Z2781,Z2781⟩,⟨Z3547,Z7450,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3602,(R Z7526 u111 111),(R u1 Z9 1)⟩,⟨Z908,(R (R Z4812 u8 8) u72 72),Z908,Z908⟩,⟨Z1655,Z5577,Z1655,Z1655⟩,⟨Z2827,(R Z6656 u111 111),Z2827,Z2827⟩⟩,⟨⟨(R Z192 u72 72),Z3861,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u24 Z1111 24),(R (R Z4896 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2112,Z5819,Z2112,Z2112⟩,⟨(R u121 Z2981 121),Z6804,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z560,Z4440,Z560,Z560⟩,⟨(R u27 Z1377 27),(R Z5152 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2368,Z6020,Z2368,Z2368⟩,⟨Z3209,(R Z6996 u111 111),Z3209,Z3209⟩⟩,⟨⟨Z721,(R (R Z4743 u8 8) u72 72),Z721,Z721⟩,⟨Z1524,(R Z5379 u36 36),Z1524,Z1524⟩,⟨(R u52 (R u35 Z2600 35) 52),Z6236,(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩,⟨Z3322,Z7305,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3649,Z7695,(R (R u65 Z34 65) u69 69)⟩,⟨Z932,(R (R Z4842 u8 8) u72 72),Z932,Z932⟩,⟨(R Z1761 u102 102),(R Z5709 u36 36),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u52 Z2860 52),Z6703,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z300,(R (R Z3980 u8 8) u72 72),Z300,Z300⟩,⟨Z1148,Z4957,Z1148,Z1148⟩,⟨(R u44 (R u35 Z2179 35) 44),Z5847,(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,⟨(R (R Z3099 u108 108) u116 116),Z6873,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z640,Z4552,Z640,Z640⟩,⟨Z1394,Z5184,Z1394,Z1394⟩,⟨Z2407,Z6044,Z2407,Z2407⟩,⟨Z3266,Z7058,Z3266,Z3266⟩⟩,⟨⟨Z771,(R (R Z4762 u8 8) u72 72),Z771,Z771⟩,⟨Z1541,Z5398,Z1541,Z1541⟩,⟨(R u52 Z2665 52),Z6310,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3380,Z7359,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3747,(R Z7760 u111 111),(R u74 (R u65 Z70 65) 74)⟩,⟨Z989,(R (R (R Z4859 u8 8) u36 36) u72 72),Z989,Z989⟩,⟨(R u101 Z1896 101),Z5750,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2930 121),Z6732,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4088,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u24 Z1208 24),Z5039,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5872,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z3144 121),Z6900,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z671,Z4624,Z671,Z671⟩,⟨(R u91 Z1429 91),Z5279,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u104 Z2481 104),Z6094,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3282,Z7089,Z3282,Z3282⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4780 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1564 27),Z5417,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6390,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3470,(R Z7406 u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z141,Z3811,Z141,Z141⟩,⟨(R u85 Z1073 85),(R (R Z4875 u8 8) u72 72),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u104 Z2043 104),(R Z5784 u36 36),(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨Z2946,Z6776,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z508 74),Z4240,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5086,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2341,Z5972,Z2341,Z2341⟩,⟨Z3193,Z6944,Z3193,Z3193⟩⟩,⟨⟨(R u74 Z702 74),Z4696,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1502,Z5355,Z1502,Z1502⟩,⟨(R u52 Z2557 52),Z6129,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3303,(R Z7158 u111 111),Z3303,Z3303⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4796 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1606,Z5473,Z1606,Z1606⟩,⟨Z2788,Z6530,Z2788,Z2788⟩,⟨Z3563,Z7476,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R Z7552 u111 111),(R u1 Z15 1)⟩,⟨Z913,(R (R Z4819 u8 8) u72 72),Z913,Z913⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5596,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2836,Z6666,Z2836,Z2836⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3874,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1115,(R (R Z4901 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u44 Z2129 44),Z5828,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6834 u111 111),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4476 u36 36),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1381 91),Z5159,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2377 u102 102),Z6024,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3233,(R Z7022 u111 111),Z3233,Z3233⟩⟩,⟨⟨Z733,(R (R Z4747 u8 8) u72 72),Z733,Z733⟩,⟨Z1529,Z5383,Z1529,Z1529⟩,⟨(R (R Z2644 u99 99) u116 116),Z6256,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3341,(R Z7315 u111 111),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,Z7721,(R u1 Z39 1)⟩,⟨(R u27 Z941 27),(R (R Z4846 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),Z5720,(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,⟨(R u52 (R u24 Z2866 24) 52),Z6712,(R u52 (R u24 Z2866 24) 52),(R u52 (R u24 Z2866 24) 52)⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4008 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u24 Z1158 24),Z5008,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),Z5851,(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,⟨(R (R Z3103 u108 108) u116 116),Z6881,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z647,(R Z4572 u36 36),Z647,Z647⟩,⟨(R u27 Z1400 27),Z5190,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2438,Z6060,Z2438,Z2438⟩,⟨Z3270,Z7066,Z3270,Z3270⟩⟩,⟨⟨(R Z775 u111 111),(R (R Z4766 u8 8) u72 72),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1546,Z5402,Z1546,Z1546⟩,⟨(R u52 (R Z2673 u36 36) 52),(R Z6332 u111 111),(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,⟨Z3386,Z7385,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3753,Z7767,(R u1 Z90 1)⟩,⟨(R u52 (R u24 Z1007 24) 52),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u52 (R u24 Z1007 24) 52),(R u52 (R u24 Z1007 24) 52)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R Z5763 u36 36),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R u121 Z2934 121),Z6738,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z489 74),Z4104,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u24 Z1216 24),Z5067,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u37 Z2281 37),Z5946,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3158,Z6922,Z3158,Z3158⟩⟩,⟨⟨Z679,Z4636,Z679,Z679⟩,⟨(R Z1469 u21 21),Z5321,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u57 Z2499 57),Z6099,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3289,Z7094,Z3289,Z3289⟩⟩,⟨⟨Z807,(R (R Z4784 u8 8) u72 72),Z807,Z807⟩,⟨(R u27 Z1571 27),Z5441,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2768,Z6494,Z2768,Z2768⟩,⟨Z3488,Z7434,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3817,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u85 Z1083 85),(R (R Z4880 u8 8) u72 72),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z5796,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u57 Z2952 57),Z6782,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4292,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1307,Z5094,Z1307,Z1307⟩,⟨(R Z2350 u38 38),Z5976,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3197,Z6953,Z3197,Z3197⟩⟩,⟨⟨Z706,Z4716,Z706,Z706⟩,⟨Z1507,Z5364,Z1507,Z1507⟩,⟨Z2577,Z6148,Z2577,Z2577⟩,⟨Z3307,(R Z7164 u111 111),Z3307,Z3307⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4800 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1622,Z5486,Z1622,Z1622⟩,⟨Z2797,(R Z6550 u111 111),Z2797,Z2797⟩,⟨Z3572,(R Z7481 u111 111),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7558 u111 111),(R u65 Z22 65)⟩,⟨Z921,(R (R Z4824 u8 8) u72 72),Z921,Z921⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z5661,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨Z2841,(R Z6680 u111 111),Z2841,Z2841⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3881,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1129 85),Z4937,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2160,Z5835,Z2160,Z2160⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6842,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z602 74),(R Z4516 u36 36),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1385 91),Z5172,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2388,Z6030,Z2388,Z2388⟩,⟨Z3252,(R Z7028 u111 111),Z3252,Z3252⟩⟩,⟨⟨Z749,(R (R Z4753 u8 8) u72 72),Z749,Z749⟩,⟨Z1533,Z5388,Z1533,Z1533⟩,⟨(R u52 Z2649 52),Z6285,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3355,Z7343,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,(R Z7726 u111 111),(R u65 Z62 65)⟩,⟨(R u91 Z967 91),(R (R Z4851 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 Z1857 104),Z5733,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u24 Z2874 24),Z6717,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R (R Z4024 u8 8) u72 72),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1189 85),(R Z5014 u36 36),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 Z2229 44),Z5858,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z3112 57),Z6886,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z656,(R Z4588 u36 36),Z656,Z656⟩,⟨(R u91 Z1421 91),Z5207,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2445,Z6080,Z2445,Z2445⟩,⟨Z3274,Z7072,Z3274,Z3274⟩⟩,⟨⟨Z780,(R (R Z4770 u8 8) u72 72),Z780,Z780⟩,⟨Z1550,Z5408,Z1550,Z1550⟩,⟨(R u37 Z2708 37),Z6344,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3443,(R Z7390 u111 111),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3763,(R Z7836 u111 111),(R u35 (R u1 Z103 1) 35)⟩,⟨(R Z1036 u88 88),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 (R u35 Z1971 35) 37),(R Z5771 u36 36),(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u121 Z2938 121),Z6746,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4152 u36 36),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u24 (R Z1225 u8 8) 24),(R Z5078 u36 36),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u101 Z2310 101),Z5956,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3174,Z6930,Z3174,Z3174⟩⟩,⟨⟨Z686,Z4656,Z686,Z686⟩,⟨(R u85 Z1481 85),Z5326,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u121 Z2525 121),Z6109,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3294,Z7125,Z3294,Z3294⟩⟩,⟨⟨Z815,(R (R Z4788 u8 8) u72 72),Z815,Z815⟩,⟨(R u91 Z1585 91),Z5460,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2777 u38 38),(R Z6513 u111 111),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3495,Z7442,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z176,Z3823,Z176,Z176⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4885 u8 8) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u57 Z2067 57),Z5805,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2973 121),Z6790,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4352,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1344,Z5101,Z1344,Z1344⟩,⟨(R Z2355 u38 38),Z5992,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3201,Z6958,Z3201,Z3201⟩⟩,⟨⟨(R u74 Z710 74),Z4732,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1512,Z5369,Z1512,Z1512⟩,⟨Z2587,Z6158,Z2587,Z2587⟩,⟨Z3311,Z7171,Z3311,Z3311⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4804 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1635,Z5493,Z1635,Z1635⟩,⟨(R Z2804 u102 102),Z6559,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3579,Z7488,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,Z7520,(R u1 Z5 1)⟩,⟨Z904,(R (R Z4809 u8 8) u72 72),Z904,Z904⟩,⟨Z1651,(R Z5545 u36 36),Z1651,Z1651⟩,⟨Z2817,Z6566,Z2817,Z2817⟩⟩,⟨⟨(R Z189 u72 72),Z3837,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u24 Z1108 24),(R (R Z4891 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u121 Z2102 121),Z5816,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2978 121),Z6800,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4416,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u74 Z1352 74),Z5135,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2362,Z6017,Z2362,Z2362⟩,⟨Z3206,Z6990,Z3206,Z3206⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4740 u8 8) u72 72),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1519,(R Z5376 u36 36),Z1519,Z1519⟩,⟨Z2592,Z6166,Z2592,Z2592⟩,⟨Z3317,Z7301,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,Z7691,(R u65 Z31 65)⟩,⟨Z929,(R (R Z4836 u8 8) u72 72),Z929,Z929⟩,⟨Z1753,Z5677,Z1753,Z1753⟩,⟨Z2856,(R Z6688 u111 111),Z2856,Z2856⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3890,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1140,Z4945,Z1140,Z1140⟩,⟨Z2170,Z5844,Z2170,Z2170⟩,⟨(R u52 (R u44 Z3069 44) 52),(R Z6869 u111 111),(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨Z618,Z4540,Z618,Z618⟩,⟨(R u91 Z1391 91),Z5180,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2404,Z6041,Z2404,Z2404⟩,⟨(R Z3263 u111 111),Z7036,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z758,(R (R Z4759 u8 8) u72 72),Z758,Z758⟩,⟨Z1538,Z5394,Z1538,Z1538⟩,⟨(R u52 Z2658 52),Z6306,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3375,Z7352,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3743,Z7756,(R u65 Z67 65)⟩,⟨(R u91 Z979 91),(R (R Z4856 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5747,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u104 Z2899 104),Z6728,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4044 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u24 Z1202 24),Z5026,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2239 44),Z5869,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z3138 121),(R Z6896 u111 111),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4612,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1426 91),Z5216,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u104 Z2475 104),Z6091,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3279,Z7081,Z3279,Z3279⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4777 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1558 27),Z5414,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6378,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3458,Z7400,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R Z7847 u111 111),(R u65 Z125 65)⟩,⟨(R u85 Z1069 85),(R (R Z4872 u8 8) u72 72),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5779 u36 36),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2943 121),Z6769,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4180,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5083,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2329,Z5967,Z2329,Z2329⟩,⟨Z3186,Z6940,Z3186,Z3186⟩⟩,⟨⟨Z699,Z4676,Z699,Z699⟩,⟨Z1496,Z5347,Z1496,Z1496⟩,⟨(R u52 Z2552 52),Z6114,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3300,Z7134,Z3300,Z3300⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4793 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1596 91),(R Z5468 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2783,Z6524,Z2783,Z2783⟩,⟨Z3548,Z7451,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3603,Z7528,(R u1 Z10 1)⟩,⟨Z909,(R (R Z4814 u8 8) u72 72),Z909,Z909⟩,⟨(R Z1656 u88 88),Z5584,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2829,Z6662,Z2829,Z2829⟩⟩,⟨⟨(R Z193 u72 72),Z3866,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1112,(R (R Z4898 u8 8) u72 72),Z1112,Z1112⟩,⟨Z2117,Z5820,Z2117,Z2117⟩,⟨(R u121 Z2982 121),Z6805,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z565,Z4456,Z565,Z565⟩,⟨(R u91 Z1378 91),(R Z5153 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2371,Z6021,Z2371,Z2371⟩,⟨Z3210,Z6998,Z3210,Z3210⟩⟩,⟨⟨Z724,(R (R Z4744 u8 8) u72 72),Z724,Z724⟩,⟨Z1525,(R Z5380 u36 36),Z1525,Z1525⟩,⟨(R u52 (R u35 Z2604 35) 52),Z6238,(R u52 (R u35 Z2604 35) 52),(R u52 (R u35 Z2604 35) 52)⟩,⟨Z3326,Z7306,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z7696,Z35⟩,⟨Z933,(R (R Z4843 u8 8) u72 72),Z933,Z933⟩,⟨Z1762,(R Z5710 u36 36),Z1762,Z1762⟩,⟨Z2861,Z6704,Z2861,Z2861⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z3988 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u24 Z1154 24),Z4958,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),Z5848,(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,⟨(R Z3100 u116 116),(R Z6875 u111 111),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z642,(R Z4556 u36 36),Z642,Z642⟩,⟨(R u27 Z1395 27),Z5187,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2408,Z6046,Z2408,Z2408⟩,⟨Z3267,Z7062,Z3267,Z3267⟩⟩,⟨⟨(R Z772 u111 111),(R (R Z4763 u8 8) u72 72),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1542,Z5399,Z1542,Z1542⟩,⟨(R u52 (R Z2668 u36 36) 52),Z6312,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,⟨Z3382,Z7360,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3749,(R Z7761 u111 111),(R u65 Z71 65)⟩,⟨(R u24 Z1001 24),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1898 101),Z5751,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2931 121),Z6733,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4092,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 Z1210 24),Z5052,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5874,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z3149 121),Z6917,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z673,Z4628,Z673,Z673⟩,⟨(R u91 Z1430 91),Z5282,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2484 u108 108) u111 111),Z6096,(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,⟨Z3283,(R Z7090 u111 111),Z3283,Z3283⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4781 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1565 27),(R Z5421 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6393,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3472,Z7408,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3813,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1077 85),(R (R Z4876 u8 8) u72 72),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u104 Z2045 104),(R Z5786 u36 36),(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u57 Z2947 57),Z6777,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z509 74),Z4244,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5087,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2342,Z5973,Z2342,Z2342⟩,⟨Z3194,Z6945,Z3194,Z3194⟩⟩,⟨⟨(R u74 Z703 74),Z4700,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1504,Z5358,Z1504,Z1504⟩,⟨Z2560,Z6130,Z2560,Z2560⟩,⟨Z3304,Z7160,Z3304,Z3304⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4797 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u24 Z1614 24),Z5478,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2790,Z6532,Z2790,Z2790⟩,⟨Z3564,Z7477,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3620,Z7554,(R (R u1 Z18 1) u33 33)⟩,⟨Z916,(R (R Z4821 u8 8) u72 72),Z916,Z916⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5606,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2837,Z6668,Z2837,Z2837⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R u85 Z1126 85),(R (R Z4902 u8 8) u72 72),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2148,Z5832,Z2148,Z2148⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6836,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z592 74),Z4480,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1382 91),Z5162,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2379 u102 102),Z6026,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3234,Z7024,Z3234,Z3234⟩⟩,⟨⟨Z739,(R (R Z4748 u8 8) u72 72),Z739,Z739⟩,⟨Z1530,Z5385,Z1530,Z1530⟩,⟨(R (R Z2645 u99 99) u116 116),Z6272,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3351,Z7317,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,Z7722,(R u1 Z41 1)⟩,⟨(R u27 Z945 27),(R (R Z4847 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z5725,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,⟨(R u24 Z2868 24),Z6713,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨Z343,(R (R (R Z4012 u8 8) u36 36) u72 72),Z343,Z343⟩,⟨(R u85 Z1186 85),Z5009,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2224 44),Z5853,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3105,Z6882,Z3105,Z3105⟩⟩,⟨⟨Z648,(R Z4576 u36 36),Z648,Z648⟩,⟨(R u27 Z1401 27),Z5191,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2439,Z6062,Z2439,Z2439⟩,⟨Z3271,Z7067,Z3271,Z3271⟩⟩,⟨⟨(R Z776 u111 111),(R (R Z4767 u8 8) u72 72),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1547,Z5403,Z1547,Z1547⟩,⟨Z2700,Z6338,Z2700,Z2700⟩,⟨Z3388,Z7386,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3754,Z7768,(R u1 Z91 1)⟩,⟨(R u52 (R u24 Z1008 24) 52),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨Z1958,(R Z5764 u36 36),Z1958,Z1958⟩,⟨(R u121 Z2935 121),Z6742,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z492 74),Z4108,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u24 Z1219 24),Z5072,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u37 Z2285 37),Z5953,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3166,Z6926,Z3166,Z3166⟩⟩,⟨⟨Z680,Z4640,Z680,Z680⟩,⟨Z1470,Z5323,Z1470,Z1470⟩,⟨(R u121 Z2516 121),Z6100,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3290,Z7118,Z3290,Z3290⟩⟩,⟨⟨Z809,(R (R Z4785 u8 8) u72 72),Z809,Z809⟩,⟨(R u27 Z1572 27),Z5443,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2771,Z6496,Z2771,Z2771⟩,⟨Z3489,Z7438,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3818,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4882 u8 8) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u104 (R (R Z2060 u72 72) u102 102) 104),Z5797,(R u104 (R (R Z2060 u72 72) u102 102) 104),(R u104 (R (R Z2060 u72 72) u102 102) 104)⟩,⟨(R u57 Z2953 57),Z6783,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4300,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1328 u10 10),Z5095,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2351 u38 38),Z5986,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3198,(R Z6954 u111 111),Z3198,Z3198⟩⟩,⟨⟨Z707,Z4720,Z707,Z707⟩,⟨Z1509,Z5365,Z1509,Z1509⟩,⟨Z2584,(R Z6150 u111 111),Z2584,Z2584⟩,⟨Z3308,(R Z7165 u111 111),Z3308,Z3308⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4801 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u24 Z1623 24),Z5487,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R Z2800 u102 102),(R Z6552 u111 111),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3574,(R Z7482 u111 111),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7559 u111 111),(R u65 Z23 65)⟩,⟨Z922,(R (R Z4825 u8 8) u72 72),Z922,Z922⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z5663 u36 36),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨Z2842,(R Z6681 u111 111),Z2842,Z2842⟩⟩,⟨⟨(R Z272 u38 38),Z3882,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1130 85),Z4939,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u74 Z2161 74),Z5837,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6843 u111 111),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z603 74),Z4520,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1387 91),Z5175,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2389,Z6031,Z2389,Z2389⟩,⟨(R Z3258 u111 111),(R Z7029 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z751,(R (R Z4754 u8 8) u72 72),Z751,Z751⟩,⟨Z1534,Z5389,Z1534,Z1534⟩,⟨(R u52 Z2651 52),Z6290,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3357,Z7347,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3725,Z7730,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z970 91),(R (R Z4852 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z5734,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R u52 (R u24 Z2877 24) 52),Z6720,(R u52 (R u24 Z2877 24) 52),(R u52 (R u24 Z2877 24) 52)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R (R Z4028 u8 8) u72 72),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1190 85),(R Z5016 u36 36),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 Z2230 44),Z5863,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z3118 57),Z6887,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z657,Z4592,Z657,Z657⟩,⟨(R u91 Z1422 91),Z5211,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2447 44),(R Z6082 u111 111),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3275,Z7076,Z3275,Z3275⟩⟩,⟨⟨Z783,(R (R Z4773 u8 8) u72 72),Z783,Z783⟩,⟨Z1551,Z5409,Z1551,Z1551⟩,⟨(R Z2722 u21 21),Z6346,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3445,(R Z7391 u111 111),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3793,Z7840,(R u35 (R u1 Z104 1) 35)⟩,⟨(R (R Z1037 u88 88) u116 116),(R (R Z4868 u8 8) u72 72),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u37 Z1972 37),(R Z5772 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2939 121),Z6747,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4156,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5079,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u101 Z2311 101),Z5958,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3175,Z6931,Z3175,Z3175⟩⟩,⟨⟨Z687,Z4660,Z687,Z687⟩,⟨(R u85 Z1482 85),Z5331,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u121 Z2529 121),Z6110,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3296,Z7126,Z3296,Z3296⟩⟩,⟨⟨Z816,(R (R (R Z4789 u8 8) u36 36) u72 72),Z816,Z816⟩,⟨(R u91 Z1586 91),Z5462,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2778 u38 38),(R Z6514 u111 111),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3496,Z7443,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z177,Z3824,Z177,Z177⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4886 u8 8) u72 72),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z2086 u33 33),Z5807,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u121 Z2974 121),Z6791,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4356,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u74 Z1345 74),Z5111,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2356,Z6006,Z2356,Z2356⟩,⟨Z3202,Z6982,Z3202,Z3202⟩⟩,⟨⟨Z711,(R (R Z4733 u8 8) u72 72),Z711,Z711⟩,⟨Z1513,Z5370,Z1513,Z1513⟩,⟨(R Z2588 u116 116),Z6159,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3312,Z7172,Z3312,Z3312⟩⟩,⟨⟨Z883,(R (R Z4805 u8 8) u72 72),Z883,Z883⟩,⟨Z1636,Z5498,Z1636,Z1636⟩,⟨(R Z2805 u102 102),Z6560,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3589,Z7512,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3598,Z7521,(R u1 Z6 1)⟩,⟨Z905,(R (R Z4810 u8 8) u72 72),Z905,Z905⟩,⟨(R Z1653 u88 88),(R Z5546 u36 36),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2823,Z6568,Z2823,Z2823⟩⟩,⟨⟨(R Z190 u72 72),Z3841,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1109 24),(R (R Z4894 u8 8) u72 72),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u121 Z2106 121),Z5817,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2979 121),(R Z6801 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4428,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u74 Z1353 74),Z5147,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2365,Z6018,Z2365,Z2365⟩,⟨Z3207,Z6991,Z3207,Z3207⟩⟩,⟨⟨(R u74 Z716 74),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1520,(R Z5377 u36 36),Z1520,Z1520⟩,⟨(R Z2593 u116 116),Z6168,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3319,(R Z7302 u111 111),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R Z7692 u111 111),(R u65 Z32 65)⟩,⟨Z930,(R (R Z4838 u8 8) u72 72),Z930,Z930⟩,⟨(R Z1759 u102 102),Z5678,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2858,Z6701,Z2858,Z2858⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3891,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1141,Z4950,Z1141,Z1141⟩,⟨(R u44 (R u35 Z2172 35) 44),Z5845,(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,⟨(R u52 (R u44 Z3072 44) 52),Z6871,(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩,⟨⟨Z619,Z4544,Z619,Z619⟩,⟨(R u91 Z1392 91),Z5181,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2405,Z6042,Z2405,Z2405⟩,⟨Z3264,Z7053,Z3264,Z3264⟩⟩,⟨⟨Z761,(R (R Z4760 u8 8) u72 72),Z761,Z761⟩,⟨Z1539,Z5395,Z1539,Z1539⟩,⟨(R u52 Z2660 52),Z6307,(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3376,Z7356,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3745,Z7757,(R u65 Z68 65)⟩,⟨(R u91 Z980 91),(R (R Z4857 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1894 101),Z5748,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6729,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4048 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u24 Z1205 24),Z5029,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u44 Z2242 44),Z5870,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z3142 121),Z6898,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4616,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1427 91),Z5221,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u104 Z2476 104),Z6092,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3280,Z7084,Z3280,Z3280⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4778 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1559 27),Z5415,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2738 101),Z6380,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3463,Z7401,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3806,(R Z7848 u111 111),(R u65 Z126 65)⟩,⟨(R u85 Z1070 85),(R (R Z4873 u8 8) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z2000 101),(R Z5780 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2944 121),Z6773,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z506 74),Z4184,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5084,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2332,Z5968,Z2332,Z2332⟩,⟨Z3188,(R Z6941 u111 111),Z3188,Z3188⟩⟩,⟨⟨Z700,Z4680,Z700,Z700⟩,⟨Z1500,Z5350,Z1500,Z1500⟩,⟨(R u52 Z2553 52),Z6115,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3301,Z7135,Z3301,Z3301⟩⟩,⟨⟨Z826,(R (R Z4794 u8 8) u72 72),Z826,Z826⟩,⟨(R u91 Z1597 91),(R Z5469 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2784,Z6525,Z2784,Z2784⟩,⟨Z3550,Z7452,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,Z7529,(R u1 Z12 1)⟩,⟨Z910,(R (R Z4815 u8 8) u72 72),Z910,Z910⟩,⟨(R Z1657 u88 88),Z5587,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2832,Z6664,Z2832,Z2832⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3868,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1113,(R (R Z4899 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u44 Z2118 44),Z5821,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2998,Z6829,Z2998,Z2998⟩⟩,⟨⟨(R u44 Z574 44),Z4460,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1379 91),(R Z5154 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2374,Z6022,Z2374,Z2374⟩,⟨Z3211,Z6999,Z3211,Z3211⟩⟩,⟨⟨Z726,(R (R Z4745 u8 8) u72 72),Z726,Z726⟩,⟨Z1527,(R Z5381 u36 36),Z1527,Z1527⟩,⟨(R (R Z2641 u99 99) u116 116),Z6250,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3327,Z7310,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,(R Z7718 u111 111),(R u1 Z36 1)⟩,⟨Z934,(R (R Z4844 u8 8) u72 72),Z934,Z934⟩,⟨(R Z1763 u102 102),(R Z5714 u36 36),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u24 Z2863 24),Z6706,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z3992 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u24 Z1155 24),Z4963,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2219 u108 108) u111 111),Z5849,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨(R Z3101 u108 108),(R Z6876 u111 111),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z643,(R Z4560 u36 36),Z643,Z643⟩,⟨(R u27 Z1397 27),Z5188,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2435,Z6048,Z2435,Z2435⟩,⟨Z3268,(R Z7063 u111 111),Z3268,Z3268⟩⟩,⟨⟨(R Z773 u111 111),(R (R Z4764 u8 8) u72 72),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1543,Z5400,Z1543,Z1543⟩,⟨(R u52 (R Z2670 u36 36) 52),Z6326,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,⟨Z3384,Z7361,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3750,(R Z7762 u111 111),Z88⟩,⟨(R u52 (R u24 Z1002 24) 52),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R u101 Z1899 101),(R Z5757 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2932 121),Z6734,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z486 74),Z4096,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u24 Z1212 24),Z5065,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2276,Z5890,Z2276,Z2276⟩,⟨(R u121 Z3150 121),Z6918,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z674,Z4632,Z674,Z674⟩,⟨Z1446,Z5318,Z1446,Z1446⟩,⟨Z2488,Z6097,Z2488,Z2488⟩,⟨Z3284,Z7092,Z3284,Z3284⟩⟩,⟨⟨Z804,(R (R Z4782 u8 8) u72 72),Z804,Z804⟩,⟨(R u27 Z1566 27),Z5431,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6394,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3473,Z7409,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3814,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1079 85),(R (R Z4878 u8 8) u72 72),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u104 Z2054 104),Z5789,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u57 Z2949 57),Z6778,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4276 u36 36),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5091,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2345,Z5974,Z2345,Z2345⟩,⟨Z3195,Z6948,Z3195,Z3195⟩⟩,⟨⟨(R u74 Z704 74),Z4704,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1505,Z5361,Z1505,Z1505⟩,⟨Z2573,Z6131,Z2573,Z2573⟩,⟨Z3305,Z7161,Z3305,Z3305⟩⟩,⟨⟨Z830,(R (R Z4798 u8 8) u72 72),Z830,Z830⟩,⟨(R u24 Z1620 24),Z5481,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2792,Z6546,Z2792,Z2792⟩,⟨Z3569,Z7478,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,Z7555,(R u65 Z19 65)⟩,⟨Z918,(R (R Z4822 u8 8) u72 72),Z918,Z918⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5615 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2839,Z6672,Z2839,Z2839⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3879,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1127 85),(R (R Z4903 u8 8) u72 72),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u74 Z2150 74),Z5833,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6837,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4492,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1383 91),Z5165,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2380 u102 102),Z6028,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3239,Z7025,Z3239,Z3239⟩⟩,⟨⟨Z744,(R (R Z4751 u8 8) u72 72),Z744,Z744⟩,⟨Z1531,Z5386,Z1531,Z1531⟩,⟨(R Z2646 u99 99),(R Z6276 u111 111),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3352,Z7318,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R Z7724 u111 111),(R u1 Z42 1)⟩,⟨(R u27 Z954 27),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u35 (R Z1789 u33 33) 35) u36 36),Z5727,(R (R u35 (R Z1789 u33 33) 35) u36 36),(R (R u35 (R Z1789 u33 33) 35) u36 36)⟩,⟨(R u52 Z2870 52),Z6715,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4016 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1187 85),Z5011,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2226 44),Z5854,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z3106 57),Z6883,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z650,(R Z4580 u36 36),Z650,Z650⟩,⟨(R u27 Z1402 27),Z5192,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2441 44),Z6064,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3272,Z7068,Z3272,Z3272⟩⟩,⟨⟨Z777,(R (R Z4768 u8 8) u72 72),Z777,Z777⟩,⟨Z1548,Z5404,Z1548,Z1548⟩,⟨(R u37 Z2703 37),Z6340,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3390,Z7387,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3756,(R Z7834 u111 111),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1018,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1018,Z1018⟩,⟨(R u37 (R u35 Z1969 35) 37),(R Z5765 u36 36),(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨(R u121 Z2936 121),(R Z6743 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z495 74),Z4112,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u24 Z1223 24),Z5073,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u37 Z2291 37),Z5954,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3172,(R Z6927 u111 111),Z3172,Z3172⟩⟩,⟨⟨Z681,Z4644,Z681,Z681⟩,⟨(R u85 Z1475 85),Z5324,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u121 Z2519 121),Z6105,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3291,Z7122,Z3291,Z3291⟩⟩,⟨⟨Z810,(R (R Z4786 u8 8) u72 72),Z810,Z810⟩,⟨(R u91 Z1580 91),Z5452,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2774 u38 38),Z6510,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3491,(R Z7439 u111 111),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3820,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4883 u8 8) u72 72),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u104 (R (R Z2061 u72 72) u102 102) 104),Z5799,(R u104 (R (R Z2061 u72 72) u102 102) 104),(R u104 (R (R Z2061 u72 72) u102 102) 104)⟩,⟨(R u57 Z2955 57),Z6787,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4328,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1329,Z5099,Z1329,Z1329⟩,⟨(R Z2353 u38 38),Z5988,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3199,Z6956,Z3199,Z3199⟩⟩,⟨⟨(R u74 Z708 74),Z4724,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1510,Z5366,Z1510,Z1510⟩,⟨Z2585,(R Z6152 u111 111),Z2585,Z2585⟩,⟨Z3309,(R Z7166 u111 111),Z3309,Z3309⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4802 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u24 Z1626 24),Z5490,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R Z2802 u102 102),Z6557,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3575,Z7486,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R Z7560 u111 111),(R u65 Z25 65)⟩,⟨Z924,(R (R Z4826 u8 8) u72 72),Z924,Z924⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z5670 u36 36),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2850,(R Z6682 u111 111),Z2850,Z2850⟩⟩,⟨⟨Z290,Z3883,Z290,Z290⟩,⟨(R u85 Z1131 85),Z4940,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u74 Z2162 74),Z5839,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6845,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4524,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1388 91),Z5176,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2392,Z6032,Z2392,Z2392⟩,⟨Z3259,(R Z7030 u111 111),Z3259,Z3259⟩⟩,⟨⟨Z752,(R (R Z4756 u8 8) u72 72),Z752,Z752⟩,⟨Z1535,Z5390,Z1535,Z1535⟩,⟨(R u52 Z2652 52),Z6292,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3359,(R Z7348 u111 111),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3727,Z7731,(R u65 Z64 65)⟩,⟨(R u91 Z971 91),(R (R Z4853 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1879 37),Z5735,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2887,Z6721,Z2887,Z2887⟩⟩,⟨⟨(R Z352 u69 69),(R (R Z4032 u8 8) u72 72),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1193,(R Z5018 u36 36),Z1193,Z1193⟩,⟨(R u44 Z2233 44),Z5864,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z3132 121),Z6890,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z660,Z4596,Z660,Z660⟩,⟨(R u91 Z1423 91),(R Z5212 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2448 44),(R Z6084 u111 111),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3276,(R Z7077 u111 111),Z3276,Z3276⟩⟩,⟨⟨Z789,(R (R (R Z4774 u8 8) u36 36) u72 72),Z789,Z789⟩,⟨Z1552,Z5410,Z1552,Z1552⟩,⟨(R u101 Z2729 101),Z6348,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3446,Z7395,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,Z7841,(R u65 Z115 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R Z4869 u8 8) u72 72),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u37 Z1973 37),(R Z5774 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2940 121),Z6764,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z499 74),Z4164,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5080,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u101 Z2320 101),Z5960,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3178,Z6932,Z3178,Z3178⟩⟩,⟨⟨Z691,Z4664,Z691,Z691⟩,⟨Z1483,Z5334,Z1483,Z1483⟩,⟨Z2537,Z6111,Z2537,Z2537⟩,⟨Z3297,Z7127,Z3297,Z3297⟩⟩,⟨⟨Z819,(R (R Z4790 u8 8) u72 72),Z819,Z819⟩,⟨(R u91 Z1590 91),Z5463,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2779 u38 38),(R Z6515 u111 111),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3545,Z7447,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z181,Z3825,Z181,Z181⟩,⟨Z1095,(R (R Z4887 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u121 Z2093 121),Z5809,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2975 121),Z6792,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4380,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u74 Z1347 74),Z5112,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2358,Z6008,Z2358,Z2358⟩,⟨Z3203,Z6986,Z3203,Z3203⟩⟩,⟨⟨Z712,(R (R Z4734 u8 8) u72 72),Z712,Z712⟩,⟨Z1515,Z5371,Z1515,Z1515⟩,⟨(R Z2589 u116 116),Z6160,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3313,Z7293,Z3313,Z3313⟩⟩,⟨⟨Z896,(R (R Z4806 u8 8) u72 72),Z896,Z896⟩,⟨Z1642,Z5503,Z1642,Z1642⟩,⟨Z2806,Z6561,Z2806,Z2806⟩,⟨Z3591,Z7516,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43325 ok43325)
