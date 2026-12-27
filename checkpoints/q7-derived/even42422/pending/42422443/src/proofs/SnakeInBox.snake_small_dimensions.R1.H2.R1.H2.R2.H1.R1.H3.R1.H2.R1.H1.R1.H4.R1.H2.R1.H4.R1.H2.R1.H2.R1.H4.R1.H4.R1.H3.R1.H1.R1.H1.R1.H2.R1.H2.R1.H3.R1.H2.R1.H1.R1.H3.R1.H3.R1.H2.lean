import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s10446 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1117015867253129368) (lf 1144037463741677664) (lf 1138823)) (node (lf 6912548903) (lf 139104396091627) (lf 13154680968) (lf 6912548903)) (node (lf 1466535) (lf 139105067180221) (lf 1466535) (lf 1466535)) (node (lf 14027399365) (lf 13087637648) (lf 14027399365) (lf 14027399365))) (node (node (lf 900812294652559497) (lf 140202833862815) (lf 1116988376643207214) (lf 900812294652559497)) (node (lf 103915728511141) (lf 8657969261) (lf 882802293517713422) (lf 103915728511141)) (node (lf 16711622837) (lf 70927023808577) (lf 16711622837) (lf 16711622837)) (node (lf 1925315) (lf 878304193193394216) (lf 1925315) (lf 1925315))) (node (node (lf 14161191059) (lf 195720318328930) (lf 98418103058480) (lf 14161191059)) (node (lf 62125695688745) (lf 2056371) (lf 114361827016784) (lf 62125695688745)) (node (lf 4228341791) (lf 3457321) (lf 4228341791) (lf 4228341791)) (node (lf 14027448463) (lf 138551552737404) (lf 14027448463) (lf 14027448463))) (node (node (lf 1302559) (lf 16175128745) (lf 108864805953606) (lf 1302559)) (node (lf 1387172460663054386) (lf 2040055) (lf 114362363674704) (lf 1387172460663054386)) (node (lf 1630403) (lf 3391845) (lf 1630403) (lf 1630403)) (node (lf 1745093) (lf 963877535526600768) (lf 1745093) (lf 1745093)))) (node (node (node (lf 1597579) (lf 2056411) (lf 1135033563021803622) (lf 1597579)) (node (lf 1384489) (lf 132507057627309) (lf 891809492369981488) (lf 1384489)) (node (lf 2023615) (lf 16980549821) (lf 2023615) (lf 2023615)) (node (lf 13490495625) (lf 138551552508028) (lf 13490495625) (lf 13490495625))) (node (node (lf 148439304486927) (lf 140202699514015) (lf 12013748360) (lf 148439304486927)) (node (lf 103365905588388) (lf 7583965233) (lf 13154599060) (lf 103365905588388)) (node (lf 1414197357364863026) (lf 70926889590881) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 1712333) (lf 1008913530189774888) (lf 1712333) (lf 1712333))) (node (node (lf 954862087250813074) (lf 15906676933) (lf 12013830298) (lf 954862087250813074)) (node (lf 132503030849709) (lf 8121131061) (lf 107763952025648) (lf 132503030849709)) (node (lf 12953575583) (lf 3211569) (lf 12953575583) (lf 12953575583)) (node (lf 1513271052884099144) (lf 878307492130979886) (lf 1513271052884099144) (lf 1513271052884099144))) (node (node (lf 253977) (lf 16175112361) (lf 135805525327980) (lf 253977)) (node (lf 134702859460773) (lf 1693419988264583224) (lf 134702859460773) (lf 134702859460773)) (node (lf 1026932878649893058) (lf 3178861) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14295802005) (lf 1080971125838446656) (lf 14295802005) (lf 14295802005)))) (node (node (node (lf 873787397950750854) (lf 16980386005) (lf 1144046259834699888) (lf 873787397950750854)) (node (lf 11342766245) (lf 9298240007368015970476) (lf 12617580672) (lf 11342766245)) (node (lf 3825639465) (lf 1148555360443547838) (lf 3825639465) (lf 3825639465)) (node (lf 1646729) (lf 1116999920173121560) (lf 1646729) (lf 1646729))) (node (node (lf 7600842271574514024582) (lf 70925010329681) (lf 114361222889552) (lf 7600842271574514024582)) (node (lf 3288719375) (lf 16175177937) (lf 114361826967632) (lf 3288719375)) (node (lf 106115557187757) (lf 70926889394241) (lf 106115557187757) (lf 106115557187757)) (node (lf 1941709) (lf 1116999921246863400) (lf 1941709) (lf 1941709))) (node (node (lf 5838725143) (lf 130307497435301) (lf 16577495204) (lf 5838725143)) (node (lf 132503030833297) (lf 16980582645) (lf 107764757430320) (lf 132503030833297)) (node (lf 17114325167) (lf 3473719) (lf 17114325167) (lf 17114325167)) (node (lf 132505178546321) (lf 1035935128356700206) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 99517413531813) (lf 16712081577) (lf 107761670094862) (lf 99517413531813)) (node (lf 9002839869819446395028) (lf 17114833147) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 56630687899719) (lf 3375481) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076798001593970114710) (lf 1080973874818842696) (lf 9076798001593970114710) (lf 9076798001593970114710)))) (node (node (node (lf 756688309946753158) (lf 138553096569036) (lf 95669055520814) (lf 756688309946753158)) (node (lf 11342749833) (lf 8523751471) (lf 129755526529132) (lf 11342749833)) (node (lf 8120639529) (lf 70927023841377) (lf 8120639529) (lf 8120639529)) (node (lf 1695939) (lf 1116999920575774750) (lf 1695939) (lf 1695939))) (node (node (lf 936845489248256136) (lf 1843409) (lf 806241099852414990) (lf 936845489248256136)) (node (lf 96768768655502) (lf 958563) (lf 13154549888) (lf 96768768655502)) (node (lf 139101174472877) (lf 3383707) (lf 139101174472877) (lf 139101174472877)) (node (lf 5302181903) (lf 107215270019136) (lf 5302181903) (lf 5302181903))) (node (node (lf 12416393353) (lf 1108012517094375590) (lf 107764153450544) (lf 12416393353)) (node (lf 1482931) (lf 16443416757) (lf 108864806027334) (lf 1482931)) (node (lf 106115624304816) (lf 3211601) (lf 106115624304816) (lf 106115624304816)) (node (lf 8855378520966094717072) (lf 1144021519413788718) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 1026915284316102818) (lf 15906726115) (lf 13154549896) (lf 1026915284316102818)) (node (lf 1515687) (lf 17114816699) (lf 1515687) (lf 1515687)) (node (lf 114912455614601) (lf 3219847) (lf 114912455614601) (lf 114912455614601)) (node (lf 15101239449) (lf 1117010368419266646) (lf 15101239449) (lf 15101239449))))) (node (node (node (node (lf 1204359) (lf 1117015867118911640) (lf 1144039662764933220) (lf 1204359)) (node (lf 6912598055) (lf 139104396091621) (lf 108862658117702) (lf 6912598055)) (node (lf 1466519) (lf 16980598973) (lf 1466519) (lf 1466519)) (node (lf 114912455598217) (lf 107215269789760) (lf 114912455598217) (lf 114912455598217))) (node (node (lf 1171595) (lf 140202699612375) (lf 1144009974407479342) (lf 1171595)) (node (lf 130304007577765) (lf 7584194641) (lf 891820487888912398) (lf 130304007577765)) (node (lf 12953526441) (lf 70927023743041) (lf 12953526441) (lf 12953526441)) (node (lf 1925339) (lf 878307491728326696) (lf 1925339) (lf 1925339))) (node (node (lf 117110136316053) (lf 195720855257189) (lf 13154803860) (lf 117110136316053)) (node (lf 62126769446959) (lf 9224480056518695862450) (lf 129754989805676) (lf 62126769446959)) (node (lf 4228243487) (lf 3522857) (lf 4228243487) (lf 4228243487)) (node (lf 13893165199) (lf 139651064365182) (lf 13893165199) (lf 13893165199))) (node (node (lf 6375596047) (lf 16711999657) (lf 135802975191110) (lf 6375596047)) (node (lf 103916265447589) (lf 2089207) (lf 1062971571004342366) (lf 103916265447589)) (node (lf 1728707) (lf 3457381) (lf 1728707) (lf 1728707)) (node (lf 2007253) (lf 1008913531800387648) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1335443) (lf 1794203) (lf 1144040762276560998) (lf 1335443)) (node (lf 162731479343142) (lf 139104127590573) (lf 13154877576) (lf 162731479343142)) (node (lf 2023591) (lf 16980484285) (lf 2023591) (lf 2023591)) (node (lf 1712329) (lf 139651064135806) (lf 1712329) (lf 1712329))) (node (node (lf 148439304617999) (lf 9371954918371161194702) (lf 98418102960176) (lf 148439304617999)) (node (lf 129754184655012) (lf 70926084186161) (lf 13154680980) (lf 129754184655012)) (node (lf 138001394393243) (lf 70926889590849) (lf 138001394393243) (lf 138001394393243)) (node (lf 15906513101) (lf 1026927928699289640) (lf 15906513101) (lf 15906513101))) (node (node (lf 116560313360530) (lf 15906676901) (lf 12617932954) (lf 116560313360530)) (node (lf 132504104607919) (lf 8389566565) (lf 13154877604) (lf 132504104607919)) (node (lf 17114341567) (lf 3309873) (lf 17114341567) (lf 17114341567)) (node (lf 1513271053890756686) (lf 900827139535339566) (lf 1513271053890756686) (lf 1513271053890756686))) (node (node (lf 794689) (lf 16711983305) (lf 13154803840) (lf 794689)) (node (lf 134702859460757) (lf 2040053) (lf 134702859460757) (lf 134702859460757)) (node (lf 1026937276696404162) (lf 3195245) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443416725) (lf 1116999922857476160) (lf 16443416725) (lf 16443416725)))) (node (node (node (lf 9597689991) (lf 1135030266031145164) (lf 1135043458626453624) (lf 9597689991)) (node (lf 97318121808009) (lf 9298226494919463764140) (lf 108864805601350) (lf 97318121808009)) (node (lf 8120639541) (lf 140204243140798) (lf 8120639541) (lf 8120639541)) (node (lf 1695949) (lf 878294296917508126) (lf 1695949) (lf 1695949))) (node (node (lf 97316511015049) (lf 8657838161) (lf 129754385678444) (lf 97316511015049)) (node (lf 385039) (lf 16175177905) (lf 129754989756524) (lf 385039)) (node (lf 103916399665325) (lf 70926621089857) (lf 103916399665325) (lf 103916399665325)) (node (lf 5436465223) (lf 1135014319756378152) (lf 5436465223) (lf 5436465223))) (node (node (lf 14429708439) (lf 9003074083391570215076) (lf 108863664980038) (lf 14429708439)) (node (lf 132504104607889) (lf 16712114357) (lf 891820490170613808) (lf 132504104607889)) (node (lf 17114325151) (lf 3359035) (lf 17114325151) (lf 17114325151)) (node (lf 132506252353681) (lf 1080971124630487086) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 125906229469349) (lf 16174882985) (lf 891790800672309262) (lf 125906229469349)) (node (lf 93696104730989123072213014) (lf 16980598971) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8486430125394151096454) (lf 3408249) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711950551) (lf 1117002671837872200) (lf 16711950551) (lf 16711950551)))) (node (node (node (lf 900803498022609030) (lf 1826911) (lf 864786795630952494) (lf 900803498022609030)) (node (lf 11879653513) (lf 8523669551) (lf 13154451584) (lf 11879653513)) (node (lf 12953526453) (lf 70927023841345) (lf 12953526453) (lf 12953526453)) (node (lf 1794255) (lf 107213927809064) (lf 1794255) (lf 1794255))) (node (node (lf 114361021636750) (lf 6913040483) (lf 107764153171982) (lf 114361021636750)) (node (lf 104465417232526) (lf 2056437) (lf 13154680986) (lf 104465417232526)) (node (lf 139100905971885) (lf 3162383) (lf 139100905971885) (lf 139100905971885)) (node (lf 647183) (lf 123158389948512) (lf 647183) (lf 647183))) (node (node (lf 837756402512576650) (lf 16175128805) (lf 135802840809520) (lf 837756402512576650)) (node (lf 1532083) (lf 991351) (lf 13154877568) (lf 1532083)) (node (lf 106115624272048) (lf 3359063) (lf 106115624272048) (lf 106115624272048)) (node (lf 8043744303020015894674) (lf 878307492533633076) (lf 8043744303020015894674) (lf 8043744303020015894674))) (node (node (lf 1026919682362613922) (lf 16846266603) (lf 108861584375878) (lf 1026919682362613922)) (node (lf 1515671) (lf 9372081034554964132026) (lf 1515671) (lf 1515671)) (node (lf 1646791) (lf 3416479) (lf 1646791) (lf 1646791)) (node (lf 16711852233) (lf 1080987068958376032) (lf 16711852233) (lf 16711852233))))) (node (node (node (node (lf 1335431) (lf 1827035) (lf 1080990367493259366) (lf 1335431)) (node (lf 11745435815) (lf 132507057823917) (lf 103365905285168) (lf 11745435815)) (node (lf 1564839) (lf 16980549869) (lf 1564839) (lf 1564839)) (node (lf 1646789) (lf 131954482741360) (lf 1646789) (lf 1646789))) (node (node (lf 1269899) (lf 140202699612319) (lf 98415821258766) (lf 1269899)) (node (lf 130304812916909) (lf 8657969233) (lf 936856484162699278) (lf 130304812916909)) (node (lf 12953526425) (lf 70927023611969) (lf 12953526425) (lf 12953526425)) (node (lf 8634058124478226382986) (lf 900827139132686376) (lf 8634058124478226382986) (lf 8634058124478226382986))) (node (node (lf 98966248267922) (lf 15906676963) (lf 16577495188) (lf 98966248267922)) (node (lf 1369155862660497448) (lf 8389599349) (lf 129755526676588) (lf 1369155862660497448)) (node (lf 12953575611) (lf 3195179) (lf 12953575611) (lf 12953575611)) (node (lf 14966972559) (lf 878300895061114926) (lf 14966972559) (lf 14966972559))) (node (node (lf 855771350710796430) (lf 16712081637) (lf 114362364092496) (lf 855771350710796430)) (node (lf 103916265447573) (lf 2023655) (lf 129755526463596) (lf 103916265447573)) (node (lf 1859779) (lf 3539301) (lf 1859779) (lf 1859779)) (node (lf 1745045) (lf 1026927930309902400) (lf 1745045) (lf 1745045)))) (node (node (node (lf 1597587) (lf 14967070875) (lf 1117024662070427760) (lf 1597587)) (node (lf 1333096279248805926) (lf 9298240007368016167116) (lf 114361826869328) (lf 1333096279248805926)) (node (lf 9076653869361316282518) (lf 1139548161054703804) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14027399305) (lf 878294296514854936) (lf 14027399305) (lf 14027399305))) (node (node (lf 7600770206283894702214) (lf 8265145767599913156766) (lf 13154803848) (lf 7600770206283894702214)) (node (lf 3288719375) (lf 62129722499121) (lf 107763951894576) (lf 3288719375)) (node (lf 9224227824150620029082) (lf 70926889525345) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1679557) (lf 1035935127954047016) (lf 1679557) (lf 1679557))) (node (node (lf 116560313385109) (lf 16443547813) (lf 13154803866) (lf 116560313385109)) (node (lf 106114751766673) (lf 8389566517) (lf 108864805830726) (lf 106114751766673)) (node (lf 17114325179) (lf 3473717) (lf 17114325179) (lf 17114325179)) (node (lf 132505178579089) (lf 963877534318641198) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 11208532131) (lf 16711983273) (lf 16577495168) (lf 11208532131)) (node (lf 9002857885867424759972) (lf 2039993) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1026937276964839618) (lf 3211631) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 12618104422856248573974) (lf 1135014321366990912) (lf 12618104422856248573974) (lf 12618104422856248573974)))) (node (node (node (lf 13355786375) (lf 123159933780172) (lf 1144050657881211000) (lf 13355786375)) (node (lf 11879653541) (lf 8523751527) (lf 114362363740240) (lf 11879653541)) (node (lf 8120705081) (lf 70927023841401) (lf 8120705081) (lf 8120705081)) (node (lf 1679555) (lf 878297595452440606) (lf 1679555) (lf 1679555))) (node (node (lf 114908697059465) (lf 1843423) (lf 12013600896) (lf 114908697059465)) (node (lf 855780697969049742) (lf 16174948529) (lf 108864805699654) (lf 855780697969049742)) (node (lf 139100906021045) (lf 70926620958785) (lf 139100906021045) (lf 139100906021045)) (node (lf 663631) (lf 1144021519011135528) (lf 663631) (lf 663631))) (node (node (lf 10268893321) (lf 1892455) (lf 114361223118928) (lf 10268893321)) (node (lf 434227) (lf 16980549845) (lf 936856486444400688) (lf 434227)) (node (lf 8657575985) (lf 3547567) (lf 8657575985) (lf 8657575985)) (node (lf 8855446076609906966728) (lf 1116999921649516590) (lf 8855446076609906966728) (lf 8855446076609906966728))) (node (node (lf 125906229502117) (lf 16711753897) (lf 936826796946096142) (lf 125906229502117)) (node (lf 1515699) (lf 17114816747) (lf 1515699) (lf 1515699)) (node (lf 1646665) (lf 3473785) (lf 1646665) (lf 1646665)) (node (lf 16711868569) (lf 1135017070347386952) (lf 16711868569) (lf 16711868569)))) (node (node (node (lf 900812294115631238) (lf 69825498701855) (lf 864786797510000686) (lf 900812294115631238)) (node (lf 6789194545579406164104) (lf 1648379043114500142) (lf 107762072797198) (lf 6789194545579406164104)) (node (lf 12416622761) (lf 70927023808625) (lf 12416622761) (lf 12416622761)) (node (lf 1925327) (lf 878297596123529256) (lf 1925327) (lf 1925327))) (node (node (lf 114361021636744) (lf 1876069) (lf 98415821193230) (lf 114361021636744)) (node (lf 855780697969049742) (lf 2056419) (lf 107763951943728) (lf 855780697969049742)) (node (lf 1135012671898730676) (lf 3211535) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 14027448519) (lf 131954482970736) (lf 14027448519) (lf 14027448519))) (node (node (lf 981871590588432522) (lf 16711999717) (lf 1062947930162167856) (lf 981871590588432522)) (node (lf 1466531) (lf 974951) (lf 999907982081507398) (lf 1466531)) (node (lf 106115490054320) (lf 3318163) (lf 106115490054320) (lf 106115490054320)) (node (lf 1745107) (lf 878307492936286266) (lf 1745107) (lf 1745107))) (node (node (lf 1026919682631073957) (lf 1941613) (lf 114359142514768) (lf 1026919682631073957)) (node (lf 2023609) (lf 1711436586065756268) (lf 2023609) (lf 2023609)) (node (lf 13490512009) (lf 3473789) (lf 13490512009) (lf 13490512009)) (node (lf 16711852185) (lf 1117015865977405536) (lf 16711852185) (lf 16711852185))))) (node (node (node (node (lf 1597575) (lf 1794259) (lf 1117019164512288870) (lf 1597575)) (node (lf 15503581351) (lf 139104396091565) (lf 107763951796272) (lf 15503581351)) (node (lf 1564823) (lf 139104664527037) (lf 1564823) (lf 1564823)) (node (lf 13490495625) (lf 136352529252472) (lf 13490495625) (lf 13490495625))) (node (node (lf 148437157003279) (lf 140202699579551) (lf 12013699208) (lf 148437157003279)) (node (lf 130304812884133) (lf 8657969201) (lf 1062957273729302542) (lf 130304812884133)) (node (lf 16711688377) (lf 70926889590897) (lf 16711688377) (lf 16711688377)) (node (lf 14027432133) (lf 963877533915988008) (lf 14027432133) (lf 14027432133))) (node (node (lf 116558434312338) (lf 16443613413) (lf 114361222987856) (lf 116558434312338)) (node (lf 1369155863667154990) (lf 8121131109) (lf 13154599040) (lf 1369155863667154990)) (node (lf 12953575599) (lf 3178801) (lf 12953575599) (lf 12953575599)) (node (lf 1712209) (lf 878304193596047406) (lf 1712209) (lf 1712209))) (node (node (lf 999903581552427150) (lf 16175112393) (lf 129755526881388) (lf 999903581552427150)) (node (lf 103915996881045) (lf 2023639) (lf 103915996881045) (lf 103915996881045)) (node (lf 954875284611965122) (lf 3359079) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14295802005) (lf 1035935129564659776) (lf 14295802005) (lf 14295802005)))) (node (node (node (lf 1597603) (lf 16846119067) (lf 1135039060579942512) (lf 1597603)) (node (lf 92919941079177) (lf 8855504637150434525356) (lf 129754989658220) (lf 92919941079177)) (node (lf 1515577) (lf 140204511772862) (lf 1515577) (lf 1515577)) (node (lf 14027399305) (lf 878307490654584856) (lf 14027399305) (lf 14027399305))) (node (node (lf 7600842263877932630150) (lf 9371954918371161129118) (lf 16577495176) (lf 7600842263877932630150)) (node (lf 401455) (lf 70926083956785) (lf 13154877588) (lf 401455)) (node (lf 1126004372998078618) (lf 70926889525313) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906480325) (lf 1080971124227833896) (lf 15906480325) (lf 15906480325))) (node (node (lf 2080579607) (lf 15369543845) (lf 13154803876) (lf 2080579607)) (node (lf 132504104607917) (lf 7852564533) (lf 129755526758508) (lf 132504104607917)) (node (lf 12819226783) (lf 3359031) (lf 12819226783) (lf 12819226783)) (node (lf 132506252353737) (lf 1008913530592428078) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 15235063971) (lf 16712081609) (lf 129754385612908) (lf 15235063971)) (node (lf 9002857885867424759956) (lf 8389615675) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1630279) (lf 3482023) (lf 1630279) (lf 1630279)) (node (lf 14967038163) (lf 1144021520621748288) (lf 14967038163) (lf 14967038163)))) (node (node (node (lf 13355835527) (lf 138553499271372) (lf 1144052856904466556) (lf 13355835527)) (node (lf 12416524453) (lf 7584145455) (lf 122058945134686) (lf 12416524453)) (node (lf 3825541145) (lf 70927023841393) (lf 3825541145) (lf 3825541145)) (node (lf 1794253) (lf 878307491057238046) (lf 1794253) (lf 1794253))) (node (node (lf 96766755192968) (lf 15101321425) (lf 98417297702926) (lf 96766755192968)) (node (lf 104465417232550) (lf 132506990543024) (lf 129755526627436) (lf 104465417232550)) (node (lf 106115557138605) (lf 70926084087873) (lf 106115557138605) (lf 106115557138605)) (node (lf 5436465167) (lf 107214062059566) (lf 5436465167) (lf 5436465167))) (node (node (lf 10268876937) (lf 13208400238163494748198) (lf 12013830272) (lf 10268876937)) (node (lf 483379) (lf 16980549813) (lf 1062957276011003952) (lf 483379)) (node (lf 869299194305118384) (lf 3178833) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8265082710607389065360) (lf 1135014320159031342) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 810742502202319010) (lf 1117019166727536808) (lf 11007066248) (lf 810742502202319010)) (node (lf 1564857) (lf 17114816731) (lf 1564857) (lf 1564857)) (node (lf 13490512069) (lf 3187075) (lf 13490512069) (lf 13490512069)) (node (lf 16711950549) (lf 1080981571400237142) (lf 16711950549) (lf 16711950549)))) (node (node (node (lf 900812294652502150) (lf 140202833862871) (lf 1008901985586118702) (lf 900812294652502150)) (node (lf 2441262) (lf 1974385) (lf 107763146539022) (lf 2441262)) (node (lf 12416622745) (lf 70927023808609) (lf 12416622745) (lf 12416622745)) (node (lf 1794243) (lf 878300894658461736) (lf 1794243) (lf 1794243))) (node (node (lf 10403094675) (lf 1603345246266892386) (lf 12013748372) (lf 10403094675)) (node (lf 1450033) (lf 2056403) (lf 13154877594) (lf 1450033)) (node (lf 1135012671898730668) (lf 3293455) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 14966989007) (lf 136352529481848) (lf 14966989007) (lf 14966989007))) (node (node (lf 981886983751221386) (lf 16712081639) (lf 13154877619) (lf 981886983751221386)) (node (lf 1466515) (lf 974935) (lf 1062963874422947920) (lf 1466515)) (node (lf 1614019) (lf 3375461) (lf 1614019) (lf 1614019)) (node (lf 14295916693) (lf 900827140743299136) (lf 14295916693) (lf 14295916693))) (node (node (lf 3154452519) (lf 200118633341028) (lf 13154599048) (lf 3154452519)) (node (lf 1564851) (lf 16980599021) (lf 1564851) (lf 1564851)) (node (lf 14027399365) (lf 3383707) (lf 14027399365) (lf 14027399365)) (node (lf 16711950489) (lf 1135030264486920288) (lf 16711950489) (lf 16711950489))))))
set_option maxRecDepth 524288 in
private def p10446 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4c00841c980ae080a04ac20b038100fe01f812b00bd002e0f781d70392002c019848a8017039c05081e5012a012c005850c83df06140eb419d833a08d40f7822a83af075c0198479049f093c29041d7806611da0e4c0330901062628b82de80670b0c019401182be0042019c1c90066004c0c484aa831b06340eb40c586060312189c4b30a52130a0d4c1a9041607942824237831606fc11b81d48327062c0f28239032613ea184c19101c50016125800505550b7e18581b1052500860c8802084ab005412a420381be080a0e4c03303910b0e0c884ea80ef036406e807683bb078c0ee42ab80ae0b0a013c03d004d080e06c804883070aac0c1402d80ae00b20bdc05703ca080a013c017004e0d32043c14b062500b60f2802c804f070c013808702f50b0e0c88354853b036406e807a84ab064416f424983d60b0a119c255046501560c88054805b039c0264027805a009c1a64233815e0a72106c20b0a5d07f601180130021070606f80db00bd068e01f80e70095063e01a818e832f065c0d1829283570714018418f8382063c0d5407d81ce01f208fc0a30a1d044e089848c814b00d42764043823e010a00dc0a50362006a0c1c155018d05a60c1816883af06a411c81d680b3081402c41f5841608620e4c0130491015602a801e81c7015c0714189831213ca0d7c4db0a3212420d6c357067613da0c0c18b09f505b60d2816782c6142a0a7c181049e05a2077c1af02d903b60d6816680c70794077406183fa0112014c2d701d9007609080ee80370c2c148401988ce11a424c80290032129c0098209006a13b40c6814f0035006600c84d7015a13940aa829f003a018403184c509c608341b784b6837b07d41c740e38006149a062c3090585025e071809700ed026e27b8379018900a615b8019805200640ba81bc80530ad426f84a7036e00a415a84df053e072c15a823309bd00a601484a680330ad426f829f0032129c0db81c900530d5c19d82b509be06dc01484b68033006401984988033026c25b8019093100a6295802909c60184102836f098908ce11984e48043015c01041bd893213ac2674179837a05e400a81728137026c24c44ed802613b2286c0e700ed095e040823b04ad07660da82a303950096012820f025614320d5c2b10356076227dc1a909f514de17a830e8a6b06f40df81f08a670ba41a883728a1b143402f4531836a0aa40e4451d819a0562078c22102a60c4a021c04301e10b660db802a81e30b6407844c1855a072a013c14f016d007606383470676009a00dc01b003a021402a41d78382075a258c0810115123616482e8869b005c0e1802e834f054427f4169834e05a2116c2f10621075615881ab03a908ae116822b02a60c3a1a0c34106990d8e127836286d70dac13f437986760d1a0bbc33b02ed000e001801e80cf0834033424980ae147200cc057003107860c48248830b06141bc4177837613da0b3c1e102ee059a086c48d096214a42604059846a084a02ac05900aa0432275c013006613aa297c03f00bd14b616982ed01d914ae0dd8063005114a601f852783ca015c0234249835e0922292c14702ad145e13d827905850946005807883370c1417f819b0a2e0b0a124c24902d105b6128816c848b091c122452382a20c3a28fc24b00f1143e159824b051d0dee277809e867b0cf4015436f807e01721b1c1ad03d205b21aac099003d05ee0bd8172805b070c00b802c84af0b7412b42e985b60ba2070c0d501c10d0e1aa834286c30dbc1b1435186f60d82079c35101e506e60dc802a82d7057c0b5405b804a016a02fc02500bd00c6011803080bb009402e41db82c6076a0b3c15f02cd03be06c80ee89cf0b94273425985ca09620b6c15f02d900b6011802c89db008c27641f185ce07c21bcc15f06f108260e0850e8337082428f41938326066c10a4521835a057c0f0816c89f3057c0d684f88a3f081c161451d8322006a28dc09900f914660af81ad031213e228bc163034905a60af8168825b036c09640198026006228ac0f9016d144e127807a800b001403c4511810a02da287c023002600d4016450d801a0692285c1650585140e1a480c686ff0b9c171822a86bb079c023401181be0374008434b86ba0d2a1bcc1ad03d2059a116c19d034608b20a6c2e3029a140a188c2e3062105ae0c3816a86eb049c0a5815686d70de41b541298296049c0ad40f781ae04a2032c025004603ec07b8064820f041c0ad435380ae006a1a7c37f06a5091612282c283bb077416140378046034c01b408d82320b6c046434186de0d0219cc0f3069e0ce41b882e8811b0234174834106de0dd2284c1e50095141e0a5815a8a0b08e410a450385f20c42280c339069e03ca1b3c37f06cd0c4e171831289ff0bc4187c2e3061d13f61718151062513ee11c81d4825f036c09744f983c2059a1adc0db05c60be416140ed81b203b2078c0d901e10b7e02b801e825f0be4097415d815604dc03d40bb86fe0d6a05cc0b9020a02ea0acc15d01ee05620f6c2df03d905ce0b08172805f008c017434586f20d1227bc0b1005513be277834489eb02bc04f44f381360072278c12502b513ae049801c86ef054c17884ea86770ddc19d44ef86f20cf2276c1c1005d13ae1718221062104be0a6812e825b053417c812c89d30b8c273c08704b1) (ReplayFast.packedGroup 6 0x6fc19883a901e206b2061c0790036013c01c83a303820b841ce815f05a2043c1d7832301860ed422c81b6821f00e408741c1873a0e8c0af8007033206241d8833506420ea41da8377035b00c40ef415385c205ca06ec3eb020e0fbc0e183e8815b0cac1908417050e104201cc04f00f200e405683c901ba078c0d640dd80f203741ec82e3013e03fc27f40dd86460c841e9827107a902b601c804f003601e40af80dd015a0704170809f015e1162056c01b02be001c0cc82e302a6027c0188459015a10ea0e0c10703ca07041f441e5820e0794190840d050e0efa0f2c411050e0f0a0a9c15309fd0376027801b00f2057c003819903c6077c018809101ba104c19a832107fe03c420b40dd80f20734195831b01e21052048c07907da0fac18a832901ba0fba01cc0390121078e0d0819504e209b414641df816602bc25041c187de098414d83e6835f055403c409182be132a01cc04f003601e40d780390122057c0e081df02aa13420efc3e907920a5c1f341c182ca058412c403981320ac414381c100720e020e0c007033207020d7c099049606840ca800703320a341588271035e070601e802e835f00e40d7404f8036056402781c103ae067c0af800d014e04c402f84ba83af06840ca829104d203da0e0c04f0246006c0e0815a83a306840ca827104da0a3a0e0c01b021203fc094404f809e043c0e883b503820ebc0eb814705320e720ebc01b02b507460e0804f0036052c0ab813907350706027801b01fa03d4094c09f02b1043e143839a809f006c03c816502c20ecc09483b1062a0ca41da83a902960c3c07882f907260e8406b850701f2043c092811b04b20e341cf83ad02260dc402780b7073904a603c801b02520ecc13e81a1032a097c1328127075a0a4c1d5823b059608fc1b0837d03a214941ba81c083a304c41d082ef05f904a61d983af064e0c5c1d8812907690736195833107f907260a8851083830e7414d83b4837f0ecc18d83b483730b8c0dbc2f102cd06be1c4838706560e0a0d6c037079106260c483b283370f4c1ea832707ad060e0c1840883130e8c19583b08307101c19583e6823f0f7c1f9832b07e9006e0d082b30036047a066c0cd0709047e0af81a1032a047c2654173834206540b9418181f6103c206832b07d105e60838411064210320b9c165001206640cd4107820e0c8c1998414820f0fbc18e83ea81f703ec1f6832707d503ee199832f0825020e0cc818080f306bc0af846d08d6065404184c70972059c03c81eb03e9020e0af81a1032a066401284c680f305940af816308d611b4062406581f6041a01bc3d706560f52014c13b0051000604380d30296147409c84f102b6048c093806503a2000401b822303a6080201bc53700f10006000801f006d01e60e981ad00f101960a580d302b603e4032803d0076021c05b817280cb052c28e8139010e0c3c0788065044a06b2032c2f505ee052c069815b00ca021c1148178809f0b74041804e82f3069403c8289056d050e0b3824d028505de12082b9048505a60f88535045d053e05381888287046c091807a821b027c05380f681bb03c41f140b18342067c17d83ef02ce0c5416983ea814b05641dc409f86020c1c0b3409b816606dc04f408b85de022a03cc1bf039a0692020c04101ce077c025407780f214b200ec2d30039019e0c0801980320ad40088067003211540f780a10219019e0088431056a006600c81c101fe040405b80a500cd006600c842b0162006403b843903820a7c22c845d037605a411e836b067901de15881c0803300640e0825b0136019c14e8169089d006600c842503820ac40588435086605dc1a381828033006421b81c102f2114c05880ff0582070418782b1020202f414f81b9067e0d2c063807703a602ac211841f064a115a03bc0ab0831006604d829d00ee0a1411e81c1029e037414f8143003102c605780b30871026e0e0826904e20ac4058814f08b20a7c0e0826904e20ac405880990112026c21240b181fe0b041878101017a03d404e816902b602ac22c80af083a1084211832108ad026e05881bb0135070e143831507d907060088447039210c20dbc4ef05b1050e13f817706d1037621d80dd086d014e113815300a60c4415f81f0809f050c0278500835b065410b40cb828e032c0ad408f82320ba2036c08f00d903de0ca81a10525022e0a080f680ff046403f808a80db01b403c416d85c20b9413b407189a21464242402980e200a2090c2bb057a094a08ec2ff05020c140b6405983c60162014c11d0051018e0908062835701c4296418d8626123a0bec17d06a5005e119801682ff05fc27c4035806a063201fc20f007d05ce00981aa81c303841a0808a8207004423240ef828a0bea00bc017038605ca06fc531012b0d6402dc34509e9004602d8067002207f40cf81c10899019e06c80df084e10b40f3804a8023008c008405b80b602bc02d809500ce016c05f810101fe02d40e3803b01ea056c20d806b00b6055402d843d036e06b40e540db814e092c28d4067855e0ab4237405b83ae0794033805b0851019e02d844903de0284225405b81fe040c06d80df00b6019c0e0409581b60254106844d03d203bc2244095812a10fa06ec0dd01b2144a0f7c09300ed07960eb8095006610a20ebc441085607260f281c88023)) (q (ReplayFast.packedGroup 6 0xe4014815900f2067c0068025026e04c409c805f003e00ec00081d300f500a60678028807300e402280cf0701011601c8007024e032c0cc802f04e20994004815f001e05640ef815d076d00e609380cb04be09bc004819f02be058c003819902c2034c032850702b6052415b803103a6077c117816907960e541ec83d1079e0f3410e817109b900a60698380804b057c024401f82be00341c38389062a12a41c58045024a141a00dc2210299002600d801f0172007c03a8009004a00e4014801b00f2057c0ef83c507ae0f5406a811105920c5419483d9079e052c1878087043e03c417c83cd072a0f1c028814102b60b6c0b2816101f209641e880810671007e03a80770012007c00c80390036057c0b1800d011204c40a280f702b603f40928245008a04ac2544089803e00e400d8089028e14540654089801a067c01c801b00ea017c0af8007033200c40a4807f89e2014a03dc07b00fe100418a83fe80ff0c7c194841680f7104c20a831907f901d603b8009003e006401c801b026e046c07b807502b501de046803880eb06840cf81630212052c0a282fb0489002600f8019005202240cf819502be00240cc828700fe114408e4025803e006401c801b05c204a4012404983be0eda012c01f05c2006401282eb02cd009600f803904ca06840ca8293024e006c0cf802500ed007e01c801b003e049c04781a1032a01241468247003e00e417082910036059c03a8077824e06840cf837501de055a03ac127034201da012c13100e9007e0d0819500920a341238039003e006c03c8163004a027c03d808b048901ee03d8158813f00e400d808f81fe056a045c109021602dc057819a80f706840ca829100ef04c40cf80758a0e0bea012c1a1032a00e400d815f0332003407e80f5024a046c0b38159004a014e02284a8809301241de801f054e01e2024c039003604e40ac4039803e01dc03c80a5005201dc01c83eb02320b6c03c808f01ba006c13e8287050a0fb41f2809106520b141cb83e30092030c29184fd07ce0be410f808104760f741f0823f01ae01d2024c15f000e06640d683c8807300e40478077005209f403c816105c2012400c8287050a09bc12f83ed07ca0f7c1f38081047601ec165823f07b60d7c09980b106ce0d3c1ee8257011605c41cb805307c101ee08882cd01c101261708039003e01dc014801b02be0fa406083c900f6027c02480ff020202d4081407b80ee00e404780a700f206840ca815f02c20a3403d80bb0999023e03b83b8807301dc01c83b880ff003c28f4039803600e4054407582820d8402880f2807301dc01c802904fa01d41f2817706ca0d0c07d83c9011e01fc1f5408f834202b40ca803900ea0a3412f808e81f7030c047c077007201d41f2802904fa05dc1af836707ce095c1a8837306ca0d0c05683ed059606840ca828d01f6023c1f540fb84de0f7c0b884b107c2045c0de40c382ca058427340ad803e01dc03c8287014b0a9c1f440398052022401c801b0151023600d8158803f006c0af801f011a132407b80a709a102360af801b08b611640b9401f82be006c22d845900ee007c04f828b0149007e0af801b08b2116c0b1824502c2134c03b802900f202b400f83ed0176099412d83eb03060b14040808c81770fb403c818107d2097419683e707c605c40f983e0803f006c014808902be05d40d0819f000e121c00f812509e2141c07740ad80f201dc00d815f00f6116422d8163048a006c0d0819502be06640ac8025097901ee1ef807b04d6060203dc26704ca047a03bc15f003606bc22d845909a201dc08684c880ef057c00d81af04961322027c1cd08260cd41ff404982be10b4217809e8073003c125807a8053006c03c815f033200e405d8029009e01240fb81fb03aa040c0a9404980920b44170800f01b2027c0b3852d05e2092c0568077076a0a1c19183ae815b06ac0e8404985c202b417682d102be0124138827504c60744061845f02ce0bc426882a708220fc4202832502e20fec0f983f6818702140af809f014e03fc081809d016b063c05a40ad82be0584230809f021d0126170800d01860ea40ff80490159030e19281a7076902b60af84af0886027a027c0bb0072069c0618029017600e4027827d00f2067c0ca8165001206640b08107015a006427380fb0762101c13983f3023a057c0b082e708c605c41fc40fb822a0c84201840b058e08ec299823e815b06840ca828f015a1032061c0290176013c03c828302f202ec01c815f02c60b8c0a882f1045a030c1224029809e0ee402783a3017601e414383e90052041c1f78263052a0f9a014c04f01760e8c01483db05160f94167803904fa05940af816105c613a40a882f107ce08b411d823f06a20dcc08983eb05a2059c061c237020502ee01c804f04fa01e406181d703c60604134827304c2047c0c180fb07d603741f283ed012213f4165823b06520e5c10d823f07c60d7c10f80bb07c205c402881ec81f701e402780c303c603ec0eb8189015a06de20a831b0825062600d80390392030a087c15f02c21362061c039009e09f403c816502c20e8c1d98189037e0cbc19884e9075e0ea41d6826f04ca03c427e83a507560e4c10d821f059608ec1d3823f02e201441af80bb03d900e6027801b00f2057c003819900720e8c1ce80c30766) (ReplayFast.packedGroup 5 0x9640ed821303e609da012c041034600fc1244021814e0b7a00fc4bd095a14a4243401d803a0064240401d830a146423b401b898201ac0634019895614a425d4001838a0002003c0a700f9000611a820506fe06c400081b1000e0c1402c4007800e145a009c49f00661322000c0010349003e0e3800d8132003401d8020801b004c15540098066134a003c207057e0672000c001000e0004170816502be058c0cc802f0012057c257400980120004006800e8013002400082d301b20b840cf819502ca058c00680c5003a018c02381ff0429003e030804a80130004003c19f032a00a410b40018002001c03c801907da0fac19483e3001202441cb4009833e065410c806903f20e3a003c0790032013c00f801b025e001c00c8001027a0122003c0790032013c00f801b00020604004803d0072012409f80e701ca03c400380c9004a054404282b7017a082404e40078302057c0038199006e00c40ef80d1001e010c0ca819f0431003e022800e809301e400c804f003e006c024403982ca058c09680eb06b5006e0cf800d00be006c02e401f836e0cac19084168033006401c801e807b057c2544039801200f40008079001a067c02f8039009204ec1dc404982be12fa01cc00d033e017c0af8321097e036416b81b902760f0a00fc00d0a12057c257816502be058c222801e8033000403c816502be058c00683eb0032084401c804b088a110c0244039801200f401c4049818a12ba01ec2d705e604d41864039833e057c006805f097e04ec1df4019833e065401c83fd05c60bc401e801902ce0b5410a404586560e2201ec337066a103201cc03908020c841fe4039866a0c9420a402f818a019c081402582be03240618024803f110c0624001805e00041de802f003e0004066402f801201e40af802f0002020a017c2a1054a137a014c1f70431007e0008079033e057c0068159003e04dc098813900be01fc0af80070332051c0a581490062077c1e983d9062e0f5a00fc00102ca057c003819902c2007c0ad8105028e052c0a4803103be09641e983d9052a0f4200fc159000201e407e80f5024e007c1e083bf064e0ef2007c39900d20e42000c15f033e003401481590002032c092811b001e04c402f8052801f0004065812301fa030c00480390052056400c807902be003c04b83bf003e0f04194831507760f0c012c523056e073c0908276803f05940b180c48003002401c802902b200640b28163000e066400f802f006205240ad80fd01f2048c00083bf004a03141e04025803201e400383290776074c02a803c800303f400c81a1033e003c098813900020bec0a180aa803f))) (q (q (ReplayFast.packedGroup 4 0xc24e40098136003c005801300120054019801e802b002c00784a10126095424e40138136003c009800a8013026c000800f00160024251400f8a32002e007800b0029003e00080ed09060d8c23d400b801603b40074005800a06d4154801701bd002e00580bf038e009a00bc175002d002e0058001091203b424340158002124a005c0150016003a00ac0ed0016000404d847280230dec015400f813611c2003c2a702aa02bc02d8502800b016c1b64003802a05f2000c01d049e026c00184710016000c0008499090e0a8c02d80af06920d64063806b03b1000600184710016000c011842d0366121c1548001092e126c11880950395000e00280030039001604d8519000a00cc24e4005803a003c002400380ae000c0168529097d000e0c381e706ba00a40b580730005001628c84ad000a0ab40d980af00b60d241ac801a800b00140c28006800b001c0028021003a024c00880248043001428c84d7003a026401780078a3212dc002c01d000e028c04980050041001e010801d00620264125800700e100c600e8021013200be06f817501c500860f08011003a05bc01084ae804b0634050802500de1432014c1e700ae0132012c469096e009426240218322092c04c816d03620c2c05380db004201b40cb825101d209ec13c814f03ba) (ReplayFast.packedGroup 2 0x1e007849c8007003c00140018a32002401980010a32001c0054009801e1464004400f837602cc008400180021352006c0010929002e00084e0801300042524005800211f2001c4750003026c00480030026001400581c7017e003400780010969004e00780190015000e00081c7001602fc00784a30076)) (q (ReplayFast.packedGroup 1 0xe00280030316001c11c817b061209c40c94007800605fc0034005800205fc00240038012000a002c47f001a06a423c4001800200140c280010019) (ReplayFast.packedGroup 0 0x400180350009))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10446 : (runProg 5 (evenMask 217) (s10446,get4 s10446 0) p10446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h22 h38 h46 h52 h55 h70 h80 h85 h108 h110 h116 h119 h128 h134
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u134 := negOk (f:=f) (i:=134) (fun eq => h134 ((endpointIff z 5 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u2 := (R (R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38) u134 134)
  have u14 := (R (R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38) u134 134)
  have u78 := (R u14 Z671 14)
  have u13 := (R u16 (R u14 (R u6 Z673 6) 14) 16)
  have u10 := (R u16 (R u14 (R u6 Z682 6) 14) 16)
  have u30 := (R u16 (R u14 (R u6 Z685 6) 14) 16)
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have good : Claims4 f s10446 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u108 Z2274 108),Z4672,(R u65 Z24 65)⟩,⟨(R u27 Z945 27),Z2781,(R (R (R Z6796 u4 4) u18 18) u34 34),(R u27 Z945 27)⟩,⟨(R u91 Z1384 91),Z3193,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u116 Z1856 116),(R (R Z3992 u8 8) u22 22),(R u116 Z1856 116),(R u116 Z1856 116)⟩⟩,⟨⟨(R Z193 u66 66),Z2418,(R Z5428 u22 22),(R Z193 u66 66)⟩,⟨Z1132,(R u55 Z2861 55),(R Z7108 u34 34),Z1132⟩,⟨(R u91 Z1424 91),Z3271,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z1899 101),Z4268,(R u101 Z1899 101),(R u101 Z1899 101)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z2564 u18 18) u34 34) u52 52),(R Z6186 u10 10),(R u65 Z441 65)⟩,⟨Z1208,(R u121 Z2941 121),(R (R Z7345 u13 13) u30 30),Z1208⟩,⟨(R u27 Z1565 27),Z3512,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z1988 101),(R Z4364 u22 22),(R u101 Z1988 101),(R u101 Z1988 101)⟩⟩,⟨⟨Z724,(R u116 Z2680 116),(R Z6534 u34 34),Z724⟩,⟨(R (R Z1329 u18 18) u30 30),(R u121 (R u91 Z3029 91) 121),(R (R Z7747 u34 34) u128 128),(R (R Z1329 u18 18) u30 30)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3776,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z4524,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u110 (R u101 Z2310 101) 110),Z4704,(R u65 Z30 65)⟩,⟨Z989,Z2795,(R Z6820 u4 4),Z989⟩,⟨(R u91 Z1389 91),(R u110 Z3203 110),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u116 Z1860 116),(R Z4044 u8 8),(R u116 Z1860 116),(R u116 Z1860 116)⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),Z2428,(R (R Z5966 u4 4) u13 13),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨(R (R Z1142 u70 70) u85 85),(R u55 Z2869 55),(R (R (R Z7178 u10 10) u13 13) u34 34),(R (R Z1142 u70 70) u85 85)⟩,⟨(R (R Z1470 u13 13) u30 30),Z3276,(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨(R u110 (R u101 Z1933 101) 110),Z4288,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩⟩,⟨⟨(R Z509 u66 66),(R u116 Z2579 116),(R (R Z6238 u13 13) u18 18),(R Z509 u66 66)⟩,⟨Z1231,(R u57 Z2950 57),(R (R Z7502 u18 18) u34 34),Z1231⟩,⟨(R u91 Z1585 91),Z3546,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2034 u8 8) u38 38),Z4380,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R u116 Z2686 116),(R Z6560 u34 34),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1351,(R (R Z3076 u44 44) u52 52),Z1351,Z1351⟩,⟨(R Z1761 u66 66),Z3810,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u110 Z2161 110),Z4540,(R u110 Z2161 110),(R u110 Z2161 110)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u110 Z2367 110),Z4720,(R (R u65 Z34 65) u66 66)⟩,⟨(R u116 Z1019 116),Z2803,(R (R (R Z6838 u4 4) u30 30) u128 128),(R u116 Z1019 116)⟩,⟨(R u27 Z1396 27),(R Z3260 u128 128),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z4112,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩⟩,⟨⟨Z352,Z2443,(R Z5998 u4 4),Z352⟩,⟨(R u55 Z1158 55),(R u116 Z2897 116),(R (R Z7240 u10 10) u30 30),(R u55 Z1158 55)⟩,⟨Z1528,Z3280,Z1528,Z1528⟩,⟨(R u110 (R u101 Z1939 101) 110),Z4304,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩⟩,⟨⟨(R u27 Z531 27),Z2586,(R (R Z6364 u18 18) u34 34),(R u27 Z531 27)⟩,⟨Z1243,(R u121 Z2973 121),(R (R Z7633 u30 30) u34 34),Z1243⟩,⟨(R u91 Z1597 91),Z3577,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2056,Z4404,Z2056,Z2056⟩⟩,⟨⟨Z920,(R u116 Z2691 116),(R (R Z6738 u4 4) u34 34),Z920⟩,⟨Z1357,(R u121 Z3132 121),Z1357,Z1357⟩,⟨Z1773,Z3858,Z1773,Z1773⟩,⟨Z2222,Z4576,Z2222,Z2222⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),(R u110 (R Z2380 u78 78) 110),(R (R Z4799 u8 8) u22 22),(R Z188 u66 66)⟩,⟨(R u116 Z1031 116),(R u55 Z2815 55),(R (R Z6845 u4 4) u34 34),(R u116 Z1031 116)⟩,⟨(R u27 Z1403 27),Z3267,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z1894 101),Z4244,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩,⟨⟨(R Z402 u70 70),(R u110 (R u108 Z2472 108) 110),Z6122,(R Z402 u70 70)⟩,⟨(R (R Z1197 u85 85) u119 119),(R u57 Z2916 57),(R (R (R Z7256 u10 10) u34 34) u128 128),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1541,Z3341,Z1541,Z1541⟩,⟨(R u37 Z1971 37),(R Z4328 u22 22),(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R u108 Z611 108),(R Z2646 u119 119),(R Z6454 u34 34),(R u108 Z611 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u121 Z2982 121),(R (R Z7688 u30 30) u34 34),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z1656 u80 80) u128 128),Z3690,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2060,Z4420,Z2060,Z2060⟩⟩,⟨⟨(R Z932 u66 66),(R u101 Z2732 101),(R (R (R Z6754 u4 4) u10 10) u34 34),(R Z932 u66 66)⟩,⟨(R u91 Z1380 91),(R u121 Z3144 121),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z1851,Z3868,Z1851,Z1851⟩,⟨(R u108 Z2262 108),Z4640,(R u108 Z2262 108),(R u108 Z2262 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u108 Z2275 108),Z4692,(R u65 Z25 65)⟩,⟨(R u27 Z954 27),Z2790,(R (R Z6797 u4 4) u18 18),(R u27 Z954 27)⟩,⟨(R u91 Z1385 91),(R u110 Z3194 110),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z1857,(R Z4008 u8 8),Z1857,Z1857⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z2420,(R Z5430 u22 22),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1134,(R u55 Z2862 55),(R Z7128 u34 34),Z1134⟩,⟨(R u91 Z1425 91),Z3273,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z1901 101),Z4272,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨Z501,(R (R (R Z2567 u18 18) u34 34) u52 52),(R (R Z6194 u10 10) u34 34),Z501⟩,⟨Z1210,(R u121 Z2945 121),(R (R Z7350 u13 13) u30 30),Z1210⟩,⟨(R u27 Z1570 27),Z3515,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z1997 101),(R Z4368 u22 22),(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩,⟨⟨(R u16 Z733 16),(R u116 Z2682 116),(R Z6536 u34 34),(R u16 Z733 16)⟩,⟨Z1344,(R u121 (R u91 Z3038 91) 121),(R Z7760 u34 34),Z1344⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3780,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z4528,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u110 (R u101 Z2311 101) 110),Z4708,(R u65 Z31 65)⟩,⟨(R (R (R Z1013 u4 4) u18 18) u52 52),Z2797,(R (R (R Z6829 u4 4) u30 30) u34 34),(R (R (R Z1013 u4 4) u18 18) u52 52)⟩,⟨(R u91 Z1391 91),(R u110 Z3204 110),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z4048 u8 8),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z2429,(R Z5982 u4 4),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨(R (R Z1144 u70 70) u85 85),Z2874,(R (R (R Z7205 u10 10) u18 18) u34 34),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1483,Z3277,Z1483,Z1483⟩,⟨(R u101 Z1934 101),Z4292,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),(R u116 Z2580 116),(R (R Z6250 u13 13) u30 30),(R (R Z510 u66 66) u78 78)⟩,⟨Z1236,(R u57 Z2951 57),(R (R (R Z7512 u18 18) u30 30) u34 34),Z1236⟩,⟨(R u91 Z1586 91),Z3550,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2035 u8 8) u38 38),Z4384,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R u116 Z2687 116),(R (R Z6566 u34 34) u128 128),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1352,(R u116 (R u108 Z3092 108) 116),Z1352,Z1352⟩,⟨(R Z1762 u66 66),Z3811,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u110 Z2162 110),Z4544,(R u110 Z2162 110),(R u110 Z2162 110)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u110 Z2376 110),Z4724,(R u65 Z115 65)⟩,⟨Z1027,Z2804,(R (R Z6839 u4 4) u34 34),Z1027⟩,⟨(R u27 Z1398 27),(R (R Z3262 u119 119) u128 128),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z1889 101),Z4192,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z385,(R u16 Z2455 16),(R Z6018 u4 4),Z385⟩,⟨(R u55 (R u21 Z1164 21) 55),(R u116 Z2898 116),(R (R Z7245 u10 10) u30 30),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z1531,Z3282,Z1531,Z1531⟩,⟨(R u37 Z1959 37),Z4308,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R u91 Z557 91),Z2592,(R Z6366 u18 18),(R u91 Z557 91)⟩,⟨Z1247,(R u121 Z2976 121),(R Z7643 u34 34),Z1247⟩,⟨(R u91 Z1598 91),Z3589,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2057,Z4408,Z2057,Z2057⟩⟩,⟨⟨Z924,(R u116 Z2692 116),(R Z6739 u4 4),Z924⟩,⟨(R u27 Z1377 27),(R u121 Z3138 121),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z1814,Z3859,Z1814,Z1814⟩,⟨(R u108 Z2255 108),Z4580,(R u108 Z2255 108),(R u108 Z2255 108)⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z2382,(R Z4815 u8 8),(R Z189 u66 66)⟩,⟨(R u116 Z1034 116),(R u55 Z2824 55),(R (R (R Z6847 u4 4) u34 34) u128 128),(R u116 Z1034 116)⟩,⟨(R u91 Z1421 91),Z3268,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z1895 101),(R Z4256 u22 22),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R u57 Z2490 57),(R Z6130 u34 34),(R (R Z403 u70 70) u80 80)⟩,⟨(R (R Z1198 u85 85) u119 119),(R u121 Z2931 121),(R (R (R Z7310 u13 13) u18 18) u34 34),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1544,Z3382,Z1544,Z1544⟩,⟨(R u55 (R u37 Z1974 37) 55),(R Z4344 u22 22),(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩⟩,⟨⟨(R Z665 u78 78),(R u116 Z2674 116),(R Z6456 u34 34),(R Z665 u78 78)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u57 (R u27 Z3003 27) 57),(R (R (R Z7696 u30 30) u34 34) u128 128),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z1657 u80 80) u128 128),Z3716,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2112,Z4428,Z2112,Z2112⟩⟩,⟨⟨(R Z933 u66 66),(R u101 Z2734 101),(R (R Z6755 u4 4) u10 10),(R Z933 u66 66)⟩,⟨(R u91 Z1381 91),Z3155,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z3875,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u108 Z2263 108),Z4660,(R u108 Z2263 108),(R u108 Z2263 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u110 (R u101 Z2304 101) 110),Z4696,(R u65 Z26 65)⟩,⟨(R u91 Z967 91),Z2792,(R (R Z6818 u4 4) u30 30),(R u91 Z967 91)⟩,⟨(R u91 Z1387 91),(R u110 Z3201 110),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z4036 u8 8),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z2424,(R Z5958 u4 4),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1136,(R u55 Z2867 55),(R Z7129 u34 34),Z1136⟩,⟨(R u91 Z1426 91),Z3274,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z1904 101),Z4276,(R u101 Z1904 101),(R u101 Z1904 101)⟩⟩,⟨⟨(R (R Z506 u66 66) u78 78),(R u116 Z2568 116),(R (R Z6196 u10 10) u34 34),(R (R Z506 u66 66) u78 78)⟩,⟨(R (R Z1224 u8 8) u22 22),(R u57 Z2947 57),(R (R Z7359 u13 13) u34 34),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u91 Z1580 91),Z3519,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z1999 101),Z4372,(R u101 Z1999 101),(R u101 Z1999 101)⟩⟩,⟨⟨(R Z771 u80 80),(R u116 Z2684 116),(R Z6538 u34 34),(R Z771 u80 80)⟩,⟨Z1345,(R u121 (R u91 Z3040 91) 121),(R (R Z7767 u34 34) u128 128),Z1345⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3783,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z4532,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z2317 101),Z4712,(R u65 Z32 65)⟩,⟨(R (R Z1014 u4 4) u52 52),Z2800,(R (R Z6831 u4 4) u30 30),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u91 Z1393 91),(R Z3206 u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z1862 108),Z4060,(R u108 Z1862 108),(R u108 Z1862 108)⟩⟩,⟨⟨Z348,Z2430,(R (R Z5990 u4 4) u34 34),Z348⟩,⟨(R u21 Z1151 21),Z2875,(R (R Z7228 u10 10) u34 34),(R u21 Z1151 21)⟩,⟨Z1496,Z3278,Z1496,Z1496⟩,⟨(R u110 (R u101 Z1936 101) 110),Z4296,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),(R u116 Z2582 116),(R (R Z6254 u13 13) u34 34),(R (R Z511 u66 66) u78 78)⟩,⟨Z1241,(R u57 Z2953 57),(R (R Z7522 u18 18) u34 34),Z1241⟩,⟨(R u91 Z1592 91),Z3568,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2053,Z4392,Z2053,Z2053⟩⟩,⟨⟨(R u65 Z859 65),(R u116 Z2688 116),(R (R Z6568 u34 34) u128 128),(R u65 Z859 65)⟩,⟨Z1355,(R u116 (R u108 Z3098 108) 116),Z1355,Z1355⟩,⟨(R Z1763 u66 66),Z3820,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2195 u44 44),Z4548,(R Z2195 u44 44),(R Z2195 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u110 (R Z2377 u78 78) 110),Z4728,(R u65 Z118 65)⟩,⟨(R u116 Z1028 116),(R u55 Z2811 55),(R (R Z6840 u4 4) u34 34),(R u116 Z1028 116)⟩,⟨(R u27 Z1401 27),Z3265,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z1890 101),Z4200,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨Z386,(R u110 (R u108 Z2462 108) 110),(R (R Z6026 u4 4) u128 128),Z386⟩,⟨(R Z1195 u85 85),(R u116 Z2904 116),(R (R Z7248 u10 10) u34 34),(R Z1195 u85 85)⟩,⟨Z1533,Z3283,Z1533,Z1533⟩,⟨(R u55 (R u37 Z1961 37) 55),Z4312,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩⟩,⟨⟨(R u108 Z600 108),Z2594,(R Z6370 u18 18),(R u108 Z600 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u121 Z2978 121),(R Z7644 u34 34),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u16 Z1626 16),Z3620,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2058,Z4412,Z2058,Z2058⟩⟩,⟨⟨Z927,(R u116 Z2693 116),(R Z6740 u4 4),Z927⟩,⟨(R u91 Z1378 91),(R u121 Z3142 121),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z1818,Z3862,Z1818,Z1818⟩,⟨(R u108 Z2259 108),Z4584,(R u108 Z2259 108),(R u108 Z2259 108)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z2392,(R Z5420 u22 22),(R Z190 u66 66)⟩,⟨Z1036,(R u55 (R Z2829 u53 53) 55),(R (R Z7043 u10 10) u34 34),Z1036⟩,⟨(R u91 Z1422 91),Z3269,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z1896 101),Z4260,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z2541,(R Z6166 u128 128),(R (R Z405 u70 70) u80 80)⟩,⟨(R Z1199 u119 119),(R u121 Z2939 121),(R (R Z7333 u13 13) u34 34),(R Z1199 u119 119)⟩,⟨(R Z1549 u78 78),Z3384,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u101 Z1985 101),(R Z4356 u22 22),(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R Z666 u78 78),(R u116 Z2675 116),Z6482,(R Z666 u78 78)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u57 (R u27 Z3014 27) 57),(R Z7736 u34 34),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z1658 u80 80) u128 128),Z3756,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z4472,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩⟩,⟨⟨(R Z935 u66 66),Z2753,(R (R Z6756 u4 4) u10 10),(R Z935 u66 66)⟩,⟨(R u91 Z1382 91),(R (R Z3183 u30 30) u46 46),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z1853 108),Z3877,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u108 Z2265 108),Z4664,(R u108 Z2265 108),(R u108 Z2265 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u110 (R u101 Z2307 101) 110),Z4700,(R u65 Z27 65)⟩,⟨(R u91 Z980 91),Z2794,(R (R Z6819 u4 4) u34 34),(R u91 Z980 91)⟩,⟨(R u91 Z1388 91),Z3202,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z1859 108),(R Z4040 u8 8),(R u108 Z1859 108),(R u108 Z1859 108)⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u8 8),Z2427,(R (R Z5962 u4 4) u10 10),(R (R (R Z321 u3 3) u5 5) u8 8)⟩,⟨Z1139,(R u55 Z2868 55),(R Z7134 u34 34),Z1139⟩,⟨(R u91 Z1427 91),Z3275,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z1932 101),Z4284,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R (R Z507 u66 66) u78 78),(R u116 Z2578 116),(R Z6202 u10 10),(R (R Z507 u66 66) u78 78)⟩,⟨(R (R Z1225 u8 8) u22 22),(R u57 Z2948 57),(R (R (R Z7361 u13 13) u34 34) u128 128),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u91 Z1584 91),Z3545,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2011,Z4376,Z2011,Z2011⟩⟩,⟨⟨(R Z775 u80 80),(R u116 Z2685 116),(R Z6558 u34 34),(R Z775 u80 80)⟩,⟨Z1350,(R u121 (R u91 Z3041 91) 121),Z1350,Z1350⟩,⟨(R Z1760 u66 66),Z3784,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u108 Z2158 108),Z4536,(R u108 Z2158 108),(R u108 Z2158 108)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u101 Z2322 101),Z4716,(R u65 Z33 65)⟩,⟨Z1018,Z2802,(R (R Z6836 u4 4) u30 30),Z1018⟩,⟨Z1394,(R (R Z3259 u119 119) u128 128),Z1394,Z1394⟩,⟨(R u116 Z1863 116),Z4080,(R u116 Z1863 116),(R u116 Z1863 116)⟩⟩,⟨⟨Z349,Z2432,(R (R Z5992 u4 4) u34 34),Z349⟩,⟨(R u55 (R u21 Z1152 21) 55),Z2879,(R (R (R Z7238 u10 10) u30 30) u34 34),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R Z1499 u85 85),Z3279,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z1937 101),Z4300,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u27 Z518 27),(R u116 Z2583 116),(R (R Z6362 u18 18) u34 34),(R u27 Z518 27)⟩,⟨Z1242,(R u57 Z2955 57),(R (R Z7528 u18 18) u34 34),Z1242⟩,⟨(R u91 Z1596 91),Z3572,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2054,Z4396,Z2054,Z2054⟩⟩,⟨⟨(R u65 Z866 65),(R u116 Z2690 116),(R Z6706 u128 128),(R u65 Z866 65)⟩,⟨Z1356,(R u57 Z3112 57),Z1356,Z1356⟩,⟨Z1765,Z3830,Z1765,Z1765⟩,⟨(R u108 Z2197 108),Z4552,(R u108 Z2197 108),(R u108 Z2197 108)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u110 (R Z2379 u78 78) 110),Z4732,(R u65 Z127 65)⟩,⟨(R u116 Z1030 116),(R u55 Z2813 55),(R (R Z6843 u4 4) u34 34),(R u116 Z1030 116)⟩,⟨(R u27 Z1402 27),Z3266,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z1891 101),Z4212,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R u108 Z2466 108),(R Z6114 u18 18),(R (R Z400 u70 70) u80 80)⟩,⟨(R (R Z1196 u85 85) u119 119),(R (R Z2909 u119 119) u128 128),(R (R Z7254 u10 10) u34 34),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1537,Z3284,Z1537,Z1537⟩,⟨(R u37 Z1962 37),(R Z4316 u22 22),(R u37 Z1962 37),(R u37 Z1962 37)⟩⟩,⟨⟨(R u108 Z606 108),(R Z2618 u52 52),(R (R Z6398 u18 18) u128 128),(R u108 Z606 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u121 Z2979 121),(R Z7649 u34 34),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z1654 u128 128),Z3689,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2059,Z4416,Z2059,Z2059⟩⟩,⟨⟨(R Z930 u66 66),(R u116 Z2697 116),(R (R (R Z6750 u4 4) u10 10) u18 18),(R Z930 u66 66)⟩,⟨(R u91 Z1379 91),(R u121 Z3143 121),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z1846 108),Z3866,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u108 Z2261 108),Z4636,(R u108 Z2261 108),(R u108 Z2261 108)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z2414,(R Z5424 u22 22),(R Z191 u66 66)⟩,⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u53 53),Z2859,(R (R Z7085 u18 18) u34 34),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u53 53)⟩,⟨(R u91 Z1423 91),Z3270,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z1898 101),Z4264,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z2562 u34 34) u52 52),(R (R Z6170 u10 10) u13 13),(R u65 Z437 65)⟩,⟨Z1201,(R u121 Z2940 121),(R (R (R Z7343 u13 13) u30 30) u34 34),Z1201⟩,⟨(R Z1550 u78 78),Z3388,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u101 Z1986 101),(R Z4360 u22 22),(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R Z669 u78 78),(R u116 Z2678 116),(R (R Z6494 u30 30) u34 34),(R Z669 u78 78)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u57 (R u27 Z3015 27) 57),(R Z7745 u34 34),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3775,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u110 Z2150 110),Z4516,(R u110 Z2150 110),(R u110 Z2150 110)⟩⟩,⟨⟨(R u27 Z941 27),(R (R (R Z2776 u22 22) u38 38) u53 53),(R (R (R Z6769 u4 4) u13 13) u34 34),(R u27 Z941 27)⟩,⟨(R u91 Z1383 91),(R u110 Z3192 110),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z1855 108),Z3881,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u108 Z2268 108),Z4668,(R u108 Z2268 108),(R u108 Z2268 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10446 ok10446)
