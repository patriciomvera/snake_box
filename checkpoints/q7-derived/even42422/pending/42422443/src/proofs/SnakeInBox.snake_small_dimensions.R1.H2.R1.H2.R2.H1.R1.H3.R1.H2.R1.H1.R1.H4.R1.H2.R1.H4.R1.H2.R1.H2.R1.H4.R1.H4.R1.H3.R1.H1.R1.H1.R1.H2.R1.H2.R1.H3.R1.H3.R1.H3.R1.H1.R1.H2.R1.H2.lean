import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s30541 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 878296495806578716) (lf 155655) (lf 155655)) (node (lf 103915728511117) (lf 98415418540040) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 8707745985290935238668) (lf 5839167571) (lf 5839167571)) (lf 2023655)) (node (node (lf 147337511141389) (lf 1026927929907249210) (lf 147337511141389) (lf 147337511141389)) (node (lf 12416622757) (lf 103366106939452) (lf 12416622757) (lf 12416622757)) (node (lf 53332690001951) (lf 7231862351899992031258) (lf 53332690001951) (lf 53332690001951)) (lf 70926621089857)) (node (node (lf 8043618172539944263818) (lf 95668115193886) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570745373) (lf 135803645722704) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076870067985174806694) (lf 936838891037130788) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522871)) (node (node (lf 125905424130211) (lf 7895990184446622285868) (lf 125905424130211) (lf 125905424130211)) (node (lf 6778691653) (lf 7305793433487435923464) (lf 6778691653) (lf 6778691653)) (node (lf 131407143362735) (lf 8781713136357328388164) (lf 131407143362735) (lf 131407143362735)) (lf 3342703))) (node (node (node (lf 1204363) (lf 878296496611885096) (lf 1204363) (lf 1204363)) (node (lf 4228243471) (lf 1112497969007476748) (lf 4228243471) (lf 4228243471)) (node (lf 1761367) (lf 1062926486464200716) (lf 1761367) (lf 1761367)) (lf 16846250171)) (node (node (lf 7600842271574514024582) (lf 963886881576763476) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1564851) (lf 130853897633902) (lf 1564851) (lf 1564851)) (node (lf 8265145767599913156766) (lf 8191201130125690634266) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195149)) (node (node (lf 12684861581) (lf 138550545711156) (lf 12684861581) (lf 12684861581)) (node (lf 103915996946589) (lf 8707493781512778776584) (lf 103915996946589) (lf 103915996946589)) (node (lf 136355549839528) (lf 107763951730756) (lf 136355549839528) (lf 136355549839528)) (lf 3293509)) (node (node (lf 15503532199) (lf 9150620983040286703660) (lf 15503532199) (lf 15503532199)) (node (lf 4765294601) (lf 8781650052977196253192) (lf 4765294601) (lf 4765294601)) (node (lf 16175194321) (lf 8781713142954398154832) (lf 16175194321) (lf 16175194321)) (lf 3359103))) (node (node (node (lf 1006706695) (lf 878304193461829676) (lf 1006706695) (lf 1006706695)) (node (lf 97318524526761) (lf 846775145766289422) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711950551) (lf 936845489046421518) (lf 16711950551) (lf 16711950551)) (lf 139104597409980)) (node (node (lf 116560313417860) (lf 1080987068958376032) (lf 116560313417860) (lf 116560313417860)) (node (lf 8120639513) (lf 1112503470323793988) (lf 8120639513) (lf 8120639513)) (node (lf 8634112179769926238370) (lf 8707800036183045177370) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522841)) (node (node (lf 14966579343) (lf 139653278580836) (lf 14966579343) (lf 14966579343)) (node (lf 8523341855) (lf 6936669400828223897608) (lf 8523341855) (lf 8523341855)) (node (lf 62129722662957) (lf 7305793462074738245692) (lf 62129722662957) (lf 62129722662957)) (lf 3359063)) (node (node (lf 101716705222821) (lf 135805658841139) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794243) (lf 792718206208000012) (lf 1794243) (lf 1794243)) (lf 2056439) (lf 11678081070))) (node (node (node (lf 1122313) (lf 1008913530592428078) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1112503467505221658) (lf 1466419) (lf 1466419)) (node (lf 8389402715) (lf 882783600880680974) (lf 8389402715) (lf 8389402715)) (lf 70927023841393)) (node (node (lf 1261038683667218440) (lf 1135039060579942512) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9224227824150620029082) (lf 1062958371697426502) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443547813) (lf 7674692301558441803812) (lf 16443547813) (lf 16443547813)) (lf 3522857)) (node (node (lf 15033958556) (lf 9297996768450533867548) (lf 15033958556) (lf 15033958556)) (node (lf 12953575613) (lf 738665114269679624) (lf 12953575613) (lf 12953575613)) (node (lf 8855504637150434525356) (lf 8781650081564498575420) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3391845)) (node (node (lf 1342130966965354530) (lf 882803942382665736) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14966972615) (lf 891809492638416908) (lf 14966972615) (lf 14966972615)) (lf 16980582645) (lf 16107724912)))) (node (node (node (node (lf 548883) (lf 1008913529384468508) (lf 548883) (lf 548883)) (node (lf 130304812884133) (lf 1112473779751305228) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043744303020015894674) (lf 8191246158425383026700) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2040053)) (node (node (lf 918828891447050372) (lf 1135014320964337722) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16443154597) (lf 108863462883379) (lf 16443154597) (lf 16443154597)) (node (lf 12913288357932669026390) (lf 8781388854094412939290) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 116061638510497148122693696)) (node (node (lf 33537051025421) (lf 102266124582956) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187765) (lf 1112519965682810988) (lf 106115557187765) (lf 106115557187765)) (node (lf 16712081639) (lf 882808892869345340) (lf 16712081639) (lf 16712081639)) (lf 3522875)) (node (node (lf 125906229502117) (lf 9371729710346070769708) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878448541828) (lf 8781532959386884407304) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9372026984762365821102) (lf 8707800060372300988486) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3424627))) (node (node (node (lf 7158066364012550996100) (lf 954870334661230632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403519221927) (lf 1112518859728715788) (lf 131403519221927) (lf 131403519221927)) (node (lf 12618104422856248573974) (lf 7305604285601620901902) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8389615725)) (node (node (lf 1237139) (lf 1117009268907638868) (lf 1237139) (lf 1237139)) (node (lf 1564823) (lf 16577331328) (lf 1564823) (lf 1564823)) (node (lf 9371950412022486253726) (lf 7305793443383040573466) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326221)) (node (node (lf 52228882915343) (lf 123158187999296) (lf 52228882915343) (lf 52228882915343)) (node (lf 7084401006900703232156) (lf 6051171642093026263048) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 909419) (lf 1071965574777389126) (lf 909419) (lf 909419)) (lf 3162443)) (node (node (lf 15503581351) (lf 9371954891426951331886) (lf 15503581351) (lf 15503581351)) (node (lf 876611) (lf 1071931486695702536) (lf 876611) (lf 876611)) (node (lf 16175177905) (lf 1062971566440939614) (lf 16175177905) (lf 16175177905)) (lf 3309953))) (node (node (node (lf 4764852231) (lf 1008900880973979692) (lf 4764852231) (lf 4764852231)) (node (lf 132503030849705) (lf 936847138313863182) (lf 132503030849705) (lf 132503030849705)) (node (lf 16644751572) (lf 96766553751566) (lf 16644751572) (lf 16644751572)) (lf 70927023595583)) (node (node (lf 5838675991) (lf 1144037459110920259) (lf 5838675991) (lf 5838675991)) (node (lf 12953526441) (lf 1112518863486812228) (lf 12953526441) (lf 12953526441)) (node (lf 13134604257418382426148) (lf 8781713113267584204826) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3293467)) (node (node (lf 122606218076303) (lf 139654620758136) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114341567) (lf 8191047997842755108872) (lf 17114341567) (lf 17114341567)) (node (lf 13429734148749317144620) (lf 8781532987974186729532) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3178845)) (node (node (lf 12416524453) (lf 806222407751811080) (lf 12416524453) (lf 12416524453)) (node (lf 8634058124478226382986) (lf 8191048000041778364428) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 1859795) (lf 12483387450))) (node (node (node (lf 9195012228) (lf 1135014320159031342) (lf 9195012228) (lf 9195012228)) (node (lf 417811) (lf 846766893926080548) (lf 417811) (lf 417811)) (node (lf 8389402709) (lf 8781541969884674048014) (lf 8389402709) (lf 8389402709)) (lf 70927023808609)) (node (node (lf 50031738724379) (lf 1144050657881211000) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738222026805) (lf 108860242059334) (lf 35738222026805) (lf 35738222026805)) (node (lf 130307497435301) (lf 8191237164420267802660) (lf 130307497435301) (lf 130307497435301)) (lf 3260715)) (node (node (lf 15235063971) (lf 8412724189696705167388) (lf 15235063971) (lf 15235063971)) (node (lf 12953559217) (lf 936845488643768328) (lf 12953559217) (lf 12953559217)) (node (lf 1957999) (lf 7674737355146901635140) (lf 1957999) (lf 1957999)) (lf 3539303)) (node (node (lf 3020201997) (lf 1112497968739041288) (lf 3020201997) (lf 3020201997)) (node (lf 14966972559) (lf 1071953477733564428) (lf 14966972559) (lf 14966972559)) (lf 16980549861) (lf 17046790270)))) (node (node (node (node (lf 1138821) (lf 878296495940796446) (lf 1138821) (lf 1138821)) (node (lf 1062952877965025444) (lf 135801498337292) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1531287650685304900) (lf 8191291194421656813580) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 8523833403)) (node (node (lf 148436083138566) (lf 1008911876090257472) (lf 148436083138566) (lf 148436083138566)) (node (lf 417831) (lf 114361223217232) (lf 417831) (lf 417831)) (node (lf 140202833862871) (lf 936845489851727898) (lf 140202833862871) (lf 140202833862871)) (lf 3318163)) (node (node (lf 1286299) (lf 126455380754476) (lf 1286299) (lf 1286299)) (node (lf 139100906021045) (lf 5682227753418909384712) (lf 139100906021045) (lf 139100906021045)) (node (lf 16175112361) (lf 1062952877964492860) (lf 16175112361) (lf 16175112361)) (lf 3350935)) (node (node (lf 8412526037914533249156) (lf 9297969755648862617644) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6912925767) (lf 8707754990291166740488) (lf 6912925767) (lf 6912925767)) (node (lf 70926084202605) (lf 8781650087062056714310) (lf 70926084202605) (lf 70926084202605)) (lf 3375481))) (node (node (node (lf 13221568645) (lf 1035935127954047016) (lf 13221568645) (lf 13221568645)) (node (lf 131403384938639) (lf 98415686975500) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967038151) (lf 6936714440123032567822) (lf 14967038151) (lf 14967038151)) (lf 8389566573)) (node (node (lf 14161207443) (lf 1026938375871692886) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 936852081955274803) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329681) (lf 8781532969282489057306) (lf 70925010329681) (lf 70925010329681)) (lf 3260687)) (node (node (lf 10551960982613777367054) (lf 139650862661696) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9298023808193998979228) (lf 7305550239107557474312) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906726115) (lf 1071971072335528016) (lf 15906726115) (lf 15906726115)) (lf 3293515)) (node (node (lf 1333096278779019300) (lf 9150621006130030886998) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1679555) (lf 6936615359831718608908) (lf 1679555) (lf 1679555)) (lf 958515) (lf 10469531676))) (node (node (node (lf 11208302727) (lf 1080971124496269356) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607917) (lf 96767358427162) (lf 132504104607917) (lf 132504104607917)) (node (lf 778331) (lf 8191201123528620867598) (lf 778331) (lf 778331)) (lf 140204578824383)) (node (node (lf 14429642899) (lf 1117018065000661092) (lf 14429642899) (lf 14429642899)) (node (lf 4094124059) (lf 1112519962998456388) (lf 4094124059) (lf 4094124059)) (node (lf 15369789605) (lf 891809494249029668) (lf 15369789605) (lf 15369789605)) (lf 3178789)) (node (node (lf 15100797085) (lf 1080958476085461016) (lf 15100797085) (lf 15100797085)) (node (lf 12819226783) (lf 792723703497785352) (lf 12819226783) (lf 12819226783)) (node (lf 139104127639781) (lf 8707755018878469062716) (lf 139104127639781) (lf 139104127639781)) (lf 3342685)) (node (node (lf 11879653513) (lf 738665109102297096) (lf 11879653513) (lf 11879653513)) (node (lf 15906480325) (lf 6936714439023520940044) (lf 15906480325) (lf 15906480325)) (lf 2007157) (lf 14228676692))) (node (node (node (lf 11275411588) (lf 1026927929504596020) (lf 11275411588) (lf 11275411588)) (node (lf 1466515) (lf 1112497970618089508) (lf 1466515) (lf 1466515)) (node (lf 1567320846489043028) (lf 8781587005880947834894) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 70927023611969)) (node (node (lf 10404224882845128286226) (lf 98966515908636) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33539064504349) (lf 999913474472263760) (lf 33539064504349) (lf 33539064504349)) (node (lf 13208400242012121219110) (lf 7674737337554715590692) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391797)) (node (node (lf 55528357437477) (lf 6862963501421172195358) (lf 55528357437477) (lf 55528357437477)) (node (lf 581699) (lf 96766151098376) (lf 581699) (lf 581699)) (node (lf 13503584177088541573222) (lf 891820486949388356) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3260781)) (node (node (lf 7315234829) (lf 999873890375589896) (lf 7315234829) (lf 7315234829)) (node (lf 7584096337) (lf 7674692288364302270476) (lf 7584096337) (lf 7584096337)) (lf 16443416757) (lf 107215269134360)))) (node (node (node (node (lf 1138823) (lf 1026927928028200990) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488437388) (lf 882803942651101196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16443416773) (lf 8707863078881247084556) (lf 16443416773) (lf 16443416773)) (lf 16980599003)) (node (node (lf 783713206178758790) (lf 1080971125838446656) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564857) (lf 135804585640030) (lf 1564857) (lf 1564857)) (node (lf 122609976598687) (lf 96767359057946) (lf 122609976598687) (lf 122609976598687)) (lf 3383707)) (node (node (lf 12684861595) (lf 123156980039726) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472885) (lf 7231754255613330292744) (lf 139101174472885) (lf 139101174472885)) (node (lf 1117024664420122792) (lf 936856486444400708) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3178821)) (node (node (lf 3154452519) (lf 8855301941074556616748) (lf 3154452519) (lf 3154452519)) (node (lf 1035941177349128326) (lf 8707800026287440527368) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1657395039200723052) (lf 1071965571556163654) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3539321))) (node (node (node (lf 1351813) (lf 1144021519011135528) (lf 1351813) (lf 1351813)) (node (lf 1071953480082833550) (lf 738668407637180430) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609976533143) (lf 8707601871202370748430) (lf 122609976533143) (lf 122609976533143)) (lf 139105000128748)) (node (node (lf 116558702723204) (lf 1144031966183538774) (lf 116558702723204) (lf 116558702723204)) (node (lf 4362543129) (lf 1071960077420576828) (lf 4362543129) (lf 4362543129)) (node (lf 15101321425) (lf 8707755000186771390490) (lf 15101321425) (lf 15101321425)) (lf 3375385)) (node (node (lf 14966579355) (lf 131956428636256) (lf 14966579355) (lf 14966579355)) (node (lf 4228341791) (lf 8781289765007005958152) (lf 4228341791) (lf 4228341791)) (node (lf 1941613) (lf 122057602891870) (lf 1941613) (lf 1941613)) (lf 3293521)) (node (node (lf 11342766245) (lf 135800021213210) (lf 11342766245) (lf 11342766245)) (node (lf 1695939) (lf 8190993956846249820172) (lf 1695939) (lf 1695939)) (lf 2056437) (lf 13087522846))) (node (node (node (lf 13355835527) (lf 1144021519279570988) (lf 13355835527) (lf 13355835527)) (node (lf 1080961229026328744) (lf 882790197346467866) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16846151899) (lf 7674728318260832927758) (lf 16846151899) (lf 16846151899)) (lf 1148555360443547838)) (node (node (lf 963857191810515078) (lf 1117019164512288870) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 138001394393243) (lf 936857582130823238) (lf 138001394393243) (lf 138001394393243)) (node (lf 16443613413) (lf 1071953479344177188) (lf 16443613413) (lf 16443613413)) (lf 3375401)) (node (node (lf 15033680028) (lf 6862963500321660567580) (lf 15033680028) (lf 15033680028)) (node (lf 1581121) (lf 7674584199774221926408) (lf 1581121) (lf 1581121)) (node (lf 139104127590573) (lf 8707800054874742849596) (lf 139104127590573) (lf 139104127590573)) (lf 3318163)) (node (node (lf 7181033517) (lf 98418102960136) (lf 7181033517) (lf 7181033517)) (node (lf 14027448519) (lf 8191093036038052151308) (lf 14027448519) (lf 14027448519)) (lf 8389566565) (lf 15033983072))) (node (node (node (lf 1155085) (lf 1144021519816441908) (lf 1155085) (lf 1155085)) (node (lf 11363716799950966136882) (lf 1071946878650048548) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1567320846488993820) (lf 8781713106670514438158) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 70926889525345)) (node (node (lf 87421711769747) (lf 131951865233436) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723839311925) (lf 1071971067906097203) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911047) (lf 891802894763343908) (lf 16040911047) (lf 16040911047)) (lf 3408183)) (node (node (lf 10773348923201055662114) (lf 8265006128515753967656) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1630403) (lf 8191201120230085984264) (lf 1630403) (lf 1630403)) (node (lf 140203907735783) (lf 936856483223175236) (lf 140203907735783) (lf 140203907735783)) (lf 3211631)) (node (node (lf 59927477723149) (lf 1071931485487259656) (lf 59927477723149) (lf 59927477723149)) (node (lf 131955422773452) (lf 846753704350023692) (lf 131955422773452) (lf 131955422773452)) (lf 974951) (lf 131954482479128))))) (node (node (node (node (node (lf 286727) (lf 878297595318222876) (lf 286727) (lf 286727)) (node (lf 130304812916909) (lf 135798813884424) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430150867) (lf 8781532961585907662860) (lf 14430150867) (lf 14430150867)) (lf 2023639)) (node (node (lf 112711552835717) (lf 1035935129162006586) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025317) (lf 135802303938620) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825498701855) (lf 7305649328194964455450) (lf 69825498701855) (lf 69825498701855)) (lf 70926620958785)) (node (node (lf 8043618171440365453450) (lf 102265856147496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 95509714830349899919622172) (lf 1071986461069115443) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16175128805) (lf 8781650068370359042084) (lf 16175128805) (lf 16175128805)) (lf 3359035)) (node (node (lf 99517413531813) (lf 8412499018511429255212) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459221260487139394) (lf 7674728314962298044424) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9372026984762366017742) (lf 1062957272789778500) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3441009))) (node (node (node (lf 1335443) (lf 878297596123529256) (lf 1335443) (lf 1335443)) (node (lf 7449468943) (lf 936847138179645452) (lf 7449468943) (lf 7449468943)) (node (lf 52232641470535) (lf 1071933685718958092) (lf 52232641470535) (lf 52232641470535)) (lf 16846119099)) (node (node (lf 1204243) (lf 1008922877850550356) (lf 1204243) (lf 1204243)) (node (lf 1466535) (lf 11812208691) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161194654) (lf 8707709964190497603610) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3244301)) (node (node (lf 1302559) (lf 105565599039546) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 8781280757807751200776) (lf 139100905971885) (lf 139100905971885)) (node (lf 1925227) (lf 936857585956028486) (lf 1925227) (lf 1925227)) (lf 3342661)) (node (node (lf 11745419427) (lf 9297969756748374245422) (lf 11745419427) (lf 11745419427)) (node (lf 5436399625) (lf 999873892657643528) (lf 5436399625) (lf 5436399625)) (node (lf 16175194289) (lf 1062963869859545168) (lf 16175194289) (lf 16175194289)) (lf 3383707))) (node (node (node (lf 4764803079) (lf 864785690951942188) (lf 4764803079) (lf 4764803079)) (node (lf 106114751783085) (lf 882803942785318926) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950549) (lf 999895883829723150) (lf 16711950549) (lf 16711950549)) (lf 2089087)) (node (node (lf 1237015) (lf 1117015865977405536) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 999906881429028932) (lf 12953526453) (lf 12953526453)) (node (lf 1876069) (lf 8781587012478017601562) (lf 1876069) (lf 1876069)) (lf 3162395)) (node (node (lf 14966841503) (lf 136355548954736) (lf 14966841503) (lf 14966841503)) (node (lf 12953575611) (lf 7231817306008113594376) (lf 12953575611) (lf 12953575611)) (node (lf 68727060930605) (lf 7674728343549600366652) (lf 68727060930605) (lf 68727060930605)) (lf 3424599)) (node (node (lf 97318121808009) (lf 806221308240166920) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925315) (lf 7231817308207136849932) (lf 1925315) (lf 1925315)) (lf 2056419) (lf 11677491246))) (node (node (node (lf 2751668233) (lf 1026927929101942830) (lf 2751668233) (lf 2751668233)) (node (lf 434227) (lf 1071941381091909658) (lf 434227) (lf 434227)) (node (lf 6510305309) (lf 7674737325460087685134) (lf 6510305309) (lf 6510305309)) (lf 70927023841377)) (node (node (lf 153935386189832) (lf 1144046255204073539) (lf 153935386189832) (lf 153935386189832)) (node (lf 1126003273486450842) (lf 1071965570347876403) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15369543845) (lf 846766898489557028) (lf 15369543845) (lf 15369543845)) (lf 3162411)) (node (node (lf 1335331) (lf 8265006121918684200988) (lf 1335331) (lf 1335331)) (node (lf 12953575601) (lf 846773496096194568) (lf 12953575601) (lf 12953575601)) (node (lf 9298240007368015970476) (lf 999902479959965756) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3457381)) (node (node (lf 1342130966965370914) (lf 1112496869227397128) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 16040714439) (lf 936845488912203788) (lf 16040714439) (lf 16040714439)) (lf 16712114405) (lf 16644595832)))) (node (node (node (node (lf 548899) (lf 1135014318951071772) (lf 548899) (lf 548899)) (node (lf 130303739076749) (lf 806234502648332300) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 8707754992490189996044) (lf 1744981) (lf 1744981)) (lf 16712114361)) (node (node (lf 918828892453707914) (lf 1144021520219095098) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857885867424759972) (lf 108863665078342) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12913153249393756520478) (lf 846773497304154138) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3162371)) (node (node (lf 1946378253) (lf 105564659515436) (lf 1946378253) (lf 1946378253)) (node (lf 106115557187757) (lf 130850474541107) (lf 106115557187757) (lf 106115557187757)) (node (lf 16175128745) (lf 891816092124102716) (lf 16175128745) (lf 16175128745)) (lf 3178813)) (node (node (lf 6641602578041397330052) (lf 6862999537914772619308) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276495052932) (lf 882780302345797640) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9372026984762097385646) (lf 8781587036667273412678) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3473779))) (node (node (node (lf 9463472261) (lf 963877533915988008) (lf 9463472261) (lf 9463472261)) (node (lf 105015240155279) (lf 1071933684510515212) (lf 105015240155279) (lf 105015240155279)) (node (lf 14967038163) (lf 7674539167076483022862) (lf 14967038163) (lf 14967038163)) (lf 8658067565)) (node (node (lf 1269907) (lf 1135023667417153620) (lf 1269907) (lf 1269907)) (node (lf 2023615) (lf 882808893070671932) (lf 2023615) (lf 2023615)) (node (lf 1843297) (lf 7674728324857902694426) (lf 1843297) (lf 1843297)) (lf 3162383)) (node (node (lf 52228882882575) (lf 131954281152576) (lf 52228882882575) (lf 52228882882575)) (node (lf 9298023808194401697964) (lf 792711608869699592) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 876643) (lf 108863463358534) (lf 876643) (lf 876643)) (lf 3195211)) (node (node (lf 8486285992611741450374) (lf 8855274923874838855732) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876635) (lf 5682236762817187397644) (lf 876635) (lf 876635)) (node (lf 132507057660081) (lf 1071978765695696990) (lf 132507057660081) (lf 132507057660081)) (lf 1138712))) (node (node (node (lf 79187223900077411688054791) (lf 1008913530458210348) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 132504104607919) (lf 1112503466699915278) (lf 132504104607919) (lf 132504104607919)) (node (lf 16644833494) (lf 7231970431693979353102) (lf 16644833494) (lf 16644833494)) (lf 115457138711704186634616894)) (node (node (lf 2080563219) (lf 1144037463741677664) (lf 2080563219) (lf 2080563219)) (node (lf 16711688377) (lf 1071964470836232243) (lf 16711688377) (lf 16711688377)) (node (lf 13134604253569890156580) (lf 1071941382300352538) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3326235)) (node (node (lf 122606218043535) (lf 139654889193596) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 8707556831907562078216) (lf 12819325103) (lf 12819325103)) (node (lf 13429788193594314407980) (lf 882808889648119868) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3195229)) (node (node (lf 11342749833) (lf 693629112828510216) (lf 11342749833) (lf 11342749833)) (node (lf 14027432133) (lf 8781343810401557757964) (lf 14027432133) (lf 14027432133)) (lf 1859763) (lf 13087752250))) (node (node (node (lf 92368171745412) (lf 1144021519413788718) (lf 92368171745412) (lf 92368171745412)) (node (lf 1482931) (lf 846775147242684452) (lf 1482931) (lf 1482931)) (node (lf 6510256157) (lf 891790800135438350) (lf 6510256157) (lf 6510256157)) (lf 70927023808577)) (node (node (lf 32437673615379) (lf 1144052856904466556) (lf 32437673615379) (lf 32437673615379)) (node (lf 35738222026797) (lf 135802974634054) (lf 35738222026797) (lf 35738222026797)) (node (lf 134705543946405) (lf 8707745998485074772004) (lf 134705543946405) (lf 134705543946405)) (lf 3309867)) (node (node (lf 1017911383462019235) (lf 9298185919634883772444) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953526449) (lf 999895883427069960) (lf 12953526449) (lf 12953526449)) (node (lf 69826572574823) (lf 8191246189211708604484) (lf 69826572574823) (lf 69826572574823)) (lf 3178861)) (node (node (lf 7315234853) (lf 936823494652878856) (lf 7315234853) (lf 7315234853)) (node (lf 16040714383) (lf 96766419533836) (lf 16040714383) (lf 16040714383)) (lf 16980549845) (lf 17047249022)))) (node (node (node (node (lf 1204357) (lf 878307491057238046) (lf 1204357) (lf 1204357)) (node (lf 1062946280693858444) (lf 846775145632071692) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916741) (lf 8707800028486463782924) (lf 14295916741) (lf 14295916741)) (lf 8255135803)) (node (node (lf 148437156880390) (lf 1008913531800387648) (lf 148437156880390) (lf 148437156880390)) (node (lf 417815) (lf 135803646115920) (lf 417815) (lf 417815)) (node (lf 140202833862815) (lf 999895884635029530) (lf 140202833862815) (lf 140202833862815)) (lf 3326211)) (node (node (lf 10537361549) (lf 131952938975276) (lf 10537361549) (lf 10537361549)) (node (lf 139100906021037) (lf 6051162634893771505672) (lf 139100906021037) (lf 139100906021037)) (node (lf 16711983273) (lf 1071960077219250236) (lf 16711983273) (lf 16711983273)) (lf 3375425)) (node (node (lf 8412526040113556504708) (lf 7084387488397454164012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 8781541966586139164680) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856946257) (lf 999907977518104646) (lf 62129856946257) (lf 62129856946257)) (lf 3408249))) (node (node (node (lf 1155205) (lf 1080971124227833896) (lf 1155205) (lf 1155205)) (node (lf 131404458745999) (lf 135799082319884) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967038103) (lf 7231862345302922264590) (lf 14967038103) (lf 14967038103)) (lf 8389500989)) (node (node (lf 14161240211) (lf 1080981571400237142) (lf 14161240211) (lf 14161240211)) (node (lf 3825639449) (lf 936852088599216188) (lf 3825639449) (lf 3825639449)) (node (lf 8657838161) (lf 882790197950447642) (lf 8657838161) (lf 8657838161)) (lf 3293455)) (node (node (lf 10671579287) (lf 123159530176596) (lf 10671579287) (lf 10671579287)) (node (lf 4362592315) (lf 7674485120582419595272) (lf 4362592315) (lf 4362592315)) (node (lf 16846266603) (lf 114361021497424) (lf 16846266603) (lf 16846266603)) (lf 3342667)) (node (node (lf 10920724715757726105608) (lf 9298185957018279116896) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1794253) (lf 7231763265011608305676) (lf 1794253) (lf 1794253)) (lf 811059) (lf 13087506460))) (node (node (node (lf 13355786375) (lf 1116999921515298860) (lf 13355786375) (lf 13355786375)) (node (lf 132504104607913) (lf 98418103107610) (lf 132504104607913) (lf 132504104607913)) (node (lf 745499) (lf 8707709957593427836942) (lf 745499) (lf 745499)) (lf 140203773386943)) (node (node (lf 10671546503) (lf 1135032463510175844) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550665754) (lf 107764153057348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 130307497681093) (lf 936845490522816548) (lf 130307497681093) (lf 130307497681093)) (lf 3227941)) (node (node (lf 15101075615) (lf 1008908577555300376) (lf 15101075615) (lf 15101075615)) (node (lf 17114325167) (lf 6936714436824497684488) (lf 17114325167) (lf 17114325167)) (node (lf 139104396091621) (lf 8781541995173441486908) (lf 139104396091621) (lf 139104396091621)) (lf 3162463)) (node (node (lf 12416524425) (lf 806234502379896840) (lf 12416524425) (lf 12416524425)) (node (lf 13758931085) (lf 7231862344203410636812) (lf 13758931085) (lf 13758931085)) (lf 8121131109) (lf 14362894422))) (node (node (node (lf 1155211) (lf 1080971125033140276) (lf 1155211) (lf 1155211)) (node (lf 1482805) (lf 936838887815667748) (lf 1482805) (lf 1482805)) (node (lf 1567305452923551772) (lf 936826796409225230) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 70926889590897)) (node (node (lf 10404368998033204142098) (lf 102265050841116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570860085) (lf 1112511167710609488) (lf 68723570860085) (lf 68723570860085)) (node (lf 13208400238163494748198) (lf 8191246171619522560036) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473717)) (node (node (lf 55528894308389) (lf 8412490003615593103390) (lf 55528894308389) (lf 55528894308389)) (node (lf 680003) (lf 7231970428395444469768) (lf 680003) (lf 680003)) (node (lf 13503521126143666995246) (lf 8191291225207982391364) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3309933)) (node (node (lf 33538124849165) (lf 1062924286098300936) (lf 33538124849165) (lf 33538124849165)) (node (lf 184725470445649) (lf 8191201122429109239820) (lf 184725470445649) (lf 184725470445649)) (lf 9298276040562678857908) (lf 116561319460888)))) (node (node (node (node (lf 1204359) (lf 1080971123556745246) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 882782500765073420) (lf 1433647) (lf 1433647)) (node (lf 1745093) (lf 8781650055176219508748) (lf 1745093) (lf 1745093)) (lf 16980598971)) (node (node (lf 927828394254614662) (lf 1116999922857476160) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1515687) (lf 129754386006124) (lf 1515687) (lf 1515687)) (node (lf 140202699579551) (lf 7231970438291049119770) (lf 140202699579551) (lf 140202699579551)) (lf 3490055)) (node (node (lf 103914386186381) (lf 125356003328046) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557073053) (lf 7305541231908302716936) (lf 106115557073053) (lf 106115557073053)) (node (lf 131956832239784) (lf 999906881227702340) (lf 131956832239784) (lf 131956832239784)) (lf 3195205)) (node (node (lf 6912548903) (lf 9298023798844391161900) (lf 6912548903) (lf 6912548903)) (node (lf 1035945575395639430) (lf 8781587002582412951560) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194349) (lf 8707863116264642429008) (lf 16175194349) (lf 16175194349)) (lf 3187075))) (node (node (node (lf 1613957) (lf 878297596391964716) (lf 1613957) (lf 1613957)) (node (lf 1071961176731410574) (lf 96766553120782) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 9076798001593970114710) (lf 846773496498847758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1139548161054703804)) (node (node (lf 116560313417874) (lf 1026943873429831776) (lf 116560313417874) (lf 116560313417874)) (node (lf 8120705081) (lf 891820490371940420) (lf 8120705081) (lf 8120705081)) (node (lf 1843409) (lf 8781541976481743814682) (lf 1843409) (lf 1843409)) (lf 3408153)) (node (node (lf 10671546511) (lf 136354475212896) (lf 10671546511) (lf 10671546511)) (node (lf 8523341883) (lf 639585922467348488) (lf 8523341883) (lf 8523341883)) (node (lf 62129722712165) (lf 1071986465498316908) (lf 62129722712165) (lf 62129722712165)) (lf 3342673)) (node (node (lf 97318121824393) (lf 16577331251) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794255) (lf 8707502790911056789516) (lf 1794255) (lf 1794255)) (lf 2007267) (lf 13087604776))) (node (node (node (lf 13355901063) (lf 878304193596047406) (lf 13355901063) (lf 13355901063)) (node (lf 1080969475564880044) (lf 891797393312735258) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14967070875) (lf 8191237152325639897102) (lf 14967070875) (lf 14967070875)) (lf 1148553160883421374)) (node (node (lf 153933305790472) (lf 1135033563021803622) (lf 153933305790472) (lf 153933305790472)) (node (lf 138001528610971) (lf 1112503470458011718) (lf 138001528610971) (lf 138001528610971)) (node (lf 15906676933) (lf 96768030146596) (lf 15906676933) (lf 15906676933)) (lf 3408169)) (node (node (lf 123158188507292) (lf 8412490002516081475612) (lf 123158188507292) (lf 123158188507292)) (node (lf 1441187619047702584) (lf 8191093033839028895752) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 139104127393965) (lf 8781587031169715273788) (lf 139104127393965) (lf 139104127393965)) (lf 3342687)) (node (node (lf 1342104577880981538) (lf 135801498304520) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14966989007) (lf 8781388846397831544844) (lf 14966989007) (lf 14966989007)) (lf 7852564565) (lf 15302418532))) (node (node (node (lf 17985404941) (lf 954870335869190202) (lf 17985404941) (lf 17985404941)) (node (lf 11363716797751741530148) (lf 1071955128611618852) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1826911) (lf 1062927585975828494) (lf 1826911) (lf 1826911)) (lf 70926889525313)) (node (node (lf 102815008792731) (lf 136349911810076) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221912093) (lf 1071971072536854608) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911015) (lf 8191291207615796346916) (lf 16040911015) (lf 16040911015)) (lf 3424567)) (node (node (lf 10773348927599370608674) (lf 8855446054063609479208) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1728707) (lf 8707709954294892953608) (lf 1728707) (lf 1728707)) (node (lf 132507192058031) (lf 8707863109667572662340) (lf 132507192058031) (lf 132507192058031)) (lf 3260783)) (node (node (lf 103915728511141) (lf 1071955126732570632) (lf 103915728511141) (lf 103915728511141)) (node (lf 1080987069898670284) (lf 7305793435686459179020) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 974935) (lf 136352529055768))))) (node (node (node (node (node (lf 548871) (lf 810733699330375708) (lf 548871) (lf 548871)) (node (lf 130304007577741) (lf 806222408020246540) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698602707) (lf 882782501369053196) (lf 14698602707) (lf 14698602707)) (lf 2039929)) (node (node (lf 774704907278172292) (lf 1080971125435793466) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12685058213) (lf 107764153450564) (lf 12685058213) (lf 12685058213)) (node (lf 52232909938719) (lf 7674584209669826576410) (lf 52232909938719) (lf 52232909938719)) (lf 70926084087873)) (node (node (lf 8043618172539877081226) (lf 95669054717996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 95509714816837451367415836) (lf 1071986465699643500) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16711999717) (lf 8781713118765142343716) (lf 16711999717) (lf 16711999717)) (lf 3440955)) (node (node (lf 125906229469349) (lf 9150368781461153497132) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276964839618) (lf 8191237149027105013768) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9372026984762366017710) (lf 1071964472044535876) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3482023))) (node (node (node (lf 1597587) (lf 878300894658461736) (lf 1597587) (lf 1597587)) (node (lf 61026049777679) (lf 1112503466565697548) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104422856248672278) (lf 792718206342217742) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9372081034554964132026)) (node (node (lf 1812127763) (lf 1035944475614822484) (lf 1812127763) (lf 1812127763)) (node (lf 1466519) (lf 12013928576) (lf 1466519) (lf 1466519)) (node (lf 9371954918371161129118) (lf 8781496940485470027802) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260685)) (node (node (lf 17044242358287) (lf 125356808634426) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100905971869) (lf 630578723212591112) (lf 139100905971869) (lf 139100905971869)) (node (lf 7449976939) (lf 999907980739330118) (lf 7449976939) (lf 7449976939)) (lf 3162439)) (node (node (lf 15503515811) (lf 9297996778346138517550) (lf 15503515811) (lf 15503515811)) (node (lf 5436383241) (lf 8781713103371979554824) (lf 5436383241) (lf 5436383241)) (node (lf 132507191877809) (lf 1071971069114302544) (lf 132507191877809) (lf 132507191877809)) (lf 3441023))) (node (node (node (lf 1543626759) (lf 878307491996762156) (lf 1543626759) (lf 1543626759)) (node (lf 132503030849709) (lf 1112496869630050318) (lf 132503030849709) (lf 132503030849709)) (node (lf 15034138836) (lf 1062946278613024782) (lf 15034138836) (lf 15034138836)) (lf 70927023726687)) (node (node (lf 1677910035) (lf 1135030259721961539) (lf 1677910035) (lf 1677910035)) (node (lf 12416622761) (lf 1112511166905303108) (lf 12416622761) (lf 12416622761)) (node (lf 59930162274341) (lf 936833393478991898) (lf 59930162274341) (lf 59930162274341)) (lf 3195163)) (node (node (lf 87421577519247) (lf 138554572243056) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575599) (lf 7305604282303086018568) (lf 12953575599) (lf 12953575599)) (node (lf 68726792429613) (lf 8191237177614407335996) (lf 68726792429613) (lf 68726792429613)) (lf 3490135)) (node (node (lf 11879653541) (lf 1112466082901360648) (lf 11879653541) (lf 11879653541)) (node (lf 1925339) (lf 7305604284502109274124) (lf 1925339) (lf 1925339)) (lf 2056403) (lf 13087653934))) (node (node (node (lf 1188972293469052934) (lf 1080971124630487086) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 483379) (lf 96768029515812) (lf 483379) (lf 483379)) (node (lf 6107602973) (lf 8191246159524894654478) (lf 6107602973) (lf 6107602973)) (lf 70927023841345)) (node (node (lf 32437673631771) (lf 1144046259834699888) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998078618) (lf 1112519963132674118) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134706081079493) (lf 7305793448880598712356) (lf 134706081079493) (lf 134706081079493)) (lf 3195179)) (node (node (lf 303139) (lf 8855301932278463594524) (lf 303139) (lf 303139)) (node (lf 106115557171377) (lf 882802293115224072) (lf 106115557171377) (lf 106115557171377)) (node (lf 9298226494919463764140) (lf 1062952874743267388) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3506533)) (node (node (lf 1417261) (lf 891787497708085256) (lf 1417261) (lf 1417261)) (node (lf 13893165199) (lf 999895883695505420) (lf 13893165199) (lf 13893165199)) (lf 16712114389) (lf 16912449603)))) (node (node (node (node (lf 1161964990027153414) (lf 878294296917508126) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 130304812884109) (lf 1112479277309526028) (lf 130304812884109) (lf 130304812884109)) (node (lf 5704933445) (lf 8781541968785162420236) (lf 5704933445) (lf 5704933445)) (lf 2039993)) (node (node (lf 7527046286980775231620) (lf 954870336271843392) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 466995) (lf 135802975027270) (lf 466995) (lf 466995)) (node (lf 12913288357932669026334) (lf 882802294323183642) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3195139)) (node (node (lf 4093878299) (lf 123156845821996) (lf 4093878299) (lf 4093878299)) (node (lf 106115557187741) (lf 130853897240686) (lf 106115557187741) (lf 106115557187741)) (node (lf 16711999657) (lf 936852088397889596) (lf 16711999657) (lf 16711999657)) (lf 3277117)) (node (node (lf 8412526040113757855906) (lf 7084360466799689891884) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670172895966150788) (lf 7674737322161552801800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9372022478413690945710) (lf 936857582734803014) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3539315))) (node (node (node (lf 1122437) (lf 1008913530189774888) (lf 1122437) (lf 1122437)) (node (lf 131404458762415) (lf 1071955127001006092) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134471) (lf 8781343811501069385742) (lf 14430134471) (lf 14430134471)) (lf 70926889492541)) (node (node (lf 1728659) (lf 1144030866671910996) (lf 1728659) (lf 1728659)) (node (lf 2023591) (lf 1112496872717058108) (lf 2023591) (lf 2023591)) (node (lf 6510338129) (lf 8191237158922709663770) (lf 6510338129) (lf 6510338129)) (lf 3211535)) (node (node (lf 52231030431759) (lf 136352327729216) (lf 52231030431759) (lf 52231030431759)) (node (lf 9298023808194401697948) (lf 6936615357632695353352) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1007723) (lf 999913478297469008) (lf 1007723) (lf 1007723)) (lf 3244363)) (node (node (lf 1384489) (lf 8412724220483030745172) (lf 1384489) (lf 1384489)) (node (lf 181426532859970) (lf 6051171644292049518604) (lf 181426532859970) (lf 181426532859970)) (node (lf 16174948529) (lf 1071986462277091436) (lf 16174948529) (lf 16174948529)) (lf 1597464))) (node (node (node (lf 9597689991) (lf 1026927928967725100) (lf 9597689991) (lf 9597689991)) (node (lf 106114751766697) (lf 1071934784022142990) (lf 106114751766697) (lf 106114751766697)) (node (lf 16644833492) (lf 7305757407988951777294) (lf 16644833492) (lf 16644833492)) (lf 115457138711701987074490430)) (node (node (lf 5838725143) (lf 1035953271707844708) (lf 5838725143) (lf 5838725143)) (node (lf 1116998273120764072) (lf 1071964475467087940) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 15906676963) (lf 846773497975242788) (lf 15906676963) (lf 15906676963)) (lf 3440927)) (node (node (lf 8191210140077751713934) (lf 774706000279355416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325087) (lf 8781343808202534502408) (lf 12819325087) (lf 12819325087)) (node (lf 13429788191944845590572) (lf 7674737350748855124028) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3277149)) (node (node (lf 101716705222793) (lf 806229004821676040) (lf 101716705222793) (lf 101716705222793)) (node (lf 15906513101) (lf 693631317019148300) (lf 15906513101) (lf 15906513101)) (lf 1728691) (lf 12886040640))) (node (node (node (lf 92368171745412) (lf 878307492533633076) (lf 92368171745412) (lf 92368171745412)) (node (lf 1532083) (lf 882803944261713956) (lf 1532083) (lf 1532083)) (node (lf 8389402653) (lf 8191291195521168441358) (lf 8389402653) (lf 8389402653)) (lf 70927023743073)) (node (node (lf 50031738740763) (lf 11543085080) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723839311931) (lf 999913472794427443) (lf 68723839311931) (lf 68723839311931)) (node (lf 9003074083391570215076) (lf 8781532974780047196196) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326251)) (node (node (lf 1351717) (lf 6420241643651337650206) (lf 1351717) (lf 1351717)) (node (lf 869299194305118384) (lf 1062946278210371592) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 69826572574767) (lf 8707755023276515573828) (lf 69826572574767) (lf 69826572574767)) (lf 3195245)) (node (node (lf 4094009357) (lf 936847137911209992) (lf 4094009357) (lf 4094009357)) (node (lf 8781650092566125265038) (lf 7231970430594467725324) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16980549813) (lf 94562496643096)))) (node (node (node (node (lf 1335429) (lf 954870333990141982) (lf 1335429) (lf 1335429)) (node (lf 1062952877965025420) (lf 1112492471449255948) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1745107) (lf 8781587004781436207116) (lf 1745107) (lf 1745107)) (lf 17114833147)) (node (node (lf 148437157003279) (lf 1026927930309902400) (lf 148437157003279) (lf 148437157003279)) (node (lf 93696104730989123072213014) (lf 122057602613299) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699612375) (lf 1062946279418331162) (lf 140202699612375) (lf 140202699612375)) (lf 3416479)) (node (node (lf 12684861595) (lf 138550008840236) (lf 12684861595) (lf 12684861595)) (node (lf 106115557138605) (lf 792710509358055432) (lf 106115557138605) (lf 106115557138605)) (node (lf 16712081577) (lf 103365905219644) (lf 16712081577) (lf 16712081577)) (lf 3440961)) (node (node (lf 8412526040113757855876) (lf 8264979109117012951084) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035945575865442498) (lf 891787501600555016) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 70926084202577) (lf 8781713137456840015942) (lf 70926084202577) (lf 70926084202577)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 1116999921246863400) (lf 11074117765) (lf 11074117765)) (node (lf 855780697969049742) (lf 693632411363393550) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430036119) (lf 7305649321597894688782) (lf 14430036119) (lf 14430036119)) (lf 139105067180221)) (node (node (lf 14295670941) (lf 1117010368419266646) (lf 14295670941) (lf 14295670941)) (node (lf 8120639541) (lf 1112503469786923068) (lf 8120639541) (lf 8120639541)) (node (lf 15101321425) (lf 7674737332057157451802) (lf 15101321425) (lf 15101321425)) (lf 3326223)) (node (node (lf 10671579279) (lf 125358687682646) (lf 10671579279) (lf 10671579279)) (node (lf 4362592303) (lf 8190993954647226564616) (lf 4362592303) (lf 4362592303)) (node (lf 16040943843) (lf 1062971569662165086) (lf 16040943843) (lf 16040943843)) (lf 3178833)) (node (node (lf 1333096278779019272) (lf 9298240000213807661152) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1925325) (lf 7305550241306580729868) (lf 1925325) (lf 1925325)) (lf 111830139851395718072385586) (lf 10604339230))) (node (node (node (lf 10134610055) (lf 1135014320024813612) (lf 10134610055) (lf 10134610055)) (node (lf 864788446912544936) (lf 846761396367941658) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376087579) (lf 846754803861651470) (lf 6376087579) (lf 6376087579)) (lf 1148555360443678942)) (node (node (lf 14429708439) (lf 1144039662764933220) (lf 14429708439) (lf 14429708439)) (node (lf 105016045559963) (lf 936857579513495603) (lf 105016045559963) (lf 105016045559963)) (node (lf 130307497681061) (lf 999895885306118180) (lf 130307497681061) (lf 130307497681061)) (lf 3309861)) (node (node (lf 15101075613) (lf 9297870667660967264284) (lf 15101075613) (lf 15101075613)) (node (lf 17114325151) (lf 7231862342004387381256) (lf 17114325151) (lf 17114325151)) (node (lf 139104396091565) (lf 891816088902877244) (lf 139104396091565) (lf 139104396091565)) (lf 3211615)) (node (node (lf 6789194545579406164104) (lf 1112479277041090568) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15906480269) (lf 7305649320498383061004) (lf 15906480269) (lf 15906480269)) (lf 8121131093) (lf 15033524320))) (node (node (node (lf 1171595) (lf 1116999922052169780) (lf 1171595) (lf 1171595)) (node (lf 33538930286629) (lf 936847139790258212) (lf 33538930286629) (lf 33538930286629)) (node (lf 1567320846489042972) (lf 8707863079980758712334) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 70926889590881)) (node (node (lf 10404369013426501156891) (lf 105563585773596) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570860061) (lf 1062963873282097232) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911075) (lf 8707755005684329529380) (lf 16040911075) (lf 16040911075)) (lf 3506485)) (node (node (lf 55528894341157) (lf 8486276979910565527582) (lf 55528894341157) (lf 55528894341157)) (node (lf 811075) (lf 7305757404690416893960) (lf 811075) (lf 811075)) (node (lf 13503584177088541573166) (lf 8707800059272789360708) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3342701)) (node (node (lf 59927477723173) (lf 1062947927477813256) (lf 59927477723173) (lf 59927477723173)) (node (lf 1080987069898670284) (lf 8707709956493916209164) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 991351) (lf 123158389325848)))) (node (node (node (node (lf 1335431) (lf 1116999920575774750) (lf 1335431) (lf 1335431)) (node (lf 3154436111) (lf 1112496869495832588) (lf 3154436111) (lf 3154436111)) (node (lf 2007253) (lf 999876091680899084) (lf 2007253) (lf 2007253)) (lf 17114816731)) (node (node (lf 927837190347636870) (lf 1135014321366990912) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1515671) (lf 135805525164140) (lf 1515671) (lf 1515671)) (node (lf 140202699514015) (lf 7305757414586021543962) (lf 140202699514015) (lf 140202699514015)) (lf 3227913)) (node (node (lf 1286285) (lf 102266661453876) (lf 1286285) (lf 1286285)) (node (lf 139101174472877) (lf 7674476113383164837896) (lf 139101174472877) (lf 139101174472877)) (node (lf 136354878750888) (lf 1062957276011003972) (lf 136354878750888) (lf 136354878750888)) (lf 3227973)) (node (node (lf 6912598055) (lf 9298167914032467279916) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489704943750) (lf 936823497874341896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192107217) (lf 8781650092559614853200) (lf 132507192107217) (lf 132507192107217)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 878300894926897196) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715618958) (lf 98418103009294) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101255893) (lf 882802293517877262) (lf 15101255893) (lf 15101255893)) (lf 139105000128700)) (node (node (lf 116560313335940) (lf 1035951072684589152) (lf 116560313335940) (lf 116560313335940)) (node (lf 3825541145) (lf 1112497972765573188) (lf 3825541145) (lf 3825541145)) (node (lf 6913040483) (lf 891797397205205018) (lf 6913040483) (lf 6913040483)) (lf 3424537)) (node (node (lf 14966579351) (lf 139653010145376) (lf 14966579351) (lf 14966579351)) (node (lf 4228243487) (lf 6051225685288554807304) (lf 4228243487) (lf 4228243487)) (node (lf 68727060930667) (lf 129754184286316) (lf 68727060930667) (lf 68727060930667)) (lf 3391829)) (node (node (lf 11879653543) (lf 135802974158899) (lf 11879653543) (lf 11879653543)) (node (lf 1925327) (lf 8781289767206029213708) (lf 1925327) (lf 1925327)) (lf 2007251) (lf 11543273516))) (node (node (node (lf 13356032135) (lf 878307492130979886) (lf 13356032135) (lf 13356032135)) (node (lf 1080969475564880040) (lf 936833390257528858) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14698569883) (lf 8707745986390446866446) (lf 14698569883) (lf 14698569883)) (lf 9408965512754617893054)) (node (node (lf 153935386189846) (lf 1144040762276560998) (lf 153935386189846) (lf 153935386189846)) (node (lf 855787295844221082) (lf 1112511167039520838) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15906676901) (lf 7231970443788607258660) (lf 15906676901) (lf 15906676901)) (lf 3457321)) (node (node (lf 123158188507292) (lf 8855211860285916020764) (lf 123158188507292) (lf 123158188507292)) (node (lf 11806492703664705601592) (lf 8707601867903835865096) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9298240007368016167116) (lf 936852085176664124) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3514795)) (node (node (lf 1342130966160048162) (lf 846751500763291656) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 16040730831) (lf 846773496364630028) (lf 16040730831) (lf 16040730831)) (lf 7852564533) (lf 15436636262))) (node (node (node (lf 17985536013) (lf 963877535123947578) (lf 17985536013) (lf 17985536013)) (node (lf 103916265447589) (lf 98417297588260) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701915) (lf 1071934785230585870) (lf 69825498701915) (lf 69825498701915)) (lf 70926889394241)) (node (node (lf 6862900449933387776138) (lf 138548935098396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311901) (lf 1071971068510322768) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 8707800041680603316260) (lf 15503777959) (lf 15503777959)) (lf 3473719)) (node (node (lf 10773348927599370633253) (lf 9371954888128416448552) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1859779) (lf 8781496930589865377800) (lf 1859779) (lf 1859779)) (node (lf 140203907735727) (lf 8781650085962545086532) (lf 140203907735727) (lf 140203907735727)) (lf 3285391)) (node (node (lf 97318390243469) (lf 1112519958971924488) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429430990) (lf 7674728317161321299980) (lf 131956429430990) (lf 131956429430990)) (lf 2040055) (lf 138551552344088))))) (node (node (node (node (node (lf 286739) (lf 878304192388087836) (lf 286739) (lf 286739)) (node (lf 103915460010125) (lf 806229005090111500) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 7674737324360576057356) (lf 14430134419) (lf 14430134419)) (lf 1693419988264583224)) (node (node (lf 918820095354028164) (lf 1116999922454822970) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16443220149) (lf 135802840809540) (lf 16443220149) (lf 16443220149)) (node (lf 69825364418591) (lf 8191093043734633545754) (lf 69825364418591) (lf 69825364418591)) (lf 116061638510497148659695712)) (node (node (lf 1286173) (lf 98967589650476) (lf 1286173) (lf 1286173)) (node (lf 95509714830349899516968988) (lf 1071986461673111660) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504023721) (lf 1062939680603734052) (lf 15504023721) (lf 15504023721)) (lf 3506491)) (node (node (lf 125905424130181) (lf 9297942734051098345516) (lf 125905424130181) (lf 125905424130181)) (node (lf 954875284410613892) (lf 8707745983091911983112) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8855513644349823500462) (lf 8191291226307494019142) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391859))) (node (node (node (lf 1597603) (lf 878307491728326696) (lf 1597603) (lf 1597603)) (node (lf 97318524477583) (lf 999897532962947084) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419007622332438) (lf 7231817309306648477710) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2072701)) (node (node (lf 10109185075051814371347) (lf 1080980471888609364) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1564839) (lf 11812208759) (lf 1564839) (lf 1564839)) (node (lf 9371954918370892693662) (lf 846761400931418138) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3293453)) (node (node (lf 34636696870927) (lf 138550948364346) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100905906333) (lf 5682236760618164142088) (lf 139100905906333) (lf 139100905906333)) (node (lf 893035) (lf 1062958375522631750) (lf 893035) (lf 893035)) (lf 3211591)) (node (node (lf 11745419399) (lf 9298023799943902789678) (lf 11745419399) (lf 11745419399)) (node (lf 745539) (lf 1062924287440945160) (lf 745539) (lf 745539)) (node (lf 16175177937) (lf 8781713150650979549278) (lf 16175177937) (lf 16175177937)) (lf 3211649))) (node (node (node (lf 2617368583) (lf 954870334929666092) (lf 2617368583) (lf 2617368583)) (node (lf 106114751783081) (lf 936826793187762190) (lf 106114751783081) (lf 106114751783081)) (node (lf 136354475983060) (lf 1071953477867782158) (lf 136354475983060) (lf 136354475983060)) (lf 70927023726655)) (node (node (lf 2080579607) (lf 1135030264486920288) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 1062957276212330564) (lf 16711622837) (lf 16711622837)) (node (lf 13134604257418382426180) (lf 8781650062872800903194) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3277083)) (node (node (lf 105014032031887) (lf 139654083887216) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575583) (lf 7674539163777948139528) (lf 12953575583) (lf 12953575583)) (node (lf 13429788193594314408036) (lf 8707746011679214305340) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539287)) (node (node (lf 101716168319113) (lf 639585917299965960) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794187) (lf 7674539165976971395084) (lf 1794187) (lf 1794187)) (lf 2056371) (lf 13087703092))) (node (node (node (lf 92368171745412) (lf 1116999921649516590) (lf 92368171745412) (lf 92368171745412)) (node (lf 417827) (lf 98418103189540) (lf 417827) (lf 417827)) (node (lf 8389353501) (lf 8707754993589701623822) (lf 8389353501) (lf 8389353501)) (lf 70927023808625)) (node (node (lf 32437539397651) (lf 1135043458626453624) (lf 32437539397651) (lf 32437539397651)) (node (lf 1548349) (lf 108860241657907) (lf 1548349) (lf 1548349)) (node (lf 134706081079461) (lf 7674728330355460833316) (lf 134706081079461) (lf 134706081079461)) (lf 3244331)) (node (node (lf 11208532131) (lf 8412670146501176623132) (lf 11208532131) (lf 11208532131)) (node (lf 12953559225) (lf 891809492369981448) (lf 12953559225) (lf 12953559225)) (node (lf 9298240007367613317292) (lf 1071960073998024764) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3457383)) (node (node (lf 4094009381) (lf 891811141637423112) (lf 4094009381) (lf 4094009381)) (node (lf 16040845519) (lf 1062946278478807052) (lf 16040845519) (lf 16040845519)) (lf 16712114357) (lf 16913031292)))) (node (node (node (node (lf 1106053) (lf 774706001822973982) (lf 1106053) (lf 1106053)) (node (lf 846773498580074636) (lf 98418102992908) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7852433477) (lf 891789700623810572) (lf 7852433477) (lf 7852433477)) (lf 8389615675)) (node (node (lf 1171471) (lf 963877535526600768) (lf 1171471) (lf 1171471)) (node (lf 466967) (lf 114361021104179) (lf 466967) (lf 466967)) (node (lf 12913288357932668993566) (lf 891809493577941018) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3227907)) (node (node (lf 4093878285) (lf 125355869110316) (lf 4093878285) (lf 4093878285)) (node (lf 139101174472891) (lf 5239505895649074839560) (lf 139101174472891) (lf 139101174472891)) (node (lf 16712081637) (lf 999902483181191228) (lf 16712081637) (lf 16712081637)) (lf 3309885)) (node (node (lf 8412490009117514285188) (lf 9150395803058917769260) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 8191246156226359771144) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 8707863110767084290118) (lf 1974385) (lf 1974385)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 1026927928699289640) (lf 11074084997) (lf 11074084997)) (node (lf 131403519221903) (lf 1112519959240359948) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134423) (lf 792723703900438542) (lf 14430134423) (lf 14430134423)) (lf 8658067517)) (node (node (lf 10403111059) (lf 1008923977362178134) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361316282518) (lf 891816085010481203) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8657838175) (lf 8707745992987516633114) (lf 8657838175) (lf 8657838175)) (lf 3244303)) (node (node (lf 10551960982613777399830) (lf 138551351017536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9298023808194401632412) (lf 7231763262812585050120) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16040960235) (lf 1062963873080770640) (lf 16040960235) (lf 16040960235)) (lf 3260747)) (node (node (lf 31338833158153) (lf 9298185950421209350228) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695949) (lf 792711609138135052) (lf 1695949) (lf 1695949)) (lf 1085498367919390896) (lf 10470121500))) (node (node (node (lf 10134560903) (lf 1035935128222482476) (lf 10134560903) (lf 10134560903)) (node (lf 132503030833321) (lf 98415821193230) (lf 132503030833321) (lf 132503030833321)) (node (lf 1794139) (lf 7674692289463813898254) (lf 1794139) (lf 1794139)) (lf 140204578824415)) (node (node (lf 10671546515) (lf 1080989267981631588) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 1071964471440556100) (lf 1531963) (lf 1531963)) (node (lf 15369789637) (lf 882802294994272292) (lf 15369789637) (lf 15369789637)) (lf 3490079)) (node (node (lf 12953313437) (lf 810742494416699416) (lf 12953313437) (lf 12953313437)) (node (lf 17114325179) (lf 693629117995892744) (lf 17114325179) (lf 17114325179)) (node (lf 13429788193594314358828) (lf 8191246184813662093372) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3293533)) (node (node (lf 12416589993) (lf 1112473779482869768) (lf 12416589993) (lf 12416589993)) (node (lf 14027432077) (lf 792723703766220812) (lf 14027432077) (lf 14027432077)) (lf 9224480056518695862450) (lf 13087801408))) (node (node (node (lf 11275411590) (lf 1008913530995081268) (lf 11275411590) (lf 11275411590)) (node (lf 1466531) (lf 1112496871106445348) (lf 1466531) (lf 1466531)) (node (lf 8389304349) (lf 8707800029585975410702) (lf 8389304349) (lf 8389304349)) (lf 70927023743041)) (node (node (lf 50031738707987) (lf 94568469331996) (lf 50031738707987) (lf 50031738707987)) (node (lf 33539064504365) (lf 999913478498795600) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 882795695508586532) (lf 1892455) (lf 1892455)) (lf 3375413)) (node (node (lf 29140078370853) (lf 6641602572536254922782) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 1071953477465128968) (lf 565315) (lf 565315)) (node (lf 69826438291503) (lf 8781541999571487998020) (lf 69826438291503) (lf 69826438291503)) (lf 3244397)) (node (node (lf 7315365933) (lf 1112503466297262088) (lf 7315365933) (lf 7315365933)) (node (lf 1712209) (lf 7305757406889440149516) (lf 1712209) (lf 1712209)) (lf 16443547829) (lf 107213926793240)))) (node (node (node (node (lf 1597573) (lf 1008913529518686238) (lf 1597573) (lf 1597573)) (node (lf 1062952877763625100) (lf 882782497342382092) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916741) (lf 936825696897597452) (lf 14295916741) (lf 14295916741)) (lf 16980599019)) (node (node (lf 1215997190170861574) (lf 1035935129564659776) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1515699) (lf 122057804611678) (lf 1515699) (lf 1515699)) (node (lf 140202699612319) (lf 1071953478673088538) (lf 140202699612319) (lf 140202699612319)) (lf 3482023)) (node (node (lf 10537361549) (lf 139649520484396) (lf 10537361549) (lf 10537361549)) (node (lf 106115557138589) (lf 6936606350433440595976) (lf 106115557138589) (lf 106115557138589)) (node (lf 136355549855972) (lf 891820490170613828) (lf 136355549855972) (lf 136355549855972)) (lf 3547567)) (node (node (lf 1368103) (lf 9297996777246626889772) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 8191291192222633558024) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 70926084186193) (lf 1062958372301406278) (lf 70926084186193) (lf 70926084186193)) (lf 3473785))) (node (node (node (lf 13221601413) (lf 1135014319756378152) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176731410598) (lf 806229005224329230) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609976631447) (lf 7674584203072756809742) (lf 122609976631447) (lf 122609976631447)) (lf 139104664527037)) (node (node (lf 98966516678788) (lf 1135024766928781398) (lf 98966516678788) (lf 98966516678788)) (node (lf 4362543145) (lf 1071960072789655603) (lf 4362543145) (lf 4362543145)) (node (lf 1843423) (lf 8191246166121964421146) (lf 1843423) (lf 1843423)) (lf 3424531)) (node (node (lf 12819095707) (lf 125359358771296) (lf 12819095707) (lf 12819095707)) (node (lf 4362592287) (lf 8707502788712033533960) (lf 4362592287) (lf 4362592287)) (node (lf 16846282987) (lf 1071978768916922462) (lf 16846282987) (lf 16846282987)) (lf 3211601)) (node (node (lf 97318121824421) (lf 135799215906830) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679499) (lf 7674485122781442850828) (lf 1679499) (lf 1679499)) (lf 2023669) (lf 10603749406))) (node (node (node (lf 11208351879) (lf 1144008871808360492) (lf 11208351879) (lf 11208351879)) (node (lf 8855301943827497320616) (lf 882803943590625306) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967070931) (lf 7305793436785970806798) (lf 14967070931) (lf 14967070931)) (lf 1148555360443678910)) (node (node (lf 14429642887) (lf 1080990367493259366) (lf 14429642887) (lf 14429642887)) (node (lf 138001528627387) (lf 936857586157355078) (lf 138001528627387) (lf 138001528627387)) (node (lf 125909316706469) (lf 1062946280089419812) (lf 125909316706469) (lf 125909316706469)) (lf 3326245)) (node (node (lf 12886196380) (lf 6641602571436743295004) (lf 12886196380) (lf 12886196380)) (node (lf 9371810785588751483038) (lf 7305649318299359805448) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 139104127590605) (lf 8191291220809935880252) (lf 139104127590605) (lf 139104127590605)) (lf 3277151)) (node (node (lf 3959808045) (lf 96766150467592) (lf 3959808045) (lf 3959808045)) (node (lf 1062963875027648652) (lf 7674584201973245181964) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8121131061) (lf 15033172035))) (node (node (node (lf 1269899) (lf 1135014320561684532) (lf 1269899) (lf 1269899)) (node (lf 93091568025198314593337380) (lf 1112503468176310308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1567320846086340636) (lf 999877191192526862) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 70926889590849)) (node (node (lf 10404369013426366930962) (lf 125354795368476) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738221977645) (lf 1112518864292118608) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504007367) (lf 8781541981979301953572) (lf 15504007367) (lf 15504007367)) (lf 3359031)) (node (node (lf 10773132750418941878306) (lf 9371720695450234617886) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1614019) (lf 7674692286165279014920) (lf 1614019) (lf 1614019)) (node (lf 13503584177088541540398) (lf 8781587035567761784900) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3162479)) (node (node (lf 59926403915789) (lf 1112518859460280328) (lf 59926403915789) (lf 59926403915789)) (node (lf 123159329751244) (lf 8781496932788888633356) (lf 123159329751244) (lf 123159329751244)) (lf 1040503) (lf 125357412614168)))) (node (node (node (node (lf 1597575) (lf 1144021518340046878) (lf 1597575) (lf 1597575)) (node (lf 7449468967) (lf 891811141905858572) (lf 7449468967) (lf 7449468967)) (node (lf 16443416773) (lf 8781713105571002810380) (lf 16443416773) (lf 16443416773)) (lf 17114816699)) (node (node (lf 927837191354310794) (lf 1144021520621748288) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 2023609) (lf 130853695766579) (lf 2023609) (lf 2023609)) (node (lf 9371954918371161194702) (lf 7674692296060883664922) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3178765)) (node (node (lf 1548445) (lf 105565196386356) (lf 1548445) (lf 1548445)) (node (lf 139101174472861) (lf 8190984947447971807240) (lf 139101174472861) (lf 139101174472861)) (node (lf 136355549855912) (lf 1071964475265761348) (lf 136355549855912) (lf 136355549855912)) (lf 3260741)) (node (node (lf 11745435815) (lf 9298185928430976794668) (lf 11745435815) (lf 11745435815)) (node (lf 5436399685) (lf 8707863076682223829000) (lf 5436399685) (lf 5436399685)) (node (lf 132507192107185) (lf 999913475076243536) (lf 132507192107185) (lf 132507192107185)) (lf 3416479))) (node (node (node (lf 1105927) (lf 837764093187670060) (lf 1105927) (lf 1105927)) (node (lf 1071961176664227982) (lf 846754799298174990) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711868629) (lf 891809492772634638) (lf 16711868629) (lf 16711868629)) (lf 139105000063164)) (node (node (lf 954862087519223940) (lf 1080987063388209219) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8120639529) (lf 936856486645727300) (lf 8120639529) (lf 8120639529)) (node (lf 15504007331) (lf 8191291202118238208026) (lf 15504007331) (lf 15504007331)) (lf 3473689)) (node (node (lf 12819095695) (lf 126459138850916) (lf 12819095695) (lf 12819095695)) (node (lf 8523341871) (lf 792718205939564552) (lf 8523341871) (lf 8523341871)) (node (lf 68727060930661) (lf 130853695914094) (lf 68727060930661) (lf 68727060930661)) (lf 3490133)) (node (node (lf 11342766217) (lf 135803645329459) (lf 11342766217) (lf 11342766217)) (node (lf 1695883) (lf 639588121490604044) (lf 1695883) (lf 1695883)) (lf 2007219) (lf 13087637548))) (node (node (node (lf 7305658333200028598407) (lf 954870335063883822) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1080969475564863656) (lf 936833392875012122) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16846119067) (lf 8781532962685419290638) (lf 16846119067) (lf 16846119067)) (lf 70927023841401)) (node (node (lf 1261038683667218440) (lf 1117024662070427760) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1126004373065261234) (lf 1062958370958917683) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16443547845) (lf 7305757420083579682852) (lf 16443547845) (lf 16443547845)) (lf 3506473)) (node (node (lf 15033958558) (lf 9297933718055750565916) (lf 15033958558) (lf 15033958558)) (node (lf 1441222253865320504) (lf 8781388844198808289288) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 9298240007368016167084) (lf 8707863105269526151228) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375461)) (node (node (lf 1342130966965370924) (lf 846775145363636232) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14027448463) (lf 882802293383659532) (lf 14027448463) (lf 14027448463)) (lf 7852433461) (lf 16107044931))) (node (node (node (lf 147337511141389) (lf 1008913531397734458) (lf 147337511141389) (lf 147337511141389)) (node (lf 12685090997) (lf 103365904662579) (lf 12685090997) (lf 12685090997)) (node (lf 69825498701911) (lf 792723704705744922) (lf 69825498701911) (lf 69825498701911)) (lf 70926621089889)) (node (node (lf 8043492070650799079562) (lf 139648446742556) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570810909) (lf 114361222824016) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407143526599) (lf 8781587017975575740452) (lf 131407143526599) (lf 131407143526599)) (lf 3506487)) (node (node (lf 99517145063587) (lf 6641611587432091074604) (lf 99517145063587) (lf 99517145063587)) (node (lf 1613893) (lf 846751505326768136) (lf 1613893) (lf 1613893)) (node (lf 140203773452463) (lf 999906878006476868) (lf 140203773452463) (lf 140203773452463)) (lf 3309935)) (node (node (lf 130304007577765) (lf 74775381041160) (lf 130304007577765) (lf 130304007577765)) (node (lf 131956429430988) (lf 8191237151226128269324) (lf 131956429430988) (lf 131956429430988)) (lf 2089207) (lf 774704902311346204))))))
set_option maxRecDepth 524288 in
private def p30541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d404d4db780ea36da044c0730111021e03980868877180c21d409d87d6027276fc3df1ce526c62fa89b09b6b0ddc6da4edd8aea12343bec77b0eaf1df43ab4edb80a63b6601680689daf0abc14080b69dab04dc09982ae9da70f847214ed1844e0aba3bfc7590efd137e26784df0b9d3b3e32285748d431e743504ecd86d63b12765c039031d1a863508ec89d8b013c7624ec983e201f2763c363045a0972762c051055d3b0e39b8eb500f501c60e8806f80de003c0384ec18c6611d23c3c2950b6a1e1c37c419583920aba0c6c195002a063204ec07500ae08c404e4ebf858a02da75ec00701ed3aee0e982ae8e030a5438b87008d8b1e743624eb98bc218ea4cac2d113293ade1bb83cb070d3ab603a845b02923ab275ac79d0d413ace25a83f49d630ddc01e83889d5f18ac6a5418784da061a756c0ff0036026a5e4c10f021a2f22755c61d0cb13aa61a982369d4f0134752c02d00cd3a8e04f857d09493a8627181909d3f04740ac4e9d8c66152a74dce971ab11dce35387590ee63a662a58e978c56357274ac0f7000e0782749c033022e02ac05f4e91803a063a367c75d0d9d3a3e2398e8d8e961cda3b6c76d0f3a1cda3a1c7950e853a2e0cf823685bf09b416f4e898a6e14d42e74e878dd21b1c07a473d86ee00c41c446bb8d761cf2742c65309493a0e30d82de9d030df42e74e7f895e11d273ec27302f939ee371876a9cf3102c23b470d8efa1c32354c7110d5139de084807e8e971e743a54e7586ee0f4c01b84e3071139ce03a804d013539c630185ff095139be1d983af1cdb180c2ff849e9cd70ed41d784f90b46161a305c60b0b9d39a613981908d8f1df43634e67846a1632732c16d0425398e27c85829c7738ec03e4e61883602e272fc1fb04a9397620d80ab1cb700ec05c4e598a9636f403f474f8f821d3a72ac27104de00a271dcdbd0a9536ee27c8398954f2a8c0df82ae9547074c03647e9827604fc15747cd833613c23e4cdbd0a911f063ac87728f6b0f4c04644a7807a0e2a251c4a70776128a3d7c3bd078a128237bc5ff069e1bda32cc5ff0cb11eae018838a85bb09b416e47a382ca36ea3d0c6a90a4e1c44399c73307591c6e35487110e750b761a682dc8e2b0b2c1a4836c8d3b1e3c34e47138d5a19363ce876c878f145422542d384ca039416943bf84ca0b4a1afc455025203ca0cbc04700f9049e3ce871a808b049c02287b4824f01dc64c8075189204a40928127154e01cc5f58aa3077e042c3d781550f561f3415c835f0e2a1c4c3ca87a30df61e8414a8197043a1f0411c82350ad20d4c32687e8877f01dc64c8075189204a469c8123078e0efc72a84a51c761f24168811f1a29393e2d083f4808b39543d5814f0f9a0ae4727812300ea3124553807317d62a8c022879b0d571a7c03d40458d56011272bc6c30d3d395672787ae808f1aa43888722808b024404a8047008a37e2729c79d0d423946085807a9c9f01dc64c807302162faa726cdc501211c0e3d187029c970d4411a4e458a160e62378c3451c891a5634a86f104f1392626685ce9c8f033420084269c8b067c1238234876f0efc1db83f49c8710c42504e4186a6161a71fc2c906921e46129836c8e8317d42ea84250c0e1e443a04e3b869e38ea13cc26304f138f62ff86150ca91e463d187908dbb1e1436e4e3b80ee38e6136861f05c938de2aa863e9c6b170c31c4e338bda18f2718c5ed0c2a18f2715ce2b01c11af63ca86bc8ecf1e143b346bb8f3e1aea717c6bb0f3e1bc237bc61f0cb11a6634c86f7052938b606e8dd1852a374435c435b86b638ae35e87950e2938a60aa80b89c4f171c1574697857a1a5a35fc6dd0f0a1afa712c13d01b1388e27d82ae9c43110c05c4e1f8e260d6a70ec39f13cd386e1cf8b649c33185431c82030c79385e2d683f89c2b2d641cf8b549c2709b42ff861f0b9d0a2e135828a8d2f06d436e86970d7e0382708c6150c71383e25d83f69c1b18ac68e4e0b83d207ac5f34e0999ae07c45e74e0787222e02702c1710361380e0f88e018a4e152a6ffc7a30e8137f630a865684772c7458c839f163508e611c82a7047519060b381aa8c7f19042dc863e9bf709b416e4df9866a0d7c14a8dd10e2537361d680811b9a1ca26fbc3490cb137d608e8df380e600cc0434df188620e5a6f7c07304160f5401a80889bdb1dbc38ec78f0e3910a62fd84289b6b00dc6da439986f20e626f5c073006e0f4c0444de98592057a6f3c1fd0111379603a809c9bc70f3c03983d900b20fdc043815101351b8e3cd86e28e9b1a94375c77d0e991a4634886ea9bc314bc1e44ddf8b560fea36ac7590da9377622b85ce9bb70f741ef823e8dcb1e743724dd9812636fe6df86e49baf0f7c1fc4dd588b60f226ddcdbb00f9374e0e8806a8f0f1e7c3c347258f361c926e8c7a30ded373e3718dcd8f361a7a6e5c049012537261e6859d1b8f0f741fc42e186aa18541704dc58d3e370e3cd86aa8d871e6c3614dc18d8a36fe3ce86ac9b7b1dcc3ac86a69b7705e46dcc6a30da71e3c3694db787be02721ffc3b5077a0fda1fec3fd075e0ffa212c40108490b862ff84930cb1068630081a1055d061e1a7861f05c106060c08187005136d61e983889b6717fc2bf8db1835214026d7c1cf037a0aba4d8c5f90bf626c2278c4bd09e126862fa85f91341) (ReplayFast.packedGroup 6 0x63c1b18167047d3d5e2d484dd0ac13d565f880831eaa3d2c29783d103ca13a42b0859f1a193d566ad8d0d17e2020c0f2810703d2088c670803d09d23d4c0e1818f003a019a7a9cb770f3a01ea7a8c0311e9f106c1c34f4d8bd618f27a5c1e919c13d261e885a909b615827a0c03503fa0212756c1cb00cd3a6e26281650a9a39ec0ee4d59896e12923b9c05300d1020e6ac877317e23d046278ead1e3a350c1b780830282355c09a8c9f08aa149c74d87330dfe1b5c38e80331e923d2c6704f499d5a1dcc5f880331e9a0212067c2af019e034c0144f458d8e1ac40484f418ee62fc40418f451ab2149c7a08d4306de1ccc08e86ff0e3a1b5c74d8f4916ee00ac0428f4b19c23d360fe8d0c9e9713140b2838302f6102c13980c09e93020c0918f451ab2149c7a08d4306de1bf47a3c6ad1dd13a6e0f281eb1d3602127a2c45308a2327c09c8d569e831dcc5f88f3f87a637d278bc1ad04b93c1e04b87219b7e0772041cd590a4e020c5bb8f171d5a34343b98bf10056021479f8d5903fa338426287210706102c05c8e97803601a2041cf410ee62fc408e8d0d1d2e3c5c0418f0711dd3a660b281dc9d2f3cfc7a08e990ee62fc404283a11a9a39ac12181568e431c843e08e970a993d0e27c83949e831dcc5f880330ee62fc408e80869d2709cc7494f3f8ee62fc46a18ead1e3937561f38dd49e7b014c0144f3b88620e5279cc63f0fc93cde35680929e6b002c0ee4f338a4e1bf2751c6f90ed51cae2298451193e1cac6ab4e999ab2356c7518e989e631144791cf2303b93a6674c8d5a9e5f3b140334f2d84463cae0b284c503ba3c9673d85489e471bb43994e999ab214943b98bf11e2e3ab478e8d4306de3a643b586f9089e114c77a8c9e9d333a646ac4f1d87a600dc0434f07820e3c1a78bc77317e207947568f0780660212756c773023a2fc274dc03519c11dce6ac81f100fa1dcc091869f1e0e313c09a8f1d193d1dce75687731dc634323b9cd5903e21dcc03e44d182d213423b9cd590a4e1dca721c3bb07ce355c0948f29193d1dce35387c10d3e313c7568d5903e23c5c3b98d4d1c861be41b78d431d36153420d84c30e2e003c1c54e43889e11446ab84b71c851dce6ac8ead0d3e3c5c39286a70f821dcc0f8858f06e2012437c844f08a2355c6ae862b0a9a343426184b71e4a12845bb842103a23c8c1c94f2982223bd2792c0490d3e1c946e1858f1c8e086c7928f27896e1282792cab3156a10841c984ef0b0e145c21586091d113c5e1f383e31e2d3ab66ac8ead0ee53c8e277851a9e43088c0ee4f1f8d3e01fa78ec10b1ab2149c77e4f1b8b1a128c277842107253c661f483e51e2f355c6a6879b88a21e6a78ac22b05bd3c4e22887329e23086c0504f0f82ce00a2783cd590d3e3c1c6864f0988a603d2783c1231b863bac784810b193e149c7834f098246370c77585271e111dce6ac81f10ee601f2786c3ab08e9379e0888de689d7135c27585ce8ee735640f885270ee53b5e01c8ed69e171dfc2b94f0982463bf464f8f0795662ad409c81370266355c3d484510df20dbc1b88d431a9a00c4782c05300d53bf636184531dfa03ca781c4510df13c0620584729dff1b0c22980f71dfb002437c4efb805e3bda77cc4ef0c8615c277bc1c300cd3bd605580fe9d9b0d8c7664ef3845e3792778c5270df13bbe1f18eed89f2161a775cb771dd301040484ee79d9a019a268c4d11dcb13d42604ee3845e0fac04f4ead9ab63a8e2c88d5c9d0b0104741c2230125391e02080929be30f9402c80a09bcf02ac05c4aa78c3e0d3c16f4aa382520d7c00080908f9b016438b47a983760734157479f87ca016404d479d80821a7c6e180928f370dc437c47958126000c0ee478f805a2a9a3c6c3eb1d451e2e0168aa28f130f9c74247858bf6391a3bbc5f90f991d8e1f08df08ec301cc6f344f18bf213c2279c5f909e50e0e1b78382884b17ec21246078bea181a213c5fb084d192e2fb864a87270dc41c9427784c609da13dc26304f51d761368e828e570fa4756471787c636ea384c7170e111b8638b86e08d831c5c36047118f2a1caa34dc7950d35029e3ca80a68d271c4434946ed8e221bb236bc7110dad1b2e38886ca8d6b1c4435a46fd8f3a1bf2006c79d0019012e3ae804a8e8b1d743a2473f8eba1cfa3acc7850ec51d4e3cf87608e631d643d4470f8eb21c3a347c78f0d1d1be63cd86f88d171e6c345472f8f361dda396c79b0ea516d63c685b48e571e242da47298f1616d21d6c72f07591bfe39683ac8dfb1cac1d646fb8e620eb237cc72907590a5637f82948d6f1bf414a469b8df60a52346c6f90529029e35b80a680971a6c025400d8d1a0032349c69300191a3e347800c8d171a2c0064ee18226021c1d980fe8f570ddc3d547b580e61ed26fec5ff1bf9129e1bb84a69bef17fc6fb410180ee040207ec07701f9040e03b8102820b01dc082439d86f20e721cac3790729026603a8098814301d405046558bfe1952172c26d05c90b8e13682e28cbb17fc32e46578bfe195a07fc07701fd10261bd8408811701cc045408d80e60232042c07301090e1e1bb83868cb717fc32d4db18c0236c2280c6010a010e6e1bc839a872f0de41cb44c186fa13021c2c37707090e361bb838c87170ddc1c5438986ee0e220b5c26f02d5027e03a809e8137)) (q (ReplayFast.packedGroup 6 0x1cee35a873a8daf1b5c3ba47a383d21e8a0bcc16502f109566ad805704a93fe632685489fef15246decdbd00f93fd622986fc9fe70f9c7934ff182823b8a7b1c1411ec50956771822f0fd20dac0e082549fdf006c0364fed8a5e16227f5c6b50e653f762f78fdc9e173c2c37d4fe9883602f20a5c14b01353f9e75185489fcb11641e44fe3898a0e0a7f0c04901213f7e21a83969f830e0c2058fc09fbb06241454fdb88420e5a7ecc52703b93d7e0818f5f01fd3f5e0298fcc9fab014c38b4fd38446372a7e8c12301e53f3e02c8fcd86f21d8a1a7c61f069e195a1a6c34d020537661118dd90e551396102808889a7134c27285ce897f1cac6df8dca834b069425f816a9d4f1ea47534fcb8d52020275dc1bf1d753f26293854c9da3026c6f283511da13f1e05581029f8b1aa403e4fc3870e0e242678f549f83028c00380bf0e1309cc0bd44a789c6129a2dac7090b693efe22a80f29f7b14a40ee4fbb87d6026a6ddc3d11b753ee601e83b308be1174275838c9f6f0f447a84fb58bce18341454fb387a23d3a7d8c01d03213ebe34c86d903693eb67448dd49f571624281858c9f53149c0f881e11b9e01fa3a3c7010e8d3e9e6df80949f4b00e41454fa3824602427d0c05d055d102621584089f2702446e2807a9ef714bc6eac0771ba93d7e1a6875c9b7713a47af4d0d895e11c2060c02b010d020e0418dbb01823c846864f4b89f2146a790c3d5040a022a060c0c100e23432756c02f1d593c66094809482ff01dc05580b702fe00a22f8c0b70be202e2779c14107d239ca73ec3eb013a1fa47394d5b87d63bca6abc5331a9b14c42e74ce1816e02e42f8828a993f04e407f4bf18c4e11c25bbc1e90e552ad6372872b8a52059479040c197e22ddc060872b1a192ace20583811cfa02ea395cdbb0e5635343cf8d57026a327c08587b08e573c6455a8ab3010616a412e8d5b06e20f4426d8f650e563382627c5290df903065f88c4f1a1a03046a68b771b76020c5598ab51ef61ab475a807d03ca3d2c2d484dd038a00e47c9851b0a42063c2f2841509ee10fc00e85cf072e14cc1d78f569f3f370c74140c181063dbc0604f9d80760e227b2c3d11ec93dce10d8eed8a5e0f8c2cd8eec9a87008c0c740c19ee6350a05dc0c1002602ea6abc05907ca020c5598ab50b523bcc3cf8de51ab604fc0a0813b026a086c11385291b5e355c64f87e908aa0dac37d825f0d2207940ff81dd02ca33827cdc36b02c13e6609a80a09f2f11742e7425d9dc608bc04e813f02761fa46d7836b04b93e5609a8f289f2707fc0e28039031e008c05c472b9b76020c2d481e90e561a7c040810b193e04d40558f2901fa0eec1e2809f0aba3e461a5875c8e5736ec3958f8f8a521be27afc52f03fe3d7a730c03b1cc13e3609480909f1707a47c4c07d1f0f1a7c6e18e849f0b37146e54f8387d6027473987e903a63a9a7bec04d00d13de63d480669b7736ec68647958d4e1a7c3488dc30f2936ee0388dba9ed700c43b94ee783fe3b9a7b0c68b1e3d3bde26d8db49b7704746dd47218e42024a721c2051bd536ee7b08bf11c863de41f280591ed6350c77b8dbb1ab53bde77b810701021aa402c8f7c9ed701647b587171ab53db6313855c9ed7020c1e88bf10a523db41f280591bca086c77b8107010607fc67081651ed53de67218b7717e23bdc0838083189e3e0c0408d5b0d3e370c7bc8d0c9edb083c7b2c03d09d20e22721cb771a9a390c78cc3a11a853bae05480d89c873c646ad8d4d1c86313c7b08075010614bc1f5837707a20f242278bf11dee041c04086a50dd63bac107803d09d20e342cd840b1eca1572775c08307a20fac779800f1ed9390e041852f17e23bdc08380810d3e370c6e58eeb1ee6086c6868d430b3e0f4426d855d1c862acc55a85870b12185427a8f550709390e0918e429e3334340838ef716ee2fc47c18c4f1a9a14a402183711ec2020c0ff8ce102ca0204353869f1e321a4434586f903c20774077821b193e04d404f4f199e321a7a7c1ce851ee33714040465d869e187c32e4f6197e23dc46a18f611a193e0626c8e489efb14a47be4f7f86a6195a7bec37906de1d8c7898d569ec33bdc08380810d520dbc0418f731a9a3df46278f610f3e356c0a081350a52355c64f84550e653df67b98d4d1dee041c5bb80810d3e370c7bdc0831d0a356c7bcc52f0b3e0f8c27c85871eef086c7234f75875e0ef42b04f7387422dda35bc7670d6d3dc60418f6f87a200ec7b6c4db07113dae0408dcf03b93da604d8055055d3d9e36986a301013d9631384769ebf167c2b04ef7823a3bda7a9c52f0b36158277bcf53189e3d947af8d0d005e013477b4f659e962fc27afcf5f1a193d8e1f484a49ec33b8c2cf822f029e096a7afcf53189e2ddc7af8d4303ca020c5598ab50742353402c879f07ca37940a7813f0276089c15781c10b52097a7afcbf11e960794686803d01060f44274838d15662ad47adcf490a6614c47aac4130832173a7a9cbf11eaa350c7a981e9010607945598ab519c23d6c7738d0c9ebb114c07b4ee7805e167c0e18ec71dce097a7adcb7719c2020c29781e51a1a167c1d08d4d07c613e40e284dd0b0614640c6855f0c2a179c31e4f5397e23d4c7a54f598d5201ea7a9cd5b011e07940838083044634347a981c3005e16a426e825904be) (ReplayFast.packedGroup 6 0x7147a58d66a267162c1d18082a263138c8514f1588be027c78a911aa25f106c896500588b64012896c3d1070944ae7a68384a253136c1c2512780620e1a892ce851acd448e21884448b17162c890c4bb07f9447e2d683fca23b01346ad458b8b5a3452189c3131f2116162c583bd0b09446e05580fc9e1f0de402e8f0ea23310cc25051178cb61bdc1a4832e81c712040714e2b81aa05321aec0c7057238ac1ae511580c606d2889c34b046944460cc81b0a21f0b0c886c5ed0515442e30783bea2130d4c32d510786961622882c5e11c31440e09e81431ef14406726807a9d7b1b8c36181df03b60eac75e4fa79f4e1caa39dc73b1e3142f639c83f2808f406c0238fe29b7301f46dc817a8c97114c85e8e5700fd1846308864a8d2f018c34b50ff82120b4404083050e1b1c3435250fd9f0e01ea1adc35b01b53a6e0f5852904463a6a87dc005012543e60f880808fab1f643ea8028a1ef04d40898ee1010e006c1d7809a8efb15dc3be84888eb71ad43ad50f580564302879c1e50e5513f60dc84fd0c8143c602c80289be7045c6f950ef9b8643b639a90b6a1d30f3c6fa4ffb88a60b4486280071ff543461e1858c8d2b0f9402c879f072e048c210848a8d1b1a342ee8694849f34742d68d75049e35b41d1876380e22e1a127c5ad1aea0de412780590ec635ec1f2839909de163c86885a31b02360c32283f32177016439c90bb0efe0eac2b8424f8b5a35d42c78c5d049e2e1c2d190d121d143ae1f08f3aa1d343a41f950d18b5a43446ba50e99b023e7e0208f9f0e69093e127806ea1cf0b440f04eff85a214a477f50e59d1a11d2871cd6d1b024386117902ca1bf30040f68d469d23003c74850dd8ae61e063768780a1b70f6486cc0530731093e12785ad1ae9435e1ec83f6849f093c0e88b869c8b04fc6d7424f8492093c62e902d074635b2127c2530b1e01041278c011c8a041c03d869f1d6a370c39b809107e6048c255815e9c8b39141f984ab02c1391602087351b8602440918156849f093c08e808b010a0ebc00783a31c8a35b286ac1e900f9434e0268db6a1a312cc6c150cf826e055a866c7a900dd432e1d380090752431416886c921931a440f050c78242080404250c585a2043407b50c3815e04cc07f50c18242021285fc285031542f608580f2a1231d3403f44e78a52424226ac4e709aa173a76ec09b1bca048c10d8edca1770f9439c87350efe1cb4246848902461084050839d043613bc2bb50b982a21e7a85bc4ad07e540361d9900ca16b18cc2928e58a167099419c8700a163066c857c4bd09e542b618e863ea157164c1f950a98b4e429e1e683f8a14b12ec0af50a387963ac2850c4dd07aa082c7a9509f8a4e07bc16883ad0df61b1c34880f7000e411a84ec3d5041a022a842c4b521093fee36186e301ea076c0918ffaa13713742af5063826a1e7a7acc4751eb21d427d2c60d089510961b281c104bd0a3e831807e81c7033421240db81c60a3c06d4fa180b63e82163c0bb0156179c1638fa5017142661e98386a12f0d54082509595461a7a849c3d907b610ea848c6450ae1423e3cc8606a11b0424551508b80b20f941cb4f4387c63d0a844c6070ea61e4a843c00f1f6142161ed83f6a107008c0c8499b85d6247a4cbc1291dd1264e0f98080932324cc1c0893692af124c34dc3550cb517d62fa82c1018e1a6a486c5971a290bfe1f8890c85e309ac17f82f113220bd44ab495f80b20e624acc98d01222812178c2ff05e60bc44af42ff84da09ac4cb898b05fe25624c6ca07144e04a450242f985f2266c4c882e9132d0be617c899305e6263217cc2ed05f2262a551c6c31b862a8a7b8cf711e3142060208049163503460688028a0ff18042ff858ca0fb07e40fb8ccca0f734440f98cd69bf306646fc50798092025a4aecd73025231624adc95d12b614fc4af5077878a0eec83ac6010bfe160a839c04900822d9a838c05b073141be01c80b69b8302a405b435f9e3237041af506d8026003c06c506b8d3e01f2834c5250df139360208e4c891f048c210848ea0cf048c2505065805601a2831c74d08e541862298474a0bf114437e505d887e0e5a82dc351046d41661e78086a0af00ac27250558c8a1232829c013010d41461b4825a9d4f050c0af414785a21ccc37681de828b051c0a28ea6a09f04d404d504d8e360fca825c27f016d4126353807ca08f149c0f050458a72084a272c3d509c9410e13d8e2f01bd41060cd81b28acf143c0c7455f8abe0ed42b3503f8c2a12446fb503d88b6040281dc0291caa068c15746178c2e18641e45039801e00740c95037846604fc04f503588a21bea819c5d70c0d40c630883bea05f0534816c05907ca3792815c3530afa37f2814c5790cb50d7619b835ca04f0f2c39e5025818e0372811c6150cb140862d3901f879a0fd273fc4511cfd407609484551fd6024280dc1f700f940662cf83eb0b0d37166e28fd2a02f00fc04d501584461ab46e550138df21dac2a54761806a1d82808c6dd0de50d361a68ef48db71b6c264500f8282057a12ec5a304b940361e285608db71d4c36d500b820e11d2804c1171de9401e1d686eb08e1401608881391de9400e2fe85189a9b159c2b086171a99327e22d8c9e9ec307a40b28f60a0031a3c3514fff89b63d4a7fec3e90282026a7fdc21b013d))) (q (q (ReplayFast.packedGroup 6 0x16a44e04a63850a06324e0c1d113a10516026809b223a09844e0814514c540960f690fe9dff043477f501983f242d26fcc2b71bf1400615990428f1b01d43c64fa99c7a445a7d3c2231f4d192e085864a9ef30acc8124f6788a643127abc00b219539de0fc8e769e9f00b48254e57845e4062308c1ff1ead029e13480a6841b0f54106433b867618426dcc2b520652be619d903095630fac81b440988ae1022557c03b1e9d2a2618c910e949b00dc84c44d18a6a13421d4c3a91499296e1de856293ff1de42ba49f184ca099c4f5c52903c12776133826303d236e24e8c36904bd272e2948722937b1a9c29490c883b307cc0ec807c8f1f148c391c26504ce07b40f0468f87b612e46b341d98d4e1b5489d41a186de09a4133868f0e321a2c02486c315f207640d08edb14b5068605581d9005a1a3c39186a900f6043c083836f04d2099c38c868b009200fc13081a1151226f455783691e763de40998156834306840ecc68f0e461aa403d810f06de09a413387190d1601043618af903b20ea44e589dd200a27c422889d08e1b072c03746af8ed61532245c45109151a3e386836f04d2099c558868f0d5e076474183a8834309840bfc0531d4a0de401680ab022217c40bf80b70f160a2c79d81a1086a04cc06c41a180a61e2c3c781a10c060e6a386c70d13d607641d4836f04d2099c72b49eb9c8207641d489eb139640144f884ad08a227444ee810f00f61a9437584750c5e27fa4e8c11101560dbc133913913a214a41118f5d83d23c8a386c1d907520dbc13482670e1a395e020868f0d5e3a12386c70d13ca01241b7826904ce1a3c3578a9f0122041c4f9c12309760562386ce570e1a3bec4f9470d9c82272c055870d1fc627744e8811922713bee1ec90a89caf0f6472b90a913e53be625790548e1b043c0fc807b0e1a449272bc1d9075214941b7826504ce3ea40f8822308ca3c8a57cc10b15f107664df81d895db19642c449bf8b42448237fc111026e446c1a1815a83b339044df86ff073e07647ea8a5a83b31bfc0ec8ab1807e3b620ecc36f04d2099c345868f0d3e1abc0ec807c8dff26fc1d28e4113960dbc134826715621a2c37f906a956300fc02480410e2e279237fc36f04d2099c34786af03b3024c04881231e52113c0ec86fe937f39041b7826904ce29740558e57020e043c5588e811e762bb422889bf13d60104345868f0d3e1abc37f914500f926fe4df8261005a3bea72bc36f153e00fc024871715a939060858e511cae2be2585c02d1db2044477c8ecd219d2c0e0168de695f309a41328f5c953f09a4133900100f528ae720858287530ea457c8a9f15960dbc89a8a2b04d2099c7b3807b0d3e1a2c0248ae307b22c2c8548b029ecf2a7c565836f04d2099c7b3868f0d5e3e8c8a18a63226a28ac54f8acb06de09a41338f670d161a7c03e868f0d5e1a4c0838ef5089e1ccc8a2c1d90125450e89a8a2b153e2b2c1b7826904ce3d9c34590bf8d3e39427b3d135145601044fc802d13820984083810b021e298c55b80ab1e763bee8258ec500d12c2e13282671f512a7e01d83a915f229e61e58f4e900b07cc7b3913a87532c2c89a8a2b228a44d451583a915960dbc54f826904ce2014345869f00f6041c8a14805807e010477d89f889d300e485f43a989d20ea453c44e9961644d40f48a2a87532c2c89a8a2b075207b455b43a9875244d45158a9f161613a44fc8041023e0a14134826704c6451c03d88052001451e142810b14c602ac837514583d229e2274c1c303da2adc142818d09d207c458151438216043c5318ab7015644e6142906e961744d45158b0b1d6a01f2585c73722722c0c58591418b2e44fe25983f2a27344d4515826504ce44e4291913da092078289cd141153e0ea489c869f227e44f28a0c5a9153d44fe54f826904ce0f44565836f0d16010403889f8a27b1a9c36a8561098644ec7ab8a78a277099c131817aa27344d403e8a2a81ef03dc531513787a61d823dac0370f6944d61d491338066047404243a984d20994133826303ca2a7c89989f900820ea451581fd040a29e458190470dce1b4c347817b06de130c6da8aca87530794134826504ce01f4353869f0d221a2c1d481e0a0931a448245133953e44cc51589c104c244d4083810f02162adc5318369005a02ac0ab904b1e7604cc3d48f2ea26b2a7c8998a2b03ca099413180810d4e1c3c89a8b0304062adc182862f161544d634881e504ca099c823513383ca0994133826320ae07f45818a79208e44cc37386d302f544ce26184c515960f4c39e512584ca098c087863306093cee08a82d5026e03f277cc069009e4332740c13908b6045407f420d841a02226e9c02d1ef93456280851a96ff00c46e9458b8b162dfc0388d149c9f08446f54ddf81fe0eec04d4d5d87aa37d26a5c3a501052fe679987368b172fe46a583a50b1635726b3c3cd1bbd35966d7825e9ac740347af4d5588623d0a671c37b1d01329e1ee8e4e97f33cfc5fc4c5587c210c479d8ef909452fe67b78d6517f2162c04191331aaa358c67181f700fa1a7c6e186a70d22085c29381650f7a07840ee82cf043640b462a804101221be4345812301da113c0518105194d358e7b78d651d923dbc6b284e31ace1a7c75a8dc30e6e42dc6b18fcd086201647a1912518a9359e2c7890d0b26) (ReplayFast.packedGroup 6 0x6a451c5145a276430482587cd14a143de13f80ba9bbf377c87b514380063f6289ec11d016d44ee8258be2a16b0fa40a080a0a0970dbc85a83a5073e44f4007802b1bbe3ff45b38b6d167e2dac82587cd205a115489d513da1ee3df45b38b6d00b20f943e68fcf205a0e642d9913b96de086c2778593226b149478551258a4a086c88ec4ef1e15445e2928572a21f1d3c2a750ff8f9a2e3a867c3af0fd2026a7e8cfd10f3d377e0078013026a044c6ef50cb823a0582864c09b003602dc1618156a18b180c2ff84a2a18300ac7be50b5874a0e7c5088a0f162a2f843cf813f0276427e75d806e8c171bf43bc4519855e06543058518a01718cc8055099823e0a1405d506b8c66043423a505b9d1228aa825c3e50731410e30682aea02f0dbc7994067805e019a801c5fd08953fee0268eac9f8f0d1411b4ded9bda1532734c1631cd13ef62928f029f2f1f346784f8f804641ba7b6c5250df93da61a4865a815b10540564f11821a3fea310c42b0b9d102631082e2815b02b4204495385a2254a54fc035153d15d62ba84a49da319143444e578a4a152a2bac643043615d2722c1171f8d39062708e889c0b1d9c3cb495f87ca257a6abc6430b19350e1908190994b114c8344ae384d609bc0c84a9f840e430254ac27104d602f2547c40b020e11ca53fc119020529a629381eb1d312996229810d213d296e1a5823693d30e941cf89e88ecb0f943b24a558a4e1e6a36bc52702f21b5c2a64a5196d20e846914a478c562e520cac1b9032902be05781048c8313ec3204a3f84fa020a51dc0ab023241ba51cc79f20b640b251ac52f15c5275e03a804d005e39524e5c22b013e0d1c12d49c78026350a4dec26b04de064a4ddc2d11985052e02a814a936f114c085847486630a14198480583da2df2198c11f06d20cc23c7c0590f3e04ec76847658c02180c02c839c8e47043c0858ca4851b07fc2d484dd038a240c0c6826b05191b7e08482d1137a020236dc22b027e02622d9c45308a22d222d8c4ad09662e8a264c3690b150a367ba828d0527089c11589ab05230dac0e7825e851b379404f825900aa3912069c22f13f22ac429783eb0b3e162406985c70cb109a6300839c84c305947de41db875e296a0ecc4550df1071e2288f8e836b16a484d41a1838217ba0a4c45308a232fa07bc38108f102a6138826d0205012e07b80a9034228ec1018a3f021e03dc0d08a3b0096291c2d583cd015207fc51c8203147e0794132826704c6020440286a709861a4438781e1060a148c7b6404b834203dc0548a3b03fe28e41018a3f03ca14e4149828d04d20a442d885b304ce098c1b7807d03b21a7c345838100fa1a8c38e86a70daa0e941c1839f00961b7c3b281b502ee132207bc14907be071c07b8260829302a40f2826504c601f435386910e1e071c07b8a8f136e29fc08789c70db63e543c783050b1e0ecc7b640f786de099c13480a903ca01f434f868b007e1b0c353869104ca07fc6ad8a69029226ec39189cb075603da0a4c36f04ce09a403e869f0d1600fc353869104ca05220e3c36f04ce09a405481e500fa1a7c345803f0d4e1a441328203136e052609a8f9503b60eec78840b387d2052404d40a9816606840548a3a80cf071c03340a98152275c1ef80b304c126ee720810f14a909861b78a7f136e043c09a9017153d02a605989d707be09844dd89b7022a04d4055809b1e76003c00e805701520d9c0ab40bf8156046401c8285017d275e05989d7151d277622f8f9693af02cc4db81351f2a0eec73983a513ad271e2618a7f03b2137453246db94fe26dc08790050db601ea4dbce4114a11b6e75a8a95028b1cdc85b40b38b521b6c0d080b3147e26dc0a28a47079a158426181d909ba28e24dbc52303da412439140b38db6068405984c309ba277451c40b383421b6c0a28a47079a16a470289b704c240342af85610c6e355c7208a350166046408182d5061e096c11f819f0352146a0a2c6db034205141d289c69c0b16a470283cd1b8d38160d086db028a271c1d28a4694e7413403d49f987d2050404f49b9802e009c0c546db8b521b6a2f7c27d031902a603a82af1356015405483b900510a2e2f7828a93571fa47b449258c06035415749038c02400a36dc9b9051a0a442d885b304ca14e436d89b904c2034c0a2826904ca099c1b78a6903da01f448486a70d3e1a44345803f120640b412d8de51b6e27e41a189ab14e5240e0f6807d0d4e1a4413282670436076a36dc16d09ba07142af825904561d744848903124a1b6c70249b993720da455bc11f02ad26e6828826104560da409d813504be36bc72089b881a708bc1f5852f20ea356c2c48259013e034c1aa8dae94d309941338ab714d214a40f4913c95c713e472b49f995c6010c4fc4a7394e607a44f8436586ca097a4d5c26504c60ebc1de85630c221d7454489ab131616540f6858aa06f0f7c85450338c8a245a4e0c645128d05162d489c1034205148198a3e828b270481b8145077a158c132826303a2184412c825f04562a243ae891ca06f06841d789c1028a28fc2d49033821e01ec353870f034240cc51c826504c613742af862703da0c12819c07b0d4e1c3c132826303e6076418290318986189c2af41459c820994133804d028a026c6f285290436078c34886a700fa07b409a8a549383)) (q (ReplayFast.packedGroup 6 0x7c42c8852500e22bbc5798b970742361c1f2879f0f1e04d41b5860d197e0b348b98a3e834307ec0d0417980060e940f881c50b221494038836f0c56395c72c876b0ede1cbc834871d089e11942ba838302f2130c8ba49bb8b221494038800303e226ec53b919319f62e5c26283a10a92361c3b5902d0dc6086c8b74a7780e23f3c4e08ad714070e844f649c193f208ac25b8141218a3ff402b83e9138126ee8c983a50b221494038800306de18ac72b8e590ed61dbc39790690e3a113c23285751fc62d6a0a5c3a5073e01c47fe8fcf07d227e40a5805713d2279c11589bb055d27064d589bb86d6403a3e4c591138114ee1b48e5e800745fc001453582723b4a0bcc5912032464c5bc40978c56395a001c003012e05e429a8aff160245c45ce83a11b1a168c0e2842c8a6b025c8b88179000607c41b785a3038a14d48cd852713de27b429d80830c5a10b45c6807d0d4e1a7c3e08dc30e4a1be48af80490b46146c27783931fc210842278123090a3fcc5cb453b86d207ec12b821b0f2914d60bc81f10a6a020c316853b0a4e36f42a6442d89f21c5c1f18f431e96147c21684e10c1a3a244dd453b82f214d4041862d0742025c00184d1038a168c0f884c312063d2c28d852100fa13ec30686090d4e1a9429386910dd614ec01c819104e6409465a90051b0e043c73f453b95ae008c0b181e1059e0b4465a8ed522b914d604b81c50006168c8ab41798006025c0f8839f074a05e48b88b3b1402280c5ca85a3038a450c27c83e31e863d2c10d8587085a39020bcc09722e20e941cf800303e2168c0e281791e96130c3e441798b2e2cc403e91430d4e086c3e08e030c5a2dd4074c36903f6095a04bc0e9000607c429c837f00e205e429d8097173a0e8403e8d8d0d4e1b5429a409783e2000c074807102f23b2435387c10a4e025a29ac5a322aa3d0c30183e30e2e13e47a5851f0c1a182427685cb0a6a26ee5158fa08a7701c4074800303e20dbc5ac83a100fa33c434f8d5519f6149c78141798b46130c2628b5914ee29d41d08cf109f20f8c7a18f4b20e2145c2168daf0c12416a074c3a5073e000c0f8807101d201f4353869f0f821b546e18179172a2d5c2cb84c50c56153a0bcc5a309f2355438b83e31e8600fc301842d0126086c2c385850a4614dc32c82a11d12182428b851f098606b42a4859702f22d82074c071074a0e7c00181f106de46445989179098a35542cb8b350a4e15243e09034800707c40748f251b4a01f435387c10c563f240748f25000645c45cd81f118e2369403e869f1b8618ac8bb858f0d4e1a440e2836f098614ec8cf89bb010539a676981431f4126ee01c89bb200a46824ddc9bb1986411c7349024a3433c0c6ce519f838a0da40fd8f7704ad3c9600181f11e4a03a48b4919ba2e22cca792c1f11f123c9429280e903e231cc2c88ff69e4b07c42618f89074203a46398c630b223c948a4d01901053c960748c73000607140fd8e911f9a464c63640e983e20e9407480711752077e03e85971d6a1cdc89f40e9874a07c48b480e91b7a4592074c0710c562cea001c1f12292000c2938cff098a36946de80978c561532001d14903e20dbc8cd919f000601c42928b9d166616447928b768007149461b8d010b22088c2a4876b0eea370c371872f0df21aa47ec81df1d9e020400182cf01d233ec0838097190a048c81e519f83e245248cd84c500e22d628cdc525233613146de85490b223e24639519d8f3a01f28cdd161186d45260f883a522924664262807117521f26293807d0b2e1f228a4c1f1229207c48b49190a33301c45af5149898a45228cbc01d002a01a21cdc053073546560a184a0a32718ac292836f095e114478190070ed60e042a35191986e0e940388b2888733e8421c839ca31f12ec0b045478a4a16442a3518d8bfe16128c5c45108e1445e10d84ef222d13a614284e8a3130c4408151878b2e2ea28c2c62d12893e3e2288b789daf02ac76b44e99f1e13a28c1cebd1989460625c83fca2ff16b4890517d8b2e153a0a6c351029945ee10b82909caf164472b5179874a2cea8bbc07d0d4e1f04701517583f6298a8b9c62d021239628abc36922ad45c60e1806ea2df29a467d516d9f423f328b5cefd0d3d0cc60fd8330a2d3088c8a1446788ce02028b3d0c31b5d459629285930a95458e29285930a91458611187958f2a01f28afc4c30a9945764ee8104a28701f4353869f0d22370c8a18092a29f041c8a7515b821637362298dcc9f97042c7e5515980e22cca8abc1fb04bd40660879018a2ab06b40bc5153823e0a147c7515189c217b40c6514f8246056a8a6c4c50a993af616881091d7a3c7a8a5c059072d28ee2fb85f90ae117ce1428a3a85131824144841d0be545262c985251fed412e0ec8f1e94a30b4475e4067809a019c73e447d88fa34bc82581f108fa2944697904b06de01f434f87cd1f9e34c47de8d2c94a311f46e98a50861f0d0c187875c8aeb0fa40a084b70aea27e28a3c44d082a10ea8a2c60d059944ee18e815a82d30df40b48028a0db10cc836447da0960dbc1d2839f1ba62d9c5b6805907ca0e647e687cd09de2dac5b781f10a4a164c03e86a70d3e3ad43bf90690e6e15c423e83f2a1830b0c15746a18d421cda825d13b209643048a28a3914a13c2e22a8f0a947301641f28399205a) (ReplayFast.packedGroup 6 0x290a232c02d016d0bc62598ad281ef27d47f48f7d05e248a419483a5245609ac911810f00f61a94375846501ee01c4500446588ca23da194c11f06510bc67f489f51efa0bc408f922909861374232c107074a01ec351871d0706102c03c82a1054a01c455d8111152a119489189d3043640bc6f889c885e3130c4fa8f7d24520bc40f2807d0d461c741c1840b04d602ea178c9f51efa0ca491485c70b7e13741d2922b00e23cac31e82f0a45701c44ef44659e561192194c26d04d60da41018328a4534894914520f88b609b4138920ea45301c4913c3a51385489608e8f20a44707fc0e284dd0319487e27c851e9efb3df490f513d84d609c4019913ca44309bc135803903214276090909ca43f0e944ec50f180ea09bc138837921e13df6016921f1efa28f290fc9f51aba09c413580b70222041c1cf8a0f1516294c03d8fd70d3e2a8c54b5219896628c24fad21913ea01c454d521d80e211f290dc26d04d60da40fd8328a42b09b41358201242948667f483a5158d3fa601d8fe8a42f1a7c86a520d84da09c4906521586d20ca2909c5a92423080c828520f827204127ffc3d11ffd483608a80fca41707a4533520989b6146a903c7670de5013603a804ca40b0f4426d855ca4070b4452b4dbf9b7e29a248fc26d04d6247c49182f3125d3cf60398f3c9cab01cc1bb80371ca948060fe91ba9e7b00ac79e51e183fa00d48f051ff8e6a42aa70ec1ed228527ee0ff91ba93a70e94007802d0072270c70e89d30e2e07a48a189faa3fb14142244ea184de09ac75051fb8d4e1a445bb51bb838646ea8fcc40b2251473e2cb8a30957738744f083a3157538761d28e1c9fd309ac1388fe89e7b09bc13883791e79013602691ce91eb3f5454548f184da09ac47988f105d223d236fc1ed01021b7c34f80070d863d9a373c1ed0dcd47de10181c509ba06d4192818ca3eb001483451f383d6470253fc76b0e92152423984c308160e2a16cc0ab05b229fa0bcc1f902f147c60f88e3aa3df1a8485551ed8e5e1d228f5c1eb0a9147a626191e4a3cf138c8f2c03b08360e2a8f1c033218d3f260e28fc8a3c3071472f51df894a10f425451b9a3721a8a8eec59123b718ac70151d989c614827adcf5b2251104e1e884db0b5244a42098d4ca2530f4489451d583ce47528ebc0ab14fd475616891c08a8f18ac2a351d380623df28d8c1e92361474639b8eb521a9473e1bb80311ca947361dd8104a397071c34f51c98212264a364c77f0d913d7629481651eb9437629490dd04c1471e0f581f117a5471641e81731099470e10d8260a38305944f551bf83f207dc66e51bd83da07a466e436584060d92610c76d22c528262ca85931841281e5048a07055d46ee0178e5ea3731c741c14f3182ca14a479849bb826a26ea8dbc603088d46d6145910d0abd46ce08280ff022a0b7a8d8c0811b9e098217fc2ff122546be31c832aa06b07c481a4e278b82389a8d6d04d00f946ae08f8285065103d647c88f50cde23fa078c0f101ea001c1d581e0a353043c0858ca2a34f0c8405e518f823e463a8c4c18d138e46220e0c1c1036e0aba81dc11f2091069e81d81a7055d469625d8d669e4b07b47924f2b83da3caa8cfc29b233d468e0f68082a343042c55143f587b20fd28cfc299047d466e2f0863ca33302ac8c8c111020527460e885a904062742873c16521cd3536101855f0c6e35328c1c3db096a40828bcc5a9224145d6087909122a945ce08f836902c145be2598b3a81ef12cc31780f6a2bf31cc8aac62f1cfd448e25b9122a297395c2c351438a52458287fc21b1d3143063178478a0b702ac82ac111016d41261b4918ea06b07a467a500f89ba3fce7488eac9f9313748ba4f2b83d22d4a792c1e918613c2e14281c50072062c011811f20dd25f62d48f7492f71154094905492f325ec4be866f12f13bd61a485889caf08a472b4ed782323bd276ac6010bfa147a72fc26b04de062a72bc22d055d39066d782589b7b16b46eb4b0187b20fe253bc26b2181279e02b86408297165c59d400380e245fc00189e7205a052c51fca3f1b1a0e845ce4a3f873e27a61d28b9493cf01c48bf89e7038a000c117821b029607c429389e90b1e455c2c58a3f173a460c1d081350f3e363251fc3a50b262ea24f4c22f04360dbc4f48b9d1b4a0e8453b8d8d1b3e0f943cf8059073204d42778f0b198927a61b7839f074a2e545d483e51f9e1e7c02c8399174604d42778f0b169d279e0f8821b029627a489089e7209229a24f4c58f0b5a149c79589e796c20e9468049bb822a055a373c1c7021e3c7a232c9cd1d7a277a166c1111dad05e63168e56829745fc038800302f2052c4dd83a10dce0f943e687650f3e40b48a58afb026a04fc09d821b044e24940f88cc31b5e0dac30684651d7a28fc16649bb973627b44f7825c8dcf362c2bacadb15ae0972232c3e50f9a1d943cf902d22962bec67f813f0276086c113892514d205942628daf06d6183437382cd0da61c220a5c17900e2000c1cf83a50b2e052c23289bb07ca1f343cf902d229615d44fd8135027e089c49281c503e2149c5a6836b0c1a45cc166827d16f926ee1d2839f172627a44f3825c8aeb000c0f8807106de1f343cf902d233204d410d852702ca2d3422a8f22829712dc0a54465a1fe2e820bcd193137607140bc800314ee)))) (q (q (q (ReplayFast.packedGroup 6 0x106c55791e5227212dc8fe83b50d3e113410d8725194a143c8868d3e8adb34ac1fd8d3914f234cc779924088e70fec6a88d3887f74494699847307f62dc41d2924e87f70fec76d8d2a88e7449469983fb1a5611ec5f58473020e042c0878c990b1602ac16c8f3b0cb2314c66d8e530d4e3ad43488737216e15b40918f2907760f1488d82cf0b1e07a48e08e631a7d15b68928d33249a31247298eb50e6e42dc34f872d1b8612b422883fb1a563ba404a848b091a2dc4210856d24aa0e6a729c47302163264055810f0b16314c7294473a4ae449469984ad08a2494464c80ab00f61a94375847308162c0c5b883a51cc23482928d24d24a2312292bd24d1892044464c925195461aaa926d24d24a2374c5b84e73826a39ca928d2511a7a1a848928d33095a0fec69590ab0f9a34fa928d2511ede3482928d125074a34ca892c45107f634ac9288d3d14f234841b784bb24ae31244af83fd205a163c2bd91251a7d495e53c8d2107f634ac76d8b7121d22fac9288d3d08a2495c728807d193207e40fb858b0be6336a92bc36f0d3e370c37c8e470a46149410d8d3f0b423bba92ac4f91a7d494e3548e50a4a30fec77d8d2a9bc700cc6f151ffa0d247fa1fdc3fb17d643a41fd8beb249e0e7c699524f9e7e3482926cbeb023a43a46ae847d1e3a3482729d0d519b50fee7298d3307f61a7c03d807d1ca2043c64c858b0be6336c0fb92391a790fee7298d3307f61e6a925c11102b10fee25d85290a4e0fec69f4e539ca60e7c6904e53a496312401d841b1bce32640948fe11ca61ab2925cdd324830e8c5b84535896e116c29a523f806e2fcc1e983e71fc9308661090aaa1af07ac39550958976435a7d1c3a5212a2dc2397c3db0e5e370c1d08d2b096a3f3c7e68d5520420fd4624803f1a7e34f42c785251f4631521fdcd3d079a0fea84ac39f212948e62d39120a45f0ecc7f25215886612a28fecdcb0d5a3ad489cd01b23ce336a7f2c3771fca3f0a5f9c3b517e544361f380310b12161c32784ef09ea0e4c7aa842123fa0e2a84acfd71a554166728810b21290b16162910c9e3709ac16282ae9c17060c7da4e099c163822786d07b17b9279e1e783f887f70f741fd44e18372279a144c4e1051107661b881d88c8306e4320442583f610923c7c7650f1d05fe47b817e989f0dc46274eeb824248521a6c0ab06993a8601e8ea084f7177c13d4d47805a2a52688c04f1dd506d60ff81b495eb03dc57a4ca387ce3c6a629c11f22712dee6888b7b22fe020a5fac11320b12dee7868d4717ea48bc5bc84ad08a22dec91c8ca32352394434f872d15461a5462952399e1a48b46a3522f96f63c346a38d518836448a5facf3f17e92dee6a883a316f601c4688522d8076106c6f351178066379a786cd11074a01c45bd448189022de2558c06f1d2e33840c180b6813b0fac04e8ab1135535861b890689abf165c8ed4d4f879642126a2c65306c60d5a687c21b154e16225bccb7900e2343a650c4b30c56042c7864c518b2a162a5f9c5371f852de65bc923f1a1e48e46a283d317e6445c6af922d010631446b085250b2607c49174c51a47235141e98bf31942314488b8d5f008248b4041924100fa1a7c6e1809304360e8c7358d4ea49304747a04117822e3d0288bd22d01060f449254ca19942358491680831a1e356c02c83a31a9d328691680831942357c92481e5222e49345f95117a45a020c2c9807d07461a9c6a7877f205a445c4af5249a49e49245f9524fa45a020c926c3d324970e946a25249a45a020c6508d5f0b26149476481f10d3e3ad471d87bd20d2491e39b846121554916001847c99430ecc1ea83d117e635147ca8ca1248714a485f524183ca37ac0f88bf2a47f2de491c8aaf1a8948f60898f1ca17b1f0485e523b896624e291cd22d1a9548de38b800f1f6548d65158234a46710f48455231877a1572917ce3b0c56162a916cd0f245a43a45f94e0f87be0f3c707522d94f2351400191791abd29e601d8a78a4570f2c70742c7858e1132914c62b0c66162a74bc0131d2d0cb631c832ca373244c48a853f121d42960878992a0fb323468d81291879350e6a1818e9eff15f47bf4e358bd238d4276507ba0fa41ea76fd1b9010109260fb8cce827701bc25d83fd0492067c85285150b42142c225844d047a436c2018ef31dbe04ec21d50a5868a0d4485242d988be0b625f8c40b17e1486e3ad8488a17f0dbc22986f9217d480e51a8732a167015c52d809e8b3b1ef437c43fb8b3a0fea786c07f0d4e1a943e086eb1e1a1532847c0c72166423a808c277202206ca13dc2b304f5415668481f3199d40be01c828503253ec629884c09efb165c2c54e958c5638ea569c02f1f6201b2060c11d01811e3e1f2878e94870f7c1fd4a358d961bb474a4a0181ee000c50089f5146a1ab475a807d00f607e4083921b155528d64fa80f7000645c455d89e10b8e0a84723821b1d0a2b342d184f91aaa19642c24a0181ee000c52189f5807a071475048f7805a23da4e4c26d04e204d408880fc91ef09ac138905481ef3fa44fa80f7150a01c454289c9143209ac4f08abb244629b40f4807d0d4e1a7c3488dc311ee2b3474282611486086c81649d3950a27264e4826d1e42081409081131212480c55549c9950a3c846f7812114da079c55548f78a5e16a451a8eef1eee) (ReplayFast.packedGroup 6 0x294c9108a67098a2a141e58f9c94a72764842823d05460a5c28581d512be428c54583a1150908f6700823d154228f45408a5313b23fe47d18f89141d3e8e2618a9b1f46299c2628db515093fe651e8a5313b201047008aa115022a6c292858f137a024c7fc86ac94a738044de8e0115422a0454d8525147a08f4842858f14a62a2c86d84ef0a0615cc57190270ef2299c54284c521a1294e54d852521ba2a14529876b0a92130c2628ae314cd294e1b8826d04e2370c8349079089e048c082845314a543760248a9b204e130c79b90d18a4a3fe2540c5a7210926f65508223147908f6700823d1541250601a8207137908f670090850a1614442d3823d04d625041ec839920722a04103891a95032a0454d49419c02421428585110b4e08f40e59131150a2a2c1d089d8923728f48a18a0e847b0a8c14b81d5204e0a842e38657047a2a845338a851536131449f891b0ade250285ec5550cbe2272571c02f15c51196135827108c942167008a9101ee14e42d74f0d94ce13145424a8187f6171c2df82a1052e09b4135836d0c762a043168f0d123d41b63f590678cd61f8a819c0f715213eee038921d009a2a127dcc1211e393e8e01a8ae29efb3c746f58e75042138062d0859b0b46163c700421182420842700caf507f62a4431584b307e61cdc3268e009e1b248417489269d9b12cc1fd449b89360d5406a86590b8a10ea75fc717001e3d0c1da8537070e0e2420184de81df0cf40638698801b00340779046892b12547554eaf83e22f7a0cbc197070539a63128ce29cc716a42764beb857e181a30ec61d1bb926ce5f5862b17cd25ae01a808492d300ac042446b88fa3472234c46b08d11476290851d09ea16ba4b3c5a90abd15961d883c30ac90e361e8838c80af015c04d446992d6259c234896885a70ce416949af877243424d6c08316e60e8c6a0446b935a11ac23689ae935b26b423789b29a7f0864087810d178134ae1d783b309492f265e48b789a4308d47dd82369a2707b475e4d0b82ce063a556c10f155933366d7852099172dec7be8082989313742904c3b8c562dea5eec62f1d5e2dea5b1c1ef17d92a0e1a182de933f347c2c98d188e830afc3a042198432342479f82ff97ba086468482ff16f200ec53c841b1bce322c0858e510d3e2a8c6958c3a921b0f649154219921a020c10c83a516c5243617f8b7904322d8c1d08d0b09760f641fe90a90b42348217fc21905fe34245418a811892105c68542ff85fe29e404142ff84322d8c6a883a31a1508664868e0f096e267c0378d4f010633340e58fb704323c3417f4ccd933e01bc28891e4933f243425b8e0f1a12344c04183fd247201bc5bd81cb0a2218fc9148ccd04323c34262899e9a2734244868fd7073e342a486c06f03963b645bc8e0f00a6013c4868e690876100c2e28d13010612ec731844c9a27344c5bc8e0f1a7e34247db858b0caa086478690329cd3344c5ee8ccd1cd2020c2c5859509623ade8e883f29cd312ec2258e638a2a0ff2486c90d1a1234fc4df80829a7f003c69f490d809e014c0078e0f1cc610ec20187ab1d6e0e1c04183d116f608647868511121a244a731c41b0f56144c2244e5380e648fa707c02b023a0214558c06f1d2e3afc5584de180a6419269fc39f0ee6342a69ec53707910a2e14580bc9a73162c699c62b1cfd34ae041858b09622f745418a8108a23dbc5bd890d0c560fcc39b8eb50e96394403e847119163c342058fb91f2934862c58b7b2326344a66dc6450b1532666e186f90122113c8334c4987422d8a5b8ca2b20452aa66aa8b74954b060c16243ada17a152a0e6c36f038d058e2cb83fa81f301d41f58de0800f058c07c8b7b09ca00dc5b9836f001e356c5be8529000e3ff47c740f99c1e149c5528b7506e20eb40038b73226e2d4c07c81cd043627e47c740f98dc61dac07c4aa58106149c02c8aa516e60dbc0038fcd1f1d2a9602c8d5b16fa164c816821b1bd644dc0f28b53124b43743d4c4ef12bd0eb6874839f0105058e1e78dbc800f1be43b58083000e2dd407c8b53226e0e7c5b940f996ea48945bd808303d60e7c5b98db509863df42a44007875a1b1c37d869100ea0de402c879f205a086c003924916a607ac9128b7a800f048c74c81dd16a6001c0b18f41006a00a408380f901e62d020e6cdeb226e079474c8b52837701bc0e681bb154a050c09e892520061ea2552c06f218a057c766836300d241b43d449878b4e2c02397c52702ca153473d81e08adb1bac37444f787222e4a239c2a705320752233c3cf2109107e51a877487f7107c022c04507f634e47d1924e883f34cc8748044882f10c41f084b7015a3f3489190eb0896107427b860d0b9e3e8422c9194808b0fec69c84171a6601147d18d20882f0fec69c83db008a34845528aa9083e34ac25a8fd708622dc41cb84170d3e112c39783b30c1a39a220fc3fb1a72105c34f90051932114c20f8d3d1ac226fc69f441f87f6460c69c441797d601ec1fd8d390216401464c404597d60fec69c8aa5008a2aa41bb803b08e634ac1b8856d1892394c1ed83cb22623ecc75b838919b634f420b841f03ee137c22c86170792084c2918e8902ca34fc11c872b04461a4479189870d4e119a729c4731a562fac2b68c491a660e8c5b88fb71a7a0fec69c9005193201241b88aa51552)) (q (ReplayFast.packedGroup 6 0x13455f80031445119629381f107f3042c82543f587b63aca130c21b045e098457d429788a212b47ac426f8c4e39e2108c2111e7e11e451142119e7e084407b8a1f04de43c402c8d5b205a00f4516821b1416164c0f5892484df084450f8f6b13862814020826f052e1ab439b89592432084450f80f7215635545164387801e1c5a14bd219052e0a8415282a3140a09bc5038453070e26341088a1f01ee00d425b8d55145a164c29288bf0df90e1e02080f70122370c39a91cf07e509be02080f7241e289c256826f0e961b941fa81230122370c39a90ab070e28b21fad20f144e114425680f704da09c490680fd2016284a1c3d20f144e11442568211143e03dc01a826d04e21c5c4fa800f141629a410d8eef1cd60f141c38a8f020509be9078a27095a01041088a1f01ee00d413682710d5a1cdc04980912156086c0918a2d020a0f14777421180e23cfc1d189c2809b08444ec84791522013453383a523ce2a12108c26f009a299c017826b0396062c0f28ea1150a2b8c2618d4708ca102c083811d1dbe283a026c21107ea01341fc8f3d154212140f28549153640dc48d454987ea013479e848502da41121fcc3f5009a3cf4242816d0b5a2a42026ca8b04222a841fa83f90d5a172c542804d0a91172e1088aa10b9a14e41fc86ad15160a8c2e5850107ea05b42df837f098a13b42a480351f760ff449f85170722110449a45cd87f21ab41088a8b01ee2a6c5489037154215267e98a3c87f3152451e8a8b07ea0134542839f15220f7c75a848503ca01f41fc8a0e8a931b941088aa121e612121fcc03513cd084601a854904222a441ee83cb07f10846108848502da16b682280f68a930fd4542854915220e7c47a4549806a0f7485382111cca1212108c48502da00d42a485ad152203dc78e8539042116b61e98dc68a9300d4542854915220f744f3454987ea3cf41cf8a8a87eb27641fa8a9101ee14e42a48a0f1efa0e94542454987ea2a4407b8539090a05b403c821287eb0a8c0b6829703aa276401a85cb0a920f342d684db241244a4290844307ea329c28045ad879a00d45428b0107422a2a2a4c16d090a152401a8dc702da12142a4848502da084c01a8dd705460a5c0ea80350b9616fc15285ad0a02017c28d8e5509d916b601a8b008a930f3c1e68212890b05b42a484852416079c507909d043112162a481650a7203dc54883cd130e2a2c1b882a30542173415290371b9242a451e8235154226f484983db009214a47838f231302121454b45498b5a15246f58a0e8a932a6c23c8a9103ee01f435387c10a9218b40b18e028c5b130c01a86272371152629381630a9116b654d816d0b9616fc2768a85098a07ac4874479806a448211ec153013500d623c85ad153608f40f2862d14ce07c40f78a0f043200d44a085111cbd18b623c85ad153607ac11e45ad88f214e42d3903288f316b42d48af508f208f40f2913d0c5a18ec0fb81f914d518ee50581f5142518b61b4862c88f308f40f291bb0b5247844fa8af508f2270c00189e088f311e431d83a5143118ee00181f1143111e60f88a22847b08f42d6823d08f216a457a44799fd211e2316c5c70b7e09b413591ae88f308f42d6807108f218ec3168071073e280a31dcabb15ad11e611e84790b5a14e403885c70b7e09b4135902d049609148d785390b8e16fc136826b0c760be404189df074a2aaa3bac50312bd18b655d8abe88f308f42d684790eea245411e85c70b7e09b41358a49120a288c82b8af5123e091412882010106088c57f863b0c5a248248fc23d08f21dd44828a2320ae2bd49008a751492245470085cb0b7e0a8c1508deb1cc62afc262823f0446260a482c775149211e448a823d0b1e241453a8b770d221a9c48f901b15e9247e2d4823c920b27ec8dd8af503f6452223cc775122a247c23c8a4913da288c4828f8b14e9241611e89150eea11e4524891f1446249c70082a3054208fc1118904924f07fc8b48af49243269c4d182e91349247e11e85ad047a47843ba8a750eea292448f89151caa00fc6ec491f8eea245411e858f0b5216b48f08a49157e2bd453a85251e591dd689e891f124e03dc48a892122c61dd4354807d244e2862490c91f124e245407b823d124213145188a18924303dc4908003244d249e48a80f70a4a08f42c7892713ea29f451b8e95141528de07b8db5098612cc6104927922a249c518c0f700fa1a9c34887c10e56025c527492781ee245411e89271dd63c740898db50986458c3b58a3114823bfc51b4a31922a03dc500cdb50986458c3b586e30e55249e2c78915123e249c07b8525138628140208a31156a1ab439b8779012242ac09184ab09623154513492785460a9402f8e5513860e8c50f492194322804536491f80e208f248ace0108f22bec2c78915145a01f475a873707e612cc58649159c0208f423c8afb1dd62ae407b85390b8e16fc136826b161a18ec31689151242249c12882e9123d11e62d6823d847a421470082a305422a0484285a71c02421411e8f0d14a6283c4ec8479150a0e846f18a8a88f33804842823d1e1a294c5078a9b079e2a841ef8f1d020e0fec52683f7081612ac31580970e9e11e2786c52915412a0611b90d294a7294c842858f0b4e3fdc54d4a53a10a294c2d38a9a94a708f4529804d1ff63c32529d0850986) (ReplayFast.packedGroup 6 0x25fc4c0830305a232ac26c840b0179260603482e910822214337868111164414443497f8c4e01a441e830710e625de337868110f2441443a40fb8c4e01a413980fb15123ed418389758c2a25ce4a788e50cd6237a4b8c3c1004a25be0888f5e92db21bc338887892cf2164428866710a5253e4a7866f0d0223a24acc9590cde19ec475495991ca1994470494f913e199c44d494d80c61ff2488c911113a19cc44d49118d0219ec47348ed8fc619cc3f34869a12211d23dac3c106ee0094083810f1ebe1e660858c9a8f231f742b587ea8e771cec42282ef10d91cee17582e910790ab630082ab055a17fc73346c18762005c044831b010d03be0cc80ef0db206c2034c6bb06ee1b040348d788daf0f0c1d8820312b11b061fd86bb06f201c451f46bd876237d2034c6bb06ee0de40348a3f1ae20e8c5c54069802e007c03446bba2fe0fea35cc1f90c6602043a684768d6f0fa403a84591a7918860f586d68ba3086c6df80928b93165c2ca8d3a8b8b04542dec1392079136625990c0815f04cc05744cd817a26047da4411949a36d420584c3221e11da202c6151d71081e10387b487ff21a433b886687ef031c19b869881bf100406f86bb0821091e12381d4877f0c8c5524341805a2ac219fc2c9049a0db2198c5fb052a1d14214432f895e12b4662431781ca04ba186c6bd01b90bfe2ee817320210b5e161831506d9098e30081a9055d084e2c181a90b1104ee19a8199056e3eba070c52f0b36160a06ac44d088a182431040c389760b9403783fd006a03540af8de904a63b6c17f8ec500d2419401785a70b42382425d83fd00de03540af825305ca37a401a82ff1d8a4194034802f04260ffc16b813b0a16038406183c708663aea070c4bb07fa03540af806f1bd21e42061c06f02be056401a919705ca01841868317063e0f1c32d86250a22145475d84c11342030c21785cf0ba20cbc488826301c225fc4c5898f129e0674160908e84c70d0419e898881c323b413182b301c21ae436086990f3206743038984865f25b44b8897312ee25d44a6896f067e0efc132819d05661ada06ac4bb07fa01bc1e380d509760ff401a806f05ca145422684031db610ec0a1802d05450bfe25d82d707fa0aa40af8349078e0bfc201851508990bfe21d909309490b96301900285af0eec1d983f6837b1cec85b40d3820e034c5a3810f1682412459f40d3821e2d044c380d304062cfa069c98d130e043c5a0810701a63dbc17f81bd0b7a17142e48b3f06d20cc4731832f03b6272c17241bd820e043c5a08987131a0bfc06989cf139a133426c85cf167e0da42d4832f0522076c12f82d7037a26aa17fcf6f01a6273c4e686370c6a39244e789cd126a01d44b38b4507ca016417f8405072d259e1cf8b4281a7034c4b38b3e81a727340698b3f225a2d0c05d827f0f1e0e7c5a240d3967e18d4313836901a6268c59e8285207246ac36d82e493472d342948b4f06d2102c25981e902c2055c4ab81410b662d24803864510ad26364c3810f1682041c4c68b4f0966268c75b8b3c93470a1426e906f004624fa4c6c987021e2d04083858f169e165459f8b4d06d2080c2978f4916860e7c5a28eef1e8635540ab822d1c55261e5a589870b2e2d3a4c3cb4b03e22d3c3159176808b011480d85972099260e2ca80448aaf180c30083948aa3000c5bd432b8b4e0f6480f42ff8aa2155c1e442f986560be417f4981a34e02e24acc9350ac5250629391ea927f082481749358c6a18dc671470788a218ac68646cf823608043da457783d23e9a1dfc19d0ade13c2097c339077e04bc3678706873719147678577075613bc24484210735249e1e58384924b24946fa83d319ba43a46a5492580e22d4a490c45b01fd06ee25b81ba897f088c0f584be923f168c0e88ec70545246e29281f122c1243e7ca813502220eec78a49058c1e0b4a0eac2c9033e075247acaa30e9123c638480bc8eb3149c0f78e9c8d1f18d42e7463b9bca015412c89cb0381171e15d85d51ef238bc13c40cf86a2033a2dfcecb1f69132e2008410890b116424f40fb864a38ca06bc0fb05b9034606b80d088f30c641b6432d82ea176c13d84cb0eb21bca06fc0c901bd0ca6319916485e3165489f42a380d2013c84f4271809a0a8c1b482710b8e16fc136826b023e0cb2151cfe904c211e455f8271158e2aac319913d143207e4087829700fe2b0c352920f0dd6295c17889b684e33fa4130804d006a0a8c150853901ee2afc138820306d2096c6ed91a484e309847f4827114ae01341948a19155607b429c80f7157e1a3c56180350b8e0a847ab86e71d7a2b3410d83dd0a5e2bb2138c2611fd22aac1948a19009a14e407b8abf04da09c408880a901fa043c1dd88f102a6359a194c2611fd2274a130c48501ee013431d847915ea241447a8a230652020c135922314ea07a41b7810f01021a9c34f869104c2243c1d08ad6922b14a4399490f9dda3f3c57d81c715dd0ca6242847915ea0ca4026490588f2121407b804d0c762bd448288f514452416524826b244629d40f48f8b074201f43ce8afb1ee62b5a47ac479090a01349128af48c77121407b8549006a44844f6448588f212122e6c5250e65121689e8485227a1732316c0412039173602680030a92489a2e5c1e9228516b60f487948a9301c402644859fd2))) (q (q (ReplayFast.packedGroup 6 0x1ac03483c307620ddc1bd882704da0a9c16085ff205618542b08a851f010b0644d8539129e22642a9850b112a225c2e984bd098e1d4c3c985d30c0e0b043f8426d833e209c0ea806906ee0ee41bc8555113209b44a7889f0a1a19b40708897112615ac2208d6f0722223a136c19f03aa209c1df886d0ab222542ee80a10a720df41bb83790bfe36cc1a98615112e408c25e84c70ea61e4c6dc889b0bc2338c107d18313190756050819f0a7201a40ea89a1041e1ed42cd85110a1603ec39d889b0ade225444e826d2212176425e8675102611ec26388930ebe12446ff888f07220334214473b80d2067c0ea820f1222268439d8473100723a433288e68e7701ac05081d500d2067c10787b50b3625fa189c37706f2345a0eac0a1033e14e4034837d06f2209c41b831312e219ec33e8db3106620b4418859b0a1e255c884882f101a11ec24885d9097a20ac2638391019a1d7c6ff84288143067c035806906ee007c1dc81d5104e208c39d883712e219ec33e8833105a166c4ab80a08e7701a4035819f03aa209c39d85fd06ee178440188330cde20e45428966900701a4035819f03aa209c39d85fd06ee009c01a85550aa624d441085bf1a120bdc412473b9046209c1bb801f07720c4c41a86830cd61a04416883910660b842cd80a18142075a35ec61b233515be44d894f113e42f444c44738cee19ac475855511c907560cf806903aa11cc42e856f041e0ffa2b7c0690ade21ac2ff83c3077224d415080351bfa21942c386810a1a219a2b7c66f0cd6219428a886688e707540cf806b00d20ddc23986bd0ade17f44c546bd80d60ddc2ff898a8adf0ddc4a786bd1132227c01a859b0a1624d444b856f15a11af61bb894f0d7a19ac4d188de8d7b0ddc4d188e488e7067c035806906ee007c1dc89a5041e075c050826d0616239c341866b118e255c475430b80d2261433b866512ae23a2136c069113a226c32f8675113e255c449420f87860ec428a85130ab9075e68f8223187907560ea806900d6067c35e8377041e23b415389a1108a214c162866b10b22a9c420873b1a1107560cf81d709ba01a41e183b103aa2a9c1368069004e005c3ae861b0556338c71985e1032615544c341d7833e01ac03481d709ba0f0c1d8830b0ac22a941bb87cf0f961f1c1748d088617072c1bb83790b4e15543e787bf0f960bae17589ac83af13741e183b103ab157428a8806833f01ac1e183c107620ddc1bd83790f760b240eb89a1033e0db415582a106920d0c3128f810aba169c0ea81cb030626b43f387cb05e61f1a0eac01f041e4194239419f8f76075c4d0806b06ee0824667898f004a1eec0eb89a106160f0418d810304120794035837706f22a1468b8c8d02ca067c4d28d1f03aa260461e41d58a5201241118f0710b60394401419f85920d140cf823503aa39f474549a587860ec41dc859b0b0e141c2ae498f80d6263a4d0c3c30762158c288856483af1eec164806b03ae26841b649a3806a2a1c49a49a186ee262c4c7c377150d0a9e1e183b10a2a144c2b041d780d60df41bb83b906f20a9c1a283490686075c7f685010fc21e4468f49878fc21f8c33387ea83af0ddc2cd85550a16075c4278859130e20ea0ebc7c503ae1f2a4c6c0f7157d262e5428934931312dc81149878ade347a4c2c6770cfa230a4c0c01f077237924bfc3531d1525c641b8665107125be2ff89678c2a338a476d05517bd201e3f387e30cee1f3a1ffc3ff10b90c4e18988368daf144c0c540fb81f6236a189c8270cee20d207dc8d90cee225a035c06907860ec430885a900d603ec13886d681f70f0c1d882030ac60ddc2fe85ff14de259c07d894f11ca237c335889881f7080c1d88377002e0c7c04681e9143901ae2d4806907860f041bb83b922fe01ac2fe85ff158241d4568859511ca237c32286690cd62b14460889902a639c2035c37722fe005c07d806b09ca2ff2035c0fb0b520f0c1d88069100e0814189855d0fc20ddc1bc8bfb002e007c47687b50a2601ac1d18b1891db0ddc2ca8c0307860ee412185870a0a23b2189c37701f601a4403820517da0f0c1d8861117a609c42d483b90ab225bc2ca8c030626090c1268fed1c321784290431386ee2fb45e981e507860ee44bf8971130a162418982411302209c0b98894930b005c01286151e9a02f24bfc0691c663ed44bbc615129d25c6034897710d925be0f28069119e25bc44c897111be19ac4728615154e38cc4c0887292e33ed42f0887319c6186c4c0496f849a2a24419817310e5201e13885a907860ec4308837b0ac2158c7c0861b12de201c428888505d60bbc44c8a8910e5201e1e183b10b52158c1bd85611f0218543088377002e0ee42ca897101c21414403808903ce2f4a4b8c37706f2300c6b7905707462e224b7c377002e13945f640fba2fe03ec1bb837900e226b207dc37722fe0f0c1d8861101f6339c1e183b10c220ddc1bc8ce500e20e8c5aa480787860ec41bd856112ce18547c047b59222238446f867711310b8e17188c3118e19cc46040fb80d203ec31787e685c70b8c470867f11cd0b8e33c867511bd03ee8bf83b1078616a430883c1004a03ec30d896f05c503ee0f983770f6a020435286eb0d4e1c3c313806912e203ec40382d1195639fc2598cad096e202207dc62700d20ddc00b802501f6) (ReplayFast.packedGroup 6 0x1434050889883132114190886c823701a403583770c4e03bc0c4806900d60ddc08d8bdd004e005c28785151a85046e034806b02ea0ddc5ee862701de226433c88930882223c14280ef004e005c16083910322143444b40db8f6601ac034837701b62f7408d8321049a06c40fd8e0c849b01a433b87e283630ddc034806b04ee05d433e867b01be06c446088cf10e611044598173049a20ca13bc62b19d50936286839111ad05d61bb83790c5635b208dc0690cf601ac08d8183049a145406f8851119e05d42a283bf10e5093603580df06ee06c44198851119e15140b88cea836301ac03483770499060e034862701de01ac1bb818882370ddc034806b17ba19f433d862701de009c00b811b1a86060c0c4c24d0f69060e013801706ee007c1bc85670a0a20cc46088d708821fe475688b302df018c703411b86ee01a403581c51c19036e3d980ef00d601a4013801701b61f9c31f8325064e046c0b781930bd214444ba863882df01ac31f8327064a0b9c034837702de10a4429883d0d0619ac425885905c2384440885eb108e171c3f7416f80d6048431f411b8fce1ecc035863f064e009c19282e701b601a41bb8017031638d408d8027002e062c2aa411b90a620f441082bb0cd61a042eb82c510b2214413b902b0de620ec36e911081b71ecc08d816f01b6060c1908fb48307036c0348017004a060c28a88e10d0a231c22184cc830721dc03580df11a6177441b81730ffa060c21f88b7019225348004183802e009426640df86fa0ddc15840db80d20df41bb801706f6007c06d81890a26178c43b88370a1e2564709888905d225340368b7303f62d9206dc16d004e005c46980db10ee06442ee80df118e110c45587fd04f61bd439f8441099622da06fc0690d0a145447040db82da01a40c18837016a1ff415b88ab0bb6037c463868511c214244a688db01b61afc82040df8ffa11044a680df116d05be08d806b06ee009c00b885502de06c4469818f0a2a071447085411a3906c60b6806906fa0dec28985050bc6143c41b88db12b2238415b819b0bf2384c34281b11112231c36c82650666110434c87fd019222da0b7c11b10aa1ecc035837d06ee05d40b782b18bc613b20bac377080a3ed20b7c11b11a621543d9806b06ee21dc17b81750aaa337208dc7b300d601a41bb8027002e18fc2f086390c360c94193831302de064c08d82b1080a2132158c325064e009c00b85e102de064c1bb82b1080a20f2158c66f064a0c9c01380170bc205bc0c982e7056217741df855510a2210428a8821058a09dc29386ef0a961c0c3b88af90dd641822aac377080b048421443bf86ee093c675817510a1046e3d9806b0c7e0c941938027002e17840b781930c7218541bb885910f2046c46a85410aa905be1be837709da144c4dc411b8bc201ac31c86150f6618fc1928879064e2164013860500d20ddc00b868711ca1e9c12785150e96159c41c91c702de046c8308c80862717840358639004e18fc193861500d20ddc00b86850ce22164472824f0a2a159c09091c685c71784708424d8c56093a077c0ef05c605542b7806b00d20ddc31f8bdd101503be2b782e302aa00941898349002e03bc1b682c3016d03be1718155004a0f040a980ff0ade0c4c0c383b1002e021c0358377077e0cb43df87cb0f8a1ee43d6824d042e099407287bb02da296415e80ee877f0b8c0aa856f0762005c043806b06ee090c1df43138ade01ac31f82e302aa009400b856f062601ac034837717ba238447586670172110c47342e385c610142b7831300d601a41bb863f17ba2384463866d11d50b8e189856f00d601a431f82e2880b15bc035840500d20ddc5ee87e68adf15bc18a831b08e515be044836900d61efc1bb856b9d5e3472214d1c7085115861e183b90ab30d1477a455582ea33aa263c10b01a50c4e03584c7011215541b487bf06ee0c4a2aac4c7011201ac1bb83be81130ec400b8088898f131c128806b076237d410a44c780d60ddc1278069063a18ac3f344bd89261bda239c017004a02da214cc0103d233aa1dfc7bf065b437c0f88b6286273abc127423d803e0ee411e42eb86fa0de42bd8db0858b47140b7817110e10b0644e80690f6a226428280a18cf2225c44983910882223a035c0a1035a01ac1bb83b9058242a468c42c186ee0de468b83a303aa2d92153c26d11d619c4463426d8cfa1994465420f930a239c34188c683ab005c00f806c833f401464640a180d614e40348377077202840ea826d033e17f42f082a70582110c21f9021131a24d467186bd0c2a25b4162820f10590b161bb850d058a3422160c2c1054f17842fe802704d624d46718fb50c2a137415385bf107215543378832854f382c15342c585d20c4c441839110f90b0600b80250179083e3428671106640ac41c419f83aa02841be8379041e067c8158db30a2d067e107826d03aa02840cf806b0a7201a41be837706f2253c16080350b36169c2aa8db1077e20d4468885311b223a425e8671118610a449a8313072222d421e87fb11520cb443a8e33058a186c0e582eb110d10a61bb83790c062af41c888b4877f0aec33588d511ba174c25e9089098d0b061e183b10ac211cc46f420f84da07540cf80690aa625cc0ea80a10a720ddc1bd85ff06a61854811820f1f0109b60ea80a1033e)) (q (ReplayFast.packedGroup 6 0x61e02e84fc82df0d246fe413b9daa10b208dc6c31e21037e14e843881bb042436f40c986e23db2063c8f7161502864fd8ee6811302243f3408d8fb60e043e8408981421f3c063808902aa110c0d887b28113031c04683c106f60ee41bc808905520a841a48347068603241b088cb1116207c25285e7087621e445c82f30901022606e80c705960db400b802501be022418d82d7016d022608f80c701ba143c2b28089004e005c28a818f1c12212c236880081bf037406382cb06da046c044806902760f0c1d885631c120a1406f413b909619e4428411b81ba031c165836d06360b5c23940dd80d2023406e816f00d609841b48363018e0b2c2fe813b0cae196c0c38daf1c4e046c1e183b1004e007c2b1855d048614140d5418787820ee40bac13d223104ee06e80c707860ec41dc813b0486161c282855d06d2046a09dc0dd06d204ea0b7c8e50cf2232a09dc3c30762158c08dc0690c5e30ea06ec06b04c20da41b180c7059617f40138017003e009428782510496094c0c785bf01ba053c28481ab055e036421f80bc81bb005c0128ce0818f02843e780690fc619d40468027002e007c01287d500d219d407d8107078200940a980ff0f721fac3d680c701ba1f2a063c0c7069201a433987e104ca183c17a833905a60c5c382847b0bea3da4814857d0fba06743e240fb81f605543d940fb804e005c00f80250fa903be1a182c306120db206ec3491c710236034808d0fce197c3f140c987860f0415583431cd10236034808d0192037407786610cc62302077c8e10cda231a064c50f0192234c321806b0782005c00f83b906f20e0445580ef0a12145421f88c711b620dc036894d116e127c23f8391171d0326287808d00d2198c06480dd1175032603486630c8617dc1e08017003e0ee41bc817501de228c21f87f50a2a22bc24f8509105a01b406488bd00c60af41c8819b216227945c787690c921c02077c08d01bb110c00b80251c51023632180a100d601a444e808d0cc2110c44c888d0a1e0e0444a40a180d601a41ac80a10c861994046818912b2110c28788ab0702234a050c7e700d20df41bc867d01ba093407780a110120a9c1438db31efe143c45e861f1176145443f882d05da0adc0cd811b0fea018c17f80b510dd0286077824d00d6110c07d80a105d6062c22083530afa3dfc4ab865b0c3e11ec28a816f066e061c41488a50fe6228409d887a830f0e0441788cd0fee22c4440813b856e066c064839104ca0cc2050c0fb00d219ec050806a81f701a433d837d06f6144c2f185050a1e256445388330ff2235c2208e13056e17e40cd88b3110a1004064826506660a543a28391084d03be12680690cf601ac07d8187088603bc09d89590a1e062a09dc0690cf601ac1e183b9088212f44ab813b0a0a143c2c3413b814215e40c8838110c620bc46687f7116204ec440419190be20a445287f3114221ec09dc5f900c6032409d418b91aa0e04456418780d219f41bc82a7050e218424d88af0a2a01a4143882d056e0664284850f117a22ec1c890af0fea1da4370911481f70934034867d01f60a1c43088170a2a20b40348287054e0df41bd8509117a17e408d85e50fea384c063806310fe04ee132813a81f703ec12680690cf60df41bd895910ca206c2218441066a229c45985fb02ea233c28985e31066384c15b81990ff2221413282ed03070fdc70f4175870201aa0b7c8190702205207dc7c50f7209343d680c70a2a09ec3dd40dd80d219f433b8359002e009408382fd01ba1ed41078189031602dc3fd80b9030e0ae44438265066605d440e8355061610f424990290afa22d407d89b102dd05d60638905061a1c1206ec10700d20df400b837b004a17c405c8443087e0a9c14387f5078e22bc7098509057220b42fd80c910fe22f40cd80dd04ca0ccc6e8416f87fe03240ce8e2c823701ac03482871146143c1c088ba81df01ac28985150143233c1c088a6811b0a9c44f889d0cc6224a035c11b0322028408380ef00d601a41d88377002e05bc31f8323011a060c142842904d62114338884a82df09b4034816f02ea06444ac851512e214241bb8017003e0de447588db0ce2231c220806d129a381c45b426d80d205bc0ba827704d905d60b780ef00d2227c44e866304ee224a0b7c0a101de05d40b7889d04ee11b44494175832201ac171416f83220284083806b00d20ddc00b801f004a0de413b82870a2a142403680b9087e05d43fe88b7106e05bc46d4287850e238434288c6850f19ec33e88c082eb19f40ba88af072222f213dc1990d2d09de0c880a1020e09ae00b80251c4106c623787d0832301a406d80ef100d061e1be837b030e0a1c709418b8782009408184bd01fd062640186770cd623aa06dc0db023601ac050810701de01a41d88377002e18fc191828503060234214866b1089060e13585ed12de0ec41bb801706460a14046842910b105c62ff8615006a338a08dc0a1020e11ca06dc0a1020e01ac1d88377002e18fc2398323050a023406d40df804e005c36b819281b710a442940a18f6603bc0358069004e005c06d80a1113a18fc192832701be062c0c985e90a22144c31c89771131037e07780a1113a01ac31f83270aaa2112050c37700d201ac08d827702ea2f74077818301be2254050882702e605c40c440a18a2a) (ReplayFast.packedGroup 6 0xe7c1d18e15135a0ddc532821b168616245538e44878709c42d1907504ba0f0a1dccf3f07710f1e86182cc87630f9c1d842c588b20b1218ec3c7063a100406083d500e234ea200c31d078e0e8c6ae8ba4863b0f1c1d1811d006610049248f2123c602145bd81e500e22d7413d8b4b1bbe0c7459b4401878e3cfc20080c107aa10161cf8d1c88030f1c1d18d5d16d90f1e1d183c708023cfc1cf8071171110061e38f3f073e347a1e3c3a3023a00cc1b885931e7e0f1c92491e3010a0794200876b0f82329439c839f215642dc25580711d3e2d0c09c8b84880314942c991630a9618cc0038925098a12fc62543c787463cfc08e8033073e0f1c2008dd3010a079415f8b8a878f04740248b6512d21c340f283c688030fbc12143ff9a92299465843f7996240146be43c98b920fea13dc10d04f50f1e6ec8cce87870e7c1d18b2e8783082453143bf873e2f7a1dcc3a31c350ec622c853705890e4639a82a686fb190c2c2437b87e6165c602433386662d521bcc7811d9d0dde6df8dca86a73d543d583e70b0e3eac28284490922113208cc0ab023239821a1c2bf177d0ce62cb8b24801b05940f585270dca003437e43378b2e33ba199c071199d0ca60fa832884cb09940f0433187ce41dc736432580263fba191c2f118090c861788b8a863f0f9c1708316863b0124135431b89ea3ec218bc3e720ea3774162401f8a5e0f9c0568fed0b0e193c32984f51f02173c304801e817b00c405e431383da01fa186c2970f3614f485b43098b2e0c22185c03123ca106c26188f0825f032c0974309896629ca17fcdc305fb1cd4178418582c646b205ec41b0f5601bc74b818501790bd6091821b194501460188aaf0836479476c806f075e0ed474b804f00a2144428380bd20ea28ac78d42f3a0363ad439b8ecd05db058c1f94017802e1ada067c017019d069e00b81a681a3005c06840f9802e03e2175c0171ef50b8e00b89d685c3005c30b42d7802e3eb2169c0171ba9060600b8180858b005c1e44029802e00a2160c5250b2607dc80d8e3b0d3e3ad49238d60857f025c3b682f0857b082484d42b78162135215ac21b1a250ac60ff84dd036a271c6b142ab83ce1caa154c72b1cf645920bec1ad02f90a9e17883fa854b0bc431784b321c90a867a28f08853b11442568474852b3d5c532428796e2038213dc52908a60b4451a81b084ef18048c6426b83ce37620d9c1b30369094e0f28dd8847b043c76042319f8a1d420eac433090906ce1f5859b0a5e488c11785890c2a3f24719419d89ba24fa0cdc017015600ec01441938222446a0c7c12902163e4a0b8c2771a4605be1d28b6681f7446c794845f150502361a2829b05860b248438d2081130e8c11d406b8e721cc4344406980d20e7c1d28b8e80d301ac6c34025804a0e841cf8b98804b2e441d28d88803f3aec2904017802e007c07d80250fa2005c01a80890bd625bc046906d00d103ee221819c804b007c07d8441032602340349067002e02242f4802481f7102c00b819d0891005e034801f002e02243e787e101f61a043f185e112de0a844c440fb80d2005c3e787e10cde1faa06dc5fd236d033630a919a803f007c034402785a2324200fc017004e1f3c00f87d8804f02242f080270fb1023600b87ce804f005c3e780890d0a19c43f0802582e21faa00fc6830fc5005e013808d019a0b0c1b6802701120334161820f0fd6023400f87d1004a1ecc1d88017010e0f041bd83b906f20aa41a3834d23be1ee421d826b0fa503360128472811b0224012831908e5009e012808907860ec423983191512184431f4025804a009a035c3a1172d009e044831f020e007c3e880fb0fc201a43368f4d0c2a1faa012c14f02aa022418f8107003e0f041dc87d101f61ee47a680b50c3618543e38e370f961fac25287bf09060bbc5bc401f81b602241be8027002e0dec00f802500d202342ff861502de03343ea818f0fc201ac33f85cf0bc21f8a0c7c569011218542ff837d06f600d42bc85cf0fba17a42f085ed0fb61f8c3e387771c0a36e2066c089011a0b843dc903f0fa603341a4902308f618542ff80db06fa0dec03585cf0bc21d043f1406b84c201aa046c06b00d2036c0d6840b07860ee41bc87eb04621f640c787e10cce1f8c0ea84410f5a02343e980630a0a160c3ee879109ed063e20580db01120df41bb819d0fc60afc0c985e90aa613b4281816d0fba063c0cd87970dba06cc03187ac8327102c0c9419d833a01aa118c06b00d219a433687e30fc20676287808c81b7102c04487bb01b605bc3f5819d0fc201a403586670fc6144c046419d8a22064e046806a81b71eec04480db006a142c28a80690fc606740c9896e833b1fac4d786690de208f43ec40db8f76102c04483c3077206742c1850d0a0e023406d419d8ac202241e1801f0772408c0358ffd0de2161c283808c832702242f685e90b6e094c2858035004e005c0b78e3f205615a417386c1063a24d40c98e09109e20f441d884d056a0674118920709e109de1d0827684f3118437c4277873e2da2136c47d133e3472135c487179109361118c40849734642628d2e848730f41cf8c4081bf0a9406f42318bbe09e2107c34908f106c61b88914835717fc30e400780e2001a0ccc4e31d6106461ec8398831f17545f5418b87be413a0c4c23109c1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11e658c81cd163d0cce199847881130fbc1c7808888f30bb41cf8bdf0746120c02284e308f2072c7568e9103ca0afc1fd448385da2f9a240c07107462c8a199c3a305da108c02283ef071e0efc0388332877f0bb41df44239eca01121d6c4dd1d210df60099082858b14cc16243339eca08ea169c3d105a50c7e9168c7e84a748b4644401189b60f441c48015002244a420c852f06360c7c90240a784a63d6a022c3a3014e0114176833300e22c4a199c39f06650ce613889c086670ccc053804505da01c458c8f6f16410cce02280a705da01c40f58527164a12cc186c5970c560eb20a5c3390995029e1cf80a681d73d3c76240a7814e03ac022814b074601c45ad84e103e201c48f2900509862d846508b3c829701141d1814b00e213820a5c0710076106c6f38b61167a165c31584bc81d7029c1d18332814f0e8c0f4814b01d63dbc05340ed895a11441c240a7808a01c403e869f0d4a1bac02482ed06e203b46ec8165174a1a2c2d180a3014e12dc5d384b3235a032c1b48e8116960b0608589b70cf604be08f896281972dec10b863f0c5e2672053c69f1b863f8406580a3174a048c6e5821b1d6a1cdc35286eb00922e7c0c784ad08a21e6c85b8b4b06fa148c21180a70f0616641858b7b022a03f407f86f707761622076c07d0d3e370c7f086a70d2201241b882c105ce29540b28527208e1a2c37c861301da04ba160c1df00fa1a9c3e082ed042e0b0425b863f0b1618cc3ac83f113390b06160807116f2043c1848ba285833ad439b86a50dd60fbc2568451216e08f464540eb874601140a580eb058207a4186852f00fa1a7c6e18fe10246372c10d86a50dd61c9475a85a904e201241b8807102ca1a2c2408b85096e0f9c17a858709de13d424d83928903370c7f080cb014615a40918dcb04361cdc024847b031e12b422890b716860df421180a70f0616641858b73022a1332186c07d0d4e1a440388b7717110b063b180eba0361a7c6e18fe102461a9c34881f700920dc403881650a4e411c34586f9059e028c075844f020a2d0a0a5c3a3090201147b780711fd2052c4e082c1061a067e2d1819e858307a403e869f06e20b040e38b9e861b2e9480d8eb50e6e1a7c5d0830d01a7042c91680d2829701c459b901b1d6a1cdc038916f02960fca240c04506e20e8c0388271165e278c4e0825d170a2e241a9c1e9239601f20e8c5a304e207440188ed5123d067e117827704b901161cf82ed008a0d4c240819f05da2fa47db8be7179e474c25f8bae89030d4c022848309020e8c5b744819f6e34ec20d8b0307f6120464b448386a6120c25284ec8907120c1a982c11ede13c2241c35309063edc66b91d3123630ba265cf0321d9120e1a991d31f6e0b0462291fb09950d4e66780451a3e0bb45ef90d5054f3ad439b82a685e70bc4677404585e60114241804d150e3e0c61e42f386a6011417985091f6e474c622450981ee1424278852f0b3644a41e884db240a10641c48011002a0c6c18f8c4315320fac1708f548a1312b422884f10a5e13f62cd84f79ffe0e140f2823089e30e8c5b644ed9ede335a270cf6f16b90bce17984a58076106c6f383fb18fe1206085830884f3149c13c8e0286a701141768bdf05da2ebc17691d3033f0e8c58a41859f6e474c5dd4045894a12040228185199e346c1f3804d00920bcc68e852f0b36067c34f8dc30e4a024c7f0821b024616242c381ab89de13d41c98421096e06aa0cfce51033d06160188fb7009a01240c28a9d19ae34d45f983e707f612cc265869f1d6a370c39b809307e6086c2c785890b0e193c27a83528997132c267ce511929061617983fb0b2e12cc31583f30e6e1cd43a58dc31ea226dc7f083b318fe048c7944045894a12042568045199e061468e859b242e0fec024818f191a11ec1b88dc301263f8410d812321aa1a94375830b043204540b2868b0146133607e80ff0dee0eec7f6430b821e45520c2c249030901167db804905da0dc40228cd7031e325426586a70d3e1b547db8cd71c12059434580a30615132e852811904310116256804508360fec58185970c5631fc25ec10b08d5129624082ed17be12945f2849387ce0bb47db8be70062284402683ef17e612dc4d983fb0b2e12cc1f987390e6a1cc46e182f51fc2190c329864f02461a1c24984870c0a44642678ebb0a3912961768fb717ce0dc422883fb0b2e127e5fc90b6893710840d5c4a1089618240d5437d8e4e1d541be42f58092370c392809305ea3f821bec393091213bc1be44938766115c26f873c890312041d18b651ede2db21c2c3d109b648145f8838489233d5489444879eaa0352240c48109070e8c5b2448187460bb458a8b5103ee406c8f286a707f6130c3e0862b22f911fe18483fa88f30bb458a44738962346a236c6530b1111ae22884ad21ca42da230c46b188910e6296852b0f0d10b60038b2c884f270465642078242081a200cfb91c9d0a4e149863a8787149c80e43b9a1fe27e21a0c113193d0bb617683411e7e03041ea839f00e234721bbcb85200a2d0a1a0c2ed073e0e8c79f8d5d170d0c761d8863c85db0c740388377023a0c744b4803306823a5c05b8315156e058409184ab1fc2370c39a82ec86ef0c7479f83ef1ba6090a18ec31d071e0fbc1b883b90b4649246fa91e31e7e0ebc1d983b50786) (ReplayFast.packedGroup 6 0x3c2151c01f01c60a8c297859f04063ffc138804513a2145418d8483084606ac90b448399ce0e845ac44238092007c2cf811506e207a40b2807d0d3e370c3458fe11b96028c091821b1e7603fc1dd8eab1fd90a8e00f852f0b3e038c1018fff04e2011428a831b054606ac34f8e510a250a8e022801f0a5e167c1018fff13a209c428a80490906435434f8dc31fc2108c0248045071e0ec47c6806881c7007c138804501c60a8c5128493002b14bc2cf920509b6005409981371b5e333424a9208892f31641d08b3285470a8c07180450106007c138859f0a5e145461b810f13261a9437584a1063731641d091588547038c02280830546468c087807f0a5e007c2cf920504e21a7c6e18fe11b96048c10d8277002b136c1e891290712004c00a831b0bd63d5430d915c85474014022801f0106043c8d1804501021a9437584fb00e20e3c0349175147d038e022808301c62f1c642810f21aa1a94375801f04e2167c022852f076232ac90286270022052424b40e3803e09c42cf852f0a2a0a8c0718f6f0927011400f8bfd026301c4078c3a11639038e1f3847b0a5e007c2cf82710a2a011404181092346124c61b845321aa0b4468986a70d3e1a9410d86910d861c94375858701e23d9c63984ef067a0004052862f072604c423a84770d9a1d0c071449383563c7a151c0450106124c60882a3176d124e02280832346124c084804518da30dc86a86a50dd6457a249c109008a124c67d814921aa1a94375851d071b136c137d205007609bc1c6451d8212124c022838f1ae601c403441ab8e4a370c00f859f0a5e0f9c13880491fc2372c091821b0b0e06ac7f6451587d641d412e4513876232aa249caa31e3d0ec61d08071168d0b660868bc6803f357400f42a3821a0124202401f803e124a14cc0ab005a0ec46f38111083a105414c82d91e9e3cec2e786591e5e13d475d80e10776430a14cc0ab005a044467082990545007e00f804516d23dbc1d08d1889f735cc8aa8d7889e308246298023205d052e09a8192803f011400f8cd309ba072c756848515a63a4404183fb04e607948ba862f204a34b48028c90803f05b486a804509f631040248a93009a166c34f86a51b861bac6e5821b0296006c027801f07f634b4185818f0106324408f8f4f1e763b120a5c0451882370c7f0812300922a4c026802d0b3614bc752814b037e34b40c784f1192113ee0228a93009a3e0a0a5cdc31fc2048c6e5821b00921c942cd852f07ce161c7f684ef09f6194c1c9878b0842052a284c0ab02223382278cf2904ce0eec0d2808889db02b425b83e7037e022427a850d089a112c20e84330b9e3aec22c84d782861e22266c4af07f512861e8920505d6189c6368451092f47e423b43b185d612dc09c8496862f0ec418b449787ce166c1d98d2b0f12128488c864f08563aec7c0851b0a42125627d9042815f04140578137213d124e0228be2890732140c78cfa88472574655440585a20f0609482a0864f048479042ed8c2a125424b82ed019a3d3422342ed864e44ea133c077015600a2044d2350b0d011602291e70111090e1048f5282d301dc0558fe9007a07ec14284cd02d2135c81c40e9843607142d180e881130e8c121839f04ce2e1c121839f008a022417681f100fe1a9c3e08d5f1715099e1218267073e2d94022808905da07142d481b518922e2c7618fc9019a0f041788b8887830e7c121804516ca022417681ff09ba16a47e48b731eea07b47f6807f04363e12176c10f02160bb45b9426787460e7c133827104860dc459789e307822e1c4e0825d170a120c5c443c1873e099c1218b2f051a0112176c5f31685099e1cf83a316ca090e038804523ce01140448243073e043c0858266848702241cf804504860bb41b883c1043207e4319807f0d4a1bac14e8d1b200a0fec64684b309490f0629c85f30ad632342938dcc84fb072c13e83251e75090e038804523ce10140228243038707fc0e1900e8487108c2498089008a072c26e83c10936022402283ef043207b47fd807f1b8a090a24dc10f0431124e038849b0925138620d80ba899b0b647aa80be84fb072c0178f2f06ce09f48a24493873e34741cf8045039603dc04484dd1a3e2a1c2cd84850a360864277810f03da0fec03f84b30c5e1a7c3528dc30e4a1bac8aa84751a36113c1f38067187a01247f08393024610847934485839613741e04267991a17cc10c426584ce09920c2c6510b19052e68882ae81130e8c0c2827101120e3c02282ed07de052c8b8823b138a2c7c25383e7096e13442d181c523b210fc1dfcf550c9e12120a5c2ed008a06141df837122e2149c0a543bf873e0efa050c1ff0b3e14bc05081c30b6e170483a91570c7a076a1dfc2ed008a02240c283a3092636ec50e83be892745c459043bf9b76028458c4333895a462a0c2c3a3077e061402284a7081602241768333162a124c5f283fb0b2e1c1c74690b6866701141768f6517cd06161d18184833b454c0ce418585da2ebc044804505da0fbc0c285390666474c58a44bd896e193c7b1418581120fac02282ed07de03dc0c283330a5e166c83a8067162906167b281851641120620d9098866711f450c8a1d00ce2c62044c08905da120419944a588a641aa199c2ed17d2022619982ed00e2022424dd1e70089120e29285930995)) (q (ReplayFast.packedGroup 6 0x334c0628011002a007c1208cf0818b00540088bd70106043c0718b5900f61a7c6e1801f19e2031461b8f771dd903160088015003e3e5a00ac011003e0384691801f00220384603859b01c62e3456c8ad5048e318c00a82031ffe35a41b780a585ce01040b281e900fa1a9c34f86a30f3a1b54345869d0436088410e80a5035a0da412b40a583d205943d1817700ca0acc062868c802b007c6038083214a1a94375810f0b3614bc0528d6909b6005465a845304dd005600f8adb15ae0052052c01f171a318c13a81af03e642940b2879d043a088435386910daa043c0208ad915aa0dbc7b08173032e103c20684d9022232d416880a5087207820b9c1f302e636348ba862f1b0e40948028cb484eb007c3d184c304ea44bc6b44275a14a1a9c36a81f302ca05dc13a80410d461a74032879d043a0884087801f15b22b541b78f61018a38b2123c0e10022007c2ba40e18f9a166c1f1852f09f228ac776824701c20044511859b07c614bc27c8a2b20ea016a070c7cd01c209042cd83e30a5e13e45158eed048f08d402e8716848309c42cd83e30a5e13e451590750e2e41c47d08daf06c9038600880831dda086c07187cd01c2429434f8dc316d2391c62040e18022020c0f9859b07c614bc27c8a2b01c241d477680e304e22a9c12087170a3e18347d04241839e090412391b502df241c48482e91215035602c8f988023038c06a8011003e2d5c5a8859f07c627541c6401181aa007c0088bd5074a48dc5e9401181aa007c27e8cd101aa007c27e8a710a7203dc2cf816f186a01041d28ce5002233cc0c78015190513f606a83a50f9a13f422884ad07c63bb491b84f9043630cc07085131c8d13f691b8d5519d1035627e852d01aa038c28e8b2b07c6145425684511dda13e410d80e10c861c5c01f852b1e8514566aa8b6a89fb145406a83e30aaa12b422884f901c2190c0f4807d0d3e1cb427e455581aa0f8c29c80f70a5e14742cd923720ea0e9420b8d1a8aa700fc38b438d8a7203dc1c68eec8a8b042c64945418842122229bc11f21ed145628a852d8f9a035228ac0d50a5a48dc1d2859b0a2914b607180d507c62c3c77684f9043603843218d550e2e2c7c01f8f43095a1144295c0930842486a28ec0d507c614bc2cf90750a7203dc175c38d1ddd016e38b805b05d514565d985151aaa2ffa28ac04107c614bc25684511dde13e410d80e10126144e32186b10eae13f624484211e85134e269912c871b13e438b822d20e20bae7d08daf0c1a487a06ac0e301aa05bc17583a501aa05bc00f8f6f1a2d0e162598b9485d7007c5b342d38b16439c65e416f8a5e167c29c80f70a2904be3a580ec802314e407b801081ab038c00f851305a60bac06a816f074a01a45a2810b08a612dc5ca84b314e63d64317867b16ea0da409740d581c6007c28982d305d614e407b84fd003e14e407b852f0b3e14741c28e510216114c35286eb071a03540088c5681ab0f9c72886a50dd61a7c6e184530216167c29c80f7003e14bc723821b04ee161c2c4864f0a5635c427a84b31e020352295c52f0b3e0f9c2c4864f07a23d2490284db040644aa1c6c38d1ad5147629c80f7171e00445c044fd9a2e34942cd8010870b32a40088cb685d7007c1c283a505d50e1600f8385187e323c839818e870b1144256852f0b3e13f4728810b0d3e1a9455186eb070a315a27ecf6f19510bae5a2905916610b4e16982eb200a01a2175c01f02de07a403e86a50dd61a8c38e86a70daa007c1d2859f02220bac5ba820302ca13641c184f7a0620cca26cc40b07021c2405d42eb861628fa169c01f0a5e13dc1758d1705a63492175c01f05d6315c5c081e91ad6010403e845b0d3e1a946e186eb1c8e024410d81231dae14bc1f3859f0b12193c2c384f5157a14e407b8d711a82043c26c840b01ab12dc06a42eb8a7203dc1e882eb15ba005227bc01f0a5e13dc68b84ad08a213f227bc59f003e14e407b852f09ee315c55e8b8103d201f434f8dc31dd2391c091821b03263ca431183bb076611742c48f811a9a2a9a27bc451095a167c29784f68a272f8458d8513074a2fea289cbb50082167c29c80f70a5e144c5e28f4904062fbc168810d078200446044513944214e407b801481c73f54071801f00e2348a071cfd50a7203dc071801f00e22a347c144fb8b1e42da276c0011f25038e07184a187aa0302071cfd501c5125e1fd91751a59051675a81451a3512560f48c2e8533043c53940e3803e01c4691801f00e22f8461f853901ee2a3414c8c8f1ca2042c34f8aa301c63492249c0b9156606b41924299951a14e407b8298890712b42288e8f216d108e01c8285023e37020afc22d06c6096a046c08d02bd0ec62568cd4856308242f741ab8e9a0a72071c59b0a5e13b4037401f9aba038c00f80451b7606ac5fe80a101e106ae00f80e31b7601140d581b30562121424b42b1803e038c2cf81ab09ba07144818271034207fc84d92230632095c72b863509a218dc2e7900d23ee46246dd842f09ba07fc0e289c71d22274471282a2835706ac071801f03fe36ec02284dd038a3a440d98ead092d06ae1588045010606ac08786aa8563038c00f8dbb0b3e071403882a302220ac2151c049008a0a8c655818f1ae50a8e0248045071e0ec40c7806881c7007c071804504063ffc1518bfd13a2) (ReplayFast.packedGroup 6 0x1b65f491751a6d019e11c81d720fa240200fc441072d005e1d7923080230364297852d0a72007c2b3806700da01d42cd801109a203342ad83170bc20fac83a80b1002e3d3407c80c5028206cc0c484dd096e0bb42238fed0866023415740d980da019c297859b018a00441f5852d0a72007c2b3907509ba15741d9814103120fac26884b7046a02bc88c85cf0a320abc0ca8283210e1582066c06d00ce00442968539003e159c058852f0b3603141f5907509ba426c806814107d612dc11a91191c6606540c640c587d608cc23640b18022090c1d984dd09a214b429c801f0ace166c104806d07d6147c03380af88560b82033c0af0b3614bc03683eb00ce156400881b306da0b241658c48815f14b429c801f0ace004426e806700da166c29783eb0ab2134483a818904120af428e851f06320abc3f490390189019e036859b0a5e0fac83a801100ce01b4008852d003e3d940d990a10aca0044104828700221374268852d0a72007c2b3859b041201b41f5851f015e08a4297907503123fb411984dd016207240ca87e900aa031621780d88163082415889c71d22098c3f4855e815f00440368ffb0022166c15e909b03ca14b400f8f65214215fc05784050b6e020a057cd410c5e02ba036c0c500d902860508473128619a44a340a1927a24ec333893880db166c29780cd07ce01b42ac8011003e14b405085390ace14ac058871506da0b2462440b18b3614bc1f390750ab2134426e8209057a147c107818d2072065421b80b11c49033600880cd039606aa066c06d019a189c00f8011214214b405084dd0b36038c21d8173015d0b8e204835481f7044407d42a983d60aa2170c3e90ac50b0e009840684871374121423588b212f206fc3e101bd019e1718066833701dc0cd420f8586083a0eac5391c11070e0f5872e835701b405080110b36137406680e32142007c2968627087602bc1ac81ab15a609cc5f0821900fa1a9c387849b060d06ae21d8173843210141fd40e38a5e082431a8f751bee14aa066c0a100da004426e859b0a5e0af484d855d075e14ac2ac8715067e1482050c06d002213742cd81ff036a488c0e2897d201a454418c8173120600e46858a770c7a028409e861524290286008806d036a488c18c80a101c501b603680c59eca0042057cd6917f635046b58555035601fa036c01109ba166c0ea81cb0a42004426e852f0b3614e400f852d0ace0754242806d019a15741d990a10386072c481802f0c1a02bc3298f2e815f18343048aa70876072c01784d115a60c947568f2f04e602bc01f86510b9e105405c8107018a2f8403e86a70d3e1c3c11a8c6b0b1a364a11ac62f22ea0c141688cb6818b2fbc6268b79031e3272036c01103aa12140e584dd018a17847f9823500da156c18e406d818a004429c801f0a5a159c0ea84850bc218f430d8619038613742cd81cb120600bc8508ff30c1a146c2ad823505c2160421d806d064a3cbc01f80af06ae048c10c8be100fa12a434f8c6b1b2606bc2c6caa3197912a603e869f1b8602448ba8c64846b006475640c58022070c26e859b0a5e15741d783b304263fb411a821b1c96444c254862500221374297859b0aba0ebc0ea81c3003e14b400890a10a72159c24284dd0b36072c481802f09a214bc30485cf00da0c9401f80c5082a02e4083843b0b322f8403e858d0d3d16665f78c4d16f23dc464e41c383aa070c008457f9b1a27a46b844a987ce0ecc69584410951159621d821907f6345c202c5b700d245d460341d583aa14b400f8404837306e42868088880b05c468b42878dee46aa114c59b0a5e0a1a0eac0110b36071426e81d50a41038e00881c503fe13744be80e3036a1d7400f852d2142271c2cd900d2322159420241d5803e14b400890a103fe166c0e28257045213744be80e31206271c8069223036a14e42b3860d055e16643ae80cd1c6646442b28405096e07522b2c565021e15fa202c405180e361c6c685bb8b3e020a202c4050b6f01a451f83a516362dd42cfc1ed22e9101662b8ca91a822e046b58041080916667e480108b1b370c0498a51185115fe0868bc48afb11442568579821e3d622bac5bb0b8618f22b0d0b50afe15822b7c6f7069616122b3c0f715ad15965f7810b1939158e0a08f2681b302c406c4561896e3d8a2afc42f01b1126e24d8be08aab043c5fd437d86fa41ba21dc21903da2f82203c40701a3034421d452d8a5a35542cd83e30a5e13e4143452d8b3614bc00884dd036a0f8c27c87cd011206e47a5452b8ab208d228fc52f20ea157c31b868e89530b6432984a88a3b0b241584515895a3072289c4af096634b227ec929127219bc49e44738cfe19b44a444399f423f7c15742db85b610e4340866f129110e64a1866b128d103e1098e2682df0bbc0b7440d821e2f7a1c6c49717c50d5655391071bf50b3601c807701563c3c16642698c0609a217bc47307f50bbe17b82ef13350bde48e82f712450b6e495892d0cce24c2062c2d920ea457416d80c4869333146898c16846b084c11a858885d3091c04142d986aa0d442c44275887a0e5a0d7c10f035d09be0a7825e848f043c16c4241845a050c6a241af821a2f320b9c59f045a38c47f640e38b3e08b47f6834904ad03862058a4c8023357400840c5954e441c16f401580ba0222008c011002a))) (q (q (ReplayFast.packedGroup 6 0x44244a34067802209c40338d310142020c0608cff03ce35740588c1481830a3402540a18022012c0388b9b1aee080c148878f0742362a02ad2110456089c101836904be01d421281c1135601547ba81db030218d415b40678096065400880a102da019c060821902aa35745f440c180e203041d28d5d164503ee09a811101f6055a060c071074a05545be406780ce357460140a1802203040cb821919b202846f78be8832f065c6ae81b2832f01c41d28b7d100a45d20cac04b04e200440ca8197033a0e946e98b6e833b00441018071074a0a443c7839f1725065e84e8d1f1806080c1b49211221207a448589170cde244a0cac04b04e200440ca8197033a33620cbc011032d06ce1468bda832f080c146839f05221e3c67b41958022030668f828d19d9012e0608195009634b20cac195032e03040258d19003e334c1b78c4108a242740628218832f012c060801f19a62f8c62085cb032b030402580111a61030602581950182346c0228d251bc20e945b540c18182012c0cb8153187906ae294822306f20aaa0cbc04b003e065406081970b2a12c41f987370dca42741558218832f054c66740c1832a012c00883d51a3e03040cb4195803e012c00881951a6e33542ca85131d6e2f920cac04b032a06ac0a9c59506de054a0d7cbcf14e601140858cd102fe31fa0d5c011188e00440cb8be9008a34a40bf9059192d065e1d28b6e832b012c68d84b30022012c68f859507e61ce43bf804b0022075c2948ece80973574025418d808209aa096ce4d00f903d6257808d8c5e15e2025c071009501ae259829880cf33b40aa8d4880c7417c4ff404b80ce0dbc031801f0022012c041808d00d62edc60a8c11019b1144062c1650a52088c0f38f2280d742940f986a50dd601ac8ba8b9680d700440f980b106163e2c636404b80ce0dbc031801100962c745db8c1500d63042025c011003e018c03380c500962e6c2e58b328097019c03180110406007c062804b06de033457880a518d903664cb875b12f503360088203003e031402580cd039a485a066c36f15fa029463840c586de33fc5ac8cfb186e01ae22885291fd63a12033c063003e00440334063803e0044031835906d2031406c812d031a16541d285b1162e2c7c1f9862f0c8a01aa062c4b3018a16541f987390e6203345f68bff0c5e3b42031c01f0022018c07a80d9025a16540c683a50b622c5c58f83f30c5e191422887370e721cd43a587310e5a11c43438489081618142108448831b16541d285b107e61cdc75a8f2b00f904b609683a516fa2e840aac1f322e9036606c8595031a0e945a985b1053103d6031801f01ea16540aa8195074a16c41f984790e6906562ca83a50b623ada0aac59502a906361d28b1282ab0dbc1d28b5b02a714a426540f5803e004406c80f5025b0e9459140f5840600441d28ba1023e05940f4807d0d4e1a9436a86eb09b213dc0cb40d9874a2d7a031c045003e00442598063018a16541f987370e721cd43a587311b861cb40668bed16322ecc50d8bff142e18bc22880410c8a3ba419986870d12024c244812d02561e1415d82250e8d03361f987371d6a46f403e40c59afa352460180a18c5e15f2031c011096602841f987351b86018c58c8bb31d0a300a031c011003e12cc05083f30e6e3ad439a8dc321aa018a050c2030022007c2ca83a91afa2b3c62f8b89180633b4020818f196204547d480a503d2210c3378856811b33ec2cf8bd680cf2ff45c18ce718b23e2c6bb406399da30cc7428b54803f37bc3868063011a007c1048f6507f6004471e80c501420b6c0aa8153061e033488d806705d1031600886270bc218f430d86192332031406c82cb06da0d1c03340d9802238f410c851300ce13f40a880f5032a103200fc063011a0fec0088f6509ba403471e818d061e466400f80a102a613c406c80678432019c0cac3a516de2cfc06e8b14803f1374806818d061e46640088f651eea189c16584f106da0d1c00f850d018a08e40228565072a10fc22084b3126e2464499838103ad007e748851300ce05c482e801f1321063601c80111eca13747ba900d1c7a189c16d85e109e218f42e1861b2332063428680c505b601142b28395088212cc27e418d85b63a44685851309fa007c68a416782e234620a6c1150201018e7b2806281c7186c188863c80c702340ff81c509ba403400880710c4e059c12b80630436038c7c8858b233206bc1a4814d180a0e94592414d829a2ea40b9c0dd169d05361d282971afd038e008808d03fe13740b38063038a095c748897d201a01c48fb9189029a15fc0718c48829b01140b98c1681c70e5c07184350299059e0e283631d96059c11f825880c702340ff81c509ba25f4806801100e2095c7e48f912332312431381c504ae03148a88ecb02ce08fc1a8863d0b863e447488062818b020c12380c517fa30545e38c11176e2c74294836f0c59031603d869f1b8605247ac84af018a2e5c7428c6c80c738f4313851b0a02007c0718107031212cc4bc80630b662c5c1528b2280c70e940318bc312a62fb20c4c4b3052e3d6453984530b2a331a0b9c2a30635038e00f815a81b302840aa815302020ba4066c8fb11f2199c47f40c5895e3672046d09b002206d410581e5057a02341fd40b1a2ea3672046c219071a01b42ca862f1289) (ReplayFast.packedGroup 6 0x37bc0228d2917c21654035c045096601ac539821902160a0a026c03102fa0fec0258d2300623bcc0088d31049a31040248def17c6024c3568eb5009a01ea0bec03100220fec0c4817d008a1654694418980620fec025817d096e48ea0bec03107f6012c0be8be30062334c77980bd817a31020bec4a1006102f600885cb1a6100c60c48f6b00620af2026c10b021e32442f980828063062405e8189080206240be83fb009a165c0188fd71e0a144c1258be50c560fcc39b874b0666102c3d59127075e141c86c424b8b2e075466a862b08d6042c18f41d583ee46b20bec04d056e013414383fb009a07dc0ef404d87f601340ea85911faa34c2026cd230312474c620804907f62f8c66981f715260134018901b0d4e1a7c3e086d51b86025c0498d3104362fcc0be84b707ce0bd42c3864f09ea121a0becd2d02aa05f404141d599a62f8c80d86a70f82476c1fd417d8062106c08f84e10f5602e413984c302fa0c920c4c18903aa092c68e8de1073e349a0eac70d07f606240ea824b199e38342cb8de11a2e0dc470790f503ca149c0b2854b0ed61b8c3cd86f9208e346c22982cf0b8a32320eac24b0312075454f863f07f6165c54f91850431075612581891bc20fec315806f035a0e7c15d8cd08313092c0ea8301008a0624693430199ae01146938be707f63f5c69a84b11faa172475b41d583aa0c04017824b02ce0a1a182c045187d07560ea8bdf0492092c1fd8597235a011417b8fd71a2d075612583fb06022f3c262804517c23f5c7ea8be517d212c40ea8c208603092c17dc3fb05db165c25982db83e246b2031c06307e5092e1fd8d2f05b618ac1768a9f19a6092c31081ad00dd0bb670782da84fb09f46488527217d0b6e176811f1a322f8c69781f105b60b8466942ed97c634bc0f88083092e401414a8c9085c301f4351871d0d4e1b540168fe30816124a16dcead0036314a16cc36706c20aba16ac10b09da192a0aec139022a0572165c45308a232da164c10f0f310b0e35a9078857b34bc0228d268577131431042b7808a3342158c7cd16dd0a8e855871b20350a6608f8aaf0076106c73083af0716113400d850507310a1e0228be0850717cc6474263823e0582051c64b0146314a123c1f10487114425681ce847f011410c849b0c6611aa11ec765157908d662b8d41195208ce846869f1ced08a6291901c844f265c6574225996212946a4420f88a20dbc24f40d1889a112c20180d0841714942654209869a0f1a0ebc11f1cc100a602f8028839f043c0e5d0910479053609b82d5029907262c382d91c4506ce01182c2833b0ebc82e41979afe0e945d14189805e059e0e58f0481f714c4299849081ef3fa426d84130c0217f428b40e38bda038a078cf6f009502862ca80b080cf1d9457240638e721cd43bf872d073501561f280590c8a12c439a80a121761cb410d84ef1be2123c1ce404b80c6012c02a806701f603046964067809601546ef806300ce03c45f2807120c601a2078c04b00c6015403380f716f203c42ca806a81e3004407840f78096018c02a806701823e541d283bb1ce62daa060c3691375019e68d807120c62e141d18d6a80ab018c0258067197e01546ae8c1080ab01545bc801101ba367202ad09d1822042c696909d182200446ce8af315de484402a821b236233ea033c01100c6019c5bc80f702ce357406041679afa12cc656862f08a6043423a813f9dfe1d2207bc07917922de4317818880cf018c84e806717fe03065f28071074a2c7a058c10b14e5019e07b806700c6004429480c1027e0dbc0ce820306d2059c05885290c8e065a0ceccd5192607a48ad419785ce19c45398197074a06744a882b906b5059e0b38197133206761018544832f07a485f8c8682cf047c4b2413f9a3633a410181e91225030603180c11a3642fc64940f780c600446be80f19a6e01c41d28ba080cf14e407b8063009600442ca8d7d1a6e01c40ca806880c704fc031819700ce07240388d5d01e104c60e6874881e303c4603406780c616ec0cb813f00c642740338be30262301a033c04b032e04fc0318067033a374c0b3419da422086c146807108a20dbc7ae8b59074233c20cbc197027e0dbc033827100c6012c0ce81b3039335745f141b38f1e0a348168291043607941028f3117ad067603185ba832f012c0cb8271032a144a0cbc13f0096019c1f280590c8a11441b785290dfa1d547ed8488832b1e3c1018290827f09c40318067009634641468ce708a204fc6b48371032a020c3738d5d17f9065684e921117fa054e10d8f5c827f1e3c831902d039e0a44655821b06ca08140418d1317f902861f280590b2a12c432287390e6a42ec3bf872d09de3b3c1ce83ab0a81018e031815300cd018e0508067009600440318dd316c9018e2ca864500e2018c1b888e317024424816406388a214a42ca84b10c8a018c82f821b0eaa1de481684891c0e139a050c3a50096019c32284b10b2a028409f4181808a345a09fc04507e6345c3d490ba81430e94008804b00ce191425885950142060429c80f70022251c2ff865b0cba3da432a9109027e1b6c2dc85c304b640b400d81e5040a2fec8ae8bed04f62f0a050c0670b2a191400880a083030fcc53987370e723ad4398807d03ca02c410c830105f61a22058c9471ed2442412d40a1a422)) (q (ReplayFast.packedGroup 6 0x15612a822f20fd014e0298ced21c23392029c23d1bbe37bc54f81fd21c60954028cd49196201360f78294806b00d458c804d00a601145fd8fcf17fe0fbc191805100c63002028c04517f6164c02a8c04809b00d458c804d17a60fbc6018011180201445d984290a4e059405b8bff095a01b439b87350dca370c0f089971dd20b3c5e18123032502de0228bfb1aaa300a036c3ef00220dec6004051808a43845fd4035809a00d40288b7316aa01b45c4810f017a264a036c1f307de004405b8b8680a300d4026805100da04ec0a290a51d6a1cdc1788104828b3e2c625413b98663374052c10f21f901b60288035009a01b402291bd00fa1a9c75a86910e6e0bc40528d7080db3374087807b1d6a1cdc1794051806a01341f7827100da01440088c5f1a9201040878f93024616a402283ef002235bc6c284b3011a012c22780cf896e3b4a028c051008a05140678b7b1ada429435286eb1aaa35ec1858d82819f01148df901b1d6a1cdc8a08d712282162c6aa82431afd01461f78ced002233ac8df805080db00d413880ce806b013401a8b5500da2cbc09d85cb171104ee5aa83ef00222e1c0fb80b680db01145c0806d1712418c3cf8b430246042c728852922d502968e1902c80db01143e68b80806b013401a80a500d904167c58c60814b02947c591d105e23182052cc331f3e0bca036c045009a0fbc0368ce51ade00446b681f702cd01b601a804d07de09c4036801104062b3c5658c5f19da0da42d4804105ce02940f4884300fa1e7419a869f0d46086c10e8dc30d3a095c04881ad00ca0ae40c1406d885201f434f8dc300da360462e8ac9049e0f8c27c80410e2e355402d8a2b0122006c6bd856f078a048c082822680db014403e8eb50e6e1a7c6e186a70d224504534821b00da168c7778277078a31846aa805b1afe05344cb8cb280db01f475a873700d9014603e8eb50e6e33ac8a08cee806b01341388035008a0144101806b19ca011429481e900fa1ef4353869f038e1a441dc8d6a80d716a40ca4051808a01446728d6d03ee0afc6b84051885201f475a873705e2360c03e8eb50e6e0bc429486a70d2209943bf87c10d3e164c8b19165215642dc51d85d90c5209e44af800b06ea0dcc27781e10e2215c43d2833a806b09c401a404f8c52442c1ba83730b6900d602283ef009e00441018ced023e00d4658810b03d223ba027c045047a438c12e8045006a33b4658811f2036114c08587b10f4101360358271009a2c6409d8bb30082013c0288c02809f09c4027413b808a01345fd8bed0f1e418c3cf836b05022f0c16e82ef02de0a540ff8c00809b01345b9810f02762e2419087371d6a0c4a09dcb7307de00445c3832d04860a541bb404d8276011402681c502fa13742d481b51206189c0c4810f00f60a5c75a873705e235c420b8d7e8313312c7428dc30e6a05fe178858a82fb05f4087806f00f63e1c62e417d9896246c5bd404d87de01340089223036a35241398627021e0a5c81283f6809b01140a2832d009a35b40b3c1df1ae105160228ad11ade35246c081f90486105c6be413b808a033c146813b1ada01bc6a0413b838a1e3c1b582812289033e022823d04ba35bc6a4805907ca418c6f282b5196102f675a8737064102de0ef8b8a80df164c80c406da2823612035c1fb1e15018e2d4804b1809014e5d9804100a3088c0498dc30e6a0c8a027c04517f601360e285a3027500d683181351dc635ba018c4b3095a364a017cef10d3e43e2015c02f005600c47db85ae805f0144015cdd3006a0134017802b041900be0178bdf1a3200d402680310b1e12140a28cce809b00bc0268d171bc200bc0268d17006234642c78bdf00a63f5c75682f711da46b2026c02f008a346201ac02f1a3200c402280b71a2d00be01784a1006200d4017806f0a16144402785ae805f01b4017804d00620fec008858f00d601145f08fd717ca2ebc5f4822300c501ae242803107f600442c7806b1fae144c0d7858f1d6d01ae18280451a52172c668404d805e01b45f18485017a334a017c0cf06de00c42c7802f17ce0114105402f819e00c42c7804d005e059c03583fa809b033c036817d08c20134617417d8062163c022817d19a23f5c1d881ae82fb00c42c78045023e05f469381bf1fae05fc39a8d35234232520bec1f705c1033e6978be3152600c40368035019e09f466940cf9a5e01360fb804c80db00c40c483fb002208642c781d3073e01b45d78be917c2014c7eb8ead17ca06ac5e7406d83a6062401883fb0022163c06780531fae144c0368ead035d01b610c81e9214a01b475a817c83a72f8c0c48c410432004470e8d30831306241cf836f0062163c0e98be704172f847ea8fd717d2082c5f241d3873e074c017816705f6349a0e9c39f0062163c83d807d1d6a1cdc0df81df07f506fe69390b71fae34d20c4c03104322f8c69781f10b1e043c31980811cb21a9c35283ab0f821bac23b83810a9d05160228d171fae051486a40638962018a0c2c4b30a29033e2598045087646b205bcfd50b5d013e832804f00de074c0df91971d2e00ac0398df5023a383c05b85f101720ebc1da8085062a2adc20a82ad0982033c2e78185213d013608f82e0806301347db8030809b013401883fb1fae012a0bec73705e101360188fb7006200441fd817d009a) (ReplayFast.packedGroup 6 0x90c353869f19f22bac65e858b0d22370c0b281150122411c09182cf020203f41d9845f00263f0a074c4b707ce02dc1f78011008a0104138903500fa077c2d186a70d3e1a9475a8cf915d62b9c57486911b861bac39b852702ca29a404890470436048c167824101d232f41698453024a0da4778810307e21f7a081c3f3136e224429f8df90f4503a625b845b0b8a446410b8e4081bf042c7ac40cf85da364a05ec3ef0022011479f827101be033c05e8271030a0114293808517aa303c0f5830c817b011405e8597020502f60228527017a30242d181c5094e12b426588bf0886476206fc3ef0022011479f827101d2302c51480de81d3010479f827101d1040e05e8c0e81d3011425b8103096618ac2cb83f30e6e1cd43268dc301d2024409190c501be2f540a2c52703d6152a074c0450206165c25b83ef0022011408184b30c5603a431f85a31369040e6078a3301bd03a625983f30e6a370c074809280a700a479f83ef04e201140818053010a3dbc63c410382062ef40a28107021639746164145861231f209dc1f9039d04160fd84e88207011408180b7020a041c0858e5d18510416022830918d5040e0228271010a2ed206fc3e3096e10c487584ff077e448a067c085181502f62d184f909c6071428d40b784e202161f185570b4613e475f8a2b00b501ce14a8cde80ab0134626405398d2004463340359aaa04ea014c271006a00a403980531bbe2d0c02a8b87016e0c9c5aa80d7000d01566ef805480a700d40148073010a2d0c0298b871bde0c9c5aa80d716e50216597811702262d547908b87055218ac5c54073805200d4138807323c6021405b80cf017a035c6ae8cea81af114c29491d503ce1a447ab86fa817b14a45bd8f2109ca003c6288ffd017a2de2067cddf1aba32ba05bcdef03fa1d841278ac9075e0a4a042c52900e6478c6ef8593019e02dc08380df08a6013466e80d702ca07ac10d80331e46021412287de81bf14a46408c9b06521dac3718a69043640b44fc8ca90f3632b205bc0b708a6013466e816503d6035c10d8a691e461ba41b880090d8e3f446a040d787de40b44d640cf8b2614a403991e31bbe0fbc7a08107016e01344e08b79019e01644d640cf895a114c3b083af19b63b7205ec4ad008a132c6a090b90fad02de64d86330eb21dc4375829d084d01ce03991e3016e357462e8caf017a2dea05bd1e300e6164c05b8e850d5a370c32687350eb205fa05bc0b7184d01ce08b81131e42035c0398c5d16f6063467540738b26045c067804100a23a143898072819f164c6198c4b06521f0439c9005216e033a06bc1131e42045c1b490c70402004c0458f3b1d020ecc86180ff0206048c16780d7049e2b246b240d78b26033c22890b70e6e1cd43728dc323ea02448f98c32819f316c0368ce8817b114c2948e850d5a1b1437e80091ecd01ce3ac8cdc80db0104028c1eb1bb100a601a83ef00a22e240088b87005201565a18053a3c601345b9402984e200d40298051171201cc08b811300aa168c0198df501560ebc1d983b52186040c5538583042613e40d2802880c70ecc722405593c6037a028c271006a014c028805500c6317c0368cb123c601346a4406d822602f46a48633006637d480280ab076635f47708f5f08a2048c3f2806c817b044c86382010026022c74083b303d635f407f87bd08a2048c036cf331e8d015601a83ef04e20044036824f008a35b41f18055195e02f45bd82e3021a0b4408e88f2817b0fbc0088045017a35b202ac3ef002201146b68ac9019e0152036c03500a209c4029806d008a04140a280d7023a0f8c2d18717001e155c043805b045a39aa0a2c5a300820da410085d104b5041602281050b460104293816503d600cc6fa80ab1dc20ebc1d983b5024639146878f0682770f8c2ab8054820b044c863820101be003c0458abd075e09a2067c11307ce04e422d8e71207a037c5538d5880db033c0368105184e013405e8c4a820b291402a40df8226168c1b482010116097c0af83b322cd033e6aa806d8746315a02ac5a309f20f8c38b805b003608b42b78a2b0b0a0f1484b405184e200d402a805307de0144082801118ba33ac02081fd153e045c3b0896b008a2dec65783b3020e35b416882a10246033a028c05500a201b40a28a9f022e0e8c06bcd41009a32a2036c53523c601b4640804d19b901b60fe8761076a0f9c0e285a309f20a447358ec720ea037c72b405199da2a7c08b805080ab014c06b81450276045c0368054828b011467240d781ae04ee1f7810500224924675410599da37bc6c040d78a72014c02a806d022e33a429380bd19ba18cc79c8337099502f61c390c680db478c0368c9b190232b431981ef03fa3d0422885270f7a041c37c8749053902de0268c4a80db149c036804d124a312c0fe8f41008204a480e81c50b4609bc3db406d809a2de202acced1afa317c54f8f41022e12b4112810711ea32c2029cddf00a63fc47e78ffd1ade003c1b890c707fe018a029c05307de0154031801115920972031cd5d1b01015602a8ddf033e35bc1b891e307fd01566ef838f21c235f465884ad00aa438c0f5829523c6352202acddf21c232c43cf8327040a3c846a480d72172079c4ca405380a60dc402a8a6f04ba33b202acddf1bde2a7c0fe8761075e0ed402a83ff1b01)))) (q (q (q (ReplayFast.packedGroup 6 0x2dc59140f781fa006405980f681fb02145be40f7810a03da07dcb9f00a62d2a07bcb23174a091c5d040b387de004459c80a307de004459180b30b1e00641f7801101e22ea2059c3ef00222df408780b3169a014c07040b387de00445be810f0166038600c8ba08167120c08880ab0816396a02ac0551f7201541388ef7003248f40598b2d166a2c9c59b8633021a164c23540b3a47a00dc1e98deb03ca07f4043810701c212b4059859301db2dec5a580d716b903865bc8b9f052a2d22059c3f31b6a1cdc26186e518422d7405980e1090502ce1558b7880ab015405940e9a33e069a02ac0551ede120414c84ab01d22cdc1518b2881d3246c072c5cb16b9033e292822303d6059479180051e0d02ce1388055161e028c59085930166006458f40b3a16e1cd404fcdc3044643ec0e3407381ae2c4a02ac055245a01cc03784c7013212b46a88b788133164c53940738b262c5c5888633021a11ac6a88b1e80ab48b47b78b3716422dec5a591a900a635445cf4053a11a1aaa018c0291e7e00a40298055006209c4033c067083614dc3c740678f1e257c01d841b1ede0e2c28184e322f5015679f8055006209c404c80670b2601cc5d886330eb201343b88bab0dd614d45dc829d020e3972039c01900e5026602a803104e2026404f40a793ba3ca204fc09f177616a41f7801901e22efa04fc0410032027c2d48f65014e09ac5068bd91d0a03ec09786ac814f3d9450a80a717a1027e60c8e851b861cd450490b68133015404c809f03da07a45bd8f651861027e03e8eb50e6e0bc47b78c7a813314a4111879503da3dbc5bd4067871e019a02ac055006209c41c78067003201cc5dc8593216e1cdc3a5834303d62eb4253840b0e0e2efa039c5931d0a370c39a818507e5019e2c9852503e23b2471d82bf0d4e1a7c75a86310c521f043bf86910e6e28ec4f883f3216e09e4005837506e607744f587110e52087c3d28767067613cc2b84055806209c400c805500cd00661f08fcd086212dc2ab805d0032050c7d2843880cf028c0338bbb183243bc74240678146019c63a80e91b51019e85b87370e6a3ad46e1807d1d0a07a42408c3880ab028c50485950b1e028c02a81e503d2341c25384e3038a06648ec8e910339015603e869f1b863a1463d403187460154138803100ce01cc2c9923d07a600dc04381071bd608040f289c1059648a4208407384e22704604859301322fbc3198759009a07bc3b58771178a1b8c3758135066601b420584a700e50266510809900e600f427181c503f60e2474881a11a16433a04cc0c1178a27046048c0f02ca07ac22884ad0c56025c322876b0ee21b8c39686eb208e1234072829c80cf0e8c01883ef1382019c04c8c0b0b5203c46074099a26e390c91e8cf516f6035c65c40679f72028c605403180ce2704022803123dd01b62948e992382086c1678099013e006c8e640558166033c022806d176a48f47dc8055185101b6022806d00e639d460780e985fe3a12039cbd51bd648f47dc81e500e6320a067c0b3123607c402282bf18d502ce03380450166390c2d48f6501ee2ed45ea818d17dd02ce79f8c0a814716a407b4067808a00ec7b7841b1b2e379c2598595016232e2029c02900a609c40328067014602cc3c78f3f20c62f2c0268bf7017b09fc08f9173246602ea059cf3f07463032051c0671e7e3dbc60f4067816602f40338fcf205a1e7c3c790630436048c0678cc71a2607c40518b78819f12b422884e3094e0684205872303e20a3a033c045019e011425684510276354c0fd80671976042c728829714e61a7c2a1853d0b39019e0338168817b02cc05e902d0f1e418c10d828d09c633240d08d1316f502f60228f651b2902ce05980e91f9e40b4831821b01da1a9c34f86910e5a02f45348d02817b12b42288694816702cc05e805907ca3f3c3cf839702461084076869f0e5a03f47b78da681fb12b424540ed9ca201f40f48c88817b01140338d95017a033e4e08d9081670114033807520c604d46ca83d1017a36441f480b313f20b1422d801b045646ca05ec04519ee07a403e86a50dd616a407d80ec80cb09c40cf405380523cfc02980bd075203f40808bdb00ca01041388045181a28bc253840b184612cc2cb83f30e6e1cd43a58dc30e0e02440678c1a820303f40328045181a354460d84ad184618ac2cb83f30e6e19340a240fda3ce01940748041020200ec6a8841b1bce03f2080c4b30b2e0c240ea810b04a503f66d5818f199503a60228cf703ee077c6cc406580ca307c0228c0d07de16a47d9800f1f9a03c46114065a3ce0192067c123003101967b7806481970fbc078858a80cb032c68281e916120104138807d0d3e370c04881230032369c0328dac80330f8425b8fcd08623b4c00780190f5e48ba032c4b3235a163c020807d0d3e370c0488e47067a086c5838064819701147b78d94817b3cfc05e91e7019e0fbc0088045008202dc56f8ae119ea365c2d1903500fa1a7c6e18e470122086c19e80cb1b1e01960aa812b16f60da40b2821d1e2e0192065c3ef008a004405b903500fa1a943758d97096646b425b80cb096e12cc022836901d20b0465c40e986d212dc0ae406580fa1a8c34e86a70daa01940bb82b31c59033e8f380bd1e7e02dc1f7801104e203a40228041206a033c03e81df031e) (ReplayFast.packedGroup 6 0x14e1f78011098e01cc0728b4d1742014c59c40e5898e01cc1bf85b3054a065c59d8053169d01ce2d9839f07de00441b7807316fa2de45ba84ad0d2a14a482f875480e70e7c1f78011028e2d345c982b5205900a600383ef01da04ac008837f00522c8c11d80e500e500a60768271000e0e7c01480e116e900a61f7827101da004401480e1020100a607684c702e612cc01441478b660a940b941458b520512065c5a9019505160258b24825f14d458d412b81da001c1f7812b08fa2db40978b6b02c6083c003412f81da2cac0228b671aaa2dbc29280ed008a2d9c6aa8b6f1f9a00fc21883e1000e0dbc25b8c99072104ae076800706de0fbc0088b6f02562dac2948983099504ae076804516ce049613880e0820711540a340f789f2017c13340ef8b460baa076c3a5000d03960ff81c5075a3f32070c3e10aae105a060c0c1121d03567c58cce8163183422640318062472204cc0e51749024629480ec801b003435640898b52012a02ac2351ad500c66e791d4805316545394007800e00a45b28f3f0052001c0188b6501222c540448b3f02160fbc0088b2b00aa2db45b58163154643b2048c569008a0ac45b3408987de004458a900516da03dc5b54031800e00a45b28f3f00610156138804500322d9a018c00700522dbc5b28b15006202445b68055167e042c022809916ce12b40444055806201145b383e501aa016402a4091800e00a47b78b6481133f3c5b54031962a2dbc595803112362db2018c04516ce00c46a88b6a80630f442288b2b16de08e411187c31eba06645a84029800e00a4018818101120fbc0088f7c811301145f083ef0022349c04480b0807b00f4275838881130fbc0088d27200a34940b18119047d00c601480070302001c0148031011201146ef8c8f1dee349c7dc8deb0432079414a4089808a2f84694922d012100c601480070062060404483ef0022011454682711ca601146938d2502c642dc39b8e750c9a36d466884c3128102260188029000e011461f8d2900823bdc6938e7500a23342018c00700520fbc0c0804517c200c40088d2701124014058c0e1191d02260228d25245a0222018c04517c230fc6948031200a02460588c8e806301145f080411a4a063c9168c8e805300a43e68030805300c4014800701223f3c68d8451095a347c1f2805907de03bc1368d1d0a4a3b7432283fa81df377c646909d1bde086406b8cce812300a4003803101223f3c68d40918052001c01884ad17be347c0488c8d0216260c539409187ca01647cc814b069608dc0d4895e806300a400380ef1aaa30f408183ef002234741f180411a36058c22890b70e6a370c048812320fa044c27c87171e86006c21080ff078a00c2081cbdf07de004468e8d5501ee346a077c029000e347c5438271082e001c68d8c3d07f6027c17e40b1854e394202ec1111e52064c0ac8157077603bc82d80bb001e09d2014c00700521f3451c40558296066c0d18a5a8053001c79f8028806312b485b80550e6900a61f7803100ba0044044802904e200641f78011020500a61f78011005202262568089024a31146128163016104960448041031e03dc64a4089975e2f045f3899702c643ba02ec0311ede022402e82710032040e69a8c9301c3042c23f408980520176256805d1ede0f2485b8a730e6a042c6e18c251d0a325a02ecbaf1782265c6e18735216e3dbc1e4403187de00c4008805d0052354417d8d3480bb0f8c1f7801104e212b422880e10206010438b8f4309f201742ab84211d7e0154044873509f5040e62280f782c603da070c451095a0f8c1f7801104e228445d78be70082058c85b87351e8613e475f806d884201566e1872d0126122410d8d56806309c47b780310052006469a8c43123634da018c271095a114401883c907e629cc39b81071d6a01f411c8e090332061c1d783b30aae0822018c3ef17d22f9c2c991ff0b5e1f7a014c27100322f92003c02900620154070806d008a390c5c88deb0402001c0f2923d052a2d12036c04500d903f658b8b11009a2c82037d155164901b60708271033e01b2027c631009d01b658d80e1172601b45a280e104e201bc1b480fd1722040c5ab803d03f6049425689c1171d04960f885250b260b9c085812510861ffc4248e5902a218ac407835d0fd90496292859308a6329453f41038a4a164c08581f7148e396207ec06f0a523d940858b5703d2020435386911d32086c909406f81ba2dd2036c0c117262c6c5ba806d00de2e42036cb1b16ea043c5c9813503da01fc353869100da3d945ab40e181c203f4022923d168a040c7dc8b7482070fbc008804d172103f602280e117262cc472191371bd62e445ab81e514010386022838507de03840088b9101fa040c2cb8b9482070fbc00882db1721038607e81011ede01140708b30820301145c940fd808a2c6a076c2231d9d038648d8b9080ab00a479f8054816f03b45d240b383e23bf478f4073962201cc58b40678b6602ca02ac271005200c4033805481672c845bd8b4b098e14a40f682d11eae480a02ac27100aa02cc04280e11f7202dc5be40e19dee2e9205bd23d009a2d32059c27100aa02dc04280b3230e2e9205bc27100aa02dc04280e081ef1a8485b40e181ee02cc59c8ba501c227f485b87370e6a3ad48d0901b169a05a45af40b780aa)) (q (ReplayFast.packedGroup 6 0xf9c29381f11de232642a6844f08a610ac21984c309ae065c16b860919990a4631581aa851f2f7c8bf812a850f45fc5ef428386e200ba140caf5006a009213fc5a507f909a68bf8202841316848c041b7818601a2074c3cf212901de055811100ee16ac0ff803904d2082486181b701d109f61e1817e83a307440154279a18e095a13bc04d032d09d61e58ca684e700ac0ae426f8a4e47c20e5c4510106001c0e540158b42329c1da83dd09f2005438b426da02e0872135c5cb19a9097e7c5815681d3096412f834501d109a622e845f09aa4032132c02b037905e65c58b7306161d3c0bc425d898a3f8c0fa8dec8497048c06741c9849a083a0d9c277039100f6301803c815f115c0574021804206ca07cc24b01f1016e2d1805a84130444104425b9a26020a12bc04d0105094e0858080849b080c00181bc84970f34008424787ba0042121c4db124d001e00382e8804f001c0134149800e0522120c007049908fe00391a2847b001c4ae423b800e297a11ac00714b908be00389ec845b001c6d0422b800e27ba113c00714c108960038af68107001c0414221800e288a10fc007182908760038c12842f001c57d420f800e2c72106c007178d082e0038c16840b001c5254203800e2e620fec00719f907ce0038d8883cf001c6cd41df800e368a0eec0071a5d07560038d1883a7001c69841cf800e30420e3c0071b3d06fe0038b96837b001c5c141b5800e35d20d7c0071ad106b60038d728357001c6bc41a9800e31620d3c007158106960038d768347001c6ce419d800e2e6a0cdc0071b4906660038d2c832f001c6554195800e30aa0c9c007198106360038cc28313001c6424187800e32fa0c2c0071989060e0038b468303001c65a417f800e32420bec0071b1505de0038d8682e7001c5c6416f800e33c20b4c007180d059e0038d2282c7001c6c6415f800e2e720aec00716d105660038ce682af001c67d4155800e334a0a8c0071a01051e0038b58828b001c5eb412f800e33fa095c00717f904960038be28203001c51240fd800e31c207dc00718d903de0038c3681df001c52440ed800e318a075c007166503960038bb6817b001c63740a1800e31ca04cc007188101ce25b8ea680df1b8c7ec406b8a9200b41b48ab7023e050c881801b01d5001e1f7800700d301c4015405396fe00aa027d01b0d4e1a443e0869f03ee149c0b285ad208e3bc42a68221009d01161688a348053026c00790c8800f00a409591e300a604ac076800700d20dfc1f7806b07de00441bf823b147e12cc802804480d7022451f4045808a2d145ca80a1172501a60228b1b00062e42029c0290256478c014812b01da001c138806b006a01a41b7807316462c8403785250b26132c0294073a0c6000c59b85f3013101a61bf83ef00d201bc0a2406987de0dfc29a906300d217cc044807280d704ac076800700d6355487083ef00220dbc02980bd16222c3c59085270e2e00fc80e40bd8022014c8708003166e2d2c2a9818e80d700a409580ed000e0dbc138806b011a039405e8b11161e2c8c59084530446149487585932239039602980bd16222c3c5918b210446164c0de40bd80062d2c9218ba4811b02f43c74087823e09fc7cd843d017501ae138800701da04ac014806b024a0dfc1f785a900962cec5928b4f20b2065a039cb610b962ea2034c0891675014e58f8003173d007e2d4801e805304ac076800706de0fbc014805300d22dec0398f8f16f2021c5a0811716a61314778876b19162502043c42d06de04a40199133249204740f28b53098a149c77887330ed61b4438c86cb0a9a3f8c7e0846f1f7d01ce076806900e640145a04073825603b40298069085a114c003836f00522dec29387330dda44cc92481e516a61cac1cf8aa916f901a60298029025603b4003827100d201cc0468633010d032e1b780b78a4e3bc435740879bbe044c08b8033226637d40f283af07660ed48cc834d21860b3c55382df0b86032c0728087016e2d7a072d165039a1daa065cb5b016f13140e1408d9bbe045c1b78b9f16ba2cdc22880c5174a045c6ef8113006637d41d783b3076a46641a690c3154e0b7c2e180878b46084c2c1816b01ed01ce03986330b660dbc899924903ca013459e85271de21314357407387de27dc01292491bea02dc1d783b501dd01a60298069022604e42de89210026021c55384b71a5501a6029802901da001c1388069073e01cc0268b4d1aaa2d12039c39f0c660dbc89981e522ca03843b58ca5168901a65a5810d023a0b4425b8e9f05ba23ca029c029025603b4003827100ce014c0348073163e12b42288b2106de01148ff8b1b006a2c8a039c003173e12b4228808d174d01a61f7806900df01140974069800614d401240678aa22c5a029c00701da04ac014827100a6019c07e8003235203ec59b406781da00a407e800701da04ac014827100a6000c033819f1749019e07680070256000c0334053873e0fbc029800301c22c6a029c0e1004900a66ae83ef025603b4003837f00a60514029812b01960fbc00380ed0052014c0088069174212b4228808d175101a61f7839f00d20dbc70e86e7166901a6008836f20c601a45ba86e71725014e8028029800e0fbc07680110052014c58b8b2316222c7c086813100dd014e263807300a62de45a090591659) (ReplayFast.packedGroup 6 0x4f401c81611992000c64b416180b6003406d810501ea04f401c816b0976058403d810f02ea000c80d8cd882eb2dec8b98d3a82d7016c00680db020a03d409e80390be6058403d810f0aa208620b0c11102c100e62288d81196205ac67680390be6379c6a4840b021e1ae20b5c1112036058634f8dc313e63ba209ecefb001a04f48bf8d28827b016c06d800d074245fc68f412d8776408207ac00d01e9041602d800d0082063c07ad17f1a6d036e02d800d0082036c0c78a790345036e91680d194f2063202dc00d033a2e8425d845116de45cc02d80f51751027e04f869e816f0f2c1fa40b58b223b3a058c1d3015b16a4025819a8153000c0e9408582fa068c10b8018802b00540d2407f9a722de2036c08f0471016e0068b7c80ab45fc5b2404f81921de201dc22d032607f422982d11d0e4752010c1b103e5006e08683c0801b005400684bb04e9003600a801b002200340f3805b002200340c9801503a2080c0208f3f031e0872006c015001a006e20d84b701b600ec54a80b117e61114219841b00762a5425b80db015a0f9c55791e5089a0ecc26f850f09ae193c207400d801a01e402d80150042001c02780550292020c09d84ab083600ec8f2801b01620a2a02ac021001a020c02d8233010607e403c832f0395013e8f380148043003402d801503ae013c0f880550292042c00dc01b08361c5c0e380210c5611142558f5880ab013c09482d50019013e00a848105ce003402d823b046a06240a491e9009d00360068f3f0029003609280150422003425b83e70b460cc401d841b155e47945f983b3089a05d402a406183d602da006c015042202140e8805b08363cfc253820d039e083c0b49081028a265c1b8800c80b748b400a40358a4e3f9a016c5272025008e35a8292802b008c6aa808f005a0054011402d80b6075402d81ad005a01e4011805b002201840208271006a063c0cb406180d6099202dc0231aaa008c02d808f002b12ec13f801480bb2dac82c8b3e80b7004402d81dd00b60664016806d00b6008c02e8041031e05fa02ec05d024607c4096405b805a01b4020806100220dbc01183e3000609c411281e70b4613e4140805b032608a4515406d8022008c016807904e601ae76d81c88047008c2d0802300d6168c0ea406b8046168401185a3020900ae061802a804b01345a1402385220094104802280ab1834282914a8047009425d8ca70766008c08880a900d5008e01280c3004604f401680552352347403d869f034e349a02ac025004604f4016808f03e201b4164807f0d3e370c0b5805480db07c425d80c300fa1a7c0d981f100fa1a7c3928dc30c7e329c1da83dd00f201241d08dcb098e086c2c38589042a0b8c27783930842112c22285050e2a256c05a82f880d712ec65383b507660f7403686ff00d64662011c271004a12ec172813d005a008c0b080d11a3a092403e869f1b8605ac65491a11ad505ae047907d1fc1034603c856b18a6006c211811f00fa1a7c6e1816b1a2d008e01280c3027a00b40b08023099e1a7c6e180d1034f370c1d08fe1169604a45cf40d1972232e44cb8d8e804700b4012813d02c212ec65383b501860f740478023034e034434f81b3991e468469240d1a0e603420d3c02d0092034434f86a31b861c941d0871d1b96086c2c384ef07261084222840b1fc62d42068d01b18fe063c66a40238976329c1da83b7023e0f7401c82852132314c205802301a23b24351871d0706130c0dc837c82d73f846e581230436056c32082d882c312ec65383b507660f740558f3b00da475c035c06b0dee084a09ed17f004b00940ea8025020b00ac0b84025805a01e4038824d008200940da81af0a4e3b24353869f0f821e6c0d381ac804b000c012402d937e00b2036c111218501ae17282af0c1a451c225402d805a01ac03681d5227a00ac065c0e102e101b6092806b805a12dc1f3827100d604748998df51d3e3e6c0b083b51cde04f472b8251036501ae0169005002204ac10e820d00da0514262806b052e020a035c101002204ac138802d00d60724070829c80db00b4802820d0202004410e84b704ae017e138811f06d2108c082815b02860702016c02d00be0754036801103ba0dbc015815d0332010413e40c78e9234ca036d13d023a00cc01580110156445c2f8840b082a031c04180cb03ce080c112845100823a240ef84af0c5e11c43a480251e860f8c27c806c8197031c1b78083222e102c0cc85270c6611442669006818f445c20580110be607740aa8fe30e320dbc2938f030331017e092802d802200b40da812b035a492401991331bea056486381e50766020c0d586330a4e05942288277095e445c8cc840b059e11c42b681e0805b0044047802d249200cc08e9133218e0794041863f00be031c0f3819303be04a408682d10c5e255416e8960818f18cc0a48289098a032a02fc033218e04746fa83b3249209c42849199069a430c14f829b05be43342e1816b04ce00d402f402d86de0044063802d039201041068011043a0f0c0e7402d839e083422a8011005a1dcc0b4826d00921ab47c640c78202004406381c904e200d414ec3a102d10a6613b8082852f18cc14ac2d103850a260268188817f107405f863f05110a4e1b78f128523372400841a787ae069c1388d55035e0a441b885a3096e))) (q (q (ReplayFast.packedGroup 6 0x8e0248023044600e4000821d024a009c0388e47041d009e02485250072000400a81cf0d661dfc10582230169008e01c8001024a07140ff85a904b100160008039041a00e40008015039e114402482230a5205940118083022a00140f281eb024a0874105802701221de43bd86e50eae078c02e82cf0246446a013c1010442163c7ad804a800b14a41118f23000a009a01fc039007e0104029820e804f14a411187208047012415586910d6600041118039002a073c22890fb01890006026836f004e008c00080491aba478c00a8083019a079a026c0231aba3cfc0da4027804600046ae924903f9008e00080b1007618cc026802700460124292913303ca01442288f0300361dac04b815080a33a6c0ab404d804e008c00080491e7e478c0ac80830076031422881ac804f4924000402380020dbc79f8023153e045c14c402386de01240008f3f00760e9c04781590046080409090c70116004c1d98027032e08f40674027849603fa011c0491e7e0dbc0ac83a7010637d41d982770496402200dc36f1d46027a000c049011e090402681dd002a42740cc8083004605fc013810d003600041af4023809214a40478241004501360248529011e09040268023a00a09cc9168199008207540118092809b01240bf804d010609cc01d80410332014413e815506de081c0ea407780463c62024c00d009201dc1164049801a01240d18451016e04bc04a818d0072087c293816503d6021405d86cf040206941b784c51e4600d410d858f20a102ee293800d016e04bc04a818d0072087c0418633247a069488b840b04b902de042800d012a063401c8117043d02560068039043e00cc04a822d04f2021204ac00d00ef00e46ae821e8093003401c8095043d011e04b820a802b00ec0238039002a401410640158072011c01d8015016e083c7eb8169009201da05bc047007600540208077801a00e410f836f044614a47fa8f368077011c01d801500560984065403b812a011c00a84b7001a01dc01d92491aba478c0c4819324523a6a01dc047007602c68f18082807712dc01d90ca813f07d48a6403b821a0b9c00684b700ee025400a8261008e0dac04f840b249204748998d5d1d3e02ec85681231fba11a401d84c50511027e0868453013e06ec51f862f027e11da04fc36306d6027a054d249028d027e1f0855722d90256023800d012a074a03bc139022616f403b834f1a5502568028d5d23c6063412b822c808f119c00a8039008e45fc04a83a117c1025600a826101c1017e01c800d17d1011e8bf803901862c5200ac0151a9e005479f8039008e479c0a240479e7e00e4110801902d2003410f84bf1e7e00e47b7821c802b011c25b801500723a7c0954015808e017c13884b71cde048c0a18139032e00540d784311f4a45b200ac45300b6005203bc11320a60d0202fc039008e37d40954047807243a4143403980ee06dc01c9183036e025404f81830456011c01c80dd02ba020c08f8369096e056c02f81230aee051a052c41b09a5025604a80a5036e00e48028227096e011c1118f8b233a06240f6805f0105025604a8046814b011c04f809502fd027e0db9005007101de03b809f03ba02940548a79049d02a6052809f036e00e405b8d1c814b098404f81b716da027c0db803901c20e84693409f808e027c48d81b704d1027e03b917f008e06dc01c9005012a064a03bc91b008f00340db803900ee0f6c0238a79096a2e245b78d6700062e92023c04700ee45fc53c8d1e808f027c0db803900ee12d419581b7007201dc87584b50862112c2829123081603842868b052442011c53d409f80ee45fc1d08d28810b00340e9407780ee005400681b7033a085c01c83a101c205f203bc1b70072003423d8085200a0344229810b1ede0a0c116406781ba020a02dc223058606c202ac1f103b900e601c891b00ce29e403b80550072027c69a805b1a39027e8bf806680ef019c53c803900ee027c05280a90162043c5bc85f304d502c603384bb013e01548808123025a3ca2054c07700aa016c01c409f813e015401c80a500b6324a052d17900cd01de04f8067007201dc646903b1c3a326a03bc05500723e2402a803921fa01dc2f9806700aa00e481d80d480ef46f41388aad03da019c01c8569011e01dc10c40678152019c02a8039014a3e2c0c440a5a0b20292054c0a500ce015401c80790152106c87e9099000d02a682c805b032d02960338187013f015401c80959f0e3942033c0550072019c04a816d04bd02560338095010617cc0ab409580aa029401c40678072019c041810f013e01ea033c03900aa17cc9168f8b00b6056202ec4511df1015602a81bf0072017409481830b963874054814680bb246c1018529044602542bb86b5028e3d9414981bc80ab01545b5805500ba45e45cf405581620dbc02a80390976019c5b391730dce2dd2033c4bb00ba02c41b7803900f23bec5b691730dce019a058c039123629e45c3917916c9017648d803880ab01548bf8b6d007245fc1b8852516d6114437e901480ab02c43568eb5024e01548bf807b00fa041c0f284bb0b4e407c1dd8f7503b6130c1c1840b0176038c8cc805c80ab29e402a40b19fa600e202dc52900463a1201cc0db001a00e40d280b100b502a62f9808280b702a4116403981b6016c006810501ea) (ReplayFast.packedGroup 6 0x10c47b1844f078a34ac8628339015e3bcc13883e900ea0fec0e98167007a05540b881d500da07746b0876b1fca025c01b81f7024901b619c8ef304e202bc0a084b7218a3d8c22c84a3086205c405281d4807b116401e817103a9007613884b70126193c0a090c500da3ff4057801c81270504862806d1ffa3d8c22c8457003901b67f8806d00220262036c06d076612e42d08a4280db12dc07c8ff1013205043c69180803b007400784df17e63b94243405f8d76071a02ec1c7079a36f402f4025804a01745c481bd00da278c4f0809f013900965b981bd01260f345c3802500ba2e2403681351dc62d92049c06d037a024c6eb409f86ce463a049c05d171216840de405d96ca01b402e89e11381017603681bd07be385c0de84bb037a0f345c38b8508a20f3c58c852501262e046b0874901921d545c5817900ba34cc1b4914e812701b43cf906302462d0c26380b2802745fc4df83fb0c56024c03940018026000435d401380260004050820a813311f40ea401381320ebc054801300020f940b140138132004c00084ab075e027c1f580a98076008c0018aaf0109027e1b8838f075e0fb404f81c703361b9c04184c904c5027e23e8aaf03a9026600083fb048e004c00084ab0132066c0d5836f1aba071c10586e722e6162a04cc09907ca091c00980011aba066c0e3816304160dc437380a30b1502660008038802700041f483db007100062558099013e0fa41ed83e107ce01bc024800b007e000401d80130a4a18ac2c880971cb21dac2318d6080270f9c1f483db00de002c0f8803e80030f6c1f483e10152008c1f483db07ce01bc005803f07c2012402690c5077a0ebc8948f6509b616a405184190712481404180011e9a004c2ba827b0c36457403f40a98056010402483a10109027e257809f015206b405081cf016a012c2d48198816b018c92281e681530ebc557409f895e02a204cc09f095e0264054c3df22fe019a04cc4af013e026403181a3026a0f940c3814902ee02840e79253036102861d78df4813f12ac1f483db07ce1264037800b027200fc03f809f0c4e3944005803f0216114c35286eb08ee102c222409f87d20f6c1f3806f001600fc09c807f0216127404f814f11fa198c47f409f893a027c331867d1261027e4978671129502661f583dd00c50246168809080ef01dc8748095802201ba03bd2390017002c6ae803a801743a40058051249243a4011400ba1d2008c019800b218e020a005c52521d23cfc0428633013e1dbc36981f50016102c3b584c502ca3bfc0bd8e9300fd00fe01f917f00ed024e2c8826e8123149c3ac8453083d002600483a701e500060008f24811f000424a408b80020812044c0011889021e0008b2a810b00040d4407f8002065203bc001175d01ce0008c4680df000407e406d80022cba035c0011879019e0008c4280c7000407d405f800231da02dc001187d014e0008c5680a3000407b404d800203ba024c00101d9010600080ea807f0004072403b800202f201cc001014100ae00080710131008e00080988037000431982950386065416780631be50056000801501d6006c0de847d0392000400a820301d6006c0de847d0046131405440238002080c07581bd08fa07240199249218e377c0a38083052e060a00ac00101d608bc0118015037d008e00d815d02be11ec044401f8dce020a00dc01b000206fc0ae8f3f041e034c22880eb045e48b40c1801f02e64384845878f033a021c033401f9ede0a0c101401b800208bc075801593820572006c3df028227e402b82371f8e01ca005c4c51bda3f8a002c5250c66006a000c01f0002001400a803b16d600ac01f8b6c800300ac01c800122fe00541fd862b2242163c074803b001a00fc69b8d250446002c2298c9317ea00dc1d08d1a80170dc46b0802d00161d240f28022807f00048bf800d0a4e00541fd862b097644842c780e90076114401f8d2906e21e6c016874903ca07bc011403f87f612bc228862b0c8a00fc0264039802a0004074803b001a45fc8908d3b1a6a349c2c783fb08a20dc4026402ba4720002011c3cf0116041c090807e802b0004061800500722c54015803917be0104011803900be149400a8be505261ad4741402b8056008e00084bb004600e488f8be6805700ac01c800d000245fc5f4402b802a00044868039000a2f84002802b08a200041b885cd0dda00e489890d7179d00fe4648e3d118900ae000803922fe2f92011c00d000a00e4015802317c900ae00084bb000a00ac024847b007e00e40478b1507f619142579021077603645e08223029a08e432d89a8809300141fd84af08a200140008039043212ec3178a7917be012423884750816041c1638d3e809304c401fc00500722fa2011d1830001007e0618000800b45fc000c0010072012400a81cf000a04a4228801f00b605a200fc0390002049402480390002007c00a81cf000a04a401186b10eae01741054023932e3e3401f806a803f00e40008015039e001402482230a523dbc03b812a800b000401c8015039e012400281450046086c00f821d00a204ac253840b04161c1c8f6802680a30124292821b0072000400a81cf08a20dbc37d877f0416009e29280b4801718cc0f78759005a1dac005806e803f0054047801f004d0136294860b0121009e011800d00d9)) (q (ReplayFast.packedGroup 6 0xf600181d48077000c0e9403980062a6201bc003150d00d60018d1a8067000c68f403180060662016c003191900ae001817e804f000c69440258006345a011c00302cd00860018154803f026c000401d9b6e000200dc135000100660018be0802f000c092401387ca0002007c3df0001002e02c8000800b0fec001d17f00020194000800304e202340008083001e000c816821b001a001403c800b000e0014005852903da344c04081870d4e1b9c3488f34801f0004001902d04360014005818d04b6000400182710119000e000800d0026005c001828d1ede012c0a84003802e004c001800f000a002c0c9822d03fa11540e29157010608fc2948109008a008200bc0130006003c002800b0b1e16a40c9822d03e607f40ef8455038a14a40108c4f0ef23b3c10d853b010608fc08480448027003c001801306e2005c00c80050016007400d8192803b00140f4800f0006004c1b880170032115400e80051f96008200ec0050037028c00f40199ede08b200bc003001a005c056822c802f000c006800b002e064c2d4804b0309005e03880150026010c1b88003001e001422a80170062020a00bc00503d2059400b80210d521bb4349808101ce470200bc0050b52054c9084013800600340f985a91ede012c0b14003800a004c1b8817d000605bc0fb800b0302042c04086a70f82025c0b14003800a000c8f381ae80270014001800f0016004c00b819723ce062200bc4650009004e002800f001607dc009818102fa14941fc4013800a07dc007800b002e063422a819b021612bc0094017800a07dc001800b0a4a006400b819680331494005801923ca130c0c2879b0ed6151a00cc005002f076434f8252801f003c002800d03ce02d40d681a300be005c8f38156802f00140f8800d0016061c018808306d2098c255810b08a6004e3158868801f00342d48f6f00960172002d17f002e006c0078005003202c2002c01b002e00142c7800b003a004c0c4401d802e001400e81eb004600342c7800b029200940cb836f098a00d2012c58f002702c40868012804700042c7800b1e3a37ac7dc810703ca0914041902d0122060200ec017001a00142c7800b00e200541b881eb0742009c7dc80250106008c31981490039009e2c7800b035a065c22a802d0355009678e8fb9020e004c04140239b6a065a00bc00d039e005c00080050416003c011800d039e087410f8525003605142c7902d04360de453440238b46001200dd249001a073c00b8001001e0014924801b0106002c106821d001a073c16881ef0a4e1e7c81682dd0436091441f8102803700040029249020209c40fd8023003605a43c787750341008e12a80008037003c924821f043a002c106800d039e11540e2853b0436082c0278026802707bc048400580264924000800f00260034138800b0066431c04180190036061c0c48451033e06340028f3f032d007626180608037003c009913303ca00cc863808300320004319810d1bea0ebc168811b0e161d2418184a506b212ac8654019800209c4005819303fa067c06b822c8027004c00681cf002f05a4005820d002e003c10e8527003205143cd8001001e08740f582710ed6067c023821e8033120412b401780e200541d0812a80270004870879f001e00340e7821f043a082c34d87c8801f357410585a9001a03c2005c0c1000300044df800a8003002c0618000801700e4011800b001e3c7400d400f823a002e005807f001a018c257802b0002004401d862b0039002e0068063095e11440158001002200ec0058113022a00fc09d80828017002c916808480170034031802b0002004401d800b0e3e1bac383840b222e00fc00180228017002c028802b0002006400884d1009a022c05f80a7026604dc1d082cd0091002e00c802b0002004401d8fe30742102c02480ab0e2e003c05c4001804a002c01f80010026005c01b917f010a01ec087810b0106046403f4037807e004c00b86a70f8245fc8ee8038802f008c53c806a8027000c0098022800300dc0008f6f010a000401b80170b52008a00bc00106fe00dc01e847b009600e2000c037215200dc8bc8015004a002c01f8037007a114400085a700823dd426e808f07b2114403e869f0d52073400b404187b2079403e86a900820e8402d404188a2005e0d88052800300042d3803f09b6090c20590a9002e3dd431381e5046211c2000c4ab0002408201ec037001a018c8bc8066806f02248bf803a80170094874800a804b01cc8bf806e802b015c00a8041004a00dc014c3df00da272409a81110052027201bc04113b50096020803d16da005453c8037098e00342d9802506de00ba036c3df0296062c09a90b280af01040434037806e2c54020d17f002900f600a917f010e40dc0ae4037a1d2005200cc02b008100360069183003100360068019006e43a401f4037806e003400c8013011100de8bf8018803b114c06f803e80330034011800d0032401403f4019806e114c006801d007e042c02680191ede0124141803a806f003400e803f010a000c01d80950a5200dc85f807e806f003403480410a6a0e84024401d801a007479f801b810a01dc01d924923c6014404184c500350076011800d867200dc00e800c806f00740a083e9006e0ce402b8ea913f100b6315802c806f00740a084b70946) (q (ReplayFast.packedGroup 4 0xbc01f4005800648e4003800306de12ec008800f008e010c08589bf004e00147de80c68023006c925400f8742001a004d2390005001e0038a790005001e006803d09760024005804f03220ff4003857b00650026007828f007a00dc000802d021600d4228802506e200240178044801f43a401e4009a47200f2003c00d006a00f402d802d003a086c007801f0246114425d909501d206441fe83cd051e13bc2c78045021644d429280090d9215ca001c0030046014400380590842014c002800d0062114401d84ef0016004c25786450efa086c0264007800e00f402b858f001a012c00240079ede0144020803b0b220012001c0110006001c7b2803c800f000c0148007007a3cfc00b40078006015400380208053479c0d540218006479c014400780f200343158031007a1144257922d0902001c434401180d20e8400a400380060dc4010803d00ae357400b800d006200441a9803a8053015c0da40039e7e005c0018f6f0081000e010800d20361a943758005006248b431584af136e00aa000c001000600a202ec0031472000202ac00300a9016e0c5800080b3422c00040578002000c23e405392be0002028c7cd0001013e8168000809b379400040498006324a023c003191d01160018d1c8087000c69340418006077201fc0031a69) (ReplayFast.packedGroup 1 0x81b700290006000800b0e2e0172000c00321d2000400383a100310006003800306de0034002803900020124229810b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30541 : (runProg 6 (evenMask 217) (s30541,get4 s30541 0) p30541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h10 h21 h24 h36 h38 h39 h46 h52 h72 h74 h80 h85 h108 h116 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u108 (R u80 (R u74 Z604 74) 80) 108)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30541 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4132,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1135,(R Z6026 u128 128),Z1135,Z1135⟩,⟨(R u57 Z2067 57),Z6998,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z4492,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u74 Z1347 74),(R Z6450 u24 24),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2389,Z7310,Z2389,Z2389⟩,Z3282⟩,⟨⟨Z668,(R (R Z4770 u8 8) u72 72),Z668,Z668⟩,⟨Z1520,(R Z6628 u128 128),Z1520,Z1520⟩,⟨Z2646,(R Z7545 u128 128),Z2646,Z2646⟩,Z3579⟩,⟨⟨Z913,Z5423,Z913,Z913⟩,⟨(R u36 Z1726 36),Z6839,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2851,Z7766,Z2851,Z2851⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4256,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1162 21),Z6068,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2170,(R Z7035 u128 128),Z2170,Z2170⟩,(R u121 Z3149 121)⟩,⟨⟨Z352,Z4592,Z352,Z352⟩,⟨(R u91 Z1383 91),(R Z6486 u24 24),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2430,Z7348,Z2430,Z2430⟩,Z3373⟩,⟨⟨(R u80 Z711 80),(R (R Z4836 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1543,Z6728,Z1543,Z1543⟩,⟨(R u116 (R Z2699 u100 100) 116),(R (R Z7651 u24 24) u128 128),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3639⟩,⟨⟨(R u91 Z971 91),Z5500,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u36 Z1822 36),Z6876,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u116 Z2891 116),Z7815,(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4324,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1228,Z6126,Z1228,Z1228⟩,⟨(R u108 Z2255 108),(R Z7110 u24 24),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R (R u74 Z511 74) u76 76),Z4660,(R (R u74 Z511 74) u76 76),(R (R u74 Z511 74) u76 76)⟩,⟨(R u27 Z1404 27),Z6540,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2537,Z7374,Z2537,Z2537⟩,Z3439⟩,⟨⟨(R u80 Z759 80),(R (R Z4893 u8 8) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u27 Z1572 27),Z6768,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2766,Z7688,Z2766,Z2766⟩,Z3716⟩,⟨⟨Z1026,Z5946,Z1026,Z1026⟩,⟨(R u101 Z1898 101),(R Z6920 u24 24),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2935 121),(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4396,Z141,Z141⟩,⟨Z1254,Z6264,Z1254,Z1254⟩,⟨(R u46 Z2332 46),(R Z7136 u128 128),(R u46 Z2332 46),(R u46 Z2332 46)⟩,Z3266⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4716,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1496,Z6591,Z1496,Z1496⟩,⟨(R u116 Z2582 116),Z7514,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3515⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5136,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u80 Z1635 80),(R Z6805 u128 128),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2802,Z7725,Z2802,Z2802⟩,Z3776⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5990,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1995 101),(R Z6973 u24 24),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2973 121),(R (R Z4036 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4164,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1139,Z6040,Z1139,Z1139⟩,⟨Z2112,Z7004,Z2112,Z2112⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R Z296 u72 72),Z4508,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u74 Z1353 74),(R Z6457 u24 24),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2403 u39 39),Z7318,(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3288⟩,⟨⟨Z679,(R (R Z4801 u8 8) u72 72),Z679,Z679⟩,⟨Z1527,Z6704,Z1527,Z1527⟩,⟨(R u116 Z2678 116),(R Z7633 u24 24),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3596⟩,⟨⟨Z927,Z5430,Z927,Z927⟩,⟨(R Z1761 u100 100),Z6846,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2856,Z7773,Z2856,Z2856⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4280,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1181,Z6092,Z1181,Z1181⟩,⟨(R Z2195 u44 44),Z7059,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u46 Z3166 46)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4612,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1388 91),(R (R Z6492 u24 24) u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2434,Z7353,Z2434,Z2434⟩,Z3380⟩,⟨⟨Z739,(R (R Z4852 u8 8) u72 72),Z739,Z739⟩,⟨Z1547,Z6734,Z1547,Z1547⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7658 u24 24),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3661⟩,⟨⟨(R u91 Z980 91),Z5571,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1883 37),(R Z6883 u128 128),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u116 Z2898 116),(R Z7847 u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩,Z3891⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4343,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1234,Z6138,Z1234,Z1234⟩,⟨(R u108 (R (R Z2273 u76 76) u100 100) 108),(R (R Z7117 u24 24) u128 128),(R u108 (R (R Z2273 u76 76) u100 100) 108),(R u108 (R (R Z2273 u76 76) u100 100) 108)⟩,Z3221⟩,⟨⟨(R u27 Z522 27),Z4671,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1425 91),Z6560,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2563 u52 52),Z7395,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3447⟩,⟨⟨Z765,(R (R Z4902 u8 8) u72 72),Z765,Z765⟩,⟨(R u91 Z1586 91),Z6774,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2776 u38 38),Z7695,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3742⟩,⟨⟨(R u116 Z1030 116),Z5958,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1904 101),Z6927,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2942 121),(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4416,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6357,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u46 Z2341 46),Z7143,(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3270⟩,⟨⟨Z628,Z4728,Z628,Z628⟩,⟨Z1501,(R Z6599 u128 128),Z1501,Z1501⟩,⟨Z2586,Z7526,Z2586,Z2586⟩,Z3522⟩,⟨⟨(R u65 Z866 65),Z5172,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u80 Z1646 80),(R Z6821 u24 24),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2806,Z7733,Z2806,Z2806⟩,Z3792⟩,⟨⟨(R u21 Z1101 21),Z5996,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1999 101),(R Z6980 u24 24),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2977 121),(R (R Z4046 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4196,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1143 u85 85),(R Z6056 u24 24),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2141 u10 10) u44 44),Z7011,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4527,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u27 Z1368 27),(R Z6462 u24 24),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2414,(R Z7335 u24 24),Z2414,Z2414⟩,Z3326⟩,⟨⟨(R u80 (R u74 Z698 74) 80),(R (R Z4808 u8 8) u72 72),(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨Z1533,Z6715,Z1533,Z1533⟩,⟨(R u116 Z2686 116),(R Z7640 u24 24),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3613⟩,⟨⟨Z933,Z5441,Z933,Z933⟩,⟨(R u36 Z1773 36),Z6853,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2861,Z7789,Z2861,Z2861⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4296,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1193,(R Z6098 u128 128),Z1193,Z1193⟩,⟨(R u108 Z2201 108),Z7084,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u46 Z3175 46)⟩,⟨⟨(R u65 Z447 65),Z4628,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1395 27),Z6501,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2443,Z7360,Z2443,Z2443⟩,Z3386⟩,⟨⟨(R Z749 u16 16),(R (R Z4858 u8 8) u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1552,Z6739,Z1552,Z1552⟩,⟨(R u101 Z2732 101),(R Z7665 u24 24),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3668⟩,⟨⟨(R (R Z1011 u24 24) u52 52),Z5829,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 Z1890 101),Z6890,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2918 57),(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4356,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1242,(R Z6245 u24 24),Z1242,Z1242⟩,⟨(R u46 (R u37 Z2278 37) 46),Z7123,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3252⟩,⟨⟨(R u91 Z554 91),Z4684,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u21 Z1455 21),Z6564,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u116 Z2571 116),(R Z7503 u24 24),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3488⟩,⟨⟨(R u80 Z807 80),(R Z4962 u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u91 Z1596 91),(R Z6794 u24 24),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2784,Z7702,Z2784,Z2784⟩,Z3749⟩,⟨⟨(R u116 Z1034 116),Z5973,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1937 101),Z6948,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2946,(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z4448,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6368,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z7150,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3274⟩,⟨⟨(R Z639 u5 5),(R (R Z4755 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1506,Z6611,Z1506,Z1506⟩,⟨(R Z2616 u52 52),Z7531,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3564⟩,⟨⟨Z896,Z5210,Z896,Z896⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6828 u24 24) u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2827 u39 39),(R Z7740 u128 128),(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3814⟩,⟨⟨(R u21 Z1105 21),Z6009,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u36 Z2028 36),Z6984,(R u36 Z2028 36),(R u36 Z2028 36)⟩,(R u121 Z2982 121),(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4232,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1147,Z6062,Z1147,Z1147⟩,⟨(R u108 Z2157 108),Z7028,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z347 u72 72),Z4540,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u91 Z1379 91),(R Z6476 u24 24),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2426,(R (R Z7342 u24 24) u128 128),Z2426,Z2426⟩,Z3341⟩,⟨⟨(R u74 Z703 74),(R (R Z4819 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1539,Z6721,Z1539,Z1539⟩,⟨(R u116 Z2695 116),(R Z7644 u24 24),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3632⟩,⟨⟨(R u27 Z941 27),Z5460,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1814 u100 100),Z6860,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7796 u128 128),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3864⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4312,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1197 u85 85),Z6113,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2214,Z7092,Z2214,Z2214⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R (R u74 Z507 74) u76 76),Z4648,(R (R u74 Z507 74) u76 76),(R (R u74 Z507 74) u76 76)⟩,⟨(R u27 Z1400 27),Z6526,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u80 Z2470 80),Z7367,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3432⟩,⟨⟨(R u80 Z754 80),(R (R Z4885 u8 8) u72 72),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u27 Z1565 27),Z6746,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2753,(R (R Z7681 u24 24) u128 128),Z2753,Z2753⟩,Z3694⟩,⟨⟨(R u116 Z1019 116),Z5890,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1894 101),Z6896,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2931 121),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4368,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1250 u72 72),Z6255,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z2316 101),Z7129,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z560 u76 76),Z4700,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1483,Z6571,Z1483,Z1483⟩,⟨(R u116 Z2578 116),(R Z7510 u24 24),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3508⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5090,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1606,Z6798,Z1606,Z1606⟩,⟨Z2797,Z7709,Z2797,Z2797⟩,Z3756⟩,⟨⟨(R u21 Z1046 21),(R Z5982 u24 24),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1985 101),Z6954,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 Z2951 57),(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z4468,Z247,Z247⟩,⟨(R Z1330 u10 10),Z6393,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7170,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3278⟩,⟨⟨Z645,(R (R Z4764 u8 8) u72 72),Z645,Z645⟩,⟨Z1513,Z6621,Z1513,Z1513⟩,⟨(R u116 Z2626 116),(R Z7538 u128 128),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3574⟩,⟨⟨(R Z906 u2 2),Z5366,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6834,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2837,(R Z7747 u128 128),Z2837,Z2837⟩,Z3820⟩,⟨⟨Z1115,Z6021,Z1115,Z1115⟩,⟨(R (R Z2060 u72 72) u100 100),(R Z6991 u128 128),(R (R Z2060 u72 72) u100 100),(R (R Z2060 u72 72) u100 100)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4108 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4136,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1136,(R Z6028 u128 128),Z1136,Z1136⟩,⟨(R u121 Z2093 121),Z6999,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z292,Z4496,Z292,Z292⟩,⟨Z1348,(R Z6452 u24 24),Z1348,Z1348⟩,⟨Z2392,Z7311,Z2392,Z2392⟩,Z3283⟩,⟨⟨Z669,(R (R Z4787 u8 8) u72 72),Z669,Z669⟩,⟨Z1524,Z6701,Z1524,Z1524⟩,⟨(R u116 Z2674 116),Z7559,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3589⟩,⟨⟨Z920,Z5425,Z920,Z920⟩,⟨(R (R Z1737 u2 2) u38 38),Z6840,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨Z2853,(R Z7767 u128 128),Z2853,Z2853⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4260,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1164 21),Z6070,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2181,(R Z7036 u128 128),Z2181,Z2181⟩,(R u121 Z3150 121)⟩,⟨⟨Z406,Z4596,Z406,Z406⟩,⟨(R u91 Z1384 91),(R (R Z6489 u24 24) u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2431,Z7350,Z2431,Z2431⟩,Z3375⟩,⟨⟨Z724,(R (R Z4838 u8 8) u72 72),Z724,Z724⟩,⟨Z1544,Z6729,Z1544,Z1544⟩,⟨Z2700,(R Z7652 u24 24),Z2700,Z2700⟩,Z3641⟩,⟨⟨(R u91 Z973 91),Z5519,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u36 Z1825 36),(R Z6877 u128 128),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u116 Z2892 116),(R Z7816 u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4327,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1229,Z6130,Z1229,Z1229⟩,⟨(R u108 Z2261 108),(R Z7113 u24 24),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3211⟩,⟨⟨Z512,Z4664,Z512,Z512⟩,⟨(R u91 Z1421 91),Z6550,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2541,Z7375,Z2541,Z2541⟩,Z3441⟩,⟨⟨(R u80 Z760 80),(R (R Z4898 u8 8) u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1580 91),Z6769,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2768,Z7689,Z2768,Z2768⟩,Z3719⟩,⟨⟨Z1027,Z5954,Z1027,Z1027⟩,⟨(R u101 Z1899 101),Z6922,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2939 121),(R (R Z3995 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4400,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6285,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 Z2333 46),Z7137,(R u46 Z2333 46),(R u46 Z2333 46)⟩,Z3267⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u44 44),Z4719,(R (R (R Z591 u10 10) u16 16) u44 44),(R (R (R Z591 u10 10) u16 16) u44 44)⟩,⟨(R Z1498 u85 85),Z6593,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u116 Z2583 116),(R Z7521 u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3517⟩,⟨⟨Z830,Z5141,Z830,Z830⟩,⟨(R u80 Z1640 80),(R Z6818 u24 24),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2803,(R Z7726 u128 128),Z2803,Z2803⟩,Z3780⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z5992,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1996 101),(R Z6974 u24 24),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2974 121),(R (R Z4040 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4184,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1140,Z6046,Z1140,Z1140⟩,⟨Z2117,Z7006,Z2117,Z2117⟩,(R u116 Z3093 116)⟩,⟨⟨(R Z297 u72 72),Z4512,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1355,(R Z6458 u24 24),Z1355,Z1355⟩,⟨(R Z2404 u39 39),(R Z7332 u24 24),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3317⟩,⟨⟨(R u46 Z680 46),(R (R Z4802 u8 8) u72 72),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1528,(R Z6709 u128 128),Z1528,Z1528⟩,⟨(R u116 Z2680 116),(R Z7634 u24 24),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3598⟩,⟨⟨Z930,Z5431,Z930,Z930⟩,⟨(R Z1762 u100 100),(R Z6847 u128 128),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2857,Z7774,Z2857,Z2857⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4284,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,Z6093,Z1182,Z1182⟩,⟨(R u108 Z2197 108),Z7060,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u46 Z3172 46)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4616,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1389 91),Z6494,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2435,Z7354,Z2435,Z2435⟩,Z3382⟩,⟨⟨Z742,(R (R Z4855 u8 8) u72 72),Z742,Z742⟩,⟨Z1548,(R Z6736 u24 24),Z1548,Z1548⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7659 u24 24) u128 128),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3663⟩,⟨⟨Z985,Z5594,Z985,Z985⟩,⟨(R u37 Z1885 37),Z6885,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2901,(R Z7848 u128 128),Z2901,Z2901⟩,(R (R (R Z3974 u8 8) u72 72) u76 76)⟩⟩,⟨⟨⟨Z113,Z4344,Z113,Z113⟩,⟨Z1236,Z6140,Z1236,Z1236⟩,⟨(R u108 (R (R Z2274 u76 76) u100 100) 108),Z7118,(R u108 (R (R Z2274 u76 76) u100 100) 108),(R u108 (R (R Z2274 u76 76) u100 100) 108)⟩,Z3234⟩,⟨⟨(R u27 Z524 27),Z4672,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1427 91),Z6561,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2565 u52 52),(R Z7397 u128 128),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3449⟩,⟨⟨Z768,(R (R Z4903 u8 8) u72 72),Z768,Z768⟩,⟨(R u91 Z1590 91),Z6776,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2777 u38 38),(R Z7696 u128 128),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3743⟩,⟨⟨(R u116 Z1031 116),Z5965,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1932 101),Z6930,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2943 121),(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z4420,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6358,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 Z2342 46),(R Z7144 u128 128),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3271⟩,⟨⟨Z630,Z4732,Z630,Z630⟩,⟨Z1502,(R Z6600 u128 128),Z1502,Z1502⟩,⟨Z2587,Z7528,Z2587,Z2587⟩,Z3524⟩,⟨⟨(R Z878 u85 85),Z5181,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u80 Z1649 80),(R Z6824 u24 24),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2811,Z7736,Z2811,Z2811⟩,Z3810⟩,⟨⟨(R u21 Z1102 21),Z5997,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z2000 101),(R (R Z6981 u24 24) u128 128),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2978 121),(R (R Z4048 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4212,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1144 u85 85),Z6058,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u108 Z2145 108),Z7013,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z3124 57)⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4528,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u27 Z1369 27),(R Z6464 u24 24),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2418,(R Z7338 u24 24),Z2418,Z2418⟩,Z3327⟩,⟨⟨(R u80 Z699 80),(R (R Z4809 u8 8) u72 72),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1535,Z6717,Z1535,Z1535⟩,⟨(R u116 Z2688 116),(R Z7641 u24 24),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3614⟩,⟨⟨Z934,Z5443,Z934,Z934⟩,⟨(R Z1791 u39 39),Z6854,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2862,(R Z7790 u128 128),Z2862,Z2862⟩,Z3859⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4300,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1194,(R Z6100 u128 128),Z1194,Z1194⟩,⟨(R u108 Z2203 108),Z7085,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u46 Z3178 46)⟩,⟨⟨(R u65 Z450 65),Z4636,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1397 27),Z6502,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 Z2449 46),(R Z7361 u128 128),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3388⟩,⟨⟨(R u80 Z751 80),(R (R Z4869 u8 8) u72 72),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1554 27),Z6740,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2734 101),(R (R Z7666 u24 24) u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3670⟩,⟨⟨(R Z1013 u52 52),Z5841,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1891 101),Z6891,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2927 57),(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4360,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1245,(R Z6246 u24 24),Z1245,Z1245⟩,⟨(R u46 (R u37 Z2285 37) 46),Z7125,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3257⟩,⟨⟨(R u91 Z555 91),Z4688,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1470,(R Z6566 u128 128),Z1470,Z1470⟩,⟨Z2573,(R Z7504 u24 24),Z2573,Z2573⟩,Z3491⟩,⟨⟨(R u80 Z813 80),(R Z4995 u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u91 Z1597 91),Z6795,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2790,Z7703,Z2790,Z2790⟩,Z3750⟩,⟨⟨(R u116 Z1035 116),Z5974,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1938 101),Z6949,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2948 57),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4456,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1307,Z6369,Z1307,Z1307⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z7151 u128 128),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3275⟩,⟨⟨(R Z640 u5 5),(R (R Z4756 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1507,Z6612,Z1507,Z1507⟩,⟨(R Z2618 u52 52),Z7534,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3568⟩,⟨⟨Z898,Z5216,Z898,Z898⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6829,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2829 u39 39),Z7743,(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3816⟩,⟨⟨Z1112,Z6017,Z1112,Z1112⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z6987,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,Z2998,(R Z4088 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4240,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,Z6063,Z1148,Z1148⟩,⟨(R u108 (R u74 Z2158 74) 108),Z7029,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z348 u72 72),Z4544,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u91 Z1380 91),(R Z6482 u24 24),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2427,Z7343,Z2427,Z2427⟩,Z3347⟩,⟨⟨Z705,(R (R Z4820 u8 8) u72 72),Z705,Z705⟩,⟨Z1540,Z6722,Z1540,Z1540⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z7647 u24 24),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3633⟩,⟨⟨(R u27 Z945 27),Z5462,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1815 u100 100),Z6861,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2886 116),Z7809,(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4316,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1198 u85 85),(R Z6121 u24 24),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2222,(R Z7107 u24 24),Z2222,Z2222⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R u74 Z508 74) u76 76),Z4652,(R (R u74 Z508 74) u76 76),(R (R u74 Z508 74) u76 76)⟩,⟨(R u27 Z1401 27),Z6534,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z7368,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3433⟩,⟨⟨(R u80 Z755 80),(R (R Z4886 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u27 Z1566 27),(R Z6747 u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2754,(R Z7685 u24 24),Z2754,Z2754⟩,Z3696⟩,⟨⟨Z1021,(R Z5906 u24 24),Z1021,Z1021⟩,⟨(R u101 Z1895 101),Z6898,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2932 121),(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4376,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1251 u72 72),Z6257,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2317 101),Z7132,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3262 u128 128)⟩,⟨⟨(R (R (R Z587 u10 10) u16 16) u44 44),Z4704,(R (R (R Z587 u10 10) u16 16) u44 44),(R (R (R Z587 u10 10) u16 16) u44 44)⟩,⟨Z1489,Z6572,Z1489,Z1489⟩,⟨(R u116 Z2579 116),(R (R Z7511 u24 24) u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3509⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5096,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6801,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2799,Z7710,Z2799,Z2799⟩,Z3757⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z5984 u24 24),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1986 101),Z6957,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 Z2954 57),(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z4480,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R Z1331 u10 10),Z6394,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2382,(R Z7171 u128 128),Z2382,Z2382⟩,Z3279⟩,⟨⟨Z647,(R (R Z4765 u8 8) u72 72),Z647,Z647⟩,⟨Z1514,Z6622,Z1514,Z1514⟩,⟨(R u116 Z2627 116),Z7541,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3575⟩,⟨⟨(R Z908 u2 2),Z5399,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6836,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2839,Z7760,Z2839,Z2839⟩,Z3822⟩,⟨⟨Z1132,Z6022,Z1132,Z1132⟩,⟨(R Z2061 u72 72),Z6992,(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4112 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4139,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1137,Z6030,Z1137,Z1137⟩,⟨(R u121 Z2102 121),(R Z7000 u128 128),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3052⟩,⟨⟨(R Z294 u72 72),Z4500,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u74 Z1350 74),(R Z6454 u24 24),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2395,Z7312,Z2395,Z2395⟩,Z3284⟩,⟨⟨Z670,(R (R Z4799 u8 8) u72 72),Z670,Z670⟩,⟨Z1525,Z6702,Z1525,Z1525⟩,⟨(R u116 Z2675 116),Z7564,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3593⟩,⟨⟨Z924,Z5428,Z924,Z924⟩,⟨(R Z1759 u100 100),Z6843,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2854,(R Z7768 u128 128),Z2854,Z2854⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4264,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,Z6072,Z1167,Z1167⟩,⟨(R Z2193 u44 44),(R Z7056 u24 24),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3155⟩,⟨⟨(R u1 Z417 1),Z4604,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1385 91),(R (R Z6490 u24 24) u128 128),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2432,Z7351,Z2432,Z2432⟩,Z3376⟩,⟨⟨Z735,(R (R Z4843 u8 8) u72 72),Z735,Z735⟩,⟨Z1545,(R Z6730 u128 128),Z1545,Z1545⟩,⟨(R u37 Z2703 37),(R Z7655 u24 24),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3642⟩,⟨⟨(R u91 Z977 91),Z5530,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u36 Z1831 36),Z6881,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2895,(R Z7817 u128 128),Z2895,Z2895⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4328,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1231,Z6132,Z1231,Z1231⟩,⟨(R u108 (R (R Z2271 u76 76) u100 100) 108),(R Z7115 u24 24),(R u108 (R (R Z2271 u76 76) u100 100) 108),(R u108 (R (R Z2271 u76 76) u100 100) 108)⟩,Z3219⟩,⟨⟨(R u27 Z515 27),Z4667,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1422 91),Z6552,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2560,(R Z7376 u128 128),Z2560,Z2560⟩,Z3443⟩,⟨⟨Z761,(R (R Z4899 u8 8) u72 72),Z761,Z761⟩,⟨(R u91 Z1584 91),Z6770,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2771,Z7692,Z2771,Z2771⟩,Z3722⟩,⟨⟨(R u116 Z1028 116),Z5956,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1901 101),Z6923,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2940 121),(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z4408,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6353 u24 24),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 Z2336 46),Z7140,(R u46 Z2336 46),(R u46 Z2336 46)⟩,Z3268⟩,⟨⟨Z621,Z4720,Z621,Z621⟩,⟨(R Z1499 u85 85),Z6596,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2584,Z7522,Z2584,Z2584⟩,Z3519⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5144,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1643,(R Z6819 u24 24),Z1643,Z1643⟩,⟨Z2804,(R Z7731 u128 128),Z2804,Z2804⟩,Z3782⟩,⟨⟨Z1095,Z5993,Z1095,Z1095⟩,⟨(R u101 Z1997 101),(R Z6977 u24 24),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2975 121),(R (R Z4043 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4192,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z1141,Z6048,Z1141,Z1141⟩,⟨(R u46 Z2122 46),Z7007,(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z298,Z4520,Z298,Z298⟩,⟨(R u27 Z1362 27),(R Z6460 u24 24),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R Z2406 u39 39),(R Z7333 u24 24),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3319⟩,⟨⟨(R u46 Z681 46),(R (R Z4806 u8 8) u72 72),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1529,(R Z6710 u128 128),Z1529,Z1529⟩,⟨(R u116 Z2682 116),(R Z7635 u24 24),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3602⟩,⟨⟨Z931,Z5432,Z931,Z931⟩,⟨Z1763,Z6848,Z1763,Z1763⟩,⟨Z2858,(R Z7775 u128 128),Z2858,Z2858⟩,Z3841⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4288,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1183,Z6094,Z1183,Z1183⟩,⟨(R u108 Z2198 108),Z7066,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3173⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4620,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1391 91),Z6496,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 Z2437 46),Z7357,(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3384⟩,⟨⟨Z744,(R (R Z4856 u8 8) u72 72),Z744,Z744⟩,⟨Z1549,Z6737,Z1549,Z1549⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7662 u24 24),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3665⟩,⟨⟨Z989,Z5796,Z989,Z989⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z6887,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨(R u116 Z2904 116),(R Z7852 u128 128),(R u116 Z2904 116),(R u116 Z2904 116)⟩,(R (R (R Z3976 u8 8) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4348,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1238,Z6161,Z1238,Z1238⟩,⟨(R u108 (R (R Z2275 u76 76) u100 100) 108),Z7119,(R u108 (R (R Z2275 u76 76) u100 100) 108),(R u108 (R (R Z2275 u76 76) u100 100) 108)⟩,Z3236⟩,⟨⟨(R u27 Z531 27),Z4676,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1446 u76 76),Z6562,(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨(R u116 Z2568 116),(R Z7501 u24 24),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3463⟩,⟨⟨Z776,(R Z4922 u76 76),Z776,Z776⟩,⟨(R u91 Z1591 91),Z6777,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2778 u38 38),Z7697,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3746⟩,⟨⟨Z1032,Z5966,Z1032,Z1032⟩,⟨(R u101 Z1934 101),(R Z6931 u128 128),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2944 121),(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4428,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6362,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 Z2345 46),Z7147,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3272⟩,⟨⟨Z634,(R (R (R Z4736 u8 8) u72 72) u76 76),Z634,Z634⟩,⟨Z1504,Z6609,Z1504,Z1504⟩,⟨Z2592,Z7529,Z2592,Z2592⟩,Z3525⟩,⟨⟨Z883,Z5208,Z883,Z883⟩,⟨(R Z1654 u128 128),(R Z6826 u24 24),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2815,Z7738,Z2815,Z2815⟩,Z3811⟩,⟨⟨(R u21 Z1103 21),Z5998,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2009,Z6982,Z2009,Z2009⟩,(R u121 Z2979 121),(R Z4063 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4220,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1145 u85 85),Z6060,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z7014,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4532,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u27 Z1377 27),(R Z6473 u24 24),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2420,(R Z7340 u24 24),Z2420,Z2420⟩,Z3331⟩,⟨⟨(R u80 Z700 80),(R (R Z4811 u8 8) u72 72),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1537,(R Z6719 u24 24),Z1537,Z1537⟩,⟨(R u116 Z2691 116),(R (R Z7642 u24 24) u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3616⟩,⟨⟨Z935,Z5447,Z935,Z935⟩,⟨(R Z1812 u100 100),(R Z6855 u128 128),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2867,Z7794,Z2867,Z2867⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4304,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1195 u85 85),Z6105,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2205 108),Z7086,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3193⟩,⟨⟨(R u74 Z504 74),Z4640,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1398 27),Z6504,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2466 108),Z7362,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3390⟩,⟨⟨(R u80 Z752 80),(R (R Z4877 u8 8) u72 72),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1558 27),Z6743,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2738 101),(R Z7679 u24 24),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3689⟩,⟨⟨(R (R Z1014 u24 24) u52 52),Z5848,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u101 Z1892 101),Z6892,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2929 57),(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4364,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1248 u72 72),Z6249,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2291 37),(R Z7127 u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u91 Z557 91),Z4692,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1476,Z6569,Z1476,Z1476⟩,⟨Z2574,(R Z7507 u24 24),Z2574,Z2574⟩,Z3495⟩,⟨⟨(R u80 Z819 80),Z5071,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u91 Z1598 91),Z6796,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2794,(R Z7704 u128 128),Z2794,Z2794⟩,Z3752⟩,⟨⟨Z1036,Z5976,Z1036,Z1036⟩,⟨(R u101 Z1941 101),Z6950,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2949 57),(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4460,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1318,Z6370,Z1318,Z1318⟩,⟨(R u46 (R Z2353 u38 38) 46),Z7164,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3276⟩,⟨⟨(R Z642 u5 5),(R (R Z4757 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1510,Z6618,Z1510,Z1510⟩,⟨(R u116 Z2621 116),Z7536,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3569⟩,⟨⟨Z901,Z5217,Z901,Z901⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6830,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2830 u39 39),Z7745,(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3817⟩,⟨⟨Z1113,Z6018,Z1113,Z1113⟩,⟨(R Z2058 u100 100),Z6989,(R Z2058 u100 100),(R Z2058 u100 100)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4096 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4244,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1160 21),Z6064,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z7030 u128 128),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z349 u72 72),Z4548,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u91 Z1381 91),(R Z6484 u24 24),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2428,Z7344,Z2428,Z2428⟩,Z3353⟩,⟨⟨(R u80 (R u74 Z708 74) 80),(R (R Z4826 u8 8) u72 72),(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨Z1541,Z6723,Z1541,Z1541⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z7649 u24 24),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3635⟩,⟨⟨(R u27 Z954 27),Z5492,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1817,(R Z6862 u128 128),Z1817,Z1817⟩,⟨Z2888,Z7810,Z2888,Z2888⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4320,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1199,(R Z6122 u24 24),Z1199,Z1199⟩,⟨(R u108 Z2250 108),(R Z7108 u24 24),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R (R u74 Z509 74) u76 76),Z4656,(R (R u74 Z509 74) u76 76),(R (R u74 Z509 74) u76 76)⟩,⟨(R u27 Z1402 27),Z6536,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u57 Z2490 57),(R Z7369 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3434⟩,⟨⟨(R u80 Z757 80),(R (R Z4888 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u27 Z1570 27),Z6765,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2755,(R (R Z7686 u24 24) u128 128),Z2755,Z2755⟩,Z3708⟩,⟨⟨(R u116 Z1022 116),Z5918,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1896 101),Z6899,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2933 121),(R (R Z3991 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4380,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1252 u72 72),Z6261,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2320 101),Z7134,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3263⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u44 44),Z4708,(R (R (R Z588 u10 10) u16 16) u44 44),(R (R (R Z588 u10 10) u16 16) u44 44)⟩,⟨(R Z1494 u85 85),Z6584,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u116 Z2580 116),Z7512,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3512⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5098,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R Z1629 u16 16),Z6803,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2800,(R Z7711 u128 128),Z2800,Z2800⟩,Z3763⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5985,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1987 101),(R Z6971 u24 24),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 Z2955 57),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z4484,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1344,(R Z6398 u128 128),Z1344,Z1344⟩,⟨Z2385,(R Z7172 u128 128),Z2385,Z2385⟩,Z3280⟩,⟨⟨Z665,(R (R Z4766 u8 8) u72 72),Z665,Z665⟩,⟨Z1516,Z6623,Z1516,Z1516⟩,⟨(R u116 Z2630 116),Z7543,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3577⟩,⟨⟨(R Z909 u2 2),Z5402,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6837,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2841,Z7761,Z2841,Z2841⟩,Z3823⟩,⟨⟨Z1133,Z6024,Z1133,Z1133⟩,⟨(R (R Z2062 u72 72) u100 100),Z6993,(R (R Z2062 u72 72) u100 100),(R (R Z2062 u72 72) u100 100)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4116 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4144,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1138,Z6038,Z1138,Z1138⟩,⟨(R u121 Z2106 121),Z7001,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R Z295 u72 72),Z4504,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u74 Z1352 74),(R Z6456 u24 24),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2401,Z7315,Z2401,Z2401⟩,Z3285⟩,⟨⟨Z671,(R (R Z4800 u8 8) u72 72),Z671,Z671⟩,⟨Z1526,Z6703,Z1526,Z1526⟩,⟨(R u116 Z2677 116),(R Z7565 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3595⟩,⟨⟨Z925,Z5429,Z925,Z925⟩,⟨(R Z1760 u100 100),Z6845,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2855,Z7771,Z2855,Z2855⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4272,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1180,Z6082,Z1180,Z1180⟩,⟨(R Z2194 u44 44),Z7058,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3158⟩,⟨⟨(R Z429 u10 10),Z4608,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1387 91),(R (R Z6491 u24 24) u128 128),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2433,(R Z7352 u128 128),Z2433,Z2433⟩,Z3378⟩,⟨⟨Z738,(R (R Z4847 u8 8) u72 72),Z738,Z738⟩,⟨Z1546,Z6732,Z1546,Z1546⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7657 u24 24),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3644⟩,⟨⟨(R u91 Z979 91),Z5540,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1882 37),(R Z6882 u128 128),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u116 Z2897 116),Z7846,(R u116 Z2897 116),(R u116 Z2897 116)⟩,Z3888⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4336,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1232,Z6137,Z1232,Z1232⟩,⟨(R u108 (R Z2272 u76 76) 108),(R Z7116 u24 24),(R u108 (R Z2272 u76 76) 108),(R u108 (R Z2272 u76 76) 108)⟩,Z3220⟩,⟨⟨(R u27 Z518 27),Z4668,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),Z6558,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2562 u52 52),Z7390,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3446⟩,⟨⟨Z764,(R (R Z4900 u8 8) u72 72),Z764,Z764⟩,⟨(R u91 Z1585 91),Z6771,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2774 u38 38),Z7694,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3724⟩,⟨⟨Z1029,Z5957,Z1029,Z1029⟩,⟨(R u101 Z1902 101),Z6924,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2941 121),(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4412,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6354 u24 24),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u46 Z2339 46),Z7142,(R u46 Z2339 46),(R u46 Z2339 46)⟩,Z3269⟩,⟨⟨Z624,Z4724,Z624,Z624⟩,⟨Z1500,(R Z6597 u128 128),Z1500,Z1500⟩,⟨Z2585,Z7523,Z2585,Z2585⟩,Z3521⟩,⟨⟨(R u65 Z859 65),Z5159,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u80 Z1644 80),(R Z6820 u24 24),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2805,(R Z7732 u128 128),Z2805,Z2805⟩,Z3789⟩,⟨⟨(R u21 Z1100 21),Z5994,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1998 101),(R Z6979 u24 24),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2976 121),(R (R Z4044 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4195,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1142 u85 85),(R Z6054 u24 24),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u46 Z2134 46),(R Z7008 u128 128),(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u57 Z3112 57)⟩,⟨⟨Z300,Z4524,Z300,Z300⟩,⟨(R u27 Z1365 27),(R Z6461 u24 24),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2407 u39 39),(R Z7334 u24 24),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3321⟩,⟨⟨(R u46 Z691 46),(R (R Z4807 u8 8) u72 72),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1530,Z6713,Z1530,Z1530⟩,⟨(R u116 Z2684 116),(R Z7638 u24 24),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3603⟩,⟨⟨Z932,Z5440,Z932,Z932⟩,⟨Z1765,Z6851,Z1765,Z1765⟩,⟨Z2859,Z7788,Z2859,Z2859⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4292,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1184,Z6096,Z1184,Z1184⟩,⟨(R u108 Z2200 108),(R Z7083 u24 24),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u46 Z3174 46)⟩,⟨⟨(R u65 Z443 65),Z4624,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1393 91),Z6497,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 Z2438 46),Z7359,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3385⟩,⟨⟨(R Z747 u16 16),(R (R Z4857 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1550,Z6738,Z1550,Z1550⟩,⟨(R u101 Z2729 101),(R Z7664 u24 24),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3666⟩,⟨⟨Z1003,Z5805,Z1003,Z1003⟩,⟨(R u101 Z1889 101),(R Z6889 u24 24),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2909 u128 128),(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4352,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1240,(R Z6166 u128 128),Z1240,Z1240⟩,⟨Z2276,Z7120,Z2276,Z2276⟩,Z3251⟩,⟨⟨(R u91 Z550 91),Z4680,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1447,Z6563,Z1447,Z1447⟩,⟨(R u116 Z2570 116),(R Z7502 u24 24),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3465⟩,⟨⟨(R u80 Z806 80),(R Z4953 u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1592 91),(R Z6778 u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2779 u38 38),Z7700,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3747⟩,⟨⟨(R u116 Z1033 116),Z5968,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1935 101),(R Z6947 u24 24),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2945 121),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z4444,(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6364,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 Z2348 46),Z7149,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3273⟩,⟨⟨Z637,(R (R Z4753 u8 8) u72 72),Z637,Z637⟩,⟨Z1505,Z6610,Z1505,Z1505⟩,⟨Z2594,(R Z7530 u128 128),Z2594,Z2594⟩,Z3563⟩,⟨⟨Z894,Z5209,Z894,Z894⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6827 u24 24),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2824,Z7739,Z2824,Z2824⟩,Z3813⟩,⟨⟨(R u21 Z1104 21),Z6000,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2011,Z6983,Z2011,Z2011⟩,(R u121 Z2981 121),(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4228,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1146 u85 85),Z6061,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u74 Z2152 74),(R Z7015 u128 128),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z4536,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u91 Z1378 91),(R Z6474 u24 24),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2424,(R Z7341 u24 24),Z2424,Z2424⟩,Z3335⟩,⟨⟨(R u74 Z702 74),(R (R Z4812 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1538,Z6720,Z1538,Z1538⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z7643 u24 24),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3620⟩,⟨⟨Z936,Z5452,Z936,Z936⟩,⟨(R Z1813 u100 100),Z6858,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2873,(R Z7795 u128 128),Z2873,Z2873⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4308,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1196 u85 85),Z6106,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2209,Z7087,Z2209,Z2209⟩,Z3202⟩,⟨⟨(R (R u74 Z506 74) u76 76),Z4644,(R (R u74 Z506 74) u76 76),(R (R u74 Z506 74) u76 76)⟩,⟨(R u27 Z1399 27),Z6525,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z7365,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3405⟩,⟨⟨(R u80 Z753 80),(R (R Z4883 u8 8) u72 72),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1559 27),Z6745,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2740 101),(R Z7680 u24 24),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3690⟩,⟨⟨Z1016,Z5882,Z1016,Z1016⟩,⟨(R u101 Z1893 101),Z6893,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2930 121),(R (R Z3983 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4367,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1249,Z6254,Z1249,Z1249⟩,⟨(R u101 Z2313 101),Z7128,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u91 Z558 91),Z4696,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1477,Z6570,Z1477,Z1477⟩,⟨Z2577,(R Z7509 u24 24),Z2577,Z2577⟩,Z3496⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z5089,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1603,Z6797,Z1603,Z1603⟩,⟨Z2796,Z7707,Z2796,Z2796⟩,Z3754⟩,⟨⟨(R u21 Z1044 21),(R Z5981 u24 24),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1957 u110 110),Z6951,(R Z1957 u110 110),(R Z1957 u110 110)⟩,(R u57 Z2950 57),(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4464,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1329,Z6372,Z1329,Z1329⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z7166 u128 128),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3277⟩,⟨⟨(R Z643 u5 5),(R (R Z4762 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1511,Z6620,Z1511,Z1511⟩,⟨(R u116 Z2623 116),Z7537,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3572⟩,⟨⟨(R Z904 u2 2),Z5221,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6831,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2831 u39 39),Z7746,(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3818⟩,⟨⟨Z1114,Z6020,Z1114,Z1114⟩,⟨(R (R Z2059 u72 72) u100 100),Z6990,(R (R Z2059 u72 72) u100 100),(R (R Z2059 u72 72) u100 100)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4252,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1161 21),Z6066,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u74 Z2163 74),Z7034,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z350 u72 72),Z4552,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u91 Z1382 91),(R Z6485 u24 24),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2429,Z7345,Z2429,Z2429⟩,Z3372⟩,⟨⟨(R u80 (R u74 Z709 74) 80),(R (R Z4827 u8 8) u72 72),(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨Z1542,Z6726,Z1542,Z1542⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z7650 u24 24),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3637⟩,⟨⟨(R u91 Z967 91),Z5497,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u36 Z1819 36),Z6875,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2889,(R Z7811 u128 128),Z2889,Z2889⟩,Z3875⟩⟩,⟨⟨⟨Z88,Z4323,Z88,Z88⟩,⟨(R Z1200 u85 85),Z6125,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2252 108),(R Z7109 u24 24),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u74 Z510 74),Z4659,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1403 27),Z6538,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2529 121),Z7372,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3436⟩,⟨⟨(R u80 Z758 80),(R (R Z4889 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u27 Z1571 27),(R Z6767 u24 24),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2764,(R (R Z7687 u24 24) u128 128),Z2764,Z2764⟩,Z3713⟩,⟨⟨(R u116 Z1025 116),Z5922,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1897 101),(R Z6900 u128 128),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2934 121),(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z4388,Z139,Z139⟩,⟨(R Z1253 u72 72),Z6263,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2322 101),Z7135,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3265⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4712,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1495 u85 85),Z6589,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u116 Z2581 116),Z7513,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3514⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5100,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R (R Z1631 u16 16) u24 24),Z6804,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2801,Z7724,Z2801,Z2801⟩,Z3775⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5986,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1988 101),(R Z6972 u24 24),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z2956 57),(R (R Z4035 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4488,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u74 Z1345 74),(R Z6449 u24 24),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2388,(R Z7308 u24 24),Z2388,Z2388⟩,Z3281⟩,⟨⟨Z666,(R (R Z4767 u8 8) u72 72),Z666,Z666⟩,⟨Z1519,(R Z6626 u128 128),Z1519,Z1519⟩,⟨Z2632,Z7544,Z2632,Z2632⟩,Z3578⟩,⟨⟨Z911,Z5418,Z911,Z911⟩,⟨Z1712,(R Z6838 u128 128),Z1712,Z1712⟩,⟨Z2850,(R Z7762 u128 128),Z2850,Z2850⟩,Z3824⟩,⟨⟨Z1134,(R Z6025 u128 128),Z1134,Z1134⟩,⟨(R (R Z2063 u72 72) u100 100),Z6996,(R (R Z2063 u72 72) u100 100),(R (R Z2063 u72 72) u100 100)⟩,(R u121 (R u91 Z3038 91) 121),Z4131⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30541 ok30541)
