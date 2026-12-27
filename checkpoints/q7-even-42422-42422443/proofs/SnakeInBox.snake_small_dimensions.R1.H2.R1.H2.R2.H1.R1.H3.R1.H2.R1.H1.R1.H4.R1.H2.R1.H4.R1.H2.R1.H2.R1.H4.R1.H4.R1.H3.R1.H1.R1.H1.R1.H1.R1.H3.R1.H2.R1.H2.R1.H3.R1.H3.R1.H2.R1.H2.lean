import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s40893 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490079) (lf 8781713142954398154832) (lf 155653)) (node (lf 3825541157) (lf 13423198254) (lf 3825541157) (lf 3825541157)) (node (lf 2670694) (lf 1008916279774150708) (lf 2670694) (lf 2670694)) (node (lf 13503521126143666995246) (lf 8191047997842755108872) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1204243) (lf 3178841) (lf 1204243) (lf 1204243)) (node (lf 1062952877763625100) (lf 900805697581842456) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8120885273) (lf 9298276037806919712880) (lf 8120885273) (lf 8120885273)) (node (lf 2023603) (lf 8191075021639542636556) (lf 2023603) (lf 2023603))) (node (node (lf 2214830107) (lf 12080734260) (lf 2214830107) (lf 2214830107)) (node (lf 1515687) (lf 9150593950447406153752) (lf 1515687) (lf 1515687)) (node (lf 123710025162911) (lf 1112477079225761818) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889492541) (lf 7674692296060883664922) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 35736342732825) (lf 1144050654123114616) (lf 35736342732825) (lf 35736342732825)) (node (lf 103915996946589) (lf 7896161319033439420456) (lf 103915996946589) (lf 103915996946589)) (node (lf 909415) (lf 1153057306105086000) (lf 909415) (lf 909415)) (node (lf 116061638501487749844697152) (lf 7674692301558441803812) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 872488965) (lf 3309867) (lf 872488965) (lf 872488965)) (node (lf 828759099802157192) (lf 123157785346106) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 130856783577295) (lf 1144024269400817728) (lf 130856783577295) (lf 130856783577295)) (node (lf 9372026984762365821102) (lf 8117306057544056471560) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10182981059645284696068) (lf 3277151) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 130854635831471) (lf 9150296712871999160344) (lf 130854635831471) (lf 130854635831471)) (node (lf 104576584825608357357961242) (lf 1112485874110955528) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114389) (lf 8707655913298387664908) (lf 16712114389) (lf 16712114389))) (node (node (lf 4093878285) (lf 109961364463640) (lf 4093878285) (lf 4093878285)) (node (lf 8120705081) (lf 1008916278163537948) (lf 8120705081) (lf 8120705081)) (node (lf 8657838175) (lf 1153019921233346586) (lf 8657838175) (lf 8657838175)) (node (lf 141304224522429) (lf 8781650062872800903194) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1008894837821505688) (lf 138548666662936) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575599) (lf 9372080988917983051816) (lf 12953575599) (lf 12953575599)) (node (lf 8120999977) (lf 1112510068198965328) (lf 8120999977) (lf 8120999977)) (node (lf 141303956119745) (lf 8781650068370359042084) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1188972293469052932) (lf 3359035) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 3288702989) (lf 16107765872) (lf 3288702989) (lf 3288702989)) (node (lf 131956429430984) (lf 1144037464077221984) (lf 131956429430984) (lf 131956429430984)) (node (lf 70926084186193) (lf 8781496930589865377800) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 270361) (lf 3285391) (lf 270361) (lf 270361)) (node (lf 132504104607919) (lf 9371720692151699734552) (lf 132504104607919) (lf 132504104607919)) (node (lf 12839492374438441861148) (lf 806229005090111500) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2039929) (lf 8781641047976964751372) (lf 2039929) (lf 2039929))) (node (node (lf 990895282853224602) (lf 963857191004717086) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 105016045559963) (lf 8264952079822667284510) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212065) (lf 1112519960582537248) (lf 123710025212065) (lf 123710025212065)) (node (lf 115457138711701987074490430) (lf 8191147090228696973344) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 88255274378863047984037892) (lf 95668115193886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862469153) (lf 8265096202707324796972) (lf 70922862469153) (lf 70922862469153)) (node (lf 1126030764565946594) (lf 1071977664975962163) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3383707) (lf 8191345257408394657840) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1269899) (lf 3260743) (lf 1269899) (lf 1269899)) (node (lf 59926403915789) (lf 131956697071716) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443482325) (lf 9150666041026793046100) (lf 16443482325) (lf 16443482325)) (node (lf 132507057660081) (lf 9445804897225986129928) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 32437673615379) (lf 3416479) (lf 32437673615379) (lf 32437673615379)) (node (lf 1532083) (lf 1008916277895102488) (lf 1532083) (lf 1532083)) (node (lf 1135030266232471708) (lf 999876089398845452) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980599019) (lf 9445453626350655242266) (lf 16980599019) (lf 16980599019))) (node (node (lf 105014166282395) (lf 1008911878976176192) (lf 105014166282395) (lf 105014166282395)) (node (lf 95507501207548606221221916) (lf 6641611585233067819048) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772475619) (lf 1112492473865175088) (lf 15772475619) (lf 15772475619)) (node (lf 70927023808625) (lf 8707854082677108604960) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 8412526040113757855876) (lf 117659019165736) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7121298999747529801888) (lf 1026930677881012270) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104127639725) (lf 5903588682303826657288) (lf 139104127639725) (lf 139104127639725)) (node (lf 3260687) (lf 8707854098070271393852) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1106053) (lf 3277089) (lf 8781650099156684619868) (lf 1106053)) (node (lf 97318121824421) (lf 136351119769646) (lf 97318121824421) (lf 97318121824421)) (node (lf 876635) (lf 8855446060660679245876) (lf 876635) (lf 876635)) (node (lf 132507192090799) (lf 6051252706886319079432) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10403111059) (lf 3440987) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 8855139800492854706200) (lf 7449485359) (lf 7449485359)) (node (lf 8120967193) (lf 630578718045208584) (lf 8120967193) (lf 8120967193)) (node (lf 1859795) (lf 6493992581253686394892) (lf 1859795) (lf 1859795))) (node (node (lf 1946378253) (lf 14228217940) (lf 1946378253) (lf 1946378253)) (node (lf 1466535) (lf 9150666008041444212760) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161194702) (lf 846775146571595802) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68726792364093) (lf 8781496940485470027802) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10625756950164884652056) (lf 92369177608216) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401697948) (lf 8855401018067335692328) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 135255904018658) (lf 1112503469786923068) (lf 135255904018658) (lf 135255904018658)) (node (lf 141304359002305) (lf 8781496945983028166692) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2483134469) (lf 3244337) (lf 2483134469) (lf 2483134469)) (node (lf 3959791651) (lf 138550948364346) (lf 3959791651) (lf 3959791651)) (node (lf 22549495889) (lf 9150611986836148224064) (lf 22549495889) (lf 22549495889)) (node (lf 7584211053) (lf 9445471630853560107016) (lf 7584211053) (lf 7584211053))) (node (node (lf 10268893331) (lf 3178857) (lf 10268893331) (lf 10268893331)) (node (lf 35737416622121) (lf 900812294651707416) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832853147) (lf 1112503466297262088) (lf 14832853147) (lf 14832853147)) (node (lf 16980549813) (lf 8117414146134136815628) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521223397517) (lf 1134990678310223896) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622837) (lf 8855401011470265925660) (lf 16711622837) (lf 16711622837)) (node (lf 6510321745) (lf 806241101060374560) (lf 6510321745) (lf 6510321745)) (node (lf 139104127525053) (lf 9445804907121590779930) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1008911880453062808) (lf 95667980976156) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12819325087) (lf 9150368781461153497132) (lf 12819325087) (lf 12819325087)) (node (lf 1621361844068073512) (lf 1112511167710609488) (lf 1621361844068073512) (lf 1621361844068073512)) (node (lf 9482770506747171569856) (lf 9445804912619148918820) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1188972293469052932) (lf 3277117) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 7315234853) (lf 123159530176596) (lf 7315234853) (lf 7315234853)) (node (lf 14698586323) (lf 1080990367828803686) (lf 14698586323) (lf 14698586323)) (node (lf 8657969201) (lf 8707800026287440527368) (lf 8657969201) (lf 8657969201))) (node (node (lf 3825410057) (lf 3359091) (lf 3825410057) (lf 3825410057)) (node (lf 132504104607913) (lf 6862999526919656341528) (lf 132504104607913) (lf 132504104607913)) (node (lf 139103322218715) (lf 720652914179440652) (lf 139103322218715) (lf 139103322218715)) (node (lf 140754200477940) (lf 9445732841830971326476) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1302559) (lf 1144001176099864606) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 8486466131094915432478) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474257) (lf 936847139790258212) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358887615) (lf 7674692299359418548256) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 95119098552483) (lf 123155906297886) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115691421857) (lf 8855446056262632734764) (lf 106115691421857) (lf 106115691421857)) (node (lf 68727060930661) (lf 1071978764487606323) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260681) (lf 8707863098672456384560) (lf 3260681) (lf 3260681)))) (node (node (node (lf 147337511141389) (lf 3195211) (lf 147337511141389) (lf 147337511141389)) (node (lf 130304007577765) (lf 136354877866086) (lf 130304007577765) (lf 130304007577765)) (node (lf 778327) (lf 9372081014206750490710) (lf 778327) (lf 778327)) (node (lf 1085498367919390896) (lf 6936669403027247153164) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10404368998033204142098) (lf 3408255) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 7852204085) (lf 7896161310237346398232) (lf 7852204085) (lf 7852204085)) (node (lf 53332690034719) (lf 1062926485121556492) (lf 53332690034719) (lf 53332690034719)) (node (lf 17114816731) (lf 8117306067439661121562) (lf 17114816731) (lf 17114816731))) (node (node (lf 855771900802187414) (lf 1144019867797536832) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115557187765) (lf 9297942731852075089960) (lf 106115557187765) (lf 106115557187765)) (node (lf 7315693667) (lf 1112510066051481648) (lf 7315693667) (lf 7315693667)) (node (lf 70927023743041) (lf 8781650066171335786528) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 11342766243) (lf 131952670539816) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933327044768) (lf 9150611976940543574062) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104127590573) (lf 7674476113383164837896) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195157) (lf 8781650081564498575420) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 9445804943405474496604) (lf 1138823)) (node (lf 97318121808009) (lf 13423247412) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695883) (lf 8265006138411358617658) (lf 1695883) (lf 1695883)) (node (lf 140203907735727) (lf 8117288043145546956808) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5704458259) (lf 3195229) (lf 5704458259) (lf 5704458259)) (node (lf 516143) (lf 6420178589958019465240) (lf 516143) (lf 516143)) (node (lf 1549304248956272664) (lf 806229004821676040) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8389599349) (lf 8191093036038052151308) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129237069837) (lf 15436177510) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023615) (lf 900806797361922076) (lf 2023615) (lf 2023615)) (node (lf 9371954918370892693662) (lf 1112510064575086618) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224768189) (lf 8707800036183045177370) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 88521357631641) (lf 102264782405656) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592315) (lf 9298167911833444024360) (lf 4362592315) (lf 4362592315)) (node (lf 7584145509) (lf 1062952878165819452) (lf 7584145509) (lf 7584145509)) (node (lf 141304358772929) (lf 8707800041680603316260) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1122437) (lf 3375413) (lf 1122437) (lf 1122437)) (node (lf 7181131823) (lf 125357211287616) (lf 7181131823) (lf 7181131823)) (node (lf 123709085573321) (lf 1008923977697722454) (lf 123709085573321) (lf 123709085573321)) (node (lf 8657969263) (lf 8191147077034557440008) (lf 8657969263) (lf 8657969263))) (node (node (lf 14429642899) (lf 3178861) (lf 14429642899) (lf 14429642899)) (node (lf 11215908654132681343016) (lf 9371702677753190219800) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698569883) (lf 1062947927477813256) (lf 14698569883) (lf 14698569883)) (node (lf 991351) (lf 9445579719443640451084) (lf 991351) (lf 991351))) (node (node (lf 121506572230797) (lf 954848892238331932) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416524441) (lf 9298167905236374257692) (lf 12416524441) (lf 12416524441)) (node (lf 53332555735073) (lf 1112503467907874848) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513899808129212) (lf 8117306070738196004896) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15235063971) (lf 13423050780) (lf 15235063971) (lf 15235063971)) (node (lf 17114325151) (lf 8855247897879028072492) (lf 17114325151) (lf 17114325151)) (node (lf 893035) (lf 1071971067906097203) (lf 893035) (lf 893035)) (node (lf 3162371) (lf 8707709976285125509168) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110512261243017) (lf 3375425) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538393350181) (lf 123159664394326) (lf 33538393350181) (lf 33538393350181)) (node (lf 981902380739747986) (lf 1144046260170244208) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 141303419363565) (lf 8707854069482969071624) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 87971199107208) (lf 3539315) (lf 87971199107208) (lf 87971199107208)) (node (lf 1080969475564880044) (lf 8855247886883911794712) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 139103322218709) (lf 806241099718197260) (lf 139103322218709) (lf 139103322218709)) (node (lf 140754200477880) (lf 6051252716781923729434) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 4228128799) (lf 1116985075893731368) (lf 4228128799) (lf 4228128799)) (node (lf 35738222026805) (lf 9150666011339979096094) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564942032) (lf 999897534573559844) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445881521099734106302) (lf 8781496943784004911136) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125905692598437) (lf 139648580960286) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557171361) (lf 9150611975841031946284) (lf 106115557171361) (lf 106115557171361)) (node (lf 13429734148749317144620) (lf 1071986461069115443) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3195149) (lf 9445795912016963928112) (lf 3195149) (lf 3195149)))) (node (node (node (lf 94567463469188) (lf 3342667) (lf 94567463469188) (lf 94567463469188)) (node (lf 103915460010125) (lf 138555109113976) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108007568553951382) (lf 9298276029010826690656) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 111830139851395718072385586) (lf 8707556834106585333772) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008792731) (lf 3211649) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447589) (lf 9298113859841822457880) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232909938719) (lf 1071933684510515212) (lf 52232909938719) (lf 52232909938719)) (node (lf 2072701) (lf 9445471640749164757018) (lf 2072701) (lf 2072701))) (node (node (lf 999903581552459926) (lf 1144031962425442390) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 103916399599773) (lf 8265006128515753967656) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906676963) (lf 1062947930162167856) (lf 15906676963) (lf 15906676963)) (node (lf 70926889525313) (lf 9445804910420125663264) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 15503515811) (lf 98967589650476) (lf 15503515811) (lf 15503515811)) (node (lf 15369576581) (lf 9298239972726016966702) (lf 15369576581) (lf 15369576581)) (node (lf 1135037413930598572) (lf 8781280757807751200776) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3326229) (lf 9445804925813288452156) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335435) (lf 3162411) (lf 9445804952201567518828) (lf 1335435)) (node (lf 828759099802173604) (lf 136351522422836) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 128657491869834) (lf 9298239979323086733370) (lf 128657491869834) (lf 128657491869834)) (node (lf 140203773452463) (lf 9445453616455050592264) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5704687645) (lf 3342685) (lf 5704687645) (lf 5704687645)) (node (lf 131404458762415) (lf 900806797093486616) (lf 131404458762415) (lf 131404458762415)) (node (lf 6241869907) (lf 720650715156185096) (lf 6241869907) (lf 6241869907)) (node (lf 8389566517) (lf 6936768482219049484300) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241394717) (lf 17046790270) (lf 6241394717) (lf 6241394717)) (node (lf 9076653869361316282518) (lf 7896017197248293535772) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690051153) (lf 1112518860668239898) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719085) (lf 8707854079378573721626) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 106113677893785) (lf 123155503644696) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341883) (lf 8855473075661373751336) (lf 8523341883) (lf 8523341883)) (node (lf 7584145449) (lf 1071960077420576828) (lf 7584145449) (lf 7584145449)) (node (lf 141304224686305) (lf 8707854084876131860516) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 10134560903) (lf 10134560903)) (node (lf 1342130966965354530) (lf 139650862661696) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1080987069898670280) (lf 1035951073020133472) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856716849) (lf 7674692286165279014920) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1253401) (lf 3309933) (lf 1253401) (lf 1253401)) (node (lf 106114751783085) (lf 8412490000317058220056) (lf 106114751783085) (lf 106114751783085)) (node (lf 68725987057755) (lf 1071955126732570632) (lf 68725987057755) (lf 68725987057755)) (node (lf 2040055) (lf 8781587004781436207116) (lf 2040055) (lf 2040055))) (node (node (lf 121508719763613) (lf 1134992877333479452) (lf 121508719763613) (lf 121508719763613)) (node (lf 1531963) (lf 9298275991627431346204) (lf 1531963) (lf 1531963)) (node (lf 8657838113) (lf 1062947929088426016) (lf 8657838113) (lf 8657838113)) (node (lf 70927023726687) (lf 9445471644047699640352) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 55528357437477) (lf 136349911810076) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738221944865) (lf 9298023798844391161900) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906726115) (lf 1153035865829670992) (lf 15906726115) (lf 15906726115)) (node (lf 3293443) (lf 8191291214212866113584) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7379454317793297612932) (lf 3547567) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59927477755949) (lf 136354475212896) (lf 59927477755949) (lf 59927477755949)) (node (lf 7852499029) (lf 8855401042256591503444) (lf 7852499029) (lf 7852499029)) (node (lf 141303419363505) (lf 8781650052977196253192) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101165808427144) (lf 3187075) (lf 101165808427144) (lf 101165808427144)) (node (lf 483379) (lf 8265006119719660945432) (lf 483379) (lf 483379)) (node (lf 1135030266232520916) (lf 936847138179645452) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8389615707) (lf 8117288053041151606810) (lf 8389615707) (lf 8389615707))) (node (node (lf 6375596059) (lf 1116987274916986924) (lf 6375596059) (lf 6375596059)) (node (lf 68723570860085) (lf 8486276985408123666472) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214430625952) (lf 1153019921904435236) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 2105473) (lf 8707800039481580060704) (lf 2105473) (lf 2105473))) (node (node (lf 8412526040113757855906) (lf 102265856147496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115288670369) (lf 8486367060699206123566) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507057873125) (lf 1153057310131617900) (lf 132507057873125) (lf 132507057873125)) (node (lf 3326221) (lf 8707800054874742849596) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2211870) (lf 3260753) (lf 2211870) (lf 2211870)) (node (lf 846773498580074636) (lf 6346382606463792283672) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8120885333) (lf 9150666049822886068324) (lf 8120885333) (lf 8120885333)) (node (lf 2007251) (lf 6493974566855176880140) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539944263818) (lf 10604339230) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1098981675319574692) (lf 9298122867041077215256) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12913288357932669026334) (lf 1153019920293822476) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 68727731888189) (lf 8191147086930162090010) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 53328528793629) (lf 1080990363735162982) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557138589) (lf 1035937876733116456) (lf 106115557138589) (lf 106115557138589)) (node (lf 16443547813) (lf 1071955129416925232) (lf 16443547813) (lf 16443547813)) (node (lf 70926620958785) (lf 8191147092427720228900) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1384489) (lf 125355869110316) (lf 1384489) (lf 1384489)) (node (lf 125358554284164) (lf 9150422829054728552500) (lf 125358554284164) (lf 125358554284164)) (node (lf 69826572574823) (lf 6493947543058389352456) (lf 69826572574823) (lf 69826572574823)) (node (lf 3277083) (lf 9445723872015111913552) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 286725) (lf 3178785) (lf 9445795929609149972560) (lf 286725)) (node (lf 2751766537) (lf 123156980039726) (lf 2751766537) (lf 2751766537)) (node (lf 21878325334) (lf 8855401024664405458996) (lf 21878325334) (lf 21878325334)) (node (lf 13503584177088541573166) (lf 8707556831907562078216) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 188435) (lf 3211609) (lf 188435) (lf 188435)) (node (lf 8707709976289488437388) (lf 7822122132363240767512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8120967253) (lf 9372063014101892137072) (lf 8120967253) (lf 8120967253)) (node (lf 2056419) (lf 8707583855704349605900) (lf 2056419) (lf 2056419))) (node (node (lf 18143888236557) (lf 12483387450) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515671) (lf 8855464059666025971736) (lf 1515671) (lf 1515671)) (node (lf 140202833862863) (lf 806234503587856410) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926889361469) (lf 8117414153830718210074) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 53328528777241) (lf 1144052853146370172) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100905906333) (lf 8265096200508301541416) (lf 139100905906333) (lf 139100905906333)) (node (lf 843815) (lf 936852081955274803) (lf 843815) (lf 843815)) (node (lf 141304359002361) (lf 8117414159328276348964) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 73733) (lf 3326251) (lf 73733) (lf 73733)) (node (lf 3154485283) (lf 125356808634426) (lf 3154485283) (lf 3154485283)) (node (lf 1712209) (lf 8855446067257749012544) (lf 1712209) (lf 1712209)) (node (lf 9372026984762097385646) (lf 8191093033839028895752) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10182981059645553131524) (lf 3318163) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1071961176731410598) (lf 9297870665461944008728) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967087323) (lf 846775145363636232) (lf 14967087323) (lf 14967087323)) (node (lf 16712114357) (lf 8781442889593360089100) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241361933) (lf 1008889888743620632) (lf 6241361933) (lf 6241361933)) (node (lf 12953526453) (lf 1117002669220626460) (lf 12953526453) (lf 12953526453)) (node (lf 6510338081) (lf 1153057304628690970) (lf 6510338081) (lf 6510338081)) (node (lf 139104664527069) (lf 9445732849527552720922) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8265006124671624773784) (lf 139648178307096) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575583) (lf 7084333445201925619756) (lf 12953575583) (lf 12953575583)) (node (lf 8121098281) (lf 999913472794427443) (lf 8121098281) (lf 8121098281)) (node (lf 141303419248833) (lf 9445732855025110859812) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 145137145552900) (lf 3391803) (lf 145137145552900) (lf 145137145552900)) (node (lf 7315267629) (lf 16644636792) (lf 7315267629) (lf 7315267629)) (node (lf 6107619411) (lf 1035953272043389028) (lf 6107619411) (lf 6107619411)) (node (lf 70926084186161) (lf 9445579717244617195528) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 204809) (lf 3309935) (lf 204809) (lf 204809)) (node (lf 106114751766697) (lf 7084333434206809341976) (lf 106114751766697) (lf 106114751766697)) (node (lf 12839492372788973043740) (lf 1112473779751305228) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 991349) (lf 9445723834631716569100) (lf 991349) (lf 991349))) (node (node (lf 8117414157133615939724) (lf 1008893187278503966) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 138001394393243) (lf 963880282023968798) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345490641) (lf 1153019921635999776) (lf 141302345490641) (lf 141302345490641)) (node (lf 115457101795695841518534718) (lf 8707655924293503942688) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88255274414891845003001860) (lf 102265185058846) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 96718788228421268288241712) (lf 8855392013067104190508) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1941613) (lf 1071977669606621276) (lf 1941613) (lf 1941613)) (node (lf 3178761) (lf 8707854091473201627184) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 136354743648356) (lf 59927477723149) (lf 59927477723149)) (node (lf 134155184283858) (lf 9298239993616737894484) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419117745) (lf 5903651734897633214476) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 50031738740763) (lf 3539325) (lf 50031738740763) (lf 50031738740763)) (node (lf 1466531) (lf 1035937875659374616) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 999897532962947084) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 6493992588950267789338) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606352326811) (lf 1080969473014235200) (lf 122606352326811) (lf 122606352326811)) (node (lf 95509714830349899919622172) (lf 8412499016312405999656) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15504007331) (lf 936847140595564592) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808609) (lf 8781641058972081029152) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1368103) (lf 123156577386536) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 1035937877135769646) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104396091621) (lf 6051162634893771505672) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293455) (lf 8781641074365243818044) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138821) (lf 3326241) (lf 9445732885811436437596) (lf 1138821)) (node (lf 92919941079177) (lf 139649654702126) (lf 92919941079177) (lf 92919941079177)) (node (lf 22146793562) (lf 9298167918430513791028) (lf 22146793562) (lf 22146793562)) (node (lf 140203907735783) (lf 6493974564656153624584) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161240211) (lf 3490139) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 9150287705672744402968) (lf 3288719399) (lf 3288719399)) (node (lf 1549304248956272724) (lf 806221308240166920) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1859763) (lf 6936714439023520940044) (lf 1859763) (lf 1859763))) (node (node (lf 4093878299) (lf 14362435670) (lf 4093878299) (lf 4093878299)) (node (lf 1466519) (lf 9298239960631389061144) (lf 1466519) (lf 1466519)) (node (lf 8265145767599913156766) (lf 936847139119169562) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658419772) (lf 9445579727140221845530) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10625756967207516225564) (lf 94568200896536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401632412) (lf 9150548923247225389096) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1108016365720846502) (lf 999902483382517820) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141304358969569) (lf 9445579732637779984420) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 303109) (lf 3260721) (lf 303109) (lf 303109)) (node (lf 7181017123) (lf 13423345728) (lf 7181017123) (lf 7181017123)) (node (lf 184725470445649) (lf 9150666030031676768320) (lf 184725470445649) (lf 184725470445649)) (node (lf 70926084202605) (lf 6936768480020026228744) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10671562903) (lf 3211625) (lf 10671562903) (lf 10671562903)) (node (lf 62125695688745) (lf 7895963151853741735960) (lf 62125695688745) (lf 62125695688745)) (node (lf 14967070931) (lf 990890333439754248) (lf 14967070931) (lf 14967070931)) (node (lf 16443547861) (lf 8191201122429109239820) (lf 16443547861) (lf 16443547861))) (node (node (lf 103914654638235) (lf 774704907143184412) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526441) (lf 9150548916650155622428) (lf 12953526441) (lf 12953526441)) (node (lf 8657838173) (lf 1112485875721568288) (lf 8657838173) (lf 8657838173)) (node (lf 9445872513900345131228) (lf 6493992592248802672672) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1335331) (lf 98966515908636) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 9371729710346070769708) (lf 17114325179) (lf 17114325179)) (node (lf 1621361844068057128) (lf 1062963873282097232) (lf 1621361844068057128) (lf 1621361844068057128)) (node (lf 9482770506746634698944) (lf 7674692308155511570480) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 110511187370119) (lf 3309885) (lf 110511187370119) (lf 110511187370119)) (node (lf 4094009357) (lf 131955623329876) (lf 4094009357) (lf 4094009357)) (node (lf 14295916691) (lf 1117019164847833190) (lf 14295916691) (lf 14295916691)) (node (lf 7583965233) (lf 8781587002582412951560) (lf 7583965233) (lf 7583965233))) (node (node (lf 88520954929289) (lf 3391859) (lf 88520954929289) (lf 88520954929289)) (node (lf 864788446912544936) (lf 7084360455804573614104) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123709890977949) (lf 1112477078286237708) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410315284664) (lf 8781713105571002810380) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214846491) (lf 109962438205480) (lf 2214846491) (lf 2214846491)) (node (lf 1126003273486450842) (lf 8855401012569777553438) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709890896033) (lf 936838890433151012) (lf 123709890896033) (lf 123709890896033)) (node (lf 140204578824415) (lf 8117414157129253093408) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 125905424130211) (lf 131951999451166) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115691323553) (lf 9150593961442522431532) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129722662957) (lf 1071978769118249054) (lf 62129722662957) (lf 62129722662957)) (node (lf 3293449) (lf 8781650074967428808752) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1206988891270258692) (lf 3244363) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 103915728511117) (lf 136355548954736) (lf 103915728511117) (lf 103915728511117)) (node (lf 712727) (lf 8855464099248444571744) (lf 712727) (lf 712727)) (node (lf 9445818464107209818288) (lf 7674539165976971395084) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10404369013426501156891) (lf 3441023) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4094074917) (lf 8265096191712208519192) (lf 4094074917) (lf 4094074917)) (node (lf 69825498701911) (lf 1062947927746248716) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816699) (lf 8191093043734633545754) (lf 17114816699) (lf 17114816699))) (node (node (lf 999887088878043286) (lf 136352864755832) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 106115557187757) (lf 900818892795314216) (lf 106115557187757) (lf 106115557187757)) (node (lf 7852630117) (lf 999897535378866224) (lf 7852630117) (lf 7852630117)) (node (lf 70927023611969) (lf 9445732852826087604256) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 11745435815) (lf 136350717116456) (lf 11745435815) (lf 11745435815)) (node (lf 9445602263833815416992) (lf 8855473078959908634670) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1135039063399416036) (lf 8117197971152999383048) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3227925) (lf 9445732868219250393148) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 8781713150650979549278) (lf 1204359)) (node (lf 101716168319113) (lf 123157382692916) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925339) (lf 8855301948771138011194) (lf 1925339) (lf 1925339)) (node (lf 132507191861423) (lf 8191075019440519381000) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 3557007385) (lf 3244381) (lf 3557007385) (lf 3557007385)) (node (lf 909359) (lf 6641539518842936737816) (lf 909359) (lf 909359)) (node (lf 1549304248956256280) (lf 1112473779482869768) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8121131061) (lf 8707601870102859120652) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384569883) (lf 16107266160) (lf 51131384569883) (lf 51131384569883)) (node (lf 1368215) (lf 7084324429206577840156) (lf 1368215) (lf 1368215)) (node (lf 9371950412022486253726) (lf 999897533902471194) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139105067180253) (lf 8781587012478017601562) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 106113677910173) (lf 105563317338136) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592303) (lf 8486529186987256873000) (lf 4362592303) (lf 4362592303)) (node (lf 8121016421) (lf 1062952874139287612) (lf 8121016421) (lf 8121016421)) (node (lf 141304224751857) (lf 8781587017975575740452) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 11074117765) (lf 11074117765)) (node (lf 1342104577880981538) (lf 131954281152576) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 132505178595529) (lf 1035945575461994582) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211025) (lf 8707655911099364409352) (lf 7584211025) (lf 7584211025))) (node (node (lf 10671546503) (lf 3195245) (lf 10671546503) (lf 10671546503)) (node (lf 11216124826914795126824) (lf 6420241640352802766872) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16846119067) (lf 1062924286836965384) (lf 16846119067) (lf 16846119067)) (node (lf 1040503) (lf 8117504218126684389388) (lf 1040503) (lf 1040503))) (node (node (lf 121508719730843) (lf 963856091493089308) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622825) (lf 9371954881531346681884) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313249) (lf 990890335050367008) (lf 70925010313249) (lf 70925010313249)) (node (lf 9335178535360133824700) (lf 8191093047033168429088) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15235080355) (lf 116558702215196) (lf 15235080355) (lf 15235080355)) (node (lf 1581121) (lf 9297969755648862617644) (lf 1581121) (lf 1581121)) (node (lf 909419) (lf 1071971072536854608) (lf 909419) (lf 909419)) (node (lf 3195139) (lf 8781496952580097933360) (lf 3195139) (lf 3195139)))) (node (node (node (lf 756688309476966532) (lf 3408193) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941055082509) (lf 131955757547606) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 1135043458961997944) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 8781641045777941495816) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101165808427158) (lf 3195253) (lf 101165808427158) (lf 101165808427158)) (node (lf 1080969475564880040) (lf 9297969744653746339864) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 123709890928797) (lf 1112485874379390988) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056315) (lf 6493974574551758274586) (lf 2056315) (lf 2056315))) (node (node (lf 6375612447) (lf 837764098019508268) (lf 6375612447) (lf 6375612447)) (node (lf 68723839311931) (lf 6420241649148895789096) (lf 68723839311931) (lf 68723839311931)) (node (lf 1013431976714698912) (lf 1062947929356861476) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9445881521099733975230) (lf 9445579730438756728864) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125906229469349) (lf 94569274638376) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557105825) (lf 9150666019036560490540) (lf 106115557105825) (lf 106115557105825)) (node (lf 13429788193594314407980) (lf 1071986465699643500) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3244301) (lf 9445804919216218685488) (lf 3244301) (lf 3244301)))) (node (node (node (lf 94568470126730) (lf 3178833) (lf 94568470126730) (lf 94568470126730)) (node (lf 130304812884133) (lf 139654620758136) (lf 130304812884133) (lf 130304812884133)) (node (lf 135254360342678) (lf 9372063005305799114848) (lf 135254360342678) (lf 135254360342678)) (node (lf 2023669) (lf 8781343810401557757964) (lf 2023669) (lf 2023669))) (node (node (lf 120407060603027) (lf 3309953) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163571364) (lf 9371900836136794882072) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69825364418591) (lf 1071955127001006092) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889607277) (lf 6936768489915630878746) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1318945) (lf 1117015862219309152) (lf 1318945) (lf 1318945)) (node (lf 139100906021037) (lf 9150449844055423057960) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369789605) (lf 1062946277069520944) (lf 15369789605) (lf 15369789605)) (node (lf 70926889394241) (lf 6936768495413189017636) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 15503581351) (lf 105564659515436) (lf 15503581351) (lf 15503581351)) (node (lf 15302557896) (lf 9298276001523035996206) (lf 15302557896) (lf 15302557896)) (node (lf 1135039063399366828) (lf 9445363544462503018504) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3162395) (lf 8191345275000580702288) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (node (lf 792726454291169416) (lf 138550545711156) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966989007) (lf 9298276008120105762874) (lf 14966989007) (lf 14966989007)) (node (lf 9372026984762366017742) (lf 6493992579054663139336) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10182836931263069306884) (lf 3162463) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 104465417232550) (lf 7822131139562495524888) (lf 104465417232550) (lf 104465417232550)) (node (lf 8255152219) (lf 1112477078017802248) (lf 8255152219) (lf 8255152219)) (node (lf 112434676557187076642734132) (lf 7674638245168773726220) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 33537319477261) (lf 702645114081869848) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362543157) (lf 8855247889082935050268) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329693) (lf 1071941381091909658) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719037) (lf 8781641055673546145818) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 123705863938201) (lf 125354526933016) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228243487) (lf 9150620980841263448104) (lf 4228243487) (lf 4228243487)) (node (lf 8121016361) (lf 1153024870713393212) (lf 8121016361) (lf 8121016361)) (node (lf 141304224686273) (lf 8781641061171104284708) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 14362935382) (lf 1417261) (lf 1417261)) (node (lf 123159329751240) (lf 1080987069293920352) (lf 123159329751240) (lf 123159329751240)) (node (lf 8657969261) (lf 8117414143935113560072) (lf 8657969261) (lf 8657969261))) (node (node (lf 1677910025) (lf 3342701) (lf 1677910025) (lf 1677910025)) (node (lf 132503030849709) (lf 8855211858086892765208) (lf 132503030849709) (lf 132503030849709)) (node (lf 68725718605909) (lf 1112519958971924488) (lf 68725718605909) (lf 68725718605909)) (node (lf 2089207) (lf 9445669791436188024844) (lf 2089207) (lf 2089207))) (node (node (lf 121508719730829) (lf 837756401438113822) (lf 121508719730829) (lf 121508719730829)) (node (lf 4094124059) (lf 9372062967922403770396) (lf 4094124059) (lf 4094124059)) (node (lf 70925010214945) (lf 1112518861070893088) (lf 70925010214945) (lf 70925010214945)) (node (lf 115457138711704186634747998) (lf 6936768493214165762080) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 55528894341157) (lf 138548935098396) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862567473) (lf 963880282963492908) (lf 70922862567473) (lf 70922862567473)) (node (lf 16846266603) (lf 1153057308252569680) (lf 16846266603) (lf 16846266603)) (node (lf 3318163) (lf 8707800048277673082928) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900812294652502150) (lf 3162439) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59926672416781) (lf 138553498501216) (lf 59926672416781) (lf 59926672416781)) (node (lf 761941) (lf 9150548947436481200212) (lf 761941) (lf 761941)) (node (lf 132507191877809) (lf 9445732839631948070920) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 417827) (lf 9150449835259330035736) (lf 417827) (lf 417827)) (node (lf 1008927827197329564) (lf 936825696293617676) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8389615675) (lf 8191075029336124031002) (lf 8389615675) (lf 8389615675))) (node (node (lf 6375596055) (lf 1116988374428614702) (lf 6375596055) (lf 6375596055)) (node (lf 68723570860077) (lf 8855211866882985787432) (lf 68723570860077) (lf 68723570860077)) (node (lf 15504023779) (lf 846773490995847216) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841401) (lf 8781587015776552484896) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8412490009117514285188) (lf 105564391079976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197695665) (lf 8855301942174068244526) (lf 141300197695665) (lf 141300197695665)) (node (lf 132507057873069) (lf 1153052355081388083) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162383) (lf 8781587031169715273788) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2211886) (lf 3293521) (lf 2211886) (lf 2211886)) (node (lf 1062952877965025444) (lf 6420169582758764707864) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5839167513) (lf 9298240002412830916708) (lf 5839167513) (lf 5839167513)) (node (lf 2007219) (lf 6936696424625011425292) (lf 2007219) (lf 2007219))) (node (node (lf 8043618171440365453450) (lf 11275427880) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 93696104730989123072213014) (lf 9371909843336049639448) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025195735) (lf 720660606197432346) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926889558125) (lf 8707655920994969059354) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 35736342749209) (lf 1117024658312331376) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557073053) (lf 1080973873006903336) (lf 106115557073053) (lf 106115557073053)) (node (lf 1099008066820260004) (lf 1153018270220443696) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 116061638510497148659695712) (lf 8707655926492527198244) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 2751782921) (lf 131952938975276) (lf 2751782921) (lf 2751782921)) (node (lf 15302557828) (lf 9297996781644673400884) (lf 15302557828) (lf 15302557828)) (node (lf 62129856897071) (lf 6936669400828223897608) (lf 62129856897071) (lf 62129856897071)) (node (lf 3293467) (lf 8707863116264642429008) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 286739) (lf 3211553) (lf 9445804936808404729936) (lf 286739)) (node (lf 3288670217) (lf 126455514972206) (lf 3288670217) (lf 3288670217)) (node (lf 14027399305) (lf 9150548929844295155764) (lf 14027399305) (lf 14027399305)) (node (lf 132507192090855) (lf 8781343808202534502408) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 221203) (lf 3227993) (lf 221203) (lf 221203)) (node (lf 1433647) (lf 7895909108658213191704) (lf 1433647) (lf 1433647)) (node (lf 6510256153) (lf 9372081028500401651824) (lf 6510256153) (lf 6510256153)) (node (lf 2056403) (lf 8781370831999322030092) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477275) (lf 12886040640) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023609) (lf 9298185917435860516888) (lf 2023609) (lf 2023609)) (node (lf 140202833862815) (lf 806241100657721370) (lf 140202833862815) (lf 140202833862815)) (node (lf 68727329366109) (lf 8191201130125690634266) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 53330676293657) (lf 85772107743256) (lf 53330676293657) (lf 53330676293657)) (node (lf 7084401006900703232156) (lf 9150539916047970631720) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7449927779) (lf 936852088599216188) (lf 7449927779) (lf 7449927779)) (node (lf 141304359002353) (lf 8191201135623248773156) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 2483101701) (lf 2483101701)) (node (lf 3959808045) (lf 131953878499386) (lf 3959808045) (lf 3959808045)) (node (lf 184725470445649) (lf 9150593972437638709312) (lf 184725470445649) (lf 184725470445649)) (node (lf 9372022478413690945710) (lf 8707601867903835865096) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10182981059645553180676) (lf 3342687) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 130854635823270) (lf 6420223625954293252120) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832853203) (lf 936847137911209992) (lf 14832853203) (lf 14832853203)) (node (lf 16980549861) (lf 9445525676248111906828) (lf 16980549861) (lf 16980549861))) (node (node (lf 6241624093) (lf 1080947482781679640) (lf 6241624093) (lf 6241624093)) (node (lf 12416622761) (lf 8265105201110486532124) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329681) (lf 806234503990509600) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104664527037) (lf 8781713113267584204826) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1008911880453079196) (lf 86871887822876) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114341567) (lf 900815594528817196) (lf 17114341567) (lf 17114341567)) (node (lf 1621357445350457384) (lf 999913478498795600) (lf 1621357445350457384) (lf 1621357445350457384)) (node (lf 9482770506747171700960) (lf 8781713118765142343716) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 145138219294724) (lf 3522875) (lf 145138219294724) (lf 145138219294724)) (node (lf 4094009381) (lf 16913072252) (lf 4094009381) (lf 4094009381)) (node (lf 12470404365078758055954) (lf 1080989268317175908) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 62129722499121) (lf 8117504215927661133832) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2214797321) (lf 3342703) (lf 2214797321) (lf 2214797321)) (node (lf 132503030833321) (lf 900815593186639896) (lf 132503030833321) (lf 132503030833321)) (node (lf 12839492374438441811996) (lf 720652909616037900) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1056889) (lf 8707863078881247084556) (lf 1056889) (lf 1056889))) (node (node (lf 990895282651873420) (lf 1116979578335592478) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 855787295844221082) (lf 1035937876062027806) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025113761) (lf 806241101328810020) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304358985951) (lf 8781442900588476366880) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 88255274414894044026257412) (lf 105563719991326) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268288241696) (lf 9150539918246993887276) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129722712165) (lf 1062971569863491678) (lf 62129722712165) (lf 62129722712165)) (node (lf 3211529) (lf 8781641067768174051376) (lf 3211529) (lf 3211529)))) (node (node (node (lf 147336437276676) (lf 3342663) (lf 147336437276676) (lf 147336437276676)) (node (lf 103915728511141) (lf 138553766936676) (lf 103915728511141) (lf 103915728511141)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837136) (lf 6051225687487578062860) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 50031738707987) (lf 3359103) (lf 50031738707987) (lf 50031738707987)) (node (lf 1466515) (lf 1117002668952191000) (lf 1466515) (lf 1466515)) (node (lf 53332690034775) (lf 999876091076919308) (lf 53332690034775) (lf 53332690034775)) (node (lf 16980598971) (lf 6936714446720102334490) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606352326807) (lf 1116998270033264704) (lf 122606352326807) (lf 122606352326807)) (node (lf 95509714816837451367415836) (lf 8486285992607378423848) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1053968771944571042) (lf 1112503468981616688) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 70927023808577) (lf 9445723845626832846880) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 3154452519) (lf 125355600674856) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545760) (lf 1117002670428586030) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507057823917) (lf 6493884492663606050824) (lf 132507057823917) (lf 132507057823917)) (node (lf 3326223) (lf 9445723861019995635772) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 8781713149551467921500) (lf 1204357)) (node (lf 97318121824393) (lf 102266661453876) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794255) (lf 9298239976024551850036) (lf 1794255) (lf 1794255)) (node (lf 132507192058063) (lf 6936696422425988169736) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 945853788618670227) (lf 3539291) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 7449485359) (lf 9297861658262689251352) (lf 7449485359) (lf 7449485359)) (node (lf 1549291054145634328) (lf 630578722608611336) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1728691) (lf 7674584201973245181964) (lf 1728691) (lf 1728691))) (node (node (lf 6241361947) (lf 15033524320) (lf 6241361947) (lf 6241361947)) (node (lf 1564839) (lf 9298275989428408090648) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161194654) (lf 1112503467505221658) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852675792889672658288700) (lf 8117504225823265783834) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10625756967207516225560) (lf 95667712540696) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9298010295745849426076) (lf 8855446054063609479208) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 135255434215590) (lf 1112511166368432188) (lf 135255434215590) (lf 135255434215590)) (node (lf 141304358904033) (lf 8117504231320823922724) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 9463472261) (lf 3309873) (lf 9463472261) (lf 9463472261)) (node (lf 3959808035) (lf 117660629778496) (lf 3959808035) (lf 3959808035)) (node (lf 184725470445649) (lf 9298239982621621616704) (lf 184725470445649) (lf 184725470445649)) (node (lf 62129856946257) (lf 7674638242969750470664) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268893319) (lf 3228009) (lf 10268893319) (lf 10268893319)) (node (lf 62126769446959) (lf 8486258962213521129496) (lf 62126769446959) (lf 62126769446959)) (node (lf 16846151899) (lf 1112510063367127048) (lf 16846151899) (lf 16846151899)) (node (lf 16443547829) (lf 8707709956493916209164) (lf 16443547829) (lf 16443547829))) (node (node (lf 121506840682651) (lf 864776899690758172) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526425) (lf 8855446047466539712540) (lf 12953526425) (lf 12953526425)) (node (lf 6510321697) (lf 846775146974248992) (lf 6510321697) (lf 6510321697)) (node (lf 9445872513900345131196) (lf 6936714450018637217824) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 303139) (lf 102265050841116) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 6862999537914772619308) (lf 12819226783) (lf 12819226783)) (node (lf 1925227) (lf 1062963869255565392) (lf 1925227) (lf 1925227)) (node (lf 9482770504547611443392) (lf 8117414165925346115632) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 110512261111943) (lf 3326269) (lf 110512261111943) (lf 110512261111943)) (node (lf 7315365933) (lf 136353669906516) (lf 7315365933) (lf 7315365933)) (node (lf 14698602707) (lf 1135033563357347942) (lf 14698602707) (lf 14698602707)) (node (lf 70926083956785) (lf 9445669789237164769288) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 101715631349897) (lf 3424627) (lf 101715631349897) (lf 101715631349897)) (node (lf 8855301943827497320616) (lf 900818891721572376) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103053766869) (lf 806234502648332300) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315284664) (lf 9445795892225754628108) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52229017165851) (lf 954855489308098600) (lf 52229017165851) (lf 52229017165851)) (node (lf 1126004372998078618) (lf 9371909846634584522782) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345474209) (lf 1112503468176310308) (lf 141302345474209) (lf 141302345474209)) (node (lf 140203773386943) (lf 8191201133424225517600) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125905692565667) (lf 136350046027806) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197744817) (lf 8486529189186280128556) (lf 141300197744817) (lf 141300197744817)) (node (lf 68727060930605) (lf 1112519964743286878) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326217) (lf 9445732861622180626480) (lf 3326217) (lf 3326217)))) (node (node (node (lf 774704907278172292) (lf 3260747) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304812916909) (lf 138554572243056) (lf 130304812916909) (lf 130304812916909)) (node (lf 6376054867) (lf 9150612004428334268512) (lf 6376054867) (lf 6376054867)) (node (lf 1153054011731607728) (lf 8117261023746805940236) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10404369013426366930962) (lf 3539327) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 7852236853) (lf 8855392002071987912728) (lf 7852236853) (lf 7852236853)) (node (lf 53332690001951) (lf 1062926485860220940) (lf 53332690001951) (lf 53332690001951)) (node (lf 16846250171) (lf 8707601877799440515098) (lf 16846250171) (lf 16846250171))) (node (node (lf 999903581619609754) (lf 1080980468130512980) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 106115557187741) (lf 9297969753449839362088) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693605) (lf 1112511165563125808) (lf 7315693605) (lf 7315693605)) (node (lf 70926889590897) (lf 8781713116566119088160) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 11342766215) (lf 138549740404776) (lf 11342766215) (lf 11342766215)) (node (lf 15369674953) (lf 9150620984139798331438) (lf 15369674953) (lf 15369674953)) (node (lf 1080994218402152620) (lf 8190984947447971807240) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3277077) (lf 8781713131959281877052) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 9445795937305731367006) (lf 1335431)) (node (lf 101716705222793) (lf 125356405981236) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794187) (lf 8855446063959214129210) (lf 1794187) (lf 1794187)) (node (lf 140203773485231) (lf 8707583853505326350344) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5704491033) (lf 3277149) (lf 5704491033) (lf 5704491033)) (node (lf 7449468967) (lf 6862900447727854010392) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 720650710592782344) (lf 1794139) (lf 1794139)) (node (lf 8389566565) (lf 8781388846397831544844) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214830093) (lf 16644137080) (lf 2214830093) (lf 2214830093)) (node (lf 2023591) (lf 7895981168451274506268) (lf 2023591) (lf 2023591)) (node (lf 1843297) (lf 1112511164086730778) (lf 1843297) (lf 1843297)) (node (lf 139105067180221) (lf 9445669799132769419290) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 123705863954589) (lf 13423018008) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592287) (lf 8855464068462118993960) (lf 4362592287) (lf 4362592287)) (node (lf 6913040425) (lf 1112518862949941308) (lf 6913040425) (lf 6913040425)) (node (lf 141304224751841) (lf 9445669804630327558180) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1155205) (lf 3522869) (lf 1155205) (lf 1155205)) (node (lf 1342130966160048162) (lf 136352327729216) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 132506252353743) (lf 1080981571735781462) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584210993) (lf 8781442887394336833544) (lf 7584210993) (lf 7584210993))) (node (node (lf 14429708439) (lf 3244397) (lf 14429708439) (lf 14429708439)) (node (lf 11216124835161333678124) (lf 7822194189957278826520) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9224371956933029675162) (lf 1112518859460280328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974951) (lf 8191291194421656813580) (lf 974951) (lf 974951))) (node (node (lf 103914654638221) (lf 1080949681804935196) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622809) (lf 9298239962830412316700) (lf 16711622809) (lf 16711622809)) (node (lf 8657838161) (lf 999897534305124384) (lf 8657838161) (lf 8657838161)) (node (lf 9445872510601273245884) (lf 8707601881097975398432) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1017911383462019235) (lf 117658213859356) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 35738356162593) (lf 7084387488397454164012) (lf 35738356162593) (lf 35738356162593)) (node (lf 1007723) (lf 1071971068510322768) (lf 1007723) (lf 1007723)) (node (lf 3227907) (lf 9445579739234849751088) (lf 3227907) (lf 3227907)))) (node (node (node (lf 900803497552822404) (lf 3440961) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926672416805) (lf 125359358771296) (lf 59926672416805) (lf 59926672416805)) (node (lf 6241820755) (lf 1144050658216755320) (lf 6241820755) (lf 6241820755)) (node (lf 132507192107185) (lf 9445723832432693313544) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101165338640520) (lf 3252619) (lf 101165338640520) (lf 101165338640520)) (node (lf 1080969475564863656) (lf 7084387477402337886232) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 139103322218653) (lf 846775145632071692) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523849851) (lf 6936696432321592819738) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080595991) (lf 109962706640940) (lf 2080595991) (lf 2080595991)) (node (lf 33539064504365) (lf 8264916056523206393896) (lf 33539064504365) (lf 33539064504365)) (node (lf 1153045214564941984) (lf 1071946878650048548) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445881518900173848766) (lf 8117504229121800667168) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 125905424130181) (lf 95668786282536) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197728433) (lf 9297969756748374245422) (lf 141300197728433) (lf 141300197728433)) (node (lf 13429788191944845590572) (lf 1112519965682810988) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3260685) (lf 8117504244514963456060) (lf 3260685) (lf 3260685)))) (node (node (node (lf 774704907278172292) (lf 3211601) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739076749) (lf 139654889193596) (lf 130303739076749) (lf 130303739076749)) (node (lf 135254830145686) (lf 8855473108646722584676) (lf 135254830145686) (lf 135254830145686)) (node (lf 2056437) (lf 9445426597056309575692) (lf 2056437) (lf 2056437))) (node (node (lf 6862900449933387776138) (lf 10201686040) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1098981675520925874) (lf 8265105198911463276568) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12913288357932669026390) (lf 1071933685114978316) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 70926889607261) (lf 7674638252865355120666) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 18144022470681) (lf 1135030260728823904) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021021) (lf 9371810772940340330536) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443613413) (lf 1112518862144634928) (lf 16443613413) (lf 16443613413)) (node (lf 70926621089889) (lf 7674638258362913259556) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 15503515783) (lf 117659287601196) (lf 15503515783) (lf 15503515783)) (node (lf 14228717700) (lf 8264979113515059462196) (lf 14228717700) (lf 14228717700)) (node (lf 1957999) (lf 5903651732698609958920) (lf 1957999) (lf 1957999)) (node (lf 3195163) (lf 8707854109065387671632) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 729663413244969092) (lf 3244331) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 828755251310133384) (lf 105565599039546) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16040730831) (lf 1080973874617516096) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762366017710) (lf 6936714436824497684488) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10182981046451145162756) (lf 3211615) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1071961176731410598) (lf 7895918115857467949080) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241869851) (lf 806234502379896840) (lf 6241869851) (lf 6241869851)) (node (lf 16980582645) (lf 8117360102938608271372) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129505521677) (lf 711652313336627224) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543145) (lf 9150395794262824747036) (lf 4362543145) (lf 4362543145)) (node (lf 53332690051105) (lf 1071955127940530202) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224653533) (lf 9445723842328297963546) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 123708011454621) (lf 131951596797976) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341855) (lf 9150666016837537234984) (lf 8523341855) (lf 8523341855)) (node (lf 8121098341) (lf 1153057306910392380) (lf 8121098341) (lf 8121098341)) (node (lf 141304224555201) (lf 9445723847825856102436) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 91269532549255) (lf 3506487) (lf 91269532549255) (lf 91269532549255)) (node (lf 3288703013) (lf 15034024032) (lf 3288703013) (lf 3288703013)) (node (lf 131955422773448) (lf 1117015866312949856) (lf 131955422773448) (lf 131955422773448)) (node (lf 7584194641) (lf 8191201120230085984264) (lf 7584194641) (lf 7584194641))) (node (node (lf 1677910025) (lf 3162479) (lf 1677910025) (lf 1677910025)) (node (lf 106114751783081) (lf 9150359763266782461976) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839492374438441861204) (lf 1153019920025387016) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023655) (lf 8191345237617185357836) (lf 2023655) (lf 2023655))) (node (node (lf 846764701413228684) (lf 864777999202385950) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8254873627) (lf 9372080982320913285148) (lf 8254873627) (lf 8254873627)) (node (lf 123710025212113) (lf 1071944679626792992) (lf 123710025212113) (lf 123710025212113)) (node (lf 115457138711704186634747966) (lf 7674638256163890004000) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 88253503491431971867082756) (lf 139648446742556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862567457) (lf 1026930677746794540) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040943843) (lf 999920075568562268) (lf 16040943843) (lf 16040943843)) (node (lf 3326211) (lf 8781587024572645507120) (lf 3326211) (lf 3326211)))) (node (node (node (lf 900812294652502148) (lf 3211591) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33538124849165) (lf 139653010145376) (lf 33538124849165) (lf 33538124849165)) (node (lf 958549) (lf 8855446078252865290324) (lf 958549) (lf 958549)) (node (lf 141303419347153) (lf 8781713103371979554824) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 32437673631771) (lf 3375485) (lf 32437673631771) (lf 32437673631771)) (node (lf 417811) (lf 9298023787849274884120) (lf 417811) (lf 417811)) (node (lf 1135030266232520860) (lf 1112503466565697548) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8523833403) (lf 8707583863400931000346) (lf 8523833403) (lf 8523833403))) (node (node (lf 86441664369572614550798358) (lf 1008908580441292858) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860061) (lf 9150359772062875484200) (lf 68723570860061) (lf 68723570860061)) (node (lf 15772459235) (lf 846775148047990832) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841393) (lf 9445669802431304302624) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 8412526037914533249156) (lf 13423149096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197695649) (lf 9298023799943902789678) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104127639781) (lf 1153052358504087662) (lf 139104127639781) (lf 139104127639781)) (node (lf 3211535) (lf 9445669817824467091516) (lf 3211535) (lf 3211535)))) (node (node (node (lf 18119770142) (lf 3342673) (lf 18119770142) (lf 18119770142)) (node (lf 1062946280693858444) (lf 6641530511643681980440) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120967255) (lf 9372063007504822370404) (lf 8120967255) (lf 8120967255)) (node (lf 2023651) (lf 7674566187574735667212) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539877081226) (lf 11543863340) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515699) (lf 8412724187497681911832) (lf 1515699) (lf 1515699)) (node (lf 140202833862875) (lf 806232304564568090) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889558109) (lf 8781442897289941483546) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 53328528793625) (lf 1135039056821846128) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472877) (lf 1117002670025932840) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892455) (lf 1153019922709741616) (lf 1892455) (lf 1892455)) (node (lf 116061638510497148122693696) (lf 8781442902787499622436) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 26940786647049) (lf 138550008840236) (lf 26940786647049) (lf 26940786647049)) (node (lf 21878325334) (lf 8265006135112823734324) (lf 21878325334) (lf 21878325334)) (node (lf 69826438291503) (lf 7674539163777948139528) (lf 69826438291503) (lf 69826438291503)) (node (lf 3326235) (lf 8781650092559614853200) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 141839281831940) (lf 3244321) (lf 8707863122861712195676) (lf 141839281831940)) (node (lf 3825541129) (lf 131953073193006) (lf 3825541129) (lf 3825541129)) (node (lf 13960290440) (lf 9298122882434240004148) (lf 13960290440) (lf 13960290440)) (node (lf 140203907735787) (lf 9445426594857286320136) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 679955) (lf 3277145) (lf 679955) (lf 679955)) (node (lf 401455) (lf 8264843990133075312664) (lf 401455) (lf 401455)) (node (lf 8120868889) (lf 135805658841139) (lf 8120868889) (lf 8120868889)) (node (lf 2056371) (lf 9445453618654073847820) (lf 2056371) (lf 2056371))) (node (node (lf 51129505521691) (lf 1638539) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564851) (lf 9150620972045170425880) (lf 1564851) (lf 1564851)) (node (lf 140202699579551) (lf 1112485875318915098) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727329366077) (lf 8707709964190497603610) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10625612834976808796184) (lf 86871619387416) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808194401697964) (lf 8265105207707556298792) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407143526567) (lf 936852084572684348) (lf 131407143526567) (lf 131407143526567)) (node (lf 141304359002337) (lf 8707709969688055742500) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 106501) (lf 3211569) (lf 106501) (lf 106501)) (node (lf 7181033517) (lf 136351925076026) (lf 7181033517) (lf 7181033517)) (node (lf 22549364817) (lf 9298167925027583557696) (lf 22549364817) (lf 22549364817)) (node (lf 1974385) (lf 8781388844198808289288) (lf 1974385) (lf 1974385))) (node (node (lf 5838725143) (lf 3514795) (lf 5838725143) (lf 5838725143)) (node (lf 1450033) (lf 7084306412609045069848) (lf 1450033) (lf 1450033)) (node (lf 16846135515) (lf 936823497270362120) (lf 16846135515) (lf 16846135515)) (node (lf 16980549845) (lf 7674692288364302270476) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384569869) (lf 1116976279800709144) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416622745) (lf 8412679153700431380508) (lf 12416622745) (lf 12416622745)) (node (lf 53332689952801) (lf 1112479278651703328) (lf 53332689952801) (lf 53332689952801)) (node (lf 139104664395965) (lf 9445795899922336022554) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1008911880453079192) (lf 92369446043676) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325103) (lf 8486285994806401679404) (lf 12819325103) (lf 12819325103)) (node (lf 1621361843396968488) (lf 999913474472263760) (lf 1621361843396968488) (lf 1621361843396968488)) (node (lf 9482770506747171700928) (lf 9445795905419894161444) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1188972293469052932) (lf 3178813) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 3020201997) (lf 17047289982) (lf 3020201997) (lf 3020201997)) (node (lf 14430150867) (lf 1117018065336205412) (lf 14430150867) (lf 14430150867)) (node (lf 8657969233) (lf 8191291192222633558024) (lf 8657969233) (lf 8657969233))) (node (node (lf 3825475609) (lf 3408241) (lf 3825475609) (lf 3825475609)) (node (lf 132504104607917) (lf 9150368770466037219352) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709890978005) (lf 806232303625043980) (lf 123709890978005) (lf 123709890978005)) (node (lf 991289) (lf 8781650055176219508748) (lf 991289) (lf 991289))) (node (node (lf 990895282853224588) (lf 1134993976845107230) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1126004373065261234) (lf 1117002669354844190) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 141302345490593) (lf 846775147242684452) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358887647) (lf 9445525687243228184608) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88255274414894044227608580) (lf 13423067166) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 96718788228421268019740704) (lf 8855401020266358947884) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 68727060930667) (lf 1112518865231642718) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227913) (lf 9445723854422925869104) (lf 3227913) (lf 3227913)))) (node (node (node (lf 147337511018500) (lf 3162443) (lf 147337511018500) (lf 147337511018500)) (node (lf 97318390243469) (lf 131956831289446) (lf 97318390243469) (lf 97318390243469)) (node (lf 712787) (lf 9298239994716249522262) (lf 712787) (lf 712787)) (node (lf 1153054011731837104) (lf 6493947545257412608012) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10404224882845128286226) (lf 3383707) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1482805) (lf 1135017067461705752) (lf 1482805) (lf 1482805)) (node (lf 69825498701915) (lf 1112511163147206668) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114816747) (lf 7674584209669826576410) (lf 17114816747) (lf 17114816747))) (node (node (lf 122608365609119) (lf 1135012668542779456) (lf 122608365609119) (lf 122608365609119)) (node (lf 95509714830349899516968988) (lf 9150368779262130241576) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1876069) (lf 990890336124108848) (lf 1876069) (lf 1876069)) (node (lf 70927023743073) (lf 8707863089876363362336) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 6912598055) (lf 126455112319016) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595480224) (lf 8486529190285791756334) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139104396091565) (lf 6936606350433440595976) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178773) (lf 8707863105269526151228) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 9445795936206219739228) (lf 1335429)) (node (lf 101716705222821) (lf 105565196386356) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925327) (lf 9298276004821570879540) (lf 1925327) (lf 1925327)) (node (lf 140203907735759) (lf 7674566185375712411656) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1946361875) (lf 3178845) (lf 1946361875) (lf 1946361875)) (node (lf 385063) (lf 6346391613663047041048) (lf 385063) (lf 385063)) (node (lf 1549304248285167640) (lf 1112466082901360648) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 9224480056518695862450) (lf 8117306059743079727116) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537051025421) (lf 15301959780) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564823) (lf 9372062965723380514840) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161129118) (lf 990890334647713818) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224768221) (lf 8191291202118238208026) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10625756967207516209176) (lf 98966247473176) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808193998979228) (lf 9150593959243499175976) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 135255904018598) (lf 1062952873400696883) (lf 135255904018598) (lf 135255904018598)) (node (lf 141304358904001) (lf 8191291207615796346916) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11074084997) (lf 3326257) (lf 11074084997) (lf 11074084997)) (node (lf 7181033507) (lf 123158187999296) (lf 7181033507) (lf 7181033507)) (node (lf 184725470445649) (lf 9298276011418640646208) (lf 184725470445649) (lf 184725470445649)) (node (lf 62129856946225) (lf 8117360100739585015816) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14429659287) (lf 3309929) (lf 14429659287) (lf 14429659287)) (node (lf 62126769446953) (lf 9150341748868272947224) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967070875) (lf 1112511162878771208) (lf 14967070875) (lf 14967070875)) (node (lf 16443416757) (lf 8781496932788888633356) (lf 16443416757) (lf 16443416757))) (node (node (lf 103914386186381) (lf 109961632899100) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711688377) (lf 9150593952646429409308) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313297) (lf 936847139521822752) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345000124) (lf 7674584212968361459744) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11208532131) (lf 105563585773596) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 7084360466799689891884) (lf 17114325167) (lf 17114325167)) (node (lf 7449976939) (lf 1112518864292118608) (lf 7449976939) (lf 7449976939)) (node (lf 9482761497348356702400) (lf 8191201142220318539824) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 110511187370117) (lf 3350935) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315234829) (lf 138552693194836) (lf 7315234829) (lf 7315234829)) (node (lf 14430134419) (lf 1117024662405972080) (lf 14430134419) (lf 14430134419)) (node (lf 111225898279995991998988336) (lf 8191345235418162102280) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 828750302635278472) (lf 3506547) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1080961229026328744) (lf 7822230218754297856024) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 121510733455517) (lf 1112479277309526028) (lf 121510733455517) (lf 121510733455517)) (node (lf 136905708437688) (lf 9445804899425009385484) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2214846487) (lf 1008898684836642856) (lf 2214846487) (lf 2214846487)) (node (lf 1548349) (lf 9150593953745941037086) (lf 1548349) (lf 1548349)) (node (lf 141302345375905) (lf 1112510065246175268) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445881521099734106334) (lf 8707709967489032486944) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517413531813) (lf 138549069316126) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197744801) (lf 8855464070661142249516) (lf 141300197744801) (lf 141300197744801)) (node (lf 13429788193594314408036) (lf 1153043562411065438) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178765) (lf 8781713125362212110384) (lf 3178765) (lf 3178765)))) (node (node (node (lf 85771370446980) (lf 3293515) (lf 85771370446980) (lf 85771370446980)) (node (lf 130304007577741) (lf 139654083887216) (lf 130304007577741) (lf 130304007577741)) (node (lf 135254830145746) (lf 9150666047623862812768) (lf 135254830145746) (lf 135254830145746)) (node (lf 1153054011597390000) (lf 8191048000041778364428) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10404369013426501148690) (lf 3178881) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 93091568025198314593337380) (lf 9150539907251877609496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825498701855) (lf 1112518859728715788) (lf 69825498701855) (lf 69825498701855)) (node (lf 16846119099) (lf 8781388854094412939290) (lf 16846119099) (lf 16846119099))) (node (node (lf 999903581619609750) (lf 1008923973604081750) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 139101174472891) (lf 900822191330246696) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564517) (lf 1062946276330856496) (lf 7852564517) (lf 7852564517)) (node (lf 70926889590849) (lf 9445795903220870905888) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15503532199) (lf 95669054717996) (lf 15503532199) (lf 15503532199)) (node (lf 14295834757) (lf 9371981913024715604014) (lf 14295834757) (lf 14295834757)) (node (lf 1135039063399415980) (lf 8707493781512778776584) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3293461) (lf 9445795918614033694780) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 9445804944504986124382) (lf 1204363)) (node (lf 6789194545579406164104) (lf 131953475846196) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925259) (lf 9298167921729048674362) (lf 1925259) (lf 1925259)) (node (lf 140203773452495) (lf 8781370829800298774536) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5704687641) (lf 3293533) (lf 5704687641) (lf 5704687641)) (node (lf 131403519221927) (lf 7084261376612771282968) (lf 131403519221927) (lf 131403519221927)) (node (lf 6376104027) (lf 806232303356608520) (lf 6376104027) (lf 6376104027)) (node (lf 8389566549) (lf 9445471633052583362572) (lf 8389566549) (lf 8389566549))) (node (node (lf 4093911069) (lf 16912572540) (lf 4093911069) (lf 4093911069)) (node (lf 2023575) (lf 8855220867485170778140) (lf 2023575) (lf 2023575)) (node (lf 6510338141) (lf 1062947928685772826) (lf 6510338141) (lf 6510338141)) (node (lf 139105067049149) (lf 8191345245313766752282) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 106113677910169) (lf 116558433779736) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523358271) (lf 9150611973642008690728) (lf 8523358271) (lf 8523358271)) (node (lf 8121098343) (lf 1071960072789655603) (lf 8121098343) (lf 8121098343)) (node (lf 141304224751809) (lf 8191345250811324891172) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1351813) (lf 3359031) (lf 1351813) (lf 1351813)) (node (lf 1342130966965370924) (lf 138551351017536) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 132506252353737) (lf 1117010368754810966) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084202545) (lf 9445525674049088651272) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14429642887) (lf 3260781) (lf 14429642887) (lf 14429642887)) (node (lf 11216124835161333661736) (lf 8264916047727113371672) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1810525) (lf 1071931485487259656) (lf 1810525) (lf 1810525)) (node (lf 974935) (lf 8707800028486463782924) (lf 974935) (lf 974935))) (node (node (lf 121506840682637) (lf 1116978478823964700) (lf 121506840682637) (lf 121506840682637)) (node (lf 9150449853405299277976) (lf 9372026939125384740892) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510223393) (lf 1112511164489383968) (lf 6510223393) (lf 6510223393)) (node (lf 2089087) (lf 8781388857392947822624) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 123155772080156) (lf 1351717) (lf 1351717)) (node (lf 35738222010401) (lf 9297996777246626889772) (lf 35738222010401) (lf 35738222010401)) (node (lf 16040960235) (lf 1112519963803762768) (lf 16040960235) (lf 16040960235)) (node (lf 3260675) (lf 8117504237917893689392) (lf 3260675) (lf 3260675)))) (node (node (node (lf 900812293645844612) (lf 3522881) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538393350157) (lf 131956428636256) (lf 33538393350157) (lf 33538393350157)) (node (lf 6241820755) (lf 8265105231896812109908) (lf 6241820755) (lf 6241820755)) (node (lf 141303419363537) (lf 8707863076682223829000) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 828750302635278472) (lf 3449251) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 434227) (lf 9150422813661565763608) (lf 434227) (lf 434227)) (node (lf 139103053717661) (lf 936825693676134412) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389615723) (lf 7674566195271317061658) (lf 8389615723) (lf 8389615723))) (node (node (lf 4228112411) (lf 1080958477897957420) (lf 4228112411) (lf 4228112411)) (node (lf 33539064504349) (lf 8412490009113151242280) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564843680) (lf 1071955128611618852) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9408965512754617893054) (lf 8191291205416773091360) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6641602578041397330052) (lf 98967321215016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197728417) (lf 9297996778346138517550) (lf 141300197728417) (lf 141300197728417)) (node (lf 13429788193594314358828) (lf 1153051258992459884) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3293453) (lf 8191291220809935880252) (lf 3293453) (lf 3293453)))) (node (node (node (lf 18119770142) (lf 3244369) (lf 18119770142) (lf 18119770142)) (node (lf 130304812884109) (lf 5829873772398985314328) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510272597) (lf 9150621013826612281444) (lf 6510272597) (lf 6510272597)) (node (lf 2007267) (lf 6051252709085342334988) (lf 2007267) (lf 2007267))) (node (node (lf 8043492070650799079562) (lf 10470121500) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1098979476296319140) (lf 9150548914451132366872) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12913153249393756520478) (lf 1112519959240359948) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 68727732019293) (lf 8117360110635189665818) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 35736342749213) (lf 1144037459983581280) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557138605) (lf 1026930677478359080) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906676901) (lf 1071953475719815216) (lf 15906676901) (lf 15906676901)) (node (lf 70926621089857) (lf 8117360116132747804708) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 8486285992611741450374) (lf 123156845821996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15302459524) (lf 8855274923874838855732) (lf 15302459524) (lf 15302459524)) (node (lf 62129856929895) (lf 6051225685288554807304) (lf 62129856929895) (lf 62129856929895)) (node (lf 3244315) (lf 8781641085360360095824) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1089541) (lf 3260715) (lf 1089541) (lf 1089541)) (node (lf 828759099802173576) (lf 13423296570) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 16040845519) (lf 1117002671636545600) (lf 16040845519) (lf 16040845519)) (node (lf 8855513644349823500462) (lf 7674584199774221926408) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981059645553180690) (lf 3244383) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 130853696299174) (lf 8264852997332330070040) (lf 130853696299174) (lf 130853696299174)) (node (lf 6376087579) (lf 806241099449761800) (lf 6376087579) (lf 6376087579)) (node (lf 16712114405) (lf 8191147079233580695564) (lf 16712114405) (lf 16712114405))) (node (node (lf 51131384602653) (lf 864774700667502616) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543129) (lf 963880281889751068) (lf 4362543129) (lf 4362543129)) (node (lf 6510338129) (lf 1112519960179884058) (lf 6510338129) (lf 6510338129)) (node (lf 141304224653501) (lf 8707863086577828479002) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 864779649745649816) (lf 136349643374616) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575611) (lf 9298275998224501112872) (lf 12953575611) (lf 12953575611)) (node (lf 7584129065) (lf 990906279244038224) (lf 7584129065) (lf 7584129065)) (node (lf 141303956250849) (lf 8707863092075386617892) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1122313) (lf 3522871) (lf 1122313) (lf 1122313)) (node (lf 4094042157) (lf 15436677222) (lf 4094042157) (lf 4094042157)) (node (lf 131956429430990) (lf 1135030264822464608) (lf 131956429430990) (lf 131956429430990)) (node (lf 7584194609) (lf 8707709954294892953608) (lf 7584194609) (lf 7584194609))) (node (node (lf 2214797321) (lf 3211631) (lf 2214797321) (lf 2214797321)) (node (lf 132503030849705) (lf 9297933715856727310360) (lf 132503030849705) (lf 132503030849705)) (node (lf 12839366271999406669852) (lf 693631311851765772) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023639) (lf 8707854071681992327180) (lf 2023639) (lf 2023639))) (node (node (lf 990879889489084556) (lf 109961767116830) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 94905178124558541550665754) (lf 6862999530218191224862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345490653) (lf 1071955128343183392) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711704186634616894) (lf 8117360113933724549152) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88255274414894044227608610) (lf 94568603549726) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 70922862534689) (lf 1080973873275338796) (lf 70922862534689) (lf 70922862534689)) (node (lf 16846282987) (lf 1062970470351863900) (lf 16846282987) (lf 16846282987)) (node (lf 3547567) (lf 9445669811227397324848) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155211) (lf 3227975) (lf 1155211) (lf 1155211)) (node (lf 59927477723173) (lf 126459138850916) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832804051) (lf 9150593983432754987092) (lf 14832804051) (lf 14832804051)) (node (lf 141303419347121) (lf 9445795890026731372552) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 50031738724379) (lf 3391869) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482931) (lf 963880281621315608) (lf 1482931) (lf 1482931)) (node (lf 1135028616763703452) (lf 990890333708189708) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17114833147) (lf 8781370839695903424538) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357615255) (lf 1116994971498381370) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311925) (lf 9371720700947792756776) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789603) (lf 846773494955343920) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841345) (lf 8191345248612301635616) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8412526040113556504708) (lf 116559507521576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197630113) (lf 963880283097710638) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307900350637) (lf 5682227753418909384712) (lf 130307900350637) (lf 130307900350637)) (node (lf 3244303) (lf 8191345264005464424508) (lf 3244303) (lf 3244303)))) (node (node (node (lf 18119770142) (lf 3342675) (lf 18119770142) (lf 18119770142)) (node (lf 1062952877965025420) (lf 7084252369413516525592) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6510272537) (lf 9150666050922397696102) (lf 6510272537) (lf 6510272537)) (node (lf 2023635) (lf 8117288045344570212364) (lf 2023635) (lf 2023635))) (node (node (lf 1286173) (lf 11678081070) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 8855446045267516456984) (lf 1564857) (lf 1564857)) (node (lf 140202833862871) (lf 720660610760835098) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889492573) (lf 9445525683944693301274) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 53330676293663) (lf 1135043454868357240) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472861) (lf 1135017068535447592) (lf 139101174472861) (lf 139101174472861)) (node (lf 843875) (lf 1153018270221000752) (lf 843875) (lf 843875)) (node (lf 116061638510494949099438144) (lf 9445525689442251440164) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 3288670245) (lf 105564793733166) (lf 3288670245) (lf 3288670245)) (node (lf 2670678) (lf 8855301945472603127860) (lf 2670678) (lf 2670678)) (node (lf 13503584177088541573222) (lf 8117261021547782684680) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3440927) (lf 9445732879214366670928) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p40893 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x240c1ae82d901ba0cfa87ac34f0e1a1c2c2e688fd06f60dac47b8903020e43ce16c833ea1e306040b9806102d61404878890b120a0e8c3d08169122a02ac24088f4a1e305cc0c0873b1209439e03090d586060bfc0b4473b80c21cea0c0c173030205543af90d5216e246286ad0e711f106063ac90e721aa05cc030805f11f242dc0b584e312321acc36a90ef072e1cfc47a88e503020c7c47388f710a2050c1a783c2a1df01840b990ed815605a4875c2ff01a543a608181071d39439e86a83b302e6018402f8149027e425a872c8330785438e21b8906a1ab4354871853f02aa05ec3af876f1232245435d8b80a1c7435486fc8f921b701840a9814b1df143560b98061216e05ac29f81550ebe2462868c49f02b203a241ac139120a23d4196901f0e830c3c1f443c7833a0f9a19ec7cf11b21fcc0f1c08501d10556030805f02aa23e419e90d511ee065409f815511f20cf403090d511ee06540b5850112163604269890908f211ec48a8b8111e9055e82488b082ab018477f81591f9a052c7a3815502ae35fc02f8ea51af620d42a08fc7022223dc0cd819d11ea241418f83c710aa214446b88e71076239417d81e3051e23fc14f829b0bea0ebc3a08918906b018477f81591f9a052c7a3814900be3a9420a841121aa436c287890d106a240c19d8fb502723f1c01380650fb2213c43890d111fe184421f90dea1a3038c86850df8a523efa19ec06121be0cf4482873b87460fa41818168867b435486f8f4711ee01840b584e31afe3bfc20a84110a0e24642848397016a05a41d483ad120623fc19e833b0526089439d8fb511fa23941c088e71202214480d50dfa1b6064486f50e181d240b43e750df9b02243447a8489090a245448486a10d91437605a90d8a1b7435447b50d9888e11ca86bc02700c943560308eff00be042475250d390be23543ef50d18462102a42bc85710b2238a283c17300c2006400580110822433c0b58507076205a45c1890d030a23d2867c8f902fe24320bdc8f902f623d2420c8e7108124760bf891ca19b05ec0c28942925325d40c28928a1970eb414d50c989aa425e47b909711f1431e030805f1d02056473150c5920a24543b28918857b0e840f582bd05351b2e35c86ca8c6f193432186372001430e35c86cca1831a942f1872aa17f1a1439750bd875e187a851c6a5214542a63bc890492e742a44b950b18d520bda854d0a9216142d60928e6c906b0eac85a47bf8f7e20d285dc9050eee244a84bc177120925f626a819d00c2017c84b48538d7a214a4b1c97d0ede1db44b1497d92fa1ddc4b350b98eda245a85bc0610a0a05aa85ac06121670b84375834ca16325a43bc8976a15f1bac3a850ad8d4a1cba855c17d12790be616f82f8a1531d8c3b289608c23184414f434580c20b841a250a78dbe1cb2852c5e503b9428e2f1872c82db02ac1d8816882d705ac187816ca1430434731509f831242763e8909b91b620121a2c39f0689232635c86a306521b2a3e0c7c1119219c2429c55b0b1920ce42988e1106542663758752a12f0dfc0a1509580c2017c09f434985c20d22849c2e10d761bac34742f785be0bda848c24704923a824c0c97f13021d7c4b243498dd60d22847cf7b049e3a22846c24f0b62174a150c6df0ea10a7e14f830d0541422e05480d489072af42418ab48fdb23043f64735895203da179c2df05e51cc639a86750e61422635c869f1709421e3528733210b1a0c2bd4b7585c20d12199c6b90665253e3538732929b253c4a8848312992dce1c983c7106f0bec41b8850961f1ae458743eb8d7a07c42b1858a81b319d4342846281a3036418180d087cf0fac17f83e696e32dd45b8876316e5420e38e87af09b20cce19986a10d9d320e17f830d043930ae6158c810ebe320a840c137006a01ba83fc791074a1d4a83ec331043d22be019906a832f0cb40cb80d68f771eec457407180be09d40198070a0f700d41fb50778d7241da83cc05f006a01c283bc3330da125ce4c089730ed625925c7c26700e12e1e3a385430c42104c284422183de163a10dc21b060208825c2c3330d9d2e0e05580a90a162bde20a801c95eb2bd45778af708ee2c025c0c3350da12c3e19a86ce95f72bec5c58b8f08ee2e1257dcafb170e11e45c14afb88fa120c5c04af595d22bd423c8aea95d311f42418ae895e72c3c57d847915e541d60f9855b0b1541ce34f86c8a0e300a4129906f80ce0acc836c7d111b6209a835c05f00e141a646c8818a0cf1f5444ac8c111294196012906384060112410c7bb10414186330843e902b228c40a505f883a0a9282ec6530b6e17b240dc8db1035416e146807aa0b301ec814d0291035415e2578418a0ab106c2aa502580524094033505383fa0112828c5b3051208d2366c69d0d99413e1988218a09b2384465504b901a412646c885aa08f203c822c8db0f89410e31785d0a08316c42e8503f85f620c441bc8e7106d40f61088056a07702fc0c45039903223643e750378ca640d620e843ca0671f3c818c8d90fb540be0658318a05b23643f9502b8fea40a646d87dca04f22e445187d6a04b0704811c7d3102323544085021883e188a1a4c3ab069907561d586eb0691072e0e581d50039407e196819901a531fe5ce8c7f0b3e2e6a5cec5910b2a2e7280ec591189d406e18d83510785) (ReplayFast.packedGroup 6 0x19c83682b697232e7c5c887631741460e1d1918302dd07260e48218a31b1f4446d87c5231545e6010917900cd462e0628042a313462408d8105023e39b28c4d189024e044c73151899cfe043c76c5187947228bc3b18a34a30b14cc260518386060f828c0c7010e123d928bfc7f3013a23643f3517d87720ad28bdc52b098145e63e888db0f8a43da8bbc3bb06c545d609081251d6520be427882ea2e7111c34748cb919619c28b8c33b1e2945be00a81da9003229c400516d820a39aa45cc7010ba622e445187d722a945ae2b385d0a2d323043e451678a2a459622d84bea2c702ac4b051618182063a8afd10110e945762b3915b88a60fea8acc8b311b621d28abd0df00cd24762a1891ca2ab04840345153810a4546023809d229f1f143f4c8db0fd14536202895aa2970c3c1f04049840a008c02487c7856e1f1c46a8828a293118422f9130832f02ac0cb5147818245163ea9103031d450e01b83faa2831364230913f88be44ca86ec6bf21b944f6060809c88e7142435f80b508e51fae46a87eaa27702140764acb95960d6456a5139818644de0118048868f0b841a351358fe6236440148dd89462372405c84f101544ce8988418a1b31afc86c51318b7e16f4347512f8772062a589c27f162544b612185d2a14f128c87890a70a1d44ae0308418a25314ac25e51278a9610ea822c045208a22ca840c05f210142562a39094a24b1d342875123805e0334109805ca243152c88fc4050875447614389eea2371d1c31051198d3a1cca88bc6e5068d4456016806ea2270a1c15a51118a361302887c54f123944362a7843ea21709fc4fd510985c21bac1a3484991822122883c84f0fb144160878068a2072304404481990322364412510191b6224287fc33b144943f62b383faa1f71afc23950f9867628a287bc205008943d629b842ea1e3128c3a3853f0a1d43be29d842ea1d31a9c39650e7823e1302871c11b00d1437e3ec884f10fa10ba86dc13700dd433e0108066a19b1afc35d8512a1931afc35d8508a18b0c24345858aa17704e40d450b785ce0772855c02100890cf6081833d12c51fe646087f8a133196431050958e8e143a838c03100b11c46388871b0d1d41be14d8624970707fc838498384b626064b3806692ff0994165497d8e12098c09385d3204e01a24bac939112d25a617282e30039259e81385d292cb0084102906e905b228c416407590fa109a00bc017001a01d24b1c027022a01924b0c05700aa0cc4069495b80620fda4a3c531085d24f6013806b204e174249cc8a311711446288840d0a1924b620784130a15183e3078607083124a6058847092471aec1d590988ea71aec3a9491f85be0c9c17a491d8cae10fa48cc9811232259c3ad896892331d943b78982922f258c4b2897f0ee225ea485c1ad2049242602188e78fb623643e148e586060bfc0b848dd8a821372438c0670fa2236c3e28042908721c4205483580ce1e8621387958fb2213c43e46118c22256a3c2c0670fa6011439dc8d50f8d1b4636289148a0f0cec48143458d721b420c0c29b03e6186a0b6c181122e0d140b6817306fe1cec1f34345868a05b40b987850a0e1cee39d816d02e61e241ce88dc8f0b1cec0c084150f4224e239dc181122e0d140b681730f3a141e39d88f8868b05b40b990db0a0e23dc0bc8175068a243447a853f065a20d2283d0db02da06042838173073a245c1bf878907cd141e0b6818112fa245a1cec4150822143c4218508830b1f740bdc8db116505b60b6817b073a05cc030841502d6104428480b521ce2434482818501a623d21cec181122e0e740bd806102e605ac28090e702da141c0aa87950e7f245439f88f48a0f1d6486190c4873b43bc0bdc16d030205cc030805f073a1e140bd89670a0e24f20bdc1550302105420888e521b6144c48c87650d7e05ec48a86cd122d23964a489470eca251435c86cd02f51e161ce815502da1054208850f21b6250c49e876b12910e760b68415082223940b9806100be237484b853f027d05b6484818102e60e7485b816d122e1e1c473416d82e60e7485b818102da1e1c2a190db128d05b60c0891702aa1aec366816d21762452283d0db11ce14f41a2813f125905b60c0817300c2141c3c2878d12ce25d40bf892902da251a484c39d02e642dc0bd89048a0f05cc28390b70302245c87188e782e643242ac450782aa14e428389608d9b0cd436648e58a1e2372421c061074602d40b444ff89fe2584866892289ff13fc48e891e89ff0614855439d8a0e24120c0c181121a0e7427f884311e913fe46e839d030205cc27f48dd82e601840b590de908705cc030817d11f20e8c0b480b508fe242a27fc32d09fe034a3d0c4dd068913fe00c800b002210440578b82873b06040b9890d120a433c0c290e711ea0cfe05580d283030cfc0c08904867f0e7419f818102e613fc42187a1212a23da3d0c3e70f4223dc1bc84d31202025c484484382ea23d227fc33f02e613fc41ac3e9061e034a3d0c83511ed13fe19f8155065e0cb41ce90db122a23d43ad891909fe1cfe240890a873b43c447c433f83020cfc482434580c2017c8748e67023a3bda19fc7a10f461e443ac90f102e6018402f88f91232244c48a815321b61acc1ce86d50d2214fc39f88e511d2239c47088dd108643d40a1834511ee)) (q (ReplayFast.packedGroup 6 0x481e8f9901da03a3f628fed1fb0f9e40c40a48078a3f3189c12791f91b0a36240d480ab019a481484a91fca40b05240b381611fae3c0424f88d8a407067c1ecc3d900a548067d591ff84b647ba8fdd1f31fb247ec853c54d214d47f618c829705a547ee8f98fd90c7e3f6446f91f31f5606948fcc3df214d47de1ef81a4a3eb0a4c03d439790b620b415a82b30c060e5c18e875f0daa0f1442bc8570e1947ce8f191f311c208b28f9c7dd23e346548f7c02700cd47b6143807ca3d716c48e3c287046d44963e79117a062416a887c6eb07560d1a870c41f20b63f6a5cec15900f1237e46f8fd90c7e3eac5ce80ff1fb2009c46f824f00d61f3c81690310c4e04b478080851b0a36248688fd721c205240b3819302ca425416990f1850a01fa870cfd90c523f6c42c90a78c763f7284ac20d042a0c6280ec6291fb5406e1498fda973b03fc8e34b8f8f9e2e1e818807a91bf237c7d580ff004e478c03588f30f9d2ba6285891d88ca0ffa479d03111c30a1c03d48df854e08b246dc41f214d236601390e091af107c5c348d5883a443a469c41f1239234620f9094919f107c89248cd847a4242465c05f171d1d0e2448ae88d671acc3a1473d8d661cf2460c593173922f62c9901c85df0b5c17748a78722406a437c2e1222d216620f90f0908b2164422484f91ae21ba41cc8d710711ef642787bc909b213c4264823909e208a40bc84f102d1ff642787fc8fe3213c3f847e5909e1f9234dc8db0d35219e46d88668f67236c3d9480f91b6203a436c8a710d922b647088ca9147238446f489b914623ca425c8a31095221e46088868f6b23543da488d91aa22b2442c8d51109217e46a885e9077236441d47b191b21ec2445c8d91179222646c889a8d37234c34d467191a219c243fc8cf0ce121be466867089432234250486d91161282435c8890941111643f8444881721b4205486990d6102a433c869081520f6437840a9077219c20542fb907a0bea41cc83b05f51ede41c82fa800f1edc00347b38f66001a3dec7bd000d1ee63dc80068f6b1ed400347b18f62001a8f4c06102d54316094806e8d9b1ae43664929889e24a2150c6bb054141fe35d907e8e6b018439a4b818d722e02839c6b920e52e1635c8b84a0eb1af483a42218d7a088207cc06101f103d603080f481f7018407d40fd80c203f23a7c6bb0e9d0d36170834c86970b841a547578d761d5a3a8c6bb0ea103de03080f680e7017c039406d80be01b2367c6b90d9d1b2635c86c88eab1aec3aa408d85ca023217ac2df05e9163635e858c8b131af42c4458b8d7a162a2c7c6bd0b1d06d617181b480df017c037446f8d7e11ba238c6bf08e111d635f84748d031a0486251e7a1023a9a8f2c45309b5228646088a0a1c3042404290e100d5478e1278fd8a3c3030c8efc02100861f443e251dd806e11848edc57907f54676253919ca3871b145355093842a08340b0815f063108b6840822d1d4d230e066821500a522ce234840b07fe21a446d885c90b7228c46147db880e0fda286c5b1049e24f2116c7db1f563f642868fd90a9a0f7c6c48d85006208b407f81a50352033406581091e0212a40b1816109b613747eb91cd0632118422f86f10e1e11a410682f50d1e0ffc02b81b310ba0fb446d81dd11663e04130856d0bad08b6013822d238621723e8c8db0fa114368e380ff1c7200842a691db08c2117c42d84070fb21194234810900ce3f5c7808261094601840b1873501f23e04286800d212615cc1fb51db81fe136c25491d6a3b303fc6c4846508d23f5c25190af23af042478050af80c2058c0d2850b0a1a03e41e5841f215d0f661ec91cca3a716047ed47d18fa247523edc7db21023a9c01391d307fe217446d87d123ad473601c91cca3af3f648eac24f00cd216e71c802107fe216c46c805d8f8601728e9c0ff08ca11a47eb84a30a82237426d86a70e5a042436f8f0102c614428e8c3cb05320b4a8e7c1a10352014c0b3816507b2473601d8318a1b7017c86d51cb849e01a28e4c7cf0fe508b61ff840108ca11a42c08fd71fb6128c2a0841f0a1605240b18f01010a08b403f87dd2387236c3e887f3849e01aa116c24f00d61f3c46c87b10fe6001c11680e68fb742048e187db1d4d471e8d58e388fb7435c3ecc7d90f9e213c46c88650fb60ffc200807908ca11a42c081491fae47047ed51c5883e142a8e1c42910e623643ed885b00f20ffc2008149236a1194840858108d23abc75591c1883e128c2a0850aa37f008c02e511580be04dc88a51b3804246ca8dec0c3237721f48dcc0430f9b213c3e651b78d8a30f28dac027236701948d8c7d9109e21f421451afa32a01928d6c199146946ae01091a980ca469e3e888db0f8a0176061804280b7016c004805ca34b1a9439651a38a9210fa8d0c70909814136062852d031d078617d8671209a20e20ecc1e1001e07628cfc6a50e654676252868ea2db00140765169a2d2046c8b651699cfa043c76b511990421fea41fc2fb10b220fa84dc7ab22321eb23fac8db0fe920268b488089123426c448519ba33639ec73481071d51466e8cd8103023a3c0a8cdcf4b02223b528ccc205226d465e3e2919591b61f428c9c1d104354646011918aa31f00dc1fb50f7804243da0eac2e103a941b625184da8dd31ba43a94ba18e12174a5cfc021040a) (q (ReplayFast.packedGroup 6 0x19a8d3d1a7219d4ade2b8857507da467426f85dd08314ac67538e3900424ac47c08203008a1f148ca8e39048e433a95ac4b10d1d4ac671c822d004215dc9558fdb24fe3eac10280450f8a465495852ab80424aaa959c3a710dd078e08481e2a563090486752af8042048c8d452ada32e019293fc5b704d249fa955c29300f6030c48452a9848e4a9e86787cf254b40c48fa47db806e1f6a951c30d0431454641087ee913b227427b47bda2a208b40388f81035a00ac0948f01010a04dc7ea849d01fe1ef43d8886511321f9c1ff845b013a11fc25f52a188d228ea94fc85d250f4654035527390be1002935c71d0bd54546753926b01fe491c8a88faa87b309a41ec524791c21f748ca8068a2a308b4753915124e63e049238fdb250e49ac07f8ea7045a45449398f8100523f5403587d5112a16dc22d814500c249249258fd6a50f06b4014926b01fe04b4780808525071ec494c52478b660a4c9235273806209a42bb821124e60fea923d26b01fe00a494351519c724a0c0948f01010a08b407f929b1f5645447c081fd035a491a94ec3250d5e0bd294dc26f20f14a1e0d69286a5331f3c0355297806e15dc1fd52958afa1002949c0851e014a463d787ad251f1b7c3ab528d87561bac3ab528b8ab6162a944c40f0bd94a0e9418ea6a50f01ac81c8234a50749ac94152858fa61cec89c52839c72008407f91a700d54a062db927f8caa17b293ec02d20d549ae1cb926aa2a300cc011857707f6114c10280c322a149ee357891ea4f3484444747db8aee1f6a93bc49d01d90f66017865504220b3c8e882d5052e40bc1ec5275892e12fa817c0cd205d492e24b924aa4e3441c032526b9d4e08b49389265a4ca16dc11d85770bda195493552719fb63a9c9358ea7045a08ec07f824705263e0401b857707f649c4108927383b6076400a86af123e014a938cb8f23f549be27b88a110c149b62ba85f10d4e0fea935c2411f5546be8d7885ca4d31a9c3975267806e15dc2f885ed07f61bc432f84531fba100442e91010a561312932c2471f01498e6c28d890b7616e41238f81006e47742bb868f08be0fea930d0490f85497e019826700d949763a38508a4b724e43dc5259810a043407451e7a06201e246fc7f90fc201e2116c8df1d4e3f642d891e7045a052491480ff02523c0424e808501d2495e3fc840aa4ab189c0fc82d2a4a71f7403c52518de21752927c01300a949360d68234845b237c753921511be3a9c1169228a497145c25f5249883e415a923c025248b1ec43e18044a487159c1fb523987ea459e355857a845b48e47d588df1d4e479c0948f01093a3f6414392350fba217403f81591fae3f642d888df1d4e41e411d91e71e021274116883b1162223c8b3923b1fba1d1c48e8510a483104c468523f811a007291ec6270ba148ee37f86430ba548e646f8ea702523c0404291e7093a00d47ec88cb1f0200ac42151e7a3ce3f5291bc287246a1f7403d52358b62219a421c5b1035a1ef442152338f8648c682483fea45f0a1c82c91eaa45b2214449522b907622c28f3c8df23cd08b646f8ea7242a08b28f1d1cd00a508b61168fdb23c63eac146829f135108b646f8ea71fb23f6c11691e31f5604a4780849d0b5e416c913c8670fb9485607f9228a3c7237c75391e3244e38e4016922911be3a9c7ec81291e02232c7c0802b2429489e46f8ea7244e48a601a806ea44f3f6446f8ea723c604a47808023242b02142d7803511963e0414981ad046a47de3da881ca3c7237c7538397847641e2116c8df1d4e3f640b98fd5026e08b4146905b0fba1f8c0bd91e30c5e16bc2e985d10d2a0e5a8f1c23b04aa01b40198f80845b237c75381371fb23eac116862b1fba15348fb48ed8826186a46fcfd911be3f54127921723c623b2907c7570f4d23b67ec88df1faa093c4769216a03b0f7c0cf48ed9fb216c44764ae987be069a476cfd911be3f5447687cf203a1f5444a90491076125424b8fd70246483c574501d883e4852476d01d11d948961498234a4471f3c03452218c4a1444201c57d08ca100a476c8df1faa3f6412788ed242e478e46f8fd90f9e3f542d891e2a24b0f7c32c82d291db3f6412788df1faa449490b4845908a23b28e5c409098111b62b985790d1d115e25788d0888b115c23680870889449689288df1faa3f6412785b12395487e3a387aaa43b1d2490cc0cb2129472e3eb8939220e174c37f8fdd1086125424b88d11fad449646f8fd51fb23f6c89281232432472a90dc85b0c0148662d787cf23c7478c9088f00a3c7058c90a51259fb23f6c46f8fd523c63eac12d9125242f048c03451e39fb23f6c46f8fd523c6485c09191caa42f16bc3eb87cf1272093c2e986ff1fba151c90acfd72427125c41d5211893a20ea907c5150a8e3f7437f920d88b61312905c49d227548262c08400a40f1004300920190b6218a8fec02f2401478e46f8fd51fb247f47ec80ff23c6472a900c21100a5478e07f8fdb1fb216bc46f8fd500c61f5c3e787d3127220843f591e30ba61bfc7ee83df034e02e40a2802708b6027404080051076125407e8339047147f60d283df1fba1cc409186ff166314ac59851fb9c7247ce0108064a14f119428848df9fb247cc85388dea3f311a41ff48df9fb247f490091fd23f647cc46f8fd9240e093c86791f91c71) (ReplayFast.packedGroup 6 0x4d3e0a9851d26054d3625984b1269315c42ba868ea037119471cc7470a251a4e011920924c2462a2c2d3171c72406c1168f491faa4d0478080bf0046360c6c3918b0f8a1f0c3e487e9220240c48249103110e01ec97b807907fe10047eb8149029e054423281e7095e142c2898515031e4d247ed858508b6119c24980a5097e1a4c190934b893607829a4c22d26154d1e44a840aa68b49d497b87e511314d0e11d9059852641644955341810a4c5280dce39045a3d24011918b0f8640c403d92f71fae107c80d533d8046462c3e19329a0624bea98bcea7267a4ca498b489d8fea22728b1d16300a94c5e1168f490182052c98280791fae1f7c3f084a310be440c0c485150a723f741ff846524124c5c284533f88ee0ffa994cea726524cf6780933b826248a2994c22d1e9203041168f4902964c1403c8fd70fbe107c42f9328a673217c3fb525382961ecc92940078ff2001a99bc03511954cd62b39024a66702d423a50438b5e410a998c6a50af54cbe3f88898a65b006c04081dd05ce026a995c47b0311113e22790faa4eb147493a5329a4123f6a993d19521ad48ce8c5846924654c9625184d8a6471b84396531d80424c72990c14d263f127c074531d822a4ab6956918aa63716cc11a531984d2076287ed29308313a9e753802721f94c2624e814b01d244d689a8188a1fb4c6475390fd1faa08b47a4811d00ca1f5444a91030fa61fac296845b018212fc0c4849502924c2298cd0fd1faa08b47a48ea71e020cf624e814b06794c5e3a38fdaa62b12740a5931391be03a2984cea7045a3d247ea811d028e4c22988c01503b94c3e8989248a07316c41278239207201a2986c5130a164c2e3a38558a61303dc040913d88b644f2983c24700d54c160a9852326074bdc980c18925ff440c3f052fd81a2261297dc14b00f14be6042809ca5ef054c03c52f58296040c819c07920660192979c08101f94b362db924980c24922932c4df01f621be1d4886ea1fb43f47535263817e261287ec22d1e9243f47ec92cd0f9e009c08a806b24c64bcc3ef885f080216049328fdaa4ff15dc93f52f3845a3d2403d80790296054c7808fd700c2492480d52cd845a3d24818807b00f24b34149814b02a63f6c7808fd70b6e107c89551fba5e21f1287ed1fb045a3d2487e87dd25e346544b150fd845a3d246c28d8900f601e414981490296054c7ed8f011fae018439a924910b200340458fdd022a44c431d846121fa14328fdd1fb1c7203fc1168f490b62093c03487cf006240c482492cd00f601e41ff82930292054c2328fdb1fae216420f8fdd0a1618ec26990fd127947ee07f822d1e9200fc010918d23f51ef639d918a8a37146c25e422d8f7a48a411652ef805a01ba976c275006601b2975c26f00e54ba603292e78fda1f5296ec25300cd4b5e0ac88d8a56311a496e520588d22c862c08c3287b3056403e422d87b24ac4753822d0062256c2b88575240a2c3c11683f5258e1ef496b8fd508c6048c2238b1f164611a4362847d1fae3f742a38b20a5af08b43de8d851b12117c8ce868f25ae1c4c46e52059d4e08b41ec92c71f024ac44ad8567240a3eac972c25325c707fc4855205845a4b1c7c092b100623a9c3de8d851b12016c02a8215239a0f2c0cf824724094b86234924b0fb24b7296fc54d09b94b762c083fca5b71f7496cd19500cd4a4e2dd92678b721a3a912c287257a01ea901c6ad05f14766042810921a1108620082850afa187a1eccea708420f647d58fd523af0a1c03d87dd232a090490b448f8de212f21eccea7045a4ac48e98f8100520f642108fd500621ef46c28d890246116c24785b70caa091c03587cf0faa40c482488950802492c2be8fd70c36187c3a68285052e01fc817814924060af40cf51d3806215dc134821107f607640ed86af002a014c06682f487b310847ea83d91f023a9c7ea812308b6123c20f8fd7239f11a492583ff0fb3217c449448f9faa3f6c2c0840110ba4654123921687b3103c753848f1f56048c958822d1b0a362413483d923a6499a210cea7045a10847d587d9091e009c12092c300d63f6c08485b71e0216a603084a90831123e14392c300f63f6c3ef841f10be47e47eb4421a56200c41168ea7084216a47c0848f1fb61604200885d103642be123892b8b6606b4912448f845a16dc32a8247091d16a601882690aee477410881d903b60bd4193801500a5123e11687bd091e0fb423085eb0e3a13347ee86c908321b1403091d7126d123e11687bd1b0a36241fd85710aea4adc8ce806109be3c042f48109125510869588031045a3a9c3de8d851b12103496c8fdb0842160446e854108021c7426d885d10c621847ee845308be1fa43dd88870c621b1401385a903f2473c05c80cb091e43ec8ec90af2526027296cc40d006208b46c28d8907b2107c96bcfd708d20ffc430888725b64b5c96c52db9fae11a411687bd09ba136c391871d08be1b247ee846f0d8a148463252d98a2a153424586c51fb94b5e11687bd08a60fec26d85750a2a153436482f91fba1b142488095012e2c7296ac30f05414b4e2d98866a5a31b143bd52cf8b2a1002966c4a309523f5c5ce8f00a597086c4ee52c98036076a963c577231d4b1647987c2a587160414992c18802434c03d52bfa19e465c85552bd8fba4aee8ca92b98482)))) (q (q (ReplayFast.packedGroup 6 0x51825d7c13907152eb65d68bb917660d445db4bad975a2ed41ac8bae975b0d4c1af8baca8cb02ac0b840a9815a02a400e4909921201eaa31c1390e421382a30c13907ae1c841c4545f90e610a2a2ed0311739516e3fc8878a8b307fc17581c6a8af19449f25455905a07fc32582b2a8a702c400e54518b36290aa27c6af05ed513613182611ee52dce5b98fb104ba3dea5b9c25704a63e1a386c6d527de1c3445188e895c32dcca268ae108fa2b92a26c48108fe30f25b9cc3115be122461b41e5855207945b9544b85fa1b3aa24c51f0859511e12d825504b23a2aa22cabf1576172455c48e3882619442f547bf8f7e238aa21c5a30b32312aa20c413081a50fe35e86bb0c3550f631f8964a8771054185902b807a25a262fc08518ad316e15a936500f5315e1ec8af5a05643423a1caf50e86315c23f847b18bd315e62d848518c91d0e24387430902315aa1cd1cd00b12dde5bb9439188a168462754398b3e168c6234b7796f62df42ce8b76a86f11a474f54358c9610a2a19c7cf00cd50c620e8657087150be22d9422a85b1914215542b8b8e20eaa14d1e70f9d42663a39098a72b4e54215542784b618bc2e954258292142aa11c123280a508683384bea83f125c433541d8a52109aa0dc243050e01de15a8825206201daa0cc10304b601a2059c0b301560152a0bc02d0529505609d826b00e5259e4b3806aa8270f4c1685411825a1cd2a07c4af02c6142a92cc49d24b1503622d924a8ffb1ff444c540b8b6208e2a04c42710ea501e8ca9405804e048c0325403817e50060808085013a4ca43f353ff80aa015c0559094a7fb170c13e53fb895e03e2371c6e10dc610629fcc289046d4fde09b84da87f3422419983f8a7eb1eb43d5869d1709409e014856d204d4fce2a5843ea7e31b7487953ef8daa1cf29f6c60f0ea14fae9f58b7d16f2164c5bb53eba7d616842cd8c42a7d7312c2ca8c46a7d3191421453e788524e5c03d53e58b6e17ba9f1c6df0ea5444624b9110a44f056424f922700f14f8625193df883e10629eec02904c2019a9edc63308514f663238428a7af09842b69024a0431d1c81053d5a41218cc9e853d38b4a1eec43153d1a6fa10a29e7c3b10ead4f362d686f10bdd499693280f6a797104c2f653c9825a4f1e25484daa78b0a1403d53c38826136a9e0c53f24b94bc69788874a77314dc01193b8a77f00849dec11d00c94eee29b93b9a3164ede9bc8426a76b04dc97553b3867212a407d53b18e7646fa92ec41f24b94ebe8f387c281bf206c8ca85b1049e219c034806701be000c11c53ad88164eae44a84bca4cf17cc2f686e124cd4a0e12381ad25054ea63da87d2a74f009c084808500ca1f3c3e990490fd64e929d0c12d27414e961ff933f08fe02729d1d24b092e4d1a400c80102b94e860b181a4a16f42dc05045bb89b216e62dd85b908c24e7e22f868ea73b06b43d951bd804646f29cdc0c301394e661ef82d4a72f1f9443e5395907621ca9c9c085093a210a929c08524a54e462988426a71f205c45d538d8c7a4e2a434d2090b5e21a29c5c02520c610a49bcc7cd10f94d9e2d8863d085221d4439887702f6412439d85d126ce10028d9d37923654e2622893489217091c485538781021eca9c2c71d09b14c662bb9318a7071f143e1880f209207049c0c59108014dfe3eb87cf102a412420085990b2207029bbc1ad03814b66010936f25b24dda9bec85f10ed4dde3e2885d26ed4dee8af84c4a6f301943e787d320921cec9bbc4010b3242aa9bac5d122b210a29b9c5b102f617429b8c021204f17448138066a6df00843cac4290f2a019a9b6c49d10cd4dae01187bca6d310a48f88874a6cf16540225365a06220929b1c53f09b94d8640d9050a6bf004c02c535d895e05ba917c243245d3a9e2db8620845b3a9c90a822ca6b3080c9ac521ba43620f29adc40720f54d66012856d20c64d5e82381c0a6a711a427b42cf83f20b3a9a0c4ad09564d22990c5b1048648ac2e853178b6220ea434c85f10d12296291815308d213dc4528fdb8fca4bda7ecc0c526093f5e14382329fab16c412182349f570a1c7a4c5b1046921be07d886f01ed3c060168d849b131bfc29984c48dd7021499043ab8dd60eac3a84d8780f21ef43ef4d85826201ba6c1c7b70b0b228c385429584de41aa116cea7006a4c5c7ea8585045a3d246c28d8926823c0414a907b07ea1aac6c3934f1fae12bc6c19249226216dc2258fd90a5a3f6c7d5824311c248bc3f08339220603f40a481889fb716dc2ae88cb0af5360e75380351fb6360c7d590e1851a01ec7c0c7df10be48226c3c22d01823d226c1cea7119641ac9a18f80852b08b47a48fd526823c04753845b00be360c6c380c10a5a4c147eb84af21c210642d682951fb616f42db8fd926a63eac14388e10c7e090c3ee87e30fbe05ec41688850ba20acc2d08492a6a73f647ea822d1e9214b4753803511963e042b6935307da266c52a80510ab2279432c8a610b32168c200849326ab221c430535387f6265c524857b00a2156434f89df0cb229342d18a4a852b482443088652206221c3f28189031e124c03d814f02a20c843628295051a4d4a870c22d1e924c147eb8d831b0e107c7ed920910c2219488188870fca06240c7849300f643840a7815106421b1414a9353906e0f0a9a8c0d90b81) (q (ReplayFast.packedGroup 6 0x48a40948f530182265491481290262232c721843b0aaa10f493e8961007600e406982ff1f6a564415d8ff10b1e16041498be29f6b3ed414d828714012586257802d22c625841878089015e03f48848512ab5723cc43955a99ea614c40a984272b4f479c439559d90222072abed23510e913262648418a6b3146421346eb82021baa97cc2750be1418e08092f89f1742047a948cbaafa56747da803511963e2c0d690790476418c9ac8feeab4b12244cd55a38d421b22acfd10102f612fc20485d0ab3b0814ace90631fde008c02287cb105a567aad0c4210f85567e12194faab3b418c31f8feea267117c2639132ab3718b4214557d9d6255f411690631fde566601095978c7a56523e8c7d110e90b3e14282ceab2b093c3ca557daafa3ac2ac9c581147d564632d9034ab1f008487b919729454f5e10193d6ab1b1f24023558b8a0a1d4a831d1bf0f8640c483191f51fe1560e39d88772839418e831822d0e7621dcac1941d1fc9560e831822d0f86560c7a99589a092561c8fc8feaab0f128c2a0841f294d560e39d887728f1418eabe8eb120f201c47c5802504764a6c01a8fb5040a560c02f906329aa1f143e18ff1101e412420e86530b6e4ddc8fc84190ace3fac25683fb2b0b49a42f55583aafa3ac47da8205007e01c4840821b1ea602fc0688988aafb55f47f59581a3f255fe43287cd237d55f69578fe52af7106c29e84a3237e55e6a5387c2a7634ec43e955778f9e55d682491f8a91312fc44a9488aae708b4a04c529281155c6330843caadf07f4012956da58a0112937c1530a3a125c937556b8042462aab4c41b087d559e08a8fd8aacb152c2205563888e11baab0c5af0c5217429ebc1ad27ad53f631e8428a607196c959c405206921160a993028e7b106ca7e437386e64aca311c8450e791876311840f0c39466e084810d1d7d46268c4919aaabf0e9c14d555980c2017caac555d902a1ee2aadc797065e430aaacc14b1cc9555e1248e82a4b716c40d6925b0ba1555609c9546aaa708440ed55518d3a1b22419c6db21e50f1617788330789553e0ac8feaaa9b0e9c310554b8032002c464907703b94e4e01593928d3f1a7c5875549a0d240b48b6c237046610248b65023a04607129d4d3a900cd551e39084dc83a70c9435681d305ed4a1e0109286aa871a8caa151e987460f9227fc17323d213faaa2c0d9129d550e19486ceaa83196c9f9553f8e3a09faa9ec4172a77197c38f85eeaa7345642e95537a5ce01aaa9ac7290bdd4ba628a842aa48f4ba404d49418482491a277c4eb09de2502a99c6c514b154c643287e511c154be3508b0eaa5b290ca64cb8120ee016a528c52114a14fe624e833b299244649fc552ba94e21caa94d3650569549e07f9164aa4b125c9a95523823a01a2a90c0272571547e09d9500aa3b04c4036551b8a5210aa96ec02925b94aee21492bb10e9537e10294deaa331c9c34755138946106ca89551783aa1442a8acb0f0351544e29e850eaa230944a5a5509a0b60a34a84550fa7621f7aa86c2872a172384a84d365056554060199500aa0f44c49f05505806609c483555038772047c826550184e201b281dc1192075534e1dd94d2a7f316cc9fc54ff90ee43d2a7ec545087553ee14382b2a9f30c9c17954f781820622301c60300f548462d99210a9eb116c24654f3810a53c624e94c8a9df127404287f52991457e8af84c0a9db4bc421754eb829e01e29d7d3af008553a62948a3c948b1cc4522516f8ed6307a004c00922dd180e3f1885b0c05539e29c8a58918b1ce463948238c02208c46254e5886e29622adc55b0b11538e023914f013553869308046a6f310a49bc8044a9bf10a49bc90aaa9bb10a4a6dd36b10ed536601494d7848e019aa6ac04524c24822a69c70306c542ee1e990baa9a314a422d84bf111e40b4a644b1988d22c62a67c7fb299b208411c54cb826a09ac03654c98676044c076415f8112057c07b54c7864a0bcaa62c13500d9530e08f912ea9831304a5fd06700d152f610882d4a1bf437ca0254bb8e1216bc4b354b982a6518241ec64b085d1fe62db93e10dd21062210d0312092108403d440b8b62093419d840b107a1fe441080ed000a502aa5bc27700e552d61dc82b69fb747e47ed8864a96711a4937d26f07fd52c624e810701d152be08f851d092e4682a56c11b00d552ae21594a9a2b21742a53d04920620ffc03c84652849529629e843aa947096c033548b8782522aa50c5710aea527e8ce84d8a3cb03fc8f2549d80420474956549b898249c69388898a933022c22854978d4e118aa40c537018a520421754958e3e17ca9c2c4a30a7e4e12a10d42100d1521e01093b6a90b521ca4253c782624f1aa49c41b08e15246323842ea91f048408a8f4ea91b107c2c54bcb806a0fea5e0cbcb090e2f02a43c3bd290d522e29c818ea91321e4213548787763d0aa42cf4f07823ec2a41c7a100c929f61758a7ca9034de489b547f815e43eaa3ec9b9136611e44da53b7a76e010aa3dc02110e14f469e88400a8f314dc213547780360772a3ac527084d4c469888052a8e703044cb547180620feaa37c08521a151b6090946b84ba01aaa34c4d10d4e1caaa33c13b00d9510e236914296f3510c5be859716f151869d780449773147c2134bb785d635125daccc102b2338a5d9c2e105be) (ReplayFast.packedGroup 6 0x1b14249543b8e5204e446e540384c652ea9ffc02b28b1079618e81e4a7f300a49415315820e4c52984c10726114fc611f93f8a5af127c96b51b3804246ca813c261204d4ea632594dea48f41ccaa55219804252b290ac023280544161319104a417096ca2651eb861250ea8f2c6632345435e12191ea91af195c46b50bd84da54f2841c6a10d9d40e62a694629fcb0e649f8445782c6115a7eec10d24153d4e01a83f4864f0c9ca274a75815e4362494c6bf125129ce2d982388e731ce451cca7314721dbc53a4f0b87a60b52758c41b20c1376e20d854520c13746254812d09b937261e082b49b830e841514db190ea51e26cbc7291c8535de24b84f69a7b052407e4d1b8f6a1f7a65bd0bd0c3529460179552903f11a41b2c6c5186d03b60b083cb034902861b28db11ea633c40508cb7006210141fa80ed280a370422f881f01fe045409081091a7a365c68d854b09521cf489384dd02be3724a4987211bb611a4528481f9ea633c486b80ed9ea633c43e782dd05b6009c3d840a19ea633c416e82d7004202846e0940502461f4c3f580c3013502867a98cf105ba0b6440f8d3d0142125425484a31a36372408480ed1aab056446f481f8042045440f87ed0faa258a050cf5319e2028407f80c31d6102861b28db10a963d4c678802105ba0b5c26d845301860284643c7ed0f9246fa1b2d2151a7a3d4c678802706ca21d48ca806501fe40e46e081091a3612a47858d770242365c1e987e924324124643854123f23722643c2dd05ae136c7f281a886cb3d4c6788f0b1aee3f7481c8dc1242a34f41b28c87084e10a428a862727b2147c6ed8dc907be128c8f28cb7297a0b546aa8261210637428f2c02705ba0b5c06191bf0f8a46543f4806523ca028290cc0270f9e21cc03280ff024204246cb8d1b0952109c9ec85152a8e376a90acf5319e2009c16e82d712c604543e987eb0182026a8f8c4a30a82136a81ccfdd1ea633c416e82d723e23554013940502461f4c3f580a308a64a5c81c51f19fba3d4c1238cf0a073093c6e84fdd9ea633c48f888751ea633c47ee8dd105b20b6c9ff4fe588a602e40504fdd9ea633c416c82db1fba16b492382389fbb3c2c6bb83651fba17bc21385290a6a370438e8dda9fbb189c32f842b0a6a376a785cf5319e2192c2148875103609047854f5386ca41e240fc2dd05ae02fc04d43659fca32dc7a98d7704760b7416d8fdd1b820d94678802127510d9611d82d905b60b5c135826f1b2e374438485b10472207c424921506c93f767f28cb700463d4c6bb823b05ba0b6416d82d71fba33c41358d97210209bc69e8dd1022e02fca05915101353f7681c8fdd1aa940e67a98d7705b20b6c132826904ce365c6e88cf1024240e27f2cf531aee08ec16c82db1fca33c490c8d5504d237449ffd40b248f20843eb91eea4333d4c6bb8fe519e23f76014823b1fb93fae2b681c49fcb08ec16c82db05ae505c1338dd11aaa502c2b6881d102200ac0e24fdd85ba0b6c9d44fd7894e4d227a9c23b1e1620843f188e09e170b6416d8fd69d630b7416b8027248d390e254813309bd36766ce80552432015a6cec03b007240bc84a805a9b37058c257812b01ed258613b906a832b25847ee8d9b0836232c7218405032a1cf421d853d1fca36744d8c1471361366e6cd8fe51b3a3faca0681951d62366c7f288999132441ca024d9d832a048c7584d9b92c23f744658e43006210141fa8d9b081a131c21d4d9b92c23f744658e43080a256c01881951d6236746cd95ad0026553c07f811502123d4c78591270a9656a4220841d09ba03e42f1816127fe199aaa7cfeb12c23f744658e43080a256cad895b52a9e3c2c0a98f53025a56a407c55ad9fd656b4ad895b502a6553c7a994111e1556d67f595b11196390c4b08fdd006210141fa845f08de56ce2348b42ab6325847ee88cb1c8610144ad907300620fd422f95b1224e152c059949315c211a40c88b1eab633d4cad7c52301822112ad4c54b2b5156b64b08fdd1196390c202895b032a3ac407f811502123d4c785854b01f656a622084dd0dca428aac4c52326a540f629e843e9fe31f744704fef805e40f24b0c96110ea10a4313842710ba1f74319863d1fe23fbc2db807b07fe100403c82850afa13b430f841f1fd5549e43a941ca2c7057c18c496192c23d4c8b18fe5232a0654758802700ca03fc0848f0b2b12549c4395589895236746cd84270a2a147c26e84db1fd61a9c22f930f27b63fc2a93d0492b1248247f85163832a501c75849c78b02299a4b0d479032a4bc47584195832a232c7218961080a3f724b0d16310fa202c43a88cb1c86271c97780ff12c23e2e29b94f692c325840a58f0a938f44047c58fe5138e2584785945b893a549c9145163884e51e44e3cf8b0a523f920cac9611e16232c7219163222a3f94a2d92ef0e7a3facaa78517138e065451e545b92c23c2c4658e4322c644547f2849d045a14a4914842701fe21d48809164a2c7232c721802d1ea6458c1168537147a156497784d307e9458e7a989611e16232c72192ef0296271c0b5841b087614f40a05109a8ea516c3754fb584f641e24b0d22902523d4c4b0822d02623f949c895a910e63fac82484af0ab24824a53841f1fe125864658e43080a48a40988fe501fe116c4b0841d08363fc49708fea92c3))) (q (ReplayFast.packedGroup 6 0x4ac20e9c1d3071d208e2d9882326355c162cf81bcac37217cb0d570388a651c25dec56d17792f362b68bccae031a1439656e18ada5b82b7fc02b022e0bac04d40af815e11d2539c1ad14e5533e0d685b3048a533c89d56fd85d60712978d2f128f1408e09082eb204601aab2cc24926ed5726234889fab92596444f56fb849a5a7a661c89528190c666618cc106315be601796acadef091466a56f58fda204a5e6cbcd16ae166c5e856f382123c0ab5fc11d2d7d5b2609196c8acd7374c6ea8318a17f19e485f404f809e59aab78c3df0a9a06a2b77c2471aa55bb669c8d3b06315ba613696e8ad3709b432f969aadd703f407b812b068d5ba632f82d4adcf11d490256e58e52592ab71c50108e15b8613085af0c5224f2b6fc1150a195b76390964aaa331c5ca8c56db8266574ab5ec24f2d7917762ee84d8adb30cb406956d791ca067ab6acb79189e31242cd8b7a81d704840848dfa81cf039c07580052593102411c420f841e4b22b69c53528995af612596bcad0b14aca264009842200240ec91fd05ce5a12107c20f04120c62b68d6771e3d5b3e0d587b0aa7b04e41e9826d0e520e3ca9e81d31e152ec61758bb08e4b0c0439256cd849608b2b65c54114b15b260908fe0ad8f05248785677883614f4b3b52678d9a556c0d4472585fe0a922f9c26d0be61c9493356c58e064442b61c53d1d6152561369494ad831c0c262506d8a7a41b2b5fc1031e315af61238f86ad773d840888edcad73091c7cc4183848e3cd20bcc17903064eba167c4290c4e0b3ab5bc7290be10b3e02282cf00f55ad643993d8ad67119c43656b1874a18821d4c0fb01ee0ea40b756af883e1082b55c2972d5536c68ca8db085ab0f5416a56ad85be0b8c0eb56ab85320c622fdc07b0bf61002b15c1492c555aa62a194a6ad4f080c9bb50c3a1861b2c35084dead470ce4b51417d80ce465443a87cf206221c403c817d084d5a96132813325921cd2b51c1ad28155a86087969f8676502c00280e6ad3b1b642e9417590ea21cc43b919520621cec8f9807902ea010ab4dc3d505a10d9e38083bd06cd5a6632090eeaa1f543c03d51878e6e461c3b2876b14b15a5e095819ead2b05140d45693824e043c7865691a5224fd45c286750ead5a3e24a80fcad1b0f7c33182d0ad1704e4b40497f87a625fa858c38b21620e12b44c26505995a1e44a84c2ad0b02e4052568394b6067451b56818a961372b3fc121045959f635d861cacf710dc3325541883a5502b3cc40d087959de25194a6aceb151422056738e022602b38c5350c821092b37c2850595500e1e99402acdb1ae435d87acacd725a481740ab815606a2b32d66509c102ae05581a4acd31b0437887aeaccf198cb2f5665aa5e1ebab31c2932cb9598625980fcacbf153c220565d971e019ab2dc7df2cb3217c8fc5657829201fab2ad02f23c5500e13282d486c3049ca0141e583ca0d82b29c2990e921872aa4c33b021e552494c565186020352b27c5492861593608e91858dfe4612b25c4a902661372992c53d264959260848064a65718b43ca447788ee4caa85bc005035642dab23c1030311591619d9548ac8704b4ae0564182461bfc4b355ffabfe010ab1fc20529a958f631385d6ac770f040c74dc98c863722b1cc2f1063158de25480fca85750ac26045ff89ce17fa043c087010a21b2b1ac353056958ce09c84e0ac63510486654c580665312b17c0c3021a0272b16c5410946233ab15c4650a2558a6a249627a6fa47e2b12c85d23f1531613894c4ac47096438485d6ac430cec60b521b8b66486a2d2c5810b49587e3848113098158763c482a0ac3721dca2452b5805e033495a5159a2b2175ab0cc3bb1eb9585e38495d8ac2b145428556138b5e219aae5c3b910ff0304ae5482ba20620aa3aac3a50ea921b6436887eac230934af048ed8e8e23b492e560f88325836376834aa927041419d9492ac17052427c560985d606f2b03c1b10ac958160a4818cac0716c4896536389464d8a1b1c33906c558062d785d2abff02443d855fd892e5622afdc7470a7e1eb2afcc089003957de16f82e303b952c600094b0abeb0c4c18080d2abe71604adf54b5847e52d2af8c21304160c628bec25922f957be2c0855b189157b62d88249249957ae43d885b2b7d57a624e81130815571611f95c4ab7f16ccadf55e78036075aaf2c105225d578e12c8ba0abc31c042e955df92520072820c2432081575624e95d4abbb16c49bb95dba71e1752aecc18f11221312426c84d1175575e00280a2abab041c25f55d38156022439a54afa426223ca5755d1811203f2ae7c1310952137aae6c12f04f5572e08b818ea2ff02fc3758101010a45faae4c14d093e13da92bc49f24ae1baaae3c17b104d57161dc810506760ad4aa48824ab8704c4ae0c4a901f156fe1448600ab7b0e8c1f055bb8236062aadcc109022a56de0918ed8a593003496455b585be0b8c0ef55b1893a044426055ad87a60e3aad4c4130bdd554e09181211e95553e7a881271ec5149679085251e51552e123824b1f1154f613687290be554de1369534a63706b498d5275823a49d2a6fc5eb08261362a5ecdfd0dd6391aa5dc49f107552b624e84971e1d524e24f814d01d5518e17282e101f55166a9b80a2a56b084c02944b389664ad2216c5270859513e20985f0a89b) (q (ReplayFast.packedGroup 6 0x5a41c6941502960b844e19337067626fc6a3438d860e0c2c06d816902960b84675838d19aa0cec4e1438d860e0c2c06d816902960bf41c6884519150e361c68265199a26fe0d6802b24a50e360a59473199a09244df418b86ba025c183830b05c20b7ca7690df01b605a4ba1814b2e9e5d141368729071a0e1c07f83b307aa33e429d818b2ea3479c401574599aa0cecba2574f8296036c66f8107027e2692ba2c2e113855d0e0a59744a8c709a4b7c50dfa9da025c1ae974328c65d344b1919510ea437cba3d3911a1d437e4b187d5112a052417082e526ba03f40a384af04da125408a81531b7a14c486f974709815d360a482e105ca33040a980fd095e338aa31d46319be5d2603c81192e915d1e37886272b51518e08a9746a6bb0c1c18582e105ca03d49ae9462ae971c7c1c3574386ba53b4183830b05c20b94ba18bfd095203fc07e814902de4b34ba5574792c65d1c3ea574bae8a33cc149807d2e931f84ba3d1031f155d16a148962ae870c2418382fd06164bc418c570d84d251cab7cc2e305be15dc0ef54eda9da025ab4cc33b132154fe97b8149228d53b6184830b282e536e01a805f2055451e17082e51a1e215c6de435d812e0c24185835d00be451c69c9417006a40aa8a3d147263324e443d94fca28f41e411d82671a4a34ce2d88c978ada18f42e8435d812e331c1ae8c969a5b093c96b435d8cf60bf4367835d1a7234cc43a8873232a40c46964d33a7b62ee4214842727b234fc69a86270a2a14a46a185b70e8e1eb4699839d27c134b6696823b048e51cc6924d2d80ce01ec01482931a4a49fc69f435d80620b8c16f863d29fa21d48ca817b10364f74692821128e6077498c823b04ca159c00180691a5a175c1ae940a992f331c64b8021012e451c69294838406091c3c2514780424c640fc93790c6618f48a38d3ea63300dc16f96ad263208ec69c863d0f290b3e01087cf0fa64654818873b10ea0b3aa39c2112df14c5607f8123021234cc5fe8cfca28f49fc69c50f38af60fea56ac70913412b2e203899494270bac19d8a0c908b033c1abc0bf130d0d5691a885c82ff009ca4140979a520d5c6b58a131a520d5c6b5835502fe1454183830b05c20b940b7815300f21f7488087f515961bac4228d05012e03f4ae18495097e359a565c2e105ca03fc08080f51a09284eb868cd0935b04c45fe48a7a9b64e421abc3571ace34a433d82fd0d1a0c2c23180d308b651ca42bc4af01f90d5e0bf8d29060e0bf429f83e91afa03041aa817f1a520bf418580d30a2a0b8416f83571aba215c1c4813b19a2191ca7648578a2a13543948d710c8253b49148cd086af0b8416f83bd15962b5456e835709aa29fa1c8c13317f90d5669482fd06160b7c06980c1131d05fe694817f06aa14dc6688d29072203fc1d9914712c50e464db811d0206359c5fe8d0486ab34a40bf8cd106aa35744d688571ace14c408e89b70722296c1c189f7114e284c6be871f182f093c6b84a138d0e19ec3ac872b0bc6191c52b48a79a52215c6b3853102fe334408e89b706aa35744d6839114b60e0c4fb82df14260b8c52a81bb1a8a077c0178c1687230b7c50982e114420e446688d291ace04744db867b05fa2144a9f88a690a31b6c428884121e6036c09f48579a5205fc6688355135a357417082df096e14dc5108a13262a1b6c34c969910ae229ab4cc67b05fa54fe3ac876f0d96296298aca5b0e421ca46be8d710c82498c43a9698a4c705ec84649ad8a6e28ba1aacd2902fe0b8416f834f135a28745078a2f06aa0d6429d853113e628dc6be953f1acd26b6694853705c20b7c5108351142505fe9318d5d060e0bf41f08d2905c20b7c0bf8d670a6228845098351145d05fe18382fd24c60f846ae8d29022e26b418582e102624c545108a1d02fe05a44e15315860e0bf493183e11aba34a408b89ad02620cec68249ad85c20b7c4d689ab06a226ba931cd2905fa0c2c98a813b17fa4bbc6828c9f019e040493153159ace34a4914812f1816341260bcd2905fa0c2c64f80cf017e2662608c27700d9302e042931497fb12a4a314bf585c20b7c5fe8bf5182e0d446054bf585c20b7c1a9835f17e92ff617082df17fa30441ac8c26ae8340b4a7852518ace494426c573f90060622b9ec08100395c5e08f9716ae771bc44c0573984760b327a4c09d000a3d22b9bc5610b15546e49c887b2a355cd683384c4a65700849955733907e1282b98c703077a1df2b97c56726b55cb69c781c4ae5709ac83c4bb1848a2ec286fc53121bd3f5e2528fd6ae5302149fc484d822e0bac12f870110994bce8ce853f09b21eac22f87450d1d2b3619c814925e50fce56682f90aea1abc1f9572789ae17aaa7cd219232e4642539c24514e527c64f894f913155c96012972494e70cec539572584065352b91c49711654f4e2c08629040615b49e98400ae4309acb8fc12f00e55c7610194e1a9c24822426c367109a175a0abd20902ae1742b8dc12509895c6609297178e121312b8ac45b132d5c4e24b94b298cb1b142348c64ae23000c7a4570fa5265adaa55c53711394546b7f91512815227612494aa83c7127c44e81e2a95716c42b6863d29555c364b1919510ea51d2b85c123242e330e66187d4ae1300c44b45707805251aab0dc55d0b8219d42bd48c58d8a231298dc6332c36) (ReplayFast.packedGroup 6 0x40c403d91f5050a374c8da91250c8e375a508c73f012e41e4a398ceb1aa6520c17082df07a60e1407f812b2e52345a114c73f05c2017c030890319d6345c50888fd044a08a403d8027010a346a508c73f05c2240c0308d170676364402f8ceb04760994bb18d52940b019c9bf87948e7f0b3439f8a11140a080c5098247257d284e5028a1120ca1f0c818807b0f8a203c101809714264a6c01281b7159206b4b7b960919a9284e50881b7140a0c2417e82171426287cbae8a69a34e433a50fc309060e0a6c66882872715284e5088a05004a025cab7906504061f143fa880f142601cc09b8129026a359c68294f31ab9284e0d681b7047609dc0de8bb71ab928465088a1311fe3fac6a24a13a536518c6664a11940a025c17082df11fe4ea46a292d9236608ec12580ff07e6351a502c8ff193a0c24171830b05ca281494d8c8b0052091c03387d710425d5432a8a11007a0072508c2e100c2324450885071945284613690bd12ae191c65e4a05993e0a1c47f8c9d047a278647094550fc523fe18482fd2df25d5c134821e8e7f0b3439f975f012e278494d8ccd11fe0a1403d93e70fba191c8ca8d5907be28146a3824b23dd281617082df04da5d2a47fc2e111fe0a4c6ab8655140a018448989031a06191c19d8d59217a351a502c6550b6e025c345868706120c1c17182e105be0b9400e858d0c3e187420f875307be5a6c8928d47009a287c5088351145523fe345830905c60b9447f801d0b1a28149f38599140201344ea49e18d1619ec184830705fa08646a2829b0c960a1c4ea8a070b1a2814870859b1aae282432886ca8e7f0b34bb3873f2eca0c2417e81b70432025c50981ff0d1a0c2c87d867b05fa1b3c17182e511f627844f5801d009612044c4473faece1a3418590fb0cf60bf4367868b0612163494d97690e7e29a4362976d19f2197c533859b13d129a653489eb0b021664679865514d55da633d82fd2ece1b3c34583090b1a00a4bb482470f2a5db4534859913d55db62cb85a313cd5da6346830b21f61cfe02680510e7e5c22bb3c2cd0d1619ec18482fd2ece5da4014858d147e1b3c52185972ed7091c3ca5769a5361a2c33d830905fa163451f858119e6195452085970d9e290abb3c1b7012e0c2417e82192eca284c0ff89dc9427334497789610252284abb2d75d2ec700a403387952ec306b49bf575f8d160c242bb9297258e5d5c02683330b1a5c2448a89110b26243abaec23b2df25d32badc1ff193d5d5e17182df0aee0772509cd5d14263412a41c2eb1b21504e2318bcaa71707f44ea4acf8ace5a9a1f9c3d307090b3601883f3159e0b3465880371aa6007ca4151a78fa61cec83242cd806e00c400f91a7050a0a1c14982cca35709b4a0942cd859a5d3464f8d4504061e12166c30905fa087404b826d07a60b34313865519724e2c6ab51a7806e007c04b82e105be469c13683d3070a03fc5c78064a34f007cba6965c959f0fcc01b8031006a025c6758c8b2a1e2b2617e8309050a0a4c1438cf319a2195413683d3043a0b321f9c037006200d400f809706120c1c17e830b05c20b7c1729757234e33ac6668cd505d6030c06a93af15920fcc0a483ef159e116c19d8cdf28220c628d3d757006e469c6a3812123555d660b180fca34f091cbab801f234d5d5e01b8031006a007c6458c9d1946097417580670fae20540d6859fa04606f42cf8794aeab42bc65c5753825603d2ba7d051051220641594a1385c20b7c509574d8482091c6a2574782965d32b96c24119d55bf6ad5842aa6cb0c1c14d42b1a6ca0ac2b77c02d12c158de1dc89feab4f07f411e89d2a8570a1c47090292bd94a5609d9228a4a70a1c4c651f78046192c1029378a3cf19146d85147850e27fa51bc2e105be28765078a1d06b228da871c045208e4dda5fbc35f06a62fda86fc03504ea5be204bc0971fd7192c6d8c28727cd342620484c286bb0d64a05418ba3ee502a0bad72d0ba9025e04b835d031605d24dfd2950c39251e02f803512d10e3613096ee82eb05d40bec14b2b4e51e20bac38d02ea26fc0be8c91128e32c24dfc175071a36c44df806901fe4d724a3c2e105ca4d7407f80690f9e1f548ca9031112a21d403c92f70292215c07e8947228d05d61c6823b02ea093c65894732ddd05d60108175059e109c0bc91f2928f1254298942b128d05f6010817c937f345c9ee8d0328e6099411d90e31a11215e17082e52c6d0f9617082e51a2e215c6e2438d871a26fc1f28feb21be40c403c814925ee00b4929853123ce345cba38875220205ec2d896fcae8b099ca3956fda0d608ec1358d090e125c5c2ea953f88a653b62b38bcaa3cf0b8417291e6a1bf3fac81883e5071a437c929d53f00f1437e7f590df20620b84172807925ee05248f3c0fd092a12bc98b8dc4a1bf0e344538c909fd70f94439939129fa36fa7c5c1ad1a4300acb7e4d1d84d605021f2c9bf071a0c1c18589ad02d2345c1f287c3101a46fc648802d282a4cdc8358d091a0608ec689c1ad00560bac7f543e5935a40c403c81531a2626b468b86870cf60c1c17e94151a1247d468e88591a421cb41f28701077a28da4dfc38d19825d349ae80ff23ce200c7c5438d871a26fc66f89c3a65221cc9c849bf860e0c2c06d81690202052c06d89a52e560502422c87328f10e36183830b01b6))))) (q (q (q (ReplayFast.packedGroup 6 0x114c4ad8567189a5e2c7a690431fce518c9728f84a0875d447ef811d189a096c37f863f2a4606543eb89390ba2410c2048fe92ada5082bc5c40512b6159cba88fdf189a45ec7f3825b0dfe065446a97899fd25e1e8218b87851a2e1c458517b880a3134a3190371f0a3fa431a828d170531367d7917b1fce31347a697511fbe4a6c75597892ea23f7c6268f4d22f63f9c94d8eab023a40dc9638fe91f0a00a403287d7104242ba8bdd17b1f0a4cdc7558c4d1e9a5d447ef97872f131014a4e8e3caf0f5d446268fdf1e9a14b48bd8f85231e56442ad8fe90c5216046248c390cc615528bdcc4d1e9a09248bd84051c7a5e16101856d2f0700940629047808e411cb53517b8492564482c8fe8989b5d447ef8c4d1d5648a494d80ff02523f9c782849d2f06065437f917b0b6249e2bc1cc4d1d564a6c7f393371f0a599c46a84051fd24f4c71e57818d1219dc23157738d8a29c2626d7511fbe4abc71e97732ea23f7c981840512b63fa4ab896671fce1cc40ca855b0dfe16046265773aea23f7c20e8fe9255e38f4202895b2cce0654a64855b0d8a16046255751aee63c14ba88f4d2f0238f488a8eab0212152c202895b0882159c4a086270a1a3ebc3308fe6af03008cba88f4d0a965e047f4841d2a8253cc7d78fe7040a01143e2919529464204755578180465d447a697731e0a42047558109235e48226c3c0211b0d5d46bb98f05029603040809751031214540429781083a3fa497d87dd0fbe46540bd87e910be4cfc90a809d12c638f40158eab080a256c7c2927d0ace15dc99b823b1fce410c7d7575182965d42bc0d7731e0a447c99e8e3caeff134c7a9577d8d8a267abbdc43f1332195c29c8194aee75dcc7a684a900c25de420c977b1c7a0314bbe8fe90b6e3f9c8ef933b1d555df6bbd8e3d2ee61a4c7a6577b80c212a4bbc84191b1a362c01884051e020fd4755846108be16e401391311fce3fa41279662aef310749618fe8aeef1524220577589261b140ca5773825a12a42a584dd0de2057c6c68d8b24523aac01397711c7a00c48a684050ace449c220841d0c4e178c7f48fe70b5e173c45d91072ee6528c7d7577381da3672bb8c027007e030c9d781492a1f0684a8781a4aedf0bfc14d524f801a493aa60d70b04c6095c7e8520b82465302869c24f2e15313e362863b189d42c686983fe990b529c3e74c558d8a14ac3bd4c51a4124804615c6290b0216bc3004c2182b252ca5b9d20b16e530761d69464801f00540078056834f0e841d681a68ed3307462a8c4f0ed2307a60ecc1d0eca1ddc6284c1d98421d8460e4c2794721d763ae8c2b184e32123aec7610ed21d746174c278eee1d946134c858ec21d6c6164c278ede32121e4c75b0ec6309a1d3c2ff07920e9c85842b1850e0ac447054f78a4653dabb6c119269d237e0ac88df24b1330ea02812319854d1608e9344aed304240bf56278a3e589c21352df8e3a4b7aba0d741111d57fe01195fe891f2f2c2f58453091d5d9e018895b07ea1aac2ae857aaecb107c312861f0e8e19babb1c25b050e5972bafc14727f55d7613b9466aeb720b415a57558fba217443a9754aeb3101439e5757880a5292baac5fb08515d4e2d7862f2bc5529620d94a4ae9703444c356f782c65042b4dc3bd0a7621fab28cb0f0f51487e2a3921eac9b017c7a99149a2924f82b1dc27728af1c7ca2b523b84b6548c3eb87d51272225491d84092c9950c62a19430ac1f090c143923b2b8e3722ab6c5152861543e19680d4a9e7194c21f54ef86961bbcb0754d7804201aaa41c12f2a01158e0f885630b19472e8e585d4a8c715dc8a6545582222502734cea9021a39a29c5d18714b94d961899650a1bb128c92e90dd10b113f628184fd08314cae38e9456a5b3095c03545338a6658ea156c9e913b60ab44ea52bd849e4caa1f9c0dd0b86025c343867b05c20b7c1e983f304ca04e43958386a36742344b388b1000641a4a0550bda17a21d48ca80dd234f093c8f750bda9fa0372828c63d005209843ca40e98fea03a2003c1ad067600ac04280071fb936fe0fe956c9a2f000c8284d0382524baa5fec4af05c20b94bac4bb7883e446a5c7c7292c652b26101975a943f0c249b24a13826a52da508c2eb142d26ae0968bfc920316dc9f0473f847a24aa1f9c2e105be0f4c132838484530b8416f826b07e5037639f80dd1ae20a1c04b82291b7e240465889ab19d62e3ca0249aba5de038409a807b1a2e3644a7787dc92031cfc06e8d71059b0a1ca8742298e7e03746b882870452543c65842298e7e03746b88287012e4454675807b004e4af206ec73f059a025c18482e306160b7c17282291202007401e80dd1a2e03846758a1113562ff40918dbe94230b7c1708a0d0d0e19ec095812d1b2236fc3998a1b06a61c0c50783df1bad038609492ee81bb0b3416f822905c2283439f809701ba33aca658a1081bb1cfc16f82e104522834184830b059a0b8c1728901003a00f45098d53005203743e794d681bb40c403c80dd01c24fe2509d47304ca284619d8d9084531cfc166809706120b8c18582e50452007401e8a110476284ca65826519d6354c0d6802900ce1f3c81887b100f2052450f80851a2d287e17082e52ea5284e39f8d91142633ac99b82eb1aa5284e39f8d91142208ec04b82eb23de04846a987cf0422) (q (ReplayFast.packedGroup 6 0x38462f8f06a54b360c116928b1d5a101421e8627223e07047d88c1f1fda0a34bac85431e9e06541e0952920b5307e6c1822d25de00c420283f508a645340e0841d206a447c32b8515078e065483986c5183e4a94a429759059d4a2e0e08fb12516523c4a0528ba5164d847f6528b9b0608b420288d525154d860e090e11f614a9623491f926aa122a945c19524671b14a964f878182124a0e0d28b1e9e360c11692a51c7e03149198ead20f24cdc11d8f870406009496081ad008e3fb43e287c30f92196c20e880f2092221c21f81c123f214542b382cf1796234c2299774a467360c11680212466462c16787c50f86106c8ca9049277e48247f08fed264f196c81e52c1804a5c72952cd83045a4c0c7f6914d080a156cac9528ba51638fc9528ead1b0608b49618fed2a824abc7f0528b9b0608b46ca8d91006210148a693032eb236747f682cf061e0c3494596e6a54b360c1169229210203fc0948fe11e0e02149528e3f26065d647f682cf0526315a952c085266e3e1c015845b018658bc8ddc7ed040656328b2c52922c944d609492289fbf465443a883c9b1f1aac2314d839fbe3ab401a8d831fc2363c86d8f4ea1331f0c8df4d9382b2127c28f94b29b1f14dc21388732062360c7f08fdf1d5a00d497d8d851e0d360e7ef8ead1b26363c294842710ea21cc43b887d220240c4824873b110a202c03c807b08020ffc053839b03ce426422d91bf1c7e03847a780c10232063c24984bf098a0c843b786910936360a84cc529084e21d48808fdf1d5a516c7834fdf9fbe4bc47a74fdf9fbe50247f04fdf9fbe42640968f07274e05fa84ccfdf264e21d421393d90a2a147c0ca9099059d3f7e7ef948ea133128c26d975521ba3fb27efcfdf01fe5b24254815f2c4e0b3c2a096f702c6113cb218fe7a21e14427efc1091e0d3ebe25193f69f0b1d1c20f8f4d8c42186c142857d25813c1628b94f49d571514ab44e3d8dd6149c08080bf226936362a182ce9b17107c84c4acfa32a549a247c24f04823ec2167c2cf1fbe2b3c755848f2ae50b3e247822d159e3aac71e85150a6e3d3416793c9274e3c12167c48f045a0b3c71e85371e9a14d40ca8515159e3aac6c68d8b08c2117c01393a71e0a04b425492df09ba3f9c38790510c7a1a3c7c28795036215cc11d825b14a23eba71ec48f045a2b3c755842710ea21cc8ca903100f201ec0a4802725e247bcb248f4d1e0a504404082230f6118e631c85812bd610a2567c48f045a46ec7d78acf059e4a947a680711fce44547ef8e3d0a5250b2952d1bb1f5e123c1168537107a38f643990311c7a46ee99b8ace9fd31d243d54acf9fd23f9c7c2856d091e08b431e8acf0b624dd27f4c48f045a0b3ca0b8feb1f5d38f64708fae989b197c38e95a925bd299e8dd8428859f123c11682cf27aa3fa2527d2a510e50b3e167823b20f23aac5338a4f1f5e49fc1238f84859f299c5278e3d189a3aac247822d0042019c3e9873b1f5e0b3c13490651f0931365278faf2536299e247822d1fce18f45338fe6959f08ec13090791d55299e247822d149e3ebc71e8a671f0a4cdc75580212b29299e71e848f271a08b2527c48f045a38f452793a91d55293e71e8205149e3d34247822d1c7a192ca404a4f891e08b471e90811fbe277e011852901864eda3c2c6890af5123e3c28eab00be3134ba88fdf149e08ec4ef819514ce3f9c038865d1f0a07fc0d69779087a10fc28a93611fd216dc20284191c7a125483280250f8a44044078acf091d4d8631a974e94cf293c11d8c4d14ce45342b39361083a5e229b0c9df032a1e147558a67080a3d4c229914d0ace48a407f8c4d0c7e293c11d97511fbe10f421d86570a2a3fa4acf907d8fba416a533cc4d1c7a18fc4ef81950f0a3aac153977317964d8419985b12c7e3fa432b88d514d629847a68593018a299c4ce81ef20f958fe2c08289240d4d8662682050c7e277c0ca8a4f047627a432b8fe92c7e4824001936110b95dce6268e3d040a277c0ca8a4f054e464c4f486571fd2156c2c089e693bf5d447ef875913be5dcc7f387310dfe45eabb9c9df189a293c3c28eab054e5d447ef80711f0a07fc96e8405043614ac4f152dd8882179483d4a4f8f0a3aac62682a724fa22bc71e821b2b4e3e124efcc4d0c921e1475582a72ea23f7c52786ff1fce01c47c281ff13be49f410d89e9086e27724efcc4d0f0a3aacba88fdf149e1bfc7f380711f0a07fc32487590d8a116c96e90772b46277a96eca6b0bca10dc83d4a4f989a19243ac87851d564b740388f8503fe293c36290790bce55b6535907713d14b763ac97510e62293e3ac97511fbe116c3628a4f2b4629c28bdc52b14b543de65b829aa087186c65b86e88f0b410c71e8c4d0f0a563c7f34785a1ee45ec7f486530b6e410c71e8c4d040a00842bb85ed04761e1287bd0431c7a31347c292dd0fa61cec87b5421878206528bdd0431c7a0084b1f8c4ca087313482194211fd245ec7f38b87284d50868bd94211e9a23540ca904300c6313415397511fce1cc412d89fd0506101489183452ee55086ab68fe7080a5082ab6d7511fbe04748218c4d0a5a1014018946307ea3e14229973525b95086626825b20865d447ef811d2a461f5c3ea8939112a5082a13c5af284d50864ad80310ace0fd42ea84531a11410e202803107ea) (ReplayFast.packedGroup 6 0x4d049e54ae382f6175a4b8d3410bbe10624b7c021235e10024a4c5b727bd1ff6310861b03e616320aac405206d020e4b88949080a3efc4b78ae31fa625c44a484051f7e1ff47e3808302aa15042518901083e3f44572d52b29f92b8e4b88949080a4f547df494992e21ff47e380310106256c1fa845f12923f345718fbf224e11bc20e84691fa6156c5904ae3929225beb138fcc83c705640f14949810625c4bac8fbf1b0205546be87fd1f8e00c41fa846108be541c4ad866d21211ff63fe8eff15c63a944b88949096e00c40418ae51f7e5d64202914d07ea3f3435584972e16145ca06846312de223c2258449111203dc0a4935295cb2b8c6bd47fd95c63a9424e87fd1f7e14a4a1747fd92e2252404197591f9a51bc3fe940c95c725c40418ae31f7e038477f8085222a3f1c24e9229026a065407f94d095c725c404180e11dfe44547e3975911be3f3256acd5523b11f663ec940c92e338dc011808312e23a9401a90c521023bfc7e38085237e116c3e287e92c5d25c601181552b0246fc7e687c50f864654824940524123f1c7e9890123aa3f42041c0831f7e25c475292f11e8d020e0418fc712e23a947a38ad52eae4c7471b4ad59f9a3d1c4b88ea50f430454ad740839e8e25c475280831f7e258c29887a0810712dc7a389711d4a020ca4e8e36810725c47528f470062101404183f492e32bfc91480ff006a3d1c0608c3b1c6e03444b88ae31f8e116c5728eff025e2b540388afc95ab06547e38fd10e622b5257ec19500463dfc17591bb01492b967a3803515fe30ec71b897115c63f1c22d8023018248a406d808520c605043f395050f6206b47bf4ae39b0a3ec477f8fcd1553148cae449719876034471b8f4701822bfc01a8aa907ea0fec21b843312e22b8c7e3852d08b62baa571d0790bca48a46be81551b0204ec13d91dd0ae6467420c91410b7e428a554cc3b1c6e3d1c06080351afa05546c084531552361422f84611dfe45fc7e6950712e12aa661d8e371e8e030455489719fa6199c960897095533d1c7e3852d08a630ec71b802301a2030457f907902aa107432995a31fa22aa483d843716022bf42d0856d008e3dfc3e2950522025c5c0ca4aa987da1aac8c98ae508c62aa4224859b083218145714c3b9e8e030457f922901fe41e411d8405229a3d4c2b386ab08a630ec31385e51fa2317420e843b0a2a134c7e380d908c6567c395868910ba220c2bd8401092654140e8859b032a1c245bf4c5da0f22bfc8a685e50ccd30ee220843d09a6415257fcf471f7e35fc7e9866d0c663e047e385310ab2030422d8aff18763174068805117020fb45c68c6f0b422982848cfd30c6657ba7c0c0351b0a3bfc6bf8fd31e8e3e0497d4d7f9f7e48a401a8f4702aa35fc6c2813b1dfe06548848fcd27c22404b068fd10cde18f487f4d7f9f7e3d1c7e385310182277c22d85591c6e292451e899907da568c0288a5514b216844f14d7ba8123a9242ad4a7082610823dec0230f7a224a041cfc7280a1f5444a91030fa61fac3e79031004e114c08c8d7f1af644f4060852d010602942628189031e05441af831b00f60f0c42a828f107141d60a994f69b2b14f420d843892ef0214085809c92e301c47bf496f896e03fc01883f508a64d147a3940d111e40b48ec8eff025606544b7825d28c63dfa4b7cfc7298206524a4c10d0232048c77f8f4701c23a9207dc44b089203ea4a1c73b1b29186630c907489e70ebc94744ef89de25dc4b784f3128513be277897109da2522847d091211d4a960e096bd04923a2a5b9c1c1288e2dcc74c528ba8ea4e5c97b442da5ee4e5c2165053804a414a71ec20503fe38720a6c14d1c79123e125848e8ebb1cdc3ae43c98eca0f2247fc03711fd49be0139648a4431074a79517f804645fa8a9c63d27cd111624b84449f5f15047d74229826a08a281ec11526293fb601b96f89fc3046c98a4fb1883640f27a7c65f29293c1e0b3962c889f107cb1840b18162113a697c0971a5d36ae06e8daa9d5b107c9104e3f8046538a6cac02300853646006932c9b071b9c20c4c1f8f761f2a476c085021a315a0e0d28b1d5a00d460f8e3f03823ec41028d911fc223b47a7806f01fe04a4783802308b6454a476cd83045a4a2c6ca82cf083636447f081c11f62307c71f82051d5a14b489b87cb0f861f243dd90492206221c9048fed24de1194952849308a62f2c2b385ab0b4e189c324857d032a150c47652a58d821b140ca85430cae1d1c3d6851107665812937cc1f1c7e360c11681c11f62081494591370f8641249048fed0f92221c6c88fe10a5a365416784910d8a234c0ca4d95983e38fc8fc88650f9a07048cc8fb09b23360c1168ead183e38fcac082cf1b2211845e586a52649364660f8e3f1b0608b4ac082cf09463ab402f841b08324a2c0e08fb1040a36546c8926f08be44c401194e11fd949be60f8e3f1b0608b4ac082cf0a7a106c756805f1f5e4c947a786e30d261cb44698fec9d5b07047d88c1f1c7e0814756926f257d4a2e60f80c31c7d49be0e0848e983f070460f823b24fa123c7564c1f9b0608b49458ead25de03fc0e08fb1183e3fb4146926f08360b3c95295af1e9d4a9697780ff26c149be0e08fb11b0608b49458ead183e3fb414692ef01fe00c420283f5223e134c7f092a5059e11a49378f4f26c3))) (q (ReplayFast.packedGroup 6 0x422e10281ff1939415601995f69f67329432d8c9e9f5b4dbc64f4f73826a09ea79dc5d31162484c41d8d6b093a2ff46824a2994360d445144ea5877628da072c81b035a48d43d980e5281520262ba880880af00ec02b46159e82185479f4e99849e042408a8edc9cd300dc1fa4e2b9cce091c7714d61874a1d4a6adcf93048e3ae2625d5b9189639b40808e7e98ff3a9437f8ea08cff19fc23141af805e06ba63bc5b12c1d312e08c90a09893090c8474c47ad7e5aea4dec0271379060e12781829887466c78c4c39882e00725ddd5571ced2e4e3ad870c8417090484741af841606ba5b9cde504063a225a2c10d02123b0a59ec52b0a2e3b224dec123280a4b9c052479d8f3a0f9a4ddc9bb137a1d6c4dc4b3988d22c7a59bc1c1047e3a8230ac51d0a323cf22d1c6150b452cd6092822c92631b1478e48e984965522372c6e50eda1d6c59b48bd926224dc23c8932835f06bc0ed45ff8bfe22f409196f2917b17fc73448698d721aec3d246e5966a2ce43b08b3c8c2b22f4625859d189117fe090810b2169168e6238c430b2e31122c2c5a318fe31e45c98c76873f0e7c1a341ed83da41521ccc6db07324fbc47482430b0917de011845b2c5d06863f3902d21a102ce0598e2b03424cb2196c03300dd06860598e2b0c2a3cec01185f7045a030c4ef91bf275e3eb43e281490a8246548408e9924de47cc77980ff2dee06840d2832d211517de20d86151e7615140598e2b018610fc01185ff1f5a116c2fb45ff816638ac2519579008517de0598e2b0186008c30a8f3b255e3a6401a9229218a03fc7798085013a1f9c3f687e920921f2444184012412011c2cd8fb30926195c2958194816702cc30a8f3b0bee5d6411645f78bfe189c30a8f3b016617dc74c842910ea46544348b451f5a128c013926f00ca3bcc07f806102c65bdc9fd88dd034a02c41cf86e50f364fb42884b458bee356a434c5f71d32185479d8869016521e624083fe8bff185479d80b30bfe59d41168907148218cc323863d1f6606540e089010a8e53a47d645ff8bfe101411645ff8c2a3cec05985f71d3217fc434c54124b917fe2ff81c101664f547d985b7214517fe059863d29fa295c439852920923eb42519209294e107c7d941e988524df41ff40b38166101443c40b3816607a4167803100ae00ecb138b73045907a643c82cf0166185479d84050a9e597c02d86270cba195c05781c11f6644242c085af08d221744318c312c26216c2ff40b3859e185479d8d611aba07a4017820b25b608b42028b45016657c40b08ef3093e2dccb2f865d0cae07044348fb2968b4b6c116840503d2082c5a28b73832a185479d928f03822dcc7d9841d224e3eb439886ff29921b146294b73832a4a3c0e0863b0bea16042c7866718912d1696d822d080a07a410582cf0c2a3cec2a7965f0cba195c0e08fb30b1e16044348c3909d22d120f4c1e910f34b6c11641e9880a2eec2fb8e991ee600a40fc82cf22fe07a494781c116e600c42b692d71de621e4030973ca2ff10145dd86151e760864066803100a92eee0268039059e17dc23a962708d208b4947828316e62eea43cc1ad2aba4dda2fbc6151e7644547d680e11de6127491480ff11be0b3cbac822d0a5245944478895209220ec43c84010b5a10942be86270bee3ecc20f861b0e8e191c0ca4a45820220de0a5945d2e7d185641b8e990c2a4bc411646158c2a3f6c16746158c2a45fc7d648378c2a3eb491481311de620dc8bf8aa9059d20de30a8fad245204c4779817d0459185641b822d148a10145228615106e08b40b98e2b0a5a0314068845b1332265c2a195a32efa0652522c837045a4a3c0e0937b059e20dc116841b0876150c0ca86ff096e29129bdc1530a3a5c4a947d2c3251d18561678837045a3c142028e2a875f104c289892d0c2a0ebc2a187509abf16fc20c4d5ba8123a6241bc531272221cc43b887d20624124442880b00f601e4a75839b0232030422d818f1abe356c24986c50d8e10041e18583106d4d8629586ff2b614d4e37f9110a65b560416745dd8b7217745e55315ae764c9296dd627059d4b069d39768a51f40dc7d9525da8123eb28ecd031107601e424a94249e0b03148fc846910c2221c78251cb82a64eba8ddd2db25ed46be1ff8f8508ca469e209925ca2ff14f420d911f1c56031401f81730a7a106c068977b0d263eca8a2d6770f8544269588fb28d3b1b24839869d0bd543fe9df811d228943f6ad5942c802f16dc09884a904de195400b886f0bdd430e03c83ff09da109a851c41f1f0a1084b5a8194a12321d4842d195234d41560f4801ca053157c00e4fd388d214842454fd18ca610e27e6c46d28861a3c35781de865f14c49bd9390838f0cbc86141bf838e000c0df4fc79f8e3ddc1028e209f8f07fc1018e2e9f7f1fd440d969e9f030ceca4981ad2232502a7bfc07f205208ca7a3c1531e3d3bfe1498c509c6f15b479646758cea42126c0c55f0369140628093329aff1a2434184b49afb44040bd91ca9af7080cbc14d55804a5a9a63ac663164131760e0833b1db92be65868af108f22be25cbd3f505a52e4e2cc8b968b47168c5c98b950b262e625c9c5a10b3631d22d1c5a30b2e16745c94c3b8cc60d12590c5432ad12bfeb2c938f208120269a090fc820f041c984814b00020624404918a95fb) (q (ReplayFast.packedGroup 6 0x505467980210ef209946ab856d2bb91de65aa877916b91dce5b88b910ebe1dbc3b98c72940314746bb49e581aa1d0a45fc56706120bf42b68d45229a087c973482586120c2ca6d43f380ee286403b882507e62792300c5af0c022fbc5f688bf0eb62b8a4f2cd7918a235c21f9c82500ee0c2418382a307e61a1c33d82fd0cba1a043a880830d962864505482580ee0fcc412828706120c1c1518405140120964f28309060e01dc1518825040a28644ea4825904a289c184830700ee0a8c1f986870cf60bf465c8cb1051a19743a886cb197a282e50a8437140628243b18a0a904b279403b8627104a28c465c8c9d0b5e2e1c2e84a31840a54249c78cf2904b01dc4f28309060e0a8c3138a3120aa00cc2b38a192d5a09c451b8cb91946445c91788b1104a58d42eb4a37840a542a518c0770c4e422c518856d2a12355a518c5c30cf61a2c2bd908b050e2d8a513c0770d01288e2c08d7894330a1c1498d78942b2f8c5d28be50bca164c5f049e580ee1a0417e830904320c1c15189e503a228546bc858105262e9a50ac1d1223927961f982fd0612453410f43f393ca358c03b8db307e607e4313950893cb01dc4f249f9870606a21f9c07713ca0fca4f6c02f2bed0fce4f683f313f2081465249f980ee0fcc4f690a50cd127b603b89ec87e701dc1f989ed93ca358a1f9c07707e6279606e85c30cd1275e1758b6c8f3716c406e43f380ee19a403b8db300ee1a0433d8309060e0bf4144829d16a62d942f28b630b261b3c5b340778f36194c2e180dd00ee0fcc32a80711a9242840128dbf1ac51e6e1f9867b06120bf43cd8dab2142196c32b821f0d96375c6b882050d8a27aa3cdc3f300ee1e6c32d89d7012e329499b8d4913b70094101856d21c5275e17e867b0f36196436583f300ee1a2c343830904524cdc396821d0af6276c2b689d71ab2351c38089ec93b70b8416f8a15144627e45328a63058e0d647528a3093af0b8416f85a10ada289c50c8a7106b2351a4e9c68d0af62f2c84084628f3728dc17e830907e6087c03b868b0cf63cec3cd8ca5193a025c4e9908b0af627924e9c6870cf60b8c17082df0066075c13890db194648a4655873302521c2487c8c908f37189c03b83f3146e3cec33782fd0612087c17082df040a274c4eb89d91a4a36c4138822d06a20d644ed879b13d936c6345867b0af636c46a44d25840a1a2c33d809702e63ecc2bd89e51a4a09ea7d9d0550ace410401190449e771a1c33d82e11ac6025c9149081026a04a46b387331aba341452fc70921f128de1f980770cae0bf4184821f0d1619ec52f8a372a0a15ec6a28ac91b6315b44f24a3781061a1c33d830705fa0b8416f83e30e5a35743808a29146d297e17e867b0d960c2410f8687060e0b7c6d8950507c61cb452f820513d6275c4ed89ed06be3a963b781949b631a2c33d8309211615ec2c6928e94bf32f47528ca287e701dc1f98db100ee189c9b78f3b1b624dbc6d5868b061201dc2c6867b05fa358c32c97450d9615ec6a4856d14bd3cee6d58097222a3eb4ba294c51ace35742d887091e753eb604b868b0cf615ec7d94a5f9f5a297a7d9d11521693eb64fc8a63058a166c9474db180ee189c7d68db1050e4294a854db19f660a9c0168309060e0bf414d8db107ea442404b8d2f07c20a1cb1b822ca21319ec346911508c536c61848307054e0a6c4a3804b1b6236ac1439109131a03046974fb38d1619ec9149505027615ec85a4fad80ee0fce20e867b0d1a10147a9917f08c501de313807707e63eb47d9828711c2542c3ee90a5232a206c6d5971129453eb61f980771f5a3ece66c91e701b93eb61f9862727de0fcc03b86271f5a0a1c4b28ca49f5b189c1f982fd06120a9c10f93a9193a4f7a1f9c0770c4e3ecc1f98d6313033eb466843f39f6601dc9b78dab0c4e19644c08cf919b2322c9c685b1199a0fcc21449819b5642f46dc8ca50b620084867902726fa26027d9c07726de189c7d9865924ba36ac8cd8cd8a4bb01dc6d585b105fa19ec32c86cb00ee36ac31390bd204e49746a4542d877a28daa09d0bd1a153ece6b1936919a101de313865b0ca63ecc03b8cd11ae2009c03387d7127216c42e88567229901de313807703f2543203bc6270ca6195c7d9841d00ee0b8c16f9413005e0774a12c56727bd504e3298fb327ef19ec34593cb8af6453269cc0272ec501de6758dd7050e2e0c6a980771a720f96017867b0d1a10141fa912708c501de14383c100ee05240a5815307c93ece329865b0c4e3ecc9e58ceb27df4e3c85053cb85fa0c2410f93cb27bf410447988b085670a1c82095c705654f2e9e58c9d8ace15b49738c9ca797159c2b692e7199a4e3e14389649f670bf4184865b043e194c21186271ae233447d990cf0fae24e42d890270ba235142b392e6a6fb1f5c6a48701127200dc11685d104ca159cada536f8b86195406e8d62a65b206c92650a58b86037417182df03f207fc6a4802f214a075a98cd31920814b9e01b95f6a51f27ac4f3859313c949766dc8dab0d0e19ec17082df28e60994163872d045a1c043628c0f18360d44617519b8b6233e429a889d084a33341f9c87507e605ecaf08cd4a2ff4bbc88f84052efd442688a8d9f01c242d46858567093a4c8285ac67b0d1a504a850c0dd194a194c6584d258ada3494847c1352451) (ReplayFast.packedGroup 6 0x85c11bc0770d1619ec18482fd0d9e08d62c68584819f1a2c184858d0cf60bf40db830904321a2c067857b00ee06ee3678584819f0bf40db83090432170c06e8d63019e06e403b867b05fa101436796d483731a2c184858c819f06dc83c8cd12e9a06b417e830904322b2499a807716b60c242f68b570b6e5cdc2c88b5880ef01dc11d81bb019e06e47f6974c837706e40678077182e06e4031807704b65cb20dcc1b9037608dc067807704760c2417e824319a208d46a24237819e01dc11d830905fa354c67582358bfa49f410f41bb837206ec0678cd100e235120ddc1b90376194c313823519e6160490492012b7d08d617e867b0cba1b2c1838653019e01dc11d8309053a49f410f80711aae356484582890d8a2d9a0ddc5c301ba1dcc66c41b9819e01dc11a85c301ba06ec0dc823d1ac506ee0678077047a09146ae41b9846a06ec50981b88377033c03b823d19a106e617e82350cba0c1c32980cf00ee08ec184829d0d0206dc10c82e105be0fa41c385e314320b7c11b81b903762d8211ac0cf00ee0d8411e8d70819f01dc160866107ca033c11a824919d508d603b82c10cc2033c0db838c819f0f9416082fd0cf6198c36583070d0e196c3a8866100ee08ec184830b05c20b7c15d8dd71aa633aca3985fd19620b2412581c1046a0e1c1c296ed0e561354067860085770b0433186610d0e19ec1f9872b07e60f9403b823b09ce51cc2fe82bf05820aec1c8807704761984331823509dd180605f9187134513be18582fd019e0f9418382c10cb601dc1278cf31916331c05f81692e8e0a4c54843f387ca01dc11d82e105be13bc2fe82c9070e093c1f945fd85c60b7c01b81d689df0f94273807687cb0e5c03b4361849201da160c0770d0e19ec184830705fa0c2c1b083e50b86195432f80dd0d0236cc3a886cb1b723524123824519b208b4a0b8229194a087469780cf040602fc5568ab1155e17f43b28aa505822a9a1f2c077072e0d846d5807707ca139e1278ccc87cb01dc1248daa846b0f4c11a436186c20f921f9c24d19a90f961f28dab00ee08eca399337049e322a1f2c3e500ee08ec31380372d5a07e4011937887cb36ac03b9337049e33621b0c077047651cc47f42bb8d0e19ec33086630e5908d6343867b05c20b7c1c3838502721caa03bc3f30d1619ec27782350cc201dca3993ca80ef08d403b83f30d020bf433d86630d960c1c34387510cc20f9415d82c706c2375c2c0829317b22fbc3b28bec86c30d8414983e486c30f942d783f3058a08d427786610c4e4fdc4f685670ba222c44458c2a846f0bf433d86cb16c62fa42cd8be6846b13bc27383e507e6189c11a8cd92e8a35241498236846b139c1f2862707e613bc14982351a9208de2c08822846b16ccb86821128e636ac4f682650ace08b42e888b1117641a48838235046e000c19d836100d6342c6cf89ab1fc113be1f284e709de209466c92a7194913be41283e507e601dc343867b060e0bf417082df0cc2198c3a886cb09de00dc36887630ace18043bc8cbd12320aec163826519461cb4380829317ba2f541a88bd692330f9448c83f28c030bf433d86cb060e1a1c03b87510d020f941f98cf90c022466b5682bf05920a4c5d18bab0eca2ea2300c3e519f20c1c34380770ea20fcc313867b05760b14132872d19aa0a4c380860117e6166c5b4477987e613bc3b1856707ca1b442d7862726e11b46277803707e60bf433d86630d9619846eb8309061600f4368896889df0c241f982fd043a198433d868b0af6198c36583070d0e01dc3a8868109de4fac17e868d061610dc1f790fb13c913be33d868b0af60c24183830b07ee0fec21b843321b200f48f5850912d20184487817109de37142b68d508ee701c46a44763806e4b9c16295b489cf0f9477f80dc87cb01dc1f284e719710f9603b83e51b661d8c85e8cf28ec701dc1f28db301ba0fcc99b938d1aad139e03b83e51b660fcc27390bd19e603742e18fac89cf42f4ba28cf287cb0fcc03b86270d0e19ec184830705fa0c2c33086632cd61d443658ddd0ec60f943b98779058e4fdc4f682650ace366439685b1080a39a43808bf50ba210ec02d8a751162106c41d8dcb09ca139c6344779860e0c2c18482fd2cd61a04345867b28e615ec5e68d568ee70fcc3b186610d1619ec10893ca87cb1d8c1f982fd0cf6198c183830b061201dc330966b0d1659ec1f282c5042215ec5de8d5687cb10d403b83f30cc2198cb3d87631bba0bf433d86cb0d021a2c34393eb0af651cc1f28265058e34fc6cc872d28591d8e03b83f30cc6377417e867b0d960c1c343875106160c24330966b0d02189c34582e305be32e43b1967b086a1dcc9f5857b266e00dc67981d707ea008413282c728d236642e085b112321c0420c8967098e049c6e1477380ee0fcc33086630ec659ec343830905fa0b8416f82c9058a08747349469070e2eb46cc476380ee32e41f982fd060e0c2c18486612cd6189c17182df0ec60b1410e93370b6233cc01b81df0ace4dc23b1c07707e6198c6ee830706160c2417e86612cd6189c17182df0ec6080c6ab933719e6008401b81d704ca36642d896728ec701dc1f986631bba0bf433d86cb060e1a1c3a886610ee60b1c5aa8b5f0ec62d723b9cddd060e1a1c3a8830b06120bf4b35867b16e21dcc378872d0e56)))) (q (q (ReplayFast.packedGroup 6 0x529445895751db5162e0648df5017a3b44ac8927d005a3b7c11d826b005606b44958ed5103a0bac408924303890bee2309132819302f476884e71dba4f4cac88ede817b139c76e858b1dbe4cdc731824f19f633fc9818df50042433c43887cf2cba02f4064903120920a4414782fb00f247e4400458b89ce3bfc76e44e789ce4b0c76f44ef880a55c2273c4e7260637d2273d27f1da2080c01285b7083a19841f9d5a100890f963628958872b56dc731438d8c4e191c2f7871f1dc10e1e2979490870b16642144329a8123b6218cc2411a2e4ae2177c2031e69083e044820e85cb107c328911a85af0b5c1ca903f05c10b8e1d286e885c31a641af82ee83db00c40f6907085bf1a8c19482f6816f02dca2942c1a5da15dc94b85b909ae4be215fc13b296d0a761ef921e842f0214984403d819e00f4026c0d7057e0a740268dab2e1a352412381ad0cf60bf4367802700ee0b8416f82170f9e203490b8d9f058254f44d5822d28260bac690833b037a16845fc42c1804e40f40354217835a009c83490490f6242bc8fc80851b6636949668d0a809b19ec17e86cf00ee1a2c18485c3042e1634160804d0b0a15ec1329472842f0afc14e822d01ae0afc14e802704c6048403587cf20921f5c49c85c30cf60bf436780770d160c24346830b21f6163420091f91b4a16c4160804d0b0a23041f685d10baa18ec2cc87091b722bec29f8d9e809b0a7415f804d04225c2410b8d48858301dc345867b2daa168c108857a857f00c406b80772606101421e83f508361a1c183875700ee110433d82fd0d1a1b3c231854b0a92134c268903d00ee26e43728d432b5e373a14ed0bd01ad08a63a3909a843b1fac0dcc0850bed05d63468462807b0c241858077007a1a2c2c6867b05fa1b3c0ba8969122624442cb891482eb1a2c184858d0cf60bf43678077006e087411496d482e3165c61b40d7837205d466c829d046e0c2c33d82fd0d9e10141848307007a05c466f896900c20c6446f80d719c508de202822986120bf401b83f1043a08da06bcc8b00ee0bf4185841b087e150c2a28cf9198e035c36280c5133d05c60dc817519b20c2c34690fb0d160c242c680770d0e0c1c7d88ce323f211a443287e525ee331caa089ab19e61d5c0b88bb504510a760dc817500ee336415f8d9519c61a2c3438309060e1a341859591088211c4679858b0eae152c663816f2e8e0a7215fc1b902ea336403b82e105ca0afc0a49747198e1cf4b3c80fd17690afe0dc817519b2337c03b843d0882106c28a971319c50a76234822996962d342fc8b4882eb19ec3468035128e05d494d933700de08a414e84d308c50a7603b830906161104202803c84531a2c33d90f282eb00d4343867b05c20b7c0ba929b0452420499b806f1b5608b46cf87331a9204a438482eb1a16087e19d8bfa82eb251c184830b007a5d14a0b8d4920f236ac0d6823b04d616c4116821f135a367c85a870900560bac2b38174843f34bc183830b05c20b7c685816902960cec1758b3e83771f148df41b981ba025c0dc8035037633044d58bfd19be338c9ac84972af906ee0dc8035006e333400f80dd01cb021412481ad108603943da87dd103a01e4071940a837306e406e85c3012e1a2c33d89d3037203742e180770d1619ec18482fd0616333410f803d0b1a15ec31e856d188a01340dd421f8372333406e8969042f170c345867b0ada15ec48741b981ba01dc345830905c60b942c693370c7a06e44b48c39082225e42c08cf30c3e0a148a941b981ba18f434583090b1a01dc33d82fd0d1a0c2c01e9473042208ec4f6856721f61b3c2d885d12daa24e402583ed10f64ba43a140cf853a358c06e85c31e760a746b180dd019e351417e83090372087c2fe823b0c7a26020dcc29d1ac603740678d4500ee18f40dc9709042e159c15f92e6842f0e140678d45005e0b8c16f82c1042e08ec0eb4385853a1e6c6b14217853a358c06e863d26e906e614e8d6301ba18f40dc821700ee0c24183841712f20a6c1c242c1819e351414e8d6301ba18f40dc802f042e01dc184830705c60b9414d82c12e1230e44bc83858c3e288a160c29d1ac6037431e8077057f013452042178d160c2415f948d053a358c06e8077143e0afc20f8a191af218b410b42bf853a358c06e80971ad616c4a7e922710ea3414a0f89ab1acd0a760678d4506120bf4185829d193e23fc10f8d710bfa22fc11d82c1057e536c66842c1883a033c6a2829d061200dc183829b05810d8631d8082858301dc345830905c60c2c172858d007a30e430f42bf9af216bc3149370853b033c6a294631ae2101403b903506120c1c14d80771af21a0450c8629042f288c5f540cf842e35e406787dd23e9033e40d82171af2033c11d892a842f085c03b829d2566358a14ec29d019e06dc9fe80dc853b085c06781b700ee4acc6b1809701ba48a42e18f72842f0c240db82fd042e033c03b868b0cf61a341858ac9053a15ec2f485c30bbe03746b182bf10a60fb436790fb15f610c416080830d8a25445cd8b8b144611a430d84fd1ad50b0664f82fd0616153c2a18d2901ae35ac062846915550afe33d868b0af6170c06e830905fa085c03b82e105be0aecb6a86810bea2dac5b78b7b16fe2df434c86db06b21db4327870b1146231a15dc67b28950a7618481b705fa) (q (ReplayFast.packedGroup 6 0x21c2548c0c3004e2a442bb80430f862a943948273289e5a02552d5812cee0b3a548c0c31522477c0e04a918a962a448f08efb07a602acbb84a91946246fa532cfd7289d28c601387c50f864654a5195812da1289e01380c300861f0c51393d71462550477d4a27acee289a518d3d7040653547924a27ab023baa39ec995147a599c39e80af170228ec23e8a4289cf030c013822d09ce289c77391df1e2209b46df8ef4944f08ec13282731dea3c44143943c89cf343468580c3144e477c2738f10944f00fc77392a91e26477c788872911963bd410d95a694471b142908490943f1ca439086669433114c2494a0b84b651ea4f6c5250212048c01380631e1a27b477b80c31416310c12d887094173bdc10291390f8640c482d8f1b083a194c504c5b7084127b6091852502123c3403189ed0cc2478462149ed822a042405e81230a4a3c3475595811e2d1496084812300c614942ff89ed1412282c50ac26d0c663c6c2db953b0c8e3c72505c0c3004e299a504c109024614949d48ef693db14940918063188618f42928123004e018c4f2d5951885232e32a93e48a4b045408480bd024203fc46589b913a64aac7848efd0476009c292824f1e491496061943b189a14949db49d3818651ea4dcc0c312d1232e0618027119621c24c0d19d227d232e0618109004e048446549799c5615dcb5b48cb8476521c5338043275e14d428f86270f8a05248ca88cb12f221648ea8f1e92f3093c79348cb8b6e4caca9a88ca92d30904a3d494786060bfc0b7492ba682252248cc4a30a7e437426c49118b6209242e848ff8812173a28dc4970dfe146a45fc6e321d10e8e1d1816e900316dc329869c8edb128caaa44bba202219c9e684c080db09bc0364425884a3874400822d117e277c7c14425900208b445f8f830a52505c0e09079047616c43b68425272a21d44398877093a05ec82488851dca17442e9840101c238dc25d85931f0d230628c84972729200645f8f8308b6200479681191182473c16748c190022304068929b038222fc79680c11f0631d40ca87310dfe2682460d29b038241e411d914d2606159c0ab8f88900322fc7c1880108b6230470e92ef01c203fc772849d010a12fc447902d2eb2434416748018a2e2002460c8bf1f06116c01a9229218a03fc772849d03721fac44984bf281a20062958800917f230499d8ee5117e08b499e8e1d282e07042d89257118f5d5c16748bfa1023cb44638ee51e0204c46c28e1d001a007c05f88be918f42040be8f2c9183420479648bf8e6a05249d748a3804a4eea445c4af01ed210e02288258b321002411c02b01c9207628c8497291120060ca8c75059d1e6e2cc859526e11de612d97868ee716dc32a90a28edb192c31e80b3282e07023b2c25501651d8e2dc926a8eaf01e49cb94fc8dcb060c5dd46db81b22f2a074cb9d02b2127c04280e90fb91b4611d824120f23a0a365c08b2cc11a2e20d84ab083119ee25780bc8b3f1b1450440bd817a3b4c2cf82411cc608f4768824300e23b722cfc59f1dae19ec731868b1dba02f4769958f1bea18fca12914c8d471484632468b817a3b4c34590e11dbd1a2e33d8e63017a3b4c2cf8ed70ca616dc3458df5229a518c2b392e31da11a2e2cf8ed7083a19ec73180bd1da61a1e10283f380420fca33dc59f1dae02f4769867b080a37d410290e11dbe10743438edd0ca616dc21087c322711a1e05e8ed30d03081431f950c8cf71a0433d8627017a543476946818b3e3b5c05e8ed3040a07fc6fa8ed125de4b1ca828edd050e05048bf841d18a23b7a33dd07b0b3e3b5c05e8ed30cf608146fa92b31dbe156c14f86350b020a345f5467ba0f6167c76b80bd1da619ec93e92b31dbe156c31a8581051a2e645f581d103d6086417f82a28cf741ec2cf8ed7017a3b4c327863f0c6a3b7481b8ede8c9f2efc8c98b7a8c53194c31046018b020a2441145fd8c964da22cfc0bd1fd63b4a1cac42128650e369d588b6819314a441a40bd872a3b4405e8ed70192398c8288edd005618049ed84291dbe191c2db8ee10bfa47bc3eb8815035a0e341368ed505d6167a1c6c3951da206b42db80bd1dae191c77085fd25020e342b38d211da918061ca8ed10192398c43a919529b103261ca8ed1017a3b5c0648df5282e3b742b6863d085241e443a823b26e517f60648df5282e398c1ca8ed104760974a9d8ed4872b17f476e80bd1dae0e5493f885f1dbe21dc9ed45fda66e398c01380bd2b2e3b5a2fcc0a901a50e5693f92091dbd03260648e63266e0e522d1c5b1049a2e821cac0bd1dae3b440648e63006a0a549c68edc8653134c26784d72281032605e8ed700420324033919510ea0ca4a7e8edc865302f476b80210192019c8ca887527b63b7c3e9873b24fe419476840c9817a3b5c0318d0119fa08ec0648edf27b621d48ca91f3072a0ca476e824704963b4476a84e78aee4a5c2dc96b6865302f476b80c9257a3b7a064c0bd1dae0ca4127824b1dba3b542db86552a6d02f62738edd017a3b4406485a31cc609842028a691be9168e2fc885d0b4517e605e8ed109ce3b742b680c9101e41e4202823b1aaa37d22d1d20923f23b7c76d865b2ad214f42c5d0791a3a48a20abc5af0c52055a064c4e71dba03246fa93031dbe16bc8a68567017a3b442c58e6304c25b8431495b90ba2) (ReplayFast.packedGroup 6 0x15042038c3c882b1534aa343a79bfa380c31e944910ee22140d9c4530a49032e701863d0196136c26f85410de23804a24926310e9032e6498c91094a129ca2190511bed02361a280cb02120234090822d03a6045405e80ff03663c5481c83d70e4215341d392df094e105427087a90d42550c367838905fe0d32270d2df094e50ec81c83d70e4215349e7928d03460e245d78273064d10563288414874f0f5c390854d074e13843d487470e9206a4a3281a489c340e41eb854d08571a84a8a44158a9a59940d443a787ae1c842a686690f5e1eacb32954303460e241d890b283670d140658109011a3bd4090822d1a1a342c0e98115017a009c07f87590366128c2a0943b1e22528c32187d7127219bc362803111ba136c31586f10e4e117c4bd94272a0e3c4a0d9c0cb02120d141d38f0e811b04841a280cb045a074c08a8109017a03fc0468f0f03663c541d3c46923f2218444382cb8d8a3f4c04a8a2283670f4c39084e0811b00c41e98d0d1a16128c2a0943b11ba1db426d81a9034a02ac9338f111e2a117c06681670d8a18eca8c808d239a40bc6ce81b318720fb400e856512f6161c33240cb822a042405e8415019603fc090802703a61dcc3b7893108560f4c39390bb033e1344364814905961b143ab8f268597293404a899e819703fc0908109004e045405e81d3082a1dcc3b7893108561dbc0908109022a02f40e9841501fe1dcc49886cd07a6032c35d8d230a6a4e2c2a096271a29032e20a8115021202f41e982a7007a0b2c3b7812103a603fc3b989310d9a032c84a81d3022a042405e8027074e3c9c29a96270d8a5b2c78f43a78c7a1e549f3823b2cdd0b2e07f81210212009c08a80bd03a610543b9876f126210ac08a8109017a0d1420a80ff0242074c3b980270ede24c43e883cb0d9a1bc44bc8f270a6a1b1441a8a43047601441d382ca92f3093c03387d7127218f484647d187960844132940305960a64332442b8382065432085350fa210aa498c54d0e420f7c0d281c102921d5a3b7c0ff0242042408a80bd03a610544bc876f09c315340d284e12de2118446e9465076259423b7c0ff0212045405e81d30ede2374b138f228edf03fc0908109022a02f40e984150ee625e401389310edd25e61e988dd25b524c607f81210212045405e81d3082a1dcc01385351262191c8ab4931919208ecad6824f03811dbe49885350ede15044bc476f94b629643b78a2e92f314d44918647085e21d48ca806704762ebc8ea81c08ee71dcc394943b2a7a0f4c13688cb071e2ebc32f928d2a8624c4794931b1e4524c63628a3914e21d7c51a4773ac4e0b3c9ea87731e11105638b8414918b182c3d448718a6a20f23bcc6450e7b096c3ca462ba0e6568c1fd4415882a042401395971df510560848027024210543158ef2882b03fc0848115017a074c013841528761ca439e823b04e6019c3eb9195102a21d43bc856717723bac0ff93768ef3019c8ca88750ef2145426e84130bd6189c21447799fbe019a39ed43b0482019c8ca88750e7a2ee468a473d8e52170c06e8a6509ba137c28a85b92a6a189c2154415822a042405e81d328761ca407f85c301ba009c0318d071df2147c41a823b14ca137c2dc897883a7048c27381091bfe03fc08a80bd00c617fc1a28f0d03a6105401389e503a64b1cbb58ee883a7192c31e86471dee3c6478e83d31e9e09b438f81d32dd1105638b84151ded1c5e013862b8c964aea20ac02707a6105428a8427106a21cc11d903100f201ec0a48285033e0144165441587a606940a4875700f23c648188a1528bd0d162738115021202f4091806301fe0d142ff8dff082a3bdc1e987170352033420284412cce30ec49897590c551c5e09183450212105477b8115017a139c6ff854f0a8a1014a6489310c573c5c6888d0f006236741878475087711a461b441582460d140848115017a139c6ff8d111a1e10542a28f17080a453401883f501b25e04355868f088e4a8220ac405048247bc3e790310876107482d8f1a868b105408a8109017a139c07f834501d6009c31588dd0e7a152c1e990bb034a02ac47280d48c57152c37887210e2e381c3bc8e050b5e18ac4c18df907a642ec0d280ab01aa0bfc47287510946106c8368a750a111de6aa0873daec637e221cc55b18650d1607f8109022a02f420a9757068a17d42a58121229a10142b38441224e1de420696810872287c05944398212045405e97570a96101401883f508be11bcb3394c915c202e408a8109017a152c39e4345822a042405e812101fe10e42a595411e123c8485d8469080a03340579667068a30dc3628f28887310142a58441224e103420e9681143e3c2220ac115021202f42a5812101fe105421c81c110e23c9420e911e90e3152c2fa90e11df642ec8a69759080a156c78f80af240910e62a5922110e21ca438e92671e12065436290e10c6202cc33096c318de14841674415822a042405e854b09ce03fc64880eb1926380c394943b2d0258cc700840d082a104c25384390cba194c70395a30e9e381429088c4887310e495b85ea90e35a0420691208a4b1b147e944e793da149408a8109017a048407f84e71522030c013804310e22a943e148718186009c0218a270e5221c4b40840d224d289e5188a2690e3152c39496812c66104c1f696b70476))) (q (ReplayFast.packedGroup 6 0x3cc4015835da9fa15b41ae8874996341e4135802d052a4cdc11d8f6103823cd464ec1ad00560bac40bc529283a01d4439881718eb412431ccf8b259e06f2316cf3526863db230ad22920f2185413b9505025e02f464e8f3f1e864e4c79546158c2a18b47f5863d197118b630a8feb1e85185631680710b6e18549248cd5196118b663a84bba7aa3d120c2cbe11c22061470b803520f212ec14a826b1c2a18b470644bb9946382a0c2c0350c72382c25d8295030a385264dc63d198253f25fcc1310116499225dc26b097638542d8972100e602f407f849d1076223c8b244bb84d6326c02f809717f2385c32a92812e4201cc49580bd01fe12ec7094bf9a3ea1f74969849d17f133fe31e94fd0ada456267ed213116118b62d88c650c823864a0e887510e648d4a0f903120921254709807907fe107c3a3962a830b383431691f5030a168a67dccab1e8609342d88cf91e8a18f4a7e887519f605ecaf08082995734ac1608f2b00be091482c8f45120232aa67dc87510e648d4818904900f20ffc0a484f110b23d0267cd1f5272e566a675cd931e65308624f8c2099ab3354675825113c133ae7998cdfacb6238266acf2d19a308f44f0c28713c132469048f3681df0cec24f815907b21f743fa881b192203ba660c567295132f6bc083fa993b328c64e4a7190ea44045384cb99e863cfc63280b299634f547a292cd1957589c7a04c7598ea328e470903110e6507264fc529291132768f38f608c2b02f42118feb1e7e02cc24e8113193a020c64986151e82109ca2e8872992716dc6494c9d8e0614bc8af8426992719447c244bb893a14645ce84bb0fb93246002823298eb18e47b14c7381fe01ba634c92b179506fe2b681ff037d3196a8d85a298a3203cb044c4dabb63e2a624c8930fd6027a622c5ad047130ee390891898731904380953908511af635e967c986f1b64b994c3384d6519a615c10b01d130961229058983b13b41ff4c17848a3e2a5fed3d51ec5210e439887720921cec4214bfba616144a5fcd72101790e961d2878927c52fd6011936697df469c7c24bed894a117ca4c4beb89464f025f4c2430da12f9e6a087631ee12f9609391a086bb16c40d6817b101e206c2ea835d03892f8e24a8948856f101c4ee41bf8bae06fc1af82b697c300fc21180d101862b2a0ecc1db03b206c4357868e85bb560475a42db85b60b743d843258d5e0c920f7c1ef10a52f763f595d697b3191c877495ba472256a052c6ab22e5027e0528001013d2f5e1d58901124507d613f8ab683e307c40fa801c8dd31ba46c1875296ef2ddc42996d497ab009c5e6c08d00d52f160ac852129651dbe8a6876f03a5231646287ae977f0e142004bbd850a4f9a5ddc20504063de2385c35f0e152ee61eb87ae976b03dc046476584be1d925d6d4a728bd2eaeb5c8ebe975316048064ba7ac4e3b125d2c30322952e8e24e92368f7f03746a4470b8d320b843df870a974304bc6084b9b86560ddc0e892a297330cec9174b9186763bd25c5d54b048a3a5225cc4b910cd2e1e2c08fbc8d7718b475146b98d721aec3d34b7faa0a05025b5c02b16d522e613188b8882b04e420a429d8cb20a725bec26d2a751db629f876c8583437c1604b7b883a3f420e9c40503a52dc61d2961c96df017c105485186b221425b6c24924b5013e025804e810f0b740434b6b84ba408a5b4c0272c812d9e12796a096cb4b7483c4b63823244f25b0c53f21b9169631985a496bf09449ff4b5d82b202f25adc3b12b150c9619282f696b316c4915960296af0e84b5842a187620a82170c31b05c12d563fa881b2df52d4ea8c8e428bf740c482485fa921300844844b4d8d5e0be25a5c6bd06220c5435d906e9693108443948458842211259fc00503792b8e0d681fd24892b2609a806e95633764a8c44ad895a357a557c2492bb92ab601c90fa8e830c0c3a04aaba6aa1232553c0310956256c6c783f4954b39ac0868eb2809b013484a4a918cf25c02538c49d021a4592526c16327f518a62db841d0c5128c629796c0944f054c03c92ff225d24c63238082890b121408b89308c3707cc429861a91332264261458f8bbe5d9a2b0c58d0b1e15843a6841f0c4127961c189e4943f125c91b4a15a3f246e443249eda1aa47a24f2c4d724d112261d98627055e0ab2242d5531262049473f4483890612142448bc49307046474e4501848639e2228c45f09b614042284979849e3d62498c931022a04647544931aaa639ea466c061007257e23e8c0b52dc51dce7a9876faf02459a39ec5e9233d1ce626b894e8e4f073ca63437786560b0c1f0432386460ddc1f046cd894613722b2d1b100d1158e6c193ec8a3f4354ade41f38c3607cc31044e78aee17b2270c02928d90e9e2b1801c868b194c2bd420b9892082c4668e9283a700c41fa41a38d8a539a075cc1d0349032e139970e811b139c0848345011a03ac0e98115017a009c07f80cb0e5250ec70081a307a609b41c78baf189a232c46489231c0e1ce470241a39bfa1c5c6fc40cb9bfa380c31e80cb0e7a37e2065cdfd1c0618f41e980cb08c20e9c24a84a3094e13342638e01289221cc43b8889110a068c70396f12cca2c3c32c87a9279e06920d1c51f08a61d6436296d32b46309405c8c710ebe582c0d143a79bfa032c20a8e072b4614d436283a71c02) (q (ReplayFast.packedGroup 6 0xcec3da8245259135667f58e2e993b00ac62384090f690b5616a858b006a356416a907929964cdc11d8a71193a16c4a7e889d10ea3b940bd8c96993b070464e8eec9abb00ac3da4d59a5360b5616a8feb1ab229c477d8d5d298a22740594d5d8192229c6fc8b7f96fe4bba6acc2d5084609d4963927d080d0b567f58a711dc60b5477d88178c7a53f42b6887502f6244216acfeb14e200d47718d591bf20b547718035035a00ac60880b305d6091440b4d59835a00ac1019065114e4de49c180c9048a30440594d57847a5cbc9bb4c11826a304218ec1fd063a414a356c6ad179529c6538941c9aab06b40158085067653c417587fb102a20840de82ab04650bce17f82f29aa700ac9ce4d51ae5e4c6216ac2d525dd35268478fb48fef00b44b0814100dd1ed60858085035a0cec3da87f72275351e70094171e3d346e47081ad1a3533ee19c922e81cf052c19d810501cd20f697d864b19f5149e97b8527206221cc41e4cad835a4e0a446cd4720c916962b3805f0b4a20a47c18e3b035a4194012823d26ad20a632594b48b4b159c414882d0e76223443d85a5107a149c65690651a9e3e6c4958f96995b32b4729892b1c9d351e3e2880f1aa923fe298863d11fd351632880829a8752ac7bb41bfa9fa4e3443a887b1c7605ec407882d037d34ce31e864b1f8534a67f58fc29a4f3fac7bb44ad883e12b2692c709032928ae1f38cd51455348ea53807b08021564142857d1a4319648104d1d883e12bc9864d179fd602ca47fc8ff2a7e5c5a68ac8e11d453446ac08fc097c3000c85b48ff8e1223fc5f04317862e0c440b490cc9a1f3f6c7624d059fb63a42623cc4711c134063fa881b01cd33fe2db926a99f74e5c87a471587721c542174cd58976020c1de80b299931fa404f4cc58812461235dc6450d751c5e38b851298bb317407e4c91816203f262ec0b10a25314621280b2989b4c5c4474075823201d2623c23d050e4cb43ee407585d601d2622c7590e020f9c3988c2c97fb001469047f1825e48a203ac53108b6030403a87f1013d2fee15392292b9a41e25f3c7090c592f8638490e687fb1ad435b83fc977f107ca2090c88b6b16d443345fb801a4d7a29dc5b70bf64a2c4398ebd084e324c29d8ec2969347d4729476390e610ba38ac87d101621fa379c2eb08b6030404f45fba516108420f8ebc89770ee4a104443835a0c7662887c485ab25840a042278caa17ea0ecc031042207620c2c3ed0ec5060e13282d4819312ec0c28be10192060c67584bb030a2f8406481830062084418e927f044e589c7b3841f0946110c214842727b2189c28a8f6f294e24645b08f850f9e1c849e181c101fe092c0344443a4fe089cb138f670946107c43d8873113640c482494a700f601e41ff85150a7e0a140a484651ede18ac28986470d8a1cdc3bf83b30886181cb9c9368888724549f0422799d6108c7b09627283a3d9c439841f2062412403c83ff02921194113841317f624b2113d04907fe1194200857d206201ec142841f0846187c6c586270ab2529c8ec84af044e311c2b2431d812e4f546a0831d03b233ac7b6431da7aa31320ecc269252e15dc22f85b90be21c4c0ec4183842200c46648cc519aa49fc741863d29fa1d5c2d893e703d24f4443a887b0292219c142839b051e1194053857f1136125427884431d02107c28585130a2a1cdc3a38e870d8a18ac3bd877f0de61bec38083b3115a39ecb4487b70c1e0c744a840c989762f840c287150192281479a94fd10ea46540c191ee926b19eca5340c9830a12ec5f087150192195450285b72c4e3ccc20f8c9308425ad479c471581921c5473b85b70caa2d24a9b8e7b126a191c743926b1f0a4cac2b38e81188a412c8fc49359cf658a474092cd126a042c05e4b499cfe589ca0e8b491d011c5674194fd10ea05ec7418e770dca34ca2fdc26d0e2a4f92064ccd518ba00a406485fb04c24f547b645fb8f2a019c3e791950bf621d4a7e8f6c8193335462e80c918ba00a404b8cfb177e1e5403385670c4e1f3c8ca94710bf621d49ec8be6819300a45fe824701912efe67d80670fae1f3c8ca8815209221d46488bbf26ed33ee1238c5c99ab4f547424be1897606145f084231bc2335467d8e0920a2101c70a85b70caa589c5208e130c8e3e1470c4cfba4fe33ac70a4a05805206b41238a0499ab2f849ea8e169693107c5a44cb1883e019c41a87cf0a2a215238bc7470ab2529a25dccb109761c5c66a8f4319d74244a7e4cd5ac4e3d0496692c1017933060a482851d5932e637184b48e2f1c5c65844bb9fd612ea658c1851fd639e2655c56d2631326e3a3855298bb4f5479b4319a32a206c18c48e9850a23a2626d4091ec516ce14985b3240d311611d8f8a926b2404966813d12692bd6b828f8a8c5b16c41228c4c830b061457a80351b0a02f483c823b052a48a4a0a93370c5a31142d8882300be025c6938ceb083e0ca464d8bca988b00d46c280bd104633e479b462d817a08ec02f8f3518ba32ac0d6802b010a18b43dc93e110423112655cd931ecd2bd60c2922902762bd48f38cfb01652bd6914813b1fd63d0c65580b28c2b2bd45ce44b9850e03ba0c2c1850c2a32c465c84b9113b18f463244b9830a18546588cb920f208ec13585b1266e1094a7e8cff113a12e443a4cb9a0f209ac99b823b1e96) (ReplayFast.packedGroup 6 0x114ca7681c295c7210c064864500ea208c4f088a327aa3f1432591f7286a07fc729887b2dde20b4a888fe293c340345d486330b65208e4518075006a191442180c9029a2784571972110462ec20f8c1f10b192dfe175802b16fd208e966941704de01b494082cf1c9e03fc2b3802b05d6464405f82030f8a38fc407882297630534421864500ea228c4f08ae32e4203240e0802b05d606b4122947916ff21d4439880f18e92b8e69492cd1fd63f024f0c84325160322451c0750c8a210c064814d1f32228c7cb92cd1f3643843498f77282e3882451c6451f32210c06492f70a4e1f7c7bb873b282e464471040758c8a210c064814d2e924e4494593d5029221ec4398877113640c4824873b00f60ffc23289e111462b8cb908b7f00ea0704a0b8e4096ff5c84064814910f6226c43b873b10e640c403d846513c201d416792cd03812b8e064887b113621dc39d8873206201ec23289e127aa00d4571828717623f3a571c0c910f6226c43b873b10e640c403d846513c220b401a842315c62dfc5d8c075174202ca5bfcd1d1f912b8e01a80c90c9607fca888bfb259a2e8416749e1a7aa46444f082a72e4231445718fa5282e389a571c53116fe3e7c57184af083e191c28987471f4d2dfea0b92cd1c452b8e7cf84af083e144c39b87472e623e9a4f0d3d513c20a1c7be49e1850e20f67bd92cd1ef11916421863d03d21194a7e887502f603243ab814927aa4a2c0a684230c8a278441e8f9b1a3a3e5a4f0c14d2e4218f4a7e887502f6440447f883d0849191642189e129fa21d40bd86451a4d2786a7e887502f64404064814d11fe48a40978d16908744d40a647f78106115c68847658c8e210c041935908ae3f220a6c7f70066039486d80c927721fdc99b80e50fee547c3b2814d1fd6017c0678d07016637e488a80c925163be4a7e863d27aa21d477e817b27c245242d68bcb049a45aa3fbc765029a1fdca7e863d27aa21d4777817b10791fde3fb8765029a039484080c9251653f431e875710ea21f40a4817b101600d4619883d1dca3bac42c969b1de120f62b689108fef05347f58ee3102e1d963fb93370fee1d940a680e525363bb4015820320ca1f14a0a880f035a0704414c2eb048a06f2411c00503851fde3b28feb029a008c77d80e500be1fdc06480bf23963be434989011df91fde7f5814d1df6039402f813725da3b8c3fb8ef9287624040598c251df91fdeac087658fee4cdc3fb8823282e05340728eed005a30cc0e08c251e4a41ac11d8d191fd61d9406480dd00be4a2c6a39149179651e42b38875101e3e2a411c0e5029a1fdc701826f10464f5470248239bee195494085b711964cac35295351c0e0be46fd864717611fde0728feb029a1d9477d8feb01ca0534064805f25163be44808efd0f9718cc904885f29fd1d9688a81371bf24bac70147158492344a322c5b10492325a0bed1491f5d039e3ee87f51036039a0a6c17d029a032218ec5370e29053684080e585aa0394064814d0b160c743fb8fc316fe350a18ec14d01ca0b54322831d0eca2dfc77447658c9632aa322c14d01ca0b5418e87f71e3118064428492863b039441e80c8829b039406482d5063a053431e858b29ba38ba0a6c31d01ca0b540a6858b1ded053618e80e5012e032416a858b029916962c085b286bb21cc5ec414d80be38bc7e18d69029a48543498fc108a631a47e2431d863a192c2118d50863b039406482d5063a3c646ff8693040a464478d87cb0e7620b443b8bd91e3a58ec4148f02863b039416a831d2a0a050497691f71ca10c76072809701920b5402f831d1c423e646a7814d242a1a4c7cb845318d23e6a18ec0e5054e0b547e3864b0192108c18e802b010a08f43008ae31ca2394cb1d8e5517b221d44078d56863b039415382d51f8e025c0648423028201cc13d85a526b5039616a907901ca3fac18e8ee904ce3bda18ecfeb031641e411d9229026a03fc16a831d04ce02cca7e863d0b62102c43a8873297612540bd8fbf1f82174c0a4870101064f544688fc4863b0b540c580e5010a48a409a80ff00be3e0c30a833b081633e47cb84951f36107c256834b0c7a1d5c0f48a2502921194307851281cb062c83c823b245204d416a802b01ca0d7478140e5805603940c541bf854e35220c5c18b05aa06fc18e8feb05290c76a0b93371f310a566b38fc2837f062c83c823b05aa06fc78c941713c23bda0dfc02b031641e411d9229026a02140df94171ac607020dfd229026a03fc16a805f037e3f0c05980850056309430a87b51f8a2f8c7e041bfa0f208ec4f0418b806a0b5414a81bf299641e499b823b03162fd47104229895a08a20c5d22901fe0b54015818b10463c0c17591bf01861f143e193b70fd2412499f809e831700ac6ff8e3b010a06b419d818a837f0a5416a81bf1dee0c746ff41bf852a0b540df8d5900460c747bb94c5016609349b341bf837e423c6af41bfa11e1d947178645037d0c768de93e8852b00d416a831d29960a5483c933703823c64728823b1f32008c0428d63867606b43dcc7b50f721024a66431d806a0b546b18ef71e3237fc6088f03063a01c4774431d847e008c0d6831c9ac70b546b18e5123ee3f0a6b1c2d51ac5359e0388f769ac700d460884231ab2357c16687db1eed357e0118085035a55bc3dc80b31042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d403696290ce2032429b842f10e6108420f82cf048a06b45bf46718062195452089131202339c319862b23863b22319c71d19fe15344a941859046170c06e807500da061431386330c8e33dc7678671019214dc7ed8ec70a7e4e1423085b916fa49ac75782f907da0bac60046718e3a16ec1ef854d04da1eac3d78eaf221e550c1758a0d14360d4c50741859046170c06e807500da58a40188c390946325c0648537085e21d443d887310ee1eec8189049110a01e403d94eb24120ffc200839b014233dc67a846508ce15fc2c180c1030a3b3cb69845308ba0fec2b3883d107e354c33880810da64e220c2c53f0309325eb1480311872170c06e807500da15040c2862b18d24f547674c698a6a54ca0c2c65f0e3a4e145208869030930e603a806d27aa3b1a411c5c301ba01d40368c390c4e18cc325864719a63a8c0418c9319fe3a7c2ba85711fb6364c8ce80c91046399a61cc07500da58a461c8c690192325c74f816d1201325e29b96fc98d358a403a806d18d21fdc74f4c3980ea01b40188c39019214dc217887320624124637d2091a2930e6b14807500da108c61c866d0c56325c29a86c5085e31bc439854120623a7c82d8ec6992f3b3c8708082987358a403a806d18723a8c634c1ff102d30e62a6871d2412438442e8e9f0fd250ec9c286cd0166114c07f812d00560bac05180851ccd254e2ba857107da527a40bc23d2a191bf619d89528deb18ac8e145638c66192c75143bf80ea01b42b1881727aa3b2ca0e962710e63b14818904900f201ec1ff84010292029c142839b08ca119c2be857f0b06311439b87471d9a1b14323941d10f6226c2948ced19d21dec3bf86fd0dea22b43db83bf1871311620f85130826189261cc52919da33a43bd86f5109e30963ff8a7102b92e9e32c854710a9281637f92d08ac701d403688171bde3afc2b186330c8e3b2c7668ba7114721645f5814908ca1d3685880788ac701d403693d51d9601b403a96291d8a107c251842903d22eb443984650a8214fc81880c91d9a01e497d86c5029239c4018862b0a2601843a6856314d520f610086c70b551c5e21090988bfb41241ff8465206201e40a4841f0e2d01d6a0485fd140a589c03a883d0caa16dc4518f97083e324c21096b51f39228e03a883d0b6e17f432a8a052a6e228c20f8c93259a428c210824b0f9e21cc03493d9021e3bc2451c5fd00ea20f432a85b72c4e28149608eeb114612a409692df1f461a7460ec647238520f6b13807527aa28147cd92c127aa28147d08eef11460b66a1d80bb825a02ea03ad62727aa281441e82d91f323e7c03a92c11dd901d60308075114520f650282d91f491bee37d884e8d6b1f7442e887521850b6631e94fd049e16c443a88730f2a219c0bd881b01be4124001908d0ba2502c20083ff0db215ac2b482d90d6a5aca2feca0527aa589c2fe85c31fd63df441e92c11dc517f6502806d041617f47bd863d26d117f6036820b0bf9141e5ba85068b771c742a695a910d216ec2f74bfb87ba1b3a5d4c115019120d606e8067106a32c43e785152062412403d807908020ffc142814909da15f480a8dc7175218725fad3f52731299653284de97c70204b7b4855883e21525d8d0312092307403c4ba9a24a48745744b6f89521052571c7b3011e010a533d6271bd927c6a048fc493c3440425e495585d627c247fc7091a1225f2475c46914a523060bd91010e12578c0928d08914f02049fc48a3a5e20322421c3392815208e09692de903b2dbc13e89548fef128c20f854117591d9604296ce8807107c818904900f601e414281490c3e100c8e046b386720204b474693824e5b12172c5b705c90b569208bb6852b40c4824807b198201e2117c8eb0d65079e3f182872eb50536b138e5680db01b499d814c81cb56047e540bbadee15040b193fb01623f9a03ad6f727c215040b180b1125901b6036933700da01c407281e701c203240369483017601d47e18d3303820ee44708287047e54a20f3c06d266e01b405d8075036e01c414a90791ca234cc11d818b840a543205dc06d266e02eca7e8873209240c403a85c31a660324072806d08464bdc3ab93e703d248242008149050a11942be94831fd63f140598fc1095e5d9420f85130e8e181c0418cd5188902ee07280e101ca04a403a806d298a01cc11d8feb0b6233e47178fc5016630e43fb407580da4cdc34980bb0316032403682d500e214c42138873209240c49049483038201d44708fce80eb14c4213887320920ffc232903100f2052497b887d101621ec44d95cb1f9212bc20f85130e6e1d1c03a8082831703840c540bb80da4cdc349806d05aa02ec06488a700e23fac71940bb81b605cca62812925da07049ea81251fd638cc6b98d6f1f9e008c3b2802308524f9c9e8937914ce21cc43b829103ce081c05d90310e7620e403c87ff02ba2074460822f2bfd1a4e03693370d26208ca7e8875220203240bd88ff05aa01b4a418d16904703840a6469380da4cdc34994fd10ea4404064817b11fe01b416a94830c7a108c6a880b28d2701b499b806d298a18f46328d168c8b443c07c41c38046472a03ac6472e6101b632288430192053401a80751146208c4f08ae32e42505c03680ff03864f5472941c380561a4c8c880bf04063f8c3e282eb0fd2203c71f809f000a) (q (ReplayFast.packedGroup 6 0x144c0ae87370ffe1dec3be832110711a6e3208df28c6701b403a80c901c60ba4319927f006e589c762854111463b343158c688c6701b4319869b13be3afa34dc2e901c6197e93f80748c670ba407180c900ea01b493f8def1d7e0844b138529283a3b1443a8873174e44048188ecd00f60a144bf81c10e06116cb8d456f8ca233fa174c2e901c60324036856f2c4e3fac74f85b5883e128c2a08ae48b27477401b83fb2c0e4e7a2b7c2e901c6032403680dd0ade3a8432596291d8a107c25185411146529c766887310e115be17480e3019201d403692c71fd6334c2b7808327b2191c43996292b0e3a7a2b7c6510c6515463a58f4c8a5f1c0c0e042e980da0ba403680e308b2170c7f594fd0eae18f40f493e727a214a443d814908ca50dc142857d1136311439b8747010631fc968450780da299a22cc06d19463a84b13876285d33fac74e4201893a587a071c20100da4f5476580c900ea18f4a7e887510e621dc0bd90490e7611641748ec10eae4f9c1ff84012c4e052414284651d8e1504288923501c646fc6f840e38b620524108897f1d5e443c12696430ba239cc2ca80e313b10ba6100806d27aa3b2ca7e8873209221d431e8cf519e21d5c9f383ff0802589c053839b08ce15fc2c185b105924db40f0815d0ffe20e4427845b0e0a15ac174869a88b3080403693d51d9653f443990311a2910be095834301f1080606493d504010ef622f9296840301d41008423258e101c1c3c07504d2474c1088f0b06bb25fc3138bbc840301b47f58ea282ef0034a3b40c780ea108c3ed4075870e01b403a80c706ba3a4ca7e8873209240c443d889b10ea05ec880863d199e333410096271d22107c3ab93e725f607a420081492ab20a1473284650afa3114257850b0e6e1d1c28a8e9702ee3a3c362877f0ef645241de86f11c863a2a0bbc6ff0ef61df42c98177198a173a1c3c0c900da01d4063835d1d2653f4439904910f6226c43a817b0c7a4f5474a96271d221d5c9f381e90802052414284650afa31148e087370e8e3a3c74b852f0dfe1dec2c985b10b9d0d7621780c900ea01b406382011a0a10bc064807500da031c1c38e8f259a399497d88a320620d7474b442f80ea01b406393d51d2a11646f1842f0c8e3a5c64995811d2111660368075018e4f5474a83871d1e333c666842f0c4e192c3238e891d2e1c742a683df0f561d2401886331b3910be0368075018e4f5474a83871d1e58a43fb8e90870f080403680c700ea589c748841f0b6e324c74b838710e6108432a8feb1d110efe22c845511590806063807500da4f5474a40c780ea01b4063938d2e4a41943e1873b2062412443b83ff08ca01e40a4842f0aa20efc7658ec51d7e228c8e08200877f154421783bf018e41943e1903100f60a143e29049080215f44078025040601d403685070b6e195430f841f1d7a54dc16781ad1051141e06390650e7621dcb92807500da141c9ec8ece8a0f01b406390652e4a01d42178ec70aa23b041df87c3206201e40a4904907fe119432f853f0e3a24b42f785eb0ace141a2a8c0c72b064192283c0c704762232217c0c720ca1f0c39d88771762109a1dfc0c7007e108c2038203259508060648bd91d99061676489011d85031e03a806d077e170c06e8185096e14a4213887310ee40c48248885085e141c06385b70caa589c03c807b07fe10042108149050a0e6c35b846b08ce15f4206841f0c3a339c01882010c8e165c7648b7d0aa20c7c06445518e923674892910f00a2425480e95d1028908062be86550c3a160c2bf806d00ea338432a8529084e21d425b842314ae15443c582c903c229aa063c507085e0614294842710ee2214439904920620efc03a806d2c4e01e403d920907fe1004142839b08d6119c2bf8583040203240638597063f116c7c340c7830a14a421388732092482403680752c4e0efc2178507206201e403d828507360ffc2358467080215fc2c182010192028443a82c919ea14a42138877110a21ec3dd81e1018e20f43db88ad08b23e1a063c1e10ace15bca3888ad08a61edc063849283c31b1c36181e08593126c2da420182923b1c29482010c4e191c76783df0a8e2ba41698051147908060b98cf502923b1c0508529084e21dc442887b0f76208c76782c9040220e461242c98d8a16ac2b3856f28e2114cad196d313d629ac05c82c9033e28d407f831f2696327a411c65f0a8e295a283c3bf0a0e061403a806d2c4e3fac3b1ce9f259a29c473345358ace5c0a283c1850a52109c4399049206201d40368c6e885f06141df807500da10bc6f896271bda4b345388dde885f14a45278426830b0efc03a806d084606146f5840727aa37c4b138ded1202324c0058df30c561b144b54185877e061403a806d19a23a749ea8ec10caa10bc3238ec31926589c75e442f8b6e01d403696291d7a324c20f8ec3084214d43b1418580ea01b441181850b6e1954a9b842f0c8e141c064853712a624049668c93083e39d40ca8f4d02960cec887874b12ba2d6c49d49538a0e032441181850caa16dca9b8fdb035a0b3c122853716fe109a338c1492cc1141e4118185085e191c32a85b72a6e170c06e807500da589c3388901259a324c7838e750a0e0652338c0310caa339c764871d0c660f7c2a68fe91b3910be41181850caa16dca9b85c301ba) (ReplayFast.packedGroup 6 0x1cec43a8401070a42aa047c097219e47cc010887310ee40c439d807b0086088c04787b0863b08444bf40a7814e33ac04b417f88260a52071c70122ed029e9ea817f012e029c06e80e300ea084418e835d1baa589c0908115011a404c0e080c902c613c21aec31d00ea025c05380e302fe08441ae80c9024202340e080610952500c4bf86090c2610621aec097022a05fa18ec097014e038c0bf8115019201d4b64821106b905fe05380e3063a025c01380650f9e1f4c8ca90490fd621d4a0e900d2c4e51e4960817f274a404c0648be31e490c7603a80a701c6084404b831d01920e1c0e08027236a0194313919510ea4f641258834870f01d41aec35d28050b26a04809681c7025c07183871751038e03a82690422025c18e80c923a60b2478540a781c6029c7f58fce814f038c03a802f012e108c0538feb02461282053c0e300ea00bc21180a7085a12867e196271f92228c315866f183a020a216c09702fe46d4a0285150a32189c3e788551f91038e04b80e3085a3fac9789627258203247e582d91df910b607180971fd627c2071c0750aee025c25084e50ade038c0598083024210b404b40e380ea15dc2b78097014e038c0648121032a193421488732062412403c83ff029211948e092da89cb128404b8feb01661394093810f1dee589c9668fc089cb12847f580b3012e1394b138fc10496324c498856489cb16dc03a809709ca189c273823b159e01a2272c5b700ea4a5c22980970852159443a823b2202139c5188d44894316dc03a8577005e09cc19084e724da189c2148873206201e40a48075252e025c23184490896128407f8bb4894346d404b442d8c8e46d21dbc11d02363f8a18ed2f1012d0b2631391b483d302344a040e382e64a2c08d84bb07ce0b3c4828900814f250404bd3d500da029c04b80e3277237c204bc42d19f2029c03682c900ea10b4945831d0422038c25b8173012e33d46788cf70a6e51e431e875727a2160c0f4887510fa05240a781510296119c0bd880b1ce613c4757887f076e20fc2d89235049a5a74250442d863a01b4164807501c6029c0b980970f9633dc0ec8eca863b01b4071831d0d7610a4439903127aa038c0368d14863b4f54071806d0ac60b2403a91dd01c6029c0b9809700da33dc7658ea30aee0ef4065831d1d5d0616232841081c7061416484b7014e05cc04b807500da038c216863d29fa1d5c94581e927a221d443e8149029e05440a58ce519c2339c2c1817b101639bca6e8ded0a6e119c2728e9f042216c491a84f1059e093443f85d3076e30da278c4a9006e099409996a50e6a03e42b9801b01160d0c7e644e58a6e43f2216c0a700da343a071c2c900ea47740c284b7014e05cc04b806d09c6128c451841f01c610b4a7e875727ce07a45d693d110ea21ec0a4814b050a119435b85150afa15fc44d90cd188a1cdc2088cbf1cea1b1423392350ef61b6437d886a8823128c208442d8592228c251807523ba06140538173012e01b46778ecd17b221cc818904925f60ffc7388465082301849879149293106162db82c9096e029c03a806d085a189c32384e504d24cac945818508222112272c42d0c96029c03684e525163a7a216c07524fe029c216806d09ca3a7c16480750aee15bc2788ec889cb029c0b982c900ea228c48082e919aa11661f3890485d316dc174432184e65ada174c72904e615dc2f842c9814e01b4174845927aa3b2c31e93d10b0615fc760939110ee2214ba48151029e21d42988cf119ea0b22174c45900da0ba419080a688b3029c0b9806d0846116494585071d7e3af4a7e875710e6052c2728e6c8a0f029c9c88873209210042c1857f07fa21dc44288752e9205440a7853100da116494585071d8a3384164c2c9246a12640f0831e8a0f141c0538173272221cc82484010afa0ffc232903100f60a144e1806d08b2108c20f8d210bfa156425791d90b6239c2283c0a702e64e4443989c300da4a2c2118feb1cce3a7c272c4af0bf91166053806d08b2139474e85271d7a324c76184f1ab562f62272c459014e01b432a853a88b3170c32f84588643170c190432f880e2902190d39110fa202c43b888510ea1fa42988075036e0b24060845b02325b4c0c7809f0e160cba174d3d51d81038e31e86471d99029e31994fd237a18cc17482a7007a01d407180c900da029cb138321005e084427285b51d9216c4b38864110ea4f9c0bd828512fe584416744e59146153432c912519ce474414b902f23c65bc4574812d11c90c8603680c9014e589c6f6854100da038c05396270c6637b420f84a311461a6c5d6415d82ba109c4399031209201e427883fe82bb13a4272874c814f589c319807505d2032403680a7042205741908ec30b6259c4320887527ce05ec142897f2c223aa2190c06d00ea032417480e30c66029c108962702ba0c84a0e852910f621cc44d9031209201ec03c83ff08020a140a484650afa25fc62287370a0e190450245078c6622740ca43219d7a3b2432093e718ca0a144bf82ce82bb0ba407180c90cb24494142807b0fbe40c442f887307fe109c232851517de01b4a0e8ebc814f589c31980e305d203240368c8d191237ac28385b1083e14a4a0e887510f621cc433936d113640c48248ba7092a377c03d807907fe37cc0b1828f0522119405386410dfe))) (q (ReplayFast.packedGroup 6 0xa148d5822d028a5b3447b84e50b6e113c172892b095a5614a3844e780ea02fc063927f044e01b432a94050f9e40c403d828523565b3411690490fae205401392cd09cb330c221c42d1f1d089e03a80bf018e49fc32a806d044e56e428e802900ca1f3c22197290179110e81885b705bb5abc226422780ea02fc063803d004e048ca0290330f9e052466192cd00da36a4818807b050a4124018865500c616dc20084210afa103430e8227028e1912113d2cd0b6e09b45be8227250249b449193490ae21b2a063c06d280a1f3c818807b05ba031c77a42dda05a12747ee82311075031e9668cc31f7102fe03a803d0b6e01b405f865524fe031c94d8e8d1bd241943e18421083e0b720f5c12b16fa07aa063d27f0caa01b4a0b8e8d018e39f427284431cd51396015806d093a02143da8d53045a1f749e291aa888749fc03694171d1a06b40158cdd259a3ad4064822d05d609148fc845b0a2e11a442e8861101e221c0de81c50b42122a0aec7d923f1032632a826d1e1604ac8d59281041a085414c934d22c5031e0369417181639ac966937b1d6902fe03a803d00da3594064805f006a057411684e51c5a008c05f8f3d088604a477a849d11be3ee420f892b0f6a031c13a8f74888701b4716802325da01cc7ba814d0476110c83240bf80464cf405f8ef523964b347dc44e580da00d40ae822d09ca3cf40708ef500e212746ae8f7489cb01b46058ef5259a4dec7dc444d80da4bdc97d8f0e885b0bac0d6863883d7248c07c415d98222e8479e8c0b1de9037670f931d1e5d031e2db926d0bda17c4328815c80eb01d40f5806d11c21f743fa8035054e16dc063822d01ba13947c68577252e09d427392f901b249b4328872e818f00d46d08d9f0b6e09dc6088ba124da3d5478680c70dd63fca03ac1eb054e01d403688e112821f7c42f91f91fe64b340464397805210b20f5c4fd006a141c036852903d60e5c27241eb806a16dc036844d0aea49b45e582770d4e08b42f5865103d514a62948961045a0944272452980da0b3470f444d806a170c3df8d4d018e23841438f8f0fc223b48818ee701c22e84797844d045914767978c0b1dcd141e03884fd854e475c03a444d82a61474a61435d8c92205a0f3c1e711c10ac68cb94d683d701b47ca83bb047e0ac2064c5b700ea1074329850701921c5c6f240c98a0e01d432985b7083a3d3421087370f8623bc06485eb0dbe0d743c19531080215f430f81eb0b090d76378865306ba14a42268df320ca3a5a226c64918a90d761119269252d032603a8653083a16dc21088a91e9a15dc10d80c909fa324c81b85750ace194c2db841d07da0d7422686c10d9e169c180857d084d113657d894d08de113420c435d8f161e444f482ad13d618641ae44fd8ca610742db809709fa200429844fd883a16dc5bd894b09f914c632985b7083a50fc1f683f10a62253437485b7125647ac20c453191f613f20f5c1eb084d14a674790651bd5032606481ff1bc5149e10c8b7689fb13f437445198dbe1e1c39742af91f6244c15789048a0f055403a44298f0e4f8a03ac07500da3a6c1668de8814f1cdc7a6407580da3a6c03a80a7045a23843ef885f00da0ac48fc83bb0851029e03a806d1d36029c74684e5805610b60ff88e1050e1f743ef880f10be4ddc9c0950a814f09cc216407580da3a6c03a823b00da3a6c053842d80da3a6ca2b8ebb0c9216dc018926d1d6615dc94b85f1035e118cbc086f10892111c2c6852b0d8a23843f187df1136217c3bd91f90e6e3ad420f851321961892214cebb19263ad2158c8e1050e0ac43f187df105a217c41282b4884f43dc30f442394322f2a047c275011d0e1e29680c102321b142998387063d0fde030934d08310e1e4428806870b38f405942c9859208b21aec59713cd0b2666a96191e7905e60928ff2829b053471681ff1c3d0576371872e829b08141018f7481bb08fc7db40c9840a2dca063c05f129212b4255892b0d1e5e045e540a7847a3a3204bc30d10a632da047c57720b901d611f822c80db025c0a6959900da031c04b814d06ba023c2138515085247cc06e8075006e029c2118647080e0fdc1fa857308be048404681c1070a592a036c14d012e0d748f9806d0592031c62190cf011e10a4010842702f203249ea8647201a403c22b815d200d0e163908ab0844716dc13984e6829b0e14111814d014e025c1c384292b361904730962725e24b0472c80c91c0a02ee3b680ba870f10b41c2c42300ea029c3ed814d27aa3972111c223070e0534053959b283a394a111c14d014e025c43a8873232a40c4a028b48829b088ca7e814c844710b40a6c075070a49fc05382c91ca2477465a8097217a088c3ee87df232a217c93783ff1c061194208814c84471394213851500ea0e1493f80a70592394403d80790292088c42e86b507fe395c23284a32389139603a838524fe029c1648e5110ea21cc818807b00f20524111d195014e025c013896323de49bc06482231c064e1ca0844a182422502216c875210a025a1c3c0a7070e21d421380c70a5239421c3c0a7012e031ca038e50870b0e148ca887529fa0e148ca8875014e031ca1a8e32870b0e1404b91ef049e025a1c2c0a7012e031ca908e32818f029c063415d8d6a05745d888670f8608ac571435d812e1f3c3e991952092) (q (ReplayFast.packedGroup 6 0x1442073d3a5097d031e59f80a2808b0234b944017893e2f12000c0c70002505c02f865500da16dc02293b52a6e4f8400b822d00da039c3ee87df0fea1cec08791912979043e05e8c2b1ead0006063927f018e16dc32a80012a6e0112073c07903f601b42268f5680030114000806100da031c32a85b727c2039c75a823300da3ad474684a9045a04b40af92df1d7611d434e81eb08d21b141758c0481cf000403085b727c201b411680e72d9a59fc911806d20624124013806b0fae205422192f7085a3cba073c00100da08b4b668121244612a409692df00c2031c32a9031209201e403d8149050a590c5eb89be80030114036822d000239ac773825d0052031c32a85b701ce45a405e806b0f9e40c416e40e780da08b40008e6b1dce097401480c70caa16dc07384030f9e2f32000c10f0bfe000420f806d045a031c32a85b705925b3403484210f9d043e2db800127c201b411680c70caa0b240878251040d0b2674682bf8056021419d81ad048a1ee2128c06d045a043cb66802700d6100c3e74207827a23da073c06d000239ac78796cd011a081a000c06d045a039c036822d021e5b3400097291f1d000630a945d00024a62073ce8d1d6a127c6ae40c781ce01c412880c700c2240402240c7818e01b473580c700da3a6c073804511c20a1c3ee87f510360afc174822c857f042c19d823f22d90946063806d04a23ad215bc1131cd50946063806d19be3a6a073c0e7008908f623a8b1883d70be4357872309bd039e063806d0b6e039c74d805f27c23ee40f5823d2b0238b211ecfb9222a00b479e8ba102a64bdc11687e1022e440ca7b41eb80da039c2db80c71d36017c9f08fb901df079477a40e7818e01b407392cd01de337c15b40efa59a01b40778f8f047a3ad2077c06d01de08cc0168ba1045a08f40f58f2e847b00b4a8e823b02620b22119c06d02b73f6c73e40ef895201b4070812d25be3a3475d84690a4206b411e88e1188e0a1c3ee87e10812206c45084f70466052419c964281cf031c03685b701ce03bc02f93e104a2056c7238f0f267a3d5a0adc06d057e056c11642518b6e031c07380ef00be4f840368251056f391cab78f8e84a3031c07380ef00da056c509822c82b701b40ad823f056d056e0ad823d0971056e036815a81df01b4746956f1bd1039e063806d06424454016975d045a039c0fd80790fc2228411f82b7188e0a1c20480ef2b1202f2073c06d018e0c84016975d045a16dc02f93e1222a3e3c7878f5704a2039c226435d87ce2712190c06d1d1a39ac0ff81e51d6a324c1ae8eba859300ac16480790fba06b414387b31efe0b9604093b28593052439a80811a350ade25c8ee683f7054c5ae40c7808a0adc063806d0b6e15dc19081fa818f0adc0638cdf00da09041cb8f8e840f01b4aba87cf00d6000401486151dcd031e06382b7040e0114031806d0b6e4f84783943b249215041168257059209e494b8b612b462dd41168011121a240c95a891522e20f8c85442c98b6e23f49f040c785ca0114063806d0b6e4a5c2bb95630ade0c84ad1855705920f9c51a8a2d08fa28ba172c045018e01b42db93e1252e15dc5b0832105921162063c06d05ca0e6c0638f8e87370adc129839685cb018c15b804500da16dc9f0800b048223f413c8729123218ac48a83970d8a3e5215bc04500da16dc15b8f3d05ca3dd42bb8321045a009c090824b00d61f3c8189049246201e48fc8465029247047dc42e580da0adc79e8207008a00c40db82e51f7211a491887cf11020e6c254812d02be4b7c23a808307e718ac36285211446122c04a8b2a873700a4046930685cb018c2db93e11e0e50ec9248b75045a3bd413c96cd0df90ade03680450b6e05b49f08fdb1f7108c6923896a840f081c0db806d0436053415b420780da081c3ed8e1e844f02dc23a4207808a01b42db84070fb6086c0a6958112964f847c7416782ce233a0fdc4a1045907ae08b8523144d056eab78dfc819304d41164075810a030c2fb914f226d011603680450192391403a8fb70caa16dc01181fb02b63e34101906507e651843e287c3081a107c0a49195206241247f9807b08022b54a5c82850afa3c347aa861d048e07acb3f94d683f701b402280c91c8a008c03a8fb70caa16dc75980711f1a080c83294610f86108420f8ff302b252e47868d031ea90796b2d8b9c8193011403680751f6e505c759815b1f1a00a40648f0d011a0214941415b80ea01b4022927f1f6d0326036804500ea3edca0b8eb31b42367c013927f259a3e347f9824701ba3d54064822d02420bac0d6806b0fae1f3c40a8c7481bb009c8dd40c79fb63cba05fcfdb1e79011605f8075018e49fc11394050f9e037420f804481bb1954504404581ba50143e7903100f61f5444a87d30e76009c16d87d710962054091903302e601b4172815b242601148328ca703f608b412e82eb2d8a06b411881e5037907ee2db826d16fa232c72686f122210116a029107088a1f3c9098027024640cc0ad8497206201ec1cd87d30e760b6c0368e1f1a9601144b78bb1040e07ec2bf949b28461edc34b86d711590b960368e4720ca3e3a06ec06d280a1f4c39d82e500da419406e42e59c8e1e84707422780ea02fc063927f0caa018c01e806d044e139c0138123280a40cc3eb87cf02922054818904900f6) (ReplayFast.packedGroup 6 0x5e401c9229222a04d483c83a711d6017cab184751796073405b43a7874e11545e580d9129e0f4222ad08707a311a41168c670e123e340ff82eb17121c9c60143b180623d4cbc0895a874f558c2378489179500e60bc83a7007223aa0f7c5b12e4502bea5f8be4807300c4ab1847500720fec237867908ea0c0c36780af2ac60f44ab184650486121c0f743a782f211541d88565074e13b2318c54d0e422ee21d3c03108de11d4494867906060c4c01c83a70d9e08642c2456582f21224237845509db09f42348bc6891319e43c2416182c20d0424444eb943e3aca1d8c27d12ad0cbe091850c864734e4759415b8c7e056c01a81790ca2558c9149079065e294c26b84d30276361452b822d09da13ac4e58a6f06920ec431883230ac9194601a805f179641e4525823b08d2121c529432f8aa60cbc52b457b818a51ea197c5230a2e3d520adc63f065e05e40ad863f2ac623aa0adc03102f218fc0ad825b07f6244c525848714a611ec23c899d0d3e29aa243c46f0cf21a242bd80af08ea0c0c05b86cf039a2f4c2438aba83df2f0c62c81cd2bbd015e42981ef00ad193e26992288c97250c4034641822e29f2172c81b035a354c172940a819308ec12c80c900e515be12d856e8beb09f44c5456fae16391219fc947067d09460908250864b5c2c7fb4059864e0c9402c445584aa096c74643818c9e41ea0bcc06d02f10ba60a595e485132ff4b7f41dd84024cfc26141b18e42477401b83d7082a40e42a684a7094a46743d7846d0362550c19981dc82f305e47dc828907023fec16782590c7e0ba47ab91150316391a174c3b904b216c4143941b056a57140a488271e1e206c17495c2870300d47dc8ffb0276547ca338f8f047607fc2b6908f25de3d5cbc18e46851311547fd4179870215bc7fd8fb91fe60b3c3258eb52ea622c42fa863f05124844787829f02f2190458b81291ead192e2d7863f12f915be7fd84551ff63ee4a828f8f04aa15b4ab088b120d21cfa22aceb51a723ee21c0c3811fe63ee47fd863f08aa0b3c12c856f1f1e421c0ff856d172a588c5e7821b11620a0c8248bcb20f60ccc0288c7910f22c0a2b7cffb059e09647f9863f0c963d5c3288eb50b4622c445d9069105e15bc723820529f519467fd82cf0c7e049c01b825900d21f5c3ea8939112a588c8ae88fe8c970b3c7f98ffb0c8f18fc32046458e66253c8ed4641877209642d188bb105e444a22ac6f11f7218fc22a8f8f04aa15b42eb88b120d23e3c7dc856984aa16c4143924c88ab1bc47dc84551f7218fc7ab95051d6a096ca9187d71272580a1c0cffd1ffe0e042b4456f81c23c3c19d90d68ad33fec7f982cf0e123ee431f8a6c87033fec7dc83810ad23e3c32085528ad30e047fd8fb908aa154a1c0cffb1fe63ee42b7838108ab531469c8eb4870354147fd8fb91d6a096c7ab95230faa22543eb8939023a06dc31f8da31b4e4104b0186950ad21bdc2968b2d179214b41a7837b06e20e046118c1518120ed4170883110821f0441984552ba915be7fd8fb91f1e15bc320d08f1d6a15b40ff863f00522bfa2b7cffb1f1e15b47dc81ff0ade242c75a456f9f723e3c0ff8ffb04aa18fc7ab8ffb1f1e15b47f9852d18d62f245c690890ade0dec9144639a942537a319c5750bd5184e309954b1d5d188608a81191d8104360468ec1021a39ca2f7c11b22c113961438bda893f08ec2f74483a95a127c78643cd879a1882178c48305e1122609580f8855b13943ba876716750aae156863309120aaa319ca330552281a318ca2514da0d6450b46218c6219247de44a1894244ac5ba461f881a410a071c25901c507c601881f0863f14b418f461d8c6a57ca0ecd70d03b118662528bf88c270d3c5c542c385862e6a2fec4a3154d0ede1db954e814b1afc05245f7900200022f6c1152aa5177632c965287331ae497942b384860aca16bc31b05ad0d6e1ad83988b87104c2ee456180025d92228c30d0ac107b62528450807700ec0f643af881e0eba18ac2491f010a6e18a829a8623066c02d42af855e020a14dc31105361af2155c2ab13fd16d633b86830e5d165e5208a430b2e28fa1e4ca470b6a0f248b745b5988230fc3ad8c3c8a0f11bc3a143d192da25ec2438924866f2d5c28342f197822ada109c21305e20f4406683368b4f2d140468e748adf1ebc64d87a68acb28cc512835314d9158e00695e68a7745d41164537974a5b6227ec4fd18262ffc1ac8c2c8a6312bc28945298552269a28ec4f7032a461c51c450783e60a6c31044fd97ee30341a88c1889ef2874514835306be283215bc2b704590eb61d883ad0c410adeb4982b71d6512ce25980f689cf1d1c2a387ac89cb2cbc3b08b32897324dc4998481123512863778346891b1b140414459a21e55341a3444f87624f8a226c6f1241511163628eba88071f5444a91030f9e222408e8153080649d2221c0c1091910b684487a687c30c041f0440388ee28021f1c89524190f3632589308127024c24940c785d60484063439b84ae1e521cbc029024e116c1284113850e0cec089432185321d241e68b9685d30ce48e34113847e044ca699645108d0b76093970720ce492a122c1ad048a0bac0158af485930be4357857528e1094617584e116d62f743e9423380560bac5af96f50145081eab1846f094a137a087c2852cae)))) (q (q (ReplayFast.packedGroup 6 0xad61198f91016e1d640ff86c52ad908ce01880b70eb218ac31d91c2845315e439541d59702232483b907326210666362856d18f1064e09186ff242e2da43ea84092d0d055e2958b69081250ba05bc06d016d04d61cd81c0816f02dc0169115026a3edc0ab800101c201c46088fbd1dea2cd47ba822d172229cc042911924ed055e84791151f6e0e9c7dd4135816e04d4038802d182208b411f80e1000244541924135816e445409a90031ff2038484782b51e2904d605b9115005a017c09a85472452423c0ab8ff51b3e368477f8ff7045206640c94157a0f208ec847822d01c2151c88a805f02ae3c44042833b27e253c480087fb083e1d1c1148821066e16b48e34157a0f2423c116922901fe038488a802d00be1c241198bcb0ace055c24e845b0986225c49c863f2c45055e2b3823b0a8e34340ea81570e7a12b47894233845a1c2407f854708a6032406c894f03aa12740429741098507561168d0b0c7e0a1c0ea8bf103330f3c1ee8199057a478a05bc1350466187404180cf1aca151c24f93850e3a118422f85b924d615c49a483990e8a02da24fc0011f7a3a6c7db862f045a1c7c2c48ef5241221748ca936d093e485a317cfb700023ef4904885d232a092c90b461d8c3a08cc00084fda1c23ae20eac7ab0f5e0754aa184fc8c3b08cc09a89410c3a50ecb3f461d928204d430e81231ff1187629d854707ae105c04645bb8b76180e8708ff68b77127422d93a728450c8e8708f12846704d411980831d360c8c0918fb702421db41164323826a08cc0418e9b1f760c8c7de824f004e598a2d7d25107f516261eb8547082d0776384849d26da20ec42e888f03b90c8e1918fb710b2052474d8fbb049e0872191c4571dea127474d832307ae487c378845b11310c8e22b8ef51f760ad6af4822c846704d41198ebb1d6e151c1918eb90c5e16bc146905b0c061f743f1873702f620b415a822d07ae1eac378912c856b18bc15a432388ae39ac4518322856b096415a83b30f561bc4b00432397463aca119c233064634e418c9000882f058c09581a4864704d420b83231fea120e42c814916c201e481c87dd045a120c013919525b10c8e09a83230907115c0464417826a115c69c94551e210c8e12d817f8e8e151c10e806902921f3c0bf88d085ab3fd41918fb68467020c8018d391d75064e16a8bb70326105c114413580da02fc11992ef026a03fc88a807101c2000411685891f7a3ee47ba8ef51722120ca674589817e000411992ef026a08b4016906b0476445403880e1064b0b248708ff71e263e4c6aa8a10846701b411980bf1d6a000475c861d1d3508ce03680bf064a08cc04180cf1aca009c2a6871d085616ec31c8dd1045a08ec22985b91dea023493580850aee3dd41759458846702fc19285891ffe36946d4854d0e3a10ac31c8dd1045a114c2dc808d1e1e49ac04285670aee08cc7c74589864a02fc2c4861da562218c42d861c8b1300048028db71b66153438e842b0c72374411684530b720234789926b010a159c2bb82331f250c9605f8001064a3ef47dc8fb70246116c9704325817e00c40008589064a3ff431a89c6864b02fc00090e104820c922c4c55b197a162218cc31920f9127e2d6849e8b8b21942cec7e500fd0876a148068817f02fc01c820780da3eea0bcc59d063d02fe103803902f201b405f420782f200e4103806d0b8a38b484092291f6e03fc094940d1dea087444945c5a22a3edc84783a781c202ccaf48ef4840f01b42e281790072020c1d38f3d1d3618f4390852308d2045444f8ef50266081c4da463d9d3618c66618fb68b8b00e41d3808302f217142158fb68b8b125c74d8517285d15be2068414874f00e4041817901660e9c126863d22150e9e2b783a71e7a02cc74d811b049e01a42b5c7d5220641d21d3c4690a9a3a6c1278d65016600f42b58ef5025a4f246e8845f2ac61c3c013812123de2c945948b1520661f3c1d382828adf01b474d824f01663edc24b8517015d15aea2e87cf22090d2613e834907151596060974a89db03044c3448786160c24815425788b6095a22ac2871fa9095e2d893ac807301b401c42538186030470a40c98ce619fa05bcbfb0f4900e60bc803904ae02dc01c8179019203847888085245204d411691151fea47e499c94f0819300e41668e48816f00e4064817908aa392405b82528857153409c83d70c6210ac81c425388d2094a22ac03902f2032475b8f9103fa47e493090aa84a73adc7c8825304fa27d21e2d577219d032601c81790192095e7ed8f58819300e475b900302f2032412b8ff48703048ca064257804e0f141168257039f048494f91f882b7081494294d6819300e40bc8cc31d6d00e631f815b039e42040ad81cf08aa531401c81790192391424385b119f903260ad81cf007203241028407070113a636f8644890f08b42d18e44878b2ecc1eb81b18a9a59b40d841cf82b600e422a81cf078a121cac78e4d195232940d8448799b23aec66e81b0839f05e40ad803908aa073c1e2c22d04b2442a0e7c243090e08141a781b702e627ec4f481cf2326285c530856b09d62e7c4b2831b07260f12243c56f1bd1115631f8039043605344f442b38ada0aca1e8c2eb1f1900e631f8038874f13a441d846d0b8a2c9a057c127015d02deab1846f091251c201cc03102b6) (q (ReplayFast.packedGroup 6 0xa6614c84510bb907262b381c88b83412448e44dd826213722ddc5412741097e12f92a48b674f848a485ad22d651c2063c45b018d139e147807a89c319641e9829d09ce138438d8b0e8b3b1964215456f8296591a15ac45b0569138610983d3053a151c4fc444388b6110a122c2452dea1bca0d7c45b05d603040d7431d9f4e0afc79342978422196422b83df0a8e44945df8321052e40bcb4a42138cb20f7c3a3854717e906c61088031063a06c414c82970c56084cb2a43a78a9a15ba193ca912a0d0c162a08659235e449442c8865050a05242ce425187da243c8a440c789c21f4c3f587cf20921f5c40a825d0052094496780c6817702ecb7b8163074e0eac058851085ef09b439483d302720e3c19383050ce60bda193c26d0e520f4c5d78139071e0d0c1e78461064d169690182f908c251c22c0c0b915d115be09684a91ba24f24b78886f0e1e117c93d846d02ed03ae09c83d3063a500c332854d2de21db45b780ea864f0f4c09c95ad11ba0c9cb6b82f6877f0efc3db456181b2118c2e08449083105f602f817c8a7704e413687292b5a42ec1938b8e85a30cec0a58d010fba4bea152c3b305a1069e152830f01aa069a27ec3b3033d04de09b88dd1f5e017c20f8b61117d13deb5591248847159c2d0842289d704e48f844ab805615b45b644a184c64552172c24905c9127e082814b25f62d543ee448f81a22b2a241c2f908c21ab218cc203063111c60fd93ae885f023428641b187a619640d844158406097495f43dd8e4a1b3a1ebd1f908d22aaa1e7c26d0e5204e453243a782c6590a191d3b106450d0e6cb834308c2117c17b830526925c3a1a4c1fb00f10c8e04691f28633021408582eb1c7d0c4e4948471096203da181d1950fea52c49de42dfa1a6384a15ec2bd112d0b562b6862c859346545ea42b5849e064a14ac0d101822612139c57504e50a4e1a386ed09410a36203877320f509ce94983f6841f1b8c39c81dda10e2f2a0e7c42f011611b40e4c265095e05841078d9a835f04646249716821f0ce433840ef850a495205bc139094623742a0841f2192546203fc06d021e423c077807f1d72160405b86270b6504d60ff856d00564934ace965880ff043c84780ef1d3602dc119807f0e4215346e8876d1cd63ad42348159050e17141ff407f81de043c84780011d6e3a6c05b82331d6604d475a854708ae1d1c735849d246a0a1c3ee885d00fe0ffc0a490a6826b043c84780ef1d3600042758eb681df043c05b82330c4e03bc0d781351f723bd43b68fb7093a07247de8b870526486a0e4c10f0eda3edc0008fbb0323044424e8027262e472209ac0ef021e02dc09a8669032250ec8708ffc832304d40d785bb064504d607780b70466043c00081910eda04d20d7c0ef016e08cc08780770b122dbc7dc8191039206bc33440ef839e03bc0ee81cf050e0c8c0468c5e83bb073c271810f016e08cc1eb908f00ee00040c881390e4215bc81c84150a9a117c20984a7169607742368593034a2314472908283bb0d2413e87a905be0e3a0e7c0b70466043c03b8b6f039e06bc33481910c6106be5b7812b07ae1c7c94b857704e603240d7944f071e05840af9638839f043c05b823316de18c40e4c10f016e08cc5b7862703220a1c18c8b831f250646031800123ae0b520bfc027244904d669c8ffa821f04d4087806d016e189c5c385b31f79043e0879115026a02dc0368233000202cc7dd8e9b049e45540c883a70f9d043e09a80b3016e08cc087922901c203fc03680011f6e3eec77a870908b6127446f81dd09863ee42d681ce821f01b405b8233000204d40e4874708ae151c10380b30c4e3edc29d8e9b1dea1c24127849d03ba16b408788b1111e05fc2eb41c9826a02dc313806d01663edc7dd8fb91d36145c057c24f12fa1024057413580da02dc09a86690466189c0e491150e3a15346e881e90b4a3ae20e4c22d016e04d43348627039213f4070807120f20b242f285e7179603641a5823f056a13dc14683b318b50726301822d024e250209ac06d026a000405b8233045a072488a8cdd1d6e09640c88eb523f2217440783cf1d1a0a546158e6a83231534251885912322d8426d81910f2609fc1784295a3ba153403b806109524f246e8845f0e1e44c423684190c1a164a0e7c88f0a8e1d1c087d031209210041ff857d08ca043c2b041c9826a000405b82330062073c75b8ff52452038483c80ff1e2212740f280851ff64c4c2a387470292234428884ab016251fc87d8aad15ee0c0c18981c900a5073e11681cf01fe48a48ba41cf816e189c09a822d0466073c070829517323c3214ac45b11823fc20e7ceb302ba3ad42a384570e8e39ac24e870903ba16b414a88b1111e588c0bfc535098504d605b8627000205fc013813482ff02dc11981cf02fd0f3e2b68b5e839f08b400082411a72120c7fd8027039d05fe000806305aa08b412080b70466189c09380690f9e1f54824889502fe116c47f417f800205fc8fc8ffa879b1c043818fc2874f41248fc8fb88737176c20c41358ef204d21ccc2eb0242026a1c6c709071a578a192c243091e2cda15ec9390b4508ce33780010cd902de1198031016e1d643158001079a470a15acf93193a3c4a119c233040e00c405b8759056a193437a42b5816e192401880b70eb20ad436281d514d5) (ReplayFast.packedGroup 6 0x23460a995fc9073052c41c48cf8836415a465c415059d18be8c692188bdb031429690fe8b2f523c0e08fd9082a3e7a2afd2f70dd90fe61298e57022a4c1210ac06309de101420d84f30bda26c202bc22d0f5251aa02ac031229a074c202876f2eae015cb0d91672ac6157c02a952f07f2085448385f887f310144ee94510c5d015620281d30062015402d801107f22b842638419086a165a464cf67018628523dec52d0f7a1142357c4071ea6551457342f9a4060be43578bca918b4c0403c48bf933a22ee4ca8437133122b60a38485130922a66c681949013106c3458808913f49e4aea42bd857a114244ec6770fe2085c3444899a82e179a446d2712495220670188df1cad21f645b889508a1069e132854f034d21ee46f8efa90f308144ea487791262214b42487588b606e499784c48ff304943fc487382be543a438c56d004a080c557486ba66e01fa107c05f041d1efe20d87be8c8b00dc32247f980464e6a221c52d0885075601781d48c8319043fc4039854e00e2192c2a70649187e209861e82ab0554000408f811e0002111c4e90445216e3208ea68e4b12c4a4c46298c52000236fd05d00011ac65bd80008d4348840004653a06e0002274c6530001103e030808d218e017c08081531cdd078635881e0841311844c041a78cc65a340c18209034d0f3eb3b87ce8753298cad28a5486671b8c3954221ab4641cc8a141df8a9e0f7c33182212286077c19986a1079d08862bc8220873310d4b6a42218a9e0f7c33183a92d1a074416941a78e4a069a0efc0370a9e0f7c331843f081e216c3d687af03be09a413284e883bf59b41cc87ad0f5e0b4c36f82210b25076e0ed929d03bd219e05480d490b7153c1ef866307325a3242ac54f0cc64a42422c0c304c651ea3fdd1e10cfd11ee29586ff08f5197622d865c8717058c257838a839f12bc0e78d9a849b168c092824d116222d483487eb1e9119763848125268e130a279c4050cc213bc220840f16fa1552260c65d1d5512f632e965e88f712740dc932f09790f7637f81990ada554463d43cf85a60ea61ee83998f5a13cc3d7438f94d65544536438ba81e1fec287434389864cfc26042e78cbe4abc33442d997fa0b62051c2eb05b211ec051409b827209b41e98729071e0b9c1c58343011a027c04d8453010a1df41e742d980520e62106c03109520184202914d03a65d5c330855b08821524ad184d32daa08541068d81119a17e492783a8847b04b425492df02be04841758b1d0d8a0b6411e86d88d53098c0354641883a00021f0c131045a1aa432043a19b820e841f046a985f21aa435795ce9083045c7ec483f8ce64cf43414173826205cc060811714f627fcae996d89073054c34b4837847e2aca41ac8351fb24cf434b48358d121b2c06088338a4620da418cfdb1ef1193e06082eb15251476016906b1b0a30cc9779757080a074c8a685a50c9e135c33a84410696198c16390730a3920be29c944c905337b45548dde904f1524b6e480b82a6202a3dccfdb1d3d1d162a4841b09464324202918f03a6117c23687450f721422412c27d0416262a411d1cb275e202e0a58e6e85a304141684801818a070c74847ff95be4ccc54c47fb875632422eec0250bb91fdeb3b87c323151f6e61a843518611f6629e86cc8f97198cbbb47c1a6d61f7a085c0231f2e109477480c302151efe29e906d117e1b323dcd0d9016a544a327c64f1ea518360428615057e0b3a1e8c02d266e30cc3328f01045a0afc05e42a18c1a142a0d0c54b2d020a845b881a48217021408581a112ed01b603683d0856f01b415b414d80da0532222c06d08891ede03689788f6b01b455247b380da356a3d4c06d2cfd1e9e03691708f2b01b46da479380da32923c5c06d1b591e1e03690008f0b01b4654477d80da34323bcc06d1b5d1dd60368da0845b01b4116477380da335a3b3c06d1d711d8e0368cda8ec301b475b475780da3d6a3a6c06d1b651d260368de88e8701b473e473f80da39aa39ec06d1d751ce60368dba8e6701b46db472f80da36a2393c06d1a611c8e0368e488e3b01b47c8471b80da3fea387c06d20051c160368f588dfb01b47de46fb80da3eda37bc06d1ac91bd60368eb28de701b47fa46ef80da3fe2376c06d1fe51bae0368eb48db301b47ff46d780da3d5a365c06d1c8d1b1e0368ffc8d8701b472546bf80da3fda35ec06d20091aee0368fb88d7301b479e46b780da3d7235ac06d1ea91ab60368f108d3f01b4789469b80da3b9a34bc06d1e1d1a560368f0c8d1f01b478a468980da37f2341c06d1de919fe0368e448cf301b4726467780da383a339c06d1c5919c60368f8e8cdf01b47ba466d80da3e52334c06d1c3d19960368f2e8cbf01b47c6465580da3a32328c06d1f2519360368d4c8c7b01b474d463980da337231ac541094604b40af81632a1d18c62348bde8c5f4534202855b147d14763a7851c8c5b030c18c447f8a96074cbab84052ac628f451d847f08fa2654a978a428c3b15b410190468c1b0a8428446038cba4b7c20693f28bbb1b142ee443983a610148a695630871179e20283b08bbb080c2b68047183e16aa2edcc832d21059629e841b0946544c284816521b243ec2758a912649175e036807f1e79171608f86f2879b02cc1e6808289bb12a426e428981820a22228c45b2e31))) (q (ReplayFast.packedGroup 6 0x159c07b82e12c9e020c31d96de85c3114c06089630f421f4c7e088852862179a07bc2e101ed0156077802f258645340e980550ab60b844b187a10f9e0f0c1fe96771f950ff608a914d0ace10140e9821100b61434a978b788787018480481a385b6233a02ac02f080a018496187a12ece233c02a8fca81ef12dc3b740ef805e03bc07b80d1005e00f498e82e101821e841e1865b0cae38c47178083044214f40d143c392c61f3c82487d7127200dc20e80610786477425484190b5a16f41fe853d177e093c10485ae87fb32bc89883ff08ca2fb21e1ce4f095e529c28a8543117e18ec72a42d990ba05ec2d740f7a5860b8498e8e5312c61e841e187ce81df03bc3d080f7007a00bc068806305b20ff470d80c10be90ff610d80c513123f1c5dd853d11a6266429c808285b3030432d80d100c24c7416c83fd119e16b426d824f0921136e03081330a7a41b45df91488923388481380272ec2258a1fece4f1c4604cc013811512c609840d6937f15110b660688063049e0a044c540f781a2018c07b80c1104903de01782d90182196c20e80d101ed0dc62a191ae81ef14b408e831b0292548c3ea889522061f4c3f5806100c6009c22d942f16c6131424a80810de2106407b8371288a16f48b38ab485b3098416c40ef805e4b0c06080ef0922093c08a89630ad60ff40344491a5863e6c729826128f50ff63e7947b078759dc72c431ba13e01a20c4d2c3022a3f6472940efa5860304068806100c612dc296811d01de1f5420191030312052417684af119e093cb0d82db07f60034a4e888b1c4e0dc42b68ab885db4b0c9578e5885b75e049a84185a586527472c40efa7ba389c9df8f9a805f00f496180ef005e1e1c3bc878b0182009c0c281b7043a1bcc8ee8fdb0e36228c38785390d8a08e497a846508221ab211cc3ff10c2221c248421d822a0304296845b280a26f43e787d52062440c44a94eb0312063c26284e705ad0616013818525ea1ab20c2c71d022a03043bc92c30f0e018c03080870de64c1438d93e1229216f4a3882472662390c11682810b35021e38e8115004e03042969405285e1f5c3e987d50812125441087eb2206091c0d68b6303122b3411c402f843a03bc01e802f05c2021cba18682810f4b0c1088087004e04544b189050fae1f3c3ea893920624124881907525ea01e43be86970292093c42c84010d1e088431d86c50a1a16cc2ca8950810f5d0c34a402f843a03bc01e92c3063600bc37e86f70df6258c8ee87cf1fb641241ff81850d7500be0608027022a258c3eb87cf0fa61f5449c88210fd6440c83a83c3005e093c25491dd2062412403c82db02920ff420083ff0afa15fc232846717da021c20f90cd0821021e8ee821101b61cbc2d8931709e244c411684db28e2164c22986d3013a027c1768086805f12a48189049004e084406d802f25860284399879500f210041ff81490afe119423384f117da08b413185b1262e136ca388d9108a603f45f0884289b7159c23685d50da61c1c43643c3a586157c35f431b843a0b860db82d9823a14b4060896308b626f43ea9103112a063c0c484511b12131418d82e102a2439210ec02701de00f403192c305b21bf40b686f70cde04544b182610fae1f3c3e987d525ea087449c882120621fac881889525ee1a0c0a481510d7612bc1e186fb10b20d842d943c3818212dc296845b035e2d8c0c78d89098a027c040800506360f0c07b885128150b6601382d912c64bd434d856d04c2241a16cc02701de00f4030856f05b2193412780670f9e1f4c818855f0fd612a4099807902921cd4040808b0182045404e845328e2390c26d93310d4a1c8433e95070aad193616c8061004e018c11687a904c61aa43eb87cf127240c410e92f70292157c140859b0c9a19c42d988590c7619b22cdc0c112a90b6696186510d7e030408a896304c215b410e87d70fa6052440a88210fd60b6411681332d4657022b7c59b049e15bc359459b804e4ef43e988850fd61f3c824811d0a5a4b0c32880c108b60274130856d09260014200859b20491ace01393bd0f9e40c403c81491112234412787d30fd61f5c410852d0ce250bc5b185b1035a1acc11c456f895e047425b841f2a4608743e781492092529c1ff901b0ab10c0e0a58303100a15ba2afd0492062157c20f84af1a45241e3eb8939035a4dfc4884905a5ea1a7a077c0ef120a4c743914905807a241498e8672920b030403180d111ea4b0c98e86c30f0a00dc08a8963130a1f541279103131641d413286cb028e452420383f481df03040688027120e03bc391871d022a4abc8328985267a246c48240ef818203444878669022a258c2b68261130a1f5c3e9898b102a20843f582d9045a0dec28695ed01de242a2fac2610be924965b1808106e1246e3e286ad232a04cc02b490f8182477a1b8c4b70a5a051c0c483711a79243631d8678920f081c33993d70cdd241637993d70cbd240e69c8e1491ff12dc08e898291fb23f4501854319a923f650189ff11f7150c1f343a193e60e844f748ef822a25022f3c82f010505d60e9914d0d5605d40e6c1d3229a1aac20292ef24fa00d402f85e72f02032406c846304e207340e8844b0ac2050402d841b0bf20bfc4a383472cc123b67ed86ba91d745340e9876f0af215cc2b042a3abea0a8c46ec30f21d5) (q (ReplayFast.packedGroup 6 0xbac2e287ef0fd220544418c17084606f20d7c28f26063b2a0bcc055005e09141a98179266e5cac116852d0b6252bc0d7867082f35cac1169079266e14b4961858b02f206bc3284179845a08ec92485ad0e1214b415e8451112e224c49c888502f217521a9c02f00aa0914017937b0dd64b0c3b385b1083e116c08c80c10a5a227c179873f0e7a12bc3a3833d08ca144c0a488c4867b0ffc9aa844285e7116c08c80c107a90916122828fa66e2262122d2c326064534202937b1d8e106c21e866320e63b3c114c6ff0d8a314c4b581078dc6430202ac02f25860154083900d0de63afc728841d0cb64cdc062843f1f32008c06890790a2a22fc021823b040632b2083c055005e08a43b08723018a14b408386ad2e4208b408f845b23221f143e491010fd2440c26285c5013e413437c87030e1508a602a822904a6034499b92c3245241e407f826b051e070472e8e250cb60bac22d824515a22d34576428f838248a407f852d004626544cc804308621f241079103134241341a9835f1322263c17982928453015401781038a5a37bc06281071ce201849618ecb01a246fc45f811908b64dec3e287c91d8a44048818887095a233c262903b209a110c0a4877108ca0ebc46b8ecc80ab040c02a414f8c760f72081c02f0206107432d814f04524cdc01a80d100de41ac21f80ff047609ac107828f1c4238ec2b682eb182e2034409906920922124af691f908020d9c1428e4f0afa348472a428f8a2a03140118fd9133a268402185c90f92266c8819203031e263c3b8835f115108a60a7802f1bd60314011822923963af2114c02f029e03446f580c5020610741478e8f267a464473687c300c212bc25694a70452099445642298a2a150c114428f804a37aa0a7c02f0206196c20e852d029e4cdcac8803501a201bc835843f01fe09ac10780c108b60a3c5858af1098a0fb44498b05110a05e2147c15d0449053e017814f051e03040688103115a035c19e43d5ad0a48b46c4433d88b60304647852d0cb6107410b88bf1bbe018425788cf0b7a0cf46f987470a860f543d5850915d6111c388433d88b60464060852d0dfe3624aec88930eee1802147c14f005e040c06280d1115a0a3c062852d04ca196c20e82d704521d1c2a183d51f0a1eb420986c10a12119411c42d78b7e1542114c8bf1316172c2e6899b04522682147c02f0206053c0688023018a010c3e19049206214b445f865b083a108403d8401082616fc2de82850afa529c690971528d2459c4d085c91335089638486ff1151053e017814f26f637b20a7c02f018a0094bb680c50a5a339408c845b232223143e287c30f92053c88087e92062440c262809f00f6413414782d6804b009483282030ada1f14407965882074b0c0818303044a3b02181c05f266e00d4037906b04d60504158c8cf05b6586c5e542258a5a040c9618df1018a034408c845b242a39cc03088cf044a464445d88bf0f8a1f2431d9101110e3b3c262831f0a860f54b344225823214b475781470e1206bc5468e950dc21912081d2c302063b047299009043b00d46398fd882074b0c2968063266e00d4037906b01fe09ac0818fd91c4e06bc72041038a5a3e840d782ce80c74b0c7638f051be1015601780550cfe1d2429680d10182227411687090d5d0156062848e805f018c02a81031f864b0c7e78d7502da033c017821d03a645243d08fc8843b018c02a81031f8600bc71980c50042472c8c591451f91040e02a80631ae64b0c7e78d75019e00bc081914d03a61aac22993451f920cf477d930f0b5e1222081c05500c65274719406380aa00bc031810326064b0cbab8fdb2025040e017806300aa0894081814b043a0c0c97d8fdb0fbe1f8472b885f110a440c45183ff1cbe11dc129882e844b018c0178055043a196c01e82251fb63ec472b4225883a00848c587c32cee00848c587c3209203148e58dc71e3e10841ff80610b7e16f4232820917da510c5a98596843b4b0c72e80c50042472c8c591452025018e02a802f043a018c0a58055067a361c728406380aa00bc031821da6064b0c80681d3080a14b42299345202628f42a192332031018e02a802f07fa10742b78063036e15ac25780d1022a094c10e80212316527448482b10f8a1f0c3e481c1232a529c88194d70a2a150c0c78225117e403c11087710eee2b5c545837516190ac6010918b0f8a092c943421d9ca232cc10e406380aa00bc068811504a6018c7288e250a5a00a4a028247035a4dfc45f406380c600848c5949d056116ce3f59103124916be0db821c85632eac158456f9c06527478c456b9fb6401ca4e8e5687fb4b0c72e949d2019015601783fd00aa15acba1930302da074c2298405007a341c08a89630f421f5477c8895286245240418d891ded15ae01780552e8615ac48789630f421f3cb3b8e008ad70344031813f18960b846ff852d1986116c0608963150e38043ea8543112a3624703455f8cae1552273d49d1c010ff602a802f2586139c8a681d308a6157c2ad80c1004e0ff4a008efc8abf00bc27381d308a64b0c3b780c1004e258c3d087d30fd6418cbab8f2089cf5d0c07bd1fb01ed124678d933d1ca50f0e78d8e530607040c170c021255903de961956b1c0903be9618e5920123c84062852d0605015601780ef00aa45340e984052606) (ReplayFast.packedGroup 6 0x10642de82090c3244c214cc1312a3e01cc11d88311fb638c4bc28fc8843b087435d419780aa00bc0cb841d22fd065e0178055015205b406782070dee065c25193e1095a16f48a48bcb04be1a0c148849f01650a4609d951f2662137a12fcbcb02624f1cae7853f266254048d24197815223b2017c0a902da015401792c30c7a3a8c12f8de5018a0bcc74f93e10a7a234c7d880830c4e181c29c88bf2a2629745c08197230d097e01780a919a64b0c751863d02da033c02a825f2292074a12fc0a9005e1ee2054c0550152097c02f829109460a6416b9337083614f47d880c101a2479420c803520f218acb0d82c50752267c2d0898885af0a6401a8c3325861b0c06280d1267a1a7c098925f07c2194214cd2c3005a4cdca0a8f0120d608ecbab87870ca208b434f833b035a030404291508523097c054805525860a4499b941501a24cec0b592c3090648a407f82991fb20d5c0a58f2085334b0c72c8e271c82054c3274291a66e5054780851d0f0e1b1c328822d062a1a7a12fc0a900aa00bc0da8245a5861d9cbab8df100464b0c3b397570fee37c20dad2c31d8e054c06081b5038637c20dacec70ece074c202956308d21ffc19f8b4281af196c7d840a980aa035c12f803d05225054116802d20d63c04977933700be16940da816b1072030412295f505320b5c5e58f530912360402580a885af1964afa84d309ae133ca9783210f5e21a43d2914106ee0f6c30b85f91b02161214cc83902d6155c3158299068a14e43628b4e85331a5c34d852305d62d02122d415045a0a645498245179619d4244834b08de2a5416b822f06a21e5c54b42458cb2134c26b832116ea0b5a0dad337282a16940168f0125de017c251841f095a4f8405a831706520d2c2de97670c562f2c8d2848909b2030412295f5009606d4054c0a9247d0916116824502960b5c4f687d10a0a2be457983450ebe1d6c56d4345857e19b216bca9315460d6454a4245848a1ab2148c25f01ae015401a8c33045a0a4499d811710690a662ab8a9f0a4614e436c429180aa00f4251841f26760c5c203964c848b1a3c380824484bf4c0c02a80d701a2196c20e843f1f62479499b8035245241e43158d8509a608ec0b58bcb0ace122423781f1018208be5508a9b08f22a720f8c14b02a638046bd8eea81af035c981802f03e23f6c37541f1805e01540188761007a07c411780b58cb22fac61d8859016a2462117c73f0202052c20f84a301821dcc3b186390e7a18ac22285390c7608e42328467045e43b45a88513128a183a117c4e325862c045508b09124e2a2c282914927c213545798aef0c0a182458686d508ba2c1c563857f0522213c11741f18c72018492491490b7a51c412f865917d614fc42c80b1235e05240f888651a421f94878425f8ace18e40309149095a030439e84450a7218ec11c846517da1044a2186a50caa390c426822c82d311a411c40b5816a05a487d82991521035e02a802f0182035c0decdef00461d848e59191228a3b1206bc0c101a22b2c01780d100aa035c32d802f0182034402a81bd027a097c41480231045097e20e853d20da1b342308b6105ae1cb20dec1bd1fb637b499e8e6e837b30ecb3b87c3232237cc060825e81af06f406b425f8a7218ec45f40d7883a018425484190b7a16fc12f80d71fb60d146f68ce71a0a08248c894430f861704392425f883a10642df865b0a7a2efc06b9149114659dc8a087c30e5a4694aa891dd07f60a0400f82f12316097c6f141bd82660e4420e8061095210642de85bf0cb606f47ed8ded19ce0d140628209004620049d794430292022c39a43458ada37b41248d7a837b0e4426d41798dfe18ec362838e80ab00bc961805502da05e437d8fc51d3a10740de836703a6101488f88d3095a51a424694c918a60f34a82876e837b01540bc8e2f037a3f04179c7c125ed06f60bc80551c5e031437d92c31f8a10747e180d1267a3bdc25791910f86529c28a854306c222fa0bcc05502f206f49bd86ba843b087433941bd840e030496186fd083e14b4179833d010611943a38119042e231434181490a6105e602a8179037a4b0c1a2817506cf101420e90350abe447a1a2c1d3229a1aac231978101b2114c2b3840524fa08ec97780ff02da106c345911f087a16b42a194690c4e41cc04183671f9e0d14a8286c5079a314a1b3c5d112ea36220dec05502f206f471980c525863f3c296816d08b6085c9bd8efb1f92233c25691910f92440c443903b08865a140a4846501060ebc46b43538c761772122c6c5161906f696180d1018206f412282dba6f63f2a122c16d083a0914a8280b30e122684147c6e30c89091691480ff04364d3c4c48bbb1c6106f606080d102da4b0c0de8e35267a046422d8efd119e1ef4059812f05b62a0a0dec8d305e6020a0bcc055005e3a840bc914d03a61aac2298567080a4b0c751841d1d4214b40b688ff08c6112420c85ad27463a7ca188c7f0106131444b8939035f18ec2e741799bca4b0c75188ff1fb20bcc74f88d301050156017805502f206bc37986f5266e41e4b95822d047648a407f865f25861afc036856d182e2034409906920922124af691f908020d9c14286ed0afa348437741afa5860a3c9818ec082f3015401792c302f206bc3b09079266e1c740d6972b045a08ec29680c10056))))) (q (q (q (ReplayFast.packedGroup 6 0x89429742178c7e192472f4103854e040a100c2a7064a2c4a0dec143231226ba0dbc9f313ee1e744fe419784022244174410f86d60e7a081c27f064a27ca067c759107205ac4e4879f0f321e8c3c689cd139e27144e8869107720ed43864087806a017c20e84a322fe14f4864827a808710748bf8366805b100ca914003805e030401680cf0006021c081810f0a5a065c06888d3117e192472f8023258a010a087c0870206000c067802d005e065c0f38e508207021c00180cf005a030401781bd023206dc469810f0a66040ca4e8e5e836f04642029431021e14cc4a08ecc821f23cc40140878006033c01680c1005e1bcc29682170d5a021c3b092490b5a0a1c03d8c470fc21c7488194830439021e22d81190a5a0304a1789bd280a021c24d87d5036e440c44a8533031e1c2c2624003819e00b4060802f0006043c0cb80d1047e107c06088d30536145429c8e5500464cf48c582d71e39065e153840511a61dbca828a2a821f000c067802d018200bc08780d1032e08fe296829a83fb096c3e987d50b66262a0cbc10f11a603440608197022a3b0c31f8539117d043e8a681d3080a1aac06497812862118c346844b03fa14b40608217023231dc69c8e75118a043c91741fd832e03fc6258cfb01f5065e0608243050e065ca45882b1b91065e69c8ec28083008c0fe92c50081000e067802d018200bc0cb80030a5a046422d8217058a08b43f8942b2a0a1a6a001c0c1047e1a540a5808525f61f743ef87e91036217c08088c5267e02740018454847f49242d68c47050e238432f87e3290620b4116863f22f9065e060819702320a644c2823f027d0a660cb852d0182085c22d8119083e0a6409f873f21da26cc4db942f14ea156424a8e388533065c11fc4af023214b420f80c118ee34e439e922f118a1d1c19c814918b9065e69c86f4819f00b4060802f019e065c11f829905a2395c803933d1e3e1fc40e082e18c96540a168d37b2b02394214cc56b02063afa11fc02d019e0d9c0cb41bd91de3afa0cbc6f326f61c6a067c02d018200bc06780d1037a065c11f852d0232116c10b82c5059e1fc40f38e00847f393c0f3d2c52321065e01780c1005a033c06881970a460a6a0dec0c1032e079c11f852d037908fe75e8a0b1c9d079e06081970a4606f64cc85550cae079a0cbc5531332148c29686ec819f00b401780cf06ce3f6c06086ed0a5a046422d82c5032e085c34b4197845a520ca158670819f00b4060802f019e45340e986ab08c611242258197037a312c09f816b14ee34e440541bd880a03041538061007606f41438ac4837b432caaf80fc832f00bc01680cf067e065c625813f229a090c2d885670c7e24f440589a4832f0cfc0e9914d0d56118c224844b19f603f2067c2f326f61e8437a402d805e0a9c01680d1032e107411f80cf00be06f4251853d21920a620dec0c1267605ac0de933d1e8e261a0dec0c11cae380c2918a44819f065c01680d1018200bc47a80cf047e00b406081bd022a0b841fc4299806a09ee99d8487229245045e586a500be4f842de84ad0a7a128c14888db04f61cb211fc0c1005a065c11f80d1053200bc02f93e101a20a1c4c686091f610a66017933b02d6030415392290276261c14c814b1c020b3c31f8205077209643e39190853718fc45f423f832e00b406880c1005e23d411f80cf9f62033c9f0423f805a00bc0cb80d1018208fc0b589870296054c4058e01022a056e12d815a847f030447a841d09521064143898d0c12079a0cbc02d01a2065a0f3c63f1339065e0608aca819f1824929402d819e10748bf80cf083a00bc153802d094614f4864914d03a6101422f8d9500ee4524054874b08da2072016c02d005e3f6c4778ec4819f00b401782a70ef236ac067805f03ce128c8a493e1179616f40cb82910d5a08b411f82d083cf3f6c38d40cf805e23bc3b040a98a7a128c2399512805b00b420e917f005a107406080a9094614f4864914d03a61014355845f1b2a01dc8a4930f124229d4876850a815300b420e80c1005e45340e984050d56114c22f964f0d9202a40b58fdb03ce009c8ff92f50fa6033c79141e79d92202c3628b468153018425484190b7e5d9c7ed8d3919c6339c236402d805e0a9c18a802d032e090c14388a311c250ac91787e3105a372433687a70151065e02f93e10b7a12b44d6825f032e4524119829a826b090c09a402d805a03040f388391fb61a5c97d808502021f743ef87e1118a1fa442f9103274a061c01583b9015219c20f3c1312a3a08ec7ed863f2856079c33883b92a0208b218ac3150062228c3158d39054e08cc222863f14d50c567ed82f39a721baa16bc4af2af10b161dc9616843b572c11641978a7e2d849e340cf910a20ba054d51f045901561e086ff2bb100be02a80a9005e033c961816d1c6a1bf401181970fee3f2a0cbd2c302da0bcc71a416da5861bf47808efd2eae2aa47e540cf80aa02a40178197043a05b49f085bd095a107c25180cf26760c5c41f82090a7a2f2c9928291234a1a9446d827b8cae147c86a86cf2bf50876054802f032e015413d929502d60344060821d058a0a660a982990a9233541f38a96858b38c499e8ef88533148c0a98a9e84f702a40cb802f043a107402a8299026205b406780b300e609ec8ee82c5194221046b642c58952) (q (ReplayFast.packedGroup 6 0x2b4001802f25863abc7638117144d03f607e852d096e02b401c8003005e0a9c29b8119028e04bc4db89af0a8612ea097d2c326f60b3c323901281fb02b4001802f054e4b0c29b80fd1fc6051c24283b9135d040e08a831b00d2054c3ea82cf2206572a07ec039015a00bc07e97570a460a9c29b8103059d03f601782a7015a14dc00182a3007203f429e88fd294a28bc02882a913c503f60568039000600bc961833f01fa054c1678ec720260ee443f909d094103f615389c90a9212ec1ae40fba586394c06280f19ca601047cd40cfa5863b0472980fb0af502b606780ad01a600e4001802f25860304078841b01fa04bc248852d18160a6c792412f80be23aa07ec039019e02b4078841b01a6017c00188eb01a103c696180030182034c0b581052e964b0c00180f901824bbc07f88c481a7000c961810d027e00e406092fd01a6036c2028a8081b7106c086813f25fa43b48a681d3080a1aac06c85fd08c6111c289850b0a8623743a840d380064b0c086813f02d604144d240ad819e00e40018061015a034ca4182b081a7034c05680cf0072000c01792c30182188407883b301b64bf41bd898b01f614b422d8999031e150c4029195280a3b2c02a8ece81f7403412d8ec081e34b0c00180cf0c42030406980ad095e00e401780db25fa264c1e080f10a5a26642a18e611d9e406401181fd277d03c68068ec102b6394a069c0ad0006034403080cf01a600e206dc06101a7068c0e940ad819e000c01780ad025e520c97780c101a20a9c14f92c301a604641438a7a81a7394cab78f9a815b4b0c00180cf01f200bc06080d301b60dfc1bc836d06f602b44cc89a1131e26444c585550f221a643ac835b134502b606980db06da000c06780610072034480f833f011202b407e914d03a600c420686ab2052158206dc02f000600e406780fb01a60304961834f13260f041da818901b2071c06d898702a63b1c0c2900881b7036c07893cf1322268c36e86231fc9071e20289948313030496181d3132e116c80481891d8103ee06992c30006033c01780f900c200e415380d105460cfc8a681d3080a1aacbc084630962112c07e8375251a158407d8555147903ee07d8435147903ee21682aa81f3148c296900881a74b0c00180cf0c42030497e935d019e00e4069914d03a61aac064978108c6112c25940d3a6ba01844a3833f229a074c20280310d560324231844b01f600ec1a0816f2872473446681cb1b01033e01c80cf0276000c07c841b094614f43ec906d0e420a8422380d281f303e4067813b25de03449618003018205ce0b58105130d03e601c80cf02764bbc06892c300060304a8f802f054e209c0e383c10a7205cc29e8ad90e8203e20b9c039104e033c09d802f054e05cc3a083a32b861cd41b5800d28cd05ce01792c30006033ca8f803902764bbc0608827038e0f040688172838f3ea40208e6082e70a9c14f82871585034e251853d08360a8405492d521b1033e06980032586033c76597431e49033e961800301a6040406080cf076600e4017817304aa47fc3eb87d30faa20843f59103030e522c0a582e881a7033c01c8003005e0a9c96184a90266209c3a081c72db203e406080d281f3209c09984a9083614f43ec906d21b20a82069c741026612a425b834f0eaa0e8c07c873506820dac1b7836907d20cac2b1820b157a2a3c55f8ac10d2205445c940cf8072000c01792c301a63b2c01380cf25ea3c92067cecb022a209c06783c12031034e069802f0072000c168829885d3009c12d92c31e521c849928453013a00147d542d181824b0c7d8862705a2096c4b180270af61f4c3f582d702962364831840908a64c5216bd7571c090b469618e73267a5d5c6f84299a586000c060802f02d6041414c42c5a58604040608e7310663b1a14cc2a7130e0a8c13fc287138109569618101018239cc0a58187100608fe81891ec82e704040828187100a200c8ca91ff1ce6517476341058296054c7904101822a040473940d38072000c01792c3018204141e088271d9e045409982a7130a5b6c15180d313520cc42944105800600bc06082a713260a8c8a340cf826626ba01cc003005e4b0c3c380390d7e033c323822c8073095496180030f0e00bc11f822d00720ecc082869f054e0a7c0b94255a586000c017823f00720ecc1538787045a096413f8287074108fe01c83b3000600bc14c823f25861a7c0a5951f0ca21e1c0608101030e201440d8568847f4b0c0018787005e0a64a8f865104aa08fc35e85b1050e493440c8dc885334b0c00187672586000c01c83b3005e03044b181150faa440ca4581870d7a052c11f869e80734b0c0018787005e00e411682990c8e1afa14cc02f007208b496180030f0e0a6434f8105820a052c1dc80c1030e2d544024299853204c4001802f007208b41dc82a70182045c53f82a302e70a1c0b94299805e00e411681038772040a01cc003005e0a9c96180cf007219ac35e83c10c6e0a7c27240cfa586000c35f80cf04f7302c34f40cfa586000c01786bf019e0a1c153829f025e04644d440cfa586000c3c3802f1a721d9a01cc7210072033c09d9362819f000c961823f0d3e1e1c017876728324ca43e74039847e12dc3ac92c3000600bc36380390a46033a11fc72102664d8c96180030d8e1e843f88766843b) (ReplayFast.packedGroup 6 0x568c28189bb0d7901f63a68733095200c403084190b724a5c1fd8d970ca21ecc4b8859b04590156030876719ee33cc0e985b9119d00e6001801f258600e402a94630f42083408a807392823f2a02ad2c31fb61b1a01cc01f25863f6c763402f849653e200fc061000616dc00084e9083a50fc20c84b10952007c0aa803500560fec24382728057525c3198462803f000c2db800100c2107420c8495005e14b4a178003259a16dc000841d005e00ac08f802d26f614b4274943f1bda338c1fb85eb0de210843e1888f2316131400f915a805f00ac1a780030b6e0004030841d083212a424a84e9287e4b34016802f1b7a3af472783f700421b7c11d862e805f000c2918153005e200c2429074805f13a4818888900fa13e4142873710b500b6000841d09d2518c2778405005e0bf418482bb0a4d00ae0158055000616dc0008061083a106425484b109d250fc966843d0d4215549bd82cf0e3e238c13983f123d500ae02a8039054e000c2db800100c2107420c84a9259a00b40398035011e2e847c183851c7600aca5c40739c9e0b3c062948300823e5a016c0550072000c2db800100c2107420c84a9092a4b34274802d114a1a1c7274055800616dc0008061083a106425484b100060004024d14d03a615d42314039800600e4024929b0165012613b971e8073000c966803900924dec16740498a5a000c2db800100c2107420c84b1092a13a4a1f92cd26f600f41fb86df0be617ac11d844d1d3d00e601c80030b6e0004030841d083212a49668049059e12147ec8e3a8093000c2db800100c2107420c84a9096213a4a1f92cd007a0fdc36f85f304763a7406e8fc08073000c01e802f8b6e000420e84e9287e0fdc8a6402d914a3af2001c055009200b40568039000600bc15392c302824bbc06080d1019e0ee408b807314fe0f9c28f854314ee2a1c0a5852d1e35033e9618fe318163c2202ac02f0006012402a80cf25860304069900d05c23972069c055005e000c02480cf00e612bc01c92c301820ee405686471ca6008c9618e5308360344153899307ce150c590878f0a1e08140a4946080e70ee496180d30c8e01ca069d2c31ca603f480440cf809200e4016800302e901ce9bd901280ab012401c80ad000600bc9618fe30382015472080c50a5a034414d4055809202b496180031fc614b40e0802d007200bc97780ff0182116c9bd88c500aa0b3c0a488a9083612bc285899914ea2922024c02f054e00e405680cf0006012403980ef077203040688fb11326034c33340efa586390499e8f08819f000c03992c3020a05ac024856480e7012401c802d00be02b4001802f054e12a409880cf0fb21efc06080d100e60ee4077811714fd03be836853d08362e943c490d90a1101ce9618e41038201cc11d8680819f012401680ad007200bc15380c101a2033c1dc8117026229fc1f38ba52306152418984dd150e2a14aad847d1515033e9618049000603040568e4103860b3a024c02f054e00e4056802d1e02033c7d880030cce034c97780ff00920ee401f92c305ae052c4e290ed0182264a069c51f0f1e544a067c02f000600e4056802d1e024bbc07f804907720a9c961816b020a271429b84ec80934b0c78480850c2a231a016c0ad0072000c01782a701a6051c0248241020646240a180cf02b614b401683b9136e03bc47d81bc8093051c0568003005e01240974147805e034c05680032586040c0a3815b0772061480685ed1cb906160178003015a034c081814702b60ee496183b7048201a43ea9103030a0624296857b1ca506261db80690faa440c3eb884b031e56ec06281490312394a0c2d2c301f2063cadd80c502a639620add2c31fc652747204147805e0a9c06980ad00064b0c7658ec11be23abc2968709018a540c1dc8259023e06dcaec88050506114c6be811b8ace450a081c02f01a602b401c800300920904081811b028e0f3c0344147809200bc00180ad01a6040c08d83b904824b0c03487d5220617bc291857b1cb1040e12092c30af63902024c02f01a602b401c800325863b2c6f88eaf018a0ee412c80fd1d8e3ec4313804881fb0314291815325ee4bfc0c640d381fa040c069412fa5863b2c7608e731d5e14b40cb4103820603f40568039000600bc15392c3027a41b4229812f022a051c1dc815b030a3c94060814b14ee147c53f4185805e000c01c80ad01fa040c0978241022a04f43ec86f100d21f5c49c914d080a159cb1e8d9482b704f415385370401051e78481c1018247fc01387d30fd6418a097d2c31d5e0ee412a40fd815a00e4001802f258603f4081812f02b609040a3900d038214b4a91909d2b95051e242814709c601a43ea9103030a0ee40608a7914fe061c8a68405058605242fd888a83131c241b1975e830b3f8c296923b018222a4543415b9d963b043238eae825f00bc05692c3000600e407e8103025e090403088cf0a7a12bc20d811502b6374c0e080c1004e0ee403587d52206061c0a495130a161b9c8a681d30aba02920add2c3015a000c017803901fa040c09781150482018446785ad00d21f5c49c914d080a159c91e8d94825f01844678cf3018204bc29c8ecf080a1d14bb3412f9d963abc12c853d054e07d2081c0ad000600bc96181030a460b3c76381171281040e056802f025e09040608102825f))) (q (ReplayFast.packedGroup 6 0x452202cc5a90b7a018405682091a5634e469d4057805a12a403080550062000c69787270e0a015c9f091490f6e16b42de8d390d72016435b86590a7e0b648d74059a8e2159c31d88b90a1a08b407f8e432a324cc404581ed042213c202bc05500061b5c01691f910ba46543db91ee80ab000c3a18ccb198e10748a6840503a61aacb27845f2b463a1c89886c50b5201544b593e080ab000c3a1841d198e332c0b58e8103f614844a282fb169d0126013824f0d8a47e4234823910ba21848ca888700d60254245402f89d216dc36f83830bd5007e1808853084d000e00f8003005e012407f805500c60344060805900ae050413b805b0836017c01a848725864a6c248852d1816347c7028efd23320e1c45d87c31e522bf4b54405ba586041407c88c480af007c017805500c6016402f8003006a016c243805680b7007c017805b00c70154024801f0006018cb77814080c70154001941700be012407f802f003e04ec0b6806324fa0a7c03e841b09460e6c7d8407d803e00bc961816b020a09fa031d2c30e661a7c11680c1029602141dc8187100a1fa4b7f82c10ca10156024802f003e000c09f813d0e52015406880c100b2018c20d84a3294a4c9418b83ef11ea106424385b880c7007c017805500b74b0c06080d102e50166961869f267a1b0a02ac01f009204fc01780552eae4b0c16287a12e863c82024d2290091015e20d84a30a7a0c5c2e1841880934b0c0178057003e040402c804900b6302c07b405ba5860f0a02bc01f005e4b0c080805900b6101402b81010182036c540405ba58609ec35f4059852a0154001802f003e4b0c8a6840500b2040402b40598fb2178c6ca4057805e007c961816b020a2c4202ac02f003e4b0c3b38027120901269618e7318163b02017c01f000616dc00084e9083a00bc02f8419009248a401c8141005609dcb1d8bcb00e64f92024c03502aa16dc000841d00be1064274943f094600ac5e591eb125500ae224802a807316dc000841d00be106426586a0805f000c00f802f027e312c01c804901a2324c2fb805700aa1a8202bc00109d216dc015844709721a2a024c0010b6e0124202892f0d1500e600f816b005e312c09f800300ae034401c80c114ed015e000841d09d216dc024930300624534202946303a61a1430d80970d62112483f842908324f9413c834d002201641c4405591ee000420e85b7083213eca3e403b9972106201cc14b02a6202c2738f16805f000c00084e91f62000c00f803900aa0344000841d09d216dc0b58057027a00ec1f386a1212e106426484a7005e17aa01dc001083a13a42db85f700b61c4c031800b00e61b7c1fd803b09a213fa039c61b012e4f8a031c001083a16dc20c84c9094a1334283405b854e00f42db8001083a13a4a1f85eb0ae215d48ce84df07da194a02bc01f02d6000c000841d09d216dc39482232a6a17ac11d85670c36025c0f888f90c810156000841d09d2468a01dc4e91ac20ae442d4039800616dc000841d09d2007c20281d30d62365426984c702d600e2017c02f0c3500e620c892f081e24fa017c7530c3e0c34429401f800600bc01a8ba1003e4b0c01c803b01a2030494d805700b6079c02a80b280b70a7c9618fc51fc603ec1438275106d015e14f92531c690156011918b0a5a116c08c87c50f9244043f49103098a027c1af904c807700e4001802f006a2e8400f8061282e0154a31914d03a6101493e80490aea177c2f285e901b22d94225868b0aaa0a7c02b80630076016c10c8b8505860bfc9074063abea413c29b82aa80af4b0c16d8fc480ab4b0c05086bf045a1bf4060811908b614b41dc833d118a063caec846b08ce054440188070df240c4824888500f61004249828b00ad00e699d802f805e0154257801f0072000c060806300fa045406792c3014201ca067c41b2586394c010918b128224243e287c30f923f141429195294e440c330806b0a2a063c11d82a480fb106c96180c101a23b046f8852d0c42116c011918b117e1f143e187c92202529c88184c50a8641343b88ece80c74b0c01c801f005e1d9c36192af0d7d00be02a84af2586007c01c800300c20344060802f119e14f4b728245294a018c11b848680c7106c29e90c90b7201f499293850c261784aa882f0805f4b0c01c801f018203443b386c3022a2614099802f0459015600f803900aa018c06092c3022a4c14176900880c74b0c0318ec080ab02b400f8039036a000c06880c12586015465d95671b9902b6185830702de215a02ac4a900aa018403e80ad019e5b942188994819f4b0c08a93051cb203164658fa0815b12a49618061083216e46cb81150c264c1472c94f9059d01f62bb9297258e16e408a841908665c9c4c24055a5861d9c36195670d8d00e6001801f00c200e402a807d229a101420d88cf0bb210f203ed2c301421d9c35f8073823a14b40609405285e0cf446287cf0fa6126c24c846b02a241244428401063e160c02bc57f03c1015601c801f00aa015c00f8003258604543d0821500e5015e9618ec126f63b1a02ad2c30d8e4dec35f40398006018401c8055229a101446785d91b29015600f92c3000600e43998055022a01f405680570ca207644a086fc80af08b401381150182015c12e82eb0fae1f4c40a87eb051214d404f40adadca1ca40998d970a7e) (q (ReplayFast.packedGroup 6 0x4cdc83c92291e6a0bbc129802304d603fc023845b03821f141758cc880ef000c01682050da2238414387df2a16217c32491f91ede234c7b3405980aa000c031805d005a008403b8059010e00947954059a0f208ec1358059083a196c21f85150b625c8c1128871084a3ccc15e88d30c763ce202ccf310046016430e407780060154043800300420154016805d266e027c02f841d0b625c8c7a088d30442020c29586c50dfe18ec03b828f190253946294077aa02520c07f887501790156001806300ba385402a8e090ada09240018063004238442d897231c26326464a802d2452234c07f8e190a561b1437f863b00ae35f445888b710ba22ac4789069262e225420083ff107a1e04af6849b098a15fc2c1846b07260efa02ac00300c6385402e93371c160a1c31f8be900a9017600180770dca018c02e8e831e6a29a470a405d800601dc372805d00fa433c3e787d320921cec2d884010f3642aa03ec9db1ced0176001805d005a196c03180211c2202b4052407780c6000c03b805d1e863a0c05a8e1480bb018c001802100fa0304957805c818339e4280868080fb01f46f040b58da245e203bc02d0cb601da052c0030042029470a81ef1c25029673f8e111ec23d7c12783c480ef018c016800300ee029405680b5255e018c068802d0006030c06082211d0e1b1431d8b088183150cabf91ae815b378470a824f0b62485c01c87cf1c3241241b840a580ee000c05280ad016b4abc74140ad800616c48f097231d0102966f082df1c29028631f838c813f3cfc043cbe90d0101de01080031cfe38447b0805923bd018e0aa806280cf091c014839480c700b4202802100c60ec40168405083a018c21e807700420d9ca1894c9223e145493e805f095a074c97789e501fe138c8a686ab08a64c0c00182710ae6118c2fe80a50d16183c28986090292021c033809f098a08fc447409f843a08947b740878042000c7b08f3f1eca3d2c14386c523022fca033d0731e8608a40414063805a0084001806300ce05fc01684052606000c7a185b1049e5c8c7a094310072020a033d303229a159c7418e790c7e4f7a031d3031cfe01767b08d391e7d016e1f188b680b3030c70840578dfe06ba016c003000200b435c8be9050e1c1431f805591c24f7ca8587df0b2a49ca016c003005a008435a80010e0a41e499b826b0cca08b42b68be6805b000c3a18027005a489435c40438c76064a016c0030e86008435a94050f9e000c016874300421ad40008705262e125420f80010e0a1edc90b85b10f9e40c4824840107fe15f423280390d6e1d1c69096c70a2500e631d8b68805b000c01086b50dae330c3a14021800600b496180210eae00e420d917f1c2e030c0218f45228a4662021d3372676505479b80bd06323d4201cc02d00064b0c7b480590006008478092ef017a03fc074402d8042017c01693e10b7a12b44808003008634bc39380392292030c01f80d11796128c12f8291017a08b4b0696988087035c043403980be4f842de84a3095a240433b8d2f0e4e1c148a48bcb04be0a441e880bd045a2e6435c402d804200e40018043004200b499d8055059a3d0202ad1bf11ce0d22016c055083a010c0108035000630cc99b933b0cb648a48f280bd02d610fc07f862b09a62f2c244846f005a00fc06881fb018608ba02ac0430006030c01186d7004200d46c28470807300e491440438042000c0218055000619dc36b8cdf0bad0156010800300aa010e021933b00ae384a02ac021006a30cc001867725de4cdc07f81310cca183405e402d8c1a3cca010c003005a4b0c02a8e1700b63a1401087572cee017202dc02d00064b0c7b4802d00064b0c02a8059ab02385a02ad2c3000600b43ab97572586000c0168f6900aa337c7a24055a586000c0168757080a074c22991f910c2221c29287cb1ee100b6016805500ce016402d80630a7a3ec446986a1064601dc251841f0a7a432403091492282183c83680a902662a4202cc0030cee382c02c853d0d42240a02cc0030cee107404f8e150b6e13a42d491a300b1027e001807d9a72382a033c06700025b0c02d406780fa027c02a80212762019c74c806480fb027c02a802100b6107c25182a7007a018403e853d2192452483680ff2351027e02d841f000600b49938676811718ec45c405b80aa00b402d832300aa0084001807d083a16a42db91e1119101f602a8063800600043db89d280b7000c709805b0006015a02dc0030cee10742d485b7004e3854abb91d480b305ac7098e0b1c3207ec32489ca80ab000c0168de100aa000cabd874280ab000c0168de10046030c50a8e80805b000c02a802d00b210748a6840503a64c0c2b386ab2c9e117cad1805b094614f418b8d950d62189c03b950700c601f43a5846d04fa1b941f2407d873a25ca031c42f1edd016e0b584052c9e074cad1841d0006558c02d8d371a6a3dac04686c5164625ac194405b83f656ca02cc02d00aa000c000870500b21b5c02d8d390bad016e00180010e0a107c25185b10f6e02f401880b50d6e18ac362863b01be409c3ee885d11e2199403c807b07fe10041088149050a11942be8c452c2a1cdc3bf877b07661c0411682652d1225643074059800600b402bc1e5017900b602a800300c212a40168057083a10140e9930300b214f46ca90c900ee) (ReplayFast.packedGroup 6 0x1b1437f80a48093010c69c804880bb44843b74049802a56040248003007a2354041852100ba3284234863b0d8a0ffc0b48c2110ba218c43080b91bf2440444d88a100ee38bc37f93532a4a1e0407f814909f901de20e854b00f9017600188d5080a074ca649563091a10ea024c00300fe560433940438086017400a8e9f0c7e000c024809f096e10748a6840511aa532421e8ec90d8a1bfc052807718a501760248015092e02b402e9237011d02d637f8b58811f023c6f2405d8092145c24b8043083a005432b9237286e22cc02e91f8815b010c053c1d32ac6101495040a58442463c1188c530af20cca024c043083a005400180491d7a3a7c31f9121013f37b404cc20500b3090ca8640498086000c024958100b1024e4d5807c80b310740018deb191e322c2a5807d03ca377a024c41d080a074c46a94c9224e3b0c36295630875010e00a800300fe1d24ac086ea802b000c00a80490086107432d930311aa10fc66192af00b2396a043c111004e116c90b80850f9e1f4c3ea90490fd6225407340438092021c00a8093010e0054024824f08b6026402186d88133009c12792170fae1f3c49c88152092100404c86710ada4ddc2cc89108133196410881830b6208b404ac7090b4616442ea4093a55e1b2a043c0151986012600a80030092107432d88d5087e021c76480598d8a1bfc31d84b708b6016406c95a328d23202043c0490006196c00a88d52606023c043409199064742047cb3d08b6030c1eb408782f237ca03bc675218101ae43b851a80cf15b41018249208d012600a81ef0dd50056001801500ce107432d93032a82235421f851523c2393c0248e5480cf005403387fb004e1bb43ba800323f22b5442e88610d2a465440d8887094208b409592350fe6125404c816102be1bbc0268659224a060c14295ed0cbd019e00a91e100ee019c12786cb00d64b5c344406b8cf21b2c00184a9025a057c203847508d247e458f809510c1019e00182a7007a01ac043808f045a024c0d880670a4219b4048868e81272b543be40878d2e1b6431d8085010e12ac338406780060a9c01e808f045a06c423481e30d36098403391f88123098496b406b806218ac00182a7007a12a4096815f08ea02446e893c901da4f8c035872f0db2367431d86c507da021c33882610ada06645e88c6d18fa0b1c3b58c2880d7000c09680ed27923744018862b00d61a8c39c406b88c2000c254812d02be00c4153803d1b3a01341f6806b025a12a4153803d036221bc0098177123e47f2048c0030a2a024436c863b0d8a021c338856d0125021e39782a7007a06c4043822c8123000c254812d02be11d4018862b01221ce423491f90d8a21845958095910e0262048c09100d7000c096802723f221744309195110e093c0358095013311a4165409585ca19b2049c261004e06b42868911116a204444281c50132024a048c003054e00f40d8822d011f55dc25040878b6222e203bc00300ee1b2c0438d2d0d11021e365854d025a2dbc9e4822d2ac604842038b3880ef009c0018659085608b425081210f9e1f4c82487eb00a647e434b808507fe028c338821111d24492029c54d0cb20f7cb3682a7007a04b40d296f10156424c06684f6802b000c00a841d0cb64c0caa088d51d7a37ac21f8ec30a2a1b1402940158dea00543a48077088a1bac39e852100a7030c0b440158dd601dc39e8521000600c431584450c7611a48fc823910ba218c43080b90fea1eec443852508a651c42b385ab03f2014c0088015012a024411390d1165604b439f40778dd601dcac0874880fb01849e485a90b7a082203bc0030dd61674116846907fe2174432880f0fca01dc38a865480ef167431c82a7007a084489283a7050a0f6439f40558a561bfc02a406785922172031c521236d017643085ad1142029c27a405998c65544630405594b6554452c402d8dfe44a2010d1f926aa3f4a001d2c3005a000c02a875700b23a1494d8f4500ba385c10280211ec644e4ac080630f8a1f0c7b486490fd2106c7b881b90a8624d202ed2c3005a000c02a875700b23a1494d8f4500be34fc6a0914d080a074ca31927d053e163c14388091ed2558c3184059800600b4961805900060084961802d00aa1d5c8a694630ace3cdc02e92e51e8901763ab94631e6e074c2298f6309de106c7b484f305ba3d4202ac003258600b47b6805d1c2e01540438f4480c7000c01692c31c2e00847b1875701a2030cac091bf117e3da43e287c30a2a106c3f494a7037219ea02ac003005a4b0c02a80211ec61d5c1818f69245203fc0ae405da586000c016875700aa34fc01081cc80ab000c961802d1eda3a1402a8d391e8901569618003005a3a1402a80599c2e00b400192c300424abc7b14055a586000c016875700423d8c8a6840503a6015433190731ee214ac36286ff12d630f46298435020d015600192c3005a114c0108f630eae10f4220841b0a2a3da4ab1849708d247e4b9187db10ba171c4f0402d80b201542db802d083a13a438b405980b2018c0018055011e3824016929b1c1607fc47088170fbe192442f8e1923f2234c709405980c6000c0108e111bc2015402c8e0b1282489409380291c1a088c704405980c6000c01680551bc213a42db841d24fe019c704405580ba018c010800300aa01647b080771e86)))) (q (q (ReplayFast.packedGroup 6 0x10c14780550006531499b822d0e12017c2569135069643e43414059840a01d202ad3370df500960128013002a000c153807f00aa08b43c2879302fa19fc31f812504b2000c153807f057a168c29588b10cf2014c22b868880ab000c153807f298a19a40a6863f0565014e14396448087547c09b40258026000c021908f226a017c00a84ad069648a499b82f9045a420420f820f053a013401282d52bd21a6a012c06d043e1a5200ac053002a01540128067007e053402c4025804a19ba02ac05d00a600540099505045a015437686bb08b6019c46081ba80cf189c32180be80ab004c00a80532a0a08b402e80510df6125c02a405d8096004a02ac5b10cb9014e009800320f2099c8408015007e0a32027c6950e1221c2026c7010e121bba00ac01300060054365804b0cfe44d4344804d143e010a026c0352996013a025d081000500560098003222a01fc070908f24524cdc11680ff002a1c240ae82d50ce1005637680e90d29004e02580550026005402680028097015400980150006014c02580391d4239c4102957b00ea3afa02ac013002a000cbac8053009637bcbac803903d238ca029c0150026000c025805300ba019c46980390a8a563c04186c500aa107c77b824f219e16c406f87cf23b2217448e406780260054029805d00065d642a280390096234c69c841f010637e4717863b0d8a4d8424e86ff0a56225c447883b113640c482485ad0ef60ffc200873708ca15f428896c70c49017603b80150026000c01c804b00a6019c034805d1d3a399c31d8c7f0a5612742d8931710e24eb44588e8908a6046c2e7407780d20054001801300a6012c01c80831d862e8c73a4069802a234c0094067802a000c009975900a6012c01c8de51bd6377c31f849d11a602d46f94053802a004c029800311a6128c02580391a72020c31d85b1049e009c04688b912ce02cc378968a80bb190c04c405380a60054abd801280a70054009800311a6059420f85450946432402580392eb2322c6f28ddf042e37cc2d882870d8a04d46f18221245e0cec6f384eb229218444bd404d8646012e2a2841f00c2058c257940f095a059c05896ea8073196c755401380721d84001801300fe1c8c02980390006004c03f87230ec2005431a8322802700e43b080150006012c37992af0e4601dc387852b00261ab4088849d004e116c0428087097e223c3d8822b1075004e2958013045a1c0c1258048809700e46d587790ec2005420f800309463c1c2a080930d5a0c8c3918031009608b4149833b057e017438e870f0c564774362895f2a0e2a448a040498246116cb9a92168073005401c804900ce013403482332b1e1bec0bc808280d3000c22b8322809b00e4024804d00cf18f4028c63f0131012601c8003002a01240288323002a12bc20f800302c6433401c8049007e4f5c1738057108a08b202bc163054e00f40e740518dea014439e86ff0a56015c39f86f50f6a21d202bc52b0c7618e4153803d0186116c1a996850caa220c2d882bd02f608b40e4805680a31bd422b873f09c2013eaf4822c809b00e4001804d0029012601c8003002a0124026c41f0946150486480930645012620f84a30a824324153803d007e008c06180670caa00dc20383f522922d8422282308073000c01c807f008634e43a44039802a000c02880690072093c33f80490d1212740268679189a4d82026c6590a8e0d548d7404988ae24340244039802a000c03b804d007208b415b804f00fa18ec29580ae80fb57a4347404f8d2a1bbc31d870104c616c419d91b28073093c02785b100720644347404f8d2a1bbc31d80270212021428687f327f2159c3e7865f0f6209940d58a50809b000c00a8077002608b42d8826309421f5c3e789392092022c37780950801004e257841f02c643340308031054e00f41e98d9b02560584009801b011202c40cf8d9d11860134289804f2d5607dc30582d280d3014400a80030e921bd4034873f00ee1cf437f852b093a095a03bc2a7007a084c2708297050101a622b873d0a5618ec25780310c720a9c01e82bd045a366c0b080130102022446184ab009a5aac4bf865480a3005420f800309461504864809300ee093c0468c8500d1012e20f84a30a824324153803d1e0e00c46ce83d309d604e485d914908be02ac066804b205e014400c80b72d56161c0fb40778006005420f84a30a8243240498f07054e00f43a4873f0062367402e873d088a18ac03b86550ada0afc116825109d501de20f84a30a8243240498f07054e00f40d891dd045a2dd4380833b12be0c9c60d405d800615041ef86590e8e4fd4182404988ae055c33c40158092005403b8ec500ba01f44dc8fc880fb000caa092af200d01deac0804880bb012400a95810e35014e95786f280930054001804900a6395c20288d524664052029c0150092014c0538cdf1c65014e20e80030cb64c0caa088d5087e37bc7288e5f0a2a125c36291f9184252cc0b4885d1c06052405c91010d2607041e9969680930054001871b0e461d848fc8861110e01240298ad50d59014e03f80310e3612a4096815f08ea014c23483f30e1d012600a871b0ec2330c379404380fe19ca00ac043002a012469c800300ba38c403b92af1f8101de35d8d6d000600f403b832280bb1aec20e84052242235402e8fc10106) (q (ReplayFast.packedGroup 6 0x4b0c00180050d7e1e1c091815d0d8e001c116870904c612843eb87cf0faa24e482488950686100420485d50b22174a003c07f0f0e1ccc02b81910d3d001600092c30f0e00143288007045a12843e787d320921fac09080270002000c96183ff23f2028c3638081010a5bdc34f4007a58600043288003027201fc1e980012586001c022869e800f16ec17296250d8d001601380012586000c3c38005045a048425087d70f9e1f4c410902d20921fac1ff91f908ca1b1c2a080bb0d3e02149d28b6706760524a8b8a20800b01fc10880ea8003000c00285b7000213a420e800700be3aac886801b003a17aa003c0050016000420e8003001a418400385b70002107427485eb0aea007c367400d800213a42db854f0d39002e00286a1000a194c00280010006004c006800b0a9e15142a5841d09d216dc03983fb0d4e005c0178014802f146400b4015800600142db84e900021074009854b0a8a153c006800b080a0064019807307f60054bc087fc801b0034329401d8002107427485b700710036000854f09d215142db841d0832187c2a58073001a00bc2da87fd0b1a0c349f1400d8b6e13a4000841d0a9615142a7841900e61b7c00e802b00190076171837d002d003600c80010a9e151420e84e90b6e01cc36f801d080a152c1fd8015001a18a40f987fd1afe432c07a40198002153c20e84e90a8a16dc03986df080a152c93f809104da4f8c00bc5b50ff9004e00286a1000a194c009803b000a0004001854f0a8a152c2db84e90bd64f9420e840507da186c04b91930ea61a142378019033a005a00cc8bd00c2169c48990b91229004e01d80050002000c2a785450a9613a42db85eb0aee4f9420e84ef2b220244136861b07da1d4c342846f00c200640058011002617fc45e403b800a16dc00084e9083a000c2a2854f0bd600e630d80970dd1006e0008a1309d210749f9910d1d56017c2db86e3217e42b422c803b0dbe431409480e104de003401980f5002a0eb400d4007800e17da019c3a5066d00761b989230c51006e0c08628802b4f8c2278014802f245c1574015861e0bfc00d4013828a018420c80f30039001e38c8001083a13a42db87830d9e18a40f9976e800b000c009805f000a001c20e88d5006a4204914908f218a0704019804d002a151401c80170e620704a778043009e014c381917a80a70164793404f8e62070404183cd1df614acb1040439c66397c0898e02802f000c8078e511f860eec06186c5235a267a00ac0030026001c20e804d11aa00cc840908f0e6200140e08035218a48a400b80431102013c00a404da10201343b7404f8006013c381852b07765a0a027d5812029013683c9229229a101488f81d10621010e84088d5211e1cc40e08035218a48a420e805f266e196c981831d087e02440ce86e9184d00cead190731795005e803900f002e3c6200ac87b1f91001e002805d0de6004c00180150e3a0094356908f000e08b2012d1350005005600a800500264cdc10382cd0e4500560098005000601fc84780e1266e08b435682bf0e3900160098003002a001401280391a9100960128013000a000c00a908f05f24204914841d041e1dbc01a90c500662f2c83d8d49054e196c21f800311aa568cab180ff0a2a066c0ce84370086013438482eb181e2b4c2408c06809b000c46a814f0329010ead1845318a21c2426288971136010c3ae863b25a1010e71488751de100ce83c823b24521074840908f041e1dbc01a90c511aa017c2b384890cea41cc25a84191a9216b432d8091087e1ba428a819d184e0654384887d0ba900960028003002606fc00980050006005484782f924521074840820f0ede2354012803904360f340598fc713ae3dda012c013000a000c00a908f05f24204914841d041e1dbc01a90c511aa00cc5e5907b0db6114cbc095a30086009421f865b04360f340598fc713ad00960018515033a10dc0128c270ea60c346418234808738840858f768067004c0018015210200143b79229083a423c1078035218a235402f90731a92196c048843f0dd214540ce8c27004b402c6108f1c803703540cf4005802a004c00188d5083a017c99b8033115e0cb4a8290c521b608ec07f873129de088400d8043009a297c00180251d565d6431385a3116241a47d580050b4622d43f5845b057a1fe42958e06804b16c422d804f0c860092027cf23092e145c050404d832a1bfc321852b00b6580a021c083016614ac31d82bc80371cc407f80030036010c0268eab2eb2189c027828700a628dc72a404f831637fa026c0ff009a013c029c33b00a6211c071404fa0160564042833b263e446486b404d9e3a3c5c38083bb0a421b1461783c718e1010e00181951e06190c143808518ae0b3cbac8a371c75006e39880b3079a123400d8c1a804b14ac15e401b86763bda00ac0130006005402181370036013402180030026009400d9135002a04dc02f84ad045a0d2c0278a5f129e0772027c04f0d350136116865f226a0afc34a40438026423c001401b8026017c00a8025083e000ca62804321020a3c00d8003298a08b401180c308b60a1c31f824c8037000ca62822d007e000c061801b17321a5200dc22d00be12b401a812902c6115c5269079111601343778347021e006c1dd82ff10ce2b72021c0030026531400a805f083e) (ReplayFast.packedGroup 6 0x3df4059862d1df9003600692c30002001c0048005000656048df8ec70f8a106c2a284c10fd20e2c0dc8e72801b001c0028003001a4a6c84080710025003600380050012000400192c31d82152c0068ec71d621304751801504423b3c14f82870b3d0036ac08007a586000c0008009000a00640038df11c4e00d484790c51c820afc7024007800e12dc961800300020024002914d080a074cbac84bd2ac6568c06c874f001a423c91480e120f22d94934819d0bca309c80b88df1e51003600b8ec6800f002400080032586001cbac8df12102394a003d2c3000600040028009000e394c760922901c203fc00640078a9642046f8840503a612f4ad18006803301c4a318df0802f11a41b28ece802b00049618e952ade3a8a009c03f00024b0c7e280c301e1003e362802080134b0c00080090d860014061800f25361bf400a800f00e20012007c0012586003c35f80090d864abc3b3400f80024b0c00486c30186003c37e80152586000400486c3001e1bf40618733000a0b044b48766801f001400092c300121b0c06180230e9a1ccc00190810ece003c3288415045a026c3f687c920c9003e01b8577252e0ef413491dd019616e40ed85f107d61c4c2c94009a5860004002800300fe505c3b3800f0d7e116c091815d0d8e002432880c7045a004c34f849d0f66021a009c07f282e1d9c4538d9a801301fc39994170ece009c2bb826923a6015c0048a510d3e1d943f3400f80024b0c001807f0e9a1ccc0028031282e1d9c0ec82f70ca21694116800f057e1a7a007c12d095208f496f862a800b000400192c3000a00d400790c521023c94806801300363972009c001001e4b0c00180050f0e42048068035218a3c94bac88df2025003e00b8005001e000c0098eab0c4e00d403780ff2102431456480012586030c00c801f003a00943318efd01660c647be402588b6030c012849d03721fac449802d1a4a130a012ceef06a63ca200ec005006a000c0098ac9218a003c7558627002e420400c801f0836017c99b828f29de007200fc45b00024b0c8df87c50fd223040dc8f08803b00049618efd14be02ca00cc0c300024b0c78d8fe306323e6c99b80991f89005e0098003001e001401a806f01fe42048628ac92eb200049618e411c0a394c24e840a8027000496180130d7e005c00c869f0037321c0dc4019804a001200bc005006a000400192c321b61b0c35f80e110d61a7c9c98650802b0104328401380960012007c005006a000c03780ff218a2b2486d800d00024b0c0ae82cf2bd23c82006c001258640240748f1a800b00049618005001e3b2c72e800d255e4032006c005258600040078e5d002655ec006401380024b0c00780051cba5604809401180024b0c9578016801f00448f0800e80230014006800f0022004c96180011c6a096c00185450836000496191ff0f9e529cb3b8495095e394c0438e048027004c96180012b1e0392009c001258634e471a4011801e003400180111d56198c00980010006106c2a2838b0645004e0008003002200347558663001e00149618e611d56189c00982b51ca5004e73084a302ca06842d8813901163902008c00f001a001400180012586009c0088013064646fc3e287c3232a40c403280ff00f2052400a8017ab02402200ac54b095221ca009c00119860bb2008c00300024b0c72c91f908d22b5442e88611c0a465444384a11c8200446618e528023152c85d88270172288c730400f800200149618df1001e0144751400f80024b0c0078eaf001a000c00280111d821c24092815d1d8e106c75585450cc60e2c7678731028a2cc2008cdf11d5e030c0088ec70946106c31a91e51ce63b3c0b283190d8a1c041d58e9506764774110895f18364c8c20c40118046030c67984e323f211a44308865110e1f3451180471d9e080c0ef8e94801f0034002800307a600049618df1001e3b0422d80111d8e3aac2a284170cc639cc23d8ece8023116c00092c31be2000c1e980c309c6237c0358e731d9e04ac2a781a70cc606a4076843f0bb60b4c9b2905e801f0f4c2a581390352069405580d5066a003c76384a320da106c3b681a108be02a2007c2ff0a96138c8fc88e510aa21849e48ecf110e06ca006d2c300021d9c00286c323c21e1a002c00d000a074c22980032eb20004961800f1d964034809802702462232007c005001a1dbc002914d001a003c2b38003080a5d6400880132cbe189c1978001258634e47e2401383a645343558003080a448c36784532eb200049618667002634e47e5401380024b0c00981230b624e8a009cc4f2021004600092c31d8e3a8c76084970c7e4c82007c00d000a000c00092c3054e00f420296672eb2074c8a686ab0ace00c4064978101b2118c3b78d9d0e561d3c22482111fde075418683cb0ab600442b0800f2806004c21a83c92031003e108800f2cce075489182f503ae08ec00a801707924044b859016802f10d45bb4015acce0e640034013acce500c0b08627086a04342868006801b0014005c47f0005001e76380631d9d001696180010ece001c32880290f0e098400286bf0006485c3e787d30faa40b43f58895001a1a7c005822d0ada0e5a006c45b024601fc24e808526c2496425f809d0d7a052428a8580801701fc1e9970b0d8e105c2c485150d7a1bfc02440078002))) (q (ReplayFast.packedGroup 3 0x5d6420284bd03a6558ca64800b1986003a005c00b001100360068009000a000c6ed800700024b0c0098e5908d20ffc56a885d1c0a440400a83811ca5005671386610a9614ec09684a91ba2390430181a103d6554409082eb1cc20ab458d4013800600242028031054e00f400286612aca074c0648d9d0796376c000966701b21d3c220851529924b0c27784050cc200542348012802b074cab18405087205c43ed40138ed2405a007d009103e4042006c009000a000c153803d1bb600049619463252e077c72c8453001e3982003c007007e001400080032586003494d803500e2423c862821b053e004c14388788027) (q (ReplayFast.packedGroup 2 0x1c0058009000a000400192c3002200340074011801200140018ddb00160044003400f9bb6152c29d95810189003600480050cc2000c6ed8007001615dc134928927e60042005c00d00024b0c0058e3502fe001a005c009080a000c00284bd2eb20004961800b2466405a005d2c30002001c00480050006) (ReplayFast.packedGroup 1 0x12c30002002c0018007237e4abc00287c311e63f12002d2c30002002c0018009237e1f0c81895812cee01ec1438fca8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40893 : (runProg 6 (evenMask 217) (s40893,get4 s40893 0) p40893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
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
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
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
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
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
  intro h7 h8 h10 h21 h35 h36 h38 h44 h52 h71 h72 h74 h85 h98 h99 h102 h108 h116
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u37 (R u35 (R u7 Z1971 7) 35) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s40893 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,Z7815,(R u1 Z5 1)⟩,⟨(R u52 Z1004 52),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u36 36) u39 39),(R Z5610 u36 36),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u36 36) u39 39),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u36 36) u39 39)⟩,⟨(R Z2829 u39 39),Z6774,(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨Z406,Z3725,Z406,Z406⟩,⟨(R Z1146 u85 85),(R Z4911 u36 36),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2233 44),Z5869,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2938 121),Z6941,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z3998 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1380 91),Z5039,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2415,Z6236,Z2415,Z2415⟩,⟨Z3173,Z7345,Z3173,Z3173⟩⟩,⟨⟨Z789,Z4726,Z789,Z789⟩,⟨Z1543,Z5382,Z1543,Z1543⟩,⟨(R u52 (R u35 Z2600 35) 52),Z6492,(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩,⟨Z3290,Z7514,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1041 u116 116),(R (R Z4842 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z2009 u71 71) u99 99),(R Z5716 u36 36),(R (R Z2009 u71 71) u99 99),(R (R Z2009 u71 71) u99 99)⟩,⟨Z2856,Z6800,Z2856,Z2856⟩⟩,⟨⟨(R u10 Z483 10),Z3754,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R (R Z1198 u71 71) u85 85),Z4934,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2299,Z5984,Z2299,Z2299⟩,⟨(R u121 Z2975 121),Z6979,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4082 u36 36),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1401 27),(R Z5150 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2441 44),Z6290,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3200,Z7390,Z3200,Z3200⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4749 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1584 91),Z5417,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2662 52),Z6608,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3309,Z7559,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),Z3589,(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,⟨(R u21 Z1098 21),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z2063 u72 72) u102 102),(R Z5773 u36 36),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2873,Z6837,Z2873,Z2873⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z3823,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1236,Z4965,Z1236,Z1236⟩,⟨(R Z2353 u38 38),Z6038,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3052,Z7025,Z3052,Z3052⟩⟩,⟨⟨(R Z720 u74 74),Z4222,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1476,Z5240,Z1476,Z1476⟩,⟨Z2465,Z6344,Z2465,Z2465⟩,⟨Z3236,Z7429,Z3236,Z3236⟩⟩,⟨⟨Z906,(R (R Z4770 u8 8) u72 72),Z906,Z906⟩,⟨Z1626,Z5474,Z1626,Z1626⟩,⟨(R Z2748 u85 85),Z6665,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3341,Z7673,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3647,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1114,(R (R Z4890 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u98 Z2160 98),Z5811,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2901,Z6883,Z2901,Z2901⟩⟩,⟨⟨Z630,Z3875,Z630,Z630⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5014 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2381 u102 102),Z6081,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3136 121),Z7306,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z753,Z4526,Z753,Z753⟩,⟨Z1521,Z5327,Z1521,Z1521⟩,⟨(R u121 Z2525 121),Z6452,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3269,Z7476,Z3269,Z3269⟩⟩,⟨⟨Z935,(R (R Z4791 u8 8) u72 72),Z935,Z935⟩,⟨Z1653,(R Z5545 u36 36),Z1653,Z1653⟩,⟨Z2788,Z6716,Z2788,Z2788⟩,⟨Z3386,Z7720,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3472,Z7835,(R u65 Z19 65)⟩,⟨Z1016,(R (R Z4823 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u37 Z1885 37),Z5634,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2836,Z6779,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z443 65),Z3737,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1152 21),Z4917,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2242 44),Z5953,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2942 121),Z6947,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z4014 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1384 91),Z5051,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2429,Z6250,Z2429,Z2429⟩,⟨Z3178,Z7351,Z3178,Z3178⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4735 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1549,Z5393,Z1549,Z1549⟩,⟨(R (R Z2641 u99 99) u116 116),Z6504,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3294,Z7520,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1047 21),(R (R Z4847 u8 8) u72 72),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z5740,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u52 Z2860 52),Z6805,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u91 Z541 91),Z3793,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1206,(R Z4942 u36 36),Z1206,Z1206⟩,⟨(R u101 Z2311 101),Z6000,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2979 121),Z6986,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z699,Z4114,Z699,Z699⟩,⟨(R u91 Z1424 91),Z5168,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2446 44),Z6302,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3204,Z7397,Z3204,Z3204⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4754 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1591 91),Z5428,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 (R Z2672 u36 36) 52),Z6612,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,⟨Z3313,Z7566,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3602,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 Z1102 21),(R (R Z4869 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u121 Z2096 121),(R Z5779 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u52 Z2877 52),Z6860,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u44 Z585 44),Z3833,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1245,Z4979,Z1245,Z1245⟩,⟨Z2358,Z6043,Z2358,Z2358⟩,⟨(R (R Z3099 u108 108) u116 116),Z7030,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z724,Z4250,Z724,Z724⟩,⟨Z1496,Z5287,Z1496,Z1496⟩,⟨Z2475,Z6370,Z2475,Z2475⟩,⟨Z3246,Z7436,Z3246,Z3246⟩⟩,⟨⟨Z910,(R (R Z4777 u8 8) u72 72),Z910,Z910⟩,⟨Z1635,Z5490,Z1635,Z1635⟩,⟨Z2764,Z6681,Z2764,Z2764⟩,⟨Z3355,Z7679,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3663,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1134,(R (R Z4895 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u44 (R u35 Z2175 35) 44),Z5837,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,⟨(R Z2908 u116 116),Z6921,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R Z640 u5 5),Z3882,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u10 Z1323 10),Z5021,(R u10 Z1323 10),(R u10 Z1323 10)⟩,⟨Z2386,Z6089,Z2386,Z2386⟩,⟨(R u121 Z3143 121),Z7314,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z771 u71 71),Z4550,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1527,Z5338,Z1527,Z1527⟩,⟨(R u52 Z2542 52),Z6472,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3273,Z7481,Z3273,Z3273⟩⟩,⟨⟨(R u91 Z964 91),(R (R Z4795 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1657,Z5574,Z1657,Z1657⟩,⟨Z2797,Z6723,Z2797,Z2797⟩,⟨Z3413,Z7725,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,Z7842,(R u65 Z24 65)⟩,⟨Z1027,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1897 101),Z5656,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2841,Z6787,Z2841,Z2841⟩⟩,⟨⟨(R u10 Z463 10),Z3743,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u21 (R u7 Z1162 7) 21),Z4923,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5966,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2947 57),Z6954,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z680,(R (R Z4030 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1389 91),(R Z5063 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2433,Z6272,Z2433,Z2433⟩,⟨Z3188,Z7374,Z3188,Z3188⟩⟩,⟨⟨Z804,(R (R Z4739 u8 8) u72 72),Z804,Z804⟩,⟨(R u27 Z1554 27),Z5401,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2648 52),Z6522,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3300,Z7543,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3563,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u21 Z1057 21),(R (R Z4853 u8 8) u72 72),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z2042,(R Z5761 u36 36),Z2042,Z2042⟩,⟨(R u52 Z2864 52),Z6824,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u91 Z554 91),Z3810,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1222 u8 8),Z4951,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2320 101),Z6018,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6991,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z706,Z4154,Z706,Z706⟩,⟨(R u91 Z1428 91),Z5176,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2450,Z6320,Z2450,Z2450⟩,⟨Z3208,Z7405,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z866 65),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1598 91),Z5439,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6621,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3317,Z7640,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z187,Z3614,Z187,Z187⟩,⟨Z1106,(R (R Z4876 u8 8) u72 72),Z1106,Z1106⟩,⟨(R Z2112 u97 97),(R Z5785 u36 36),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2887,Z6871,Z2887,Z2887⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3841,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1251 u72 72),Z4987,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2367,Z6054,Z2367,Z2367⟩,⟨(R (R Z3103 u108 108) u116 116),Z7293,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z732 7),Z4302,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1501,Z5307,Z1501,Z1501⟩,⟨(R Z2482 u108 108),Z6382,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3259,Z7442,Z3259,Z3259⟩⟩,⟨⟨Z922,(R (R Z4783 u8 8) u72 72),Z922,Z922⟩,⟨Z1644,Z5496,Z1644,Z1644⟩,⟨(R Z2776 u38 38),Z6701,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3373,Z7686,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),Z3670,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1138,(R (R Z4901 u8 8) u72 72),Z1138,Z1138⟩,⟨(R Z2219 u108 108),Z5850,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2929 57),Z6929,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z647,Z3888,Z647,Z647⟩,⟨Z1344,Z5027,Z1344,Z1344⟩,⟨Z2395,Z6093,Z2395,Z2395⟩,⟨Z3158,Z7319,Z3158,Z3158⟩⟩,⟨⟨(R Z776 u71 71),Z4646,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1534,Z5366,Z1534,Z1534⟩,⟨(R u98 Z2573 98),Z6482,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3279,Z7488,Z3279,Z3279⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z4800 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z1754 98),Z5582,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2804 u102 102),Z6729,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3420,Z7732,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3517,Z7852,(R u65 Z29 65)⟩,⟨(R Z1037 u116 116),(R (R Z4835 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z5703,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2850,Z6792,Z2850,Z2850⟩⟩,⟨⟨(R u10 Z478 10),Z3749,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1183,(R Z4927 u36 36),Z1183,Z1183⟩,⟨(R u37 Z2281 37),Z5971,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2953 57),Z6971,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u10 Z684 10),(R (R Z4046 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1393 91),Z5119,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2437,Z6284,Z2437,Z2437⟩,⟨Z3195,Z7385,Z3195,Z3195⟩⟩,⟨⟨Z815,(R (R Z4744 u8 8) u72 72),Z815,Z815⟩,⟨(R u27 Z1566 27),Z5408,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2654 52),Z6526,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3304,Z7554,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4858 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z2058 u102 102),(R Z5769 u36 36),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2869,Z6831,Z2869,Z2869⟩⟩,⟨⟨Z565,Z3816,Z565,Z565⟩,⟨Z1229,Z4960,Z1229,Z1229⟩,⟨Z2332,Z6022,Z2332,Z2332⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7014,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z713,Z4182,Z713,Z713⟩,⟨Z1447,Z5190,Z1447,Z1447⟩,⟨(R u44 Z2454 44),Z6338,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3219,Z7410,Z3219,Z3219⟩⟩,⟨⟨Z896,(R (R Z4765 u8 8) u72 72),Z896,Z896⟩,⟨Z1620,Z5462,Z1620,Z1620⟩,⟨(R u101 Z2732 101),Z6626,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3325,Z7662,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z191,Z3620,Z191,Z191⟩,⟨Z1110,(R (R Z4886 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u44 Z2129 44),Z5792,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2894,Z6876,Z2894,Z2894⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3866,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5005,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2376 u102 102),Z6070,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z3111 57),Z7301,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u7 Z739 7),Z4358,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1507,Z5322,Z1507,Z1507⟩,⟨(R Z2487 u108 108),Z6398,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3264,Z7465,Z3264,Z3264⟩⟩,⟨⟨Z931,(R (R Z4787 u8 8) u72 72),Z931,Z931⟩,⟨Z1649,Z5537,Z1649,Z1649⟩,⟨Z2780,Z6708,Z2780,Z2780⟩,⟨Z3380,Z7709,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z322 u3 3) u5 5) 7) u8 8) u39 39),Z3692,(R (R (R u7 (R (R Z322 u3 3) u5 5) 7) u8 8) u39 39),(R (R (R u7 (R (R Z322 u3 3) u5 5) 7) u8 8) u39 39)⟩,⟨(R Z1142 u85 85),Z4906,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u44 Z2226 44),Z5857,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2933 121),Z6934,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z668,(R (R Z3982 u8 8) u72 72),Z668,Z668⟩,⟨(R Z1358 u74 74),Z5034,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2406 u39 39),Z6098,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3168,Z7338,Z3168,Z3168⟩⟩,⟨⟨Z781,Z4694,Z781,Z781⟩,⟨Z1538,(R Z5377 u36 36),Z1538,Z1538⟩,⟨(R u98 Z2587 98),Z6486,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3283,Z7507,Z3283,Z3283⟩⟩,⟨⟨Z989,(R (R Z4807 u8 8) u72 72),Z989,Z989⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5595,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2811,Z6767,Z2811,Z2811⟩,⟨Z3446,Z7807,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3469,Z7816,(R u1 Z6 1)⟩,⟨(R u52 Z1005 52),(R (R Z4819 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u39 39),Z5628,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u39 39),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u39 39)⟩,⟨(R Z2830 u39 39),Z6776,(R Z2830 u39 39),(R Z2830 u39 39)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3726,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1147,Z4912,Z1147,Z1147⟩,⟨(R u44 Z2235 44),Z5870,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2939 121),Z6943,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z673,(R (R Z4002 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1381 91),Z5043,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2416,Z6238,Z2416,Z2416⟩,⟨Z3174,Z7347,Z3174,Z3174⟩⟩,⟨⟨Z790,Z4730,Z790,Z790⟩,⟨Z1546,Z5383,Z1546,Z1546⟩,⟨(R u52 (R u35 Z2604 35) 52),Z6501,(R u52 (R u35 Z2604 35) 52),(R u52 (R u35 Z2604 35) 52)⟩,⟨Z3291,Z7516,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3525,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u21 Z1043 21),(R (R Z4843 u8 8) u72 72),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z2011,Z5734,Z2011,Z2011⟩,⟨Z2857,Z6801,Z2857,Z2857⟩⟩,⟨⟨(R u10 Z484 10),Z3756,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1199 u71 71),Z4935,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u101 Z2304 101),Z5986,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2976 121),Z6980,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z689 10),Z4094,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1421 91),(R Z5154 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2442 44),Z6292,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3201,Z7391,Z3201,Z3201⟩⟩,⟨⟨Z826,(R (R Z4750 u8 8) u72 72),Z826,Z826⟩,⟨(R u91 Z1585 91),Z5420,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2665 52),Z6609,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3310,Z7560,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u36 36),Z3591,(R (R (R Z163 u3 3) u8 8) u36 36),(R (R (R Z163 u3 3) u8 8) u36 36)⟩,⟨(R u21 Z1099 21),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u57 Z2076 57),(R Z5774 u36 36),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2874,Z6838,Z2874,Z2874⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z3824,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1238,Z4968,Z1238,Z1238⟩,⟨(R Z2354 u38 38),Z6040,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u52 (R u44 Z3066 44) 52),Z7026,(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩,⟨⟨Z721,Z4226,Z721,Z721⟩,⟨Z1483,(R Z5269 u36 36),Z1483,Z1483⟩,⟨Z2469,Z6346,Z2469,Z2469⟩,⟨Z3237,Z7431,Z3237,Z3237⟩⟩,⟨⟨Z907,(R (R Z4772 u8 8) u72 72),Z907,Z907⟩,⟨Z1628,Z5477,Z1628,Z1628⟩,⟨Z2753,Z6666,Z2753,Z2753⟩,⟨Z3351,Z7675,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z247,Z3649,Z247,Z247⟩,⟨Z1115,(R (R Z4891 u8 8) u72 72),Z1115,Z1115⟩,⟨(R (R Z2166 u74 74) u108 108),Z5812,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2905,Z6917,Z2905,Z2905⟩⟩,⟨⟨Z634,Z3879,Z634,Z634⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5016 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2382,Z6082,Z2382,Z2382⟩,⟨(R u121 Z3137 121),Z7308,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z754,Z4538,Z754,Z754⟩,⟨Z1524,Z5334,Z1524,Z1524⟩,⟨(R u121 Z2529 121),Z6462,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3270,Z7477,Z3270,Z3270⟩⟩,⟨⟨Z936,(R (R Z4792 u8 8) u72 72),Z936,Z936⟩,⟨Z1654,(R Z5546 u36 36),Z1654,Z1654⟩,⟨Z2790,Z6717,Z2790,Z2790⟩,⟨Z3388,Z7721,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3475,Z7836,(R u65 Z20 65)⟩,⟨Z1018,(R (R Z4825 u8 8) u72 72),Z1018,Z1018⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z5636,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39)⟩,⟨Z2837,Z6781,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z450 65),Z3739,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u7 Z1154 7),Z4918,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5954,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2943 121),Z6948,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z677 10),(R (R Z4018 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1385 91),Z5052,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2430,Z6262,Z2430,Z2430⟩,⟨Z3180,Z7352,Z3180,Z3180⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4736 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1550,Z5394,Z1550,Z1550⟩,⟨(R Z2642 u116 116),Z6514,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3296,Z7521,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3548,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u21 Z1049 21),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z5747,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨Z2861,Z6818,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z544 91),Z3794,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1208,Z4944,Z1208,Z1208⟩,⟨(R u101 Z2313 101),Z6006,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2980 121),Z6987,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z700,Z4130,Z700,Z700⟩,⟨(R u91 Z1425 91),Z5169,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2447 44),Z6304,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3205,Z7399,Z3205,Z3205⟩⟩,⟨⟨Z830,(R (R Z4755 u8 8) u72 72),Z830,Z830⟩,⟨(R u91 Z1592 91),Z5430,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6618,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,⟨Z3314,Z7635,Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z176,Z3603,Z176,Z176⟩,⟨(R u21 Z1103 21),(R (R Z4872 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u121 Z2100 121),(R Z5780 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u52 Z2878 52),Z6861,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z596,Z3835,Z596,Z596⟩,⟨(R Z1248 u72 72),Z4980,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2359,Z6044,Z2359,Z2359⟩,⟨(R Z3100 u116 116),Z7034,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u7 Z726 7),(R Z4274 u36 36),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R Z1498 u85 85),Z5288,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2476,Z6371,Z2476,Z2476⟩,⟨Z3251,Z7438,Z3251,Z3251⟩⟩,⟨⟨Z913,(R (R Z4780 u8 8) u72 72),Z913,Z913⟩,⟨Z1640,Z5491,Z1640,Z1640⟩,⟨Z2766,Z6682,Z2766,Z2766⟩,⟨Z3357,Z7680,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3665,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1135,(R (R Z4898 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u44 (R u35 Z2179 35) 44),Z5839,(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,⟨Z2909,Z6924,Z2909,Z2909⟩⟩,⟨⟨(R Z642 u5 5),Z3883,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u10 Z1324 10),Z5022,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2388,Z6090,Z2388,Z2388⟩,⟨(R u121 Z3144 121),Z7315,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z772 u71 71),(R Z4578 u36 36),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1528,(R Z5342 u36 36),Z1528,Z1528⟩,⟨(R u52 Z2552 52),Z6474,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3274,Z7482,Z3274,Z3274⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4796 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1658,Z5577,Z1658,Z1658⟩,⟨(R Z2800 u102 102),Z6725,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3415,Z7726,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,Z7846,(R u65 Z25 65)⟩,⟨Z1029,(R (R Z4831 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 Z1901 101),Z5659,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2842,Z6788,Z2842,Z2842⟩⟩,⟨⟨(R u10 Z471 10),Z3745,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u21 (R u7 Z1164 7) 21),Z4924,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5968,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2950 57),Z6956,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z681,(R (R Z4034 u8 8) u72 72),Z681,Z681⟩,⟨(R u91 Z1390 91),Z5091,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2434,Z6274,Z2434,Z2434⟩,⟨Z3192,Z7375,Z3192,Z3192⟩⟩,⟨⟨Z806,(R (R Z4740 u8 8) u72 72),Z806,Z806⟩,⟨(R u27 Z1558 27),Z5403,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2649 52),Z6523,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3301,Z7544,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4855 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2043,(R Z5763 u36 36),Z2043,Z2043⟩,⟨(R u52 Z2865 52),Z6826,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R u91 Z555 91),Z3811,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1224 u8 8),Z4952,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2322 101),Z6019,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7010,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z707,Z4158,Z707,Z707⟩,⟨(R u91 Z1429 91),Z5177,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2451,Z6326,Z2451,Z2451⟩,⟨Z3209,Z7406,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4759 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1606,Z5441,Z1606,Z1606⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6622,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3319,Z7641,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3615,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1107,(R (R Z4879 u8 8) u72 72),Z1107,Z1107⟩,⟨Z2117,(R Z5786 u36 36),Z2117,Z2117⟩,⟨Z2888,Z6872,Z2888,Z2888⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3843,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1252 u72 72),Z4989,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2368,Z6056,Z2368,Z2368⟩,⟨Z3105,Z7295,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z733 7),Z4322,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨Z1504,Z5313,Z1504,Z1504⟩,⟨(R Z2483 u108 108),Z6390,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3260,Z7443,Z3260,Z3260⟩⟩,⟨⟨Z924,(R (R Z4784 u8 8) u72 72),Z924,Z924⟩,⟨Z1646,Z5503,Z1646,Z1646⟩,⟨(R Z2777 u38 38),Z6702,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3375,Z7687,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),Z3689,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1139,(R (R Z4902 u8 8) u72 72),Z1139,Z1139⟩,⟨(R (R Z2220 u99 99) u108 108),Z5851,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2930 121),Z6930,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z651,Z3891,Z651,Z651⟩,⟨(R Z1354 u74 74),Z5028,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2401,Z6094,Z2401,Z2401⟩,⟨Z3160,Z7332,Z3160,Z3160⟩⟩,⟨⟨Z777,Z4662,Z777,Z777⟩,⟨Z1535,Z5370,Z1535,Z1535⟩,⟨(R u98 Z2577 98),Z6483,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3280,Z7501,Z3280,Z3280⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4802 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5584,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R Z2805 u102 102),Z6730,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3441,Z7803,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1038 u116 116),(R (R Z4836 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1986 101),Z5705,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2853,Z6794,Z2853,Z2853⟩⟩,⟨⟨(R u10 Z480 10),Z3750,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R (R Z1195 u71 71) u85 85),Z4928,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u37 Z2284 37),Z5972,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2972,Z6974,Z2972,Z2972⟩⟩,⟨⟨Z685,Z4050,Z685,Z685⟩,⟨(R u27 Z1395 27),Z5123,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2438,Z6285,Z2438,Z2438⟩,⟨Z3197,Z7386,Z3197,Z3197⟩⟩,⟨⟨Z816,(R (R Z4745 u8 8) u72 72),Z816,Z816⟩,⟨(R u27 Z1570 27),Z5409,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2656 52),Z6530,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3305,Z7555,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1095,Z1095⟩,⟨(R (R Z2059 u72 72) u102 102),(R Z5770 u36 36),(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨(R u52 Z2870 52),Z6833,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u10 Z567 10),Z3817,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1231,Z4962,Z1231,Z1231⟩,⟨Z2335,Z6024,Z2335,Z2335⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7015,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z717,Z4206,Z717,Z717⟩,⟨(R u21 Z1455 21),Z5191,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2455,Z6340,Z2455,Z2455⟩,⟨Z3232,Z7423,Z3232,Z3232⟩⟩,⟨⟨Z901,(R (R Z4766 u8 8) u72 72),Z901,Z901⟩,⟨Z1621,(R Z5465 u36 36),Z1621,Z1621⟩,⟨(R u101 Z2734 101),Z6628,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3326,Z7664,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3642,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1111,(R (R Z4887 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u44 (R u10 Z2130 10) 44),Z5793,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2895,Z6877,Z2895,Z2895⟩⟩,⟨⟨Z618,Z3868,Z618,Z618⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5009,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2377 u102 102),Z6071,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z3112 57),Z7302,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u7 Z742 7),Z4410,(R u7 Z742 7),(R u7 Z742 7)⟩,⟨Z1509,Z5323,Z1509,Z1509⟩,⟨(R u121 Z2516 121),Z6449,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3265,Z7466,Z3265,Z3265⟩⟩,⟨⟨Z932,(R (R Z4788 u8 8) u72 72),Z932,Z932⟩,⟨Z1650,Z5538,Z1650,Z1650⟩,⟨Z2783,Z6709,Z2783,Z2783⟩,⟨Z3382,Z7710,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z323 u3 3) u5 5) 7) u8 8) u39 39),Z3694,(R (R (R u7 (R (R Z323 u3 3) u5 5) 7) u8 8) u39 39),(R (R (R u7 (R (R Z323 u3 3) u5 5) 7) u8 8) u39 39)⟩,⟨(R Z1143 u85 85),Z4907,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2227 44),Z5858,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2934 121),Z6935,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z669,(R (R Z3986 u8 8) u72 72),Z669,Z669⟩,⟨(R u27 Z1377 27),Z5035,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2409,Z6233,Z2409,Z2409⟩,⟨Z3169,Z7340,Z3169,Z3169⟩⟩,⟨⟨Z783,Z4710,Z783,Z783⟩,⟨Z1540,(R Z5378 u36 36),Z1540,Z1540⟩,⟨(R Z2589 u116 116),Z6489,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3285,Z7509,Z3285,Z3285⟩⟩,⟨⟨(R u52 Z999 52),(R (R Z4809 u8 8) u72 72),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5596,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2813,Z6768,Z2813,Z2813⟩,⟨Z3447,Z7809,Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3470,Z7817,(R u1 Z15 1)⟩,⟨(R u52 Z1008 52),(R (R Z4821 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u98 Z1857 98),Z5629,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2833,Z6777,Z2833,Z2833⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3727,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1148,Z4913,Z1148,Z1148⟩,⟨(R u44 Z2236 44),Z5871,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2940 121),Z6944,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z674,(R (R Z4006 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1382 91),Z5045,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2418,Z6246,Z2418,Z2418⟩,⟨Z3175,Z7348,Z3175,Z3175⟩⟩,⟨⟨Z796,(R (R Z4733 u8 8) u72 72),Z796,Z796⟩,⟨Z1547,Z5387,Z1547,Z1547⟩,⟨(R u35 Z2606 35),Z6502,(R u35 Z2606 35),(R u35 Z2606 35)⟩,⟨Z3292,Z7517,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1044 21),(R (R Z4845 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),Z5735,(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,⟨Z2858,Z6803,Z2858,Z2858⟩⟩,⟨⟨(R u10 Z485 10),Z3757,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4938,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u101 Z2307 101),Z5998,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2977 121),Z6981,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4106,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1422 91),Z5165,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2443,Z6294,Z2443,Z2443⟩,⟨Z3202,Z7395,Z3202,Z3202⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4751 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1586 91),(R Z5421 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 (R Z2670 u36 36) 52),Z6610,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,⟨Z3311,Z7564,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u36 36),Z3596,(R (R (R Z164 u3 3) u8 8) u36 36),(R (R (R Z164 u3 3) u8 8) u36 36)⟩,⟨(R u21 Z1100 21),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2086 u33 33),(R Z5775 u36 36),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨Z2875,Z6857,Z2875,Z2875⟩⟩,⟨⟨(R u44 Z583 44),Z3825,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1240,(R Z4969 u36 36),Z1240,Z1240⟩,⟨(R Z2355 u38 38),Z6041,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u52 (R u44 Z3069 44) 52),Z7028,(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨(R Z722 u74 74),Z4242,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1494 u85 85),(R Z5272 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2470,Z6354,Z2470,Z2470⟩,⟨Z3240,Z7432,Z3240,Z3240⟩⟩,⟨⟨Z908,(R (R Z4773 u8 8) u72 72),Z908,Z908⟩,⟨Z1629,Z5478,Z1629,Z1629⟩,⟨Z2754,Z6678,Z2754,Z2754⟩,⟨Z3352,Z7676,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3651,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1132,(R (R Z4892 u8 8) u72 72),Z1132,Z1132⟩,⟨Z2170,Z5820,Z2170,Z2170⟩,⟨(R Z2906 u116 116),Z6918,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z637,Z3880,Z637,Z637⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5018 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2383,Z6083,Z2383,Z2383⟩,⟨(R u121 Z3138 121),Z7309,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z757,Z4542,Z757,Z757⟩,⟨Z1525,Z5335,Z1525,Z1525⟩,⟨(R Z2537 u97 97),Z6464,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3271,Z7478,Z3271,Z3271⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4793 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1655,(R Z5548 u36 36),Z1655,Z1655⟩,⟨Z2792,Z6719,Z2792,Z2792⟩,⟨Z3390,Z7722,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,Z7840,(R u65 Z21 65)⟩,⟨Z1021,(R (R Z4826 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1895 101),Z5648,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2838,Z6782,Z2838,Z2838⟩⟩,⟨⟨(R Z455 u74 74),Z3741,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u7 Z1158 7),Z4919,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5955,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2944 121),Z6951,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 Z678 10),(R (R Z4022 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1387 91),Z5054,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2431,Z6264,Z2431,Z2431⟩,⟨Z3181,Z7371,Z3181,Z3181⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4737 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1551,Z5399,Z1551,Z1551⟩,⟨(R (R Z2644 u99 99) u116 116),Z6516,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3298,Z7540,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1053 21),(R (R Z4851 u8 8) u72 72),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u39 39),Z5748,(R (R (R Z2036 u8 8) u36 36) u39 39),(R (R (R Z2036 u8 8) u36 36) u39 39)⟩,⟨Z2862,Z6821,Z2862,Z2862⟩⟩,⟨⟨(R u91 Z546 91),Z3795,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1210,Z4947,Z1210,Z1210⟩,⟨(R u101 Z2316 101),Z6008,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2981 121),Z6989,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z701,Z4146,Z701,Z701⟩,⟨(R u91 Z1426 91),Z5174,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2448 44),Z6306,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3206,Z7400,Z3206,Z3206⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4756 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1596 91),Z5431,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2700,Z6619,Z2700,Z2700⟩,⟨Z3315,Z7637,Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z177,Z3604,Z177,Z177⟩,⟨(R u21 Z1104 21),(R (R Z4873 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u121 Z2102 121),(R Z5781 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2879,Z6862,Z2879,Z2879⟩⟩,⟨⟨Z608,Z3837,Z608,Z608⟩,⟨Z1249,(R Z4981 u36 36),Z1249,Z1249⟩,⟨Z2361,Z6046,Z2361,Z2361⟩,⟨(R Z3101 u108 108),Z7035,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z728,Z4278,Z728,Z728⟩,⟨(R Z1499 u85 85),Z5291,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2477,Z6372,Z2477,Z2477⟩,⟨Z3257,Z7439,Z3257,Z3257⟩⟩,⟨⟨Z916,(R (R Z4781 u8 8) u72 72),Z916,Z916⟩,⟨Z1641,Z5494,Z1641,Z1641⟩,⟨Z2768,Z6684,Z2768,Z2768⟩,⟨Z3359,Z7681,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3666,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1136,(R (R Z4899 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u35 Z2181 35),Z5840,(R u35 Z2181 35),(R u35 Z2181 35)⟩,⟨(R Z2910 u116 116),Z6926,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R Z643 u5 5),Z3886,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u10 Z1326 10),Z5025,(R u10 Z1326 10),(R u10 Z1326 10)⟩,⟨Z2389,Z6091,Z2389,Z2389⟩,⟨(R u121 Z3149 121),Z7317,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z774 u71 71),Z4606,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1529,Z5350,Z1529,Z1529⟩,⟨(R u52 Z2554 52),Z6476,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3275,Z7486,Z3275,Z3275⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4797 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u98 Z1752 98),Z5578,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2802 u102 102),Z6726,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3417,Z7730,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,Z7847,(R u65 Z26 65)⟩,⟨Z1032,(R (R Z4832 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1902 101),Z5689,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2847,Z6790,Z2847,Z2847⟩⟩,⟨⟨(R u10 Z472 10),Z3746,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u7 Z1167 7),Z4925,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨Z2276,Z5969,Z2276,Z2276⟩,⟨(R u57 Z2951 57),Z6957,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z682 10),(R (R Z4038 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1391 91),Z5094,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2435,Z6276,Z2435,Z2435⟩,⟨Z3193,Z7376,Z3193,Z3193⟩⟩,⟨⟨Z807,(R (R (R Z4741 u8 8) u36 36) u72 72),Z807,Z807⟩,⟨(R u27 Z1559 27),Z5404,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2651 52),Z6524,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3302,Z7545,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3570,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4856 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2045,(R Z5764 u36 36),Z2045,Z2045⟩,⟨(R u52 Z2866 52),Z6827,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R u91 Z557 91),Z3813,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1225 u8 8),Z4957,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2325,Z6020,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7011,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z711,Z4174,Z711,Z711⟩,⟨(R u91 Z1430 91),Z5188,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2452 44),Z6330,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3210,Z7408,Z3210,Z3210⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4760 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1614,Z5443,Z1614,Z1614⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6623,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3321,Z7642,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3616,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1108,(R (R Z4883 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u44 Z2118 44),(R Z5787 u36 36),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2889,Z6873,Z2889,Z2889⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3854,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1253 u72 72),Z4991,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2371,Z6058,Z2371,Z2371⟩,⟨(R u57 Z3106 57),Z7296,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u7 Z735 7),(R Z4330 u36 36),(R u7 Z735 7),(R u7 Z735 7)⟩,⟨Z1505,Z5320,Z1505,Z1505⟩,⟨(R Z2484 u108 108),Z6393,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3262,Z7462,Z3262,Z3262⟩⟩,⟨⟨Z925,(R (R Z4785 u8 8) u72 72),Z925,Z925⟩,⟨Z1647,Z5519,Z1647,Z1647⟩,⟨(R Z2778 u38 38),Z6704,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3376,Z7706,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z298 u102 102),Z3690,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1140,(R (R Z4903 u8 8) u72 72),Z1140,Z1140⟩,⟨(R (R Z2221 u99 99) u108 108),Z5853,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2931 121),Z6931,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z665,(R (R Z3974 u8 8) u72 72),Z665,Z665⟩,⟨(R Z1356 u74 74),Z5029,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2403 u39 39),Z6095,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3161,Z7335,Z3161,Z3161⟩⟩,⟨⟨Z778,Z4666,Z778,Z778⟩,⟨Z1536,Z5372,Z1536,Z1536⟩,⟨(R u98 Z2584 98),Z6484,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3281,Z7504,Z3281,Z3281⟩⟩,⟨⟨(R u91 Z982 91),(R (R Z4805 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5591,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2806,Z6764,Z2806,Z2806⟩,⟨Z3443,Z7805,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3521,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1039 u116 116),(R (R Z4838 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1987 101),(R Z5713 u36 36),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2854,Z6795,Z2854,Z2854⟩⟩,⟨⟨(R u10 Z481 10),Z3752,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1196 u85 85),Z4929,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2285 37),Z5974,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2973 121),Z6976,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z686,Z4054,Z686,Z686⟩,⟨(R u27 Z1399 27),Z5124,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2439,Z6286,Z2439,Z2439⟩,⟨Z3198,Z7387,Z3198,Z3198⟩⟩,⟨⟨Z819,(R (R Z4747 u8 8) u72 72),Z819,Z819⟩,⟨(R u27 Z1572 27),Z5412,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2658 52),Z6532,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3306,Z7556,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3578,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨(R u21 Z1096 21),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z2060 u72 72) u102 102),(R Z5771 u36 36),(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨(R u52 Z2871 52),Z6834,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u44 Z574 44),Z3818,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1232,Z4963,Z1232,Z1232⟩,⟨(R Z2350 u38 38),Z6026,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7022,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4210,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u21 Z1467 21),Z5192,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2463,Z6341,Z2463,Z2463⟩,⟨Z3233,Z7426,Z3233,Z3233⟩⟩,⟨⟨Z904,(R (R Z4767 u8 8) u72 72),Z904,Z904⟩,⟨Z1622,(R Z5467 u36 36),Z1622,Z1622⟩,⟨(R u101 Z2738 101),Z6654,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3327,Z7665,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3644,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1112,(R (R Z4888 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u44 (R u10 Z2133 10) 44),Z5798,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨Z2899,Z6881,Z2899,Z2899⟩⟩,⟨⟨Z621,Z3873,Z621,Z621⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5010,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2379 u102 102),Z6072,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 Z3118 57),Z7304,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z747,Z4486,Z747,Z747⟩,⟨Z1510,Z5324,Z1510,Z1510⟩,⟨(R u121 Z2519 121),Z6450,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3266,Z7467,Z3266,Z3266⟩⟩,⟨⟨Z933,(R (R (R Z4789 u8 8) u36 36) u72 72),Z933,Z933⟩,⟨Z1651,Z5540,Z1651,Z1651⟩,⟨Z2784,Z6710,Z2784,Z2784⟩,⟨Z3384,Z7711,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39),Z3696,(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39)⟩,⟨(R Z1144 u85 85),Z4908,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2229 44),Z5861,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2936 121),Z6938,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z670,(R (R Z3990 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1378 91),Z5036,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2411,Z6234,Z2411,Z2411⟩,⟨Z3170,Z7341,Z3170,Z3170⟩⟩,⟨⟨Z784,Z4714,Z784,Z784⟩,⟨Z1541,(R Z5379 u36 36),Z1541,Z1541⟩,⟨Z2594,Z6490,Z2594,Z2594⟩,⟨Z3288,Z7510,Z3288,Z3288⟩⟩,⟨⟨Z1001,(R (R Z4811 u8 8) u72 72),Z1001,Z1001⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39),Z5601,(R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39),(R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39)⟩,⟨Z2824,Z6771,Z2824,Z2824⟩,⟨Z3449,Z7810,Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3471,Z7834,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u52 Z1009 52),(R (R Z4822 u8 8) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),Z5630,(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨Z2834,Z6778,Z2834,Z2834⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3729,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u21 (R u7 Z1151 7) 21),Z4914,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u44 Z2239 44),Z5946,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2941 121),Z6945,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z675,(R (R (R Z4010 u8 8) u36 36) u72 72),Z675,Z675⟩,⟨(R u91 Z1383 91),Z5048,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2427,Z6248,Z2427,Z2427⟩,⟨Z3176,Z7350,Z3176,Z3176⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4734 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1548,Z5390,Z1548,Z1548⟩,⟨Z2633,Z6503,Z2633,Z2633⟩,⟨Z3293,Z7519,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3546,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u21 Z1046 21),(R (R Z4846 u8 8) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z5736,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨Z2859,Z6804,Z2859,Z2859⟩⟩,⟨⟨(R u27 Z531 27),Z3763,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1201,Z4941,Z1201,Z1201⟩,⟨(R u101 Z2310 101),Z5999,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2978 121),Z6984,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z691,Z4110,Z691,Z691⟩,⟨(R u91 Z1423 91),Z5166,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2444,Z6296,Z2444,Z2444⟩,⟨Z3203,Z7396,Z3203,Z3203⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4752 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1590 91),Z5426,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 (R Z2671 u36 36) 52),Z6611,(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩,⟨Z3312,Z7565,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z3598,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨(R u21 Z1101 21),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u121 Z2093 121),(R Z5776 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u52 Z2876 52),Z6858,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u44 Z584 44),Z3827,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1242,Z4976,Z1242,Z1242⟩,⟨Z2356,Z6042,Z2356,Z2356⟩,⟨(R u52 (R u44 Z3072 44) 52),Z7029,(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩,⟨⟨(R Z723 u74 74),Z4246,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1495 u85 85),(R Z5274 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2471,Z6358,Z2471,Z2471⟩,⟨Z3245,Z7433,Z3245,Z3245⟩⟩,⟨⟨Z909,(R (R (R Z4774 u8 8) u36 36) u72 72),Z909,Z909⟩,⟨Z1631,Z5484,Z1631,Z1631⟩,⟨Z2755,Z6680,Z2755,Z2755⟩,⟨Z3353,Z7677,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3661,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1133,(R (R Z4894 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u44 (R u35 Z2172 35) 44),Z5833,(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,⟨(R Z2907 u116 116),Z6920,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R Z639 u5 5),Z3881,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1307,(R Z5019 u36 36),Z1307,Z1307⟩,⟨Z2385,Z6084,Z2385,Z2385⟩,⟨(R u121 Z3142 121),Z7312,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z760,Z4546,Z760,Z760⟩,⟨Z1526,Z5337,Z1526,Z1526⟩,⟨Z2541,Z6470,Z2541,Z2541⟩,⟨Z3272,Z7480,Z3272,Z3272⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z4794 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1656,Z5572,Z1656,Z1656⟩,⟨Z2794,Z6720,Z2794,Z2794⟩,⟨Z3412,Z7724,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,Z7841,(R u65 Z22 65)⟩,⟨Z1026,(R (R Z4827 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u101 Z1896 101),Z5650,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2840,Z6785,Z2840,Z2840⟩⟩,⟨⟨(R u10 Z460 10),Z3742,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u21 (R u7 Z1160 7) 21),Z4922,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z5956,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u121 Z2945 121),Z6953,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z679,(R (R Z4026 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1388 91),Z5055,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2432,Z6270,Z2432,Z2432⟩,⟨Z3187,Z7372,Z3187,Z3187⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4738 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1552,Z5400,Z1552,Z1552⟩,⟨(R (R Z2645 u99 99) u116 116),Z6521,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3299,Z7541,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3551,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1055 21),(R (R Z4852 u8 8) u72 72),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z5750,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2863,Z6823,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z548 91),Z3799,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1219,Z4949,Z1219,Z1219⟩,⟨(R u101 Z2317 101),Z6012,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2982 121),Z6990,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z705,(R Z4150 u36 36),Z705,Z705⟩,⟨(R u91 Z1427 91),Z5175,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2449,Z6318,Z2449,Z2449⟩,⟨Z3207,Z7403,Z3207,Z3207⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4757 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1597 91),Z5432,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2703 37),Z6620,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3316,Z7638,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z182,Z3613,Z182,Z182⟩,⟨(R u21 Z1105 21),(R (R Z4874 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2106 121),(R Z5783 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2883,Z6869,Z2883,Z2883⟩⟩,⟨⟨(R Z612 u74 74),Z3840,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1250 u72 72),Z4982,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2362,Z6048,Z2362,Z2362⟩,⟨(R (R Z3102 u108 108) u116 116),Z7036,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z729 7),Z4286,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨Z1500,Z5295,Z1500,Z1500⟩,⟨Z2481,Z6380,Z2481,Z2481⟩,⟨Z3258,Z7441,Z3258,Z3258⟩⟩,⟨⟨Z920,(R (R Z4782 u8 8) u72 72),Z920,Z920⟩,⟨Z1642,Z5495,Z1642,Z1642⟩,⟨(R Z2774 u38 38),Z6686,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3372,Z7685,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),Z3668,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1137,(R (R Z4900 u8 8) u72 72),Z1137,Z1137⟩,⟨(R (R Z2217 u99 99) u108 108),Z5847,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R Z2911 u116 116),Z6927,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R Z644 u5 5),Z3887,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1329,Z5026,Z1329,Z1329⟩,⟨Z2392,Z6092,Z2392,Z2392⟩,⟨(R u121 Z3150 121),Z7318,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z775 u71 71),Z4622,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1530,(R Z5353 u36 36),Z1530,Z1530⟩,⟨(R u52 Z2556 52),Z6481,(R u52 Z2556 52),(R u52 Z2556 52)⟩,⟨Z3277,Z7487,Z3277,Z3277⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4799 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z1753 98),Z5580,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2803 u102 102),Z6728,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3418,Z7731,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,Z7848,(R u65 Z28 65)⟩,⟨Z1036,(R (R Z4834 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u101 Z1903 101),Z5691,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2849,Z6791,Z2849,Z2849⟩⟩,⟨⟨(R u10 Z475 10),Z3747,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1181,Z4926,Z1181,Z1181⟩,⟨(R u37 Z2278 37),Z5970,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2952 57),Z6958,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u10 Z683 10),(R (R Z4042 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1392 91),Z5111,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2436 44),Z6282,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3194,Z7383,Z3194,Z3194⟩⟩,⟨⟨Z809,(R (R Z4742 u8 8) u72 72),Z809,Z809⟩,⟨(R u27 Z1560 27),Z5405,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2652 52),Z6525,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3303,Z7552,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3572,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4857 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2054,(R Z5765 u36 36),Z2054,Z2054⟩,⟨Z2868,Z6828,Z2868,Z2868⟩⟩,⟨⟨(R u91 Z558 91),Z3814,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1227 u8 8),Z4959,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2329,Z6021,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7013,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z712,Z4178,Z712,Z712⟩,⟨Z1446,Z5189,Z1446,Z1446⟩,⟨(R u44 Z2453 44),Z6332,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3211,Z7409,Z3211,Z3211⟩⟩,⟨⟨Z883,(R (R Z4761 u8 8) u72 72),Z883,Z883⟩,⟨Z1618,Z5452,Z1618,Z1618⟩,⟨(R u101 Z2729 101),Z6624,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3323,Z7661,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3619,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1109,(R (R Z4885 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u10 Z2124 10),Z5789,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨Z2893,Z6875,Z2893,Z2893⟩⟩,⟨⟨(R Z616 u108 108),Z3861,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4999,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2374,Z6069,Z2374,Z2374⟩,⟨(R u57 Z3110 57),Z7299,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u7 Z738 7),Z4354,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨Z1506,Z5321,Z1506,Z1506⟩,⟨(R Z2486 u108 108),Z6394,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3263,Z7463,Z3263,Z3263⟩⟩,⟨⟨Z930,(R (R Z4786 u8 8) u72 72),Z930,Z930⟩,⟨Z1648,Z5530,Z1648,Z1648⟩,⟨(R Z2779 u38 38),Z6706,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3378,Z7707,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z321 u3 3) u5 5) 7) u8 8),Z3691,(R (R u7 (R (R Z321 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z321 u3 3) u5 5) 7) u8 8)⟩,⟨Z1141,Z4904,Z1141,Z1141⟩,⟨(R u44 Z2224 44),Z5854,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2932 121),Z6932,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z666,(R (R Z3978 u8 8) u72 72),Z666,Z666⟩,⟨(R Z1357 u74 74),Z5033,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2404 u39 39),Z6096,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3166,Z7337,Z3166,Z3166⟩⟩,⟨⟨Z780,Z4670,Z780,Z780⟩,⟨Z1537,(R Z5376 u36 36),Z1537,Z1537⟩,⟨(R u98 Z2586 98),Z6485,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3282,Z7506,Z3282,Z3282⟩⟩,⟨⟨Z985,(R (R Z4806 u8 8) u72 72),Z985,Z985⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5594,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2807,Z6765,Z2807,Z2807⟩,⟨Z3445,Z7806,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3522,Z35,Z35⟩,⟨(R Z1040 u116 116),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1998 101),(R Z5714 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2855,Z6798,Z2855,Z2855⟩⟩,⟨⟨(R u10 Z482 10),Z3753,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R (R Z1197 u71 71) u85 85),Z4930,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u37 Z2291 37),Z5982,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2974 121),Z6977,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z687,Z4078,Z687,Z687⟩,⟨(R u27 Z1400 27),(R Z5149 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2440 44),Z6288,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3199,Z7389,Z3199,Z3199⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4748 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1580 91),Z5415,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2660 52),Z6606,(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3307,Z7558,Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z141,Z3579,Z141,Z141⟩,⟨(R u21 Z1097 21),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R Z2061 u72 72) u102 102),(R Z5772 u36 36),(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨(R u52 Z2872 52),Z6836,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u10 Z576 10),Z3820,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1234,Z4964,Z1234,Z1234⟩,⟨(R Z2351 u38 38),Z6037,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7024,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4214 u36 36),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1470,Z5235,Z1470,Z1470⟩,⟨Z2464,Z6342,Z2464,Z2464⟩,⟨Z3234,Z7428,Z3234,Z3234⟩⟩,⟨⟨Z905,(R (R Z4769 u8 8) u72 72),Z905,Z905⟩,⟨Z1625,(R Z5469 u36 36),Z1625,Z1625⟩,⟨(R u101 Z2740 101),Z6662,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3339,Z7666,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3645,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1113,(R (R Z4889 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u98 Z2148 98),Z5799,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2900,Z6882,Z2900,Z2900⟩⟩,⟨⟨Z628,Z3874,Z628,Z628⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5013 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2380 u102 102),Z6078,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3132 121),Z7305,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z751,Z4502,Z751,Z751⟩,⟨Z1513,Z5326,Z1513,Z1513⟩,⟨(R u121 Z2523 121),Z6451,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3268,Z7474,Z3268,Z3268⟩⟩,⟨⟨Z934,(R (R Z4790 u8 8) u72 72),Z934,Z934⟩,⟨Z1652,(R Z5543 u36 36),Z1652,Z1652⟩,⟨Z2786,Z6715,Z2786,Z2786⟩,⟨Z3385,Z7718,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z326 u3 3) u5 5) 7) u39 39),Z3706,(R (R u7 (R (R Z326 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z326 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z1145 u85 85),Z4910,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2230 44),Z5863,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2937 121),Z6940,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z671,(R (R Z3994 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1379 91),Z5038,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2414,Z6235,Z2414,Z2414⟩,⟨Z3172,Z7342,Z3172,Z3172⟩⟩,⟨⟨Z787,Z4722,Z787,Z787⟩,⟨Z1542,(R Z5380 u36 36),Z1542,Z1542⟩,⟨(R u52 (R u35 Z2597 35) 52),Z6491,(R u52 (R u35 Z2597 35) 52),(R u52 (R u35 Z2597 35) 52)⟩,⟨Z3289,Z7511,Z3289,Z3289⟩⟩,⟨⟨(R u52 Z1002 52),(R (R Z4815 u8 8) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R (R u35 (R (R Z1787 u3 3) u33 33) 35) u36 36) u39 39),Z5604,(R (R (R u35 (R (R Z1787 u3 3) u33 33) 35) u36 36) u39 39),(R (R (R u35 (R (R Z1787 u3 3) u33 33) 35) u36 36) u39 39)⟩,⟨(R Z2827 u39 39),Z6773,(R Z2827 u39 39),(R Z2827 u39 39)⟩,⟨Z3463,Z7811,Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40893 ok40893)
