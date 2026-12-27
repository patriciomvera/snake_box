import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s29986 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211631) (lf 57349) (lf 57349)) (node (lf 3154452519) (lf 864785697729937448) (lf 3154452519) (lf 3154452519)) (node (lf 876611) (lf 81372987424776) (lf 876611) (lf 876611)) (node (lf 2007251) (lf 9445795924111591833670) (lf 2007251) (lf 2007251))) (node (node (lf 900812293645844612) (lf 105564660129856) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11216124835161333678120) (lf 1035951071141085280) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14967070931) (lf 7674638245168773726220) (lf 14967070931) (lf 14967070931)) (lf 68726792364093)) (node (node (lf 14429659287) (lf 11544100904) (lf 14429659287) (lf 14429659287)) (node (lf 8120639513) (lf 12013600776) (lf 8120639513) (lf 8120639513)) (node (lf 141302345474257) (lf 140747018862606) (lf 141302345474257) (lf 141302345474257)) (lf 9482770506747171700928)) (node (node (lf 103914386137229) (lf 139653412798566) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325167) (lf 990890336124108848) (lf 17114325167) (lf 17114325167)) (node (lf 1941613) (lf 120957017227296) (lf 1941613) (lf 1941613)) (lf 3440943))) (node (node (node (lf 729663413244969092) (lf 3359103) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 466985) (lf 7084387486198430908456) (lf 466985) (lf 466985)) (node (lf 7449731087) (lf 8191147077034557440008) (lf 7449731087) (lf 7449731087)) (node (lf 8121131061) (lf 129757271130206) (lf 8121131061) (lf 8121131061))) (node (node (lf 1171471) (lf 1008911878976176192) (lf 1171471) (lf 1171471)) (node (lf 1080969475564880044) (lf 8486529190285791756334) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 139103053766869) (lf 936825695689637900) (lf 139103053766869) (lf 139103053766869)) (lf 9445872513899808129212)) (node (node (lf 88520954929289) (lf 12081004596) (lf 88520954929289) (lf 88520954929289)) (node (lf 1126004373065261234) (lf 999897532962947084) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1053968771944571042) (lf 9445453623052120358932) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3211529)) (node (node (lf 88521357582479) (lf 1080958478770372632) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557105825) (lf 1062958375723958342) (lf 106115557105825) (lf 106115557105825)) (node (lf 139104127590573) (lf 8707755012281399296048) (lf 139104127590573) (lf 139104127590573)) (lf 3326269))) (node (node (node (lf 1543577607) (lf 12886040640) (lf 1543577607) (lf 1543577607)) (node (lf 103915728511117) (lf 9371972902526925963304) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430150867) (lf 936823496666382344) (lf 14430150867) (lf 14430150867)) (lf 974951)) (node (node (lf 679955) (lf 85772107743256) (lf 679955) (lf 679955)) (node (lf 93091568025198314593337364) (lf 9298239982621621616704) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 69825364451415) (lf 666610817558544398) (lf 69825364451415) (lf 69825364451415)) (lf 70927023841377)) (node (node (lf 6107389971) (lf 136351119769646) (lf 6107389971) (lf 6107389971)) (node (lf 103916399665325) (lf 1062947927880466446) (lf 103916399665325) (lf 103916399665325)) (node (lf 7584145509) (lf 114359142055956) (lf 7584145509) (lf 7584145509)) (lf 3326223)) (node (node (lf 53330676293663) (lf 810742501396086812) (lf 53330676293663) (lf 53330676293663)) (node (lf 15369576581) (lf 1153042462899437660) (lf 15369576581) (lf 15369576581)) (node (lf 7584211053) (lf 7674737350748855124028) (lf 7584211053) (lf 7584211053)) (lf 3293515))) (node (node (node (lf 1122313) (lf 837755301926486044) (lf 1122313) (lf 1122313)) (node (lf 7449468943) (lf 837768498280611892) (lf 7449468943) (lf 7449468943)) (node (lf 1098999269653364884) (lf 78074720927756) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17114833147)) (node (node (lf 99516339658901) (lf 105563585773596) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466535) (lf 9150666049822886068324) (lf 1466535) (lf 1466535)) (node (lf 53332690051153) (lf 8117414147233648443406) (lf 53332690051153) (lf 53332690051153)) (lf 70926084087873)) (node (node (lf 18143888187405) (lf 117661166649416) (lf 18143888187405) (lf 18143888187405)) (node (lf 9298023808193998979228) (lf 1112497970349654048) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8121098313) (lf 8117360113933724549152) (lf 8121098313) (lf 8121098313)) (lf 3211553)) (node (node (lf 123708011454621) (lf 9297996768450533867548) (lf 123708011454621) (lf 123708011454621)) (node (lf 126457260597382) (lf 8117197971152999383048) (lf 126457260597382) (lf 126457260597382)) (node (lf 8657969233) (lf 8707800060372300988486) (lf 8657969233) (lf 8657969233)) (lf 3162463)))) (node (node (node (node (lf 548871) (lf 3342703) (lf 548871) (lf 548871)) (node (lf 15503532199) (lf 1035922483570327592) (lf 15503532199) (lf 15503532199)) (node (lf 1794187) (lf 6493974564656153624584) (lf 1794187) (lf 1794187)) (node (lf 2023635) (lf 129756331606096) (lf 2023635) (lf 2023635))) (node (node (lf 1155211) (lf 131952939196528) (lf 1155211) (lf 1155211)) (node (lf 97318524526761) (lf 1117019162968784998) (lf 97318524526761) (lf 97318524526761)) (node (lf 68725987057749) (lf 792710507613519884) (lf 68725987057749) (lf 68725987057749)) (lf 139105067180253)) (node (node (lf 14429708439) (lf 105564391079976) (lf 14429708439) (lf 14429708439)) (node (lf 16711622837) (lf 1062947927477813256) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214564942032) (lf 8707863079980758712334) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9482761497348356702400)) (node (node (lf 846764701413179532) (lf 138555109113976) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 70922862567473) (lf 135801498091568) (lf 70922862567473) (lf 70922862567473)) (node (lf 1639378441600868458) (lf 140748226822176) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3309873))) (node (node (node (lf 73733) (lf 85771235647516) (lf 73733) (lf 73733)) (node (lf 101716705222793) (lf 9150449844055423057960) (lf 101716705222793) (lf 101716705222793)) (node (lf 1513262256791076936) (lf 103363220307976) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980582645) (lf 140753327095916) (lf 16980582645) (lf 16980582645))) (node (node (lf 1216014783430647814) (lf 1144019867797536832) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 483379) (lf 9298194936729743179822) (lf 483379) (lf 483379)) (node (lf 123709890928797) (lf 9396142092) (lf 123709890928797) (lf 123709890928797)) (lf 70927023726687)) (node (node (lf 101715631349897) (lf 15436447846) (lf 101715631349897) (lf 101715631349897)) (node (lf 1548349) (lf 806232303759261710) (lf 1548349) (lf 1548349)) (node (lf 16443613413) (lf 8191147083631627206676) (lf 16443613413) (lf 16443613413)) (lf 3326217)) (node (node (lf 122608365609119) (lf 8486529178191163850776) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197695665) (lf 13960110160) (lf 141300197695665) (lf 141300197695665)) (node (lf 1135037413930598572) (lf 8191291214212866113584) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3440961))) (node (node (node (lf 4764852231) (lf 15436177510) (lf 4764852231) (lf 4764852231)) (node (lf 103365905588364) (lf 9150666016837537234984) (lf 103365905588364) (lf 103365905588364)) (node (lf 14430134419) (lf 9127706632) (lf 14430134419) (lf 14430134419)) (lf 2023655)) (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (node (lf 1098981675520925874) (lf 8486529204579442917448) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 123710025195679) (lf 7305631307199385174030) (lf 123710025195679) (lf 123710025195679)) (lf 70927023808577)) (node (node (lf 1270064576834273298) (lf 105565196386356) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 106115557138605) (lf 806241100255068180) (lf 106115557138605) (lf 106115557138605)) (node (lf 8121098343) (lf 122055723565076) (lf 8121098343) (lf 8121098343)) (lf 3277077)) (node (node (lf 10625612834976808796184) (lf 6862999529118679597084) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 15302459524) (lf 135805524623468) (lf 15302459524) (lf 15302459524)) (node (lf 8657969263) (lf 8707755018878469062716) (lf 8657969263) (lf 8657969263)) (lf 3244369))) (node (node (node (lf 9740205143286557491204) (lf 1008892087766876188) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 855780697969049742) (lf 1135006073687605300) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609976533143) (lf 7305577262904345001996) (lf 122609976533143) (lf 122609976533143)) (lf 17114816747)) (node (node (lf 6641530511650192507012) (lf 136349911810076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023615) (lf 9372063014101892137072) (lf 2023615) (lf 2023615)) (node (lf 53332689952801) (lf 8117459183229922230286) (lf 53332689952801) (lf 53332689952801)) (lf 141304358969569)) (node (node (lf 51129505521677) (lf 138551887888456) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362592287) (lf 990890335050367008) (lf 4362592287) (lf 4362592287)) (node (lf 13282160192310947151912) (lf 7305757417884556427296) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3178789)) (node (node (lf 1008911880453079196) (lf 9150485866255372320796) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5436416071) (lf 5903597689503081414664) (lf 5436416071) (lf 5436416071)) (node (lf 141303419347153) (lf 122059079008326) (lf 141303419347153) (lf 141303419347153)) (lf 3342687)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 1144008874627416104) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 87970057289736) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 990906274613526608) (lf 2056371) (lf 2056371))) (node (node (lf 17985282052) (lf 837765197531136046) (lf 17985282052) (lf 17985282052)) (node (lf 132503030849705) (lf 1135043457082949752) (lf 132503030849705) (lf 132503030849705)) (node (lf 12839492374438441861204) (lf 7674737324360576057356) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224653533)) (node (node (lf 13745439023113) (lf 123156577386536) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416524441) (lf 806241099718197260) (lf 12416524441) (lf 12416524441)) (node (lf 1153045214430625952) (lf 6936696429023057936404) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3252619)) (node (node (lf 990895282651824268) (lf 8855139800492854706200) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 96718788228421268288241696) (lf 990895284127760444) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104396091627) (lf 999887085589217312) (lf 139104396091627) (lf 139104396091627)) (lf 3522869))) (node (node (node (lf 9463472261) (lf 10603749406) (lf 9463472261) (lf 9463472261)) (node (lf 101166412513416) (lf 8486403086197690269736) (lf 101166412513416) (lf 101166412513416)) (node (lf 132506252353737) (lf 7674737322161552801800) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980549861) (lf 1062970465721352284) (lf 16980549861) (lf 16980549861))) (node (node (lf 783713206178758790) (lf 1117015862219309152) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466531) (lf 8486403092794760036404) (lf 1466531) (lf 1466531)) (node (lf 1008927827197329564) (lf 999876090472939532) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1153061709118619870)) (node (node (lf 828746454143238280) (lf 17047060606) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33539064504349) (lf 1112492471583473678) (lf 33539064504349) (lf 33539064504349)) (node (lf 61029808365639) (lf 103364025614356) (lf 61029808365639) (lf 61029808365639)) (lf 3260685)) (node (node (lf 999887088878010510) (lf 9150666008041444212760) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 9445602264933595545776) (lf 114361222676560) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69826572574823) (lf 129754184122416) (lf 69826572574823) (lf 69826572574823)) (lf 3227975))) (node (node (node (lf 11208302727) (lf 17046790270) (lf 11208302727) (lf 11208302727)) (node (lf 129754989961356) (lf 9372062974519473537064) (lf 129754989961356) (lf 129754989961356)) (node (lf 1531287650685304852) (lf 990866692194926600) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 140754200477940)) (node (node (lf 83418980732527781374738436) (lf 126454038577176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 466967) (lf 9150620998433449492552) (lf 466967) (lf 466967)) (node (lf 140202699612319) (lf 720654013087088654) (lf 140202699612319) (lf 140202699612319)) (lf 70926889590897)) (node (node (lf 4093911069) (lf 131953878499386) (lf 4093911069) (lf 4093911069)) (node (lf 103915996946589) (lf 12013699092) (lf 103915996946589) (lf 103915996946589)) (node (lf 8121016361) (lf 8707854076080038838292) (lf 8121016361) (lf 8121016361)) (lf 3490073)) (node (node (lf 88521357631641) (lf 8412526031313100505116) (lf 88521357631641) (lf 88521357631641)) (node (lf 56630687899719) (lf 140749501890670) (lf 56630687899719) (lf 56630687899719)) (node (lf 70926084202545) (lf 122058407919676) (lf 70926084202545) (lf 70926084202545)) (lf 3490133))) (node (node (node (lf 9740205152083657170948) (lf 94568604327966) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 855780697969049742) (lf 1135009372222488634) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1108007568553853078) (lf 6493974566855176880140) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16846119099)) (node (node (lf 7822230220957683957892) (lf 98966650126366) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361316282518) (lf 806222407751811080) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010313249) (lf 9445624756539425865742) (lf 70925010313249) (lf 70925010313249)) (lf 141304224686305)) (node (node (lf 51131384569877) (lf 131956428636256) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953575611) (lf 135800424349728) (lf 12953575611) (lf 12953575611)) (node (lf 7449976939) (lf 7674737335355692335136) (lf 7449976939) (lf 7449976939)) (lf 3309861)) (node (node (lf 124256760676515) (lf 9298185919634883772444) (lf 124256760676515) (lf 124256760676515)) (node (lf 14027399367) (lf 8117206978352254140424) (lf 14027399367) (lf 14027399367)) (node (lf 140753663525072) (lf 8191345269503022563398) (lf 140753663525072) (lf 140753663525072)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 335911) (lf 9150368779262130241576) (lf 335911) (lf 335911)) (node (lf 7449731143) (lf 9445453616455050592264) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 122060555403356) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 774704907278172292) (lf 1008908580441292858) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132504104607917) (lf 9150449847353957941294) (lf 132504104607917) (lf 132504104607917)) (node (lf 12839492374438441811996) (lf 8707754992490189996044) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 139104127525053)) (node (node (lf 10330428896601853558792) (lf 136350717116456) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499771) (lf 12013633548) (lf 499771) (lf 499771)) (node (lf 15369789603) (lf 8117288049742616723476) (lf 15369789603) (lf 15369789603)) (lf 3326211)) (node (node (lf 4228128799) (lf 8412471985918548705304) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744801) (lf 1112503470458011718) (lf 141300197744801) (lf 141300197744801)) (node (lf 139104127639725) (lf 7674737344151785357360) (lf 139104127639725) (lf 139104127639725)) (lf 3522871))) (node (node (node (lf 1155205) (lf 1409091) (lf 1155205) (lf 1155205)) (node (lf 19998916654) (lf 9298167911833444024360) (lf 19998916654) (lf 19998916654)) (node (lf 16107962577) (lf 8707754990291166740488) (lf 16107962577) (lf 16107962577)) (node (lf 16443547829) (lf 1153043558988365918) (lf 16443547829) (lf 16443547829))) (node (node (lf 783713206178758790) (lf 1135039056821846128) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825639445) (lf 8855446067257749012544) (lf 3825639445) (lf 3825639445)) (node (lf 1826911) (lf 7305577264003856629774) (lf 1826911) (lf 1826911)) (lf 1148555360443547838)) (node (node (lf 3959660563) (lf 123156980039726) (lf 3959660563) (lf 3959660563)) (node (lf 11658630518499585720348) (lf 12013649934) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 135255434215590) (lf 108861583835156) (lf 135255434215590) (lf 135255434215590)) (lf 3211535)) (node (node (lf 1318945) (lf 8412471988117571960860) (lf 1318945) (lf 1318945)) (node (lf 581699) (lf 15839158380) (lf 581699) (lf 581699)) (node (lf 110621361578709332567834702) (lf 8707854091473201627184) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3162443))) (node (node (node (lf 13355835527) (lf 711654512359882780) (lf 13355835527) (lf 13355835527)) (node (lf 4228259887) (lf 1035923583350390830) (lf 4228259887) (lf 4228259887)) (node (lf 16443482325) (lf 1062924286232985608) (lf 16443482325) (lf 16443482325)) (lf 140754200477880)) (node (node (lf 99516339626131) (lf 92369446043676) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515687) (lf 9372026976508780085344) (lf 1515687) (lf 1515687)) (node (lf 1144037465621479582) (lf 8191147080333092323342) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 70926889394241)) (node (node (lf 6241361941) (lf 131954281152576) (lf 6241361941) (lf 6241361941)) (node (lf 9298023808194401697964) (lf 1062947928283119636) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7584129065) (lf 1153002877058138132) (lf 7584129065) (lf 7584129065)) (lf 3277083)) (node (node (lf 123705863954585) (lf 7084387479601361141788) (lf 123705863954585) (lf 123705863954585)) (node (lf 127008023060679) (lf 6493884492663606050824) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194609) (lf 990895279497248828) (lf 7584194609) (lf 7584194609)) (lf 3195229))) (node (node (node (lf 110512261111941) (lf 1134993976845107230) (lf 110512261111941) (lf 110512261111941)) (node (lf 62125695688745) (lf 1035937877001551944) (lf 62125695688745) (lf 62125695688745)) (node (lf 778331) (lf 8117288045344570212364) (lf 778331) (lf 778331)) (lf 70926889492573)) (node (node (lf 5838675991) (lf 126454441230366) (lf 5838675991) (lf 5838675991)) (node (lf 8120639541) (lf 1112485874110955528) (lf 8120639541) (lf 8120639541)) (node (lf 123710025212065) (lf 120955809267726) (lf 123710025212065) (lf 123710025212065)) (lf 141303956250817)) (node (node (lf 121506840682645) (lf 138553766936676) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819325103) (lf 1112497971423395888) (lf 12819325103) (lf 12819325103)) (node (lf 1007723) (lf 891800694532128800) (lf 1007723) (lf 1007723)) (lf 3244331)) (node (node (lf 160535408869380) (lf 9150666010240467468316) (lf 160535408869380) (lf 160535408869380)) (node (lf 114362699792520) (lf 5903624711100845686792) (lf 114362699792520) (lf 114362699792520)) (node (lf 111830139851395718072385586) (lf 8707863110767084290118) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3260781))))) (node (node (node (node (node (lf 155653) (lf 3260783) (lf 155653) (lf 155653)) (node (lf 11342766243) (lf 900814494748966952) (lf 11342766243) (lf 11342766243)) (node (lf 876635) (lf 8117233999950018412552) (lf 876635) (lf 876635)) (node (lf 2007219) (lf 1153030364848832582) (lf 2007219) (lf 2007219))) (node (node (lf 7379454317793297612932) (lf 116559776407636) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1369155862660497448) (lf 1035953270164340836) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 16846151899) (lf 96766418878476) (lf 16846151899) (lf 16846151899)) (lf 114852675792889672658288700)) (node (node (lf 10671546515) (lf 95668786282536) (lf 10671546515) (lf 10671546515)) (node (lf 12953526453) (lf 16577003528) (lf 12953526453) (lf 12953526453)) (node (lf 123709890896033) (lf 8707854072781503954958) (lf 123709890896033) (lf 123709890896033)) (lf 9482770506747171569856)) (node (node (lf 121506572181645) (lf 136355548954736) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325151) (lf 1062947930162167856) (lf 17114325151) (lf 17114325151)) (node (lf 68727060930667) (lf 122056528871456) (lf 68727060930667) (lf 68727060930667)) (lf 3178801))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 335881) (lf 8265006128515753967656) (lf 335881) (lf 335881)) (node (lf 1712209) (lf 8707655911099364409352) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 14899069022) (lf 8389566517) (lf 8389566517))) (node (node (lf 25840603750407) (lf 1080969473014235200) (lf 25840603750407) (lf 25840603750407)) (node (lf 1080969475564880040) (lf 9150611976940543574062) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 121510733455517) (lf 120955675049996) (lf 121510733455517) (lf 121510733455517)) (lf 9335178535360133824700)) (node (node (lf 88520954912905) (lf 12483657786) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004373065261234) (lf 98415686828044) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1876069) (lf 7674638249566820237332) (lf 1876069) (lf 1876069)) (lf 3227913)) (node (node (lf 122606352326807) (lf 8855247886883911794712) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197728433) (lf 108863664537670) (lf 141300197728433) (lf 141300197728433)) (node (lf 1135039063399416036) (lf 891809490625151024) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3350935))) (node (node (node (lf 4764803079) (lf 13422911560) (lf 4764803079) (lf 4764803079)) (node (lf 130304812916909) (lf 8855473075661373751336) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698586323) (lf 120955406614536) (lf 14698586323) (lf 14698586323)) (lf 974935)) (node (node (lf 10134659219) (lf 86871619387416) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 9372026958916594040896) (lf 103916265447573) (lf 103916265447573)) (node (lf 105785658228184424664186958) (lf 9445399576558056931342) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023841345)) (node (node (lf 1270046982769180690) (lf 138550143057966) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 139100906021045) (lf 98415821045774) (lf 139100906021045) (lf 139100906021045)) (node (lf 8121016421) (lf 8707800032884510294036) (lf 8121016421) (lf 8121016421)) (lf 3178773)) (node (node (lf 35736342732825) (lf 837764099160358940) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369674885) (lf 1153057309057876060) (lf 15369674885) (lf 15369674885)) (node (lf 70926084202605) (lf 108864268189756) (lf 70926084202605) (lf 70926084202605)) (lf 3342667))) (node (node (node (lf 22541666164743) (lf 864776899690758172) (lf 22541666164743) (lf 22541666164743)) (node (lf 91277957943850287122137102) (lf 864790096044884020) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 5903624713299868942348) (lf 1761367) (lf 1761367)) (lf 16980599019)) (node (node (lf 117108525703317) (lf 116558702215196) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466519) (lf 9150666050922397696102) (lf 1466519) (lf 1466519)) (node (lf 70925010329693) (lf 846754802653691918) (lf 70925010329693) (lf 70925010329693)) (lf 116061638510497148122693696)) (node (node (lf 33537319477269) (lf 126457259802696) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564735) (lf 936847139521822752) (lf 1564735) (lf 1564735)) (node (lf 8121098281) (lf 8191147090228696973344) (lf 8121098281) (lf 8121098281)) (lf 3244321)) (node (node (lf 123708011454617) (lf 9371783744745506291740) (lf 123708011454617) (lf 123708011454617)) (node (lf 1035945575462789254) (lf 8707493781512778776584) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8657969201) (lf 936857581526843462) (lf 8657969201) (lf 8657969201)) (lf 3211615)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 11745419427) (lf 1080958479844114472) (lf 11745419427) (lf 11745419427)) (node (lf 1925259) (lf 6936696422425988169736) (lf 1925259) (lf 1925259)) (node (lf 2023603) (lf 13959544912) (lf 2023603) (lf 2023603))) (node (node (lf 1171595) (lf 136350985707640) (lf 1171595) (lf 1171595)) (node (lf 106114751783085) (lf 1135033561478299750) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332555767837) (lf 7305757406889440149516) (lf 53332555767837) (lf 53332555767837)) (lf 139105067180221)) (node (node (lf 14429642887) (lf 109962437656616) (lf 14429642887) (lf 14429642887)) (node (lf 12953526441) (lf 98415418392584) (lf 12953526441) (lf 12953526441)) (node (lf 1013431976714698912) (lf 9445795893325266255886) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162371)) (node (node (lf 990879889489035404) (lf 139654620758136) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 70922862567457) (lf 891816092325429308) (lf 70922862567457) (lf 70922862567457)) (node (lf 1639378441399517284) (lf 8707854082677108604960) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3375413))) (node (node (node (lf 1409392645) (lf 10201686040) (lf 1409392645) (lf 1409392645)) (node (lf 828759099802173576) (lf 9298023796645367906344) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1513271052884099144) (lf 8117414143935113560072) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16712114405) (lf 17180917870) (lf 16712114405) (lf 16712114405))) (node (node (lf 1216014783430770703) (lf 1008922874092453972) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 417811) (lf 8486340042399976734772) (lf 417811) (lf 417811)) (node (lf 139103322218653) (lf 140746884644876) (lf 139103322218653) (lf 139103322218653)) (lf 115457138711704186634616894)) (node (node (lf 6789122479188201341064) (lf 16107536496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738222026805) (lf 1112477078420455438) (lf 35738222026805) (lf 35738222026805)) (node (lf 134156258156770) (lf 8707655917696434176020) (lf 134156258156770) (lf 134156258156770)) (lf 3178765)) (node (node (lf 122606218043535) (lf 8855464059666025971736) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197695649) (lf 16577593424) (lf 141300197695649) (lf 141300197695649)) (node (lf 1135039063399366828) (lf 936845486898937904) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3547567))) (node (node (node (lf 4764917767) (lf 16107266160) (lf 4764917767) (lf 4764917767)) (node (lf 129754989985965) (lf 9298239969427482083368) (lf 129754989985965) (lf 129754989985965)) (node (lf 14698569875) (lf 140746616209416) (lf 14698569875) (lf 14698569875)) (lf 2023639)) (node (node (lf 29139004497941) (lf 102264782405656) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 8855464086054305038408) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025162911) (lf 7674566188674247294990) (lf 123710025162911) (lf 123710025162911)) (lf 70927023743073)) (node (node (lf 1286173) (lf 131953475846196) (lf 1286173) (lf 1286173)) (node (lf 139101174472885) (lf 846775146168942612) (lf 139101174472885) (lf 139101174472885)) (node (lf 7584145481) (lf 129752305074196) (lf 7584145481) (lf 7584145481)) (lf 3293461)) (node (node (lf 10625756950164884652056) (lf 7084360458003596869660) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 125358554284164) (lf 1153051258992459884) (lf 125358554284164) (lf 125358554284164)) (node (lf 7584211025) (lf 891816087694917692) (lf 7584211025) (lf 7584211025)) (lf 3260753))) (node (node (node (lf 9740205152082650513412) (lf 1080949681804935196) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 104465417232550) (lf 864793394579767354) (lf 104465417232550) (lf 104465417232550)) (node (lf 1108007568553951430) (lf 7674512144379207122956) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17114816731)) (node (node (lf 7822122132367603810436) (lf 138548935098396) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1368215) (lf 9372081028500401651824) (lf 1368215) (lf 1368215)) (node (lf 70925010329633) (lf 8191246159524894654478) (lf 70925010329633) (lf 70925010329633)) (lf 141304224751857)) (node (node (lf 51131384602653) (lf 138552827412566) (lf 51131384602653) (lf 51131384602653)) (node (lf 8523358271) (lf 1112511164489383968) (lf 8523358271) (lf 8523358271)) (node (lf 13282196226605658472488) (lf 103364830920736) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3195173)) (node (node (lf 1008911880453079192) (lf 8412724189696705167388) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 44535120453641) (lf 6936615357632695353352) (lf 44535120453641) (lf 44535120453641)) (node (lf 141303419347121) (lf 129755660517446) (lf 141303419347121) (lf 141303419347121)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 15503515783) (lf 8264925063722461151272) (lf 15503515783) (lf 15503515783)) (node (lf 7449747535) (lf 8117288043145546956808) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 8707863116264642429008) (lf 1859795) (lf 1859795))) (node (node (lf 17985404941) (lf 864786795295408174) (lf 17985404941) (lf 17985404941)) (node (lf 132504104607919) (lf 1144050656337707128) (lf 132504104607919) (lf 132504104607919)) (node (lf 12839366271999406669852) (lf 108861046964236) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224653501)) (node (node (lf 18143619751945) (lf 125355600674856) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622825) (lf 846775145632071692) (lf 16711622825) (lf 16711622825)) (node (lf 13060772241828668530754) (lf 7305631310497920057364) (lf 13060772241828668530754) (lf 13060772241828668530754)) (lf 3260675)) (node (node (lf 1302559) (lf 9371648634557661675544) (lf 1302559) (lf 1302559)) (node (lf 96718788228421268019740704) (lf 990895280101228604) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 132507057873069) (lf 1062937480372518944) (lf 132507057873069) (lf 132507057873069)) (lf 3359031))) (node (node (node (lf 10000343173) (lf 11275427880) (lf 10000343173) (lf 10000343173)) (node (lf 828759099802173576) (lf 8855337967672552390696) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 131956429430984) (lf 108860778528776) (lf 131956429430984) (lf 131956429430984)) (node (lf 16980549845) (lf 9445795936206219739228) (lf 16980549845) (lf 16980549845))) (node (node (lf 86871016292486) (lf 1135030260728823904) (lf 86871016292486) (lf 86871016292486)) (node (lf 1466515) (lf 9371954894725486215220) (lf 1466515) (lf 1466515)) (node (lf 1135030266232520860) (lf 9445732841830971326476) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1153061709118619838)) (node (node (lf 828750302635278472) (lf 98967723868206) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570860085) (lf 891811142040076302) (lf 68723570860085) (lf 68723570860085)) (node (lf 61029808136231) (lf 8117414150532183326740) (lf 61029808136231) (lf 61029808136231)) (lf 3293453)) (node (node (lf 999903581619609750) (lf 6641584557038233780252) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 9445602264933595480224) (lf 1153057308252569680) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129856897071) (lf 11812061232) (lf 62129856897071) (lf 62129856897071)) (lf 3260743))) (node (node (node (lf 13355786375) (lf 711652313336627224) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877965025420) (lf 9372080988917983051816) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14832804051) (lf 9445723832432693313544) (lf 14832804051) (lf 14832804051)) (lf 1153058410315284664)) (node (node (lf 83418980840616371454885892) (lf 131951596797976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93696104730989123072213014) (lf 9150666034429723279432) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699579551) (lf 7674638246268285353998) (lf 140202699579551) (lf 140202699579551)) (lf 70926889590881)) (node (node (lf 6241394717) (lf 138550948364346) (lf 6241394717) (lf 6241394717)) (node (lf 139100905971885) (lf 990873288056397844) (lf 139100905971885) (lf 139100905971885)) (node (lf 6912811049) (lf 990873289264693268) (lf 6912811049) (lf 6912811049)) (lf 3162395)) (node (node (lf 106113677910173) (lf 8486313007608072929308) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217821735768226848834) (lf 140754065293422) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129856716849) (lf 129754989428796) (lf 62129856716849) (lf 62129856716849)) (lf 3359063))) (node (node (node (lf 92919001325703) (lf 837756401438113822) (lf 92919001325703) (lf 92919001325703)) (node (lf 104465350049934) (lf 1116998272247857216) (lf 104465350049934) (lf 104465350049934)) (node (lf 1794139) (lf 6936696424625011425292) (lf 1794139) (lf 1794139)) (lf 2072701)) (node (node (lf 7822230220957885309060) (lf 102265185058846) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 806225706286743560) (lf 1515577) (lf 1515577)) (node (lf 70925010214945) (lf 114358739402766) (lf 70925010214945) (lf 70925010214945)) (lf 141304224686273)) (node (node (lf 51131384569869) (lf 136354475212896) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575599) (lf 1153057305031344160) (lf 12953575599) (lf 12953575599)) (node (lf 893035) (lf 108862389141536) (lf 893035) (lf 893035)) (lf 3326245)) (node (node (lf 6778429481) (lf 8855473069064303984668) (lf 6778429481) (lf 6778429481)) (node (lf 13490512009) (lf 8190993954647226564616) (lf 13490512009) (lf 13490512009)) (node (lf 140753663525040) (lf 8707854103567829532742) (lf 140753663525040) (lf 140753663525040)) (lf 3178861)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 3288670217) (lf 9297942731852075089960) (lf 3288670217) (lf 3288670217)) (node (lf 5302181903) (lf 7674638242969750470664) (lf 5302181903) (lf 5302181903)) (node (lf 2007157) (lf 129757136912476) (lf 2007157) (lf 2007157))) (node (node (lf 85771370446980) (lf 1080966174479351866) (lf 85771370446980) (lf 85771370446980)) (node (lf 864788446912544936) (lf 8412616113201252728878) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123709890978005) (lf 891789699415851020) (lf 123709890978005) (lf 123709890978005)) (lf 9445872513900345131228)) (node (node (lf 10330428900450345582600) (lf 138549740404776) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516155) (lf 9396215820) (lf 516155) (lf 516155)) (node (lf 15772475619) (lf 8191075026037589147668) (lf 15772475619) (lf 15772475619)) (lf 3514795)) (node (node (lf 6375612447) (lf 8486258962213521129496) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171377) (lf 13289021510) (lf 106115557171377) (lf 106115557171377)) (node (lf 139104396091621) (lf 108863462883376) (lf 139104396091621) (lf 139104396091621)) (lf 3178813))) (node (node (node (lf 1220741) (lf 11678081070) (lf 1220741) (lf 1220741)) (node (lf 19999309870) (lf 8486529186987256873000) (lf 19999309870) (lf 19999309870)) (node (lf 131956429430984) (lf 891787500392595464) (lf 131956429430984) (lf 131956429430984)) (node (lf 16443416757) (lf 1153051255569760364) (lf 16443416757) (lf 16443416757))) (node (node (lf 1204243) (lf 1135043454868357240) (lf 1204243) (lf 1204243)) (node (lf 4094074901) (lf 9150593972437638709312) (lf 4094074901) (lf 4094074901)) (node (lf 53332690034775) (lf 7674512145478718750734) (lf 53332690034775) (lf 53332690034775)) (lf 2105473)) (node (node (lf 6107389981) (lf 125356003328046) (lf 6107389981) (lf 6107389981)) (node (lf 11658900736126696767516) (lf 9530433550) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1108012517094375590) (lf 8117459186528457113620) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3244303)) (node (node (lf 35736342749213) (lf 8486258964412544385052) (lf 35736342749213) (lf 35736342749213)) (node (lf 811075) (lf 1466478) (lf 811075) (lf 811075)) (node (lf 110620845065368920025317422) (lf 990888682427482160) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3195211))) (node (node (node (lf 13355901063) (lf 94568470110236) (lf 13355901063) (lf 13355901063)) (node (lf 3288719375) (lf 1080959579624177710) (lf 3288719375) (lf 3288719375)) (node (lf 14832803989) (lf 9445795890026731372552) (lf 14832803989) (lf 14832803989)) (lf 8523849851)) (node (node (lf 117108525670547) (lf 11544002588) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515671) (lf 9372063005305799114848) (lf 1515671) (lf 1515671)) (node (lf 1144037465621446814) (lf 792711607125147662) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70926621089889)) (node (node (lf 4093878285) (lf 136352327729216) (lf 4093878285) (lf 4093878285)) (node (lf 9298023808194401697948) (lf 1112518860265586708) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8121000009) (lf 7305703374689027883040) (lf 8121000009) (lf 8121000009)) (lf 3293467)) (node (node (lf 123708011454623) (lf 8264979100320919928860) (lf 123708011454623) (lf 123708011454623)) (node (lf 127008023044231) (lf 6936606350433440595976) (lf 127008023044231) (lf 127008023044231)) (node (lf 70926084186193) (lf 114362497499206) (lf 70926084186193) (lf 70926084186193)) (lf 3277149))) (node (node (node (lf 110512261243017) (lf 1144001176099864606) (lf 110512261243017) (lf 110512261243017)) (node (lf 62126769446959) (lf 1144024268058640456) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967087323) (lf 8707583855704349605900) (lf 14967087323) (lf 14967087323)) (lf 70926889492541)) (node (node (lf 10268893331) (lf 131951999451166) (lf 10268893331) (lf 10268893331)) (node (lf 4362543129) (lf 846775145363636232) (lf 4362543129) (lf 4362543129)) (node (lf 141302345490641) (lf 122055320911886) (lf 141302345490641) (lf 141302345490641)) (lf 141303956119745)) (node (node (lf 103914654638221) (lf 131956831289446) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325087) (lf 1112503468981616688) (lf 12819325087) (lf 12819325087)) (node (lf 15906726115) (lf 114359947362336) (lf 15906726115) (lf 15906726115)) (lf 3260715)) (node (node (lf 160535408967684) (lf 9372026939125384740892) (lf 160535408967684) (lf 160535408967684)) (node (lf 745551) (lf 6493920521460625080328) (lf 745551) (lf 745551)) (node (lf 2023669) (lf 999907976310145094) (lf 2023669) (lf 2023669)) (lf 3309933))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 548869) (lf 548869)) (node (lf 11745435815) (lf 1008900885806055464) (lf 11745435815) (lf 11745435815)) (node (lf 1486246157188972610) (lf 8707529810309797806088) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 2056439) (lf 120960238452816) (lf 2056439) (lf 2056439))) (node (node (lf 900812294652502150) (lf 117659288035414) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1369155863667154990) (lf 1080989266438127716) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1126021967399051474) (lf 8117360102938608271372) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 141304224768237)) (node (node (lf 14429642899) (lf 98967321215016) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 990890333439754248) (lf 12416622761) (lf 12416622761)) (node (lf 141302345474209) (lf 990869990729809934) (lf 141302345474209) (lf 141302345474209)) (lf 9482770506746634698944)) (node (node (lf 121508719730837) (lf 138554572243056) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581121) (lf 1112518862144634928) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314408036) (lf 129753110380576) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211569))) (node (node (node (lf 872488965) (lf 3277185) (lf 872488965) (lf 872488965)) (node (lf 3288670217) (lf 8412580081105698816040) (lf 3288670217) (lf 3288670217)) (node (lf 53331750412361) (lf 792708308590264328) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852564533) (lf 140752387571806) (lf 7852564533) (lf 7852564533))) (node (node (lf 43433863536647) (lf 1116998270033264704) (lf 43433863536647) (lf 43433863536647)) (node (lf 1080969475564863656) (lf 8855473078959908634670) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 139103053766813) (lf 122055186694156) (lf 139103053766813) (lf 139103053766813)) (lf 9445872510601273245884)) (node (node (lf 101715631349909) (lf 12886310976) (lf 101715631349909) (lf 101715631349909)) (node (lf 137451571470514) (lf 1153019920293822476) (lf 137451571470514) (lf 137451571470514)) (node (lf 893029) (lf 96766955749396) (lf 893029) (lf 893029)) (lf 3260681)) (node (node (lf 105014166282383) (lf 8855274908481676066840) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197728417) (lf 1153030368271532102) (lf 141300197728417) (lf 141300197728417)) (node (lf 1080994218402152620) (lf 114361021104176) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3375425))) (node (node (node (lf 1543626759) (lf 14228217940) (lf 1543626759) (lf 1543626759)) (node (lf 130304007577741) (lf 9150620980841263448104) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 122054918258696) (lf 14295916691) (lf 14295916691)) (lf 2040055)) (node (node (lf 14161191059) (lf 92369177608216) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460757) (lf 9298276011418640646208) (lf 134702859460757) (lf 134702859460757)) (node (lf 105784551419033653416149022) (lf 6493974567954688507918) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023808625)) (node (node (lf 1270064574955225106) (lf 139649654702126) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 103916399599773) (lf 1153019920428040206) (lf 103916399599773) (lf 103916399599773)) (node (lf 6913040457) (lf 936830093736149012) (lf 6913040457) (lf 6913040457)) (lf 3195157)) (node (node (lf 53330676293661) (lf 864785696924631068) (lf 53330676293661) (lf 53330676293661)) (node (lf 15302557896) (lf 122057804071006) (lf 15302557896) (lf 15302557896)) (node (lf 62129856946257) (lf 8117459208518689669180) (lf 62129856946257) (lf 62129856946257)) (lf 3178833))) (node (node (node (lf 40134926082057) (lf 900805696709787676) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318524477583) (lf 1035926881885274164) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104422856248672278) (lf 6493920523659648335884) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980599003)) (node (node (lf 117110136316053) (lf 123155772080156) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564839) (lf 9372026979807314968678) (lf 1564839) (lf 1564839)) (node (lf 53332690051105) (lf 7674737325460087685134) (lf 53332690051105) (lf 53332690051105)) (lf 141304359002337)) (node (node (lf 51129505521685) (lf 131954818023496) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362592315) (lf 12013797408) (lf 4362592315) (lf 4362592315)) (node (lf 7583899689) (lf 8707655924293503942688) (lf 7583899689) (lf 7583899689)) (lf 3277089)) (node (node (lf 864779649745649816) (lf 9298023790048298139676) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 126458200121478) (lf 630578722004631560) (lf 126458200121478) (lf 126458200121478)) (node (lf 7583965233) (lf 9445669823322025230406) (lf 7583965233) (lf 7583965233)) (lf 3277151)))) (node (node (node (node (lf 1161964988953313284) (lf 3252619) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 15503515811) (lf 1116987276863143976) (lf 15503515811) (lf 15503515811)) (node (lf 15705260170) (lf 7305631303900850290696) (lf 15705260170) (lf 15705260170)) (node (lf 2056419) (lf 140751448047696) (lf 2056419) (lf 2056419))) (node (node (lf 1155085) (lf 138550008963196) (lf 1155085) (lf 1155085)) (node (lf 132503030849709) (lf 1117024660526923888) (lf 132503030849709) (lf 132503030849709)) (node (lf 68725987057693) (lf 103363488743436) (lf 68725987057693) (lf 68725987057693)) (lf 141304224719085)) (node (node (lf 7895918115861830975622) (lf 116559507521576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 1153019920025387016) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214564941984) (lf 1152999578523254798) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195139)) (node (node (lf 990895282853224596) (lf 139654889193596) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 70922862469153) (lf 12617932860) (lf 70922862469153) (lf 70922862469153)) (node (lf 1639378441600868452) (lf 990879886334459936) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3391797))) (node (node (node (lf 106501) (lf 10470121500) (lf 106501) (lf 106501)) (node (lf 101166882300070) (lf 9371810772940340330536) (lf 101166882300070) (lf 101166882300070)) (node (lf 1513271053890756686) (lf 8707709954294892953608) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712114389) (lf 8707863122861712195676) (lf 16712114389) (lf 16712114389))) (node (node (lf 9961593105864873598982) (lf 1135023663659057236) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1482931) (lf 8855274923874838855732) (lf 1482931) (lf 1482931)) (node (lf 139103053717661) (lf 8191345237617185357836) (lf 139103053717661) (lf 139103053717661)) (lf 141304358985951)) (node (node (lf 720660063086346376) (lf 16644407416) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738222026781) (lf 806241099852414990) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 792714905660030996) (lf 1892455) (lf 1892455)) (lf 3195149)) (node (node (lf 122608365592719) (lf 8855473066865280729112) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197630113) (lf 990906279244038224) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129856929895) (lf 120958090969136) (lf 62129856929895) (lf 62129856929895)) (lf 3162439))) (node (node (node (lf 9597689991) (lf 16644137080) (lf 9597689991) (lf 9597689991)) (node (lf 129754184654988) (lf 9372026945722454507560) (lf 129754184654988) (lf 129754184654988)) (node (lf 981902380739747986) (lf 8191345235418162102280) (lf 981902380739747986) (lf 981902380739747986)) (lf 2039929)) (node (node (lf 46732801155093) (lf 105563317338136) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319124) (lf 9150611991234194735176) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 140202833862815) (lf 87970459942926) (lf 140202833862815) (lf 140202833862815)) (lf 70927023743041)) (node (node (lf 2214830101) (lf 138550545711156) (lf 2214830101) (lf 2214830101)) (node (lf 106115557073053) (lf 891811142442729492) (lf 106115557073053) (lf 106115557073053)) (node (lf 7584145449) (lf 9933013012) (lf 7584145449) (lf 7584145449)) (lf 3375385)) (node (node (lf 10625756967207516225564) (lf 7379508363183486566428) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15302557828) (lf 1153051255569834092) (lf 15302557828) (lf 15302557828)) (node (lf 7584210993) (lf 114361826410556) (lf 7584210993) (lf 7584210993)) (lf 3293521))) (node (node (node (lf 79791760605869319544422404) (lf 1116978478823964700) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 96768768655502) (lf 1008908582655885370) (lf 96768768655502) (lf 96768768655502)) (node (lf 1108007568553951382) (lf 81373255860236) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114816699)) (node (node (lf 7822230220957885309074) (lf 139648446742556) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023591) (lf 806221308240166920) (lf 2023591) (lf 2023591)) (node (lf 70925010313297) (lf 8707754993589701623822) (lf 70925010313297) (lf 70925010313297)) (lf 141304224751841)) (node (node (lf 33537050976269) (lf 125359358771296) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228341807) (lf 1062947929088426016) (lf 4228341807) (lf 4228341807)) (node (lf 13282196226605524254760) (lf 8117414157129253093408) (lf 13282196226605524254760) (lf 13282196226605524254760)) (lf 3227941)) (node (node (lf 1008911880453062808) (lf 8855464061865049227292) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4899528713) (lf 7305550239107557474312) (lf 4899528713) (lf 4899528713)) (node (lf 132507057660081) (lf 13288456262) (lf 132507057660081) (lf 132507057660081)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 8412499016312405999656) (lf 1384489) (lf 1384489)) (node (lf 5436465167) (lf 8707583853505326350344) (lf 5436465167) (lf 5436465167)) (node (lf 1859763) (lf 999913473868283984) (lf 1859763) (lf 1859763))) (node (node (lf 147336437276676) (lf 1080962874132160564) (lf 147336437276676) (lf 147336437276676)) (node (lf 106114751766697) (lf 1144052855360962684) (lf 106114751766697) (lf 106114751766697)) (node (lf 12839492374438441861148) (lf 8117459182130410602508) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224522429)) (node (node (lf 10330320810210796666888) (lf 126455112319016) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16711622809) (lf 891811141905858572) (lf 16711622809) (lf 16711622809)) (node (lf 15504023779) (lf 7674566191972782178324) (lf 15504023779) (lf 15504023779)) (lf 3293443)) (node (node (lf 2214846487) (lf 6641584554839210524696) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421857) (lf 103366106398780) (lf 106115691421857) (lf 106115691421857)) (node (lf 139104127639781) (lf 1153009474127904800) (lf 139104127639781) (lf 139104127639781)) (lf 3408183))) (node (node (node (lf 1122437) (lf 11274838056) (lf 1122437) (lf 1122437)) (node (lf 101166882300040) (lf 9150485872852442087464) (lf 101166882300040) (lf 101166882300040)) (node (lf 15034097864) (lf 8117459179931387346952) (lf 15034097864) (lf 15034097864)) (node (lf 16980549813) (lf 1153042459476738140) (lf 16980549813) (lf 16980549813))) (node (node (lf 95667109314694) (lf 1144037459983581280) (lf 95667109314694) (lf 95667109314694)) (node (lf 1482805) (lf 9150620987438333214772) (lf 1482805) (lf 1482805)) (node (lf 1135028616763703452) (lf 5903624714399380570126) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445881521099733975230)) (node (node (lf 828750302635262088) (lf 102266258800686) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35738221977629) (lf 936847138313863182) (lf 35738221977629) (lf 35738221977629)) (node (lf 127008828350631) (lf 846758101188575252) (lf 127008828350631) (lf 127008828350631)) (lf 3326221)) (node (node (lf 999903581619609742) (lf 7379454319987958022172) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 9445602264933327044768) (lf 14765416540) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826572574767) (lf 140749300564016) (lf 69826572574767) (lf 69826572574767)) (lf 3293511))) (node (node (node (lf 10134610055) (lf 94568201674776) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 900815594529030190) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 8707863076682223829000) (lf 121510330785941) (lf 121510330785941)) (lf 1153058410315284664)) (node (node (lf 86321931657363) (lf 136349643374616) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515699) (lf 9371981940512506298464) (lf 1515699) (lf 1515699)) (node (lf 1144037465621479638) (lf 96766553096206) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 70926889590849)) (node (node (lf 1946329101) (lf 123158187999296) (lf 1946329101) (lf 1946329101)) (node (lf 139100905906333) (lf 990890334245060628) (lf 139100905906333) (lf 139100905906333)) (node (lf 8121098341) (lf 8707863083279293595668) (lf 8121098341) (lf 8121098341)) (lf 3195163)) (node (node (lf 123705863954589) (lf 9150395794262824747036) (lf 123705863954589) (lf 123705863954589)) (node (lf 98530627489893313900199942) (lf 5239505895649074839560) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8657969261) (lf 12617367612) (lf 8657969261) (lf 8657969261)) (lf 3539287))) (node (node (node (lf 110512261111943) (lf 864777999202385950) (lf 110512261111943) (lf 110512261111943)) (node (lf 1450033) (lf 1135012670757371968) (lf 1450033) (lf 1450033)) (node (lf 6376104027) (lf 7305631306099873546252) (lf 6376104027) (lf 6376104027)) (lf 68727731888189)) (node (node (lf 1237015) (lf 109961766567966) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 806232303356608520) (lf 4362543157) (lf 4362543157)) (node (lf 123710025212113) (lf 8707800029585975410702) (lf 123710025212113) (lf 123710025212113)) (lf 141304224555201)) (node (node (lf 88521223348365) (lf 138553498501216) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575583) (lf 846775148047990832) (lf 12953575583) (lf 12953575583)) (node (lf 909419) (lf 8117459193125526880288) (lf 909419) (lf 909419)) (lf 3162411)) (node (node (lf 160532187643908) (lf 9150620974244193681436) (lf 160532187643908) (lf 160532187643908)) (node (lf 114912455614601) (lf 8707502788712033533960) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506990543024) (lf 990900777055387718) (lf 132506990543024) (lf 132506990543024)) (lf 3195245)))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 401449) (lf 9371729708147047514152) (lf 401449) (lf 401449)) (node (lf 7449862223) (lf 96766150443016) (lf 7449862223) (lf 7449862223)) (node (lf 8389599349) (lf 14764851292) (lf 8389599349) (lf 8389599349))) (node (node (lf 94567463469188) (lf 1116994971498381370) (lf 94567463469188) (lf 94567463469188)) (node (lf 8855301943827497320616) (lf 8486403089496225153070) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103322218715) (lf 114358605185036) (lf 139103322218715) (lf 139103322218715)) (lf 9445872513900345131196)) (node (node (lf 88520954929301) (lf 139649252048936) (lf 88520954929301) (lf 88520954929301)) (node (lf 1007675) (lf 16577036300) (lf 1007675) (lf 1007675)) (node (lf 15504007331) (lf 8707583860102396117012) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 52229017165839) (lf 8855193843688383250456) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557171361) (lf 16577511494) (lf 106115557171361) (lf 106115557171361)) (node (lf 132507057823917) (lf 8117459201921619902512) (lf 132507057823917) (lf 132507057823917)) (lf 3195197))) (node (node (node (lf 1105927) (lf 12080734260) (lf 1105927) (lf 1105927)) (node (lf 163834346553390) (lf 8855464068462118993960) (lf 163834346553390) (lf 163834346553390)) (node (lf 5839167571) (lf 114358336749576) (lf 5839167571) (lf 5839167571)) (lf 991351)) (node (node (lf 172051) (lf 1144050654123114616) (lf 172051) (lf 172051)) (node (lf 7852236853) (lf 9371954901322555981888) (lf 7852236853) (lf 7852236853)) (node (lf 69825498701911) (lf 81373390077966) (lf 69825498701911) (lf 69825498701911)) (lf 70927023841401)) (node (node (lf 3959676947) (lf 126455514972206) (lf 3959676947) (lf 3959676947)) (node (lf 11658900736126696718364) (lf 16577052686) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 135255433986214) (lf 8707754996888236507156) (lf 135255433986214) (lf 135255433986214)) (lf 3260687)) (node (node (lf 35736342749209) (lf 8855193845887406506012) (lf 35736342749209) (lf 35736342749209)) (node (lf 15369674953) (lf 2023534) (lf 15369674953) (lf 15369674953)) (node (lf 110621361578709332567638062) (lf 999895881682239536) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3244363))) (node (node (node (lf 13356032135) (lf 94568469520412) (lf 13356032135) (lf 13356032135)) (node (lf 7449485359) (lf 1116988376643207214) (lf 7449485359) (lf 7449485359)) (node (lf 134705007206549) (lf 6493893502061884063756) (lf 134705007206549) (lf 134705007206549)) (lf 8389615675)) (node (node (lf 117110136283283) (lf 98966515908636) (lf 117110136283283) (lf 117110136283283)) (node (lf 2023609) (lf 8855473108646722584676) (lf 2023609) (lf 2023609)) (node (lf 1144036915530088606) (lf 7305757407988951777294) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70926621089857)) (node (node (lf 6241361933) (lf 138551351017536) (lf 6241361933) (lf 6241361933)) (node (lf 9298023808194401632412) (lf 98416223698964) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8120999977) (lf 7674638256163890004000) (lf 8120999977) (lf 8120999977)) (lf 3326235)) (node (node (lf 106113677893785) (lf 8412553052910864777244) (lf 106113677893785) (lf 106113677893785)) (node (lf 126458200129735) (lf 7305541231908302716936) (lf 126458200129735) (lf 126458200129735)) (node (lf 70926084186161) (lf 8117504250012521594950) (lf 70926084186161) (lf 70926084186161)) (lf 3293533))) (node (node (node (lf 756688309476966532) (lf 1080956278874701864) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 62126769446953) (lf 1080980470345105492) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832853203) (lf 720652913575460876) (lf 14832853203) (lf 14832853203)) (lf 70926889361469)) (node (node (lf 10671562903) (lf 136350046027806) (lf 10671562903) (lf 10671562903)) (node (lf 8120705081) (lf 891811141637423112) (lf 8120705081) (lf 8120705081)) (node (lf 123710025113761) (lf 129751902421006) (lf 123710025113761) (lf 123710025113761)) (lf 141303419248833)) (node (node (lf 121506840682637) (lf 136354877866086) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114325179) (lf 12013928496) (lf 17114325179) (lf 17114325179)) (node (lf 16846266603) (lf 8117504229121800667168) (lf 16846266603) (lf 16846266603)) (lf 3309867)) (node (node (lf 1315106070263562244) (lf 6862999530218191224862) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 876623) (lf 6936642379230459625480) (lf 876623) (lf 876623)) (node (lf 2056437) (lf 9445732873716808532038) (lf 2056437) (lf 2056437)) (lf 3342701))))) (node (node (node (node (node (lf 155655) (lf 3309935) (lf 155655) (lf 155655)) (node (lf 11342766215) (lf 1026915284315570216) (lf 11342766215) (lf 11342766215)) (node (lf 1925339) (lf 666607519023661064) (lf 1925339) (lf 1925339)) (node (lf 2023651) (lf 122059750096976) (lf 2023651) (lf 2023651))) (node (node (lf 900812294652502148) (lf 123156846174304) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1369155863667154984) (lf 1117018063457157220) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1810525) (lf 8707655913298387664908) (lf 1810525) (lf 1810525)) (lf 141304224768189)) (node (node (lf 10671546503) (lf 102265856147496) (lf 10671546503) (lf 10671546503)) (node (lf 12416622745) (lf 999897532694511624) (lf 12416622745) (lf 12416622745)) (node (lf 141302345375905) (lf 9445723835731228196878) (lf 141302345375905) (lf 141302345375905)) (lf 9482770504547611443392)) (node (node (lf 121508719730829) (lf 139654083887216) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221944865) (lf 98418102747184) (lf 35738221944865) (lf 35738221944865)) (node (lf 1639371844329750628) (lf 10738319392) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3244337))) (node (node (node (lf 1409359877) (lf 1138755) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824393) (lf 8855301938875533361192) (lf 97318121824393) (lf 97318121824393)) (node (lf 12396716473473078771784) (lf 7305757404690416893960) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7852433461) (lf 15838593132) (lf 7852433461) (lf 7852433461))) (node (node (lf 1216014782356905990) (lf 1135012668542779456) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 434227) (lf 9150620984139798331438) (lf 434227) (lf 434227)) (node (lf 139103322218709) (lf 129751768203276) (lf 139103322218709) (lf 139103322218709)) (lf 2089087)) (node (node (lf 101715094446217) (lf 15302230116) (lf 101715094446217) (lf 101715094446217)) (node (lf 137451705688242) (lf 806225706689396750) (lf 137451705688242) (lf 137451705688242)) (node (lf 15906676963) (lf 8117360107336654782484) (lf 15906676963) (lf 15906676963)) (lf 3293449)) (node (node (lf 122606352326799) (lf 8855301930079440338968) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115288670369) (lf 1153057307581481030) (lf 106115288670369) (lf 106115288670369)) (node (lf 1135039063399415980) (lf 8117504237917893689392) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3408193))) (node (node (node (lf 2617368583) (lf 15033524320) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884109) (lf 9371981909726180720680) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698602707) (lf 129751499767816) (lf 14698602707) (lf 14698602707)) (lf 2089207)) (node (node (lf 945853788350218387) (lf 11543969816) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 846777897163571348) (lf 9372062987713613070400) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 105785658228184424664121374) (lf 6936696425724523053070) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023808609)) (node (node (lf 1270064576834289692) (lf 102266661453876) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 139100906021021) (lf 806232304161914900) (lf 139100906021021) (lf 139100906021021)) (node (lf 6913040425) (lf 120956211920916) (lf 6913040425) (lf 6913040425)) (lf 3227925)) (node (node (lf 53330676293657) (lf 6862972507520915324956) (lf 53330676293657) (lf 53330676293657)) (node (lf 14228717700) (lf 129754385465452) (lf 14228717700) (lf 14228717700)) (node (lf 62129856946225) (lf 8191246184813662093372) (lf 62129856946225) (lf 62129856946225)) (lf 3211601))) (node (node (node (lf 9740061028098481635332) (lf 954848892238331932) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 105015240155279) (lf 1080962878159061044) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976631495) (lf 6936642381429482881036) (lf 122609976631495) (lf 122609976631495)) (lf 16980598971)) (node (node (lf 117110136348821) (lf 131951865233436) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564823) (lf 9298276037806919712880) (lf 1564823) (lf 1564823)) (node (lf 70925010329681) (lf 108861181181966) (lf 70925010329681) (lf 70925010329681)) (lf 141304359002305)) (node (node (lf 33537319477261) (lf 136352864600136) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362592303) (lf 16577200160) (lf 4362592303) (lf 4362592303)) (node (lf 8120770601) (lf 792721502729797664) (lf 8120770601) (lf 8120770601)) (lf 3326241)) (node (node (lf 8265006124671624773784) (lf 8412616103305648078876) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1646665) (lf 5460875831733246869512) (lf 1646665) (lf 1646665)) (node (lf 70926083956785) (lf 120959567364166) (lf 70926083956785) (lf 70926083956785)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 1135001675372658728) (lf 11745419399) (lf 11745419399)) (node (lf 5436465223) (lf 7674566185375712411656) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 8191345275000580702288) (lf 2056403) (lf 2056403))) (node (node (lf 147336437276676) (lf 139649520590974) (lf 147336437276676) (lf 147336437276676)) (node (lf 106114751783081) (lf 1144046258291196016) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725718556701) (lf 8117414146134136815628) (lf 68725718556701) (lf 68725718556701)) (lf 141304224719037)) (node (node (lf 1253401) (lf 117659019165736) (lf 1253401) (lf 1253401)) (node (lf 16711688377) (lf 806222408020246540) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564843680) (lf 6493974571253223391252) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3227907)) (node (node (lf 990895282853224588) (lf 8486204919017992585240) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 96718788228421268288241712) (lf 16577429564) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132507057873125) (lf 8707863089876363362336) (lf 132507057873125) (lf 132507057873125)) (lf 3506485))) (node (node (node (lf 172037) (lf 10604339230) (lf 172037) (lf 172037)) (node (lf 96768366002312) (lf 8412616109902717845544) (lf 96768366002312) (lf 96768366002312)) (node (lf 1513271053890756680) (lf 846751504118808584) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16712114357) (lf 9445732885811436437596) (lf 16712114357) (lf 16712114357))) (node (node (lf 96217938911367) (lf 1080987063388209219) (lf 96217938911367) (lf 96217938911367)) (node (lf 1532083) (lf 9297996781644673400884) (lf 1532083) (lf 1532083)) (node (lf 1135030266232520916) (lf 9445723834631716569100) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304358756543)) (node (node (lf 828750302635278484) (lf 16912842876) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723839311931) (lf 846775145766289422) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449927751) (lf 7305757411287486660628) (lf 7449927751) (lf 7449927751)) (lf 3244301)) (node (node (lf 855771900802154638) (lf 9150620972045170425880) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 7121298999747529801888) (lf 1062963873282097232) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69826572574827) (lf 122057602613296) (lf 69826572574827) (lf 69826572574827)) (lf 3211591))) (node (node (node (lf 10134560903) (lf 16912572540) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877965025420) (lf 9298275998224501112872) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1744981) (lf 8707854069482969071624) (lf 1744981) (lf 1744981)) (lf 13872528070710259515448)) (node (node (lf 83417800140907063963435012) (lf 123155503644696) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098981675319574676) (lf 8855473093253559795784) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 122610245099679) (lf 8707583856803861233678) (lf 122610245099679) (lf 122610245099679)) (lf 70927023611969)) (node (node (lf 2214830093) (lf 105565599039546) (lf 2214830093) (lf 2214830093)) (node (lf 139101174472861) (lf 936847138716516372) (lf 139101174472861) (lf 139101174472861)) (node (lf 8121016393) (lf 140747421515796) (lf 8121016393) (lf 8121016393)) (lf 3424537)) (node (node (lf 10625756967207516209176) (lf 7896017197248293535772) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1630279) (lf 1153057310131617900) (lf 1630279) (lf 1630279)) (node (lf 70926084202577) (lf 120958896275516) (lf 70926084202577) (lf 70926084202577)) (lf 3342673))) (node (node (node (lf 9740205152083657170950) (lf 1134992877333479452) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 104465417232526) (lf 1080966176693944378) (lf 104465417232526) (lf 104465417232526)) (node (lf 1108003719927611542) (lf 8117234002149041668108) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16846250171)) (node (node (lf 7822230218758660702340) (lf 11544018974) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023575) (lf 1112466082901360648) (lf 2023575) (lf 2023575)) (node (lf 53332555735073) (lf 891790798927478798) (lf 53332555735073) (lf 53332555735073)) (lf 141304224751809)) (node (node (lf 51129237020685) (lf 126458870415456) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341871) (lf 98417029005344) (lf 8523341871) (lf 8523341871)) (node (lf 1925227) (lf 8707709967489032486944) (lf 1925227) (lf 1925227)) (lf 3260709)) (node (node (lf 15235080355) (lf 9150611967044938924060) (lf 15235080355) (lf 15235080355)) (node (lf 5436416009) (lf 78074452492296) (lf 5436416009) (lf 5436416009)) (node (lf 141303419117745) (lf 140750776959046) (lf 141303419117745) (lf 141303419117745)) (lf 3228009)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 2751782921) (lf 8486285992607378423848) (lf 2751782921) (lf 2751782921)) (node (lf 6375989319) (lf 720650714552205320) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 1062963868651585616) (lf 1728691) (lf 1728691))) (node (node (lf 95118293049477) (lf 864793392365174842) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030833321) (lf 7084387489496965791790) (lf 132503030833321) (lf 132503030833321)) (node (lf 12839492372788973043740) (lf 8191246158425383026700) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104664527069)) (node (node (lf 10330428900450345598996) (lf 131952670539816) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9150449853405299277976) (lf 9395658764) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15772459235) (lf 87970862596116) (lf 15772459235) (lf 15772459235)) (lf 3318163)) (node (node (lf 2214846479) (lf 8264898033328603856920) (lf 2214846479) (lf 2214846479)) (node (lf 106115691323553) (lf 936857586157355078) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307900350637) (lf 103365904662576) (lf 130307900350637) (lf 130307900350637)) (lf 3424567))) (node (node (node (lf 10000375941) (lf 1409163) (lf 10000375941) (lf 10000375941)) (node (lf 7181131823) (lf 8855392010868080934952) (lf 7181131823) (lf 7181131823)) (node (lf 16107839688) (lf 8191246156226359771144) (lf 16107839688) (lf 16107839688)) (node (lf 16443547861) (lf 1062971565232980062) (lf 16443547861) (lf 16443547861))) (node (node (lf 95668115988618) (lf 1117024658312331376) (lf 95668115988618) (lf 95668115988618)) (node (lf 4094107701) (lf 8855337980866691924032) (lf 4094107701) (lf 4094107701)) (node (lf 1135030266232471708) (lf 6493920524759159963662) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 1153061708849987774)) (node (node (lf 3959676957) (lf 105564793733166) (lf 3959676957) (lf 3959676957)) (node (lf 68723839311925) (lf 9529876494) (lf 68723839311925) (lf 68723839311925)) (node (lf 135255434215622) (lf 7674737328758622568468) (lf 135255434215622) (lf 135255434215622)) (lf 3162383)) (node (node (lf 999903581552427150) (lf 8264898035527627112476) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9445602263833815416992) (lf 16577708126) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 69826438291503) (lf 8191345257408394657840) (lf 69826438291503) (lf 69826438291503)) (lf 3342663))) (node (node (node (lf 11208351879) (lf 1080947480969371672) (lf 11208351879) (lf 11208351879)) (node (lf 3288719399) (lf 1008901985586118702) (lf 3288719399) (lf 3288719399)) (node (lf 14295916693) (lf 999873891449683976) (lf 14295916693) (lf 14295916693)) (lf 136905708437688)) (node (node (lf 99516071190675) (lf 86871887822876) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564857) (lf 9150666047623862812768) (lf 1564857) (lf 1564857)) (node (lf 1008928926708973726) (lf 8117360104038119899150) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70926889525313)) (node (node (lf 4093878293) (lf 126456722931776) (lf 4093878293) (lf 4093878293)) (node (lf 7084401006900703232156) (lf 990873289868673044) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7584129097) (lf 1062930883302752276) (lf 7584129097) (lf 7584129097)) (lf 3244315)) (node (node (lf 106113677910169) (lf 9297969746852769595420) (lf 106113677910169) (lf 106113677910169)) (node (lf 98531217785703672605851654) (lf 5903588682303826657288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194641) (lf 140750105870396) (lf 7584194641) (lf 7584194641)) (lf 3178845))) (node (node (node (lf 92919001325701) (lf 1116979578335592478) (lf 92919001325701) (lf 92919001325701)) (node (lf 35737416622121) (lf 1144019870012129344) (lf 35737416622121) (lf 35737416622121)) (node (lf 761947) (lf 87970325725196) (lf 761947) (lf 761947)) (lf 70926889558109)) (node (node (lf 2080579607) (lf 123155906297886) (lf 2080579607) (lf 2080579607)) (node (lf 3825639449) (lf 806241099449761800) (lf 3825639449) (lf 3825639449)) (node (lf 141302345490653) (lf 936826795201265678) (lf 141302345490653) (lf 141302345490653)) (lf 141303956250849)) (node (node (lf 103914654638229) (lf 139653010145376) (lf 103914654638229) (lf 103914654638229)) (node (lf 17114341567) (lf 891811144321777712) (lf 17114341567) (lf 17114341567)) (node (lf 876643) (lf 8707755003485306273824) (lf 876643) (lf 876643)) (lf 3195179)) (node (node (lf 160535408967720) (lf 9371981903129110954012) (lf 160535408967720) (lf 160535408967720)) (node (lf 14027399305) (lf 639585921259388936) (lf 14027399305) (lf 14027399305)) (node (lf 140753663295664) (lf 9445723866517553774662) (lf 140753663295664) (lf 140753663295664)) (lf 3244397)))) (node (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 3825541129) (lf 8855247895680004816936) (lf 3825541129) (lf 3825541129)) (node (lf 6375989263) (lf 8117360100739585015816) (lf 6375989263) (lf 6375989263)) (node (lf 8121131093) (lf 140752253354076) (lf 8121131093) (lf 8121131093))) (node (node (lf 94568470126730) (lf 1135009370007896122) (lf 94568470126730) (lf 94568470126730)) (node (lf 1080961229026328744) (lf 9150485876150976970798) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709890977949) (lf 8117504218126684389388) (lf 123709890977949) (lf 123709890977949)) (lf 9445872513900345000124)) (node (node (lf 84122774184073) (lf 11678351406) (lf 84122774184073) (lf 84122774184073)) (node (lf 104466222637234) (lf 990890333708189708) (lf 104466222637234) (lf 104466222637234)) (node (lf 15772442787) (lf 720657311621971988) (lf 15772442787) (lf 15772442787)) (lf 3178761)) (node (node (lf 6375596047) (lf 9150341748868272947224) (lf 6375596047) (lf 6375596047)) (node (lf 141300197728441) (lf 990900781685899334) (lf 141300197728441) (lf 141300197728441)) (node (lf 139104396091565) (lf 8191246178216592326704) (lf 139104396091565) (lf 139104396091565)) (lf 3277117))) (node (node (node (lf 1006706695) (lf 12483387450) (lf 1006706695) (lf 1006706695)) (node (lf 19999309882) (lf 9150611973642008690728) (lf 19999309882) (lf 19999309882)) (node (lf 6107619411) (lf 8707800026287440527368) (lf 6107619411) (lf 6107619411)) (lf 1040503)) (node (node (lf 188435) (lf 1144052853146370172) (lf 188435) (lf 188435)) (node (lf 7852171285) (lf 9150666030031676768320) (lf 7852171285) (lf 7852171285)) (node (lf 53332690001951) (lf 8707529813608332689422) (lf 53332690001951) (lf 53332690001951)) (lf 70927023841393)) (node (node (lf 6107389983) (lf 131953073193006) (lf 6107389983) (lf 6107389983)) (node (lf 106115557187765) (lf 990890333842407438) (lf 106115557187765) (lf 106115557187765)) (node (lf 1108012517094375590) (lf 891794097462362132) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3293455)) (node (node (lf 53328528793625) (lf 9150341751067296202780) (lf 53328528793625) (lf 53328528793625)) (node (lf 14295834757) (lf 120958292443228) (lf 14295834757) (lf 14295834757)) (node (lf 1974385) (lf 1062946276465541168) (lf 1974385) (lf 1974385)) (lf 3260747))) (node (node (node (lf 7305658333200028598407) (lf 783712106397941788) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026184060943) (lf 1135002775152721966) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443416725) (lf 7305550241306580729868) (lf 16443416725) (lf 16443416725)) (lf 8523833403)) (node (node (lf 86321931657349) (lf 102265050841116) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564851) (lf 9150621013826612281444) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 103363622961166) (lf 1843297) (lf 1843297)) (lf 70926620958785)) (node (node (lf 6241624093) (lf 139650862661696) (lf 6241624093) (lf 6241624093)) (node (lf 9298010295745849426076) (lf 891811143248035872) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6778593321) (lf 96767761055776) (lf 6778593321) (lf 6778593321)) (lf 3178785)) (node (node (lf 123705863938201) (lf 9150422815860589019164) (lf 123705863938201) (lf 123705863938201)) (node (lf 117661167575174) (lf 76974940848136) (lf 117661167575174) (lf 117661167575174)) (node (lf 62129722499121) (lf 8191291226307494019142) (lf 62129722499121) (lf 62129722499121)) (lf 3342685))) (node (node (node (lf 900803497552822404) (lf 102266125246522) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1369129474381430824) (lf 1080981569856733270) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16846135515) (lf 7305703363693911605260) (lf 16846135515) (lf 16846135515)) (lf 68727329235005)) (node (node (lf 10268893319) (lf 138549069316126) (lf 10268893319) (lf 10268893319)) (node (lf 3825541145) (lf 936847137911209992) (lf 3825541145) (lf 3825541145)) (node (lf 141302345490593) (lf 9530359822) (lf 141302345490593) (lf 141302345490593)) (lf 9482770506747171700960)) (node (node (lf 121508719763613) (lf 138553901154406) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819226783) (lf 16577331248) (lf 12819226783) (lf 12819226783)) (node (lf 137454793089250) (lf 8707800039481580060704) (lf 137454793089250) (lf 137454793089250)) (lf 3326251)) (node (node (lf 1368103) (lf 783720904437121064) (lf 1368103) (lf 1368103)) (node (lf 745539) (lf 7674512142180183867400) (lf 745539) (lf 745539)) (node (lf 2007267) (lf 1062958371093446726) (lf 2007267) (lf 2007267)) (lf 3162479))))))
set_option maxRecDepth 524288 in
private def p29986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x134e0dc86670a2106d635381b909a63c846da84f109d606e404581c1038a0e2c36f8daf1b5a365c7868823025e06140da885890470c54411887689a7134c4504f23862a39ea790cf210dfa21d2790c08b01fa20840d7838311513c6637e882e9dff022c77f4f1189b23c6a77fccd504c236ca1c7c08b06ea04240d7436389a621020dfc38f108e0d8c7888eff037e20aa77fcf1b1e220d8c1c781b91e323bfa78dc1b9011606c478d41bf837206fc417882306ea0ebc78ec34d106d3c661868f0d01c604ba788c38f0ce616d6204882d096616d2786c01f0022005c0808eb89dff0e3c4238673081212bc42284891b590d8e1c781b9108e210436c84d31dfe071c0e28823105620b407e8363025d0e3e1c786fd8116065c66a438f871e20ba2dac0891e210e3e1c781b901163bdc786885110820dd437e81af10960bac134883b0b6a36ca786c1b9071e2084420482381160b6c16b81ae9043022c786438f83720e3c6da86c310423bdc42848219e3a20ba1c7c6bb1e3a3c640dc8089011620bc77b81b10972214431f865b1e420dac355882b1042070c17d8823105a1e940c78329071d3c860dc808b011203f40d782d7025e0d8c4168f11829e054c6424363811603f40d78363036212e44288f110c7e196c35587a51e3f208c4104f1d9e320e140dc808903260da478e86bb1dfa06ec0c7818b0652032407080e3107a211417a8627054e3b941c74f1d9b6a1b0c36a81931e3e3bf278ccf191e3a13dc6da8efd0d861b5478fc851109a191c75b4f1d9e323c6e4178cd98116066c0cb8cd89e3306e40458ef7036213dc6da86c310a13c5e77688a49e2b11e40cf81449e2702f40a24f11811603f407081af107a0dec1ba883f1c7a2102787c69909653c361ba83b505b606ba785c1451e13397c3954f07888211ba782c011003a07b41a580e89e070dfc13482eb035d3c063d8880d0e75134e0dc801f0022005c0458eff0362134c1c181af1d72211c0e3882a9dff20bc0e088469dfb20bc0de882a9df703341534ef19de2223a333c4ab037720b40dd882e86870d0c3334ef59082213436488509de32204364888a9d83022477847918f223b0240ac63505991e4677a88148e3b1b4444442c18e3a1e42153c2a705811c6e32386610d6106ee0dd884082331c6c08c48b9855a0d2c18186350595228e45c86d50da2228a45cc8b90dba229a77cc84f0daa210277bc08b099a06c245ac0890532092240ac8a90dbe22d2408c7a91026204238dc71b10290b3e15682ce9deb1b1c36488a09dcf0abc7734ef3855a0c0c1654ef18b3e093a777c78d101d3bb677688b30daa2282776c6d30dbe229a775c8870da622320dac383035d06c60d882e703693b761c18edc9dd30574699474f90261d3a773c371063d3b7604581091db9194e322862f0612194a29dc5150a753b963d3878d903a1e32771c66d0d693b86108853c9dbf18e4166475182ba053c68c471b8e361d4276ec4d3036d392e1578e4a85930ab416442cd855a0b3245ec8bb117a1b0c4524e4b8cda392a76dc6d911753b662b985888fa7208c3e9426f8cc21aca136c26d05ca09ba352c8050e910b1e15682c68d431a942fe86a08ccf0abc33383249daf192c080844108d93b56322862b1d753b4e31886a31d6b18342954a2d855e0c7a514c6451da51e4e31986a287270d9c1c982d30f261e9228ec6451d690ede324820d0a3a14e209ac5fd0c1e1182096c13505b604b21d9c3b705ae0eca511ca2d14461b1c5144e6d880a025473687b89da70c4c316865695b32af456c86dd15b53b4616b82e504612b9e55f8ae70d862ba2767c17908b612c2766c17d0072026a765c1750fe3022401b809a8e2f1c5c3f84ec985ca0ec2763c0370306026a762c30f0cb11e0601c83c884c7098c169878110261e5a761c6451d850276044803901393b0e18986589d8322f445886cf11493af675e82e70d6d3afe08081329d7b191c236860f0d6108d6104853c845f08bc16c82349d770c4c32b4eb981fa03ec26b840900413ade18a86589d6b0c5432b4eb3811602d2758c2110a2a14e2757c62b0ca13ab60168eab81223aa61418ea78e5a20643c24ea5811602cc05a808100fe04241bf83111c993a8e1f68e7e9d43022404e4e9f902e1dd274ec1730d023a6e04984951d331cc43edc8050fb53a5e0cb8e958092106c0534e938052088c0354e918e2e1df2747c5ed08711dc63f387709d1b396c11d4e8b90321dda744c0491d0f097c0544e859cc61da2741c0a91cb7396c3bb4711805a1c42740c6810b1539fe021806a9cfb15d412e823a9cf718a432a4e79810201fc405c31104591db640e880a8e2307e43b687110e5e02423d6c8170f5939de3b588190e4139d62e385869ce715cc2c3479390461e4a738c113039539be3ba8e6d902e1caa735c049015129e62978a7881bf0e0c33080de9cd302a4733c3fd047539963958e63902e1cda730c12105e1397e40b87529cbb1d5472dc8190e713966130823a9caf1fec3f387329cab1cbc729c80d0ed9394629285869c9f10f423240df8c8e133437286b481ab035406f80209c9b192410482f09c970df41934e4986220404237813100a601ec1f04e47861a07740974e459c8a2b8c2ac8a449c8b15042a38a489c87082429c4e41820211b271fc05b07c938f617a832b071d) (ReplayFast.packedGroup 6 0x3cbc765808b0fea20643c280b51bfa01340188eb3013609540e88f79050502d604586bb07120a1412a80b5001e3d3404d86a103a625726fec7f3102e1d4c6fe841d1a7e3d061fd8f129e37141c21c4dfd8fea206439087f3102e1d4c1fd8c371bfa3c6c0a285070006001c7be4f2f87fa0fec7c28de09b9337043ba808b07fa0fec7aa80b3016e003c12a809b02ea37242c48d3d017a3d9c3be83190fce1d6c0a44f1b844a30da6e4c7f510321e141418225186537063ba8f7b1e3637246458dc11eae3d046138023005601347a88d2e9e5b048c03f4f1b8eea3dec78d814b1e5a3cbc20e8f469ea3048c1fb807e9e8f056c64d4f2f82b6325a796c08b034e3d1c7ac88190f0a3cb427e80b703d209541c282849e5b37846488f5718613c6e1fe83fb1e36064c7bf85891e5e326278dcf1b1eb23d4420e8f2c9ea337e464b8f57186d3c6e3ba8f7b1e36022c1fe81a709fa3d1c05980b71eb2206401e82550e421e141428283070a07ac087843507ce3dac7a885889ed7326461c802500d13cb67b58c3a8eeb3cb43ba8dc7083a372a3bacf75011609d43ba8f8382963d26125809e8eeb3cb43ba819307fa3dfc7a747758eea0e1c0458f83016d1dd67a487f3102e1d4c3ba8f8f03260fec7954f8f81163d9c05b4f7587fa3dd46e48c8b1eae162461387f3009a205c759877504aa08ea7bacf7b1eea05441fe8d711aee31d4799816d1eae35d46898c0d1f130fdc7764f759e5a0ff47c48f751e9f3d3c2c4841d1bfd3dd61c387f510321e14142828704aa3d447b0c04d1d653c6e1fe8de11e3632427a8c7fb0fce1ccc049821b17b93cb67a88f2d02963d846b487f1029a34ba7b0cf2d02963d443f8815102ae344a796c3fd1e5a37242c487f3102e1dd473e8dca9e5b3d840d68f2d070e09d47ba4f7d80d60f9c21a4f75945a0c644a7895112a61bcc1d94f2d9ec2064c1fd8f2d1e913d867b08387011602dc12a82850f0a20643ce8f7c9ec33d4404680a101163d247ba8f609f1b13ec21c4f519ea23e2c6b4814f19153e2e0ad815118e93d4664983fd01261ccc3f387fb1ea11e7e402879e9f133d2478c8c748e6b1e8c39a4f87821e01a23b2c8050ec93e1679685889f0709547b382851f031dd440b87829eff0fec796cf2d0fe51f6640c87d89efb0c6419d4f7b882637b27bcc21500f93dde02a846e9eeb1fd440c8785016e095411282829ee7136c2408f718c9611ba7b7c31912a53db6112806a9ed737fc7ab8c9a9ed31fe43ed84949ecf0ff412a831904793d9623d84d89ec7104c6bc4f61999231d47aa8c0c9ebf18cc34e4f5581123d527aec16b09293d6e0ad80929eb3022c7aa4f57804a3d027a3c08b1e8e3d5602680b29ea7059c0494f518b1237aa7a7c3fd0b1237e27a6c08b1e9705f404d4f4987fa16246bb4f478e5a1fd41fe8589187232647a2c02501213d0e77f87cc9e830ff479044dd8c96191c26e4f3f89be12ca79ec64b0c8e135279dc2e10c2a14e279cc08f0e561cb440b88190ea61c840a2800700d53cde012806a9e6b02ec0754f339aee3c7463a4f31829e3b8c05e8f0a8eb320143ac4f2f81261cac796c8170ea63cae18c81469e5300d40414f2780a60fcc1f04f25843a3ab2790cf1101213c7634081731e37162478cce5701250eae45f87dc87330e641d582f09e2f0acc15880209e23395c2c44f0d9c3213bc6c14f03882237a2755c025044a3aaa77fc7e70f113be63e787df08520fec2494eed8076116c1e34ee3805605840474edb810201fc188812e9d8b06840d282f09cf713bc2174cd98056025472b8586917f1f9c3fd48bd880e135a45dc10508d922a6323837d1dc51ad632386b4914f0ab4070830705950c7e157831e914b22f445288a70d7a22a2452c6c90daa22fa451c8a3114a22ec36b88b68e6f1cdc40b871e91633c5c7768edb1161228616d82d7036d21e677c884c90ef21d443c86d510ed21ee27c84b28f871f0c20246558122134e21483b18e6a1e8c3e7431f86f60c7a1c7c6450ca90d3e43f813710e106fe0df84d31b6a213c1a781e103b60e3c416882f073a0e5409b883f055e392c19388510c0a17f435e865510990d3e42784d31b6a06fc20480890022007442386f50d820c3c4288e4b06ee0ec478e84b3105a12346428155069e349c41b81d7069203a2411c31902b62182410c03f0e470244397806b0dfb203439146f5909a1b4c42346e58c8a3b12333c19f105d196618c883e8b6b191432c44d3837e0e940448249106d0e3e773883f03c2076c4168137105d0d3e417883f026e3c7441641bf9abe06d60df884f09a606d40dc834f071e0eca269c6fd036a06e42da84d3071f199c0da81b90dce0e3c78d45b58b6a199e0df884f0dfa06d40dc86f509a72084417438f881213641c784d4837720643fa41b5836a06e40dd8eff10750d1e3228e7a8377022c78141b5836a06ec4208db5037e10241a38cd909ba2144364864b1dfa2134791884e868f21ec43c86c910ee19147918efc837706d42048f1110823bf435d81bf0372022478d882f0376213c27b83690316063c1a386ed0192038c0708329107e2134422883d05fa187c71e83639dca0a9a0dac667037e06e41b18ef7036a213c37284d2836b06e41b18ef7037e06d437284fb19b221e2333c36303723bdc77e8840836b06e40da8ef71e31)) (q (ReplayFast.packedGroup 6 0x5543a846438c8e3af2232c64308c9193e3218e4e8c7b18f432746ab8c7e1aaa1e9c3b907a50f5e1dc83d687ab0ee41ea47ef86ca38f23f5cf690f47103c78142d390260b4a38cc7a30e311e863d187a08eff1e8c3bf47738f461dca3aec7a30eb91d063d187408f7320643dc470d90321c323b5c8190ed51f463f587d08fdb207440d47e1900a2092387c80d0e1d1f0640687ee8f6320343d84513902e144a389c8170e251c2e40b870a8f7f205c3ff47bd902e1f82289c7ed0a2510163df84048f771ef420247b98f7610123cbc7c108091c4e3dc840485a71e5c169400d8e260032386c70d00191c6638c800c8e2b1c54006470f8e1e0032385c70b00193e0e04581b09cd7106c7354f3b806a0f22791c6451e451be637c86e49177112445d426f8c8e09ba770c6491dc114ee324853a9d6f191475b4eaf8c8a3aba75dc6451d753ac63248eb0846b192411a40b9811602e2358c6470d610c9e1578326864b0abc19246b98c8e1ae2359c6470d65027e044809e8133022404c46578c8a195a328c6450ca11ade32386b6818f0acc06342cb855a0b2a29fc6490a7d14de32485369c87192472145398c9214e229ec6490a7907c615881f08167022c059409b8112026a720c64b1c8111ae325846a88db192c23644718c9611c2305c60b1e753b1e0448ec69007200c3f2c8050fc93c2e0aa80bd1e1602527b5c47f1ed502c6091837b0452089c76280b103c9201e13282f08fcf1f9c4034f7f87f20f227bec57319b10e5e35485bc81633b140458397051e0bc402a80b09ef3048c7bc4f7b809e01441784f799ef203aa7a5c0891e953de600c807c9bfb02240be8dfc8e531e8c3944ecd81123b327bbc7c71eeb1cb40474f6d87d210aa043c3eb08550216042800f010d1e5628084388edb010c79b45f985a617e43b687949ed711f430c4f699ed6105c20c8e148f573a443ad479985a61eac3cc475590321d527b3c3871af53d8e7b18c7302a6323a7b1c14f02ba35b27a9c7210e5b20643964de1804a37827a7c38d1bad3d2623d84b0995b056c0af8cac9e7319ac35a4a538d021622527c0251e7128e65278a390d8e294a753cea705090dee026803300f90c8e157837b06453d1e0a8815f02b631e26f2c3fd07f61a046f24f3f8cfa386a799c95f12aa1b1c4ad4f2b84963a82783c21d0501327e0ad815f193d380e22086189bcb3da42c44de1844a3a8a5ccc151173130ee12a8193016d02d605a8419081e382a5eec0fd1db51fd624987638fb21f1a3a2c7f510321f1a05ac0b51b85073e390807190321d12037c071000201ba05acdeb016a073c3b147fb85ce0eba0e7c1cf1bda10746f441cf839e3d3a237c4d50c9604242374747901a1d1a3c4c75709bb02f40a441cf839e13d423d80b50ce612bc3c4843509ba064c259818302961fec1c383f718661d9c69c487b840a09aa3fdc7fb1ae5137604584dc8f13073c05a867309ea11ec25787890ff7022c23d84f5034e137626e84d7016611047bb4789816a19cc0e784f508f612bc7ba84b286430abc19041cf839e376a3bec0891e911d9e0898f4103921d4e3a988170ebd073e05a81cf1bd61d8e3408de6839f1df404482751e92073a3b0c47b10f5073e0e78f028e9301340188080884b1e8c3b341cf8826105467784130efa02d433983fb039e064c212867b1aee13cc0a88b990ec220643aa8f2a8e4b192c783442588f6380c6bc84f7070e054425981831a7e3d043a988170f061d7c14381c9042a043c0898c3b009a00c403e41cf816a19cc3be81cf0cf637aa0e7c4131eaa30ec23d80891c0635e427b8387096612bc0a58183089e34fc08980bd004e03443a38749101a20143c387630e4a0a140e78255084a02e401e80688efb02d43fd8f331bc2105420887891e7e37940d38f5917ba009404887330e5a1f9c40c877d0e42022c7b380b9007a0fbc7b64de587fa3d1a6f0cde10d0237723c4c0b50ff63ccc1fd84151bca0e1c0b38f530e661cac3f388170f121d4c14282551e7e02dc0c98f2a816f022c05b4f3f99da1a046744f3399321a0464a4de587fa3ccc6ba4b99870e07323fdc0b51e7e3dec7818de11922377c20f8ce50cf63794282867307fa3de40ad8f5b0e661cac39687e7102e20643fd87890efa1d4c39085871ec6148c5cc81931e8234dc618c17908b612da5ccc08b0a0a2e5c5cc8f59017230c4007803d00ae015401283cd07920e6425183e71f0e079a7bcc67307f612cc257814b02f2113c7bc4f7b8ce60fec23d84f9096612bc0a58179089e3dec6488f799ef234da7bdc415082633bc2098f7a9ef3024c01580bd0e561cbc40b880d0ea61d1c7bc4f7b834e3d6464d8c3b01260094395872f102e20343a9874707f634fc05e8f7982920ccc0694f6387fa0954142832f04793cfe7b58ddb082a104c6778f8b082611ec05a867301163d8c64d83871ea61ccc39687e710321e243b0828504aa02dc0c981cd09be3cfc2578f7588b606227b5cf031bc610746ef4f57817a033a7a8c503086902d605a8f4f99ce10846f64f4982fa3d227a3cdf91e3a37c2797c50318730fdc21a4bdd87fa2f7461c8f1d186937f6018809a8eef20643bb823a8f3b20643ce4dc9861a0eba6e0c4e309291dd674f87f2816b370c6e0808b04ea3e0c3ba83fd1b92069c7a787751b823dec6e48193034e) (ReplayFast.packedGroup 6 0x11d46e0511d88f6103288dc02d01214466000808ea22f104c2e5842aa1cf0ee48735115a1ee39aa889c4e1084d4446297910f8ad21c5c3da510d87061ae245ec8bd09aa0e0c359510b880e169281fc027207d3e8e22f8fa2a213441c1d890eea20f0094882c169011d440e7e2871e82773a2c39685730f72024c09d823ea20300f487fc1a7016543f60d381e8a1f712bc87cc57d0af6116422986189ccb39947f450f78e821f3a87ac7130f8943ce05e84770e313f0605e8fc0a1bb149486e50f1832e029a877c4ef085143b62eb90eb8ae614942c381f921d31dcc3fe50e58bae4392873cf8b0ae21eea872c02920862014394c7290f9d438e0219011804a404286ac691095d40b6399872b0ee21eb41eb854d0a8207e23b6c40f004a4354816876ca1c31ec43e4476d80861c843d783d70a9a1db286fc57321bb161c3a28804a1b706ec2c350d9917e1f3421550d78b0e395c04850d5804a2014869c3b10121434623b87b8a19f00ac04850cd850602ac865ce630f05432628a83e0a18f13dc25950c59cc63a52861c63905914306838828901fa0dea7cbcf970f2d3f7e7ef8148a17f0fe43c0436d84ba0db285ec06921770f9c1e350b9821e03ba85bce7703f142d6291878086db15cc7d6426386da098a80fc419203d42ce40390b1835602ca857c4830902421a856c5730b0e42ae45f8796a1531464853c20b03e142962b987128f771ec43dd50a38ae61ee2850c3f91dd9427e0d68f54a13b131423183dea137097c05550998ae608ea40dc05307c2206c1ef4e8788423a1a84bc67909e2126284ac2611cd5424e175826a8cdb02f482e437d8cda0df4359509184c23a0e7418e58a11f0914750508d8326072a845c44108c142261308fbea10f149c2948618a10b010c01383ed1f163f5481f50839cc241243a087dea103098472c8e5b1cd541fe3f3873e9e8300fc7a0507d804e00fc81f87210e3e1d547318f40a00f1d548034bdd97ba01fa83dc1971e093f061dc8049032e1c347e050798eb2003283bc3f31dd941c60268807104a41c283ac5230e2141ce1789071824e0dea837c10908e139d62b88e74a0db1cb4771506b8c6214aa834c47920cf1074389480781663acc1bf88069cc31394730506584aa3aca831c47b095d41863968f68889b0314233844ca0bf0b5c0d9505d8336416e23c8144a0230584808903ea0b315d411d505780aa015c1784f8b88323e2a82ad02b0819414e3a981caa0a311dc0cb8fc302891f562b9823f1cde024a3ccc7990fa9413e72d80aaa09b41240e5873d8eca1cf2824c41f2091412e09688c09e83065c7a080a6a093067405350478092106c0cb814f208b029c732808e88bb1a5c22e84b481e703cc30c504384463a8a820c3f30076116c07580f101fa0c1c099503f822601a281ec4e3092139a612d8e68a07700c404d431d9d221c5218dc31b063a17e281cc08f0d4a1cc281bc30b045940d620f819f015540ce074863b01d540c60d38f58a05f141425943d3883214bc1e9502d8e5a0242815c57d0af61862814c0e901d618ec16450278c720b3a812c0bd02aa3c5272cc5751cb103b607681f4a0473dac30c857d081940862ba8712a03f15d43dc501d8b4a16a434885f6a037184c23650199f521cdc033500b883e402a7a9c309071d03ce062844c81db0ad4009c0f3002603b279bcf451ea63cda80bc5270a520ef47b584b5202b165420650139ea60242807c6971ed610326f0d00f1bc13c4e0aa8f12a01b403404750119ea6023a807cf531e89403639786fd00d1402e0cf80a6a0131cac7318feaa00f1f8c26250058b76400e40090019d1639f27ffc04d03a206940d08ffd904a01f27fdc6910b453fe601680951f9b39bc73e481380a600d41f98fcd1e760f1c04081230a4e089c29c88129fef3fac39c872d01253fd63858ff09fe7091404e4ff18e560252330c7090e0e198435c4fef86fa19b435c4fed8a2a14e27f5c25b1cd5399e7338ebc9fd310841308ebc9fcf02547f2ce6f04753f8e059805505e13f86220846c9f5310847d44fdf8eb210127eec4770291398623a8492825304a47304fdb8e6a023a7ecc0a30285204e40983e286430de41904fd78c661a7a7eac7ad0e3d3f4e1f383e09fa300dc0784fcf888a031a7e6c3f300a601fa7e5ce9104753f2605e815902893f1e081810700413f1673180a69f871d6439e80a69f831ce40534fbf9d1a02b27dec3c71f7718dc2954fb9805e07f40698523089e0f327dbc05300413ed62df85869f6715cc12d823a8e3315cc38c87c29f6303c40758639060e0b227d6cfad04753ebe11d87750b0d3eb63bf87c29f5700e404d4fa9807e3a1a7d3c6b90e013e9623b81469f47115c30c4fa182de00ac04a4f9f80760f327cec589080612527cdc5150a553e6609088249f2f1f9c2dd4f919cbe11dc7c881449f2b11d43894f939cbe11dc0a48f9180161c4a7c7c47709b93e2e29783d69f0f0f5c7c2c5bb1edb1f9c3da4f69804a023a7b2c03b08b60f32785c47910193c1601f80a69e07047409282f09d7b00fc0544eb980b202e2752c25f1cd5393e0cf8f151c93001c0534e3d89f23d92412c22704520bc240ec0590165206e0268ea4903303fc75c4767829a1d9a40bc1771e09204e2208e48901b00ac7854805881e3db2043c40f010d1ffe35d838e8ea3))) (q (q (ReplayFast.packedGroup 6 0xc1c20488a71a8210543ea814b029e056c0ae8d171a62351c88d87330e563a4473188291a4a0e84787882f03b220542594f0f8326067c6a484f903d120a612d80ab026e08e23eac7d5103300b404747d5856a043c45688a7060e206441487d51a4920a615a810f114e1ccc7488e7d1a9920663958e4f1a921cc43b2810f003e00440978d17020220640cb914a8fab0ad408788ad114e1cac7278d490e6a350420a8f0f1a9615cc41b87d506a60d4441487610f8611dc6a347d59a620c643ea4f0f860e20dc12182c693bb05fc78748ad8112022c65e8c61114f00ac05e81552072033a433c30713b912360708409060e05fc16588a70c7612ba244c48909161234456448990ce1224437521988120c1c4ee84b0a42f211c010521586fe01fc040810717ba049c10282f0a42718b428e52118d5e06a426c4f019e023e2a907ceb71d8602128efd1df09893c560cf8f151cba02b2906c477063205243d5823ca41702ac8658284a41305a40495115a22a2012903c1730125480623d9200a40b01641f0520380b20082900c4f509b11cf67d4825f0e7907260ab8197070e044c0e4517d883e45f23b3d1c50e7b432c14141c98ece072439e8f04a3ff096c14151fd89de10b261dc477063230ea738c1651ce10cee1c4833a847b15d411e51d580860fac8ea51fb80b220741ef819308c613128fcc4fd086947568ea80868de71bcc0f651f7860e0b1a8fac5750b76202411d51f380a602028f8c0491f1547be026903b03a202e27c9c3190aea3e4a8f6c0bd00e21d543ce80cf23d7050c0de8338a3d31d8c24a50f5a1ea109a881d10300d1479e00d83b707c1410e0149042a3cb10641eb4f8588323e141eb48098efe20228f1c3f500a60f828f0c5150a6d477e3f48741014d47763998e911cb1476e72c8e6f1f41476603681cf019d3f567ea806ca3af105401f842b23ab1ca403551d380623a82751c04307da3a8c7ea8f8a844f013411482271d8a02e2754c25f08033aa4049433b8cfa0cea1ffc3ff001610040a4831923a31d6c8e7ce91047d47360bd82410131052618c815f0291472e18282c6a393030c08f80eea38f05740a251c584b602a28c6c5752319470e89c8fa0a383075440e51bf89c246f6208842ca3770e941d085f6a3731a048dbc5711e2145ee0ce917aa36b104c2e2842ca367179421743d588360f528d8c413085546be2b983190f2e3a4489851ad848e027a8d5c387050d46a623b81530289469e0b380949877397c74f8147187608e28d2c5df0ae610b48d1c7450b0d455e1f883c4a13b11d43de8e6309ca41240ce803d21390f563d68e6300920f54053846322ad0f5e02183d6a34313d421a519f8a4e14a47b584aea33b0424236519b87e20f1a8ccc07f07be040476d5197892a3f6c3ef519589f617a42194e999d3202528c9c63308c146460d3881ca1ab1a4c2d542d188f613dc86a42639d32024a08dc263047d045608d82d10229463e17c863ca31b1aa42dc5011807e40428c5c0390799134e269808ea31301641ef518785ce0b5c09951858826174c21551839d3e08e28c0c035079945fe20d83d491c7230446e80cd11c545f60cf8f0495a305f404f4a63830a004a266c4cd07061ada4e2c187013127061f08f70866b252c4ac832b12a10cc619a833113820cac4e24331866a0cb41988a62946b2b4451a8549146145ee01f910300d5298623683e4866b270c530833514d545e615d8b48a2ef05fc1ae4a69a2ee29d4534832b14e145de8bb8a6b0666298a8bbc32f066e29824eec0e513b903ee07f80fb004145d60bc845b007603c28b9c41501513f4615682b31fa145c60bf8695096d393e72f8e63083e393a8b7c7590f95457e39687c7085507f610e82bb03f940d681a915f0e72000c7ba516d820a00824f8c7590e6202524eec63b0599193e0818020872712f4327420184ee08041c940ad8092106c05649d193e2274419989dc959710542154a2f959628ba8b5c55113e52b462b1854d15a1152e2a585610aca29128b4c40f0855459e5cd83e91751459601f806a80b7016c1f05163817a055c8af5161850a432c735515fa06a2b3672e8f1495972b2c56685650aae28fa566cacb1492157c5704acb8ac2159c2ad8a3c945f28bc5668acb0aba2b4a566c5590ac62b32517ca33146a1554517515d8bca20128adc57108261c4a8acc5df08593f1601f8fc50e550f2e217858707ce148c1e551578326135a8aac15d08ee05128a9c16f1f423a6674c8492a2a311d420887b8a29f01241eb514d86fe09aa83ec14d20f9452e26f81caa2671cb47319133011d041e08380fd00fd4526018908ea28f061c8a2c241013d450e39a8808a2830c441184f119e22025289fc3a105410f5602483d4a27b00d41f9881a9f9311dc7e4513b87ea10d289cc3b1085944de0939135858603a2899c001014d44c62b9823e9e83010c1ea47438226053405e80d10e86398c72f8f40a25f1adc35882d70bfa0e3a896c2110a7119960108f1704160bc2331c6630cca1032895c1a5016d08f612e823ca2533b5451483caa24f1c1c38286291d75435e016852521ad44962818438a247016475951218d860dac1c848a78c6a229a408c811146a28c42a18a2e902320442ae855115912046568854715990da61b482fd8daa0bf431e88110721447e2ef80869b83) (ReplayFast.packedGroup 6 0x328c23b81b910820224045804118c2067c6468cab162e2c6c17d841f09be213c41b881706821ba441f885106ca44843d4874f008a045c07c91de8cbb0224020808b18c2038463b8153032e328c4348f8310ea070c429461d8112010465582cb191a038419f86fb06920e944468855111621fc63b83010c3a19740a9863d0d061fb440742cb82a2057c63b85051945070604480410d76194c451833f03820d24646831911362274368889e8383223438e888a81ef022402084090966328c0ac815f02a607046368c8d18ee18ec16180410112022c63080e1059603dc65583a503ce064c65487ff8842413c72c40f78ffe03dc45842cb8112022c02082cb18c1229e72a81fa85fb187417e40f786920d2c07b486f88ee471c784809290d3102434a90c690c71a542594861a0da1f1a32fc65f0d5518be1828ede85a70ec404942b58c5e0ad2023c6bb0db21b7c446888b0c6a3d4a022c045008e0b4a42cc72b1cc61ccc7488e66908b2114100909904c20c646ea4845a2620c2611f85751c4d0ad6184865684030c646e94115894e03aa07bceeb11150106070808b022a2cdc59d804119be0c6441b883f040203dc41940418082452a100c40b01120c14124825105920a5c31c86350b4503de41582ff1c963b9c1a1831f145a0de44288841109e3bf4417883b0d8603dc1004115808220b441b8351022a04e618c883f145a0c9416b85fd05910456020882d106e0d4401680950e663a4472c8dd480830ad40ae921d02b6373c01682c30022038400e814b206605540a7882b104e20dc1a983490682205c420883f071e0bec1b281390d760e443d480910e9e1cac08b811500821c2a244c14f02ba360215ac2b508b6122240bc841109e20dc426861d06820bf41b2883e8ccf0044070801d06061024259881720510cfe19f8ee689130ad431d80e109123bcc247c349106d1226244814b011607b40f284a709f21414450838f02aa21e46a742b5829603842048011003a03ac25a863511720ad4244c14f02aa345a15ac14b081212d4258801d002203ac04581e509f2141406f88a1071e055477a8d4e83831224459848f115503860e0866701120ad407080e508122114646831902be20fc65183430969211615a883701ca21140e0866701120d4c42c884f091e328a42dc40b0cef17ac34985a683830ad4070882d02b6057433b815d03820ad40728859021e36040918c43004a00fc00880910e5e1bf485e485983820ad407080e5060e102425884b50c6a0d0c164869506960d4c1c7887f026e21c406f81d91de2362233bc2b501c20394204808b19be33e490d84b48383022404586670382053c63041c18cce053c0e0436989be0b16016865483830b1433381c1056a038407284090112327420a815102a6323465184b1096a137c33986990d2a329c65585db0ae610a43a28588858b0ad40728011217507060e082b501c20394044801f0022005c00e83690cce0b1463b848d03b2328c422848b242d0b16333836903820ad407080e5021e022c0ad815d058a048c24681d9188633e46e78827086a009401f83e700d21c8441b870d068204e441f42c5811606c41628d8086d3070404580fd037206bc15a80e106fe03940d882c506d2053c41643698112022c6308ca302a6217c165c26119510b1620484f50961070615a80e101ca1024044808b06d20704630819710b205440a98c8d1946229c25a41c186d20b2c0e082b501c20c1c045814f1e1e216445684f509f633e4680867710de19f466f82c5071e21b436a885a8cef0ad4070808b0686218418c921919bd0da616581c1056a038407284090112022c63b836902b605746b58d8109ea12d445688a686d30b2c0e082b501c20c1c0458859115a13d427d8d811b1221a4437867d0cee35ac162838f10da0da442dc85b0692218a434c2b501c2487a0e0c2b501c2039420480890962070463b8d8102ba21a4244921f8686218418c8d6b24330d4c42d41c1881212c4044808b03823184651819702a621620e0c4090962022c0a78f0f10d2216467c81c109e2122445688631a021b9c26c42cb856a0394070848d01120b2c651866702be323490c882f03d204dc19f883ea4330ad404482cb01ca03842468ca30cce057c64682c501163184183850709fa078c655838f194a067c43b88a786a621c2333c2b501c220b2165c2b501ca038424682b501c20b2a246c4090a0612c2165c82d106e20bc0ad815d026e373c1a0883e856b0ad424682cb0cce076441692192439199e33382b5091a0b2c453882d243b05540ae8d46914f102428184b3117207a215ac48d05960c1c09780fd056a3c3c68b815510590ad615a810f0596022c4538cbc9e1f053c0cb8858891b1f54044848c915b22b4666819b19f522b60cf81971b050b2e1838089011631b463082cb115a04bc63b80fd029a065c42c835110e122b60448c6d0cce22b40a581591946140c90c48ad905a0b2c3eac351106d0b2e0448c6d060e0b2c64685fd0632055c1928861091b06240ef848d0321199e18380890faa199c1658c8d0bfa0c64192883e8ccf3c3c04487d518da0ad408788ad0812452c0a581591946486c3b084b3194a0764333521b86a620da8a5c83706a220b2787c0890faa0ad408788ad060e04bc63b80fd032e20ba414c6990b4d1f5615a810f115a)) (q (ReplayFast.packedGroup 6 0x109a7a0c4191e8143ce20890bd88f21c4a833c4750aea419a859c04d216542ee23c819b028d41462098d4ca09f09547488238a09b08e413c81f4a093113c1315039a072034a820c019016540ce0268846a05313a48de4ff5880e16a27f1c3fb09293f7e89c808e9fbb069c05b4fd98a5e3e12430c861085d3b167628fe29f8b192c08482f0853f0a7c150830b04613f0634c817f0ec13e660aa8142872f10741cb4ae58a5e17243548ae48c9f0134045882500f2193a7c9c39b05493e3e08f837a9f071aa44c34f638b9220b27a9c2150e213cb607e812e808b1b040224f1f82be3e4a0fec02f03f93c560168ff49e1f106c7e04f0982a64142780d0411dd90b2e38d82ca8fff09843ff486f82ba21ba77ec41f22f53bde20e918c829311dc0a44ef589fe484251ac025234d1d0e01387428a97152c51a4ef3806644da3b6c5ef0f29144e1f6876c87770eec2894ef18066472276ec41b229d216e121885a9d1314148b8434b82b23e3a09ec34b027939a601c83c68203040439248bb8c9622ea733d0d3159539561548e4f8aea08fa4c6c98b12be1b544c64b3b87420a92385c70b0e3e01aa59bc261033a1ffa58dc4fd1d1d2c5e1fa843691730e3414248b38b8e16ea262c475098922ae1fa88509153014c42342ab85560aa47ee48a58a2a390a44ec4f909612236276842c910b0fcc79d488387ee3cea280c501086521e623f908690ef17642c343d7881e0fac1eb487590ea01fc7cc808090eb01440278129104a0212439c2471d4121c60c0903a90d3139442ac47522a5214e27a843890a317b421b484780663cb2422c04908363c0474448419eb245347b0483f84be3ab241ed1fd0762482241dc5e5222920b6297897a9057092c04e48278062014c1fa9198903f1f1c7458fb2902f394c3bc449d893a1032407c41109c210a232ec4110cb91fb601f90488fab424c0d9466d829a19b2377c0290ddd1ea61f884368f4f18b432847a584ba07e41418e530f0d1e3620985c508551e2e1dc8475082e1c4a3a7c3ed21cd1c7629183c48ddf088c87646e980763dfa355c03507e60f1a341c22307de00a48eb4667843600fc014865f891e01aa32ec4e90851196e0ce841f09ca11d48ef4625882a43ba30ec0370131123e38f8e630e423a2c734448b888211aa1ecc04d1eb200d41fb84350723076403f436b88ea419a1b2c3e91f150d4e1f68f8a869f15c42e085868693175c402434387ee10da1a0c19d20990cfe05e8f1485f70c642ba8fde85971adc454837706b90b0631282a683a302240e2cf471ec5070e737909883831dc438a41a38c460a9a09ec3030c6a0b2209bc6ef061e0d1a08ac17f10c503de310918e81c318a432840df87021ada052c35b01470de4193401d811232a4051814f1b0e05546a6801d008205748ba8e1c8147022c67f80891952037c0008007012a1cac72f80a3106e03dc1218dd506323f648c140a3811232a471380df000202543958573011633fc3998e912132028c0528f911c3a21140248ded01c231240088017105a20bc0bf818507e62f7206fc089195200b40708c4901be137c5de808b19fe02246548bbb012a1cac7318e4f1c4603dc09b8d87032e029c20a841b022904de0088017105a04dc41781d10273068c0d48ffc826f209c204819309b2392c41f813d0e1504566f6913b1c1503de0458cff1b6609b412d883a81c3022c67f80891952009404a872b1c9e388c39687c70e5e1bf4731803f01be137c20480e107aa01ac6f6884301ee0fc470540f789be102420a8acb014e064c26b83d90a9a2122070c0df09be0f9c21a83ef1c15037e0458cff01c2361c0cb80891952211c416882f1f063bdc428809301be1cc470e8765095613dc0e6884f0d8638aa07ac4151f8a3da206fc089195211dc0708d872412098c398844f0eca037a070c0e1108e20b40ea882e81c3007c0088017003a485c0458cff033e388c0448ca90082004400e84f91c3a11dc41e882d03be20ac131844f019a03bc6a640df811633fc0448ca90082004400e81971e62072c85c8d4c808f00bc87940458cb60dac3c5878d05823c7c3d3881f0d560e4427286828083010419481388083011404480410faa3232022c82d0112010402280df008e0d2c45c8c8d02a2057c63b86671945011e06f804501120104070804702a207b463b40478686022402080e1191a0d4c42a8887110221fc17d81c5008e04dc1b28cab072221c434a87a90f4a328c3a78f1f02b2122c08b888301ea03e44428edd0882223c23684b90cbd037e022804101c2022407b8115191a037c1a98c7710aa070c4404115808a022402080e1002200740ab815f18da045465140df868602240208c8d06a621fc09b887101be070465586930de2141c65388890bae32720e0c6bb0ca63bc207bc045011201040708011003a0d2c45c8c8d01d6057c2538ca2808b0224020808b18c203dc02286bb0ca607040a8815f063231dc6518761194a067c43c833f03b621ca0e0c0450d76194c07b80890082022c6308c8d038231dc0cb848f114a3bdc43b41c18112010464680f703820cfc1a481db069d070602286bb0ca621e2022c04501ee02240208cab0c3a1bdc1658c8d0cba06e440b404581ee022402080e1038232ac1658c8d0c3a19742828ca302b220ac0448041038232ac27f8ca50a0a) (q (ReplayFast.packedGroup 6 0x5542019142a5e33274737ce6f1ec14bbe0038f8aa5db08d429e92eb80fa0b647964e6f84aa00b473752e98a5e4b9e4bd828d125139be7378090a2d3172c8b452e58ab207d22abc5570aca07e2971c03507ee48528b4c3e90826365400090e1a2d243847c5456987d215a27d7c2550a4a17042b88faea5c3171420992df805a36528a1c095228616ea96ec525140d47be094826523dd4b6e01781630576033a96cc47902ae0c648e8c57523a21372967c04d229604a413292cea5af0aec0fd4f9384863e4a453c16d0576229c04a47458e8a4a1a911c241244543067b08f5923a6099c86052d580620b8c177822705123a825adc7ab02851f8e5ad8b5905e11dbe3aa87e3098d1a96352876ea5a7095482c4a87882610446584a83a3ee0212503ca83140e15445434bc9978e2f24178529d8f8a4a72968d0670f89298630b860b14c14b3e02680b903ae0a8a966c3ad0a0a07b2774c15b1dd141ce7c79072a557090c95552cb8fce16e2964c0fd03653e6605e8f98a58f013405c81d705354aae2f592aa9c27385c709857520d14b16265846ca58715c42e08cd89cdf39bc82c52c18bfe15fa95ad13901214aa62ca84ae982713ec7474bf991420792569d2a9256a2fe222ac455018a03aa567c14f182528ce2a58ad3159e154451952bf82b605545fe52bd828e4aee201823ea5730d440774815860a2052724c1971c9246a279ac49322aa113c79a52b780a60fd41ef420f8cca083c178406383ea001c03180cea56b4aa40b68c0aa513014c1fa88469e470c6495a4689832e4a2222ec4f31bdd04de791813703d903ce22e84b50d1203ca95ac3fd047d227623d81791139370633e8dc0a56713d474750d584864352958c40709693de60198f78a207107c8814f4989ea3d22957c15d1b154ab60cb91a898270574609526f856649ba955c3a3054947ce1fa91f2a55305840b38bfca54f088c0fc4347868e0e3c31684b4a54b137c21d433d8cf60e2c19e51278d4e3ccc36486cf12e53aee2bf840c8cc319848938ebb0bfa1ae2951c48508194a8683381731fe1496620e9258a51b19ec946529fa4f63f7294ec4e7084d4a6e33c928ca5331f6c24b4acb8bae2b2a94bc5710b86161294ac5030965440e01f9102a52710c42f8518d89da4632948c2ad055e0d5a947c415159643dc0554f118b8615c47884f7982f23de2788c67b02da3c42946c5c3247139967328f44a51717bc941528986323e92943c5710b8a161a942c2611fcb3f9404852838a0e10ea7cac41f1f2946e60e180909cdb11dc73650b982e646e282ec31902b6460c7f84641a0ba066c85c463f8c7e19042dc5215809a3d8490a8f58a0c713d483152818b8a104c6ca4ef1821a11ac3008441023e3bc40bb82c8a0d305548348ff0a47b3bfc91e527f8632460a93ec52d0826469a932d21724c949ee12a90988187030c0d9527982f212da93bc16f0cf23c4293ac1931e16377a939c417217949c61128ea293e3053c4f8905ca4df0ab407749ed8aba27b282ec14f20b9499620992649fc713bc0b48fe2a4db104471b526b80b20f84934d1230422453211ec3190479499e0d380b8a4cb15c42dd43ab87561632931c745084d498612e85751f593e5e2ba8f968ad314bc2b4525f89da10ba92ec68102be1252889c41122251b9e373826ea4b70814116525988f2439a85dc37304d53d5e0a8811305763d5a5ccc57106d51d4e0a890bb0ea62e6292bc1131a8149562b884190e25494e2b884190f7149461bb86b69877057c61d524f89de36b2926c40d249719bc19252498632393a923c19b08f2131a922c15121770c6485d52439b021a046b552418292374a75fc8bb01e203ac1838ebea47f0aec0fa40ed843601bc08780eca47b0e1c91b51bd84ba46f291dce7b1c35431e23d90c6a47315c42c44f9d8d0205ac7ce523784ba0a1291ad03f18d942e60e580bb217148ce26f8426a46308542b4522f88ee456a849c2e7212548b61ba834d075d0bee23c82faa4573a2c84c522989de36da001c0032351489e0c3824aa44b14bc8d34f4388563d0c14152238302026208fc033023e030c07548b98bce22e2777c2e50365043608f80c302192e660cd8b988963061425840f79dde03da910c477235d487e3ba9098a43b13a4786437986f209aa8d3c575234d486e1c083730e0509e645f857304f239ca90cc8bb004109e6748877103f209e411d51df88ee477a90bc25522454846874858a8f431e843fe51df82a6124a8ebd1fd23933e443e251c782a20c6411e87ab217546f61c38319050a460c3c1514d903a453489150058aea097480251a784ba16ea8ccc1931d71463e13380b706ea0a82858c0552161463623b815d092945ee1d08360a2eb101c2d3517180ae201a8a9c267016d453e02c881d0342201a68cc6490c9601641f24d119a3205cc0b78d109a3335b40b68d18a297099c0d280b89f8b048c1bd4e4d84861a642d54d95a1a610aa60ccc1909da304a6c8c413081e35e240dcd9509ce364203cc0792246099c132881d009a022c0198f8f06f63c5c09390711f8a193e32483e480f3448c133881d009a08a4327807907c20f7c30581091c99193e114912304ce099440e804d01163c5c40d8fc507ca19241db864ea277090c41451379892173c6254e6182d23982890c5a3080e12ba88ac4130b96) (ReplayFast.packedGroup 6 0x1fe2709c78d188d27c63489120898f27c470984c690f311f443c4e139cda384c63b4e6d9c260fac73687211d161bf43e4871f0f5a0f5c2d980869cdb010c91a4e1387d600a420c80911b2a1ccc3958e910f5a0f5c2d9c5b320b10d4e0218352898f131c6bd4e0f817a3c523b7c19b0cda11e43b7433d82c60aec33d833c898f27c40149257098d371e7b584f7095e1c1422986ad0c31353e88a87c715670ee423b901e955b17ac28849f193e22aae03c8bde93e345a4494412989d204a24eac5cb25bd27468fe8c4293671f9c77b492980f230f2412c4f30b9e10b2403c0bd06321c3c3bc8e4e8f433a44924479f8296451c6e682bb017a0c6472787790ef61d1c3ac879f23d64b6a3ccc47706321f0c3bf8e4e8e9f00a42d74635808610643a745af84463a8a2c6c679252d134e29785c107da088c292910f23c9131e1f6804304463f547c5433d867a1e842c644998d0212621ecc635059d07fe2b884190b7648ac400407980f22ef40ff80791cde2c720ffc035009a01e430486070bf60bb4177808b22923eac29581f12316008406d80c681631fcc9434079809a022c11480b100f244f46f640d187ce47ea058c079072603440ff8e2300f20e4c06881ff01620f6470583cf0fd616ba1ecc39301a207fc03c8e2307b20e4c06883cf03fe1fac0588079005a361c274814f07d2134a1ecc4c707270f6497140d180f20e4c3cc8ca9009a452c068479980f235341c980790f32382c01a804d1952388c8a4809d2162427c8598e2704823d844128a2d0bae3754146807d05760c645564799898e0e4c03c84170b5f32a46c3914909d20fa417d8e26898f01e470544c188f2401c789439380f23534016804d1ec202cc12a819306df055404a880d0e66100c7e542fb8ae614942eb91a3084d01e603c82b981160134114c0351e2d049e6e380cf88ee0ffc8d74079819e430403c411f9e3e1f12071cfab006601fc0718e6880f3033c058812703fe01e46f480cf0162049c03c8c93019e02c40938079023e35cc113c4e9005a04a208fc0cf0162049c971841d00f235c40cd80cf0162049c971802d00f235c40a78575023e37747c88ff0825311e40cd814f083a27c4047800b0e561cb43de90f30f8e131c2d79028816307fc0198079009a452c7e280b1104a08a47ff8ef0824f033c0ff8129194a033c0ff81291b06049c1f491170f8e1f1439687ad1f1600040a7808e824f053c9718129019e07fc0168419077215d408f8e6d1c1d047e97180cf1eca049c2918215045207e408f87691b9a076674f92488253076463b92e303b2327427483e90aea04a20ffd0b121660b5c83841d9a5c607641138d7b07d207fa113c1d908320ee4067803308b63bb47b28127045201ec08f90c3002603bc0a580bb05f635aa0ecc52f25c6033c11384e90b960fa488a81d90f9a3d9409387170a4648c2113d2e30572076625c80cf00f2142c113823503b1089e0678079009a3e3c11384b90a1606cc0ec82e50a790ae697184190772033c019845b1dda3d94093822900f6047c6e690c302ce03bc05d82fa844f02e4132826720e5047e026845b030a047c4034127809a0dec7c78127100d07fe2e583b91b024b4488941d98a5e0764274896e83b30ee4702802d02d2419c7f841298772445493987c4819f0134555914b019e034601880d123de01f2068c04d22964b5441240cf95560f6406780d1227a34e2068caab019e0344094913d192504a60268eb3005e0134555914b04ca04a401a88751ffa01f41f381a1051e07940f5814b09be3ddc88a40d1805e013481892f50aea055404a87331d2208ec12a912324ea02e2067caab006a033c026914b10ea0f9c8188d4101a2089c03e92cf03b235242e584190772352c2f58575217a4a746a741d98b9614bc20c83b90ae214942c387f30f5a1efc92a83d30b7213046a440cf809a2aac8a580352062033c64e80d10172089c03e92cf03b24b1c0ff8ca5194e17ac12186b7195647dc64684e70d520aec55941ff8b9615c486e40d18b9601348a5887507ce14bc20c825504ca04a42ba8ffd00fa16ec0d0828f0fce07ac3e69232819f0134555914b0a5e0f3c06780b904ca04a429e807d051224a2067c02f009a2aac8a5887507ce14bc20c9031032606847ff88251ffa043c09492cf03ae07fc13285bf053626cc05e8155101a450c04a84030e661cac397872d0fce397c3d687470f8e16e431f8f9907a63e2c06880cf084e0dbc154804b07260ae43cc49b3805e0ee49748e130bd6090c2cf859d1d6e28b48fb8dcd02da0aec4e889b30aba2752974c52502aa4b0a973c1931e153ebe016906895574b8c55592e922923ebc89e8dea9f5f3ebc7b04f2d876e07c480d83e4955b0c1c5564aaba5d200c48a4804d079e106404e82410a5e4b9c79690b1213e3d547b08825145a4bb412a807d23ee47d42e58d431b9a0aec18c8aaa9e5b4b9c29783cf22923cb42e58e08a5cf14bc04e82411f560f3c0189149009a022c2e0852525ce3d547b0818d25da0a3423d840d15ba4bde28b857f0bfa14aa973c5c10a5e0f3c796c09d0062013497380b925da3cb403e829712f54b9e132853d25cd3cb679680fd20bd4ba697192e8a5eb44f464847e98eba1fa2979c7c7222d4bc677183b1222d4ba69788e6f1ec244f4132853d1926172c9745143901a))))) (q (q (q (ReplayFast.packedGroup 6 0x150c48a483188b62792263c33322610c7672981f482870c7489840f596fa131c5b2814301e91ee604487b8905f022401c8f1681eb03d459c47e1804a0fbc2eb8d948b071f1c89987c481eb160c0a7809301ea10540cb872b1cc6029c01e82df05c606bc01a882f1e2d03d60cb8583029e03d4580475f805e4b5a2c1c8cb16320b7c17181af0ebe160a3dcc03118591d7e0a680c9032e345446b4743a0fa1d0c1f387e08b072ee40448197082a184430182b1055e0ab4159875f006220c447988f1004200f405387391cc61f142c18b5524461a8c47f8b908b071f6420a84ef02a611dc8fe87b90b0612523afc75f16aa3e3c579475f832e105401b8fb7160a13bc0a984771e821d7c3eb81cb0926043c227926e9f6f2ed47c7c415032e3c1473187c50e721f6401f84ef02a611dc78491fd092a002c2c187b891ff0ccc47f48cb85be0b8c0d78b19228e232a787c02f1e1d232e7c78197055e23ca0a1cb65098e2df44658b1902862ce27ccc03b11df116c9374143829e0b7c17181af082a065c477824301261cac7318e5f014e001c0a18f8f86322e32477c19711dd3d067318e5f1c913c8e34983589e27431439548cb898e2d945be914916020fbc465841508262d0a465d14916022ce4122809f20f600e40448f17007a1cec73186fd0f8a40fc3128bb503062d42263cb6516fa01e44658b0100f20b8c16a808b05620acc2638059004200ec0958e5505c20b541188ef78446231272ac11316a1131e2638e5507d62e6a263c0791602022c263803b1e2e00f45cd8b1901e3103c01d82ad056600948848ef701de03c4087814b20193bde22d8bb4898f2e6c72a8423098e2c8c8718b509c2714ac1e64d6f87fe11dc20791ae9197232c5be4b9f855e0ab457d8b5d85760c644a348cb81160ac41598ef70326384c03c842305aa0b8c1578f1316ba131c2ba8b9f02562d3408988cb063239bc5c54b9f88263b1c01b8b9f211e35bc2e28ba096bb108c7898ba3081e0fac5ae80371e452d767898ba3008601e416a82e3055e04ac5ae8113207e232c39083190eaa2e547e491471f1d3bde03c842305c20b7c16a82e3055e20747898f4117460ee420783eb008602cc007908f179215cc791812b1dee2d74089903f11961c8409f87b89e47423c7639223177e11dc7914f41903a108c20984c7016602dc007908f174217147cc8ec7173e11dc7a04f99903a3c4c03c82d505c604ac5a6811311a60a344634f8f977e131c5cf4ef7903a3c4c03c82d505c604ac46181131ded3d0601b881d211e488c7918ba1019e2e2a791c3b9098e2f1c8d78b949e2701e458584c715f93bde5ae84c716993bc601b908e9cab01e45804e1380b200e40104c2d85620acc7db49e583063f421b1c2f506560d8c3f749d993ca0ccc4ec4aab91be237419588e0946b04cc07449d1848e02623e9d11b1cae4a1a3cfc9d1155627443cf87d3146a46d43e287c90dfa0fbc6518477185a3a4a3e9c7d31b161e7a4e8c79f0fa601e46c582ff13a1362e2e284131dda3d941f385230e8a10aa6bec059011646248f392189adf054c8eb49d19a9e2742616c00922b527462e2841313a124a67918f1e893305ac24c47d3809601e43e98c3300961f4c3cf8c931a72104c2e28ee30e5a1f1c1f7842a8fa71e7c03c892917be01e460080590b8a160403c8ee30e661cb43f387c70fa6384a494c79f125231b417fc02505fd24a6494879e946b13bc65149298b8a104c08983ef08561f2437e87f7844601ba3e9c3e707c214b4932446588ca381a3cfc5ad19391d367f084b48a37146c29c45ad8ae2170486b446589ca381217fc3ef2501045e1f792f08097045c0258037211e488c76384c708320ee417f8d6f0f3e362a17fc117009600dc9118ec7098e10641dc83cf00f215c417f85c508ca16b4391c2190b0d16b691787f288cb3b1c6c042ff9afa48846e6411780f2131c60884c70096032417f8117098e35ea21fc47308190bfe2638c76822f00941f5804308320ee439180911b2a1cac397872d0f5a1bf43e383d71e8201a421485ad01f20bfc3898117087e12ec3a687d308c91e660129280898f012c20c83b900f21d3c2638ec7006e488c3cc84190772310c9108c288f3300dc84780790aea3b1c62792230f3230b2263c74f098e0fa449444c78e9e012c51a916900f2131c3fb8be09a9f1f1c396911a946b1d3c49447f789de353a3cfc5750f3118fe96587b4898f0f3c03c90a087770614776831ba02e3d92186ca35057f1e843994221861a04ca043c0372445012e02580791822012c04384c68433148c85f40879a2e02741208d6b0052010c1dc880680971e7c263807900961d3c1f48ef100f23eac04e814b048a090404341d9a2a21f1c8894087985a0aec017831923da4bca025c79f098e01e4043804b013a1494120928717fa07643f9404b8f3e0fa401785c50ae210641dc852f0a4a43b4943822104321fcc3fb8e9f0f5a1efc38983bb1ca6393c72a8f8b07a618fc0fd804b087e0afc18d40878b8a0ee402180870f8e3a2c80f8029028344c40a0870c9de33fcc6024e6f848202723cfc4c700f21e7c5ff84d31fe6350a3cfc79f098e39b67d58d15813a09040c6479f8f3e131c1dc80791a2a303c0218027013a09044038dcc8fc3113c734479f898e1e7c7d546e3871619ec94686e30fc2) (ReplayFast.packedGroup 6 0x1964016870d108630b429f89630cae259c45cc5491ccd1c36211916700a63d4c04040f19e76003417082d5045a03c42d9821d0bca2c64750859d122d16ce58888731d961c32078c02d01221ccc3b88b7d005a3cec291821d03f101de03b8b3900460ac4159808b0572008401e8bb90b662c041f780f11e6d16ce15c82b10566022c0108059007a16cc5768b1516220fac014821b00d61bf43e49185164516ce16a82e10456003415788731d961c3445c821b0b66241c18c8b8a8b670ee41f585b291732e7c579470d96ea0f5c5a445b380520abc483806b0e420c645a580bd0e1901de01180770b662ee232ccff3163116ce7f98b1905620acc045802100b200f403c802d01221cbc37e865907d216ca32cc83915f916ce01680910e5e1bf439587ad20863e2c585407780462d047f98b0f05620acc01680910e5e1cc439686fd0fb61f1c03b8b2f0cb2008401e85b300a62ccc20783e9205a201232cc2af0cb116ce578803d107101de00682af055a16ca011c07700462ce22d9c243074216cc1ac8b3f0ce61a4c8c68b44853b086c48140f587420d5a011c03501ea22e414e8b09007e008c04888598e5e1bf441c429d806a008c42c825504b6098414e4821848644fa14ec29d15ee0fbc1118820853b0b8416a8231001a090c1d0829d0b7e1a0c5854859806a008c465809110b22c9c57b48cb806a1054011800d055e0ab412183a106ae052c047872b1cc63af458048b980722c6207ac039163201dc59c802301221cbc37e80f5007e20e61f78e9281eb01dc01d80350072008c5768af115e62bec15d80910e661dc445381f50abe15647334077806a01dc584803500722bb4006800f004600ec57980f515ee446c3998e911cfa2c2a2d9c2af055a1a640bf835e81eb2c2c87f8575160e2e7c8348243107101de01d8b511772003c01c8077006a2c8c00685b301e91f8e73e825d0f473e0414145b385be0b5417083d71626090c115826b1622086c12e890287af0abc1568b5c81eb43fc30882df0d722c8415782ad117224844988b1105761aa45898b2507423c8a078c21b16f901de007800d21fe01dc1f383eb0c2e0b8c5cd846d231101de006800f21fe0b8c5308b9b00461e8c6ca80910e561eb43998e9107ae16cc5dd400d85c20b7c16a82e301ea09d403b800d0116235c5b682b9161203c478b803b04561f8c095821b11fd03c603b88d7001a0ae45848b6d119600f402c8ba107d6438c0788b589257093449548d781ea232c88d872d0f8e24ec46b911f1601235e46b800d22462e6a49dc2b90019235e465911b0e663a4493d48b984ea0b8416a821b04562402006cb3901ea096c00680f504ea01dc17082df04d207ce126891e80ef03d41568b4716522d343998eff00ee0ed4141893f123e24cc2ce81f312750ed612e8af480ef2d3439687c71652232c5a388d716ca03d413a82df05aa0abc1568b69076a22e45df835b00ee06145c8842d09e609745e84b9187f6104c2078d4d17464664406407796d22d3439687c716522d945c88076977f22e45a6872d0f8e1cc43ed8b291196235c5b280f50ce61a6403b8fe3171922e607a8b4d0e663a4477f8b65117241645e84b69969a1ccc77f8b2901ea2d0c5b48b29169a1cb43e388050c162d9407a8b8d23fa39ec20983e7240a2e8a5b4c8d70d260abc1568b6906b20e145dd8b29169a1ccc77f923701e92da65948b4d0e5a1f1c5b48b6520521ccc74880f50b262f045e28bbf20b12f06045911c977f09745e24b9188262eea5c6c25d177d2da65a38b29127e03d412e8bba96ab022c2064077885a47f42798bc080e701dc0398020969b446c4654b479196446c59480f504aa1ccc77f8b43843a0a0a594c5e501e92c9e2f28f24960b432c13f48d781ea09d4006824911ad2bd612d8b4291af2e3407a8b6504ea0b7c16a83af070e2492465c00d16311ee6018887284f301247df400d91ae003443888d7105e003402687b9013a091c07a803d11962bd413c802f169a2c9c2b9840f04b6065c7df4af585c20b7c16a82e30fc62e847878b4084f303d4417804d0f7200f413c8b33082a28d612d91c5144b396c84c427981ea20bc026803d0a4a103c13c873f238a2ce2465c82f001a01343dc88d7013a091c07a88cb168e2db45af8b29005e3fac13c873e801b235c0068a25146a2da2512c0f504ea235c00682d505c208ac5128b05146b061c7d54a2581ea0b8c16a88d7144a04ac10d8fab118a061c0898b5491ff044c462400d91ae289416a82e101ea09d4115809d048e20bc16f800d15ea2db410d80290bbe47545af805904d223fc5944a2580720b5417182ad0566060451a400d801a3eaa0dec5df23a9003617182d5025603d417082750456235c04e882f007a0d345128af3005e087405e8909106a23140de800d0eb23f22512c21b1caa2312500c02713cb179411291d4929f0fac81f48d791ae03d44a4c275105523ce4a4894f06662572478c3e70f01235e07a8b6504ea0b7c16a83af05c2235c4788afb0456086c4798b2f04d223fe12d890291e700a410d882f00b22e2c2f291d491e320bc3dc804d171620ec59748d781ea0e1c07a827505c20b54156822d11ae24240f9894891af179410e8a2714021674512483b84b620ea465c5230f0220bc07a86150c060b8416a87b900ea14fc32b821d1232)) (q (ReplayFast.packedGroup 6 0x3b94922875b1d220c6418442798aea09e2772d2431b092d265a48037211e021c3158ec71dca1ea42f78f3f1bad3b968478dd31b863cfc2b98dd70bde3e346e8908b0fe6161c2e08dd49d6b09845754b49806e423c04385251ba52b7623b8634957717f475a4a3d8a3207c2306c6130c1a1212514c029254d25e62f78f8c8ff34a643fc451f83e2184c306851f254525d62a68a3e84f3098413c47ef8fde25d451e8543148525d62ae855115b91fbe2b185490aaa28ea315c9750c550b0617a87ef06563b9416049759d8e021c01b908f0112198c5a443db917600841ed810b08e118ae3158989145225d44c28abb123615542a4897912fe145410483f10a7d2aee4ba89850c56158c4c449758c562624043808912ea2c944a94a298c56262489984368c5700dc847862b123628a476a918a8c5718ac4bc85590a8e26144bf85ef157518ae3158f9b1f9e25fc2f7854d130944f62f785b492eb00dc750829912ba17bc0439133086225d436f83191bad44ce01b8ea1052e246c2b389688c3b060430e4f858aea3e12158c0290561447e3bf87fc9f0b17347c2511983f2442e8748e72a0ab42bc82a50f3a15e442a312c41517221892862d0af0b2e1032860c591081918c627e81a7216202dc86090c51ee1165601d83f711060f1c31b90af08ae4152258c47b1eca116c2589063081a18c433185950d39196e20f81690cb543b601d90870791439e8c392c8a1c705e418d5025a04a39748be47e99f921fa426250dd8a4643563a291b4a19713d4219461d848e1872862c60f09022b1426c50c189ae136c2418ac4a17b0ab418282f09e7f3cfc6e986791b9d3cfe33d8f3ea1671b243668a48a1570b641758132a143149c811470b8772010c1f5870a9cff00a410d8e7ea13b00d41f980530105426e0b481611a6540be0cd902ea1170ee4939508383a648b283cc1b9243941ce68c914e80eb05ec03a439385720e4a226c481089941c615c913c821b17ac86a404f809e04325b1c00d16c52ebe0118baea0db058c8f65069804e47624d9c41921cd1eee2ba87bb06a51ed61a9852f13661ed2742c6690819133626680df016d0ac67f58e850561196e84e865b0e564462829ce631d2d40fe27e8438a05f19b4274814d0226414a80fc3b924a9197e32f9204a03708743f14b918f8e2e443e2500d8bd61a448ba8ea685630ac410d83e7216a07e2803c029216e45920dec21b03793ffe2b890ab1ce93ff6765903b23a6220c31b83f7006a01fc0ef8fd508c23f8e309852a8fc717343f14f858a5e09747c24fd5887616743c04e7784be3c92036c06d1cee4a9a7e8c6130bfe11827e7ceaf0f4e3e7a7e5c3f11ea13ede22d8f9d8076466a7c7c42121353db61ee805b1fc10e467ac804d07210796091817703c90f561ea872a95d747c47b68ae78b8214bc2b884190b752b161c086b29583235c13546bf931a1afc5738aeb15811afe36286cd0d7e2b12575c6dd0d922baa560c6c50d7a2b02575c6d515d53e06148925a960b096c58291c49ef341b439c4803900616e27a9d18900b20f8440e8eb30212406c8964f418422146a79bce6102d2420c3ef80010e6a4412791c88507e6014c8648b3e9e1f3dac0794ea78d2240ba733c523231534560b68cd8978b00d479d83c70c6e145e28b852a850b097c1424bc184b646e2220c44107bd2efe2e991bc973f091c4e24b918eaa398c7244b8180a60f84452808096eb0974904838d1d4d12c627a84b096db0fdc8fc489d88b6227202ec00f00ba3fb41e44b6987ee46823f8c1810fe12d762b885c714a52d662e3920a8c5b18b432b4b4d8a3a1c0a5a4ced30f260f325a3c4ef0bbe47f43e387d903763e7259fc8851f761aaa599c81d086a132c8c44b2982ba3da2593c5d3082610b2592c3250ce24932590c31923061e6c19c4ac788b63de255ec62d21152aee32885b50bfe0b6429c40ff81fe2af455d86cd15b52af636586e1158d03fe36e86db0d8a2af207ec0fd01fe02ca587cc8f02b2319a579caf31c3e13847064b078d7a257257ad12712ed2bce27184e71c0924ee7128e0709da3862290c57b0a4123fe08180db1f9d235e759837f016505d60ba903a8893057404741058892041406348cb8c5a0e3a13dc917121209ec481477f8efe08fa45cc02d1ccd04ee3968091000a04ea42cc0230bae00b486b83fd1b29210e3aa81448e1b0c6401780bd07fe41e41a5465f8a5a469a158c21b056119668c285b3a0021f1a158c03f0cbd0a760bd91ac81eb0aec4a5407781160ac4159920280eb0abc156824101e9008e5dc807700462c0401f83ef04463cdc32c807484d300fc13440f184463cda03acb01007e0b8416a822b00ea03c4134c8591e8903c617080a105be09a4588825b053901d65808029007e003403a883904461c843aa876b01e2027c0be817502f62e045a48b75017a0522078c24703ea2dd4765917880eb00fc2478838804701dc20a802301e20f9c03a85b3005a36542f28b7c8b670b8416a822d001a16cc2f2821d07e6180c16a86570c2a0b8429f8917122a24642a189130b3a027458c40759fe62c6430182d501e2195c30a82e107e614fc1f38077082a00b403a8d950e1a25f42a689188e1b15242b18914845309cc14d4075805a0f9c03a8229109222e442640f180ee008c30a860305c20b5479d852301e2) (ReplayFast.packedGroup 6 0x45347b082ad0566093c0eb80e9163220345a8424f8ae6093c1269290849f0abc156824f06622bec5898dd117163d14845872a85030b7c171847b0366064c15782ad02fe12940bc81d3049e29a45898dd11e162d2a095c2710116185430882e105be0b8c2a2826b0afe3acc05b840d001e1ddc0958f4d050104ae13882df05c209ac05b8473229a2df43088617090a069c26484d1127204ac1b6cb0b06da2bf249ccb6f06da2d7a095c27105be0b841358eb3001e026c05b82d51d42420c30a914d0a7e2df41718233044a240c4848915122224741c381c70b6e23145ca87f102550db61dc841906d91dde13882e1229a2df42a28b09178e2e842afc25d0aea1ddc3d783528a8b0b8416f83b584d63d82140c47b036509c64ff8281170e2cb41da827115ee15147328b108a8b185430182e105c620bc772805e84e3296414083b5165a295417082df04e227fc2df8b87170615c430591e316ee29745758ae7142e157c86d8800876b0a0417082df04e227fc308860305aa17a430586b31b6a0e3c52c893885030b8416f827113fe184430182d505c6182c1da8a9b05022f242f486b3071e24e45e842818c160ed417082df04e224f454d89ff0c1615148f18a5505be18445d085e90d662e9410e8280927b14bc49e45458c16295417082df04e227fc308860305aa2a6c4a08b4115e217a411286b3071e2d1452c8a1d0a8a286421886c71425250652a82e105be09c44a0822514b2240a4a0ca9b0c160b8416f827113fe184430182d516162c2412f85e90d660e3c58689398a8a10c449c89410d8e251254ecf451cae39d254dca5505c20b7c13885250b02180c30a852b043a0ed450a4a5d970e14bc5bb4a59876a2e1c1308b2c94ab0b54170822c8a8b29642a28a55153e16742a18a9a8a8b15142a78a5d0b3a2a8a52cca9d14b22a9c2ce855b15413dbe12f84210ecd286e3f98e9f1cf927fe5d480230b0217d2140c5bf05c20b7c12e8e7d04d627fc50e8e9f0b3e1e0c50d86c305013cfe30b852b23163b3476584609dd31a047b74ee58a5639161f887809c77396c8b94d0787de341a719c523110538be30a86030a56220a700c25b1e4937e62b990d69ac7246448a85431225343e30a8b3e9a1705ec7d54d0987e249aa656cfab195a0272683c0251b2932b60bd824a92a71f1c0dd8ed8929b2534195895298b7096c5128fea82833a2c0a090a293cf14a482a497f80a202022c7cd6313ce358228bc58f0a2d25ae172822c915b22b447a496992d225fc1e8896a90534ac441449318d7a24c25ecc15302ba05646388d650c3a343a3a8c75117b231bc0a68c7897c318242304bd982a605646314bcf829e4aba5e6c37506e623b2360c6d30d822a4a2c1c1970b05102e2058020979711f4063474d888e1d32587c40909692bce1769170936b088c5ec48ed809a02e2474c8eb11da1af447448d991b226d42b3855f13dd279e27284e11ab926d64da89e695c741e46c04ae197c2056c6154adf82be365a522ccad1ba1290e6eb8dd109ce373251fc375036524ee579893a93eb17bc21c49db93b6055477449db93b62c3a4f4c04b1819278e2b8928493bf191432386fe8a97277c519854b0a9e159c52149bb93c627a44dd8549137927a62b1916a93c726fc4fc854d13e9277e519854b15c6154c52449db93b6055c0af8c6e93b705b477449b5936a15744f448119022276c2a2855f0ab629124edc9db0a9e154c51f49db9476159c56f497593b6277c36389e28fdf1fbc7228ae112ea2b7a103c0570165080e1038202969344b41f241c1838207e2058d22f01612a5e1f8919b095210d240fc5990d411d1627d85f28d5f1d143c6467fa1f24aa48c5467b833a440a314c6511d5e18a42d14675882a207c8ac462b833a3e3a299c15d012514c62e590e08407080c010422b84ea0b6c17583af045609ea238c6690d610e2e20985cb23f90d1e1f88c3286131abc1bf84d885572074059805508e109e61878346847300a40334199843a088c60f41479d9600dc84780871d8e18ac5a48ee5028e19ec34082391d420c6489887791ca6066413c85ef052e37dc8f985251452314a13ccf8d086e0fc46fb4199833237c418485ef0f5108e601b8b490c56051c3408ec704723b2c84780871dca19ec15585ef1a0e38d40cb841b04f108e65a4862b028e1a0433d8ecb006e423c0438ec71dca01e411c82ab0bde314c2698e3485570aac0cc8e188613066471742ab9f1a387a11ccb490c56051c340867b1d9600dc84780871d8e3a84772819904721ea46f88f8d1bed08e62f7828d224637da0ccc319248a1eac8984147806e423c763809b029618ac5a48ecb010e3a8477283090716051c70d41958aea42220a3c3190cfa11dc33f8675032a051c3ad8e911c9e3cfa0cac3190326065c0ca81991a1201e405b80b304aa0a34133826500aa08e421b87790ef60f9c3d8875902920aac0608a97179a2f3c5e58c5b1c760bc48f282f30a6214cc2fc4a979f1a38821c5c08907163e6c0c98197152e19f468480b7103a0a347008f8d1bf1342668489791a152a5e6f9881d1a050e2e18c847308ee37cc206924b0f5217bc14682991c6638c4891838b1a06098454b4f9b8632051c3ad8e911c9e38c433e8f3f9f363cfc7104f9b8bde38ea79fcf8d1c510c265a48037211e3b1c3158ecb010e))) (q (q (ReplayFast.packedGroup 6 0x3e2a465c859185201e466f83f7110621246e18dd5111b098472c8e8b10022b9a42cc85919be0f5c6e1874f1ba921663608dd4909b108484843d787e20f5a38ec44f0e391ff673a87f30ffa398c39a8e8700020242425cd4f10090e2e6468cdf0716204c6e1453187d214c2409c02d00921054869802d07d210ac81680908717323466f87b518520fcc6ea85cb102635ac016884b1b9e0e2c1d8910490973bb469891dd1dc5204e5c788131ba615c486b4849806a2e02421c5e50bae365c8a48dd2900f1bf482147b5900e323404e8807191a1ed46e98223048a365c3f18dd48f6b175c3da882f8f8e06ec2928e728c17086c30548079e8a1cb43e387b586ca37523d1c5e51b2911263e3872d08911e666e681931d2a43dc1a4477790861ce23b7cb2b1a322d82240c48108191cf62e682250e791cde46b81b28e33114c85046fb8fea109a351c52f200907fe297825d03fd18563d18e7c8c2300fc8b287371d0d182e2e3873c825f03ec09746038ae6294a2dbc5d70d0514ae0169013208511464418515167d10f601d83cd089a279a1ebcb331ea50c3e18786fb11950ed621e80cd08a10db601a82031e51042e085916c86cb0fbc88b42e38826173c44642d5889e399a159c09d244e3eaa157c18723590ab62ba84190f8504fe2e487b480eb15c421087c280bf2df402f82ad17520ab403a8859027e459a156c12b0685093e27d843280ef15cc29684130b8a16ea02fcb7d00ee04ac30a860305c20b5432b824f0f5214fc02f83e70462152a02fc2e105c604ac3d4805f0c2a14fc30182d50cae0acc78b884b1092152442640f1807e03c2127c0751752008c2eb8df880ef2df403a812b049e01dc3d48b9b1602009430182d50cae182c0958bbb0a5e3a8c4be856312f501de006860b0256180c17082d51762012c5cb8077240a0f04118836c849f0abc4a283b50b02008c1568aff172e2ec41278bac855b0d941f3894501160ab478b803d17762e6c7c587af15662ed21dac36507ce2514157808b07f20ab478b803d176a11dc5dc8bbb13662e6a1b2c60b0256180c17082d504620d921c7c52f23e90abe30182d50cae2c04095861505c20b8c157853f17360fb4159838f224a04cc5b288ef1caa2354469854911a10e3e5808b9b07da04ac1c78ba8855f04ac02c87a9055e43fc0068ba8871f0fe401185d712c90ace30a82e10a7e180c16a8657025608c451982ad07f10abe171805914c10ab61fb82e105aa0f04118838e835f1aa43b7407585662c643018617007201d47f98147013606bc15684a908c10ab60958438835f18543018e1280eb184430182af055a06bc7f980751d9a3b2c5d78dcd175a1a8c5a7868105760c6455741af876a2e5c0d7804b176106be1da8b97077220bc17082e300be2cd48a4841b013a2ebc1208dcd166a2d8c16f82e3055e0ab40d7819724420c645d689fd1d8e0aec5a743b582560ed404e82410f522eb46e68ec707ae2d3a1dac0391d4209041228611090e180c351812b055e1ea46e68ee9175d04fe01185811a1d029e38c81410e1e1ce43bc80a7027e44c21c7c12b0c2a180c17082d507e2195c29f87ee86db195c3f743658cae152a095c36502560ed214bc02f100d04ae16f861102561e642f786b306da0e3c1469123052e182c5dd8079127a2bf42c086150c0614ac29282230eee28ec2db8a40927b04ac1b68bbb00f2134c580479986da04ac1c7828d22461e6449e8b968f3316041b6812b071e0a34891860b00f22eec4a089ff0f320fbc1f48afc8f33160430186150a5614943cc852f159127fe095836d00f20e3c146912307f11e6658a879915f9250630a8603007214ac7bf438f86da250400689450256027403c8bbb071e2bb42698b14871f182c095836d00f22eec1c789ff05fe2bf24ffc3e914f10e3e1c7812b06da01e41fc494585c601648c88a60928304ac1b6838f0c16180c16a893d172e01dc891920505220f0432b92dc927b04ac1b6807915fe134c5dd438f8b021854301852b071d24e61a9852f07da443a3ddc3b908321eea1c7c12b06da01e417082d5046217bc305852505aa180c1c78a0686db04ac1b2836d0bda38ba3bbc2d50c060e3c50a8aa30aa22a821b2c36517510db61b28bbb06da2cd457f86c19cb2396c7f443b5825617b45dc436d85c204ac16a82310bda180c30a852b0bde0e3c3058bbb10220fc45dc8b0109a62e6a1b2cbbb004615c42df90d70567008c2c0800d0c2a180c79f8b18850300b48ee809084e301241b2412b84e204ac5dd427184e20a04891412b85be09c4170836d05be09c417083b505aa27fc09585e90c060e3c3058b7d05c208cc10e86c10566358a360cb7d13fe04ac16a82e1046608742f48603071e182c1e4859d141228342a78a028a8b09ac05b436d801e09ac75942b385aa0b844ff812b046610c41f386030bd20e3c16f86110d662df42ce859b140a283c3608ba51f0a2c32140c2e105be09aa0f9ca2314721b0c36a86d915b5075e012927082572ee413882df05c209ac0958b7d229a075c14082b3171a07ca159c47704e20b7c170826b1ec22df41b68b7d1e8a1ccc7488e7d1bc22e8a140c27105be0b841358f6115da2c8c58a8b1f049f10641dc84770f75075e095827105be0b8413580b70c2218542bf808b081a0a04171847b036611cc0c98eb3001e) (ReplayFast.packedGroup 6 0x174c30a4b519e3e36ca5a7c3871e9d2cae2d98b26962731442e98c1e816302c46b94a6180922982058cb2b162601e40588c77102633325a5c573163d237647583d911b92cfe42c8c149657357c59f8b2a968b198c2424b41a10e3fea59fc5e510952cd629187d2965b15cc84c8775163d2986130857514c12a0e8e58a82965702c463b4b1f8bae394258ac7710f874b943af46ad8ae61f0a1c7c261071d02c635680b11ae600e484791471b0a0e2c18c91311d221f341a44b11902e1d7a566c0bd159a402a356cb1300621ab420a809d0162423c1208b111aea35dc0678d6896232c4c05886ad163e360458884150bae0fa458a4b1181622c4404e41fb869214940fd87c6964743a43af4b1f8062423c6c24b15a1b2180a356c6ad199927a67e18fa48d5b27a421186ad01611e763388324867311d4270849481630ce46c88d730b020acc1dc879d1ace358429280b08f3b1e742ef81fe8f3b177c1dc8d8d08ee149485643399b223eac3ce81870672356c6bc8d6904ba174c18c91830f062d0a19ccd5f0672361a038c0710ed63ee23cec79d1ab6406c6bc479d9b22361c19c80391aca3584439877f1b2d0ce62e986a284ef0c643e387c50ed61e748c181f504ee0ce2589c9e918211f0e908875e8ee71dcc3e1477f8aea11dc18c877f055927a66b990e513d12c46120838a938b09044e249e993d235cc2898c76961b1d3c6c349e993d23fcc6c24b0b87f239a24f4cd5f13ca35ca18dceed03060c6a08dc573023642624f2c02913c9176e3aa81488b17176c92f44c78d0216246f2926283f715cc0dd876b1d16162c26381fa8d07172c34148a784c238ec72c470983263f2237fc60109091ab603c89e9182d185612e821b0c290826104853a8753137c1d486910a4e160401185eb13be14a47b584b3029612bc87c80930e661dc489d83c3077a116c291838b0d5a1bfc1d686570e111bfe39687c713be0b5c43a86ff18020d946a646ff8e661dc43af46ad8ebe345a1d4c4df0bd61a444ef8581004613a445382d10c6e149c2298dc70c320ea435686570dfd229e29186910bd62edc29385291ed612bc22d90f91a9244ec4538dd096133ef479d4b018f6a30a257fcdad028e328a57ec57b08192bee31b8e02904b4adc8f18883153e229476b909c8ec711dc79844918ec61242361c6c30d922622109cf7710490836106821300412bde1c0820e8d6b3ce474286b487bb0fac73f42f5836628ca098c88302622a7a03bc0592246095403b83e480bb0fc41ef805d07b9068e17a81a294eb0e94384462382d229d21b1c62306c51fee16d87fa95e336140898d4a92d70c2c4b583ae95db366c2978db295b736642978daa95a30c148614ac98c8a191c3804ab384ba098466941a3866e068a557cf7102121362453c02f114d22f620388bc87230e4490a486382fe218a33bc2430ced045627b811485ef0bdc77d42ad87720ab2553c07918510d1e1fb834687230e4421a4aa380563c42550c38b1b2d2a7e1fb88ee86cf111c1b346e786ee1b9a320c14f0c81018e0008062953717445ba49299d3e24a254ac02b24ed2a467ea809c8ad3172c2b44825882620923cfc1b90f3d29e60148f568fa30ee4929478f8fa21e3a137c38304dd29de16c8ec894eb06748224a1d86324af24f0c4ef143918f610a810f00f90c0610d870a823305ec04d40f981f20c0408c863c88cb41e423249d993b20cac19b89e0888b11142304a7382da2062056c261015929562f48f1a82d717846da416594aa05940b3816b02c631ba52cc35514b120fe2e3883e94c310647c34a5d82aa05646424a59895a3f5a4e7c621139d2956688816518c605c463c416594aa426c0b28c8e94ab34446394a539b6233f403c8c4686eb0dd41b980b68f27042496243119cd204c67e88fba81f712b43c94073862203ec0398130868b0d1418f41dd83ba37221d7c30b052a0eba51dc47b0965274e8af8092939f03dc15343d193a60f444e74a399d0a1aca519d057017105960b2816b18cd288e12091d2943b10545c8842c9433096c5e08573000208ec72d91c491df00d41e348d591de235250bc47f0cc612d20f3c1a703cd285620a92b490c714144314a13a272446a507c6ab08a61164442805307e600d4204847f0c9230b48648618940b3abc3d383cc940714f477082131d6527fe354841d0c7f14bc31f835293fb3fd4259494587ce3d42324c64b0c920f7243cc8791fe9250634c86950be524f61ac8a691b2d23be4778a750d7a29ca477c6c90d862a4246aca9514ee1b5454948d1843a09ea414c699105103ae95c80ea91970fd45c04843880616123fbc4750cf240f23ccc3ef0fed1c4e3318f5e86cf133c8ce42fd86ce0bf208ac47b0229026612280988b0f3d2c8928ad10aaf003c1468eb2897713cc2768d6c887f00bc05e80a6871712ec2ab8dcd0f6a30a41c58c8d2292374c2928843011201e466f84151e462f146e185730772161c3f9843f0e2512ee2ab8dcd0f6a30a41c58c8d2292374c292884300f2337c20a83e71e46370c2b982fb07721e642c384df0fe61eb4389917f08e612ec23184d71ba10e2e2ab8dcd0f6a30a403c808d071521662b882611fca000471d90988aaf2164614888300f20fdc66f8dd5109210846e180491196374c7f98c8d005a14bc1308e5923ea1de472987b10aae)) (q (ReplayFast.packedGroup 6 0xee405e81111b5a01e40a18ce10092029a0a1c02f03f505060608fab02f606f208dd16f23650306060802f017e3eac0bd80f7077202f408d914900f2374c68183190092095a08dc0f71b5a04460608fab02f603dc6e7802f1f56052c15d827722b9030607b86e8817f00e405f80c104ea473415b80f7057a010c017840f077202f40a0843f02861c2c38a87210f8e0aa418c821f042e3a44034878d1726044408d42bd98560c648988b9518a10ade0608039239a02fc0dec0f703ee34cc18c9131172a354a060c0bf01ee06f46218d0b018106f60fb8d27037a300a05fc03901ee07dc1dc80bf239a423c6e98c4f1aa2010c0138259817a0c6412bc7270e2a100c8e740bf81ee02fc70d803901ee103c3e0825700721f04060c027008602f41dc83010181095e60f8c2b02ae00bc15d8277162610aa060c7151b2e3a4418c92bb0e4d02fe01c81f716a62d5c6938c031aa21f0469983190052086c1ee83010e421c7c05f80c10ed63a2c8c181f5047e096412b82b7057a15e42bb85f8846f00bc1dc804916ee100c39340f783ee03dc736834901ee00e48e6840f0772176c7d5814b007247340fb840f0772374c18c877f1aae02f41a582370eb61d5c3e387710e8e10ac15d875f0ab23ee22edd22107150d267f980f6846f11dc3aa90a3248103de11b80f70bb60d2420783cf156e32b40584349805e02f423b834893a3175c2e58dbe8693103c1dc8a1d0692308a2edc40f01ee08dc1e785db156e27440584ab7a1de18943e387551f92064c7aa8cd493a300bc01c80bd08ee0ee43e08d970e4e052418c80490eb633548278f608bb70f3c4e885db016127465be8089081e0ee427790ef0f8e1f243ec875521a21bf48ef866d0ade410c2278c2115f227422edc039017a103c3e08d97156e10ac2ed87c6956f00e43e08d97057600bc05e8149162a1d6a50ec2230e15279627780b0846f03dc8ae87c70eaa0ee420790d106961f3477f85e5043a08da4e8d18b215e103211bc23705051f060bd89d08c7318e48c5456d805e02f418c814905761d6c3b88e9120990d2685187c7069103de0fb840f079e15b405884ef0f8203dc81d91d3031a091c17d8d2a81ef0f3c20780f701611f0620790ef0f921bf40fb87c120862fea2b4c21d0ad11f0620780f7a1de1f1c3ec84ef23be113c8c58523081e43bc3e687171dfe1f1c3b580f68adb15b40fb8d250f8245743e68eff0bca07dc65e883b97022d0a3e0c1f70f822fec65b90431a161c7c61d8d968f8307dc8ae87c50f921bf43e08d0b13ca30ec5fe47c187ba2f9a2b6c3cf156e20ec6858d971ade15b23c4c1f71a491e1e0188873031a026a393c157017a0c6438787888dd307dc6a3456d83ee34ac14e8d970efe34b20fbcec703ed12660a88a1c854f0f7439087270ed63bfc38b80f683ef0fa45da81f7054e12645da81f7054e00dc21183cf0dd2148c8478bb10ad90a9e20783cf0f0e452403c80871d9602c427790ef0f8e0a9c17d8dd2854f06ec3ec82a719f91e1e1e78ecb0162021c3c3838b081e43bc61d87c48f0f021c778840f079e3b2c05890ef0f921bf43e381bb0fb21e1c153838a8f0f410c5fa41f796161e1c0fb8dad0bca0be610e82f917020a0a3c3c1f70f0e2efc21183cf0dd2148c86f856d8ada313a3c3c423079e1ba429181f703323b2c058861d0f0e307c2b6c0430ada20e23c3c5230f0e1f046158043107200a485b47c18bca46aa3c3c5230f0e1bf43e0856918a2010c41c4b0b83ee2ed467c456d8e421dac51442f99dfe1f348ae42a789de0a9a0fbcb0b03ee1fc412591d283ef103c21183cf0dd2148c0fb8ecb01622ebc87742a78bae0b520fbc3cf1d9602c48ae87cd0e2e3bfc3e3876b019203de2f2821d235607dc2b682870c420be4153838d01ed2c2e20783cf1d9602c487787c5161618746cb840f16a12c2e5da8b0b0bca103c1e78ecb016243bc3e68eff09de187410e91ab084a337a585c3cf1d9602c420790ef0f8e1f642778423079e477c2278b0a976b2ed4417c5d7105e0d225dacbb7176a108c1e78ecb01622f2481d86e9189e148c11190069793052c0c08bc79ba628760cb8e970e721d547458a1c9783493c17d4bbf8bae17946dc4bb7806e423c5da8bb7079e05d40588bbf081e10ac82987c4977f17946d64bb7976a108c1e7822f03321ba4291809d0b3a2edc2f28916976f401c60f4bb5879e3b2c55b4bb18bae437a5d7c7c70f9206ec37e90431846175c7394ab78c4a02c2212d03b02961092421c4830819199e3338cfe8f9f0ecc55b463d80f23182212c7cf084a1f3477f863c893301e467c42d590860b5424c4b75a47a1f32421c68110862dd25d6c11318d92e9627984e919652e8e0898cbc8637022418d4b7796ee3faa5d0c7551d164af25cdc1b111ed253e4a781cf839e29e25cbc27505652e567488e9f0f9a1fcc3c6928707ce42d20dec02903791d4e67f8dd51b6604bc71184e90ea52e46044847b09ee0b4479e845313ce42fa097c0310112427c763804d1ec209ac43d82d9041604bc03e4b8f99fe2efc66f4b8d811244721d7cbcd075d2e2e27984e91c712e1e745823c97070c0c1634b8184aa3d8231ec031009a3d847aa825503260a0c31e81ca96ef096c7464b758d023d725b7c44f23bd19ee089867a96c72fd40258c5896c338c40258d0296bf) (q (ReplayFast.packedGroup 6 0x69635b80df034a23b226ec2bb08f21c9c18c815709ba1d6c031875692ef09b449f496b9f9a446a404c02d142916f62ba82611cb220242de496784c245ca4b2c5751f5d1b6e51390b314991b3e1178533122d15e60b586da8aab15e4206453f8af614fa07fc0ff0aaa259436f86cf15d125962aa80ff15861b1c55f495d8b9e36ca36dc5c90bc636aa362c6c50db6260c36389868d8b25dc4b986c512e120be243882e8e2b054c38a44db811a136a4adc5cd2449210603c88408c7f106431f4295852a25aa40dcb8b1035119625c84648c97192c57d42e185c22572313c95b153d0bde31382f684570b9c11541ff8b8e07fa4afc5cd0d4519fe203867e86db01441b643b58c4e0ed2424c3bd1091114622891e292bb0bac579419588420652318d1910c61256e6fe8ffc929f3d1c0c78aaa8d971b84365895e84670b741768232929b25944b3854912c524c606c8190925f02c46b8484f925a24c449746dd974a31da36bc19f0336332a368c94d0da21b5c36e89888da3256c368895c8deb1bd442749259e66449c57a86df1315163e2c784e92451248e4c189870d7a261236dc6db0d96262a450c3311b2d1b364ac8951065e2612196c8db12460cb449246c991421b2436e86cd13151b264c186c9130d25364c289830daa25624a3c105004124864ec89c913ae0cbc4e546c3931a1b0c583895a91e7212c479464f8c96193a479cdd7224e2632310c9a114ce2a3453f862101f122864ac895b0d8a257a425c8f3129a0cbc19b89469087327c6e648319bae056c0af8cae8aab03fc56c8ad70d922ae21b8c55506e2158c4f6437193f215644f7435f86be0b5c1b88edf06c10d7e1af835d06063b7a18dc831063520ee32e916f248920be2778c1890532fec3368c088e8f36d42768dac80c71dc43a3806290273c342708ae2900f1aec28448059242248c195892487630ec459447f58cc6168a3e7c15d08ee293a3e1c4e1082200b41f786548e6f1cdc05940d181a2203a3d1c41109c21fa228fc3b707c9007e00f851e820f4aac76a8700809f00cc083804e8f3705cc7ef416b8bca05aa3c4ced7213a08b416d846c8eef138423a87f5237d144e291821d0e210e6e28987c68543090c1cd82a086770c640af833b24fe1e6a3afc8a103d51d4e0918f6508b605e45638ad100251a9615d802f0f8507f6167863b0a524602069c02f057607f435280d28e432274154471f88ee057474c4259805e096238ac41b00921c52385c03b0e1501c60388784855300d4091817908aa116c7b2846b05511c560cb89e88e173e8c1e646ff845e2402374c2eb05b2014406386648897121428f844b004118f6306840c8bf3178c3b345db8a9a3b722bcc6630dfe1a7a2bbc7f1006e3caa2afc21d1b2d15564de89b90aaa26fa299c223043a306a298cfd12315144e396853289b7057457044998a162392106c20d0a7d10fe5608eb28603053c4e942bd88ee497208dc57d10850036006874f0235003615e800d06022f7a08dc2bd02350c061808049057a00342988ca886030af4006863d057a003418085e519050c0615e800d100a1f3477f8c611076320a15ec513057906f60de8cf8857b0c0415e43dd8d3217ac1d1867710522b2487c430190260c021a4c6910a0a45d44ef90fb0b4d0c0642585cb05f3312403c8cfe857b0fa4207827710960ade2e58db2855314a42938f0e854f11dc4064277805a1e8a138c8790969095e3bb8e94843f11fc20642178a1225c20fdc72b241107de7798f7a837b01e4621419982aa383a0a1d1550326136a0a0c523025f286c73a411b801a32a2088c72b1f4103de0b98dc0817f402488d400d87d20032053cff31a050036417800d014e03dc05f81110236018401889c51ba61264529411b8236044405f80f70372029c21183cf025e2d8c81790851c6e2e3497b90be825f3a5c83e873b0f6209c462c411b822202fc07b80a703ee046c602803100f240ec4e28cbf02962f1a08dc1b903ee108c08d8cbf0096355a08dce97100e1cea088cff3017f00346d8803901ee06e400680a7173e02fc088811b19aa04bc0a085cb1b5e13a4336916f085d05060dc875282370f3c74b873b0f622bb476e4111817e003401c80a7173e365c07b81f708460f3c85f8529059e0444021894e82230f3c8f08423184a0aec29783f9156103de05383cf1d9a02c205fc789001b003403083cf017e02c421190bf0a462804153400d879e02fc0588275014e044415980bf014e07dc0a08143079e02c408d8039173e179413a800d025e03da006c039173e1794207800d0d4630ba006c3cf0846003485f852900722e7c2f280b104ea103c1c38199171a145c1fc8b910f9d06663518c5682870f3c05f80b1014e00e45cf8b8e81ef03dc6e84141879e02c401c8b9f197a09d40a0812f1a9a34c48e38d488283179420786a3180d046e274811b0cd903de10e8140817f3b34053c1f7081e0f3c07b80a7016202fc736814303322f046dc419983ee1e1a0a1c3cf014e179405f80b101ee0be408885e5081e1a8c6824141805e46ac15d831920da1e12088ce971cc61f148ae40c18a5e298205fc1f701ee029c05f80c1017a39b460f8199004e1c2a060ce6d1a4d02fe07b85e5081e02fc01780bd0d460c0462840bf83ee300c2af8d52814f050401780c1017e3eac0bd80f7081e) (ReplayFast.packedGroup 6 0x1dfc6cd40f580e61fac2b680f9207605ec6fe817503fa225441685d312ba003407a8dc492bb257c69d489582ea40ec0bd81fd0552257444a898b801a370a44ac5d308ee498415d889492bb34c423b83ff24c123de0068de6905b00346fa456d81f240ec0bd814b02ea37342b68dab1b52348c368c31908f247422b6c0f9207605ec6e68dfd02ea0d221f1ce111a8a15b407a43499c16381411acd41017a483207cc13d01f2146411a4295801a326a11acc9d01f301cc2c0823500460f8c07c8db5052a09241a440f9827a1604011800d01f22e746f78d390a0a1a4414a8807105a370a154c00d1bd903e67b2812308b641dc0bc82a900260b743228ba701f2430a1f1c23500e61b441f182fd131626846d688f71a4a05bc3e3802b1ee90f8e039812307c608d43688d9b001a08d2368c00d0da21e2417e8de88f13003409183e31bf6272c32c46d1801a104436882fd0d9e179421687c70e5a379c7d08d388da31044006812307c61b3c2f2842d0f8e400400686d0846b01cc11a878912ba348c6da8b7d16f600ac2828691052a201c6e6844f02aa02f415d903892bb08d40398789175638345d48d410a0a1a4414a88071b9a20b622790f902aa3fec05e852301a51e267b2812308b641dc7cc81790a521c8400982dd0c8a2ecc07c82c8846b08d46d246ab9bb60bf61f986ab110a14a417e8460846b08d401a8e0b0b9a109467990711bb614bc4bd8537a3c214dc7e883cc87c70fcc3558885213a014c22b85271c860f8c4e082eb0f1108d60918e0b0b9a1094679907106f6376c11a882c91ef36b46d984e12229109612f857520023f9439c842491870b341ad48299e26024a039c82900e636c2414c8c3139201cc4eb8a0b11ee36944df90711abe3b1c2eb90290f8e1d54414902f1a4923de4618a0b00e627244ae858f137e41c42088c1d07de0bea461c9d7141601cc4e488f719aa36946af819d14263b1c0d8812d13b2230a509c13d137d23de0398cd51416142c4e4807311ee357c2c7819d173523de5058073139235746d384e50a1623da505ccad13ad27e62748d5e93df05dc0f649d780e6275c4e449d99abe30740898d2493af275c6d28c8308221f8460e49d79b4a3c8c4dfc00d1b3526861f48d9a930f170485c495d80e636922ddc7e70b7523ee0068c5e91df0934725835c8c3f00fc51a442580023a1a055c739015501ce30f842500e622260068dea8ff70fbc623461f9e46187a3a4c4e91b09187e03985e5137d11ae2708e1a884b01cc4e488890c3e11ac3fd84251bfa02c400684e90e9110966fe80b10bbe40a427484248ff701cc3fd895c91c717ec5f04889827a187a3fdccad08d51d2633a8ce68daf1e048c5844f07ce1bea367c4e11bcd187e23582b30c3d188612d8b2c8c3f01cc4e4861f082214948d2461f8dde0d522a5c21d0a4a07e228cc00d192511ae4c3807288cb0f9c7768c00888313a4608435589c2310a155d06f05550bf60298440852b14140bf83a501f23a2490981ec80e701cc70440b5818e080a039c5d90d9e1764791829500e63eac6fe817b1b9a02d4129c0cf1c0901ee01a8e691fa22c22039c07300f503e6282869514e901ee1268525150901ce0398295077a03e403d825281f30db423580f904a7093410e8a0a81f3018476a80f90c5e18841298e0d1d120bf464e40f98192093453e89a1151a29fc30f80f885fb3b5410a80610c5e18841298e051a820bf40b7835511c50bf619481b91c1a0e947568959130a0bf44c1436d8c023f8a039cf3b0dae17fc28a807306da14742a5436d810a01ce36b851908ca2f1401a829506da3bb43a4812100e62f2c2064749806a27244f489d886db1b5c01a829506da048c7e883c686db00d489486d70c2611944778fd10e920374182836d04591d26064846b00c2275a36bc0351611188653e89a114ce03343104465849a222214ac5d91af627bc14a89f91d8e04b44f688d2852b176414a40e3809a00e4071874900fe3b6c175880a83bb2f340ee429593de272401c8fab013a119476381871b9a0a547b38958852b0a543fd8a3f1c8e23ec03e804d0dad28062068f4107c927e64e484658a1611944b849d993b232724f7c849193925fe29d820912fd23de0d886d711ed27b692b8c3c93d3013403f49d999e6107c50c49d7849a188242ac4df10a911962328d7a939327246d749cb87d237a24e4ce211c0e177c4df8e07001a3c8c6f449bf845e087448b49b980b21e0473490c91f75192e09a864a931b424c519498b801a367a4c4c00d1bd1261e2ef892a92bb177c41fc50b102625c22ddc5c70ae2097c21087fd107e151c2dd48498a4a08742ec802d2231201e8cf91208da3284c64d46b79b960aec69f413d910a212435540cb8d6e1aec28786bb0da21c6c09e8f830d6e1aec368871b027a201c34b80ca8d6f04f435b4803a02e0ef458746d1827a1aec40186d1124504f609e85e712b9173e29485a2827b04f435485ce90071aec3d38eaf0c5216d43288a0523020f1416d82d90c02003c1fc846d0a360f922e7c5cf0d76200c38d89869007173c35d8803130e1b4692886d0900744bc4c344dd8052137209ec5e11fe610442738a131951032e25584a70ca2239c36481e3027a234c009894b01963532335d2450f564922238c4710d6219ac20644c39006130a35bc4e712e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48411e8237137d08f6065823d024217d405f82fd137d08f609080cb0bea02fc1f989be8243032c2fb80b50bea1a4c05f80350b7e00340908e8910c61414618823708a610246f68e7719ce080e0268eb311ae210417686e88243032c2fa842b017e032c0909031001a16fc11e4121824202fc06585f50b7e1fac14a820307ce09da14ac00d047b37b473b8ce6824302fc00680cb006a16fc0918121206208f46734121819617d405f800d0f1237b43678b2a817f032c05a8d0b0b7e02fc0908c81192217d465083f3110a31ac291821d005e1e92090c0bf024241c46ed41218242369211bca0f10c5048606585f7016a17d434980bf02423f0443185051862283c6a08de319ca377c0aa825f2069048606585f5017e16fc2158de31cee339205fc0bf016a342c64e40bf9b4a02fc81880b5019617dc1d285f50d2604840bf8e8910c614147ac845908fe07b48868b4c824302fc1e790310fd604844af8e1482430f3c05f90310fd604844af8e1082430f3c05f90310fd6032c1dc80b50bee0e9401a81211c1625942f3412182ba11d4091817701f2079426f81931032057439587311cbe1f6c79a40bf87720f3c05a80cb0bee16fc09080bf19a636a420d81151b4e11dc6d58adb15663e5a10bd0a51fe102fe3688cf7079e257405f41219b4a105c05fc0bf12be33da05ac121046e41c44c58121052a032c2fb823720e240c43f582171bfa41c42df80b507ce00343518c92824336946e68295019617dc6fe8c9d042e350410e8578816b0134045803513d202041e38e790242114c05a42178a0a048c0bc821718610a5611b9071052a15b46d6434982e2444c3e3872d1032320a14ac23720e240c406585f50fd616fc14a8fab1d96474c0a5859d0692111480d882c888b262419cc4e108ea1b5a14ac23720e240c406585f50fd6111419c820307ce262c2df86b7052a1aac35b8ca50d6e15a40b88c6c8ad3444c3e6871708ea138401a86fb089e0f34291856919251ade6ca89d3001a00ac0b98d3a8673111411b907120621fac065903307ce0ce464687eb04ed0ce6838903307ce16fc35186ab0b7e40c481983e7194a3f14091803504921b14476831f02be444c3e387d908ea138437d8339089e19cc1e68ad10026074c53446ab801a3252351c15b13a5111611b90712062032c2fa85bf0d6e1a8a101c04d011600d44f480811e760f1c4058529088a080a351c7eb0d561a8c70546b7846e41c481887eb019616fc42186c90d6e32843518c908d9337743518e108d6f08dc8388fc520660f9c8188dcd0d9208dc83880cb0d8a1adc47646c99bbe1dfc70a46b783261ada362c87b05ae3e0235bce0b1bb620643958e5f0f5a4bbc82d468b91fe008211bc13d046d10ae17e83f3910a149c09183f3213908de11b89bf046e36921f9ce431e4d08de09e823684a70fcc4544237819616fc11b82531bfa1adc0068dc3001a105434583e9193616cc2154071843a0aec03882828d1700340ad8ded043a3aa2129c0cb0bea08dc129868b0d6f339c00682368d1700346e185bf0d1602740fe859d0b3e09b412d918b1266250c09a8333064a24d2345c6b7001a1a2a35bc00d1cee37b2129c237019616fc0918ecb073a0034129868b87d2326c2d991b084a7003401a823d84a637b211bc0cb0bea17dc6e682371bfa1a442828c311a8233cc64e802b02aa02543998e910bba08f46f145dd82aa3fda11bccf31b9a032c2fa85bf0bba3274765809d03fa16742cf918b026a0c9411b8d371bc602f49068ddc8bcf257c6a24237846e212c12f838522c117767028dcd02e610944d041a5834a433a2ddc4111c4515e60168f5b0e661dc491f44c7917611b4010861303e10e560d2809086930d246e642178de21bca0d2c5bb0e6503d610e90ea819704f40658d9b001a3694065c395034a085c81880f5019640c44c44217842e0e740d24217814203d40d2800d1bda097c2ee41a5872a085c01a80f50d762814263857919e6013481881a50d8a248c364869914ee078c81b807c842f131c07a86bb0af233cc818893b042d177635d857912ed131e05080f50d7615e42ee8ecb1a16373413684c68bbb02842ee895d0bce257c64845a78d16169a2f3c4250bbb3804650425391720f9c12944c7846e097c2e8893e846f378c11b8d44872b04f426383951111131e1ca8e0887d30fa46494395995a0e52201c4c71bca100c8f48426872b3c8c2ee8395137d17766d28395872a327407a85dd043a00b4875439581ea179c49541758fe63b6207ac39502ea03d4818813d07390f8e0678cde872b0e545098174872b03d40ba83951a1604f47659031001a0f8c13685e503fa24fc4a5825f0d6d0f8e00684151bfa379c0068d0b1b86033c6f5439d801a339a1cac175027a26fc0ba800d027a324c006896b1bd9094e12f85d322363ab439582151cc6020c01e8e86846b0e741ca82f082eb369444a80f504a600c43e08dcd02ea37f4818813d03fa0f8c4ae823512be37721efc3df23ce251a129c8951bfa03d47028d0b1b9a3b2c1298d43017a483470b42539a16373409e8dfd2062376c679841b04a527261728fec93433fdc6f1495d8842106467248959b4a327407a903119e61b462128e0a81f3048c4f740f5827a03e481d817b029637f40ba80f51b2e15b46db8dbb0da2349a2b6cd971b66) (ReplayFast.packedGroup 6 0x318a2b6c05922462074132875103162394460851109962bc42b6810c80cb108c02f812700c60e6c2d5812700c615a402f839b1a32022c03284ed09de36146c4844d080e19da032c12700c615a402f839b1a32022c20984870bce36146538025179e01922f3c243023610f4226844f08ae11cc85790f31fea43b42df867307ce12448d845ab8f3e0bfc63b457980760164045881d093312640d982e5003e008445d844a8adb3fb41f2456980be049c031839b09bb121c26cc0590116207424c87368983016446b881d011600ec06180210e6e042428f440b86ae0c1c0f6439ba32241cc16d848722460ebc23686130c1e20741b3808b0736160475d43af80b2022c1d7439b890e46448399123098e20740c982db0826118c45d846d06ce184c26c839b1c42352c27084c08737121c8c8907300b2448c16c82db0116108c206912d1e5a481420583e70782043449d839b085113668c8805920e60b6c23686130c0220741b388bb090e448c16c808b0846329c206912d1e5a481420583c1021a24ec284865112de25cc2a1896c898f0b6416d80590116047c1d7c3e5065b44b47a0863c83b3180420682cf02cb0cc42cc8920823f00ec2634087823e108c3cf881d0326059402c848708464644839914b074e28b40ec8dd1148a021c0c8832c83b317148df87cd0f8a1f9c3de807708c60eba043d1911ba2291404341659602077463b411f83b2047c40e83650326121c0b284130aea472224cc2eb0212112e1f285390a3618f2100c11b09ae103426c846720561acc4f3868d0b55047e24381d9038a063c01d80590116112c40e8193063e080401080bb0932374c3fd811f10de31ea08fc413023e43ba24cc08b00b200ec0108487038a063c68c843d01ba2c04891894f0516236a100c31f00b2346404583b707ca0d9c226820111bd113608d843d15fa3e8a225c487038a063c21188130931111622b846c87f300ec7cf8a3d218642ac07743eb85b60b6479641d980b2452c5169073074e121c0ec89db03222c04196c8e111be0cac19788dc83b307640af87b483b341cc24384230f6a021e0928059229628b41d382d905b6464401d881d00b2022c04381d91e5a00820ecc93111fe201442582510b423e7a043c8df065a07b447082510a120cbc47585990d0a112c206406383b21a0c0318d0b010e33341018cbc80c7017c09381d90d060fac20980630b8a333427791fd0f8e1f640dd82d519bd0fae0318039090e33f404c818d00c6104c24383eb088a1314226815307f233ea226c2450112046c21e845f08ae40ac84385a90b4a17ac7eb4445847a2cc21fcc3e3089e39a41f3883b19bd0fae11e8cc687c7172c3bb40638072104c7f98ecb0136052c1f180631ba5086622b844c83b307343418c60824f108c22283f9024e0ee402583eb0432342c2e28571082607642b48fdd04aa41643ba84dc8ad3033c6e84219824e11141fc81cd0846012c1dc85c50ae2104c10c8fdd04aa11dc7d6421987720fac2b64127884611141fc81cd1926049c4f2821921a9049e22281cd07f2324c04e824109ba1fcc74f80390136052c94f812689bb17142b884230e45049e20981270b8a104c27090dd06710fe6243842309ba012c2b48ff31d960fe4188456989ba07341f58423009615d42b4857507d60ee42e5856d83b232922b4cfdd04aa172c7ec42038226080a26ec1cd0ad2104c26e8c928ad339bc64944dd9fe6131611e8dd286230c443c04445801a1a0c67343ff9fe6324a1d8c3b106c905262e591c2808f052402382a90dde0ffa068c72d0f8e1cac3de80d087ff0ffc7138ff3195110ae9028059011600e4734809b076e1a2c40e43ff9a32022c02f8d8707fe441c39786fd0e6a05a42778e271c460fbc8848ef9089e1e64089843d20a10ffe883872d0f8e0fbc32e43f3822634e2023c48707e60ffc0238ca9081f448c132881d2322016404580391d963eac00f8021020a23fc1f28fed2315011e6548d0b1d9637b41dc840f0086033c0238d3487ff0fcc215919107fe32c47f98e3687ff32a46858ff31d96374c6ab83ff09b910ae1f9800d19363fcc6ff40d18822138423a80d087e70fbc1f9881d0326088c3e743f3801a2ca439786fd0f8620e48808dfa875f104427084c485fb0ee412c40fb8cc603ec769918a8293052417e8cfe86f7033c6ea42fd84d232a2160c2e9064d052601c82c11fe63b2c8e68fab02961bbc6e98063007e1c346a54063997e11dc01380bd02920ffc15d875b0eae018c39342c19b0e13bc67f84150c4a41ec1f387391cd21f645b74295819e2c0211ec477046f15d49248e9107fe1e5a109c245211e027c01b818c84070d940fac7290f31073620981cb8b96341a032d1090426441c39887650e663a443b88169004a15d411d8e4f04aa3ae40c981cd1ce2072c0328711058207d20eec5710b8a3c72090c0a32245032e20a87e0818319c4206407d809a0ebc0ee807c817f0134045909f1ec240ec3c3826b10f60dec10580d4816b02d46858035019616fc2fb80bf024208f414a8e8910c6045411b84530812080c1f482fd191231fc0608c5c85fb2a1c0068c9718be37b412f819f043a433214ac23d024202fc05a8d0b0a320bf405a8d0b017e04847918518847b094c11e42779d1639f4654423d817e02d46858519024302fc05a80cb0bee)) (q (ReplayFast.packedGroup 6 0x1bb41b841e78116046c68c843d1f4600e402c80db004207bc8a6417193d608bc2178559136d0476211807301ae077402c8487103a079c10c817113a217d44b887930239079e0c58751025a27644604171903a016468c808b00be11341b3811da4d20f92082c03900b2022c08e839b01ca103417281050c1a2d2208ec0590116126475c41059176007c01040d780e6035a072d09300b23464045826b05b208441a440d78846121c2c784c10a1604b44ec88ce80e7017c039803923220682039c48701ca01cc1f7810503f6016493384230b0217d42eb8d1900be035c6da867912a6162a06bc1770076022c27f83a503ce049408e81710d1e1a1c28e80a30e0e2bdc06b824d06ad05c61d284ff02ee23bc38241059b2e320c0828db280e7160421185f500e613b435d85d7090e0fbc6d98509222a22bc91787c4820b00944c340e581ca321c1d88dbe81cb121c08283ef02e203940fdcdb306ca1f1c39682a714ba2ca463240e580b2022c08d92671a32121c211805f043210f422689e7089e101c23980a301ca19cc349874702d6124421740e582ee168c2fb91bb09fe0d6c07281e682e3365c0b88adf020a0fbc0458d1900be086421e844d13ce113c2038473049216942d485bf0ce6125c3ef87db0e6a1f2c7b491b1191104160fd8d190116121c211805f07de0adc8919093075e041423686010c1e184c22380a3225a1034902822f046a083c0a582a70e5a1f1c40783651b7908d63498591202a03843f7420fa12608d416c82e5041e230c32b83c123761fba11ad09304d608d416b88c2856f017c1e541fb9b2e017c1f783cb056e07ea1e5c03b03410e6e01d857b1e820f9445d90a70041068602c8d190116448c40e88d70342453493482d906930f9445d820e82e305c469685cb069105c60b882a70e5a36cc3e38364869331948288d06854f3da464141fb9b5e1044270834918ca00943cd41dd89de357a0a4c01719aa005c3418db2808f1b046d94017808e005c04341439fb60ab208fc02d20b903461dc84770ae210143ac87d110021ebc29789b307a616e400384630d4e050a043c00d1865005e0238487002e034404e803908563fcc120809b07ce103c553814b0892021c34085d70805021e0438c5880071cb43aa800322090346023801700be034408f881d032605245f282a7180d05265ef844903b9034602f80170292047c68c808b090e00ec0fd8be5182e2b3c23b84ef01a20e6c62c85732412098c399872d089e22fc3e385d707950e6e10c844d0486279c7fa86731d35034600b8c5701a2446a0fdc149023e34640458423082607ec224839b03ba07121cdc219089a046c121843d13ce11cc8798ff521da113c2df867307ce124421341fb823e121c2bc41c597c61e7c5eb4149823e07146248bdf08923044209814917fa3c7c0fd41c5823e0e6c2248487038a346404583e317ca30bc23b8e9d18b2412421e43e38892121c0e28d190116108c209840b098a1e7c1f1440b88260864226811b087a11cc876844f07ce172c37d439b823e13720ecc79f1821048602c83ea823f121c8c89123103a064c0ec83af08c6047c60387a318ad047e8c8881d090e41cc08f912305b60ebc090808b046f11b41b3860f0c263aea090c413090e07648c8912320e60b6c1d78105103a064c1d382d900b2022c211839b048648141f382e308da0d9c307840d024215bc796802107820434284840b02963e443e2911483b3448c8399191098d047e40e819323220164045848703b22f9462b8f0b023e301a0ecc059229628b440e8193074e464423b84870826112c4ed819103b208dc2e282e3092a2f6c26dc80d17f9125634084950fba22fc30141d9890e448c16d83af08c620740c9808b05c607645fe87e91ba10766236836703b1112e8c880590116121c08f4237846e374a08fc2d905b6047c22543e3819e302a14ac6810a4a1ab200bcc49002e0a5468585cb182227845f74295802e3fcc2098295188d080621687c700cb3a2c72c401780be2f7c10080170b9601942778b3f17d101962438acf08263f7c2168001000a1f147318967245e2fd200bc4870402005c1f18acf0ad2062c2e58064889313bc608420187c6005c26d82430ad2112426f84ed18022c0c6258477101a19dc2f5885b0326101c77a820088930a042244569843207742768b03189619dc08685292055077620985cb005a077226dcc4710b22fba224c41302922f9a1f1c47705c6104c2e581dd085a001481087c485c7138462241dd889210b2093c57104c23eb40048fbe8127065c3b14017802e2f7c2098c011f421cac78f8c2880cb239c24384230bd620bc55688e4802f005c5ef81dd10b22faa00bcc470076121c03283c70792113c22f845717be136c093864913ce005c1f080931fda229439682d90f8e195c171911707c6172c43e8567116d0f8e2f58c4a824f121c26d83e318890196209848707ce2f7c26d85cb13a5018e01d8fb11f3d011e2438047024e018c0458065013a00e47f982412246207404d828d05160c7c07d80870b8a1b34550408788261312032c04700c6049c02f8065010d030633780c08737448c196c08b06590196211805f024e018c1cd85ab00ca018c093805f0bce13bc211805f024e018c2b48065073604b4243856c8bcf0e6c40e83650f8e1cb43aa8b290e12) (ReplayFast.packedGroup 6 0x2fbc02c8d19232241cc1f582db224620740638255032609c407d90cf0e663a4482c8f0b18ad03ee08f8bfc80ef311c03b8bef1892108c0ec407797be001403b8bf5180a01648c880b325ce315203bcbdf000a01dc5fb8c0700b2464405992e718ad01de5f7808b00b2464483980b305b608dc03b81fb1001030e05380c280d300ac0348fde81e7052c0ab8ad2818731241408bde80d3110462240058192119407980c301f604ec0af800502420712002cc59059631540348c150b9604a423c8575000a43d20e2cbf717e6089c5f4415f88b6057c5f7808b1a3210f20afc0c908ca316460a84130b960c0209dc45b15de2f8c5ea808b087a048207dc0c301e63d947768179188e2fbc0458d19202d030e07984230b0203ec09d85d702be3d9429180c908ca2fbc061814b0d5e274c2088c5682bf11ec2c08f650a460324232815f01164bdc206415f8d5e2fda09dcbd5038a2f9207dc58101e63d9444e8bef011601648398eb301660b6c758823707c903ce06484650846105407d80f317be057c0e7813b0296056c0a781571815073e064846508b60b4460891370601057e20a8c59182a445c0a7858282770b4c88b8c4881e703ec064846502f22274079813b02be0e84121869903ea45da0afc415019211941b481dc8277316462a85cb033e098494740f3913a05e47b2845b15de2f8c138852900c7149c0318f6b117603ca07dc415019211945ef8acb02761f1a06bc3551899032e51280a8814f032c00b80a701ae108c04e8ff3048203ec6e9815f1d9a3b1c058800d1a7a09a46ff415f9fe602741208dd3014237cc1dc804316c23b2c12c8d5081f70274120815f1d9a3b1c0e68ec701f602c4089800d025a232415d8dc2839b0b3c22c863881f7003469f80fb1a5d057e04e8241001a37d46e280fb972a492206bc0cb014e005c891809d1fe60a2406b8ecd1d8e04b43778af11ded035e7d59123013a0a3440e8345051609047f9826500b2022420780fb09b239b4064821901ae057c70d85d712e225444c2833512b2252c25d8362814f032c00b805f041e029c0e683ef1d8e00e47a589c5011233f46668ba3039e036427984e9167a340467d85eb056e0b420e7ccc119c6073c3cc426994f21e843a541cd84d20a9c34181cc854f00fc01c81830132229c713426980723d2c3418d86823b374c68e8af104460472053c2690d06029a134cff31c61083e10785b719fd083e1f7878d04071f1c0fdc1bb0a4a4a1a0e6cd4d0e8633fa0b8c1551ef9045e0bf83a109f243f2065c0cb0a3200340e68dec81b3172c06c40cb8196005c02f81fb0dde045c153820304d204840e685bb02e2079c40d41718846022c02c8d1902e2083c90283c505fe0d267f682c19d720bac777417188b2114c87c9023081a149c24d84a30942055c16081710b460b3c3ce84710f4e0a6447942699a32009402c808b084641cc891881d05b60e9c13483eb04aa064c063827105fe0f9c1a48f450e661dc41ae820f1b2a079c2388a430d961a946ac435d87f620346a64349804a108c209820f03ce417452142ffa40a3ac41e24203804a080a061c0590076116c7b28ebf01860f947588eb8818700ec22d8ebf1e02030c1f2420385961fec10142cb882649b2101c2031b290a9e02f8117194e0a9c0458d19022e0bfc09082cb19510bfe26f86dd0d2217ac15b880685970fbc63b8c6d0b96044c06c42c18d2217ac15b84b5142e4ac423e8b40856f116422990f92046149c7fd41219a320164045803b08b63d941dd85290a4e408c062802102420fe2153c2a7195109c6121869902fe09c2063c0590116114c063846d00420efc8c442a780be41cc1d3805922960a9c26f85cb194a139c1118cab0bd6198448b42a7a24609541f785cb085e1f1c745905884d300ec22d8f6502f2049422a8a17210d045e1348235022d083e1f3820e822f389c15382b7022e352a15bc08b08f6103497b8f64854f46440e68d9284d3329c11ac08b08f6103468c90f90af611ec68c80590116448c40e8f4107ca119c26590230d2e12ba061cf651392030a0fdcca3039a3872065c01700be08d4065826919f233fc1f78025082633f46ca865503ce07ea134c2690469032e11a82a7019608d2153c2ff19fd08d663086831951083e01286548407172c71341fb8b96178468641578d32090c1ee850f02ad07d6776845b1eca2c3c4018a170581055e0ab89fc83e33fbc165869306b9079e26f86910bd60ea47fd89df21f227c20eec45b02f23d9476780630a52149c7b580190c9d05c62d4864f2055055e25984b710f20ef43244149a04a388208ec0bd02ae0aec83440698e92388200bc017183a005c4df801700d2052206cc1f5085d035e01c80e701b2462c51e802080e707c451e853080d3108c03983ef03ba01a44e885f501ae04b46d989d90826215c21387c5245e35941018d2a81af01a44e8811d00e607741f780d71b2e0604117842f0f8e06ec0b88b4b17b105c621185f513a2088c4de415f903a448c02c808b09921e4c50040d793a207741f7842f0f8e1f6415e8db080d3047403980d703ba0fbc0af8db313b2104c21487c70f921bf40b88005001201a20b8c4130aea43420afc42303ba3464045848700be187410c843d089a365c4f3844f080e11cc0af84930fb61f2c0f38171045e144421785bf0b46))) (q (q (ReplayFast.packedGroup 6 0x2d44f280b118fe04346454105808e001404380790b96038c2098423016a02c4087883d0209043e002808700f2038c41541058846001405a80b118fe322c5a38c9881c700340238087000a038c03c85cb0826108c05a883d0161038e002803501c621cc0028047010e01e408240e3808e021c2e584130846001403c80b513ca041407183e7084e1f1c7458e7d05f63682082c423000a02d44f28b2b18fd025e5889248810f011c47b8087012d035e0238dec810f011c1ce800d01ae021c02382810209041e0838508820b108c00283ff0169035e02380d7020904365ba8b26820b02c4209800d0b9647f42d98d9a81cb452464940d7808e02c420980d70b9620f206bc047010e035c002914911f5035e002914905021462043c0470552011c444800d008e021c05880d71a162e5472c8e4f0632337206bc00d008e339c006804710b2324a043c08709de011c00680d71b4633bc33a8dfe81af00340238deb09de080c8da4087810e025e02382a8810f172c0238087013a090420984ef001a10b43e387d90376025c67682d519b9025e20984ef0401021e023841309de10b43e38e8b001a20f462f82610502426464c4047827a001606b80e5000a104c04b4005810e0394002804714320432072c10f001a035c61981050009021e07280d7010d048612d921f1ce50396072810d000a1884023410d81ae2fba072c0d717be0394086410f81ae3122086c0d71892001402391850f9a1f9c3e381bb0826177c739825d234e151c7a140e5808e16041f389b881af1bbc023406b826a11842bf84430819011e006806b008e30ca035c047021a0aa2023c04700d6035a069c0bd01a5035e624800517de174c20a9005114e16cc296803d1fa6461204bc41517ed011e023806b188d011e0238023000a09d401c80591a32022c7d5912311ae027407290c5012e462a023c02300d6311c06b8047046a108c02c800504ea04840e7869900b205fc75980592126043c1f2874d08d9048606b823500b2001413a81cf01ae011c02c812103564812090c3e720ca057c0908156808f08d468c808b0076029c02340d78276035c0af8bdf22361cb43e3842d0822311209dc15f2246095409081a102d604ea0d0d12304aa0484045811b02be346410c90ed02d70f9c002821d1e8504ee9028eb10275055e5ef92bf13a504ee1e28fd1225904860af800508263c945f24105a0060482079c225027501ae1f7800500d6179400286150ccd01ce12d825d19fd01be3228d6280d701ac039806f172e0012037c06b000a01bc0398275084632b410d822f02ae142c488406f80e64644035800504ea1fec10d85e501e61f2437e806f0aee2bc2079d23b1b0902e613a824d04361bfa039c06b000a448c12a85e51d56329a035c02300d605ac00282750342016468c808b00e603cc1f288bb020a43e4229840d08da0d9c84980b8820b00e402c808b0042462c0e582c1147903ce68c831b034200e402c808b076e0084082918b21f203cc20641059d620d22039c00504ea08bc10d84230342142c409810500e604b44cb811f823e3532039c03904ea06846be83e700b2346404591850f9a1f9c0ec83e51176008403983eb05d60b9410582f483b3174c93e4105820a068601c81a0839f02cc89188d70fa9072e1e690a9004106ae68c808b014e108c00282752246043e7a0912d1d6208442ff901d04d60de412482d706e61a640bf88c280d705ac8c8803908463464011800504ea086c117806b16be179470e8b8d173e0c6c33f90f9039a04b427b85f7076628dc50f899d144e03345a78d1e80d705ac0028275045e086c8c880390046072c1f785e5039e1f1c3e687c90eaa3bfc38b86fd00de043c1438283070a095475c8193035600a4035800723521c2468f41ab835606b4045811b00b23464226843d1f46133c1f2852d076e14d42b5802105e2193406e8316839f39ec6c341cb800a05ac891821b011634640118255013a174c20990c511e23d0a0e2c2250fc505ae0868005224609540af8eab1951057e2f280048243104c2e981210cb1055e2358e208277009c308412984ea086c117891682430f9c32f411f8226361a04bc0591a32022c04b9123103a453446b90b111fe0b64332410d96be0012083c24303e21a4c2f581070219040e121822881af0b8c06b40fb8632065c5d0873921e2001c5ad823e81b3424c39b40c384ce44aa03bc17f04a1011e02c881d0e6e042428f8fc6802f11d43dd4005800a307403b8047000a005c4df80391e9a346407d80c3045e36c45cf831b039a27640968db31b2e0fbc11180d9132a27e415d8d28818703ec01c8d191e9a108c02f8b8d1b622e7c18d867f1b2e07344ec812d09ee17dc0b583b32496030a07dcdb30072108c2c089d10bea08bc7a68d8b13b204b4111899c81e72f2c16d82e70206263203bc00500ed029e8718eec80ef36cc20981cb1905011e0028cd5000a011a00bc005002e36b2002c0a7000a021a034c2bf1eb500160028017014e310c03b80691fe6311a063c1970ffd030e4d189a706562692034c039138a030c6178c070a4a01a2061c57118020e2c2928b23163d01de0028017014e3b1c621406996462d2a002c05f002e029c62180c300ee031c5f78bdf189208d4211800501e603ec20985cb00d103ee209846513a9031e03b8bdf000a) (ReplayFast.packedGroup 6 0x8fe5c38738846b1d1421a42198bd240fa0f3c10b0889057e2f49282823b14a422f8f9e820f079c1ca823e801b05dc1d08033001a041c07c40d78a0610ea069c0d500e2054204bc38704fd01f6014803f04364062038c07d00e2034c04b81a919ce1d3c5f740d381c6335481d8f89153e220c0a58187197a113c29180d319bd021e20c895e80e301f401c8071010e025c0d48b9f01ae097c2e6873d185230cc1c3916081af30743a78d9a812f08bc14b826d050e240a043c071010e06a404b8047043a311c6f580291d45025e6d88c1d09a6366a043c22f052e17d448b8ec70b8208d2038c2b302be00e41598b9f08420a0c09d8ec704be173410e82110ece058c003807080fb3fcc043807d01c62fbc67e81a909a6339a03ec031138a3b1c03e80d7021e0a0c2928096810f04740439147028e06a41c582191a9609a462342198432134c1348d3884332234619408784523b1c01c89c5050639643bc8e530a4a28a40438218846b08fc3a18234823b00c44e2838b084215d407d407d9d8e00c475089c520762da41fb8a9f110601f415384ad157610ec19285ef05323abc08e415182a2328a168c3e11eda003c8cd42cd8bd21e5202dc2eb0a72016a160c6bf14d2375a0cac25f1d4a41fc5734151820a03540ca82c080cb019439c40fb82a203ea160cc6105822f7c652803f044600a43f68efd0e760f9c37e8eed175a08e2165c5ef0a010b0616082c587e24682160cbdf0e9e324a0cac195057f406c6414047843a173402380011edd011e10e825f0b9a011a0cac19518c10ade27a8a3a832b041406a842104c2065464991e3162e14b42df91f4832b01244468ca7256632940ce8194855313d47a4871314750a9e73484a91f5505ae0b584d6800b00144f64297800a14ca143c00515650a0e0028dcc84ef00145d44265800a2eaa11fc005187d08de0028d7e846b00146a14229800a3822113c0051c0d08660028bfe842300146a0420f800a382a101c005188108060028e0c83f700146ed41f7800a303a0fac0051879079e0028c1a821f001465d40f3800a33da071c00519e5035e0028cf481ab035c0718d8080ff01fc8f380d481c7079c06b8ca31d96077407183e703ce035c0798ca323f233e4087825f1d96342c39e8c03189a458c615410f81c6035c6518ecb07ce043c18840f381c6035c0f38ca31d96073c0798cf90b9a3b2c0e78031153e189c29b803d1ede040e1f382150ace154c042921312f903ce06b81e7021e01ea071c0d703ce040c6518ecb03ba3b2c07181f5186a34ec67480f31b3907d66d6884519f1038e7f98de701c6386a081c1e70206035c81d814b1d96073c5b68627036200f42978d3b19d22b346f841b191060fdc8f089628207328c06bc1e7020631dc06b81b103ea06a46b941f587da30420d8cec72076061c1f391a10362357c666825f1a2e360c8b18d6a836340ec0c391a11d8e474c8a48a83153e220c25684a9157610ec19285ef0532483c08ec6b111e5035e06b81a918ed035e63b8ec7036231dc66680d7023a303468980f31ab504764228d5e81af00e44e2908f023a332406b8cce823b35cc06b8049023a30520d8c3f716d206c445641039d9a040a086d1f10f6e1d0484a4103820604346308bdf19063ea413b8738821b3cbc0f3410383ce25147e58c930a06040c2f6810d0875079e0028e05000a35ec0f2cecd0209011e14180470f0907763d4812b036d07665b68824839f0224018805307ea0f7a0e5c5ef1e3506de722805d0072466c0d5cfd10c9506a601c8a971f5506861be83231c7905ae13784d482bf40ec54f83f709522a420abc0051c0904ee0028da4827300146bd410f821e36747f98c94821f0ee46518ff319ae35846938049053a0a5c6cb410d87ee2f7c630835300ca1eba082c0051939038e07183ed188501ee1fb807a81af170406b4103994e3ad463040e39d6a134c5f840d789a610641c78be8808f1dac2a5400d874207940bb8123035204e400c81f6800b011c154800d000902fe02680b3035a3acc43d92eb04d502c6121869900f23f041d0817f06c202c417782dd05d217ec0db81e5059902c6121869900f21c84138845901ad01f681382cf08b24602002c047000a008e80d8d9a800b02fc023800500fa01e48a480e31dda0f9c01187530162041420982c5018e317a011c07d08b6011c2c080230d32090c0c284b5173a21e2071c0bf00fa011c0818413000a01e48a485cb01c60a046734103821a001403c86990486043c058817f074245ec1af8edf0c5e0b64081410f8b960414002914900f2043c6498861101232e2087c3e91012339a086c5cb000a3cec1f3810c81c731a46458c5f01c600bc15d8261010e47d43bc854706390436002914900f204343e391b0821b1cb4745911b01c5041600291490b02008c22e81e71925038e72c8c5e817f02fc03e82b3008e37ac29287d31925035e1d0817f22f61d844338bf9059902fe0238deb008e001403c80bf19262e5472c8ce6817f2cd40028f3b07ce4b82043cb111cb101f600680471bce003406b800d01c6104c0238423000a021c03c80b50162172c03e883d021901f60028105008e021c03c85cb01c6104c21180b5006a02fc04e8fab00fa3eac0a58423000a02d4285809d13ca02c441f89550b3a0ce46e883871b3d043600285cb0846)) (q (ReplayFast.packedGroup 6 0x3fc7a841a58ae217044ff4171a04a388a0b6c3f11b3503fe1f380f10161032e36080b1816203fc1fb80cb086e02c2086cb1702be483c44185cd23c20492065c0b101fe032c086813182be483c2f691f9027a220c54f91e10b36122c80d81451b3636d4354852f12d226044be86d524a2255a092c94d1306153c4bd410d816203fc06583f702be38ac09e8ded0092106c54f844f16da388c0868db30bda035c21d88551c39043612d821d0bf103fe62480ff0162032c015810d1852307408bc16d1ff104362f68b1b0f523114619838b07724a8462180d707ce0432083c5ed104103fe06580b1014203fc12185ed167620841028ed104e503fe60e8425189102c60fa820f019602d407f813d04ea017c058810681ff04f40fd82a7050602d415d80c903fa04f40fd852f04ca03fc1f391f10f5e1dac35240ff806a09d402f88751e760b5c294897f0cae2ad42b08ab0819700ac08b8125019604c40fa80ff040205c414185c114e61cac3d685711a2a148c79d813d07ce47c40fd4171820e0eb40bf8505259a3a2408a88630d2a07a4909847f026f443438140ff8ae21aec2e18aa305060e840b88a9502ae05fc0d284a7026e07a413785f101fd069655182830b8605fc3b082270d520b8a0b8c5c30ae24604291823a8263045c1144125841e045e08b812518920fdc5b68a9f03b2388c227848b1bda3d4470e816f08ea258413184bf1051045e08b81f1188d045e0928131034a307408b8eb5068d045e7a8811682630fdc098412587ce04940b88203026315c406481311106148c06b85bf0477055466c420382e207c60ec8deb16da38841308155067d05c671388830a4607c406b85bf02e107c60ec8ded16da388c0158e1d02de11d41e841e59c661ff20a2cb6d1b5d04961f38f5107ce045c6248c47034a307208bcc432516312462385711896170c54a4107a3b6055a065c0b5020e080a053c27b0546365a034c02d0a4a032c04a404b81c6083c1ef807903ea05140028229009604e43cf91471d8e08ec141404b80960a0c8a38105022e089c2b8806903f60ee40538faf0421029e20e8f6508b6148c7448479215a170c1004069a28e041408b822704ee41cc40e81931e160844161812508b6298a025c06903c900160a283df041e029c02581fb03e200148a38104800b099434c824300b204e403c81f5011609dc1dd887904220014206816121f23da425787310166137c3b2908c83e304e403c81f5050607c40828ec7047709a410841f180f20c340fa40a7828a0f7c05381170742090c34c817f06c240340f882b50d860802053c3df00f207d40a2827704ca083c141823b03f60ee402180a704b2084211dc27704ca464411392d900c608420a2c3df00f207d410781451fe608a411d804b03f6448c1e1c25521321de4729835c8477055c11d836b9a160a0a11dc0cf0efe10741f0414587be01e40fa802902ae083c08281450452057423b80950e661cac748901f2132485c0fd414582ae0f7c03c81f50116083c11d81390096441c0fd873300b23a4482c82551d72064c883872f0dfa1cac72f816908ee1d8c0a282110176001c01d80210786479a11dc15707be01e40fa8029041e15d4034828306d608447d087330e563a4411d82551fba448c113878b03f50dae12181770aea01e40fa815d08ee025442e87bb0e560dac1f0c1fb2322089a076c1831dda116c1f380ec87bf083c80d813a812300947e68090814f022c05343dd844630721edc3db1abd05d623a817487b736b479b8dae87ab115c1e3439b98020e6c619429598860a5460043d38a4639121e8c3b90836085a116d17d1b5d020e2368e4105b608b404141758baa429433c8174879708744da43c387ce3a4a12bcf9504ad039645580e487370f5477142578fe60e6a0a6c0bd029a065c12b43958ae60e52138c4fd0865018e08e889d08b63d940bc827100c5079e01d83f11f3a01748f381e687831e9c757918a877f076405a43b78f4e3abc8ab43b18ae619e42ea8f2080db1494111806c875f05dc89a43a983f2205c7d9439d8d3e1afa1cdc6790baa16121cac5d515290e3e81d8183104d0dce1fa91e706e50e162f68e4c86d3110c1b4437d9242375a1bccb4508190dce95b83db23c50da68c985cf08c10d9e4418a9f0a5211821b2c3b3109501ae7e8806a847300fc10d848f04710d8e07d828286bf13d423d846f24010d762928a2886ab0c6438a42ff828e0bfa1a4c1471cd90c4697b918a80ff40ec01b808907ea014c03f4237846e171c0908523110a0c421a2c0391c8a06dc8cd85290c2e1182085c03b07e2466c02e87a923ce19241e48457021604ac4f38fe0867317044bd43358072022472283f1233601748f384570216279c236424f8bde093a065ce57069d0006210826113c6000406541c384c2070c904432b8486169a192c3f10c920f141e490f909360044206432387863f4455e8e43145d06ae1f8919b03560f22081c103010a2454909854f12310c7681382cf0c76462a18dd0d10e7243c2188c237111a24ba180c3d113990bfe8a4807a82f705ec8a242fb96ba1a043fc42f58ae222ca076c02901d904a60308128824f108409342ef80c22762171c4210b790b8657f815685a30fc416842d58832256a169c2d905c10a9e210838e852f0f9c8d040d18b820342143c6630d35) (q (ReplayFast.packedGroup 6 0x40146af4075800e011c7f98039090e028476581190a6e027413680750b9a097c39e8aa50bd216742cf8883155230a433e8c4a80eb365c12c8d248047011c003848700ea3fcc04c8ecb068a008a04ccb6716ca35cc19a81b6812701fc0e740859d96051c6af4075808e001c2438deb1772361476581b6809f1f5c3f9858d0e3a1fda023c001009e31dc03a8ca5033a11d40238ca9024e329a03ac0070002011c6548421194e15c41308e591d223a7c39f87f31d7a4a6c5ef8cab07ee220c127852310ee320a027c001008e32a42108ca70ae2001c0278bdf07ee2db44128883194a324c29184750fa21e2c40087f30b1a32ac9458c8304be14bc17a404f800e00040238ca71952013c652847500ea10d41f8806280eb00046528ca9084215c426f85071956170c35481a51926017416884630a5a130a031c6351925013e00391f9000e00fc00080471952329c1f383f1192611dc4d940478002013c02382be809f00046544047800232a41308007008e10847414047800200fc02480e517bd001e00380010209002e2b880fe800f083c210800700160a7411e8282801708a4003836b041e002621080ce800f001c02384871cd9001e09c8009000e083a004c04f0451001e00380090842002c003404f806e011c30e914901320a0c0a581f5027200fc107842104c202a439c87550d11011e023820f0842013c0318229027218742ba836280c704ec023820f016a08a40fa861d1f5208fc141404f8276013c05a820f0842187c0fa404f841e04ec2b8825f0842013c107813b0b8e160411b861503ed001e23b857108420c6c03a80070eba4ab2023c13b041e097c03180470506028409c838704220aec1368937170624ca031c0b500c600fc0fa40638276083c0328e86808f018c09c8047053a08a2031c20f0276084405e8197255a39747c740478276011c107404f809e0024005c00b1e11013e0cb90d10155007612d8e6b0e761ec4024841b070e2c148b085650bb500061408000801b0fc40314001810a37b40008d4d009e0094107800d1b6600742f685ef1c4e38ac7db802b8762387200ec20f010a1ea46f6400d84ea02146f6801d00023534006802b041e0fc43d4810b04690216295804e80c700ec1ea90ec809f3124006c00d009e083c00e8bbd0002353413a805f00c6361c04288ab1bda106c024802d0162165404940b1801a083c0008f891a99021600680631b0e389c2b9800d0002083c6a6888307ee3e242918e1d24121ccc21b88bf1f69018e027800d041e00046a692891bda0ee40318e270ae6220c1fb8f8916da148c9458e1d1c46095c7154063801a083c02785ed000235340168a9f07ee3e24227843b1c3a137c38f400d809e09d402f8001010a084413280b104a607ec446822900c600340ab838b02e6477440c40b1810a031c09c4085810a00cc441852307ee00b472c87791ca607e410a8081007a2132042c001006a220c46590811a7101462448068809f013c028820f010a2db471140858002013c0288db3010a35345de8bbb003a165471140858002361c6a68f891106148c7138e1d24121ccc39588bf1cc6397c43b83fd1c910146027800100a2109402f8daf16fe04ec6928d5f1f1206d46d68595038636c2028c04f016a051406581e516da3882027c001097202c40788d2507ee220c54f8f890a46113c6d683db08ea0efc09188471b36122c027808500a208246d980f91b6204c40af8f631b6903e66d980011a4a2dfc02f901f0fe616340fe8db51542141c1cc80f881e302c4289888281970fdc098810c8163107c107813b04be04f40fd85cd043a01243b3402b850231240008d4d041e00740f380f11bd900060d786c1000205c40d74001819600041f891a1005606bc08980c9024a02c409681ab0363088c11788c48357000406480cb07e200ac0b080b1011a09d4127805f00ba0edc0d5846708d2003c4e081f1036208048ab8fd11c86062c46c4201957614547f6906b05ca1acc0c588e883e3017423383f104ea017c0d5800f08d2270400886490bda279c1919156836338ac2d68e28835f049462480cb00020fc401581af166e31120d7c1251892032c8d091db1885049609280cb00020fd48d08001104a032a092c2810056000406592b708c60fd40648e1d0cb6388c233836708a1040e27581ae805702c41408d86800302c40008d870d8202c40008c110056220c065402b8002032c058802b0bba357c6c383f7153e00d44bf852f0362040c894897d0b5a15846c285ed024900ae00080b11ae5000606580b101920004100802b007a01241a38de918660674441803512fe02045ee912911ea23e42a788fc805721340f840018056032c14b8000829342146f54001a022032c015814916d213d423d81f10192000486583e70735000606585ed0002311a100c1f1084200fc1008f790151080613081f083fb15c474040939c3a188c711402b8056024c6f3402b8056411a078c3ed01e107c601590471bd905260158149208e366a0a4c02b032e096c1b740ff8b860e5a065c281041d02c6065820f01fe02c40f891f9029202c407f91f9000205c20f8c1f103fa1cac73180ff01620804428822c840307c40fe872b1cc602c47d4817083e307f43998eff03e203fc1388b1b0b7e080410e91fe840336b48ed8db283fb05547b480b083e3) (ReplayFast.packedGroup 6 0x2b4042826d1f561e04548822f0b3a07844684093848e02b404980cb010a0fdc0af80e581ca097419d4085848e02b4042809300ca049c065838704ba39f474f87830b9a3c1a093c0ad0126021c07840e5810e03b2065c08701f102ae243808d0195021603280e31cfa3a7c3c1825d043609fc0918247070e03ea03dc01d00e301c40cf90b5025e01c6032807b00e206e4055407b80e201ec243812701ca0212093c3490249039603886810ae203942e0858881cb01c449487f280f7039409180bd00e201ec0ac8d0b241a049a0acc07102b206a423b84870c6a342c0d582fb089e00e48cd81308357034c0db80f881cb06a40388477090e01ec072863503ba04ea0d4cecb024501c604680d500e200220a0c2d501e101ee0a0807b0245050603081a9015a0fdc0d581410f0106ae056848705fe019203dc0ad006216047658f4b00f506a60388046833f07fc1f883f7038a04e20cec7a701c2418a05ac0b503e9065e31b8718832b1eac1a541838ae6447c301400180022e8a0c0c00105f105f6000876e82e300045fa416380022fda0abc00119d905460008cc2829b000465a4149800232da0a2c00119dd04f60008ce28277000465c413980022fb2098c00119cd049e0008bea824b0004662412380023332090c00118c104660008cc0821f0004087410d800232f2085c00119b504160008d0c8207000466840ff800233fa079c00101e503ee0008cde81f3000466e40f5800233aa078c001199103b60008cf081cb00045f340e380022fba069c001165d033e0008b3c818f000459c4081809a01e41bf887b0101028e33880a2816b02b403c83de8163176407a40ad8002038a050c00119f5025e0008cfc80cf0004680404b809601960008cd480972dfc1c94047a03636b400081bc807f000480d81bd183d009e12e891e803b00040254009800233e2003c0090819000600380010216031c70e4001800e000405080d301fe0224013801d0b02083c71184f5007e36cc0a38439228e25e46a685bf15420aa4715817d0a4a0cf46c3403f84ea083c0138e2301fe022423d840d0ade00fc0c1817d030e361c6ea80cf039e37b420d80fa807f083c0138e2301fe3d2481d8c4908b600e47a5811f0471009e20f8027007e011c07f8065033e3c1439c873b0ed61bf40764065807e011c00e80070c163872023c027000e000405082e1021a03fc0138001000e0b840a380e51b6500fe0138007000200fc17080ff030603c40a3903b183900fe013841f000e03fc765803f188638746c0903b033a06040588dce807f03e47c480e51891009e013800700020284069802701f203fc01f81a91bd900fe23c802701fe04140a68096804f042c07f80f9000e019401382ff1885009e03280f9007e17bc07f8105004e02b405a403f820a011c01f802702261fb439d86fd0446019a056c2750296058c04f82411541011e08280ff01f2019402382750159011e00e80071c6a31445118dd90baa011a056c0ad1446073c00e8007020622346fb4103803a13ac35485c30dc62a82056c105083e001c0818c5280cb001c70e801d000e36b430580ad000e307c032862a815b03e407f81cf00ca0674003862b015a3672058c38701610436069820e820b001c6a380e51a9902c600e825f16b101f61ec8330803b03fc03e8105055e04340dc80f9000e000405080d31baa02c48a4838f1b6600746f640b1820a03fc03e82af000e028400080d31baa3b1c6a682bb021a06e407c812d1892033c08f82450bda02c4464410d80fa001c00080a101a601f407f80979d9a361a03ec07d020a03fc07c80070002028462191490f7236b4136825b1b9e387473e80d51d223a7c0dc83870e7e1e0c49b82850c560ecc2df8f8d1c3101f6086810b020a03fc003811904be01f47d481130e7e3bfc04b8d470c3a373a08cc0ff020a3fcc0038dac821b001c70e410b800e3874050800700020352082c0070002028470d80d31c4d03fe00380010142054465440f9800e055c078c20f01cb001c050800101a5033e6c38c491baa35340e48db2819701c406a40b5807e19ec08983e7254a0d0203fc52f186d01d62b885c10c7d011e292833c801322f403a84d4800f00240038047016a032c0678c4900fe1fc46f683551ba9033e05a80cf1c4e001c02380cb028e36cc10d802918b60ea41e98dec819f011c00380cb016a051c6d98bbb177a0cd41588dec8197002406580b51892353408980cf047236ca067c0090372011c05580068197011c00381cf016a002423b8d4d029a37b205ac0c7001102c68e582c706060a92055c4870691025e10d80968153183c2418075155e135203ac4831d090126309857f0901008e6a58e270292311a004c007008e121c01180090092361c1a481951abd0126023841b00ea01241f380390792148c1a787f3013311dc80f4075808e342c1bd4049808e01247c58aeb0f5e097c0dd80750d0202166858aa080eb170491c40098046011c00384870012361c5b28d730b8239140db852302420212004c0470072001c2438ecb023207746f680091b85008e0118e2700ea008c6c38047000e121c76583451bd901d601180490772361c02380391d9604646a682591ba9008e01183b9009201d46c280471a16374c76582591a9501d6297804907720f3c21080471fe601d46af85cd1fe6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc0d3843507e203fc23b80f9012d01de0d381c91636025c0e484fd086a0fc481f85bf01a6069c0bd8121004a01cc23b815d00ee19e48db80fe80ef041431a80ec80e7072403b8101034e01cc0908115004e072c3be407380e6069c0568077034e034c0324073820207245b4807301e7069c071407381e6069c04b81a70bb201cc75540f3820211ec03b81a71d4e3f040bc816b01e60a0c08b810e82d7086403b4101834e0022069c5ef207d01de0d38009034e01dc766812080ef07240d081bf038613e40e481a101a6023423d819d039e05ac03b848d1f9604020e7c077056d06760e49125053213e40ce81a1034e07ac0e788b100cd073e137879100cd070e27c819d034e222c44380670dbe1b1c77588810dce223a0dfc1a101a6023412688368343034c0e484f923f204f61f8804988f6001c05480490385042e0d3809681a707247e081e7034e034c0d0810b0236041409e86b306320ddc0ee410b9f82069c07d81c909f2069c7478fc103ce034c082810b07120c6444b887f116a44920d0c0d303923f040f384f91d1e069c90081a1027a0414085838910460c640e988968343034c0e48fc103ce13e423d81a7020a04f418c815b03ba079413c897481a73f040e484f91d1e069c13681bf0236034c0d081ce81a711ec0df840d1f8213e474781a71b2e375c2e8825d01a6296c52b90c1056e297c0ce81e50da61b6454c40d381a611ec79e85930b2e166487c9120839f072427c8e8f034e09b40f48db50632056c12e8117039e271a0f4c1c908f613e474781a704da06fc206831902b607740f292950b32270a0f2c47b03a648041bb8a3883bb11ec27c81dd14da29ac37086d914de430453841dd839211ec2068593207d06fe7e084f91d1e069c0ee80fb03ce3a3c18c81e510fe22640f48897037e167c89241e98dc21b6444d8ec1113d079e18f8e4b2401079612e838911223b9c44941dd9bae36d40ad825d022e217c0e7c17902a107260d380ac83873dc41af82e70d65069e00e8631034e13fc8c890b11fba070c18483811ee5070e0d382071fba070c13541c587ce31244d98346838713fc4fa801c837b006c65641b3861642f453441af8cf205fa0d6c5ed065503de07b807102c503de0138170802b00540718a550c62311200ac01501c60f5c52a81b3035a02146148c4b1866312407b83b9032f419c3eb40159606038c0459125035a0f5c50185ed0256140c0cb81bd080e11fc23e9087079a003c00a80b30a423dac80781af24f230020dec08b218212ba0d7c1930d2e12bc239880c832f022c22c8453032e408c0d78520836f17a489241b3836606dc0c08c24836f038c0d984b9011629542388c4b183a1aa42e482430bda2a3a0d9c1b3036e02140d6815d03773fe462441b78a0627720d9c1b301c506d66258c4915ca30ca0d9c4b90812295423883d71406295413a8c4b189230cc354852f045e087452341ad80362f7a0d5c2eb00aa10fa0d4c52f067106562978ad4830706b48a940378fe200dc0a38f2a82ff3c6476c41378bd23e3209ac6b3035a0652027c475203e013a093c09700e203fa07cc0250c6a261c07c40d98632060a065c17f0a0617cc4a08863218e0e9423f80cb026e07a2065c17f0df207b475b92131d11020616c843e80370074093918b013a00e404d80a70652022400d80810b2617a420684a3088604d4065818c8103022401c809b013a049c8c5801b0102029c194831d164a10e425481aa810316642cf84ad06d2103200dc039004e026c093918b01ce115c08e8ecb014e0ca40448b2507ae3fcc04080d90036015c29e80e50a420ba416f83750c32198c4254081824e462c01c80270136036c073811d1d961e041eb809d01023fcc0538329011206a421c859f0bd20d920d7c01b03de10fa0d4c11b045e10c427d865114b2168c2bd820d0fdd049e013809d0072026c0a58ff3010208bc05383290112165c2d0859d081a10e424f81af1d962c940da81271f1a13241d980b704aa06ca093c027035e3b2c044809d0b2e10342ce843708720ef401c809b093e14a40408ff3014e0ca428680d90352006402b80b701ca439c16b8126836b148c6d68c1d145230ec3b441b3843a06cc483832f123506ce5108a2b06662c820d7c0a706520c74044809d0b2e10342ce84390072026c24f85a1164a06ae0c681e11095029e01c8873050602040538dd7004e17a47c68f1b1fe6157c1178d97035208ac05b8a3f04f506a601385e91f1a0b3478d80810072027404d8ff3011206a410380b304d642ec00c82d7230e0e040c6811d0592195c077870108ae16641bc41a9a12602bc39b40818072009c7aa8f6107ee0202053cdd5004e0a0c7f9855f045e1aec6cb80890ba206a46e8811b0c620ecc1e081ab0db62b1405341ab8d76009c1e08089023602742c9859f0b3a10343c0843103e62b1426880b68353009c7f98d970ba20a0c2af822f0d76342404e808909721aa42388a4d0b3a280c8c58a41148e1e9c2a18a5081b30364759419f9636084a0cac381016d04be2e4812e82b3348468f8ae51a2504be5268a490d7a292a093c2c901dd039621f805503661512065c0270c621212042c04718a1009e07f8ff3010a0194136802681270c640ca9248810b019404281b9011a0354056808514aa091c04980ad07e2039406540938126) (ReplayFast.packedGroup 6 0x244090802700e2055a048c0f1027602b40248a9f089e21a2025c011009602b402481d90261012e00080088023004422783b9015a000400480ff021a012423a83f70096025c013812102de065c2498e6109c6048c0af8066809702b4038812117320442008c0ad00022a7c03d400181fe00040558120800302b404a804b104a024409680990016000407f80a3002216b404b40a38362002a04cc0910245012e04881230096002c07f8131210a0432025c131012a02b454f848b110602448f08123021a03fc055812102c214bc05688830a462a7c22c845307ee031c06792c3012e43e4843804b01f60b3c15d8a6506021674254843a809702b40d680870095024607f8099012204c403280ad0a060fc421985bf077e18540054091812203fc04c810d090e06e406a852f079e02b403285cd03ae002c44191e1015a140c441852301ae028c0db859b0b3a483c0338a8915021b4c54540a3890e06e406a80ad012e032c2b88d1501f5024607f80990372121c05683f701aa0244005409981323cbc0564099815a140c04a80a30bde026489e8eb70dca1d7a04cc0ad012a026405185ef00ce16fc28180b1124a0a64427800b01fe3b3409080250ce6025c2b88f2081631c6c37a8470814744940564099815a140c747404b809602b204ac0ad16d20212044c52522160d7202eca9b0231016e35f88a30d69004600880ff0112002a008c5ed04ea021407f800b07e2017c068864905960c9416885290a4e2294757805d1ed6016c3218fe12336004480a8067044604ba042c08500f502460eb8064810b002c07f808501131d3c0984085858a02b203dc00900930124090800d0b5a03fa006c00b0092048407f807b001603fc0068475003a1eec04283f10261021604b8851003901ee0488064801b025c024812101fe002c03d800d014201cc1a987af0e5a441c091400d801a03d203dc3cf00160034050404981fe01ec0138096808f1394904872b0e62397c3b28640805f17f4960400b805e2f7c00588490129002e0058c1c802b0fc4599400b802a311c07181f507ae31240248c451866002c02384750fa220043d781f5083a15c407185c10a5e2b9c2dc82550d523acc01e8f8b07ce10dc2f78c4a801700bc5ef80e3011202c400a80850be20604149828d0092037c12a85bf01320f5c0518c4b11aa19cc76c87f30f7e002c5738c368147194c07087a7140a3f3c257800f08e6028c059835914d2064c26d4099811202c400a808503020a4414680492526026406f8c4b188a1aa45088a930ace29ea04cceaf0f4e0f12044c181009231140588c4b0112038c8918c32811302d460884eb0d52012407180b1010a448c045847114060264759800f002a14bc04492931dda0f1c60084a902c227da05ac0e31d6600f40fa80491ea2311423c81c481631db40fa408583ea012462280e308720b4c3b6804907ae133429e81b48093038c02480b480ff0304193404987ae0054045803f00fe021404a802f01622f7c62485c3009102c621c84fb1895025600a8c4680ff0054045803f188e17bc042802f17be16fc625804982ba06ba01fc76d09ea0122016c2d30d26090c33b83a32556463c2be823106263e9a00ac09901c607d403f8c1d05a631242f683d7002a00fc0ae802d0162025439987351d22034c1218c2708ee0ab2069d2d3053d01fe00a8c49007e05747fc4015989201fc60e8015182202640a78ff880ff02c41c581f50bda038c1698243053e095434c83850eda3a3c89d8181086e13d400a8c1120b21dec3ac83bd07ae4ac403f81850cda300200ac01503e902c605881f481a30fc421940b181c6026405880d1256602149038c3b0e550346058801501a101fe7128c57186e01fc2e4841923e903466228c110cd60602058c099002a30440b381bb183902660178bde81131aa40ca402f8162034c017809d0b02090404c402f816a00e404d8581011200bc21c84a9093e0c44206402f81c63b3460880b501a61db401c809b030e3b1c0e68089164a00bc068809d0b7e0a6407683cd0a46312c19e8c0081db12b442540d3805e3072068caa71b2d02666218c47013230a2017c02f0163006c623402f81a21fc4600802f0161034600d89488133034460e818101322f7c0b986810b8205fa068c5d901b1026634080990fba22fc0688c1d0bb23b62068c48703ea051c14a409983ea038c15e84df087216fc3408ed918761fca03bc00d00ee038c00e88ab026101de006801d004e0484039812300ca038c07f813107ea465454d8066801b02640308027090e017c00e8131001a088c03b400d803a0fc48ca83b700ba119c32480730bda07c408e800d205606b408d81d1031e21ac432856110d902660308275044a0074098807787e219243d4805d045e4654485812b08ce20cc1db89e71232156c48940738392069c03b8121207e16fc685807301f6009c06c809680ef07245b68077002a034c6f081a7026207245b68077002a034c0d384fd07e210cc2df861501fd01de08581a701fe034403b81a700ca02640e4807309fa0fc421985bf02ba086c12e84008133069c09880731e8a026439540d380ee069c03240d183922db40794077839213f403981a7163601dc21a83e716da0fc40b8816301ee04e4090841901a101de0e48b1b034e01dc093812080ef01dc0e48b1b09fa)) (q (ReplayFast.packedGroup 6 0xfc003808d039601e4005807b1bdd012e000847500f218d4005403f800201e40058de915ba3862015c001002a00440e5806700e6001c04680790016388c03d8e2a802b000c008804b22490046000800d000601e40058067002200546b9863508ee11e46c0803f1b05008e00088d7001e099c03c83c708623b4402a40159b0e004603380111bda00040068007000601e40058067004a053c047872b0ae6422c7118979007e00ac7154011800616b40034003813200040068003000e01e4005801d1bd6388403989791b0a389c1a980230f5e12c439680108007000403c800b003a37ac71383530f5e1ecc3f280031b0a072c09f8e2880070074003819b0006005470d876d1c51017600080790016001c0128fe6805f06640034015883a1aa427592468013000402c881d22461cdc00481091c7d001e0388007194a00040038073003a005463b92b31946054c654857505a6060c858805d182632ac2f6807900160f5c649853d0a5e172403e89f304aa0a840c74015800e018c6534007800201c4031801d028e006c00380730b0e05ec6aa8e371c5a024c6e94007803a006c0a3807100c6001c8a380311c41001e00e801b028e01c40318dd3012200c40068001003a42c400d814700e2018c3b6808900ca00bc27a847b20c6001c00a87248123000403c800b1aaa38dc1348d8e81130254710407180e2006c000809900e200740a380631c4e0224059800f007a3a841208dd31bd60bf46a54089832601c404c8001003a051c0318079001600a46f58d4b0772010c05e92d90e1e374c3ab914702f619b47e48d8080e30004038801d07ae324a004c00d1fda146c004809080e332a40008079001611e43dd40638002007403c800b00c601cc1eb80890396025c65280711951025e00e8063195602260008581011609d402f82d3028e161c0bd81cb00723eac04e83c1063a02241468289051610e40ef83171d8a17ec30388e31c2502260008079001602dc0ea84390b7e0222045c0c3000101de30286070c12121404b4063803a01dc03187a880ef000403b82d300c614f40d4808b1951015602a800080ef022c64940638002027c00e8063011601e465485bf001615c403b409f803a17bc0458caa813300041eb801c80c7022c652800d003a018c27a85ef2342160409e4063800200741eb808b194600040458079195211dc031800a805f00340008663094a1a740178b54812f15fc5aa409590a600c2048c32d0001022e000801d0b02012c21c83490116003c04d849f09520c445aa408b800201e400583c31d65015675982a3016e015451f404b800216fc025408785b6417a042c00d0d7219a410f404b80f2012a041c3b91b02360c20b84750ae61dcc1ae4081810602044cd85591351020e4d6899d0a8e26aa040c5410a9a266203ec3ed1fb101ee03d8e27027e37aa03dc07b0772105c0d281751c3901ee6f38c93072a34e203bc00107ae435c038c1a5192501a603489b1133a15444d6406980d2266c2a4899e80d315342b189ae80cf0f5c000405396e605f45b58ae516e1005e7128ba717a6005c5e1404f804a465a024c35320c21eba018c0730692013c0398fab031a00c40058067013a01cc018834d025a002c2f9822f00a60124094811f0b8e2bc2018c00100e600c405f406780ce00040398015161a35ca033c4fb00c208bc039809d025a0d34029821b122223140e3890880a7018409689d90361013e006800100e604dc053804f065206340cf83b3164a026c425800f00a50196000809b0aae027a02ecb1d16320bc2029c081058d014613a82a500a220541ab405180fa2a82027c00100e6029c194818d0136027c00785990b3e02cc5aa84c90871012646988cd04fa2312023c07f06b101061128c708067000403c904a804f42c47b84011a20e386a006c08b0001002624e85a280030034004800b00020044013852b0241003605680110bda000407f808700c900261a180ac8003012400480ad0262013c008802702421604000800d00ee00cc1b988ab256e014c8f183f500a20bac7f08123014201040234051800200cc29c86130105013e0248001015a01ec9448130809300040568fb702610046008800100120124763812080930004056801100123e2404b80850092048c00080ad1f12002c0128fb702620ee40508417029e11e410b4049800202b47c4800b1f6e04c40218eed07ce01cc050925901fd004605680490242025c000814700ca1764008804b8112002a008c001015a051c03285d90022036407d4049890e02b40258097009203fc028813107ee0174039928b0142013c033405d824605a4034405181fe0004056928900a1012e056804b0002048c04b806500e6028423a80492512220c09885230772105c7ff80fe8097025c03292090e6622fc02480ad1106148c73a80fe802321c4000c001001202b402580110686002a008c01100c20212025c011010a004403980ad0096009c2f6812100ba0534092810300ee0f3c7d087330fce050202ec04b004e048405685e90bda017402580ad0bd22a7c227802702423e8439887db00ce13c48ef405d82a201740a4404b809602b400884fb1871012e08680970b7e012c05688830a462a7c227801100e6019c09186790756425a025c14b02de40ec090401181420004004804b002202b40248825028a) (ReplayFast.packedGroup 6 0x47c2e68128803f000400183d7001a1fbc004800f00ae0f34316830f05ae09ac13d400d94060002004c0010006220c005843507e2280c0048233001a007c10d806e803f000c5bc8b8909a62e12006c003086a220c004864708720fc40108b7e801310e40048883086a0fc42f4800d003e008600080030bd2280c005822f0436244448e8d63056a1e9c75b86e50b6a19440708905121a231448482f30c36246c06681a3066e0112006c00d000211c40548134803f10d40018883001636cc3a7816c801300040018435110608bc21c85f307e2280c0058009001e00e446b824d003e1be43758021056a00ca010ca2d0045007e1118a07141a150c50440098006220c11784390be60f34004824b013a008416b8a2d003e008e001824b00160ad437c86eb017224f2010c62d003d0026006800100060f34441822f001202cc759843f04160b64010862d11fe026c01740098002000c21a83f1087217cc441800b00ae008c16b839f005600b401a824d006618ec433803d01960024463403d801a01aa01ac00100060acc656803101c900ce006804680570004001800d00ae220c01182d7087217cc1cf87f10586093401586eb008d00ae001824d045e007a011c003004608bc21c85f3025618b4178802b005a1fc4017c24d003d00ae0008375005500b6001800d128218cc035402ba4361c0c1c180b68047000400181aa803f249c480855d1259004e004812d0006028a004c00900060bbc6f080128033000c0de401785de020200ac0030016086c1ee401387e635ca008c003045d00265d68c76800f00dc01840058002000c15c8035009a0e441768e788007005400680130012005c0398003000a072c2388007002205542f680191bd237bc35485c913f5006600080790016010c1dc802f0021004e0008005002201e400580671bda0ee400940098002001400b8007002205540018e8f23820754059803d001237b405e83b91e29002600480110006001400b80c9000e02342438191020e09540aa857500b9005e0008009000e023400880c9090e062c00c8477000a01e40058d8700ce1eec6b94009800200440648003000a3a3c03c800b002e4acc2818009003e008c089811f1b0604fc6b94023801a000400282d30006005c9598e8f0a06002429e807900220324096876d08e2001c0aa85ed004600644c78991132616c46c340238002007c00280031d1e005c2f680792566140c00482d30a7a0044064812d0eda001c04684a90956062401182431c9a0a7c757805b051e01a200fc0010006001400b92b31d1e140c004876d002201e40058d891bde4214715401780220324003808d002e062c6c080198002001c0088155019201e400581130065005e0008015000a01e400580730396379c70c8e1f027e3872009c043005d00460098073000600149598011002a3604008801300e611dc003815d000201e40058007004a35cc0a18d868027000400980090022001c03c800b04ea005c5508d731b0e056c02440178002004c00180050bda3a3c03c8017005a143200bc001001a000c0098009000a0b4c2f6913b0a7e090c8c780850eda09d4008805f00a60eec0ac8d1a8013000400282d3000617b40048e8e8027000413a805f002a001400181cb0bda449404582d31d1e01e429e8013074e0e840f181e103b61b941188ec5016617ec00c800f059203a401f4013801a000413a805f002a000c00281cb08e217b4892808b05a601e40058013046216d476282a50bf6181400b82430739004e0068001000a0b4c0018079011601fc0e582dd003e450476183050026090c1ab8359029605dc339802b1a920004003800500063a3c26f8079001611d4027402b800a000c2f691251a8d004e13a805f000600ac2bd857d00963e8c009404b801a0014001808b00fe072c2f69125000e02340c8804b103e0142015c001001a001400181cb0bda44945aa860d0056004c2aa804b801a001400185ed224a001c04689db0322022c03f81cb00b60df2009c001000a000c747803b002603bc0ea904080570004006800500062d542f6885100960da200fc001001a0b7413a805f002a000c002885105a614f40e585ed224a3e4c00f8b550c52183401f802b00970ef43fa8fa2807f000c00285ed000e02340c889db137500ae00180050bda0a8c12a8f93054a072c0458f9f0b42016c6eb800100f2002c003802520b9007e00280030bda0a9413a805f0af615f42cb870b001a000c002808b00fe072c2f69125000e02340c889db003e194c0b2838a803f001400185ed054a165c1b8401580ce0012008c001000e01e4005800500ce00447b487330e5e3a4437e80010006001442883e700f2002c8218e931bda00f483290588023053c003400580020014001c01d00020034008808b04ea017c039800300560b4c781807f1d8a0e9c0e58fcf002a11c400f8019018a3acc01f8f9f08be037406d8287062e0d6c1448291058100fe0008abb25ee12145aa401f801a00040088073002a0b4c13a805f000600ac0458f03003e01fc76283a705b6072c7e7803b08e2001c04683af00421a8412888d51062375c0d98a6911b60a6c15280e7015e0f1c21881ea80570004008801500e601da001c001002a00440e5806700e6000c03c800b005600fc02a804b034a387a02ac001000600440398067002a))) (q (q (ReplayFast.packedGroup 4 0x12f403a8ca8801f000c00f801b001e0fc4002800b1ae6361415980370062020a009c001004e0aaa007c0030002001400580170012008c00780391d66004c1178eb1240a0092011c003000a08bc000802300b2002402b853b078e001400580170446001c012cc7507da28c42978c7c800f000421a80090c6e10dc28b8b550936110c00d8abb000e1212011c00100120f1c31b8435086e02cc28b8b550992126c00f801b0c1a3eea00fc0050016005c63b400587ee001200bc0171bc2000c00b80250b5e36ca00bc017003e0894010d0750011007e0018db2802f000c000801707ae366a00bc001000601840048523044a173454e83d71bd608bc094859d1201004e0018040801b000c64140098002000c00480210a0e13ec0098883045e0f5c00687ef003e005c7cf862d05ae0b640438544802f000c005812d002d008600080030026007c441822f07ae0034004800b0fde0f0415a87a71d6e3f3c372865101c20f3404085fd001e0bbc0598eb303aa029419082491141004e0008003110608bc1eb800d001210c43c083c9078a00ec00987a71021004e00585070025007e0008003110608bc1eb800d0012007c21883c510221bdc3d3401f8002000c441800b043608bc1eb800d00121fbc00f88d71d6609ac16c862d0b6a3e7c283812d0102) (ReplayFast.packedGroup 3 0x1c1de8013121a243c00c83290fe20d440968905118a0bdc3c783b48033027400d8018800f00e400383c6802b008400280148007000c177400181fa0002011c0031b61007e00182488033000c12540178006366a007c00f0032000400f8009086e16fc002800b002e148c1eb8025192624e4654401f80060014005801719060024002800b002e009400783f107ce148c00f8a551956178c64980231951007e002800b002e007c653402580060f2a00fc003000a002c00b801f044a320a011d11106a5007e1f880050016005c649800500220004001800f000a002c00b8c830bb201cc65283f10556245c48784311222)) (q (ReplayFast.packedGroup 2 0xfb46494001889e0014005821b0022240419480050016086c008800f03720064000812d044204cc064890905e60c54183838d1232273c4824019801e001400580110436231441a8013002a00242918bad00ce00a401d80eb192602ec02181c080270014005821b0022003c0dc8009003602747d5806706da) (q (ReplayFast.packedGroup 1 0xc036400780120f9c0034009800200540064001800a002c008821b001224340008013003e2402004c013000a002c10d8011002a00241de890b00ce) (ReplayFast.packedGroup 0 0xe80090036019c000800f0372001400580070046005c01b80430052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29986 : (runProg 6 (evenMask 217) (s29986,get4 s29986 0) p29986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h18 h21 h22 h38 h44 h52 h72 h77 h82 h85 h98 h102 h103 h108 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s29986 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3820,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z941 27),(R Z5316 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1883 37),(R (R Z6757 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2933 121),Z7795,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4326 u22 22),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1223 u22 22),(R Z5489 u22 22),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u101 Z2313 101),Z6974,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3178⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1404 27),(R (R Z6002 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2475,(R (R Z7157 u44 44) u108 108),Z2475,Z2475⟩,Z3312⟩,⟨⟨Z714,(R (R Z4897 u8 8) u72 72),Z714,Z714⟩,⟨(R u91 Z1597 91),Z6470,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2753,(R (R Z7468 u44 44) u108 108),Z2753,Z2753⟩,Z3539⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3880,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u52 (R u18 Z1004 18) 52),Z5352,(R u52 (R u18 Z1004 18) 52),(R u52 (R u18 Z1004 18) 52)⟩,⟨(R u37 Z1974 37),Z6824,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2950 57),(R (R Z7824 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z300,Z4526,Z300,Z300⟩,⟨(R Z1251 u72 72),Z5572,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2361,(R Z7014 u119 119),Z2361,Z2361⟩,Z3208⟩,⟨⟨Z596,(R (R (R Z4800 u8 8) u22 22) u72 72),Z596,Z596⟩,⟨(R Z1495 u85 85),Z6082,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2537 u97 97),Z7201,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3352⟩,⟨⟨Z755,(R Z4962 u22 22),Z755,Z755⟩,⟨Z1646,Z6590,Z1646,Z1646⟩,⟨Z2797,Z7657,Z2797,Z2797⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4006 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1135,Z5407,Z1135,Z1135⟩,⟨(R u121 Z2093 121),(R Z6861 u119 119),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u13 (R u1 Z424 1) 13),(R (R Z4733 u8 8) u72 72),(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨Z1330,Z5748,Z1330,Z1330⟩,⟨Z2394,(R Z7051 u119 119),Z2394,Z2394⟩,Z3267⟩,⟨⟨(R u13 Z637 13),(R (R Z4823 u8 8) u72 72),(R u13 Z637 13),(R u13 Z637 13)⟩,⟨Z1531,Z6158,Z1531,Z1531⟩,⟨(R u52 Z2648 52),(R (R Z7265 u44 44) u108 108),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3390⟩,⟨⟨Z787,(R Z5089 u22 22),Z787,Z787⟩,⟨(R u98 Z1754 98),Z6670,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u52 Z2860 52),Z7697,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3668⟩⟩,⟨⟨⟨Z141,Z4142,Z141,Z141⟩,⟨(R u21 Z1164 21),(R Z5431 u22 22),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2166 u108 108),(R (R Z6894 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z497,(R (R Z4757 u8 8) u72 72),Z497,Z497⟩,⟨(R u91 Z1384 91),Z5857,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2437,Z7122,Z2437,Z2437⟩,Z3284⟩,⟨⟨Z682,(R (R Z4860 u8 8) u72 72),Z682,Z682⟩,⟨Z1552,Z6316,Z1552,Z1552⟩,⟨(R u52 Z2664 52),Z7428,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3470⟩,⟨⟨Z819,Z5136,Z819,Z819⟩,⟨(R (R Z1814 u97 97) u103 103),Z6725,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u52 Z2876 52),Z7773,(R u52 Z2876 52),(R u52 Z2876 52)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3825,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),(R Z5322 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1902 101),Z6781,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2937 121),(R (R Z7800 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4354 u22 22),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1228,(R Z5500 u22 22),Z1228,Z1228⟩,⟨Z2341,(R Z6980 u119 119),Z2341,Z2341⟩,Z3192⟩,⟨⟨(R u91 Z557 91),(R (R Z4788 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1424 91),Z6018,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2482 u108 108),Z7164,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3316⟩,⟨⟨(R Z718 u77 77),(R (R Z4901 u8 8) u72 72),(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1621,(R Z6488 u119 119),Z1621,Z1621⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7473 u44 44) u108 108),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3550⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3903,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1032,Z5370,Z1032,Z1032⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6832 u44 44) u108 108),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2973 121),(R (R Z7831 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4550,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5579,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2368,(R (R (R Z7020 u44 44) u108 108) u119 119),Z2368,Z2368⟩,Z3219⟩,⟨⟨Z608,(R (R (R Z4808 u8 8) u22 22) u72 72),Z608,Z608⟩,⟨Z1500,Z6110,Z1500,Z1500⟩,⟨(R u98 Z2584 98),Z7233,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3359⟩,⟨⟨Z760,Z5042,Z760,Z760⟩,⟨Z1650,(R (R Z6602 u44 44) u108 108),Z1650,Z1650⟩,⟨(R Z2804 u102 102),Z7662,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4030 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5412,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u121 Z2106 121),(R (R (R Z6867 u44 44) u108 108) u119 119),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z459,(R (R Z4738 u8 8) u72 72),Z459,Z459⟩,⟨(R Z1355 u82 82),Z5774,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2412,Z7073,Z2412,Z2412⟩,Z3271⟩,⟨⟨(R u13 (R Z643 u5 5) 13),(R (R Z4827 u8 8) u72 72),(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨Z1537,Z6186,Z1537,Z1537⟩,⟨(R u52 Z2652 52),(R (R Z7273 u44 44) u108 108),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3417⟩,⟨⟨(R Z798 u8 8),Z5115,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z6704 u119 119),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u52 Z2864 52),Z7702,(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3691⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4162,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1195 u85 85),(R Z5441 u22 22),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2214,Z6908,Z2214,Z2214⟩,(R u121 Z3142 121)⟩,⟨⟨Z506,(R (R Z4765 u8 8) u72 72),Z506,Z506⟩,⟨(R u91 Z1389 91),Z5870,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2444,Z7139,Z2444,Z2444⟩,Z3296⟩,⟨⟨Z686,(R (R Z4866 u8 8) u72 72),Z686,Z686⟩,⟨(R u27 Z1559 27),Z6326,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2670 52),Z7435,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3488⟩,⟨⟨(R Z827 u72 72),Z5154,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u52 Z1824 52),Z6733,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2899,(R (R Z7777 u44 44) u108 108),Z2899,Z2899⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z980 91),(R Z5326 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1960 37),(R (R Z6786 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2941 121),(R Z7806 u119 119),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4374,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1234,(R Z5506 u22 22),Z1234,Z1234⟩,⟨(R Z2350 u38 38),Z7001,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3198⟩,⟨⟨Z567,(R (R Z4792 u8 8) u72 72),Z567,Z567⟩,⟨(R u91 Z1428 91),Z6054,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2487 u108 108),Z7191,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3322⟩,⟨⟨(R Z722 u77 77),Z4917,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1629,Z6510,Z1629,Z1629⟩,⟨Z2781,(R Z7481 u119 119),Z2781,Z2781⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3983 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z5377,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z2054,Z6848,Z2054,Z2054⟩,⟨(R u121 Z2977 121),(R Z7840 u119 119),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z347 u72 72),Z4662,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5612,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2377 u102 102),(R Z7029 u119 119),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R Z3258 u119 119)⟩,⟨⟨(R Z615 u108 108),(R (R (R Z4812 u8 8) u22 22) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1506,Z6128,Z1506,Z1506⟩,⟨Z2606,(R (R Z7241 u44 44) u108 108),Z2606,Z2606⟩,Z3376⟩,⟨⟨(R Z772 u77 77),Z5051,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1654,(R Z6622 u119 119),Z1654,Z1654⟩,⟨Z2811,(R (R Z7670 u44 44) u108 108),Z2811,Z2811⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4046 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5416,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z2141 u34 34) u44 44),(R Z6872 u119 119),(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z481,(R (R Z4746 u8 8) u72 72),Z481,Z481⟩,⟨(R u27 Z1365 27),Z5780,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2424,(R Z7080 u119 119),Z2424,Z2424⟩,Z3275⟩,⟨⟨(R u13 Z674 13),(R (R Z4845 u8 8) u72 72),(R u13 Z674 13),(R u13 Z674 13)⟩,⟨Z1543,(R (R Z6206 u44 44) u108 108),Z1543,Z1543⟩,⟨(R u52 Z2656 52),Z7280,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3437⟩,⟨⟨Z804,Z5121,Z804,Z804⟩,⟨Z1773,(R Z6710 u119 119),Z1773,Z1773⟩,⟨Z2868,(R (R Z7713 u44 44) u108 108),Z2868,Z2868⟩,Z3713⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4194 u22 22),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1199 u119 119),(R Z5452 u22 22),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2221 u108 108),Z6934,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z510,(R (R Z4771 u8 8) u72 72),Z510,Z510⟩,⟨(R u91 Z1393 91),Z5958,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2451,Z7144,Z2451,Z2451⟩,Z3304⟩,⟨⟨Z690,(R (R Z4885 u8 8) u72 72),Z690,Z690⟩,⟨(R u91 Z1580 91),(R Z6344 u119 119),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2703 37),Z7453,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3495⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z5181,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u98 Z1845 98),Z6742,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2906 u116 116) u119 119),Z7782,(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 (R u18 Z993 18) 52),Z5337,(R u52 (R u18 Z993 18) 52),(R u52 (R u18 Z993 18) 52)⟩,⟨(R u37 Z1970 37),Z6792,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2945 121),(R (R Z7818 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z294 u72 72),Z4486,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1242,Z5539,Z1242,Z1242⟩,⟨(R Z2355 u38 38),Z7006,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3204⟩,⟨⟨(R Z589 u44 44),(R (R Z4796 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u21 (R u13 Z1455 13) 21),(R (R Z6074 u44 44) u108 108),(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨(R u121 Z2523 121),Z7196,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3327⟩,⟨⟨(R u13 Z727 13),Z4946,(R u13 Z727 13),(R u13 Z727 13)⟩,⟨Z1642,Z6572,Z1642,Z1642⟩,⟨Z2788,Z7652,Z2788,Z2788⟩,Z3579⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z3991 u8 8) u22 22) u72 72),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),Z5401,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6853,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2981 121),(R Z7848 u119 119),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z352 u103 103),Z4714,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u18 Z1321 18),Z5734,(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2382,Z7044,Z2382,Z2382⟩,(R Z3263 u119 119)⟩,⟨⟨(R u13 Z624 13),(R (R Z4819 u8 8) u72 72),(R u13 Z624 13),(R u13 Z624 13)⟩,⟨(R Z1521 u22 22),(R (R Z6142 u44 44) u108 108),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R Z2642 u116 116) u119 119),(R (R Z7258 u44 44) u108 108),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,Z3384⟩,⟨⟨Z777,Z5082,Z777,Z777⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6642 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2827,Z7675,Z2827,Z2827⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4122,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1150 21),(R Z5426 u22 22),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u98 Z2160 98),(R Z6881 u119 119),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨Z491,(R (R Z4752 u8 8) u72 72),Z491,Z491⟩,⟨(R u91 Z1380 91),Z5849,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2432 u103 103),Z7113,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3280⟩,⟨⟨(R u13 Z678 13),(R (R Z4855 u8 8) u72 72),(R u13 Z678 13),(R u13 Z678 13)⟩,⟨Z1548,Z6222,Z1548,Z1548⟩,⟨(R u52 Z2660 52),(R Z7292 u119 119),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3446⟩,⟨⟨Z810,Z5127,Z810,Z810⟩,⟨Z1799,Z6719,Z1799,Z1799⟩,⟨(R u52 Z2872 52),(R Z7721 u119 119),(R u52 Z2872 52),(R u52 Z2872 52)⟩,Z3743⟩⟩,⟨⟨⟨Z183,Z4246,Z183,Z183⟩,⟨Z1208,(R Z5468 u22 22),Z1208,Z1208⟩,⟨(R u37 (R u13 Z2291 13) 37),Z6940,(R u37 (R u13 Z2291 13) 37),(R u37 (R u13 Z2291 13) 37)⟩,Z3172⟩,⟨⟨(R u27 Z522 27),(R (R Z4779 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1398 27),Z5984,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2465,(R (R Z7152 u44 44) u108 108),Z2465,Z2465⟩,Z3308⟩,⟨⟨Z710,(R (R Z4892 u8 8) u72 72),Z710,Z710⟩,⟨(R u91 Z1590 91),Z6460,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7459 u119 119),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3521⟩,⟨⟨(R (R u18 (R Z906 u17 17) 18) u22 22),Z5187,(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6749,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u57 Z2929 57),Z7788,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3822,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z964 91),(R Z5317 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1885 37),Z6758,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2934 121),(R Z7796 u119 119),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z191,(R Z4334 u22 22),Z191,Z191⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5494 u22 22),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u101 Z2316 101),(R (R Z6975 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3181⟩,⟨⟨(R u91 Z550 91),(R (R Z4785 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1421 91),(R (R Z6004 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2476,Z7160,Z2476,Z2476⟩,Z3313⟩,⟨⟨Z715,(R (R Z4898 u8 8) u72 72),Z715,Z715⟩,⟨(R u91 Z1598 91),Z6482,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2755,(R (R Z7469 u44 44) u108 108),Z2755,Z2755⟩,Z3545⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u52 (R u18 Z1005 18) 52),Z5366,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨Z2011,Z6826,Z2011,Z2011⟩,⟨(R u57 Z2953 57),(R (R (R Z7825 u44 44) u108 108) u119 119),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z317,Z4538,Z317,Z317⟩,⟨(R Z1252 u72 72),Z5574,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2362,(R (R Z7016 u44 44) u108 108),Z2362,Z2362⟩,Z3209⟩,⟨⟨Z602,(R (R (R Z4801 u8 8) u22 22) u72 72),Z602,Z602⟩,⟨(R Z1496 u77 77),(R Z6094 u119 119),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2541,Z7230,Z2541,Z2541⟩,Z3353⟩,⟨⟨Z757,Z4987,Z757,Z757⟩,⟨Z1647,(R Z6594 u119 119),Z1647,Z1647⟩,⟨(R Z2800 u102 102),(R Z7658 u119 119),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4010 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1136,Z5408,Z1136,Z1136⟩,⟨(R u121 Z2096 121),(R (R Z6863 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u65 Z434 65),(R (R Z4734 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,Z5749,Z1345,Z1345⟩,⟨Z2403,Z7052,Z2403,Z2403⟩,Z3268⟩,⟨⟨(R u13 (R Z639 u5 5) 13),(R (R Z4824 u8 8) u72 72),(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨Z1533,(R Z6162 u119 119),Z1533,Z1533⟩,⟨(R u52 Z2649 52),Z7269,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3412⟩,⟨⟨Z789,(R Z5090 u22 22),Z789,Z789⟩,⟨(R u98 Z1758 98),Z6672,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2861,(R (R Z7698 u44 44) u108 108),Z2861,Z2861⟩,Z3670⟩⟩,⟨⟨⟨Z149,Z4146,Z149,Z149⟩,⟨Z1173,(R Z5432 u22 22),Z1173,Z1173⟩,⟨Z2170,Z6902,Z2170,Z2170⟩,(R u121 Z3136 121)⟩,⟨⟨Z498,(R (R Z4759 u8 8) u72 72),Z498,Z498⟩,⟨(R u91 Z1385 91),Z5863,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2438,(R Z7126 u119 119),Z2438,Z2438⟩,Z3288⟩,⟨⟨Z683,(R (R Z4863 u8 8) u72 72),Z683,Z683⟩,⟨Z1553,Z6318,Z1553,Z1553⟩,⟨(R u52 Z2665 52),Z7429,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3471⟩,⟨⟨Z822,Z5137,Z822,Z822⟩,⟨(R Z1815 u97 97),Z6728,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u52 Z2877 52),(R Z7774 u119 119),(R u52 Z2877 52),(R u52 Z2877 52)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z973 91),(R Z5323 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1903 101),Z6782,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2938 121),(R (R (R Z7801 u44 44) u108 108) u119 119),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4358 u22 22),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1229,(R Z5501 u22 22),Z1229,Z1229⟩,⟨Z2342,Z6983,Z2342,Z2342⟩,Z3193⟩,⟨⟨(R u91 Z558 91),(R (R Z4789 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1425 91),(R Z6022 u119 119),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2483 u108 108),Z7171,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3317⟩,⟨⟨(R Z719 u77 77),(R (R Z4902 u8 8) u72 72),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1622,Z6498,Z1622,Z1622⟩,⟨(R (R Z2778 u22 22) u38 38),Z7476,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3974 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1036 u82 82),Z5371,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6833,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2974 121),(R (R (R Z7832 u44 44) u108 108) u119 119),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4594,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5593,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2371,(R (R Z7021 u44 44) u108 108),Z2371,Z2371⟩,Z3234⟩,⟨⟨Z612,(R (R (R Z4809 u8 8) u22 22) u72 72),Z612,Z612⟩,⟨Z1501,Z6112,Z1501,Z1501⟩,⟨(R (R Z2589 u82 82) u116 116),Z7235,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3372⟩,⟨⟨Z768,Z5043,Z768,Z768⟩,⟨Z1651,(R (R Z6604 u44 44) u108 108),Z1651,Z1651⟩,⟨(R Z2805 u102 102),(R Z7665 u119 119),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4034 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5413,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u121 Z2109 121),(R (R Z6868 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z471,(R (R Z4739 u8 8) u72 72),Z471,Z471⟩,⟨Z1356,Z5775,Z1356,Z1356⟩,⟨Z2415,Z7074,Z2415,Z2415⟩,Z3272⟩,⟨⟨Z671,(R (R Z4834 u8 8) u72 72),Z671,Z671⟩,⟨Z1539,Z6190,Z1539,Z1539⟩,⟨(R u52 Z2653 52),(R (R Z7275 u44 44) u108 108),(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3418⟩,⟨⟨(R Z799 u8 8),Z5116,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6706,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u52 Z2865 52),(R Z7703 u119 119),(R u52 Z2865 52),(R u52 Z2865 52)⟩,Z3692⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4174,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z5443 u22 22),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z2217 u108 108),Z6909,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z507,(R (R Z4766 u8 8) u72 72),Z507,Z507⟩,⟨(R u91 Z1390 91),Z5871,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2445,Z7140,Z2445,Z2445⟩,Z3301⟩,⟨⟨Z687,(R (R Z4881 u8 8) u72 72),Z687,Z687⟩,⟨(R u27 Z1560 27),Z6332,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2672 52),(R (R Z7437 u44 44) u108 108),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3489⟩,⟨⟨(R Z828 u72 72),Z5172,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1825,Z6737,Z1825,Z1825⟩,⟨Z2900,(R (R Z7779 u44 44) u108 108),Z2900,Z2900⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z982 91),Z5333,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1961 37),Z6787,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2942 121),Z7809,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4378,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1236,(R Z5507 u22 22),Z1236,Z1236⟩,⟨(R Z2351 u38 38),(R (R Z7002 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3199⟩,⟨⟨Z576,(R (R Z4793 u8 8) u72 72),Z576,Z576⟩,⟨(R u91 Z1429 91),Z6058,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2511 u17 17),Z7193,(R Z2511 u17 17),(R Z2511 u17 17)⟩,Z3323⟩,⟨⟨Z724,Z4920,Z724,Z724⟩,⟨Z1631,Z6511,Z1631,Z1631⟩,⟨Z2783,(R Z7486 u119 119),Z2783,Z2783⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3986 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1040 u116 116),Z5378,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z2058 u102 102) u103 103),(R (R Z6849 u44 44) u108 108),(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨(R u121 Z2978 121),Z7841,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4666,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5637,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2379 u102 102),Z7030,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R Z3259 u119 119)⟩,⟨⟨(R Z616 u108 108),(R (R Z4813 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1507,Z6134,Z1507,Z1507⟩,⟨Z2613,Z7242,Z2613,Z2613⟩,Z3378⟩,⟨⟨(R Z773 u77 77),Z5075,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1656,Z6628,Z1656,Z1656⟩,⟨Z2813,(R (R (R Z7671 u44 44) u108 108) u119 119),Z2813,Z2813⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4054,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1147 u82 82),Z5417,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u98 Z2148 98),Z6873,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R Z3100 u116 116)⟩,⟨⟨Z484,(R (R Z4747 u8 8) u72 72),Z484,Z484⟩,⟨(R u27 Z1377 27),Z5783,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2427,Z7110,Z2427,Z2427⟩,Z3276⟩,⟨⟨(R u13 Z675 13),(R (R Z4847 u8 8) u72 72),(R u13 Z675 13),(R u13 Z675 13)⟩,⟨Z1544,Z6209,Z1544,Z1544⟩,⟨(R u52 Z2657 52),(R Z7281 u119 119),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3441⟩,⟨⟨Z806,Z5122,Z806,Z806⟩,⟨Z1786,(R Z6712 u119 119),Z1786,Z1786⟩,⟨Z2869,(R (R Z7715 u44 44) u108 108),Z2869,Z2869⟩,Z3716⟩⟩,⟨⟨⟨Z175,Z4206,Z175,Z175⟩,⟨(R (R Z1200 u85 85) u119 119),(R Z5461 u22 22),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2276,Z6935,Z2276,Z2276⟩,Z3158⟩,⟨⟨Z511,(R (R Z4772 u8 8) u72 72),Z511,Z511⟩,⟨Z1394,Z5962,Z1394,Z1394⟩,⟨Z2455,(R (R Z7145 u44 44) u108 108),Z2455,Z2455⟩,Z3305⟩,⟨⟨Z691,(R (R Z4886 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1584 91),Z6348,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7454 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3496⟩,⟨⟨(R u18 Z898 18),Z5183,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u98 Z1848 98),Z6743,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2907 u116 116) u119 119),Z7784,(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z1001 18),Z5338,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u37 Z1971 37),Z6821,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2946,(R (R Z7820 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4498,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1248 u72 72),Z5545,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2356,(R Z7007 u119 119),Z2356,Z2356⟩,Z3205⟩,⟨⟨(R Z591 u44 44),(R (R Z4797 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u21 (R u13 Z1461 13) 21),(R (R Z6075 u44 44) u108 108),(R u21 (R u13 Z1461 13) 21),(R u21 (R u13 Z1461 13) 21)⟩,⟨(R u121 Z2525 121),Z7197,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3337⟩,⟨⟨(R u13 Z728 13),Z4947,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1643,(R (R Z6574 u44 44) u108 108),Z1643,Z1643⟩,⟨Z2790,(R (R Z7653 u44 44) u108 108),Z2790,Z2790⟩,Z3598⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z3994 u8 8) u72 72),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),Z5403,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R (R Z2063 u72 72) u102 102),(R Z6854 u119 119),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u121 Z2982 121),(R Z7852 u119 119),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z406,Z4722,Z406,Z406⟩,⟨(R u18 Z1324 18),Z5735,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨Z2383,Z7045,Z2383,Z2383⟩,Z3264⟩,⟨⟨(R u13 Z628 13),(R (R Z4820 u8 8) u72 72),(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R Z1524 u22 22),(R (R Z6143 u44 44) u108 108),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R Z2644 u116 116),Z7259,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3385⟩,⟨⟨Z780,Z5083,Z780,Z780⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R (R Z6646 u44 44) u108 108) u119 119),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2829,(R Z7676 u119 119),Z2829,Z2829⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4130 u22 22),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1151 21),(R Z5427 u22 22),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u98 Z2161 98),Z6882,(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R u57 Z3106 57)⟩,⟨⟨Z492,(R (R (R Z4753 u8 8) u22 22) u72 72),Z492,Z492⟩,⟨(R u91 Z1381 91),Z5851,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2433 u103 103),(R Z7116 u119 119),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3281⟩,⟨⟨(R u13 Z679 13),(R (R Z4856 u8 8) u72 72),(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1549,Z6224,Z1549,Z1549⟩,⟨(R u52 Z2661 52),Z7425,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3447⟩,⟨⟨Z813,Z5131,Z813,Z813⟩,⟨Z1811,Z6720,Z1811,Z1811⟩,⟨Z2873,(R (R Z7769 u44 44) u108 108),Z2873,Z2873⟩,Z3746⟩⟩,⟨⟨⟨Z187,Z4250,Z187,Z187⟩,⟨Z1210,(R Z5472 u22 22),Z1210,Z1210⟩,⟨(R u101 Z2304 101),Z6943,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3173⟩,⟨⟨(R u91 Z541 91),(R (R Z4780 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1400 27),Z5986,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2469,(R (R Z7153 u44 44) u108 108),Z2469,Z2469⟩,Z3309⟩,⟨⟨Z711,(R (R Z4894 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1591 91),Z6464,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2732 101),(R (R Z7461 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3522⟩,⟨⟨(R (R u18 (R Z908 u17 17) 18) u22 22),Z5189,(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22)⟩,⟨(R u37 Z1879 37),Z6752,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2930 121),(R Z7789 u119 119),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z967 91),(R Z5320 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6761,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2935 121),(R (R Z7797 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z192 u72 72),(R Z4338 u22 22),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5495 u22 22),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2325 u77 77),Z6976,(R Z2325 u77 77),(R Z2325 u77 77)⟩,Z3186⟩,⟨⟨(R u91 Z554 91),(R (R Z4786 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1422 91),Z6006,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2477,(R Z7161 u119 119),Z2477,Z2477⟩,Z3314⟩,⟨⟨Z716,(R (R Z4899 u8 8) u72 72),Z716,Z716⟩,⟨Z1606,Z6484,Z1606,Z1606⟩,⟨(R Z2774 u38 38),(R (R Z7471 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3890,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 Z1008 52),Z5367,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z2016,(R Z6827 u119 119),Z2016,Z2016⟩,⟨(R u57 Z2955 57),(R (R Z7826 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z319,Z4542,Z319,Z319⟩,⟨(R Z1253 u72 72),Z5577,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2365,(R (R Z7017 u44 44) u108 108),Z2365,Z2365⟩,Z3210⟩,⟨⟨Z603,(R (R (R Z4802 u8 8) u22 22) u72 72),Z603,Z603⟩,⟨(R (R Z1498 u77 77) u85 85),Z6098,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨(R u52 (R u18 Z2554 18) 52),(R (R Z7231 u44 44) u108 108),(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩,Z3355⟩,⟨⟨Z758,Z4998,Z758,Z758⟩,⟨Z1648,Z6598,Z1648,Z1648⟩,⟨(R Z2802 u102 102),(R (R Z7660 u44 44) u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4014 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1137,Z5409,Z1137,Z1137⟩,⟨(R u121 Z2100 121),(R (R Z6864 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z441 65),(R (R Z4735 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1352,Z5750,Z1352,Z1352⟩,⟨Z2404,Z7070,Z2404,Z2404⟩,Z3269⟩,⟨⟨(R u13 (R Z640 u5 5) 13),(R (R Z4825 u8 8) u72 72),(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨Z1534,Z6166,Z1534,Z1534⟩,⟨(R u52 Z2650 52),(R Z7270 u119 119),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3413⟩,⟨⟨Z793,(R Z5091 u22 22),Z793,Z793⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z6682 u119 119),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2862,Z7699,Z2862,Z2862⟩,Z3689⟩⟩,⟨⟨⟨Z161,Z4150,Z161,Z161⟩,⟨Z1180,(R Z5438 u22 22),Z1180,Z1180⟩,⟨(R Z2193 u44 44),Z6905,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3137 121)⟩,⟨⟨Z501,(R (R Z4761 u8 8) u72 72),Z501,Z501⟩,⟨(R u91 Z1387 91),Z5865,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2439,Z7137,Z2439,Z2439⟩,Z3293⟩,⟨⟨Z684,(R (R Z4864 u8 8) u72 72),Z684,Z684⟩,⟨(R u27 Z1554 27),(R (R Z6322 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2666 52),Z7431,(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3472⟩,⟨⟨(R Z824 u72 72),Z5146,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6729 u119 119),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u52 Z2878 52),Z7775,(R u52 Z2878 52),(R u52 Z2878 52)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3854,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u91 Z977 91),(R Z5324 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),Z6784,(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,⟨(R u121 Z2939 121),(R (R Z7802 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z247,(R Z4362 u22 22),Z247,Z247⟩,⟨Z1231,(R Z5503 u22 22),Z1231,Z1231⟩,⟨Z2345,(R (R Z6985 u44 44) u108 108),Z2345,Z2345⟩,Z3195⟩,⟨⟨Z560,(R (R Z4790 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1426 91),Z6026,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2484 u108 108),(R Z7172 u119 119),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3319⟩,⟨⟨(R Z720 u77 77),(R (R Z4903 u8 8) u72 72),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1626,(R (R Z6506 u44 44) u108 108),Z1626,Z1626⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7477 u119 119),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3564⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z3978 u8 8) u72 72),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1037 u82 82) u116 116),Z5372,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6836,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2975 121),Z7834,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z326 u5 5),Z4614,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5594,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2374,Z7022,Z2374,Z2374⟩,Z3240⟩,⟨⟨(R Z613 u108 108),(R (R (R Z4810 u8 8) u22 22) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1503,Z6122,Z1503,Z1503⟩,⟨Z2594,(R Z7236 u119 119),Z2594,Z2594⟩,Z3373⟩,⟨⟨Z770,Z5047,Z770,Z770⟩,⟨Z1652,Z6606,Z1652,Z1652⟩,⟨Z2807,(R (R Z7667 u44 44) u108 108),Z2807,Z2807⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4038 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5414,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R Z2112 u97 97),Z6869,(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3052⟩,⟨⟨Z475,(R (R Z4740 u8 8) u72 72),Z475,Z475⟩,⟨(R Z1357 u82 82),Z5776,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2418,(R (R Z7075 u44 44) u108 108),Z2418,Z2418⟩,Z3273⟩,⟨⟨(R u13 Z672 13),(R (R Z4836 u8 8) u72 72),(R u13 Z672 13),(R u13 Z672 13)⟩,⟨Z1540,Z6198,Z1540,Z1540⟩,⟨(R u52 Z2654 52),(R (R (R Z7276 u44 44) u108 108) u119 119),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3432⟩,⟨⟨(R Z801 u8 8),Z5117,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6707,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u52 Z2866 52),(R (R Z7705 u44 44) u108 108),(R u52 Z2866 52),(R u52 Z2866 52)⟩,Z3694⟩⟩,⟨⟨⟨Z165,Z4178,Z165,Z165⟩,⟨(R (R Z1197 u85 85) u119 119),(R Z5447 u22 22),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z2219 u108 108),(R (R Z6910 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z508,(R (R Z4767 u8 8) u72 72),Z508,Z508⟩,⟨(R u91 Z1391 91),Z5954,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2449,Z7142,Z2449,Z2449⟩,Z3302⟩,⟨⟨Z688,(R (R Z4883 u8 8) u72 72),Z688,Z688⟩,⟨(R u27 Z1564 27),Z6338,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2673 52),Z7438,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3491⟩,⟨⟨(R Z829 u72 72),Z5179,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u52 Z1828 52),Z6739,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2901,(R (R (R Z7780 u44 44) u108 108) u119 119),Z2901,Z2901⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,Z5334,Z989,Z989⟩,⟨(R u37 Z1962 37),Z6790,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2943 121),(R Z7810 u119 119),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4455,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1238,(R Z5508 u22 22),Z1238,Z1238⟩,⟨(R Z2353 u38 38),Z7003,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3200⟩,⟨⟨(R Z587 u44 44),(R (R Z4794 u8 8) u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1430 91),Z6066,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2516 121),Z7194,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3325⟩,⟨⟨(R u13 Z725 13),Z4939,(R u13 Z725 13),(R u13 Z725 13)⟩,⟨Z1635,(R Z6526 u119 119),Z1635,Z1635⟩,⟨Z2784,(R Z7488 u119 119),Z2784,Z2784⟩,Z3574⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z3987 u8 8) u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R Z1041 u82 82) u116 116),Z5379,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6850,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2979 121),(R Z7842 u119 119),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4670,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1307,Z5644,Z1307,Z1307⟩,⟨(R Z2380 u102 102),Z7038,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3260⟩,⟨⟨(R Z617 u108 108),(R (R Z4814 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1512,Z6138,Z1512,Z1512⟩,⟨Z2636,(R Z7246 u119 119),Z2636,Z2636⟩,Z3380⟩,⟨⟨(R Z774 u77 77),Z5078,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1657,(R (R Z6630 u44 44) u108 108),Z1657,Z1657⟩,⟨Z2815,(R (R Z7672 u44 44) u108 108),Z2815,Z2815⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4062 u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,(R Z5421 u22 22),Z1148,Z1148⟩,⟨Z2150,Z6875,Z2150,Z2150⟩,(R Z3101 u108 108)⟩,⟨⟨Z486,(R (R Z4748 u8 8) u72 72),Z486,Z486⟩,⟨(R u91 Z1378 91),Z5846,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2429 u103 103),(R (R Z7111 u44 44) u108 108),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3277⟩,⟨⟨(R u13 Z676 13),(R (R Z4852 u8 8) u72 72),(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1546,Z6210,Z1546,Z1546⟩,⟨(R u52 Z2658 52),Z7284,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3443⟩,⟨⟨Z807,Z5124,Z807,Z807⟩,⟨Z1787,Z6713,Z1787,Z1787⟩,⟨(R u52 Z2870 52),(R (R (R Z7716 u44 44) u108 108) u119 119),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3724⟩⟩,⟨⟨⟨Z177,Z4210,Z177,Z177⟩,⟨Z1201,(R Z5462 u22 22),Z1201,Z1201⟩,⟨(R u37 Z2278 37),Z6937,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3168⟩,⟨⟨Z512,(R (R Z4774 u8 8) u72 72),Z512,Z512⟩,⟨(R u27 Z1395 27),Z5970,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2463,Z7149,Z2463,Z2463⟩,Z3306⟩,⟨⟨Z708,(R (R Z4887 u8 8) u72 72),Z708,Z708⟩,⟨(R u91 Z1585 91),Z6450,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7455,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3517⟩,⟨⟨(R (R u18 (R Z904 u17 17) 18) u22 22),Z5184,(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22)⟩,⟨Z1851,Z6745,Z1851,Z1851⟩,⟨(R (R Z2908 u116 116) u119 119),(R Z7785 u119 119),(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 (R u18 Z1002 18) 52),Z5339,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨(R u37 Z1972 37),(R (R Z6822 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2947 57),(R (R (R Z7821 u44 44) u108 108) u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4502,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1249,Z5546,Z1249,Z1249⟩,⟨Z2358,(R (R Z7009 u44 44) u108 108),Z2358,Z2358⟩,Z3206⟩,⟨⟨Z592,(R (R Z4798 u8 8) u72 72),Z592,Z592⟩,⟨(R u21 (R u13 Z1467 13) 21),(R (R Z6076 u44 44) u108 108),(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,⟨(R u121 Z2529 121),Z7199,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3339⟩,⟨⟨Z733,Z4948,Z733,Z733⟩,⟨Z1644,(R (R Z6576 u44 44) u108 108),Z1644,Z1644⟩,⟨Z2792,Z7654,Z2792,Z2792⟩,Z3599⟩⟩,⟨⟨⟨Z88,(R (R Z3998 u8 8) u72 72),Z88,Z88⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5404,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u57 Z2067 57),(R (R Z6856 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z4726,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u18 Z1325 18),Z5737,(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨Z2388,(R (R Z7046 u44 44) u108 108),Z2388,Z2388⟩,Z3265⟩,⟨⟨(R u13 Z630 13),(R (R Z4821 u8 8) u72 72),(R u13 Z630 13),(R u13 Z630 13)⟩,⟨(R Z1526 u22 22),(R (R Z6144 u44 44) u108 108),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R (R Z2645 u116 116) u119 119),Z7262,(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,Z3386⟩,⟨⟨Z783,Z5084,Z783,Z783⟩,⟨(R u98 Z1752 98),(R (R (R Z6648 u44 44) u108 108) u119 119),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2830,(R Z7680 u119 119),Z2830,Z2830⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4131 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1152 21),(R Z5428 u22 22),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2162,Z6889,Z2162,Z2162⟩,(R u57 Z3112 57)⟩,⟨⟨Z495,(R (R Z4755 u8 8) u72 72),Z495,Z495⟩,⟨(R u91 Z1382 91),Z5853,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2434 u103 103),Z7119,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3282⟩,⟨⟨(R u13 Z680 13),(R (R Z4857 u8 8) u72 72),(R u13 Z680 13),(R u13 Z680 13)⟩,⟨Z1550,(R Z6226 u119 119),Z1550,Z1550⟩,⟨(R u52 Z2662 52),Z7426,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3449⟩,⟨⟨Z815,Z5132,Z815,Z815⟩,⟨(R (R Z1812 u97 97) u103 103),Z6722,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2874,Z7770,Z2874,Z2874⟩,Z3747⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4298,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1219,(R Z5477 u22 22),Z1219,Z1219⟩,⟨(R u101 Z2307 101),(R Z6944 u119 119),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3174⟩,⟨⟨(R u91 Z544 91),(R (R Z4781 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1401 27),Z5994,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2470,(R (R Z7155 u44 44) u108 108),Z2470,Z2470⟩,Z3310⟩,⟨⟨Z712,(R (R Z4895 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1592 91),(R (R Z6466 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2734 101),Z7462,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3524⟩,⟨⟨(R (R u18 Z909 18) u22 22),Z5235,(R (R u18 Z909 18) u22 22),(R (R u18 Z909 18) u22 22)⟩,⟨(R u37 Z1880 37),Z6753,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2931 121),Z7790,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3824,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z970 91),(R Z5321 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1901 101),(R Z6762 u119 119),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2936 121),(R (R Z7798 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z193 u72 72),(R Z4342 u22 22),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5496 u22 22),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2329,Z6979,Z2329,Z2329⟩,Z3188⟩,⟨⟨(R u91 Z555 91),(R (R Z4787 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1423 91),Z6010,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2481,Z7162,Z2481,Z2481⟩,Z3315⟩,⟨⟨Z717,(R (R Z4900 u8 8) u72 72),Z717,Z717⟩,⟨Z1620,(R Z6486 u119 119),Z1620,Z1620⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z7472 u44 44) u108 108) u119 119),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3895 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1021,Z5369,Z1021,Z1021⟩,⟨(R Z2032 u38 38),Z6830,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2956 57),(R (R (R Z7830 u44 44) u108 108) u119 119),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4546,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5578,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2367,(R (R Z7019 u44 44) u108 108),Z2367,Z2367⟩,Z3211⟩,⟨⟨Z605,(R (R (R Z4807 u8 8) u22 22) u72 72),Z605,Z605⟩,⟨(R (R Z1499 u77 77) u85 85),Z6102,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R u98 Z2573 98),Z7232,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3357⟩,⟨⟨Z759,Z5008,Z759,Z759⟩,⟨Z1649,Z6600,Z1649,Z1649⟩,⟨(R Z2803 u102 102),Z7661,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4022 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1141,Z5411,Z1141,Z1141⟩,⟨(R u121 Z2102 121),(R (R Z6866 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z455 u77 77),(R (R (R Z4736 u8 8) u22 22) u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1354 u82 82),Z5751,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2406,Z7071,Z2406,Z2406⟩,Z3270⟩,⟨⟨(R u13 (R Z642 u5 5) 13),(R (R Z4826 u8 8) u72 72),(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨Z1536,Z6174,Z1536,Z1536⟩,⟨(R u52 Z2651 52),(R (R Z7272 u44 44) u108 108),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3415⟩,⟨⟨Z796,Z5103,Z796,Z796⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z6702 u119 119),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2863,Z7700,Z2863,Z2863⟩,Z3690⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4154,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1182,(R Z5439 u22 22),Z1182,Z1182⟩,⟨Z2207,Z6906,Z2207,Z2207⟩,(R u121 Z3138 121)⟩,⟨⟨Z504,(R (R Z4764 u8 8) u72 72),Z504,Z504⟩,⟨(R u91 Z1388 91),Z5869,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2443,(R (R Z7138 u44 44) u108 108),Z2443,Z2443⟩,Z3294⟩,⟨⟨Z685,(R (R Z4865 u8 8) u72 72),Z685,Z685⟩,⟨(R u27 Z1558 27),(R (R Z6324 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2667 52),(R Z7432 u119 119),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3475⟩,⟨⟨Z826,Z5151,Z826,Z826⟩,⟨Z1818,Z6731,Z1818,Z1818⟩,⟨Z2879,(R (R Z7776 u44 44) u108 108),Z2879,Z2879⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),(R Z5325 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1959 37),Z6785,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2940 121),Z7803,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4366 u22 22),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1232,(R Z5505 u22 22),Z1232,Z1232⟩,⟨Z2348,Z6986,Z2348,Z2348⟩,Z3197⟩,⟨⟨Z565,(R (R Z4791 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1427 91),Z6030,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2486 u108 108),Z7190,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3321⟩,⟨⟨(R Z721 u77 77),Z4916,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1628,(R (R Z6508 u44 44) u108 108),Z1628,Z1628⟩,⟨Z2780,Z7480,Z2780,Z2780⟩,Z3569⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z3982 u8 8) u72 72),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R Z1038 u82 82) u116 116),Z5376,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z6837 u119 119),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2976 121),Z7836,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z343,Z4659,Z343,Z343⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5596,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2376 u102 102),Z7026,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3247⟩,⟨⟨(R Z614 u108 108),(R (R (R Z4811 u8 8) u22 22) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1504,Z6126,Z1504,Z1504⟩,⟨(R u52 Z2600 52),Z7239,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3375⟩,⟨⟨(R Z771 u77 77),Z5048,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1653,Z6618,Z1653,Z1653⟩,⟨Z2808,(R (R Z7668 u44 44) u108 108),Z2808,Z2808⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4042 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1145 u85 85),Z5415,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2117,Z6871,Z2117,Z2117⟩,(R Z3075 u44 44)⟩,⟨⟨Z480,(R (R Z4744 u8 8) u72 72),Z480,Z480⟩,⟨(R Z1358 u82 82),Z5779,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2421,Z7079,Z2421,Z2421⟩,Z3274⟩,⟨⟨(R u13 Z673 13),(R (R Z4838 u8 8) u72 72),(R u13 Z673 13),(R u13 Z673 13)⟩,⟨Z1542,Z6202,Z1542,Z1542⟩,⟨(R u52 Z2655 52),(R (R Z7277 u44 44) u108 108),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3434⟩,⟨⟨(R Z803 u8 8),Z5119,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1765,Z6708,Z1765,Z1765⟩,⟨Z2867,(R (R Z7712 u44 44) u108 108),Z2867,Z2867⟩,Z3696⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4182,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z5450 u22 22),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z2220 u108 108),Z6911,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z509,(R (R (R Z4769 u8 8) u22 22) u72 72),Z509,Z509⟩,⟨(R u91 Z1392 91),Z5956,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2450,(R Z7143 u119 119),Z2450,Z2450⟩,Z3303⟩,⟨⟨Z689,(R (R Z4884 u8 8) u72 72),Z689,Z689⟩,⟨(R u27 Z1571 27),(R Z6342 u119 119),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2700,Z7441,Z2700,Z2700⟩,Z3493⟩,⟨⟨(R u65 Z872 65),Z5180,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u52 Z1837 52),(R (R Z6741 u44 44) u108 108),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2905,(R (R Z7781 u44 44) u108 108),Z2905,Z2905⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z992 18),Z5335,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u37 Z1969 37),(R Z6791 u119 119),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2944 121),(R Z7815 u119 119),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z290,Z4470,Z290,Z290⟩,⟨Z1240,Z5521,Z1240,Z1240⟩,⟨(R Z2354 u38 38),Z7004,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3201⟩,⟨⟨(R Z588 u44 44),(R (R Z4795 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1446,(R (R Z6073 u44 44) u108 108),Z1446,Z1446⟩,⟨(R u121 Z2519 121),(R (R Z7195 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3326⟩,⟨⟨(R u13 Z726 13),Z4945,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1640,Z6570,Z1640,Z1640⟩,⟨Z2786,(R (R Z7636 u44 44) u108 108),Z2786,Z2786⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1057 21),Z5386,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6851,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2980 121),(R Z7846 u119 119),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4710,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u18 Z1318 18),Z5713,(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨(R Z2381 u102 102),Z7041,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R Z3262 u119 119)⟩,⟨⟨(R u13 Z621 13),(R (R Z4815 u8 8) u72 72),(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1513,(R (R Z6141 u44 44) u108 108),Z1513,Z1513⟩,⟨(R (R Z2641 u116 116) u119 119),Z7257,(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩,Z3382⟩,⟨⟨(R Z776 u77 77),Z5081,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1658,(R (R Z6636 u44 44) u108 108),Z1658,Z1658⟩,⟨Z2824,Z7673,Z2824,Z2824⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4107,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1149 21),(R Z5424 u22 22),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u98 Z2152 98),(R Z6876 u119 119),(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨Z488,(R (R Z4751 u8 8) u72 72),Z488,Z488⟩,⟨(R u91 Z1379 91),Z5847,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2430 u103 103),Z7112,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3279⟩,⟨⟨(R u13 Z677 13),(R (R Z4854 u8 8) u72 72),(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1547,Z6211,Z1547,Z1547⟩,⟨(R u52 Z2659 52),(R Z7290 u119 119),(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3445⟩,⟨⟨Z809,Z5125,Z809,Z809⟩,⟨Z1788,Z6716,Z1788,Z1788⟩,⟨(R u52 Z2871 52),(R (R Z7717 u44 44) u108 108),(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3742⟩⟩,⟨⟨⟨Z181,Z4242,Z181,Z181⟩,⟨Z1206,(R Z5463 u22 22),Z1206,Z1206⟩,⟨(R u37 (R u13 Z2285 13) 37),(R (R Z6939 u44 44) u108 108),(R u37 (R u13 Z2285 13) 37),(R u37 (R u13 Z2285 13) 37)⟩,Z3170⟩,⟨⟨(R u27 Z518 27),(R (R Z4777 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1397 27),Z5982,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2464,(R Z7150 u119 119),Z2464,Z2464⟩,Z3307⟩,⟨⟨Z709,(R (R Z4888 u8 8) u72 72),Z709,Z709⟩,⟨(R u91 Z1586 91),Z6458,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7458,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3519⟩,⟨⟨(R (R u18 (R Z905 u17 17) 18) u22 22),Z5186,(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R u18 (R Z905 u17 17) 18) u22 22)⟩,⟨(R u98 Z1857 98),(R Z6746 u119 119),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2910 u116 116) u119 119),Z7786,(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u18 Z1003 18),Z5348,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u37 Z1973 37),Z6823,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2949 57),(R (R Z7822 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4506,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1250 u72 72),Z5548,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2359,Z7010,Z2359,Z2359⟩,Z3207⟩,⟨⟨Z593,(R (R (R Z4799 u8 8) u22 22) u72 72),Z593,Z593⟩,⟨(R (R Z1494 u77 77) u85 85),Z6078,(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨(R u121 Z2532 121),(R Z7200 u119 119),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3351⟩,⟨⟨(R u13 Z739 13),Z4949,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1645,Z6578,Z1645,Z1645⟩,⟨Z2794,Z7655,Z2794,Z2794⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4002 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),Z5405,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R u57 Z2076 57),Z6860,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z4730,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R u18 Z1327 18),Z5747,(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨Z2389,Z7050,Z2389,Z2389⟩,Z3266⟩,⟨⟨(R u13 Z634 13),(R (R Z4822 u8 8) u72 72),(R u13 Z634 13),(R u13 Z634 13)⟩,⟨Z1527,Z6146,Z1527,Z1527⟩,⟨(R Z2646 u119 119),(R Z7263 u119 119),(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3388⟩,⟨⟨Z784,Z5085,Z784,Z784⟩,⟨(R u98 Z1753 98),(R Z6666 u119 119),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2859,(R Z7685 u119 119),Z2859,Z2859⟩,Z3666⟩⟩,⟨⟨⟨Z139,Z4134,Z139,Z139⟩,⟨Z1158,(R Z5429 u22 22),Z1158,Z1158⟩,⟨(R u98 Z2163 98),Z6892,(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R u57 Z3118 57)⟩,⟨⟨Z496,(R (R Z4756 u8 8) u72 72),Z496,Z496⟩,⟨(R u91 Z1383 91),Z5854,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2435,(R (R Z7121 u44 44) u108 108),Z2435,Z2435⟩,Z3283⟩,⟨⟨(R u13 Z681 13),(R (R Z4858 u8 8) u72 72),(R u13 Z681 13),(R u13 Z681 13)⟩,⟨Z1551,Z6314,Z1551,Z1551⟩,⟨(R u52 Z2663 52),(R (R Z7427 u44 44) u108 108),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3469⟩,⟨⟨Z816,Z5135,Z816,Z816⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6724 u44 44) u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2875,Z7771,Z2875,Z2875⟩,Z3749⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4322 u22 22),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5484 u22 22),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z2310 101),Z6973,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3177⟩,⟨⟨(R u91 Z546 91),(R (R Z4782 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1402 27),Z5998,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2471,(R (R (R Z7156 u44 44) u108 108) u119 119),Z2471,Z2471⟩,Z3311⟩,⟨⟨Z713,(R (R Z4896 u8 8) u72 72),Z713,Z713⟩,⟨(R u91 Z1596 91),(R (R Z6468 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2748 u85 85) u119 119),Z7465,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩,Z3525⟩,⟨⟨Z936,(R Z5313 u22 22),Z936,Z936⟩,⟨(R u37 Z1882 37),Z6756,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2932 121),(R Z7794 u119 119),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29986 ok29986)
