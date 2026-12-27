import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s38997 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326241) (lf 9445777908613570691140) (lf 57349)) (node (lf 8265006124671624773784) (lf 13423345728) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14430052487) (lf 1153057303823384590) (lf 14430052487) (lf 14430052487)) (node (lf 909419) (lf 9445723834631716569100) (lf 909419) (lf 909419))) (node (node (lf 110512261111941) (lf 3539297) (lf 110512261111941) (lf 110512261111941)) (node (lf 128105521160329) (lf 109962706780188) (lf 128105521160329) (lf 128105521160329)) (node (lf 117112149942421) (lf 122057803939920) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419314353) (lf 140747018862606) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 6641530511650192507012) (lf 756690508633669660) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 417811) (lf 1080980470076440616) (lf 417811) (lf 417811)) (node (lf 9298167940976408625308) (lf 9445372551661757775880) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1153058410315284664) (lf 990879885126008858) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214830093) (lf 16107405340) (lf 2214830093) (lf 2214830093)) (node (lf 4362510365) (lf 806222407751811080) (lf 4362510365) (lf 4362510365)) (node (lf 130307766132963) (lf 8707502790911056789516) (lf 130307766132963) (lf 130307766132963)) (node (lf 14167680482238421270592) (lf 122056528871456) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1204359) (lf 3326257) (lf 1153043558988234832) (lf 1204359)) (node (lf 12148121769) (lf 17047289982) (lf 12148121769) (lf 12148121769)) (node (lf 745539) (lf 12013142042) (lf 745539) (lf 745539)) (node (lf 132507057873125) (lf 8707529813608332689422) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 112711552966797) (lf 3211631) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719375) (lf 9297996768450533867548) (lf 3288719375) (lf 3288719375)) (node (lf 14967038103) (lf 15570108467) (lf 14967038103) (lf 14967038103)) (node (lf 2023635) (lf 882786895388688404) (lf 2023635) (lf 2023635))) (node (node (lf 10671546503) (lf 138550008963196) (lf 10671546503) (lf 10671546503)) (node (lf 1515687) (lf 16107765932) (lf 1515687) (lf 1515687)) (node (lf 140202699612375) (lf 1071931485487054856) (lf 140202699612375) (lf 140202699612375)) (node (lf 16846119099) (lf 1071964470836232218) (lf 16846119099) (lf 16846119099))) (node (node (lf 990879889489035404) (lf 95668786282536) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8523341871) (lf 1112516660436992008) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041039229124) (lf 76971182866444) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 9482770506747171700960) (lf 9445777888822361391136) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 130857453863016) (lf 13221568645)) (node (lf 6912598055) (lf 17047617662) (lf 6912598055) (lf 6912598055)) (node (lf 15906480269) (lf 990879886938439712) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007368015970476) (lf 8191075022739054264334) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 131404458745999) (lf 8265105201110486532124) (lf 131404458745999) (lf 131404458745999)) (node (lf 1810525) (lf 1044956071842349148) (lf 1810525) (lf 1810525)) (node (lf 7852564565) (lf 8117360107336654782484) (lf 7852564565) (lf 7852564565))) (node (node (lf 101715631349909) (lf 1117015862219309152) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120639541) (lf 1080969475765305396) (lf 8120639541) (lf 8120639541)) (node (lf 70925010313297) (lf 999873890375827464) (lf 70925010313297) (lf 70925010313297)) (node (lf 1153060609606975708) (lf 1044956066809085978) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 122606218043535) (lf 14228488276) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362477601) (lf 1112510063635562508) (lf 4362477601) (lf 4362477601)) (node (lf 66527500754985) (lf 9445453618654073847820) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227913) (lf 122057602613296) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122439) (lf 3359063) (lf 9445804944504986124382) (lf 1122439)) (node (lf 10920940892388331929608) (lf 1135039057694261272) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14430150867) (lf 1112511165563125808) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 8191237152325639897102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980840614172431630340) (lf 12483387450) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 132503030849705) (lf 9298275991627431346204) (lf 132503030849705) (lf 132503030849705)) (node (lf 139103322218715) (lf 630578719991365640) (lf 139103322218715) (lf 139103322218715)) (node (lf 974935) (lf 140747421515796) (lf 974935) (lf 974935))) (node (node (lf 10404369013426366930962) (lf 123155503644696) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9150449853405299277976) (lf 136355549610104) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 7181475939) (lf 8781650052977196253192) (lf 7181475939) (lf 7181475939)) (node (lf 9445881521099734106334) (lf 8191147090228696973344) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10625612834976808796184) (lf 139649654702126) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1153027619828400288) (lf 1112485874513608718) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 136905372803273) (lf 990868890010124300) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195157) (lf 1062957271447371844) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155655) (lf 3506473) (lf 14898937936) (lf 155655)) (node (lf 1335331) (lf 16107700288) (lf 1335331) (lf 1335331)) (node (lf 14362935430) (lf 12013699092) (lf 14362935430) (lf 14362935430)) (node (lf 15906726115) (lf 9445732841830971326476) (lf 15906726115) (lf 15906726115))) (node (node (lf 900812293645844612) (lf 3506533) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 163831125229602) (lf 131952939335708) (lf 163831125229602) (lf 163831125229602)) (node (lf 134704470204565) (lf 130853897093200) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731804336) (lf 8781641049076476379150) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 7822230220957683957892) (lf 1008892087766876188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466515) (lf 1117024660258488360) (lf 1466515) (lf 1466515)) (node (lf 69825498701855) (lf 8191020976244990836744) (lf 69825498701855) (lf 69825498701855)) (node (lf 8389615707) (lf 1071944679626637338) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237020685) (lf 11544018974) (lf 51129237020685) (lf 51129237020685)) (node (lf 1423172670513905692) (lf 98415417704456) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 15906676963) (lf 6493920523659648335884) (lf 15906676963) (lf 15906676963)) (node (lf 141304359002305) (lf 140748226822176) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1335443) (lf 3424567) (lf 1153051255569743952) (lf 1335443)) (node (lf 15369314437) (lf 123159664394326) (lf 15369314437) (lf 15369314437)) (node (lf 1794253) (lf 2023450) (lf 1794253) (lf 1794253)) (node (lf 139104396091621) (lf 78070694494222) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918828892453707914) (lf 3482023) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3154436111) (lf 1080969474154692636) (lf 3154436111) (lf 3154436111)) (node (lf 6241869851) (lf 15838576691) (lf 6241869851) (lf 6241869851)) (node (lf 2056371) (lf 1044916484389945364) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 131953476067380) (lf 1253401) (lf 1253401)) (node (lf 1466535) (lf 1144037462198173792) (lf 1466535) (lf 1466535)) (node (lf 1144037465621479638) (lf 87970057289736) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70926889492573) (lf 122052099571738) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 18144022421519) (lf 13423149096) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575583) (lf 806225706555179020) (lf 12953575583) (lf 12953575583)) (node (lf 13208400238713586335782) (lf 1044912086343434252) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 9482770504547611443392) (lf 8117450194722365145136) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1220741) (lf 3195211) (lf 140753461313646) (lf 1220741)) (node (lf 15503532199) (lf 6862891440528599253016) (lf 15503532199) (lf 15503532199)) (node (lf 5436465167) (lf 98418102501424) (lf 5436465167) (lf 5436465167)) (node (lf 69826438324271) (lf 9445453619753585475598) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176731410574) (lf 9150593952646429409308) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 51133398294557) (lf 1071977669606621276) (lf 51133398294557) (lf 51133398294557)) (node (lf 16712114389) (lf 8781532965983954173972) (lf 16712114389) (lf 16712114389))) (node (node (lf 720660063086346376) (lf 139654083993726) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8120639529) (lf 8265006138411358617658) (lf 8120639529) (lf 8120639529)) (node (lf 12987084341976450695200) (lf 122054918258696) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2089087) (lf 1044957166320730138) (lf 2089087) (lf 2089087))) (node (node (lf 999903581619609750) (lf 1966252) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 96718788228421268019740704) (lf 1112516660705427468) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835916005) (lf 8117360102938608271372) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178765) (lf 140749300564016) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1237127) (lf 3178845) (lf 1237127) (lf 1237127)) (node (lf 97318121824393) (lf 9297870667660967264284) (lf 97318121824393) (lf 97318121824393)) (node (lf 14430134419) (lf 1071955129416925232) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788374702) (lf 9530114062) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 99516071190675) (lf 14362435670) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607917) (lf 1008900885134966814) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709890928845) (lf 8559919828922833928200) (lf 123709890928845) (lf 123709890928845)) (node (lf 2023639) (lf 8781641052375011262484) (lf 2023639) (lf 2023639))) (node (node (lf 18143888236557) (lf 86871887822876) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341787) (lf 1135039062526099552) (lf 4228341787) (lf 4228341787)) (node (lf 15504007331) (lf 8781713103371979554824) (lf 15504007331) (lf 15504007331)) (node (lf 9408965512754617893054) (lf 107762877497376) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10625756967207516209176) (lf 123157382692916) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1459212463387459588) (lf 12013649934) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9150666052579048063144) (lf 1071933684510752780) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375385) (lf 122058944790596) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 548883) (lf 3260715) (lf 17180917840) (lf 548883)) (node (lf 1859747) (lf 14228717652) (lf 1859747) (lf 1859747)) (node (lf 15638012101) (lf 1062947928283119636) (lf 15638012101) (lf 15638012101)) (node (lf 1126030764565946594) (lf 9445804899425009385484) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1155211) (lf 3309929) (lf 1155211) (lf 1155211)) (node (lf 1342130966965370914) (lf 7084360458003596869660) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1098995421161226388) (lf 140754065293392) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 679987) (lf 8781650056275731136526) (lf 679987) (lf 679987))) (node (node (lf 2080563219) (lf 1134992877333479452) (lf 2080563219) (lf 2080563219)) (node (lf 16443187381) (lf 131953073684526) (lf 16443187381) (lf 16443187381)) (node (lf 105784551419033653416149022) (lf 792708304429334536) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114833147) (lf 999895880608120858) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506840682645) (lf 116558836432926) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362592315) (lf 98415418146824) (lf 4362592315) (lf 4362592315)) (node (lf 15906709733) (lf 8117234002149041668108) (lf 15906709733) (lf 15906709733)) (node (lf 141304224751809) (lf 8781641058972081029152) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1409359877) (lf 3277117) (lf 129757136912476) (lf 1409359877)) (node (lf 810742502202294404) (lf 136354475212896) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 1794187) (lf 135805256138778) (lf 1794187) (lf 1794187)) (node (lf 139104396091565) (lf 1044913185855062030) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1215997190170861574) (lf 3252619) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 61027123585039) (lf 1026930676673052700) (lf 61027123585039) (lf 61027123585039)) (node (lf 8255135771) (lf 15972810803) (lf 8255135771) (lf 8255135771)) (node (lf 9224480056518695862450) (lf 87970862596116) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 31337759285257) (lf 1008911878976176192) (lf 31337759285257) (lf 31337759285257)) (node (lf 2023615) (lf 139654084264062) (lf 2023615) (lf 2023615)) (node (lf 1144036915530088606) (lf 8781370829800298774536) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224768237) (lf 140746078945306) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 34636696870927) (lf 16107503656) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325179) (lf 1112477078286237708) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777063) (lf 6493974566855176880140) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227907) (lf 8781532981377116962864) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3178833) (lf 9445732885811436437596) (lf 1006706695)) (node (lf 15503581351) (lf 837764098891923480) (lf 15503581351) (lf 15503581351)) (node (lf 184724396580942) (lf 11812134960) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538181550126) (lf 8117360104038119899150) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1220629) (lf 1138755) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 1080989265364287516) (lf 35737416622121) (lf 35737416622121)) (node (lf 68725987057693) (lf 1112519965414375528) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549813) (lf 999880487445594132) (lf 16980549813) (lf 16980549813))) (node (node (lf 828750302635262088) (lf 85772107743256) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416622745) (lf 1135039059975962682) (lf 12416622745) (lf 12416622745)) (node (lf 141302345474209) (lf 140746616209416) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711704186634616894) (lf 1062977062656868378) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 18144022470681) (lf 102266258800686) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115288670369) (lf 1153019920293822476) (lf 106115288670369) (lf 106115288670369)) (node (lf 132506789404841) (lf 8781442889593360089100) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293453) (lf 8560289146082511536176) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188963496369373188) (lf 3342685) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879653513) (lf 8264898035527627112476) (lf 11879653513) (lf 11879653513)) (node (lf 51132995625029) (lf 1112510067393658948) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419363565) (lf 1062927584633421838) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117110136283283) (lf 1966219) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080961229026328744) (lf 1080990365010149406) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 139103322218653) (lf 639585915622244360) (lf 139103322218653) (lf 139103322218653)) (node (lf 13872528070710259515448) (lf 8781650059574266019860) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946378261) (lf 98966515908636) (lf 1946378261) (lf 1946378261)) (node (lf 137451705688242) (lf 1117024664419237990) (lf 137451705688242) (lf 137451705688242)) (node (lf 59930162520133) (lf 5903597691702104670220) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023841345) (lf 9445615759235775758368) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 106113677910169) (lf 105565599039546) (lf 106113677910169) (lf 106113677910169)) (node (lf 112713432342661) (lf 1112510063769780238) (lf 112713432342661) (lf 112713432342661)) (node (lf 9150666052578913616040) (lf 127552744914956) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195163) (lf 140750642741316) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 1071977664975962192) (lf 1138821)) (node (lf 15369314467) (lf 15436677222) (lf 15369314467) (lf 15369314467)) (node (lf 127556839309448) (lf 96765009592346) (lf 127556839309448) (lf 127556839309448)) (node (lf 200118431989860) (lf 81373390077966) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 17985282052) (lf 3260781) (lf 17985282052) (lf 17985282052)) (node (lf 15906218125) (lf 8264979100320919928860) (lf 15906218125) (lf 15906218125)) (node (lf 1540295950055694358) (lf 16577691740) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 2007267) (lf 9445777878926756741134) (lf 2007267) (lf 2007267))) (node (node (lf 10268893319) (lf 102266125246522) (lf 10268893319) (lf 10268893319)) (node (lf 466967) (lf 864793394579767354) (lf 466967) (lf 466967)) (node (lf 123710025195679) (lf 990866690986426376) (lf 123710025195679) (lf 123710025195679)) (node (lf 17114816747) (lf 13153894426) (lf 17114816747) (lf 17114816747))) (node (node (lf 990879889489035404) (lf 136350046027806) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4228341807) (lf 1112510063367127048) (lf 4228341807) (lf 4228341807)) (node (lf 134706081079493) (lf 9445399575458545303564) (lf 134706081079493) (lf 134706081079493)) (node (lf 141303956250849) (lf 8781650066171335786528) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 129757271130206) (lf 4630683653)) (node (lf 1026919682631024772) (lf 16108011622) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 15906480325) (lf 882803943993278496) (lf 15906480325) (lf 15906480325)) (node (lf 139104127393965) (lf 6493974567954688507918) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86871016292486) (lf 3449251) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015240155279) (lf 1135017067730141212) (lf 105015240155279) (lf 105015240155279)) (node (lf 16846135515) (lf 17180917811) (lf 16846135515) (lf 16846135515)) (node (lf 8121131093) (lf 8707583860102396117012) (lf 8121131093) (lf 8121131093))) (node (node (lf 88520954929301) (lf 1144019867797536832) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361316282518) (lf 8264979113515059462196) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690051105) (lf 8191237149027105013768) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224719069) (lf 15838576666) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122606352326807) (lf 12081004596) (lf 122606352326807) (lf 122606352326807)) (node (lf 9371810785588751483038) (lf 9395658764) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870068535266394278) (lf 8191075021639542636556) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3514795) (lf 1044931877553176624) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3293521) (lf 8707908159957497610334) (lf 2617368583)) (node (lf 26940786663433) (lf 1080966175351324696) (lf 26940786663433) (lf 26940786663433)) (node (lf 22549364817) (lf 990888683031461936) (lf 22549364817) (lf 22549364817)) (node (lf 140203907735783) (lf 8781442890692871716878) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801155093) (lf 11275427880) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524526761) (lf 9150620974244193681436) (lf 97318524526761) (lf 97318524526761)) (node (lf 12839492374438441861148) (lf 5460866824533992112136) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9298276040562678857908) (lf 122055723565076) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 32437673615379) (lf 95667712540696) (lf 32437673615379) (lf 32437673615379)) (node (lf 16711688377) (lf 1135039060378615872) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668512) (lf 8781641045777941495816) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358756543) (lf 7231916398394055458848) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 53330676293663) (lf 126455514972206) (lf 53330676293663) (lf 53330676293663)) (node (lf 869299194036617376) (lf 98415820357646) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 132506789388489) (lf 8560172032700990390284) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244303) (lf 13153992772) (lf 3244303) (lf 3244303)))) (node (node (node (lf 92919001325703) (lf 3342687) (lf 92919001325703) (lf 92919001325703)) (node (lf 15637749897) (lf 9150341751067296202780) (lf 15637749897) (lf 15637749897)) (node (lf 64327135043605) (lf 655411) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363505) (lf 122055320911886) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99516071190661) (lf 17046790270) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 900822191330246696) (lf 1466419) (lf 1466419)) (node (lf 8265136760400524181660) (lf 8117206978352254140424) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 136905641238713) (lf 792721498568917018) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6241361947) (lf 116558702215196) (lf 6241361947) (lf 6241361947)) (node (lf 8389140539) (lf 1144052859924365436) (lf 8389140539) (lf 8389140539)) (node (lf 13134604257418583777378) (lf 78074720927756) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70926889590881) (lf 1044923081460154400) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 123708011454621) (lf 16107651130) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026932878649892996) (lf 1044913186862333966) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8255283307) (lf 8191345237617185357836) (lf 8255283307) (lf 8255283307)) (node (lf 3440927) (lf 8560289157077627813956) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3375401) (lf 8781713136357328388164) (lf 155653)) (node (lf 1008911880453079196) (lf 116561118134336) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15503794311) (lf 98416223010836) (lf 15503794311) (lf 15503794311)) (node (lf 876643) (lf 8560289126291302236172) (lf 876643) (lf 876643))) (node (node (lf 110512261243017) (lf 3375461) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 954857689472204828) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 134705007206597) (lf 127555362160720) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153054011731837160) (lf 8191345238716696985614) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7822122132367603810436) (lf 94568470110236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482931) (lf 9298167911833444024360) (lf 1482931) (lf 1482931)) (node (lf 1826911) (lf 666607513386516488) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933496) (lf 999887084514967578) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129505521677) (lf 136349911810076) (lf 51129505521677) (lf 51129505521677)) (node (lf 8389140533) (lf 1112467182413004808) (lf 8389140533) (lf 8389140533)) (node (lf 128108474425541) (lf 8781289767206029213708) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304359002361) (lf 127554087092256) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1335431) (lf 3391797) (lf 1062977062656868432) (lf 1335431)) (node (lf 11611218053) (lf 123159530176596) (lf 11611218053) (lf 11611218053)) (node (lf 876611) (lf 417818) (lf 876611) (lf 876611)) (node (lf 139104396091627) (lf 720654007852548110) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 774704907278172292) (lf 3285391) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449485359) (lf 9371783744745506291740) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568553951382) (lf 15570722920) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023603) (lf 81369229377556) (lf 2023603) (lf 2023603))) (node (node (lf 14429708439) (lf 837765197531136046) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 1135023665873649748) (lf 1515671) (lf 1515671)) (node (lf 122610245099679) (lf 1152996279987683336) (lf 122610245099679) (lf 122610245099679)) (node (lf 9372081034554964132026) (lf 1153029265336860698) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1302559) (lf 98967321215016) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 1062947927477813256) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 9395453964) (lf 1892455) (lf 1892455)) (node (lf 9482770506747171700928) (lf 8781713116566119088160) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 140753058660456) (lf 10000375941)) (node (lf 11342766243) (lf 138555109113976) (lf 11342766243) (lf 11342766243)) (node (lf 1062970472097415308) (lf 1112510064977739808) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298226494919463764140) (lf 8560009904213916385294) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 855780697969049742) (lf 9371909845535072895004) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 53332555817045) (lf 1112516666074136668) (lf 53332555817045) (lf 53332555817045)) (node (lf 7852564533) (lf 8191147083631627206676) (lf 7852564533) (lf 7852564533))) (node (node (lf 101715094446217) (lf 1135030260728823904) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543145) (lf 9298167918430513791028) (lf 4362543145) (lf 4362543145)) (node (lf 53332555735073) (lf 1071931485487497224) (lf 53332555735073) (lf 53332555735073)) (node (lf 1153060609606910172) (lf 1062970465587003418) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 122608365592719) (lf 15033794656) (lf 122608365592719) (lf 122608365592719)) (node (lf 8657575985) (lf 1112511163147206668) (lf 8657575985) (lf 8657575985)) (node (lf 66527500738601) (lf 7231916387398939181068) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260681) (lf 127555160834096) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134610055) (lf 3408215) (lf 8781713156148537688168) (lf 10134610055)) (node (lf 11879653543) (lf 7895918118056491204636) (lf 11879653543) (lf 11879653543)) (node (lf 14698586323) (lf 1044933531652653104) (lf 14698586323) (lf 14698586323)) (node (lf 140203773452463) (lf 8560172033800502018062) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980840616371454885892) (lf 12886040640) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132504104607919) (lf 9372062967922403770396) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709890977949) (lf 76974940848136) (lf 123709890977949) (lf 123709890977949)) (node (lf 2040055) (lf 8191345242015231868948) (lf 2040055) (lf 2040055))) (node (node (lf 10404369013426501148690) (lf 126454038577176) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 516155) (lf 1080989269927690336) (lf 516155) (lf 516155)) (node (lf 15504023779) (lf 9445732839631948070920) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099734106302) (lf 8560081971703559094304) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10625756950164884652056) (lf 102266661453876) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 565315) (lf 882803942785318926) (lf 565315) (lf 565315)) (node (lf 136905372803241) (lf 999876089399083020) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227925) (lf 1071964470836330564) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286727) (lf 3162411) (lf 15570108496) (lf 286727)) (node (lf 319523) (lf 136352327729216) (lf 319523) (lf 319523)) (node (lf 15436677254) (lf 9933086740) (lf 15436677254) (lf 15436677254)) (node (lf 16846266603) (lf 8707908114877520871436) (lf 16846266603) (lf 16846266603))) (node (node (lf 7379454317793297612932) (lf 3359079) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 163834346455074) (lf 1116987276057837596) (lf 163834346455074) (lf 163834346455074)) (node (lf 1098999269653364932) (lf 140746078945331) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153054011597586608) (lf 9445723835731228196878) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 7822230220957885309060) (lf 1035913685531148316) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 1135039058768003112) (lf 1482805) (lf 1482805)) (node (lf 69825364451359) (lf 8559955857719852957704) (lf 69825364451359) (lf 69825364451359)) (node (lf 8389615675) (lf 96762392346650) (lf 8389615675) (lf 8389615675))) (node (node (lf 6241361941) (lf 102265185058846) (lf 6241361941) (lf 6241361941)) (node (lf 1423205656265441308) (lf 806241099449761800) (lf 1423205656265441308) (lf 1423205656265441308)) (node (lf 15369789637) (lf 7231790286609372577804) (lf 15369789637) (lf 15369789637)) (node (lf 141304358969537) (lf 8191345248612301635616) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 729663413244969092) (lf 3473719) (lf 1153052355081388112) (lf 729663413244969092)) (node (lf 12148121733) (lf 139652339056726) (lf 12148121733) (lf 12148121733)) (node (lf 1925325) (lf 120958292295706) (lf 1925325) (lf 1925325)) (node (lf 132507057823949) (lf 9529671694) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7527046286980775231620) (lf 3391859) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243471) (lf 9298023790048298139676) (lf 4228243471) (lf 4228243471)) (node (lf 8255168603) (lf 15839158380) (lf 8255168603) (lf 8255168603)) (node (lf 1859795) (lf 1062930883167862804) (lf 1859795) (lf 1859795))) (node (node (lf 13745439023113) (lf 864793392365174842) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466519) (lf 1135033561478299750) (lf 1466519) (lf 1466519)) (node (lf 1008928926708973726) (lf 8117288043145546956808) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 8658067565) (lf 127550328799258) (lf 8658067565) (lf 8658067565))) (node (node (lf 52229017165839) (lf 123156577386536) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114341567) (lf 98415686139916) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777123) (lf 1062926485121351692) (lf 131407277777123) (lf 131407277777123)) (node (lf 9482761497348356702400) (lf 8191237171017337569328) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13221666949) (lf 3260747) (lf 8560289170271767347292) (lf 13221666949)) (node (lf 11745419427) (lf 7084252369413516525592) (lf 11745419427) (lf 11745419427)) (node (lf 7449862223) (lf 96765009854512) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538450182222) (lf 7231916388498450808846) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715618958) (lf 9298167905236374257692) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 68725718605853) (lf 1044957171353976926) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712114357) (lf 9445615752638705991700) (lf 16712114357) (lf 16712114357))) (node (node (lf 828750302635278484) (lf 1135043454868357240) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120639513) (lf 1080969476167958586) (lf 8120639513) (lf 8120639513)) (node (lf 141302345490653) (lf 127552476479496) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023825007) (lf 1062971565098647578) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 999903581619609742) (lf 16644407416) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 106115691323553) (lf 1062947927746248716) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608659657) (lf 8191147079233580695564) (lf 128108608659657) (lf 128108608659657)) (node (lf 3195149) (lf 8191345257408394657840) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1368199) (lf 3195229) (lf 1368199) (lf 1368199)) (node (lf 128104984289447) (lf 9371657643955939688476) (lf 128104984289447) (lf 128104984289447)) (node (lf 14698569875) (lf 107764152664132) (lf 14698569875) (lf 14698569875)) (node (lf 1144046262788341934) (lf 990869989521752078) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117108257235091) (lf 15033524320) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607913) (lf 1144008873956327454) (lf 132504104607913) (lf 132504104607913)) (node (lf 139103322218709) (lf 8707493781512778776584) (lf 139103322218709) (lf 139103322218709)) (node (lf 2039929) (lf 9445723839029763080212) (lf 2039929) (lf 2039929))) (node (node (lf 2214830107) (lf 92369446043676) (lf 2214830107) (lf 2214830107)) (node (lf 8254873627) (lf 1144046261780856928) (lf 8254873627) (lf 8254873627)) (node (lf 15772442787) (lf 9445804897225986129928) (lf 15772442787) (lf 15772442787)) (node (lf 2105473) (lf 8117450185926272122912) (lf 2105473) (lf 2105473))) (node (node (lf 88521357631641) (lf 126455917625396) (lf 88521357631641) (lf 88521357631641)) (node (lf 1459221259480481796) (lf 9530433550) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8855486620552901755048) (lf 1152998479011381260) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490073) (lf 127556503011396) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 548899) (lf 3309867) (lf 999920069864292432) (lf 548899)) (node (lf 15235080355) (lf 14362935382) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 1071955127537877012) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 666610811921399822) (lf 1941613) (lf 1941613))) (node (node (lf 1171595) (lf 3178861) (lf 1171595) (lf 1171595)) (node (lf 11879686285) (lf 1080962877084827676) (lf 11879686285) (lf 11879686285)) (node (lf 1098999269653250196) (lf 14764703795) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 111830139851395718072385586) (lf 9445732842930482954254) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838725143) (lf 783713205909569566) (lf 5838725143) (lf 5838725143)) (node (lf 134702591025301) (lf 837768498280611892) (lf 134702591025301) (lf 134702591025301)) (node (lf 105785658228184424664121374) (lf 882780298318921736) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980599019) (lf 1044931877552914458) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506840682637) (lf 117658348077086) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592303) (lf 9127223304) (lf 4362592303) (lf 4362592303)) (node (lf 134705812644037) (lf 8559955859918876213260) (lf 134705812644037) (lf 134705812644037)) (node (lf 141304224686305) (lf 9445723845626832846880) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630585349) (lf 3309885) (lf 130856648556636) (lf 4630585349)) (node (lf 1026919682631073954) (lf 138553498501216) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1925259) (lf 129754385448986) (lf 1925259) (lf 1925259)) (node (lf 132507057627309) (lf 1062927584632979470) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1216014782356905990) (lf 3375481) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 91277957943850287122137102) (lf 1035937875927810076) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104576584825608357357961242) (lf 15973376110) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007157) (lf 8117288049742616723476) (lf 2007157) (lf 2007157))) (node (node (lf 10330320810210796666888) (lf 131954281373760) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1368215) (lf 1080969475362652206) (lf 1368215) (lf 1368215)) (node (lf 1843297) (lf 96766150443016) (lf 1843297) (lf 1843297)) (node (lf 141304224768221) (lf 14764703770) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 52228882915343) (lf 136350717116456) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 806241099718197260) (lf 12819226783) (lf 12819226783)) (node (lf 15638257831) (lf 720652911562194956) (lf 15638257831) (lf 15638257831)) (node (lf 3252619) (lf 11811815472) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1543577607) (lf 3211601) (lf 8781695135152958406748) (lf 1543577607)) (node (lf 15503515783) (lf 1026915283241828376) (lf 15503515783) (lf 15503515783)) (node (lf 184724396580942) (lf 16577331248) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192090855) (lf 8191147080333092323342) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46730922074131) (lf 10201686040) (lf 46730922074131) (lf 46730922074131)) (node (lf 167129056133160) (lf 9150611967044938924060) (lf 167129056133160) (lf 167129056133160)) (node (lf 68725718556701) (lf 1153057309863182440) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443547861) (lf 1071938082557263892) (lf 16443547861) (lf 16443547861))) (node (node (lf 32437673631771) (lf 86871619387416) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622837) (lf 1080987068756918336) (lf 16711622837) (lf 16711622837)) (node (lf 140752589668572) (lf 8191345235418162102280) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358985967) (lf 1071984262045827098) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 53328528793629) (lf 105564793733166) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197695665) (lf 1153057303689166860) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835915977) (lf 882782498147827724) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326221) (lf 8707863098672456384560) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188972292462395396) (lf 3162463) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15637815465) (lf 8412471988117571960860) (lf 15637815465) (lf 15637815465)) (node (lf 46734814781461) (lf 999906881429028932) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192107185) (lf 1071934784022380558) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86321931657349) (lf 1966147) (lf 86321931657349) (lf 86321931657349)) (node (lf 1080969475564880044) (lf 109962706878504) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 139103053717661) (lf 5903597689503081414664) (lf 139103053717661) (lf 139103053717661)) (node (lf 13872496543863466164280) (lf 9445777882225291624468) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 51129237069845) (lf 102265050841116) (lf 51129237069845) (lf 51129237069845)) (node (lf 16778748082) (lf 1144046262183510118) (lf 16778748082) (lf 16778748082)) (node (lf 59930430971973) (lf 6493893502061884063756) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023808609) (lf 10738073632) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 123705863954585) (lf 13423296570) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377215173) (lf 999897533097164814) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925227) (lf 129751768203276) (lf 1925227) (lf 1925227)) (node (lf 3277083) (lf 8191345268403510935620) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1153042459476590672) (lf 1204357)) (node (lf 12148121763) (lf 1966280) (lf 12148121763) (lf 12148121763)) (node (lf 647235) (lf 135801497583642) (lf 647235) (lf 647235)) (node (lf 200119438647402) (lf 8117234003248553295886) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 17985404941) (lf 3309933) (lf 17985404941) (lf 17985404941)) (node (lf 129754184654988) (lf 8412553052910864777244) (lf 129754184654988) (lf 129754184654988)) (node (lf 14967038163) (lf 14898937907) (lf 14967038163) (lf 14967038163)) (node (lf 2007251) (lf 8781713106670514438158) (lf 2007251) (lf 2007251))) (node (node (lf 14429659287) (lf 105564660129856) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123072213014) (lf 1135009372222488634) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862871) (lf 999873890375385096) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816731) (lf 990899676335603738) (lf 17114816731) (lf 17114816731))) (node (node (lf 120957017759892) (lf 138549069316126) (lf 120957017759892) (lf 120957017759892)) (node (lf 4228341791) (lf 999897532694511624) (lf 4228341791) (lf 4228341791)) (node (lf 16443613413) (lf 720652908340920332) (lf 16443613413) (lf 16443613413)) (node (lf 141303956250817) (lf 9445732852826087604256) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 130856782774366) (lf 9463472261)) (node (lf 1026919682631073924) (lf 136354877866086) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 13758931085) (lf 10737836064) (lf 13758931085) (lf 13758931085)) (node (lf 9298240007368016167116) (lf 7231844330904412749838) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95667109314694) (lf 3473785) (lf 95667109314694) (lf 95667109314694)) (node (lf 131404458762415) (lf 8412670146501176623132) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967070931) (lf 17181335680) (lf 14967070931) (lf 14967070931)) (node (lf 8121131061) (lf 8781370836397368541204) (lf 8121131061) (lf 8121131061))) (node (node (lf 84122774184073) (lf 1008922874092453972) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515577) (lf 1080966177230372916) (lf 1515577) (lf 1515577)) (node (lf 70925010329681) (lf 8560172030501967134728) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224653533) (lf 15972810778) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 105014166282383) (lf 12483657786) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581121) (lf 12013633548) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 8560009903114404757516) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 1062946276331094064) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597689991) (lf 3342673) (lf 8781695136252470034526) (lf 9597689991)) (node (lf 31339370061833) (lf 7822284261949826400280) (lf 31339370061833) (lf 31339370061833)) (node (lf 5839167571) (lf 1112510066051481648) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 882783597659455502) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801187861) (lf 1409163) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 1117024659453181980) (lf 106114751783085) (lf 106114751783085)) (node (lf 12839492372788973043740) (lf 630578716367486984) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 991351) (lf 127553281785876) (lf 991351) (lf 991351))) (node (node (lf 10404224882845128286226) (lf 102264782405656) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416524441) (lf 1144046259633373248) (lf 12416524441) (lf 12416524441)) (node (lf 140752589652128) (lf 9445723832432693313544) (lf 140752589652128) (lf 140752589652128)) (node (lf 140204578824415) (lf 792721500716531744) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 53328528777241) (lf 16107552814) (lf 53328528777241) (lf 53328528777241)) (node (lf 1153027620231119024) (lf 78073311739918) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 132506789388457) (lf 8781532961585907662860) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260687) (lf 990899676335702084) (lf 3260687) (lf 3260687)))) (node (node (node (lf 110511187370119) (lf 3440993) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716705222793) (lf 810742501396086812) (lf 101716705222793) (lf 101716705222793)) (node (lf 12544308438262509879316) (lf 1466448) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419347177) (lf 127552879132686) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 117108257235077) (lf 711652313336627224) (lf 117108257235077) (lf 117108257235077)) (node (lf 434227) (lf 1080966176425066536) (lf 434227) (lf 434227)) (node (lf 9298167940976811344028) (lf 8190993954647226564616) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141303956185273) (lf 882793492458504218) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143888187405) (lf 123155772080156) (lf 18143888187405) (lf 18143888187405)) (node (lf 3959857181) (lf 98416223772692) (lf 3959857181) (lf 3959857181)) (node (lf 13134568226422340206660) (lf 8117206980551277395980) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 70926889590849) (lf 1071944679627030560) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 123708011454617) (lf 136351925076026) (lf 123708011454617) (lf 123708011454617)) (node (lf 1026937276696404100) (lf 1062947927880466446) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 893035) (lf 8560280119092047478796) (lf 893035) (lf 893035)) (node (lf 3178785) (lf 8707863109667572662340) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 286725) (lf 3408169) (lf 9445804930211334963268) (lf 286725)) (node (lf 1008911880453079192) (lf 123158187999296) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15503908999) (lf 882803943187972116) (lf 15503908999) (lf 15503908999)) (node (lf 1007723) (lf 8707863078881247084556) (lf 1007723) (lf 1007723))) (node (node (lf 756688309476966532) (lf 3391845) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3959808035) (lf 1008900885000749084) (lf 3959808035) (lf 3959808035)) (node (lf 121510330671253) (lf 135805256138832) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587504) (lf 8560280120191559106574) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7822230220957885309074) (lf 109961632899100) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1532083) (lf 1080989266169593896) (lf 1532083) (lf 1532083)) (node (lf 69825498701911) (lf 6493920521460625080328) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410315186360) (lf 1044923081459761178) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6241394717) (lf 138548935098396) (lf 6241394717) (lf 6241394717)) (node (lf 8389140509) (lf 806225706286743560) (lf 8389140509) (lf 8389140509)) (node (lf 15638241507) (lf 666609712409772044) (lf 15638241507) (lf 15638241507)) (node (lf 141304359002353) (lf 129753110380576) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1204363) (lf 3359031) (lf 1071984262045827152) (lf 1204363)) (node (lf 15369347241) (lf 16107864148) (lf 15369347241) (lf 15369347241)) (node (lf 876635) (lf 1466394) (lf 876635) (lf 876635)) (node (lf 130307900350637) (lf 792711602964217870) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 918820095354028164) (lf 3309935) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 34637904994319) (lf 7822284264148849655836) (lf 34637904994319) (lf 34637904994319)) (node (lf 1794139) (lf 15570231400) (lf 1794139) (lf 1794139)) (node (lf 2056419) (lf 9932324884) (lf 2056419) (lf 2056419))) (node (node (lf 14429642887) (lf 131953073414190) (lf 14429642887) (lf 14429642887)) (node (lf 2023609) (lf 1008923975818674262) (lf 2023609) (lf 2023609)) (node (lf 140202699612319) (lf 6493974564656153624584) (lf 140202699612319) (lf 140202699612319)) (node (lf 2072701) (lf 655386) (lf 2072701) (lf 2072701))) (node (node (lf 18144022454287) (lf 102265856147496) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575611) (lf 1071955126732570632) (lf 12953575611) (lf 12953575611)) (node (lf 13208400242012188368994) (lf 990868890009681932) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 9482770506747171569856) (lf 882802289357127728) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1155205) (lf 3342661) (lf 130857722298476) (lf 1155205)) (node (lf 11745435815) (lf 139654620758136) (lf 11745435815) (lf 11745435815)) (node (lf 6376005711) (lf 882803945067020336) (lf 6376005711) (lf 6376005711)) (node (lf 9298240007367613317292) (lf 8707583856803861233678) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1812127763) (lf 3359103) (lf 1812127763) (lf 1812127763)) (node (lf 1071961176731410598) (lf 8412724189696705167388) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 68725987057755) (lf 1062970470351863900) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980582645) (lf 882786896194338836) (lf 16980582645) (lf 16980582645))) (node (node (lf 101715631349897) (lf 1144037459983581280) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543129) (lf 1135039059573309492) (lf 4362543129) (lf 4362543129)) (node (lf 70925010313249) (lf 1152996279988125704) (lf 70925010313249) (lf 70925010313249)) (node (lf 1139548161054703836) (lf 1071977664975962138) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 855771900802154638) (lf 15302230116) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8657575969) (lf 1044912086343639052) (lf 8657575969) (lf 8657575969)) (node (lf 1621353597059760168) (lf 792710505600253964) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3293449) (lf 129754184122416) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 9445795942803289505896) (lf 11208351879)) (node (lf 11342766217) (lf 8264852999531353325596) (lf 11342766217) (lf 11342766217)) (node (lf 14295916691) (lf 1062946276330856496) (lf 14295916691) (lf 14295916691)) (node (lf 1144046262788374758) (lf 8781532962685419290638) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 83418980840616371656237060) (lf 1638539) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106114751766697) (lf 9372080982320913285148) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510733455517) (lf 8117197971152999383048) (lf 121510733455517) (lf 121510733455517)) (node (lf 2089207) (lf 8560280123490093989908) (lf 2089207) (lf 2089207))) (node (node (lf 1286173) (lf 16107372568) (lf 1286173) (lf 1286173)) (node (lf 483355) (lf 1080990369439334496) (lf 483355) (lf 483355)) (node (lf 15369789603) (lf 8707908112678497615880) (lf 15369789603) (lf 15369789603)) (node (lf 9445881521099733975230) (lf 8707655924293503942688) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10625756967207516225564) (lf 105565196386356) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1613893) (lf 98415820800014) (lf 1613893) (lf 1613893)) (node (lf 132506789159081) (lf 1044912086343876620) (lf 132506789159081) (lf 132506789159081)) (node (lf 3277077) (lf 1153029265336959044) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548871) (lf 3195179) (lf 15838576720) (lf 548871)) (node (lf 811043) (lf 138551351017536) (lf 811043) (lf 811043)) (node (lf 126458200129670) (lf 999897533499818004) (lf 126458200129670) (lf 126458200129670)) (node (lf 16040943843) (lf 9445777877827245113356) (lf 16040943843) (lf 16040943843))) (node (node (lf 900812294652502150) (lf 3408231) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 163834346553390) (lf 1135001674567352348) (lf 163834346553390) (lf 163834346553390)) (node (lf 990909030104334484) (lf 140749501890640) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958563) (lf 8560289127390813863950) (lf 958563) (lf 958563))) (node (node (lf 2080579607) (lf 131951865454620) (lf 2080579607) (lf 2080579607)) (node (lf 11363716797751741530132) (lf 9298275998224501112872) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 69825364418591) (lf 8707529810309797806088) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523833435) (lf 11811553306) (lf 8523833435) (lf 8523833435))) (node (node (lf 6241361933) (lf 105563719991326) (lf 6241361933) (lf 6241361933)) (node (lf 1423205655862738972) (lf 882803942382665736) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 134706081112293) (lf 666609716033650700) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358904001) (lf 8560280130087163756576) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1089541) (lf 3178813) (lf 122060555403356) (lf 1089541)) (node (lf 15369412781) (lf 126458870415456) (lf 15369412781) (lf 15369412781)) (node (lf 1679499) (lf 135804450734106) (lf 1679499) (lf 1679499)) (node (lf 132507057823917) (lf 990869989521309710) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 3473779) (lf 1171471) (lf 1171471)) (node (lf 7449468943) (lf 954873082634993692) (lf 7449468943) (lf 7449468943)) (node (lf 6376087579) (lf 15838666860) (lf 6376087579) (lf 6376087579)) (node (lf 1859763) (lf 1153002877057450004) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768329) (lf 954865384912748602) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564839) (lf 136355549380728) (lf 1564839) (lf 1564839)) (node (lf 1144037465621479582) (lf 8191075019440519381000) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 8658067549) (lf 129749620490266) (lf 8658067549) (lf 8658067549))) (node (node (lf 17044242358287) (lf 125355600674856) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325103) (lf 135799081484300) (lf 12819325103) (lf 12819325103)) (node (lf 15638257891) (lf 1071933684510310412) (lf 15638257891) (lf 15638257891)) (node (lf 3162371) (lf 8560172052492199690288) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3293515) (lf 8707863122861712195676) (lf 1613957)) (node (lf 15503515811) (lf 900805697581842456) (lf 15503515811) (lf 15503515811)) (node (lf 6375989263) (lf 11811577904) (lf 6375989263) (lf 6375989263)) (node (lf 13503516619794991923246) (lf 792711605111881742) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 1071961176664227982) (lf 9371954881531346681884) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725987057749) (lf 1153043562411065438) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549861) (lf 9932767252) (lf 16980549861) (lf 16980549861))) (node (node (lf 828746454143238280) (lf 1144050654123114616) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 131954818629690) (lf 12953526453) (lf 12953526453)) (node (lf 123710025212065) (lf 129751499767816) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023726687) (lf 1071978764487606298) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 999903581552427150) (lf 16912842876) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197744817) (lf 1112518859728715788) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608659625) (lf 8560081960708442816524) (lf 128108608659625) (lf 128108608659625)) (node (lf 3244301) (lf 8560280138883256778800) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 774711505353768988) (lf 128104447402121) (lf 128104447402121)) (node (lf 981902380739747986) (lf 135802840023108) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1144045712696983726) (lf 999877188910710798) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516339626131) (lf 15033172035) (lf 99516339626131) (lf 99516339626131)) (node (lf 864788446912544936) (lf 1080969474288910366) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123709890928797) (lf 8781280757807751200776) (lf 123709890928797) (lf 123709890928797)) (node (lf 13872528070710259515496) (lf 8560289130689348747284) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 51129505521691) (lf 11544002588) (lf 51129505521691) (lf 51129505521691)) (node (lf 12752216242) (lf 1080990369707769956) (lf 12752216242) (lf 12752216242)) (node (lf 1053968771944571042) (lf 5460875833932270125068) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 70927023841401) (lf 8191237162221244547104) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 106113677910173) (lf 16107601972) (lf 106113677910173) (lf 106113677910173)) (node (lf 11953940565910645915652) (lf 16577052686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9150634525732254580904) (lf 120955675049996) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522841) (lf 129755526299716) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 9518817198302440767492) (lf 3326251) (lf 1044956066809086032) (lf 9518817198302440767492)) (node (lf 11611218083) (lf 15034024032) (lf 11611218083) (lf 11611218083)) (node (lf 15638012041) (lf 96760446189594) (lf 15638012041) (lf 15638012041)) (node (lf 68726792478821) (lf 6493920524759159963662) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1155085) (lf 3195245) (lf 1155085) (lf 1155085)) (node (lf 15906250925) (lf 9297969746852769595420) (lf 15906250925) (lf 15906250925)) (node (lf 1761367) (lf 14765416540) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 8707908115977032499214) (lf 2023669) (lf 2023669))) (node (node (lf 10268893331) (lf 864777999202385950) (lf 10268893331) (lf 10268893331)) (node (lf 16443154581) (lf 864790096044884020) (lf 16443154581) (lf 16443154581)) (node (lf 105785658228184424395685918) (lf 74772159610888) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16980599003) (lf 1062946276330831898) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572181645) (lf 123155906297886) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592287) (lf 12013600776) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 8707529812508821061644) (lf 16443580645) (lf 16443580645)) (node (lf 141304224686273) (lf 8560289137286418513952) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 140752253354076) (lf 1409392645)) (node (lf 1026915284316078212) (lf 139653010145376) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 128657491853450) (lf 130853897093146) (lf 128657491853450) (lf 128657491853450)) (node (lf 139104127590605) (lf 1071934784021938190) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1216014783430647814) (lf 3408249) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 97318524477583) (lf 131954818383900) (lf 97318524477583) (lf 97318524477583)) (node (lf 14967087323) (lf 15972884590) (lf 14967087323) (lf 14967087323)) (node (lf 8389599349) (lf 8191075026037589147668) (lf 8389599349) (lf 8389599349))) (node (node (lf 10330428900450345598996) (lf 1116998270033264704) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2023591) (lf 1080980470479093806) (lf 2023591) (lf 2023591)) (node (lf 53332690051153) (lf 882780299124572168) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105067180253) (lf 14898937882) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 86441664369572614550765582) (lf 138549740404776) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 882803942651101196) (lf 17114325167) (lf 17114325167)) (node (lf 16040911075) (lf 87970325725196) (lf 16040911075) (lf 16040911075)) (node (lf 3318163) (lf 990888681219424304) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3244369) (lf 9445777921807710224476) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 131952939302936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 22549241934) (lf 990888681219186736) (lf 22549241934) (lf 22549241934)) (node (lf 140203907735787) (lf 8560081961807954444302) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29139004497941) (lf 10470121500) (lf 29139004497941) (lf 29139004497941)) (node (lf 167130062790702) (lf 9371972895929856196636) (lf 167130062790702) (lf 167130062790702)) (node (lf 12839492374438441861204) (lf 1153057310265835630) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443547829) (lf 1153002877057892372) (lf 16443547829) (lf 16443547829))) (node (node (lf 50029859676187) (lf 92369177608216) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953526441) (lf 9298167925027583557696) (lf 12953526441) (lf 12953526441)) (node (lf 123709958095008) (lf 8560280116893024223240) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304358887647) (lf 1153049056546455578) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 35736342749209) (lf 123156980039726) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197695649) (lf 806225706689396750) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835915945) (lf 107761535320076) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162383) (lf 8781650074967428808752) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1188972293469052934) (lf 3211615) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12416524425) (lf 8486258964412544385052) (lf 12416524425) (lf 12416524425)) (node (lf 64327672045637) (lf 1044942877702815812) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419363561) (lf 1152999578523009038) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 99516339658901) (lf 16644137080) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080969475564880040) (lf 131952939434024) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 139103053652125) (lf 639585919246123016) (lf 139103053652125) (lf 139103053652125)) (node (lf 13872528070710259417144) (lf 8781713109969049321492) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946378253) (lf 105563585773596) (lf 1946378253) (lf 1946378253)) (node (lf 4362559541) (lf 1135043461646352504) (lf 4362559541) (lf 4362559541)) (node (lf 64328745918533) (lf 7231763265011608305676) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023808577) (lf 990879885126402080) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 106113677893785) (lf 116560715481146) (lf 106113677893785) (lf 106113677893785)) (node (lf 1026937276964864197) (lf 1044913185855266830) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7449976939) (lf 130851279847436) (lf 7449976939) (lf 7449976939)) (node (lf 3293467) (lf 8560280149878373056580) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1044957166320730192) (lf 1335429)) (node (lf 15369347235) (lf 16644636792) (lf 15369347235) (lf 15369347235)) (node (lf 745551) (lf 107764152565786) (lf 745551) (lf 745551)) (node (lf 1639378441399517284) (lf 8191020979543525720078) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 147336437276676) (lf 3342701) (lf 147336437276676) (lf 147336437276676)) (node (lf 1433647) (lf 1080966175619760156) (lf 1433647) (lf 1433647)) (node (lf 122609976631447) (lf 14899634270) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007219) (lf 9445804900524521013262) (lf 2007219) (lf 2007219))) (node (node (lf 10671546515) (lf 13423181963) (lf 10671546515) (lf 10671546515)) (node (lf 1515699) (lf 1135012670757371968) (lf 1515699) (lf 1515699)) (node (lf 123710025162911) (lf 1044909887320178696) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816699) (lf 999906875724562458) (lf 17114816699) (lf 17114816699))) (node (node (lf 120957017759884) (lf 139648580960286) (lf 120957017759884) (lf 120957017759884)) (node (lf 8523341883) (lf 1112511162878771208) (lf 8523341883) (lf 8523341883)) (node (lf 15906676933) (lf 792710503452590092) (lf 15906676933) (lf 15906676933)) (node (lf 141303956119745) (lf 8707908125872637149216) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 140752387571806) (lf 10000343173)) (node (lf 3154452519) (lf 16644964472) (lf 3154452519) (lf 3154452519)) (node (lf 15906611405) (lf 12013797408) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167084) (lf 87970459942926) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95668115988618) (lf 3506553) (lf 95668115988618) (lf 95668115988618)) (node (lf 131403519221903) (lf 9150539909450900865052) (lf 131403519221903) (lf 131403519221903)) (node (lf 16846151899) (lf 999920075568562268) (lf 16846151899) (lf 16846151899)) (node (lf 8389566565) (lf 792714903646765076) (lf 8389566565) (lf 8389566565))) (node (node (lf 88520954929289) (lf 1135023663659057236) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543157) (lf 7822284277342989189172) (lf 4362543157) (lf 4362543157)) (node (lf 53332689952801) (lf 8781532959386884407304) (lf 53332689952801) (lf 53332689952801)) (node (lf 139104664527069) (lf 17180917786) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122606352326799) (lf 12886310976) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592305) (lf 16577036300) (lf 4362592305) (lf 4362592305)) (node (lf 66527500755045) (lf 8707583855704349605900) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178761) (lf 1071953475720052784) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 9445777922907221852254) (lf 10134560903)) (node (lf 57727649128457) (lf 1080969473886257176) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107603027) (lf 999895880608145456) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735727) (lf 107761669537806) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83417800140907063963435012) (lf 11678081070) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030849709) (lf 1135039057962696732) (lf 132503030849709) (lf 132503030849709)) (node (lf 12839492374438441811996) (lf 5903588682303826657288) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1040503) (lf 129752305074196) (lf 1040503) (lf 1040503))) (node (node (lf 10404368998033204142098) (lf 105563317338136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711622825) (lf 131956697792612) (lf 16711622825) (lf 16711622825)) (node (lf 1859683) (lf 8560289124092278980616) (lf 1859683) (lf 1859683)) (node (lf 140204578824383) (lf 96767761055776) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 53330676293661) (lf 136351119769646) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231119008) (lf 806232303759261710) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136904835899593) (lf 9445615748240659480588) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293455) (lf 999906875724660804) (lf 3293455) (lf 3293455)))) (node (node (node (lf 92919001325701) (lf 3490145) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521225897) (lf 837764099160358940) (lf 128105521225897) (lf 128105521225897)) (node (lf 121510330785989) (lf 974928) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507057856689) (lf 129751902421006) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117110136316053) (lf 864774700667502616) (lf 117110136316053) (lf 117110136316053)) (node (lf 483379) (lf 1080969474959999016) (lf 483379) (lf 483379)) (node (lf 9298167940976811278492) (lf 8707502788712033533960) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153058410315284712) (lf 87966299193370) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2214830101) (lf 125354795368476) (lf 2214830101) (lf 2214830101)) (node (lf 8389091381) (lf 135804450734131) (lf 8389091381) (lf 8389091381)) (node (lf 13134604255219359170628) (lf 8190993956846249820172) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 70926889394241) (lf 1153009474127659040) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 864779649745649816) (lf 138550948364346) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1026937276964839556) (lf 1071955127135223822) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7449960547) (lf 8707854071681992327180) (lf 7449960547) (lf 7449960547)) (node (lf 3211553) (lf 8781650085962545086532) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 548869) (lf 3457321) (lf 14764703824) (lf 548869)) (node (lf 1008911880453062808) (lf 126456722931776) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 15436792008) (lf 9932529684) (lf 15436792008) (lf 15436792008)) (node (lf 16040960235) (lf 8781650055176219508748) (lf 16040960235) (lf 16040960235))) (node (node (lf 900803497552822404) (lf 3457381) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7181033507) (lf 1035922482765021212) (lf 7181033507) (lf 7181033507)) (node (lf 134705007206549) (lf 129754385449040) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153054011731837104) (lf 8707854072781503954958) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7822230218758660702340) (lf 954848892238331932) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466531) (lf 1080990365681238056) (lf 1466531) (lf 1466531)) (node (lf 53332690001951) (lf 81372987424776) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523849851) (lf 1062937480237678618) (lf 8523849851) (lf 8523849851))) (node (node (lf 1946329101) (lf 139648446742556) (lf 1946329101) (lf 1946329101)) (node (lf 8389042205) (lf 74770213453832) (lf 8389042205) (lf 8389042205)) (node (lf 130307497681093) (lf 5903624713299868942348) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304359002337) (lf 130852622024736) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1335435) (lf 3408183) (lf 1153049056546455632) (lf 1335435)) (node (lf 15369412777) (lf 138552693194836) (lf 15369412777) (lf 15369412777)) (node (lf 1486246157188972610) (lf 974874) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104127639725) (lf 882783596853805070) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828891447050372) (lf 3342703) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026184060943) (lf 8486367050803601473564) (lf 61026184060943) (lf 61026184060943)) (node (lf 6376104027) (lf 16577790056) (lf 6376104027) (lf 6376104027)) (node (lf 2056403) (lf 990873288056193044) (lf 2056403) (lf 2056403))) (node (node (lf 7895918115861830975622) (lf 837768496066019380) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 1144031964640034902) (lf 1564851) (lf 1564851)) (node (lf 140202699579551) (lf 720650712538939400) (lf 140202699579551) (lf 140202699579551)) (node (lf 8389615725) (lf 120952453726234) (lf 8389615725) (lf 8389615725))) (node (node (lf 52229017165851) (lf 105564391079976) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575599) (lf 806222408020246540) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798886) (lf 999876089398640652) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9482770506746634698944) (lf 107763951239216) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 140753327095916) (lf 13221601413)) (node (lf 11342766215) (lf 139654889193596) (lf 11342766215) (lf 11342766215)) (node (lf 7449747535) (lf 96762392371248) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 8781370833098833657870) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 3383707) (lf 5570256915) (lf 5570256915)) (node (lf 1071953480082833550) (lf 1080987066340999196) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 68725718605909) (lf 1112518865097424988) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114405) (lf 107762072190996) (lf 16712114405) (lf 16712114405))) (node (node (lf 6789122479188201341064) (lf 136355549110392) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3825541145) (lf 900825491073138746) (lf 3825541145) (lf 3825541145)) (node (lf 70925010214945) (lf 120955406614536) (lf 70925010214945) (lf 70925010214945)) (node (lf 1153060609204256988) (lf 1153042459476590618) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 999887088878010510) (lf 15436447846) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 70922862469153) (lf 1044933529236733964) (lf 70922862469153) (lf 70922862469153)) (node (lf 132506789404901) (lf 96766418878476) (lf 132506789404901) (lf 132506789404901)) (node (lf 3326217) (lf 130853695766576) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1171591) (lf 3490139) (lf 1171591) (lf 1171591)) (node (lf 15637749927) (lf 8412426952121298173980) (lf 15637749927) (lf 15637749927)) (node (lf 14698602707) (lf 1062946277069520944) (lf 14698602707) (lf 14698602707)) (node (lf 1080995317913796782) (lf 9445615749340171108366) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 86321931657363) (lf 14228217940) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030833321) (lf 963864888861179934) (lf 132503030833321) (lf 132503030833321)) (node (lf 139103053766813) (lf 8190984947447971807240) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023655) (lf 8707854076080038838292) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236565) (lf 139648178307096) (lf 18143888236565) (lf 18143888236565)) (node (lf 1007675) (lf 1117024664016584800) (lf 1007675) (lf 1007675)) (node (lf 15772475619) (lf 9445777875628221857800) (lf 15772475619) (lf 15772475619)) (node (lf 9445881518900173848766) (lf 882793493264105504) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10625756967207516225560) (lf 13423247412) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1459221260487139394) (lf 9529876494) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136904835670185) (lf 1062926485121794060) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326229) (lf 120959433146436) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286739) (lf 3244331) (lf 15972810832) (lf 286739)) (node (lf 1368227) (lf 139650862661696) (lf 1368227) (lf 1368227)) (node (lf 15436791942) (lf 1044933529773604884) (lf 15436791942) (lf 15436791942)) (node (lf 16846282987) (lf 8781713105571002810380) (lf 16846282987) (lf 16846282987))) (node (node (lf 900812294652502148) (lf 3457383) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 163834346553378) (lf 6862999529118679597084) (lf 163834346553378) (lf 163834346553378)) (node (lf 1098999269653364884) (lf 140746079264848) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 974931) (lf 8707863079980758712334) (lf 974931) (lf 974931))) (node (node (lf 5838675991) (lf 1116978478823964700) (lf 5838675991) (lf 5838675991)) (node (lf 12416622741) (lf 9372080988917983051816) (lf 12416622741) (lf 12416622741)) (node (lf 105785658228184424664186958) (lf 8781316786604770230280) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523833403) (lf 990888681219162138) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521223348365) (lf 13423067166) (lf 88521223348365) (lf 88521223348365)) (node (lf 1423205656265392156) (lf 74772159815688) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 130307766132933) (lf 81373255860236) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304358772929) (lf 8707854082677108604960) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 872488965) (lf 3195197) (lf 127558113624156) (lf 872488965)) (node (lf 15369412741) (lf 16107962464) (lf 15369412741) (lf 15369412741)) (node (lf 1925339) (lf 127555362160666) (lf 1925339) (lf 1925339)) (node (lf 139104396091597) (lf 999877188910268430) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 25840603750407) (lf 3506547) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049777679) (lf 1008916278163537948) (lf 61026049777679) (lf 61026049777679)) (node (lf 6107586587) (lf 16577822828) (lf 6107586587) (lf 6107586587)) (node (lf 1728691) (lf 720657309608706068) (lf 1728691) (lf 1728691))) (node (node (lf 18143619751945) (lf 1135009370007896122) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564823) (lf 138554572636284) (lf 1564823) (lf 1564823)) (node (lf 1144037465621446814) (lf 8707583853505326350344) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 8389501021) (lf 130849266335770) (lf 8389501021) (lf 8389501021))) (node (node (lf 52228882915351) (lf 126455112319016) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325087) (lf 720652909616037900) (lf 12819325087) (lf 12819325087)) (node (lf 16040927463) (lf 1152998479010938892) (lf 16040927463) (lf 16040927463)) (node (lf 3195139) (lf 8707746005082144538672) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3342667) (lf 8781650099156684619868) (lf 1105927)) (node (lf 11745419399) (lf 1080956279746527256) (lf 11745419399) (lf 11745419399)) (node (lf 7449731087) (lf 12013928496) (lf 7449731087) (lf 7449731087)) (node (lf 13503584176538449985582) (lf 96766553096206) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 945853788350218387) (lf 3309953) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1450033) (lf 8486529180390187106332) (lf 1450033) (lf 1450033)) (node (lf 53332555767837) (lf 1112518865902731368) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549845) (lf 990873288056635412) (lf 16980549845) (lf 16980549845))) (node (node (lf 828750302635278472) (lf 1144052853146370172) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622761) (lf 9298167921729048674362) (lf 12416622761) (lf 12416622761)) (node (lf 141302345490593) (lf 130851011411976) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457138711704186634747966) (lf 1153043558988234778) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1318945) (lf 98967723868206) (lf 1318945) (lf 1318945)) (node (lf 141300197744801) (lf 1071955127001006092) (lf 141300197744801) (lf 141300197744801)) (node (lf 132506789404873) (lf 8707655913298387664908) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260685) (lf 8707854091473201627184) (lf 3260685) (lf 3260685)))) (node (node (node (lf 22541666164741) (lf 3293533) (lf 22541666164741) (lf 22541666164741)) (node (lf 12416589993) (lf 900812294920142876) (lf 12416589993) (lf 12416589993)) (node (lf 1744981) (lf 13154803780) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 1044913185855504398) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108525670547) (lf 15301959780) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497320616) (lf 131954818400286) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103322218701) (lf 5460875831733246869512) (lf 139103322218701) (lf 139103322218701)) (node (lf 113643749955258445950943288) (lf 8707863083279293595668) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15944730714125) (lf 95667980976156) (lf 15944730714125) (lf 15944730714125)) (node (lf 137451705688242) (lf 1117024664285020260) (lf 137451705688242) (lf 137451705688242)) (node (lf 1876069) (lf 639588114645499916) (lf 1876069) (lf 1876069)) (node (lf 70927023841377) (lf 8781532972581023940640) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 123705863954589) (lf 138550545711156) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840344261) (lf 990890333842407438) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150666052579047833768) (lf 122055186694156) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162395) (lf 130855037943876) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1106053) (lf 3440943) (lf 1062970465587003472) (lf 1106053)) (node (lf 12148088995) (lf 15302459492) (lf 12148088995) (lf 12148088995)) (node (lf 128106595131529) (lf 98418102239258) (lf 128106595131529) (lf 128106595131529)) (node (lf 1639378441399517284) (lf 666610815545278478) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 147336437276676) (lf 3244397) (lf 147336437276676) (lf 147336437276676)) (node (lf 130304007577741) (lf 7084387479601361141788) (lf 130304007577741) (lf 130304007577741)) (node (lf 12618104422856248672278) (lf 14764925020) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056437) (lf 8781695092272004923406) (lf 2056437) (lf 2056437))) (node (node (lf 10671562903) (lf 1008893187278503966) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296319124) (lf 1135006073687605300) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 140202833862875) (lf 9127018504) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980598971) (lf 107757508788250) (lf 16980598971) (lf 16980598971))) (node (node (lf 87971467526284) (lf 16107421726) (lf 87971467526284) (lf 87971467526284)) (node (lf 8523358271) (lf 990890333439754248) (lf 8523358271) (lf 8523358271)) (node (lf 15638241477) (lf 8781316788803793485836) (lf 15638241477) (lf 15638241477)) (node (lf 141304224555201) (lf 8707863089876363362336) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 127558247841886) (lf 4630618117)) (node (lf 1026919682362589316) (lf 16107995236) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 14832738501) (lf 135805658841114) (lf 14832738501) (lf 14832738501)) (node (lf 139104127590573) (lf 1152999578522566670) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1216014783430770703) (lf 3424633) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 131403519221927) (lf 1117002669220626460) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832853203) (lf 16577839214) (lf 14832853203) (lf 14832853203)) (node (lf 8121131109) (lf 8560009907512451268628) (lf 8121131109) (lf 8121131109))) (node (node (lf 10330428900450345582600) (lf 1135012668542779456) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 2023575) (lf 1144046258425413678) (lf 2023575) (lf 2023575)) (node (lf 70925010329693) (lf 107761266884616) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719085) (lf 15570108442) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521357582479) (lf 11678351406) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325151) (lf 98415686582284) (lf 17114325151) (lf 17114325151)) (node (lf 16040911015) (lf 8117288045344570212364) (lf 16040911015) (lf 16040911015)) (node (lf 3326211) (lf 999895880608383024) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543626759) (lf 3260753) (lf 8781713149551467921500) (lf 1543626759)) (node (lf 1384489) (lf 7084360455804573614104) (lf 1384489) (lf 1384489)) (node (lf 184724396580942) (lf 990890336124108848) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192090799) (lf 8707655914397899292686) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46731190542357) (lf 10604339230) (lf 46731190542357) (lf 46731190542357)) (node (lf 167130062790696) (lf 1080990364875931676) (lf 167130062790696) (lf 167130062790696)) (node (lf 12839366271999406669852) (lf 5239505895649074839560) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16443416757) (lf 120956211920916) (lf 16443416757) (lf 16443416757))) (node (node (lf 50031738724379) (lf 11543969816) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526425) (lf 1117024661869101120) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214564941984) (lf 8707854069482969071624) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358887615) (lf 1153052355081388058) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 53328528793625) (lf 125356003328046) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197630113) (lf 78068748337166) (lf 141300197630113) (lf 141300197630113)) (node (lf 136905372803301) (lf 8191237151226128269324) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211535) (lf 8781713125362212110384) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1188972293469052932) (lf 3318163) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15637881001) (lf 1080956280014962716) (lf 15637881001) (lf 15637881001)) (node (lf 51132995510293) (lf 1071964475467087940) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192074417) (lf 120955809267726) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117108525703317) (lf 16912572540) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080969475564863656) (lf 1080962877890134056) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9298167940976811344076) (lf 78074452492296) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141303956283625) (lf 9445795896623801139220) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129237069837) (lf 13423050780) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362559517) (lf 1144050660901109880) (lf 4362559517) (lf 4362559517)) (node (lf 107598678076773038304280644) (lf 639588118269378572) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023611969) (lf 999887084515360800) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 123705863938201) (lf 123157785346106) (lf 123705863938201) (lf 123705863938201)) (node (lf 954875284611965060) (lf 1044933529370951694) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315742819) (lf 140746884644876) (lf 7315742819) (lf 7315742819)) (node (lf 3326235) (lf 8781641078763290329156) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 1071978764487606352) (lf 1138823)) (node (lf 15369412771) (lf 16913072252) (lf 15369412771) (lf 15369412771)) (node (lf 876623) (lf 135802839924762) (lf 876623) (lf 876623)) (node (lf 200119438647396) (lf 8559955861018387841038) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 95118293049477) (lf 3162479) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 9150422815860589019164) (lf 4228259887) (lf 4228259887)) (node (lf 14430134423) (lf 16577708126) (lf 14430134423) (lf 14430134423)) (node (lf 2056439) (lf 720657306387431444) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 16107536523) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 126457260376166) (lf 1564857) (lf 1564857)) (node (lf 140202833862815) (lf 1062924286098096136) (lf 140202833862815) (lf 140202833862815)) (node (lf 16846250171) (lf 1044942872669356058) (lf 16846250171) (lf 16846250171))) (node (node (lf 120956816359564) (lf 11544100904) (lf 120956816359564) (lf 120956816359564)) (node (lf 4228243487) (lf 1044933528968298504) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 882782497342177292) (lf 16443547845) (lf 16443547845)) (node (lf 141303419248833) (lf 8781695102167609573408) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1122437) (lf 3227973) (lf 129757942218856) (lf 1122437)) (node (lf 6912548903) (lf 16913399932) (lf 6912548903) (lf 6912548903)) (node (lf 14832738445) (lf 990879885126164512) (lf 14832738445) (lf 14832738445)) (node (lf 8855504637150434525356) (lf 8117288046444081840142) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 783713206178758790) (lf 3187075) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384938639) (lf 9298113862040845713436) (lf 131403384938639) (lf 131403384938639)) (node (lf 1126021967399051474) (lf 1112511168515915868) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 8389566549) (lf 96766955749396) (lf 8389566549) (lf 8389566549))) (node (node (lf 88520954912905) (lf 131956428857440) (lf 88520954912905) (lf 88520954912905)) (node (lf 3825639465) (lf 8265006135112823734324) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329633) (lf 9127460872) (lf 70925010329633) (lf 70925010329633)) (node (lf 1153060609606975724) (lf 999920069864292378) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 122608365609119) (lf 1638572) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362543137) (lf 990890333708189708) (lf 4362543137) (lf 4362543137)) (node (lf 57731273498665) (lf 8781370831999322030092) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211529) (lf 120958090969136) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3490133) (lf 8781713150650979549278) (lf 11208302727)) (node (lf 10920940896786848227366) (lf 131954818351128) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5704933395) (lf 999895882286219312) (lf 5704933395) (lf 5704933395)) (node (lf 131407411994799) (lf 8117450176030667472910) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83418980732527781374738436) (lf 12080734260) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783081) (lf 1144046257217454108) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709890978005) (lf 7231754255613330292744) (lf 123709890978005) (lf 123709890978005)) (node (lf 974951) (lf 130851816718356) (lf 974951) (lf 974951))) (node (node (lf 10404369013426501156891) (lf 13423018008) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622809) (lf 131956832010342) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 8707863076682223829000) (lf 6913040483) (lf 6913040483)) (node (lf 140203773386943) (lf 8117360113933724549152) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53330676293657) (lf 138550143057966) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620231053472) (lf 806241099852414990) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 136904835899561) (lf 9395896332) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326223) (lf 1044942872669454404) (lf 3326223) (lf 3326223)))) (node (node (node (lf 110511187370117) (lf 3514795) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104984289417) (lf 864785696924631068) (lf 128104984289417) (lf 128104984289417)) (node (lf 121510330785941) (lf 2023504) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419347121) (lf 130851414065166) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 117110136348821) (lf 1008889888743620632) (lf 117110136348821) (lf 117110136348821)) (node (lf 417827) (lf 131954818482216) (lf 417827) (lf 417827)) (node (lf 9298154428528259072156) (lf 8781289765007005958152) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445854497302812360888) (lf 10737680410) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129505521685) (lf 126454307012636) (lf 51129505521685) (lf 51129505521685)) (node (lf 8389091357) (lf 806221308240166920) (lf 8389091357) (lf 8389091357)) (node (lf 13134604257418583777348) (lf 8559928838321111941132) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 70926620958785) (lf 120957017227296) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1008894837821505688) (lf 139650460008506) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15503909065) (lf 1153019920428040206) (lf 15503909065) (lf 15503909065)) (node (lf 8255299691) (lf 8781641047976964751372) (lf 8255299691) (lf 8255299691)) (node (lf 3277089) (lf 9445732872617296904260) (lf 3277089) (lf 3277089)))))))
set_option maxRecDepth 524288 in
private def p38997 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f0464f8c9d230246746a480410826051404351a1888a112473c519f888a111c81d519d805e097485f519b8b5e104420551998e4a186a8cbc7ab0cba1e928c7d197231e10e48c986711435465e21e84391fce46562a08ff0a31f10e4222918f1fd1207e43b881ea31f10e4215918f232619c43aa83ff0cc9464e2238feea32311147f4518f887a10e422384490a6610a429585290eaa3fdc7328543037a3dba8c6c1bd0a55462e42d887108a6107426b5139806e44e28c4d035202214d481e5187809610dc24283f6a30b00d40bd8096a3070224043835b029546060db81bb067145fe11f9068a2fb150c22c517b806a02748bcd0790c3145de43b889aa2eb10ec0555173809a0fea8b8c35b029d45be217852a929f047c25147658dca1d9249cc30301ea0d4418b436d860a0db249bc1b31b9524d649a894f126e1db449c494f8eea1dec4a7516d85520e4a8b5c0710fab1f5445f87bca2d3024c8b3c323063e0732891d12311e945962a684fc909f213c2135163907a214a8b0c03722bf02648aec45322b71f4c41a885a86db0ebc1b647018dc61c028acc3ab07b5455e04c87cd00e6455645887c0a2a723d43bc88ea9213242448747058dc61c12481c90306fe24628a8c2c304a2199247fc46f09ed231e218852d11fe14a2462c8c7118942763eb89319182225248bc6e3213924561af909c91ff024c1d488fd824607120ecc1d91262245c47f41d9922a076447e491583be24528a7c3a907b125263b68948a29b024c8a5c323063e07128a4c4ad036605728a3c1f907bd4516061815ca287025c001815ca2830dd4471483d918220f289fd0e507d544f60ae913ba0fe1f2289cc09707d244de3e98835108923ee43988bf10a1075646b81d511a507660ec88fa922f07540ef8916a26b0ecc1615133812602446dc8d9b036635c2898c8e311ea1dd447c512f874e44ba87fc6e306ba43fa897c24505be0b0a896c6e30bbe1bfa88bc6e321fd44461da8666a1b71b34888494586aa0eac17583da8cab251432a493f927e1dcc4a44861918e218284ac25f0636425440147f98636436c3fc4945a22e2512895c18b1b4924264848779122144a637287110ec12176461885ca24f02440fc8196a24b0c0c1a686d1062d209618d86f3104a231e46388b2a24723dc3bd88e2900f22a4403512186420b0a88fc0930a3e071a88ec09105d20a6c01380192225251649c877f128922de45c88b6a2371b343a0491583ae245288cc7b91179445e3b987751261440e1829102a22b1c4439f48bb900e22a445d510f86060d3418b491b9236443a889c62d046d246e3b9877f1272246c49987110c621cfa888c6290e7d443e3bc877f126d072e1db81c4838f071c19781caa21b05cc6cd510b91821ff2781c3651e0544263688740a20f1b443888740a20b158c2d05103874a0db2447c8a9111d440637186cb06a61bfa411c8c310451eee3dd88250635222e463888a8fd304d418d90950fd143fe36286fe9d3f060c74f50718d520ce24a6c7110d611fae0bb81691d651ee63dc87ea92970c148384935929625343b88934a1fb17ec30d42c98e221d8a163c2c7065a0b2287dc191040d43e610782548fcb228c3f2474788c212423a1c7470d2e1d0a87bc3050e2e0dca87ac6e90236118425150f38dc61b1c86750c9860a0db241bc6e321e50f26367874487270e4c1e4831b212a20da2b4c6e321910f86373824d0ad216e20a8c6970d4e123a0a4c151064605221efc3e1063e0f7a879c35d0d921c0a5bacb5716ea1dc45bb50f18326011c05250ef8da61682876c35b050543ae0c790e98122010c0524891829e06fc19c47b586ae07c40a743d387a60f3419c45c5908617143da8890a1cf024414c8441008a029a872c89721c722c441f50e186aa0a0c86fc32d07b512663708498a1bb10fc0218195014941b61ac8704902f011c83642b385660c6c40b90db917220a24a0c6e31281436604880470876029a4a0c35d0e0919564a689410eee24d2249c6e90caa10d423385210e36128c1978764891b123434d8492a1af1a5c353848aa1ab0a4c05350d38236053a868c309023a41ca867c35d0e054336218802aa1970d7c38250c986be1c0a863c0930175431612885630b71430e36386fca183048c29383b709461a9c3b250bf813242f616990bb8f96230440d50b9812602e405d8089010e048c1d9835b20e542de45f880aa16b0f8c2b9803307d542ce2b98618a1631364857c7cf215b228c43650ab88c61ac2409c7b5102542a63038434a14f04fc08050a587d61ece3d9883ea1471cf4358480d91822032850c2a7016941ee83d880ca13f1804151828aa13b1b14380509b84fe022284cc8c311551ece3d987cd0131425e2fd8618a12b231c4125093874e0b32848c2710111423e09781e2a11b202c45f87c8a11709e40445089806e026283ac3b70e2241d2843c41f051542163e49083917e1f52840c13d067141fe45f87eea0fb1fc483dc8c10fad41e644d88770fa121f643f887ca0ef116c24b50758dca147c3c3876481e7039c079802aa0e71b9c1248338a0e30ec438e8370a0df0864114802aa0db10ec1fc4b7186ae07d40a54b0996e216fc5844b65849216e25b1cb630b7a2d92835c11b094509ae13e826b067141a62af85a6a0cf10cc111c215044600aa376c6db0dd9) (ReplayFast.packedGroup 6 0x4aa601b92a68f8f20d43e352a7811e1152878c437012243c2047c8530f96025a046c08d002e023a952c6cd0e7d4a8e20e92a18e5e136284cc31b0d2642644135213883a484a11dc277067108ce11d801d046502ee0498065057e02ea94fc463097d4a7625b86b0a53748dc3325257833a25b2140c28106713bf677e818124ad3bf66d981751df94a6640987f4a43f1e9c90f87a88fe323043f85297a52e05e40c28efca52f3dd40b58f26a21700a4083486ba21621aa94ac6f70f554a4e12e8074a5231efc3e5c8c10f954a3e02683f89147228c0bc818b1c25228e70d81711c5921b643688a310814a3623b8e18a51712d427c52898e564752943d2871bf205e46d3528782ea063479f52858e361d92941c72f0c3546263959050961f00bc12e809921760b5a586c02f23112c0e5868b030ee62c3a940c31f058949fe85d82d4a4fb15bc11b527b80b649e601e8084a49349240a34371860a0ebc1b852078122481a6cdcd9b030205ac0c28da49b3749e40c681791b3549e66db81751e0144861d3912107b147ae20f841d0e5e47aa93bc72d206149d65078a050ee6282a939c54509b13a2e395872f1d1523f61d988fca4e3097416b526f87820b52936c72f206549ae00d8029046947868f191e0904320d44105269840607fc1ab83daa4cf0584007828ea4cb15bc917526388c21ac2930c2750286021292ec67524b9497e37d8338a3d747ac30d525d8df61e8a455c8ab0d25494620e9250a4b7008c11a5259804608c292bc16b1b41495614e9253834602f2928c38b02be41fc416524f806e15cc852524d822e460a925d1f510a5225644a88c110a549163d3920b0cd120fe21b92449017107c20d90b30ae6224c44b88bf1162202c41f828b000a0faa3f0c0df0f7e01de46087e080eb01dc0008074a4930cbc1ec47c185ae1f04458881ca27f42cc2b9913ea48b491427b5247890611f491b47b5822e1ed2922c48308fa48e23f1c8b10fc522de061816090f722dc43d47ef8fde22fc41d5243848a0b121b7c30506dd49060979145247f078491ec7ef117e1fea91dc045239d459625a9164900320d44005239886a48de307860d0d6148d60de91bc817b024c05e523387820792909d21306ca20443f9815ea46346ac19c86fb0f5548be14d8234a45b08dc1878338a22b12d48f191150a5948ae0c884f8a453097403951bd8a9e46f2913c75f0a59489634c86a50e89488e3aa866895130a6c544522189ce10d290fc6c50e89487638b836ea43700ec0525219a0fe224a417c8c1105d485e1ab83d8a42b14dc26c5213883e479a908d0b71125483e0a18338a28b10748a2520d827e021a905c29d07760b52904c29b1391481e02280a4a40b016c863520386ca0e2a44cc899071620c645188308fa720d43e95201827e040a8ffc175013547f62a38458a3f719d43a986688fff228c3ff51f990360b528fbc80b117e20628f4d1e9218d47d6460886aa3e70d944fe51f18126473c00b80b8a3df225446091ed90a611628f5c899215a13628f4c41f053a479e1b2828ca3cb12d429651e3896a1d542a5852ca3c3153421f8193096a14b427c84fd0eb6477e367873ea3a702448e951dd830a13628edc3c305a9476621d80470b2e0fe28ebc09323a5475601791c4a3a7016c05c51d18302026a8e7c43f012647360c980a4a39700bc04c51c988b20b5c8e3c81f10b1471620f919ea3871ba43728530a36b10a48d9c6e90dca14a28c9c3290d5a16e28c8c42b0b5e19dc333518f8b8a0faa8c4c0970f921f2c45f88c10fde1efc0ae800900e506d60da9189231e10dc8c88547206946468c784372312112473b9191231e10dc8c4842d00ce46cc7bf518fa3121114224918f0a8e3fa48c980671cb9464e2168f69236646d28c7c1b51fe11be637c86b0a31306d422485410a8613047408f892312019c21691b2a28700bc039489b82d24614061913c8fe7228c3f947f98a8640ca0dad1932322111c20e8533085206d421b87f90a8640cc0c08755013614b43e481a3117e470c79947f9836a10dc8c89193231e111c224841f083a14cc8e287f92286226c3979044a28710b48a1806701711fe68c7844708921fe48a181bd1f21471621b84490a6610a43aa852d0ff2471c0ba91c4a38f3c040de8e2ca38b107421485330eaa14b40d191c48ff3112420f91b11f0a06f473e41b5889239748c884470a6610a48e3852d0eaa3fba088c15f02c204443fc81b4a38f464c8c8841d034606f48e38efb02ea47128e3d193083a3c640b491c581361f2445f91c38fde46fe1b2815ea327464c21b843f1ba9464e8c884490a6610a48df843b232639743aa852d037a3f9c8e0c5431ed146fe22384491af237b429984290a8636d46fa81bd237b1d5429651bb8082022a8dcc0610826102a8dbc2c30cd946d673b84371cb946be21586750b5e19928a1ce65086e3a2244dc429236a1d5429681a3235e39f471581770c36224c44d88bf10ee1fbc3e89142a35f06f47c28eff02ee46ba8dac42d1f0e39fc03391b3837a02e28cfd1a5013146468cf9190a3631cbc0c691af8c3641e404d51ada2ee21ba8d5c3cf07aa0ce28d4c42d234f0c24183802aa34b41e430d51a384ba2bfa8cfc437088a467c8d0d02d0a863e028cfc445087637bc8cf91a100ce466c81b842d218e02e414e82bd057e)) (q (ReplayFast.packedGroup 6 0xa5c05453c1812e4efe3f287cea7231b2c9c853bd836622ba9ddc4390b1e44b299dc03f26754ee622681b3016d4ede08086d702051c5e38b8370a76b06f48eb53b3817646048eb53b18aa213f29d7d13707d54eb630593ab8c121ac29cdc43d27354ea611882350b360c5a070c029018208c418580e0a74f18048e587d3109d428e21e843509fa182c85153a5a53a1ac43058434a747180441453a18c02211a9cfc56f07d54e7621c8434a73718fc321873b0d114e662dc86ab09454e5e12b8072a58310e496053958c0e19bc96c5393842216b42b6539186a61c029c7c0cb08d94b062ce928e82174b0418b41058216006c0825291a3964a448a1538da49e0af405d81bb036e460413583d105e94e2e44688730af14e2621e863b270f1cf494e8434a70b0a541398049046a00a40815383a522025a9abc607052a4d5a9c0c18908ee44e29bfc7cd22aa01c299bc041266d4df613480848e6f1cdc358537b887a4de639d863a92931f443e48813210625229bbc439082616748965375a11a427a9b9c47707d14dc614a92b6a6df0d3c9b6c6d7062d4dae3e4809ca6d301342ce83fca6cf1eac3d487110ed11c761d8871d0ed14d962b185b8910b15e44428848a6c7421c9205361889e4d7e15692408637223c18d535d8172018c19c535b88c2128a9acc60726af19cc31f530f889e4c3a9aac7f3084d4d4e303866f0c7d4d46256884f0fee05729a7c4a902c14ade01f867304e20bc495e82f7056e4adc840c14521014d362508126a6971f4c04b5349815e056a9a3c4390b32190c36783fca68b1b3c3a053438c8613cc1fe53418eaa46ba99fc04302114cf6022829301454cee13c8084a673119406753378826018404353358cea46f43aa930ca6671d542945331818605cc0ae532f8e420dc2996c11d024200aa995d08301654ca6392861ca64f095c16953258b5e101a991c06100554c86394861aa63f43d4204531d85424c743eb80b4a63b20342fd82a1108e004c14552cda59a0faa98dd31505154c6643484d6a62f4aec0425315902a213a989c27305ed4c4621d804701494c3e02890a0a61b10bc33245ab842216aa985c87711194c2613f82f4a60f1f2404d530580ce0a7405f5303841e00aa980c4a902bd4bfe24086b0a5fb0f5c33c82f4a5f7062401a809ca5f3012c1fe52f78c36109426c52f58b16167c35852f38b6e43e21f6c47707d94bc63aa87a6a5df04f413452cf80924b3a976c04100c2104c04452e7a0fe12a4973815ca5d7209c46452e9a0fe12a40b092e7802220a2972c4a9116d4b8e01f827101094b0e1e592c2a5c300bc04b5279827e49e296fc437009612141fe52dd857a431a96dc411230d4b662d78666a5af12b445752d580a202ca95bd2c301094ab609c8141067116ae2c285ab0ad9493e15e80bca483014405a521d8132000405a51fb8bf6463e150828ca2ff06cc8a4913d801202ca86ac5f5054e193a85cc54d23c942962d7840aa0ef019c8cd426984d209ec19c506980ce02e24a4c0b500160a2a48dc4372259233e01792b691870f8c8c74891822e2242460c05b217122fe0b3924091731dac48d48b1806e4292457c035227922b61f1924e9157183c8fd48a99292251a44fc6df22fd1fae0b787ea910f024486a46e18dbe41a22d4c6df0b51169636f85a48b4f1b7c2d343e987c60fa21f6c3e307d90f9e1f183e687d70f8c1f544978dc2125a43fc6e120ed1bc636d86f08deb1b6c37a46ef8db61bba379c6db0de51d4636e87508e9f1b743a748398b7a2d82186c2fb061920d6182921c8fdb20e43f648279172209a3dbc8350f6d205641a88148fef20d43fb47e7906a1f9a3efc8350fbd211e4608846802b230400a44b390fe12ca432c87f10c9217e43f885e910b22a44434877918622aa439c8c31109219e43b88ce906721dc41947b191621ec2414c8bf10511eb645f87ac909b22fc44f484b917e21ca349c8af0d25212645686928967219c25944279096109a423c849084d20ae42684269053211c213431b90560c6a413c82906351ebe413831a802b1ebc00a47b78f6e00523d8c7b100291eb63d68014a327024c0e3517587c615cc01992aca25b01041fc49158dc62452879c09122e9253e234894e85931b94164435d86ba44b24a2c78d1289430637290c0a1971b8c86550c38dc6430a836c6e320d9433e37190cea18b1b9c86240bf812602fa3b0c6e50ec10dce18283728ed31b943b447638dca1d8a054c091015102ae04880aa8147024405147038dc61c0a37fc6e30dfd1bf637186fc8ecf1b943b340cf8612033a18bc303062d2d963738b648b731b9c2dc40b9812602e2053c091014d029604880a4a0d71ba483544a38dd2128a351c6a32325177e2ef90f2a1bb024486e52d388de13e289ec16f018644f404e52d18b6e0952967c33902820c3c08052cd907a1efa965c04d086e120c964c59f07f94a7625c929ca58f0ad419c48a590ee22922c9c5830b261ac28bdc5fb22f54b163a6864ea31b12d42a6918ca55f04fc95752c387a24aea960c04904694afe3df87d700e202cc09481a303fd4aee02e92baa57b0f2c15d82f4a577017c19c52afa55e040a8e6c091087e473295cc5f50c9d4ade8a18071256b0d1c84a52b38e4a4ac62b7861ea55f008404252ad87d64aae8728618a437024421f81932435) (q (ReplayFast.packedGroup 6 0x112405a5559889245ae028916b01694cfe1818309267d2fee5fd8be5170253545f1555782ca13eaaaac2210db1554e4288454aaa300e4aa4517fa0fe420c226917eaa9f1fcc42b554d8f96552e4298454aa9315cc1f555478ce2533aaa2c5812539550e41e90b4a79300dc9e45541823e00aaa9fc5b5081d54f63f987cf013954ee37386e50cd954e608e802a81630144058439385a208f41c95537889202daa9ac44908a954ce8b18454aa6300e41f4552f88aa00e4a7d542f8d7650ba56bc5c115ad1ece01b87b307d154b6217952b8dce1b94332552980a201caa93c0690815549602894d2aa47012408055219caa35cc4568e4aa0fb174c3814b4d818605c483e4aef969a2ad40a98aeea0fb4ee483e9148aa3f012408281030606515a5aecaff16ba170c5b0551d8bea111c414551b9292026a28ac1a3092a1452857d0af09ad5466a40951790a620f49b9551580c21022a89c4a7088a211aa88d15b29ed543e1ff866c8a031f343e590e310a60fa4229846f0a6613ee27d84290a0154361d982c4a7bb059c9ee550b82d2026a2fbc7cb210617dc04b55098242045c0435507806e5292a82c03b284546968d2809caa07010420988c0a5cb42049be40e3a5ca038c1be84daaa031cbc26d533189524cc2a7fc365109e205414654fd87d243a643684d68c2b110487445f7800202ca23ac5fb051d06c630a84d8835b00cc1f184a910a6214442a883d108e420c8aa83e90bee17e4059807100e611d42388877035a06c41a3823d0f5d53ee8b183e8a9f305dca7bc037012d53d64038848a8471104a1154f38bce433a322c6b70dd918f631e842b0c8953c632d888184a216e23f6c7ed110153be01591a704960ce2389c7130e2a10d2a76c35f029d53ae31585d907de16823a7c3a10e9d53a600b80230471539e16094e5837602f2a71c2a30519538620a80612149537e21b8434a9bb10fc0c984f8a9b71ea43d386c5219d22c61f188b0a9b3019c86351198d7204d488c86f0a9af1b4449c54d5a16a45d4871841f10aa1152a69c44929a31154a4580b4a99f181c32054cd8e221d9290ac4a72429516e0d984ad28b602caa65c4b5086953260008096a98f19cc33354c5883e1862a61c44708a953063aa866aa97f0a4c05554bd8306023ca4054bb8a821142a5cc72509ed52de41488930c35221e0228886a2df45bc29483b70ec552d6105824105152016106820b04be20142bc54b3837a08129c6c677271952c6217863e900b21cc40254af885e13e2a56c54b266552ae021819501554f1e01893c6a5ff122497f54a9a94e456ca4054a7805e52960c18096a78751fc229532b83264f0a3ded32b0f79055e40687cb0bf6211c04d809902ae001414753858b224e12a51c6e30bd14eae322863f0e264eaaa50d1250465527e139829505ed1ec63d887cca93b06f405c549b8e76154427e9499885e18eaa4bc6ab0c21525630586090906524e23e86b0a92342149b0548f87ae0bdaa46d32b10a15216224948508a5522e3ef885aa91312a4a43c82910a15216428908325a9520e0d280b2a903150c229547f8f8e216a9c1c02f270551f639d84f690bb167442e547ba2ee216422a5479a0f20262a3bd15b013151d62548846a6a3030c9a85473837a493aa38c035013151be8418818a8db158c205546b8a9613f2a34c2a1210642dc8509467801650c2a32c351029544fe1f1913ea8c700840455461845a0412a2fc05123f60a8440987dd016151763038668a8b71f7c427545984ea0994111945781920ce2a2ac1a303c14d569aa8160a8a710448ec54518e4a190aa27c129020d513601580ed0471512e3e38072a8934b1ca23c1c10171511625e84bb0b0d510e2fd8828a88324c43fe543f8bf6211a9ddc417277550f63aa8664a877474c1d99204a873070c8e954378a2212542045435854e02daa19c2a1286317ec14548c180c2102c4608408a143113c850542f86821bbaa16c333058950ae42088450fca1f1ca13d42701bd50a627e84f90d9e1c4c3585427801201c2a12c0c327a54dce01c9372a8470a5c05354218346078aa0fc461091d161e2c385990d614f760188051278e1efc3de87f121064f72926d24d010d50760d292d4a837165c11b54198826461aa0ac05b258e09a4a0a5417867250560a1927aa82717d430c428184da0a0298cd07f263150462fd90b2a81f12b4a06c44b10514ff602d93fd28054b1e05c92c7218d502e1a88316a813082484f5407857e0b0419c540588fe4eb2a01c05b25c550060e093ff83860ce29fec0b9218e050c09d92c787664b1a9fdc03f00b642429fcc29d218d4fde3df87cb25c1127624e846ca7eb068c05f53f381964fc624d846ca7df087c01553d3834e12b40ae538382f64e0c9e3486380c6019419c44b188724f4a257c4af096211ec42f869290bb0a541194497a75a10d222dc45b092e11ec42e8862a7db17cc21a53eba47a078a9f4c14325754f9e0118236a7cb17ec147908d01351f6e3ff87daa7c700fc04353e182760ce29efc06b06714f6622693d8a7bb06949edd14501654f660d580b2a7af05244af53d58166421404b53d38b3a4d5a9e8c59d25bd4f3e209804b090a040c0848117279b0d440a753cb80a201c29e4d3af012d4f1e097807086d700ec052436986d20dac84c53c588820a6405453c38882) (ReplayFast.packedGroup 6 0x1acc46980931c5610c4216846f0d7e13dc299912703f2034477f81e5021a06ac79a845b0a9623a48a38f3d0a360ba445486cb0e0101be49d88db013624ec46a8091033a073c0cf80ff01a21acc4698c271846024c715842d0032007c110822d010a23641fe8d1700de3c64ac48f24927724ec0ba818d1e65250e4a18eff02ee3dfa4a1c16903063cca49dc93b1286121423781750f663c624a1c93b0dae1acc887894302ca024c10381fd09d615342a891670e024a9c0b791231e794a9e8918ee0927705943598431085a0064012810309fe1b44892893b1287250c0b4816f1d61250e752817b1dfd24ee0b2842d086213fc27c80250032040c04981fd0a9a154483a91670e0224ec0b791311e7924ee8988ee0920f241c4a184d312751ace9e092a70122368c35980f501fa10c4216836502f223846f690f709fd4f0635980f5278205d446a53c1a7821acc09480931c563bfc09f8d1727cb00bc9bfc05126fe02629e0d2a701224f040b58da2a7830604953c6b301ea2352605c3ad219124460488910980f301c71e81a71cf1301e0d981a51f0124460cb81f71222067a359c35101221acc6d183170d2e0d941b988e0927b15046fb46b3861604a49e086b31d4a3c94496c0350892061c95346b382ea026c1858129278224f476684490f92420c4968ebf0d66003c00480b302b24f94b098edc925b0c2c09493c1127a1f2484187d110263b3422482a12b9e002c1b282888d670c2c09493c1127a1f24766844906a2584c76e907f1816301c18b86b30d2e1b5c1b295a706e624b49f28161041a12bab09c29511b5584600680b4a78302440498e191af238ac49ec035018605bc9e080dc922303d4218842d06a20c5ca6b86d709ed241e48384cf09a224f2483c907099a2442b07c5fb23495426475802aa2b30d643c59158a4930d5c0fa9248a49b0ecc04380892a1249340a182450671583616a90bb0139582e3648568ac13094416556078eb206fc2965605865e128a43cc8790a21580e25483652bb24a64a7156018306026aaffc2d306860b52abdc18d013515de2bb957b0ddd57f604385e501095776224805104ba5772afdc2672bf316cc87c4b3d80a62cf2afbc067005557d6ae79553a106554a3edc171034a0f0409787daaadf1134ab755f3854251beae7946f05a557c691b94ca8fb722fc0f087db25a957be15082d2abdb12a41b295d9001e568a210c3c30841538e30094e2abd71e5410355c980ce2164ae488a5084a192aaf4c0610111579e24a840ea5d30d9430092e8a497492c26c5003a006579615e94d8a90f521c22841a980ae06a405947bd8f7a01c29dbd3b70916040a92dc01724b5578e01183e108155786030840a90f321e43ef80b2abbf1124028845528fe01caaeec45528fe450a85ec2a7084742f404d44218e5a0e2a008c4210022108caec83650fea576e409828eabb30d940bc8160abaf061491955d584ca083c11855d3819204ec08355d182ee0572ae7c2a10169573613882f6ab97166c2c486b0ab93216442888a51096144c28781a3092a02fc207829d0b461942ae3c1ef20d1571629a844508ad06d622a81b508b1570e1569558ab83111c2228ffca96310a4a5855bf80820feaadec72f0bea4692addc35101fa0532adcc23f2b6956de10792ceab6b157c2d455b3888e115aad8c5fb22e917fe2fa85ff110956be303843d29964a1421a48c991921d42a99d5332a914d4e2c8844105324d4aad6c5fb06ca109c41587f3102605840078474ab570f0416b55a9895205b40ae55a782f217ec1b292e8ab4b061429c84a72541568e83f90b702be495414455a18bf6115cacfc8950c31567601983e8ab3700dc1f45437894e212c841853927b206ac0279436ab330a848ce52d382ca4b4aacbc123094556562c8863cab27171c86251838812046c8c1559189b251f69a58870a51f06f483450af84de0bda43fc4b50a9651f218cd0af013504de208928e8227044c43f4133826e0c64099434186821bc29efc06927bd563e21d83f6ab1b45fc3e4558b896a14a2ac4c05108921f243e6908322aa02d405980732aba04341cf823d068e1fa2ac3c17522fd4f0e02383fca217014422493c300e12cf602a87ba954b0d9479c4a5b8052007408348bb8092442c11c485791761bca06dc85708a5035655280db01ae0352525d15d012d035606a8b3c81b7036c52548258b8609644124a5780a2112496a87d52ab9036e52b80db14b556160b494f6ab0751fc03a558180ce1022abfc35707b955f6197831f029d55ee43988b4a7cf005c9f355798b8616fc51d5577886e0ff2abac049020e55ce0148236954b292c54880d9154955c62248452aadf06cc96a556d830e025aab5c73d0e72411aab4c43f032602a2ab2c6b90de1147e28f83b70ecd03ee07d80eb005554f697a8a7e962b27b4504837513f129fe02683fc87030e0458a8a7b06ea29fa58ac38106ee0dec58a54cf852a533a58dc0c3006a54f40b04b1786062c6cab28b1706fe29eaab3c5af0cce0b0c0338b198946103a1c0ca7d16260e0458c556596360df41bd8a8c96370c141818b1b16260e1c53e52958e724a5258ed565163a2c5c1ba8b1aaacb559458c837d162955961bc838316254b3601992cd2ab9558e08c8115005555860c8848500960422aafd16308a555760198070aab7)))) (q (q (ReplayFast.packedGroup 6 0x563e2a796068023004c008556d807255b2a4fc67d293d531e15e94c6a69b01a49a6538187c64e021f6c03907d90d061d48340a9db00f4ae9470f807e57521cec39d0e1d52ae2df95b8a0fb1b2483e53c3823653b244fc5bf113d4aae95583eaa69f10fca55508b808e563a5c3c43b278516ae30685aa929f1ba44a7435d8d8e0d72522c2fd05fe283e300828e92332914507877b148d0bee95b8454815f589c17d80af18290c0601f908a8217042c11942fb85f602bc01b83e306020bfc04c87c90f5a01445c342fb852a0bec21e82f905fa4d3c65886070ce62a949ac952b0e7a1cd42c4929d21520dcc48c534f806e0bf417f86010132423414752b7a2c60faa5bec7d10c02576a17dd34f16fa00dc17c82fd05fe0bec13880990fa2204c41981610512180414e8cb10ce64adc1778c3f077606041c447b184fe19f401f8591046a18f439d841500461ec2b1cd3910bd11ec6b1c808a82c30bf417f828e815f05d41f1830105fa0bfc3d894f70fa21f24409907f02b605840578425052158e648a85f0ac4f00dcb13908d013158de1e382d4ac6b0e9c165563387d6458ca615631898e185ab17c4a70a2123ee030920c8c93129c29a86492b8a23ec28953b78236127c9db562da55a04029a7c18d29ee1f2483f8c2306020bf49a747b186020bfc01b87b129ed4446888866491d700fc47545cd8ac617345b2562b8a9a13e2b14c59722e5589e17e82ff05420a22969d59b25a653da89cc3e32271589622483e306020bfc028803308aa1edc42d56238876221a879c04721e5588618082fb025e0372b0fc41322594efe9df80dca5df587c04392ef0111587e02f805d210209a4046520d807a4832b0ec4cb1051586e09f92e2a12300fc848561986be1c02b0bd48122b6580284dc041082e426ab0ac03d255d45160b39144ac274df4aa79424aba321448418853101a0a84a3395cea57f014495f55a781d200aa270c4e108694df6222937ca9e7129c26c534984ba4d2485a542582ce5092a28c4d90be65142a67c2990c85462e20e84528fcf150c0198477025e05fc8c587c70fce509aa27c6c90df9512e23e84df2471036e26b8445215a036a9b4c43926d14fde020841307ed4f064069430826b4dcc09a537d8a7a114a43cc1ab089a14e42538878a6c71124a4053558542421cae75349a8962112430c4a72819126602d92dc868307c4abf410f821e0d04430849881571104055531386ca18049aa530380d64c0a953c11b029519863308434a37b02446cd40fd8dae03f4a05491181ea2442463c431118e07c429646ef8d6e170c1a486eea2a310cc0499151058d45b609181cca2d31b24a794703a1920dcc18f86970e05178e2f18940a23f1e441ac89169c47453408b814e996f03d40cb492f81260d94711492b8d760d02475c2710469234636286fc91370ed43b347518e0e1d4243dc3ad0cd10a1601380192722250411b4159812237d479d81751e76024c73f80911bea05640008009013a1f2483f83652692459a0acc8eb1a9e02446fa8159000a4c1c0498e7f00de009c00c90b7125609c4118829510f505664758d4f113614cc79d8cb7012639fc0488df5196602743e4908322fe40ec495911f02b23e1c0d2892f0165056600c801f11aa056446b81eb037206fc9be415991a210c40d1852d129623840ac82850f59447e0498e7f016a24be224900e9257024c73f8fc7058e0a8446e48eb812639fc0488df5005e02743e588532a6a403a44dcf3b012639fc4958f87034a02446fa88eb11aa235c8c9911f11f2026c44d87cf20661ffc278854b03ca23dc3b89048913702446fa8f3b095224ac7c3960106321f3c23787ff113524ae49588eb11aa07bc46b492b804e006400f80252a12024c73f8f3b036640ec0488df500de0064012854d206612a446f88d503ee234c18c846f01b2041c76f489b9e76024c73f80911bea01bc00c8025034a226c0f1944f1dbd249e493892a922706cc4894927924e0e0c4975167a16e41fc1468289084a003c0b0513b8d024c4a485c5c112150d16a4593b880df02440378da301260d146bc512782ea061c7524cb98952574489d809a8e1f1c3c3a8494783563cd249fc93f128d30ee017805127ee01ca552c673299d24ee8ad809a90631b2c41846458c8a0572413c05700b2209a474c3a907b922e63e490830fa2204c9b141d9839e464c0ec487b90f62a94a1882ad06ca3cea43dc475051e1804822435386a60c5a418c3530e051ace0ba8365013a0e341c9c8310f9d0756219842d052a1902037c06f0d66024c1c98be717d60d9446d88e10442075446c4645883a02ca1c9c34500dd075646983471296440c87b836d21920eb447c88e311ee075446b88dd0ee204341c943458d6610c41b288e11296440c87b836d21920eb447c88e311ee075446b88dd0dba0d143b881b3055a32c461d8cb9237a326a22dc29d05e901be6138c23012638ac49d86b3004e006400f802511a6235446d806f0982116c471834511ee1b44278950903be3bfc0c88205062e45a41a78353045a140c46c88f511de170c45c854910f619121a2c8d3068a0de4470894b06da43241d688f903aa235c46e8771021a0a848b6445b80de24ec46a88db06160eec45488e701361f443e788330ffe116c1c748a98dae03fc887445b8e4a0d341dd84c111aa) (q (ReplayFast.packedGroup 6 0x5b8621a865f0cae17a2b6fc2a313b55b762569312adb71d542a587a8a5030c8494056d9841250c2b6bc303060e08dab6ac8592da7207c93756d18a863f2ab67c0392a655b36a1d81c923a5471e22a91c705a55b2e18183070d3a1ab42d08236ad9300f409d80c902055b1e13a8265067149862fd964e8b8b49842e256c58ade425ab61c11706715b061879522ad7f214c49890b2ad6304ec0648126ad47069cb51555faabe0f9a908c5730bf6484400292aaad5b2164b4dc8a52cfd493691b866c901717d495540e7ad36039c7e280e7240a0a74b3b924d082a0f8cb5690dd2d623d8c77c8f5f10165af625481792b595ac61f18fc31f7e3c34405968589525a12b56d677249a10547e18ebf2d5717ec2b980392555039e90280e7053a5aac7c25145a28a3ce2b55d6831e71479e2aa96bf1f091716aec81c881cf481414e9677249a10548e9943b007e016c04985c523ce5ab4930868506420994107825126064c5c20780e701d20f6411b856f2d565ac44219177212d5ac61f5800524223e0ab55d6ab1302077450451e7a40a0a748e981a32cee493420a96b12aa2210c8bb881328223c142fd91e6ad635ac4421883b21c645dc83f885508aa504476d91451e6d5ac6b589549000a4846a08921128615ac6b418f368b8b48148e981a32cee493420a943b2d6243742aa96bd2d7e4374a1d91d32cee493420a803f00b60f8c04981c902460474aec840f0056095ca2c82170b46028ca76816508de5b042b985c507cd5b067c68f951e0a129c22295acad7f5ae451756bd80b61a1432d840f2d77048c0e456b98a7a4682b58d6b12aa2210c8bb94111f055ade44a9410aaa33e0caa88eb0ad635ac442190e322ee21549be9411206d5ac6b588ed91db65ad6222853d2d6715ccad056b180724dccaa4902f206e10fc29e937d06d6216c0b2880124655abe23783e6ad375a6c6e356adad4259dc83480bb24c15a6eb4d8df2ad5714745175261807e016c0e09260acff1804b3f569bad36210c42c96ab29c25ab2b55cdf12a920014b5556ada98637d2b55d411112642dcb54d4c728615a762228deead3759dc01f805b22ee204cb4e969b082a09e404596a90812046c20585b3012617ec84b861b0ade1c94b55814b0672070c05e829d2862082401580e9046d5aae18f835f06ae0b142f880bd0d0e147429387a4ad53016cb4d8415007e5a7440980930812253c0158209213e37d2b45c03f04ea5a2ab53d25505a95a960148230a4c3498419c56a382d648cab50c1c32d3f0b0405e569da9c25a6e8bb94111be15a66395861aad2f253c01554b78bea52da44cc72b1132186ab44d6890c3d5a5616081c3017d5a4e25494812d235474428423b84ce08eab47d4812d1b4b9c42845b18b6243e2b45c30f046114460d384ad0a215a2616b96879262206ab42c16b2b595a0e1e0816b06ca0b548b38818ad0350a421a550da0d25434a6c567f85461932b3ec2090469493602d803b23a64934902559fab3e4df2435c1850a7256944359232acf7213440c567983020792b3bc09300b600fc8d34f01857202f41d482f28fd71fac74f817b03123c0274fc7eb1d3e3a9a9f7c22f27dd59d6119912505ed59ce1818307047159c6137830f04654e5e027939724b559be049806720d2536421a90c50a46103aa3ec03702ee51f4b37544780c6511ab37c4a902ee1362b36c6e50dd206f4298566b885210bc32052c780ce41a40db92c6acd31b9c3748067081d599e0ba818d1e89596614a867d0b2209cca51823306065962759c18d030e3aca874c47721d24dcab32c461091544de04e913707d12df601b817506ca2df404e5663857206ec05f56618952129c68d565fa6e61fbc998565d888e11148274d638a6a15046b15659acb20ad415c935d2cb70f4413e82f6acb3431c05e82f100c606ec1355657992a11dc6045655827e49ea090c2bd2c4e539c30386730cd2048417986a907ae1d92a9cc037282b51dc22a4f9b8a6a15047cd4eb79f1a062475b48c18102536415c82b520d2016c049803d2bb249ec8d38143282a581c13dc6e7081d0206a6c82b920d2126402d827f04f62304040840b08121a8c0919072918309ec13f94d905720ad4834849900b6024c8d388c12c0e103c37383e12a714e9621e93a4aca710f431d842f09ed4ade95b937caca31114b27c4ad10515936094825700e90b8611994e905c2431aa06c4a70c025032b25c12f278e002406e56498cfa5652b23c4ad034e057a8c5d18b09b159162238edeac87047408b9522ac8314f42a39050872702741c98388ac7f09d4042563d888e52028b1d16308b12f9e21482fd885e190a057c0af05fa2f9ab1dc4190815589e0de80bcac43581c207535da3024d7217ec2fd298f0a74a6c4121857a181ca6392dd0cd20bc417980bd02420edc1aa9072ac0f1ba40918338a9471b9ca5153f58f9241fc9fa815aabb7213442852c588964b12a9cc05b012609a40409538abb304ec93d508d8e9a290217ec2fd05fe00dc04c908d051157562998458a8b7045c0a54649883e19229dbc11f276d4ba60bc92e8a79f1134a2d46bba79e461a087c6bb021d4876224921c997305dc65c53bd895a4ef258dc16f1635526e21e949aa2330d2c88c54bb888e52ea3d8c2950f61574e0189620ab7312a4aec490782ca241a142d0c30509) (ReplayFast.packedGroup 6 0x42d421f95511f2a065494547fb887e1fea3dbc1e70e16214c3db893121fa2a9e3978f7e8f6f22ac38581e7087e214c41e959d08de24c442890fd0f6e11143fd4a9d896a1a423fdc7251f021cac25a96ef1f111ede21f893107c617eca1f90fd094a1c9427b8eff0e56593c7c4854b1f011c2e7c281e7acd2079a348c94f0212040c1a890d2853f4664b7841e791560a7c3fd81e70d22530c8be90328d2300cc2fd92ab0ae215d4429885910aa207c45291550d22111c385469190a624c493690fc83cf1fec45581e729864df422a84590a8e10fc79d903b20920d940b583c12d061a4414e9645017a06540d187b728d522fe108856c90bf13f423787252b3a180e87290fc83cf1fec14f88ab0066214c41e83eb0ae25674360846f10b6200442a915510b2229440f880d126243f439281e7126243f4392883d2b3a11bc1f1885f0c065bc42238445096a40ea42fcedf2c8a1c2a0f3c12f278e01d40059431053a0b440f380bc8ff70a7c45580330ff6217c9be845508b245f4816841f0a8e3254b50903500ce56c43aa92ab205e15bc2d78675081e19ac25082bf0476222419c485f8066214c41e83eb0ade42d442c881f12621fec022809321fa019c8d3872f00ce40bc395926f2b5616bc81a829d04ae103c33a80bd0b6219ac2f481230eae497a3fdc04501261fec9be845508b214cc2a38067234e217a444c6fb0bd1217ea6a83c11112217c81b903d1db219d40ca8f3506ca05ac54e91031551217e20e843f096a217c237959d108620ec8bb881f20fe43f49378725053a13f405e8165032a068c8df8ea490bf12d41e0843f0126217c27b836502d65a0c392925524a12226049812f0d2205f4444846f10be3cd2444c0332856567242fc4b5087e13dc79e87392666126c91c47fb87c6214c42c885b107a207c400959d08de1fec937829d07821fc449885fb21fa1c9442f84a5108e111479a80bd06ca05acb8047fb90b6200442c881f10a624c425a83c124de0a743fd885f887e13fc0b292528ff71c9487e47b78e4a4942348c3c12d06495445f4603926217ec87e88470e4a1294b7841e78346079c0f085332aad0a7e14f86028d1f168c20546038c06530c822460390b2207c822857987825b3222fc2a32d050a7e14f845f08f745f4818445f90b2216c40f8801078240c42a196a72bad0a7e455829f26fa0114049845508b214cc2a38067234e117c81c843f096a532c3068edd208e0654999849b2851117e1e0812f02fa40e422f907f208e1feca2a91e288bf411c8f181a322890a7e0198853107a0facace83e32e060f04360846f10b6214442c881f0982191cad5927105aa096c12c829f0b4e3b7455397050d82180c14385791106222442f847b0d1e1a4422f8b3d0f6d5c1681c96511e712a9e0ca843f096a13e42a583df207e3ce42d7816b154d5c0e42d880110aa455442c881f025e4f1c02783c102fa07840d180bf053a0b52455d669115634a23fac675096a1d548f1854b2666068c0e1960702b61bec3fa87a122ee466244cc3c3113151ae25a946aae03068c0af56f78b5e103a455c8ab2dee530c6a756ff8e5e5bf62fa861aadef216440f83c12d9a353a455cd4d11564df422a84590a8e107cb7b9411227e224c00290b708ea0d9468b56f79a92352c6a885af0cea1d543358d171a470a74b4148ab9a9a22ac69156d5830a4a8a455c445083e216440f88531262504430d88ab24de1cbc395829d1aaa354c6ad85af0cea5302455c41f10a624c430d9411088a20f440696d508de54c41f48005286211d414e88ab096a0d9468d56d58e4a5b52b77c54b09ed5b5626096d5096a3522691d6ef000a00e469152f78e5e061497b4d2390a6203449883e30bf65044a1884750c36211c14e84a511560d943978d189157214c49885fb0c361c9442d880107820d941bf872b24a6340c5c48d231a3a121c23f88ab0b561ac2b7ac75b0e455bc621f819509fd5bbe42983e30bf6211c41e83e91262186c2638725094a11bcb6ac85b1002216440f8d47087e13fc27b81650a660f04937925503c9494e21f84f70a66494c0f256cd85460b529c5c663081d1eb6014823881a7034c3d645a78abe4e2c2d341dd83ba371aaaec81f296b17d415194e30c364a5e1bc82d4a45f0c3c11b470b8bea20f4ace880d12620f8c1518a4528620a34b3f88470c3657fc16a94b500161c2c1c886df08ba557443b812d0f5d07766da80e71be6536414e8ce320d25b540ee80492d9a4a5a0eec45908aa10740d196cd245e002c0049431102242dc3f9881905aa07740ae8da2a45f5b9c2b780332aba01cc0ef825705aa48bc40d820927814a5e94b800b286242dc40c926ead9b5b4c3e25297a78e363a459c88b11661bca940c2452a19039eb3480e71f66039cb7796f12dee5bd49028f73285a5b34a16805b26764a040a590dd012650e4162824b252d5bee25695acadef5bdcb7a9205285a5b32b7bd205053a5bdc902944728725bd401d805b01260b141908245049602140a590dd252f03cc1ec83c1252e25d2b7ccecd26e6401ab7bd2111ef15bd6902829d29c2484480556f38e9219b2b60c29d24dd050e0a196c0ade3039c6ef53ffa80e02fc2d893feaddf039c80656ed89525472b75c1a32cbd50b6197942cadd345dc30f56e78bf6425c95596e591265b8e00290b72861))) (q (ReplayFast.packedGroup 6 0x129cb42d1452b894ae6902829d24364ae49088cc0a573486c902829d2572591e05d94e72c8d332e8e981b7240a0a74a70803b276a016c6659684ad4f42041408084998b353402d803b2436474c0d181b7198a016c9da9685acd248f49295647a10248faaf8c447088a4a3c6b055edabda111c6b055ed87c6358468d8d530bea0a8c25496ed263620ec42894b7000a1144aebc4cd07d1555e37486e50a5d35769088d5caaa31cbc30f55438442041295cd2111985332e9088cca998b30cc66291a92cbe43ac60852618502420404652559b8e49842238df524aa498405084451be64ae46f78ded037a56c46f895510b5e45dc99a88591bee51562a08458a57349842238df50142495493084451be601b41f28067115659a46f781bd2d42153425a849b094202f4296829d057e1974331875b08165b9c20c856f28a949866f9845510a62164498880d103e550c6f9845510a2498495c9255006637cc22a8853126254cc05095519bde37c46f681bd0b5e4cd46fb95138e5243f295ccdf32a264ae2aa1d4b51be9544e22a885124c30f8c93053d3a55a040a930d2611b454ae66f9845510a62164452881f101a24c405080672a264f4c0de854d096a02f4296829d0e924ae46fa5513a4aa11540198853107a0fac2b78def07ca01b44559669014206f42a684b52d42126c25080bd0a5a0afc3ad865d0cc6102ca2a84188df30ce411d86f8a8ab2eec19c823b0b561be637c85e8a8571cbc0bc84d8a7ff12b4a1f53d3a96a381a951c36514f9495692a8ce2a517016c91e918103e607ac936829b0e1d49b607e831724bf1b4427d5255977a2eec050923f027a016c91e803f276a494e04994d920d206ec8c094ef04a249464a7840ea47f016c91e803f010a59a483482652cee460291ec03f028a58fa90cc8950c3d283e25495ac8ffb0e9c1ed40e7acaa099413a918120d103761d382c48143039c05080dd0ffa3eca435c3eb21ca18723fec7fd1ee520461e18f7c8ffb204469f900d0ffa402479281a710d6401a3fed0dd20120f0469187fd0f861ffc79281a7141d1ff680483c11a4600cc792816b0ff9480e230906b02011c2e0b5870b233348f4b5147fd834e01c40f080090ffa1fc49e94c51834e48fca1248119ee620447924a0f82d60782408cd3f201a283c408482f8b96103a408c3c102d620443df882f200e1cbc9014811806605ac1e090070e5e31441b2881107164944038883303ae21bc9514c5187c65a12507cd3f201a43746289007141e3b32628cd230066024c21f84b5078205ac21a85f318a21efc3e18931107a1ffc1f481e908de14cc8cc84f698a3204462850d3853a50c2691c12f1d992046004800b02d60d9423a88110fe6056c0d18d23017931469e38ecc955300a4a914a0f806604bc9b9847702fe50aa349c79f07bd144640f96cc85670eac3b341dd80e201cc09482572ae903766ef80a181ce077405082b301ba0a7e2238fc681bb115455480a1056603741f188511f8e17d47e0964f1e19037606e83e308aa21447e38fbf2dda3c3206ecf5d1a66115425a843f0126214c42a893100ee203441e91552b3a11bc21a85f301ba0a7a259c4b30d250376019812f278e3f1c005800902fa283c06e837d0c350a7e7e38ebf0bea0a7a159c0a11eba028455482b300ce31448698510a37f214c8be451187ca0f8cb5c88ab08a612542fd885310a2212c7e085112a263c3a8a2d43f10a5434e2228fc098a3011486980a115520acc03383e5012622ac4a7802b04123144019885310aa216c03b880d107a4554400959d08de45147e0853d1d7e17ec097817d2c960a3c1ba81e8a28b06543484c51a6fa3f02626c4a7287d1fd62fd96988fcf1ce4af842b3a1a62aa405082b31eb90cee0bc95ec8567019c1f288ab09420cec1598c4d08b2019c0228093234e5a84b34803310a6203441e914507d61f9c11d856f27fe011475f830f046e0824b5442b38676126c2508067008a024c8d39669087e12d491c82b308b2024c21f94cb0c1a12d420f8067008a469cb3485330a8e50a47e48165032a033c7868ebf29aa4c0c06183650fea3f0a159c8532a860aca19dc33b189a114c42983e3287e3efc2548f0c989b150c7df47e78fce3efa19dc0332a66126c2508067008a024c8d39669087e12d491c8455056700cc429883d2b3a0fac237856f05663afc0228195062a0424082802922e208da159c85310aa45544068647015a04bc9e38075189a31447e1800b00a6015412b943108ea4ffc1b1833b056545168fa883d216a3f342a196d4a1a70284699471f8e3e0dca59ec1a7095a144a554c0a11f8922ae204840f0b5e10623fdc5b7081d1ede0b5870b86ca591a0f3c4452a65028638581e711561edca618f8708aa111422c87fb2342107c01995b1255615bc050959d108645dc553861a81435a8403380450126469cb34846f1f0616bc20784a104764ffc54e8eb1061e55d411b8233278600a408480a1218e02e429196e0953b11dc7bf47fba9863e1c22c8455088a10740228a9d108620ec8bb907f2b62024c0338455088a10fc22c8533008a469cb3490fd0e4a1fec5548195090e13f425a929d0b563e52554c455083a2cf254ec53300ce567423787fb155216bc2078a9d21fa486459e4a9d887e065454e84f8967b3bfc758836502e222da554d59d08de) (q (ReplayFast.packedGroup 6 0x5a8432e9118a51734fc8e587d1102622b480587b308de22c42b78c7b18fe0f94049804900ce22ac945894f0056082499dd0d3218d4a2e03396a109424464a03823b061e0504aba465d857e1972929c0a101ce031c69f900f23d3472c3e891771026557265ec00b041232f2073c0c7201a0b0406380a1006e039c63d8c7f2c8e202c80740e7818e0b0463d8c7f014202542b9900b01ce3b349c0900723d2475a0b7c16f281e4daa8f4c05b25164cea8d7c05b247a00fc9da96692cee494a650c42f08da48da160c0a1018e0b0480780371ee602643e88889903e15e21dec53929e50b0605080c7201a22c42b788ad201600dc04c87d1103e31ec63f83e5077a02ec650867500ce16bc83494d911560b04b03812304762222650cf732022531cb1b43bd818e028401b80990fa2207c02d8f7327f249ba1c4c6751301044602d8300818f0e2406380a11942073c01b80ad013250543d987d10f921f2c20e8447088a11bc40f907f10a641146588cb5207611648e28067276a14cc26687252232353c819829d09f60b54aff82d302ca0de41de825902223cea650c03707ca328404c94150f661f443e58445238a207c409885308b21334a708067115646bc8f48f34a35f16bc29981bd2aae5a8405e9335053a0afc16a877d1976197481a4caf86ca459a650c03707ca32ac657964700ce22ac65085af00ce32bc65581bd2d42446499a82bf208e197404c90310f9615048f643898712028401b91af2d5322b4a0a8447208146be1c480a1006e4114652c44728290e2606380a1006e0f941c48099115a50543d987cb088a4714429903700ce11649da81bd223214cc2668419205e102c25a86630a590e2601b903f0712328681c8399888a50521c4d3b5037a353405e829d2339031e0508389006e50548e287250f6602643e5885308b21334299846f088a530c3e8881f018e0f941cc8f7f1f023e1c03394e1096a13dc455906929b2149c14e91af05aa1df47c44727a68213da1ccc0a1006e02643e8881f2d825362063c0a1071200dc04c87cd21c655243e588530f9e1ffc3e4907f0fa2207c45894150f66530c22c85750ae2107422291c508de133422c87250a6632947c19041194240dc817854709f6410c0b291e31e6e068cad583c124de1c9c0ae815f047a07841cc80c5018e0d1c84c43899e7202840ba803701321f3487183eb0ade1f44419881f012a0a6c7c295ab07820d941c496a784ae0c2c119569b8bea42ca257c4a9095d3b46768940f1d45540623b84a72a015a1606481c8acbf0e9441a55f1832213ea65ec049012a22c465e9142abdb0624af3c7292349034e0698070abaf5a6c3e855b1842200aa379c34b0de5538e181810695a3170c5684c4d888e3132a5bc4472a7117fe01b95328bfb17f42ff54b5869a0ce2a44c5d10d094996222905ea4ab019c20581bba9b20944a864173a42656b2050c0a102e63c92050d489008a41a405094b52912473c0b981bb02e60284a4481b7037a068ca5a91cf07c64954254965f0e5e499487580672cd254348d4832124a506ee0dd90c90176068c1f28c7f18f6401c9ae965f02f21cbc1b28ecd031e4ab418781051542435c1e454b582e64032a44c1731bbd4ffe065848aa7a7153425a92268cbb16bc2d5854d096a128424d852d0eb6197435885950df149967688ed3089652da92ac3e31f6a404c80c84ad0bea112c41591ad902646261b294e2a23306f405f4cbd84ae499264ec65d0cc617a2626c5f50c992e768d6861e82e7028492a8b9d02e63134022928f1f82473cb668fbe989b01140b98c9d189a05cc65e8c9d07c6462488c94c2a3134a3c81d511990a25bb49478f34997b32740b98c4d239e4a3c8164c9d82e60f8c65e8c9d19971114b544c9d8176539c03683e51996063c9478c9f193a4d7403388ab0646253c9674ccba51e41a479a96eb1db132f68e78173197a111422a8853088a0f8c9ff8f32997b4a3c05d94e7239e01b41f28cbf197a3cfc9ae83232b62412c03388ab0946432434d86a706ca1d144fc89fd0cea46220b9c045223211140b994890a6a571442880671096332a0b9d1190a0601b41f294e70176522429a95c510a632ac6578f3923ea20f40b9959d00ce22ac76e846f27a552268e79030a7a7253c0c793d2a2334a3c81c4c4d888a11544298859103e0f8c8e78c4d101a24c4a5a93ff1e8935760869118999741a4a6c950d03460944af3962e998b1804a4444d781720084080834d03f905ce254847702e6135a64cc30f02092e760509255173a331464c8d33008a33145ce8c9907c6473c6658d5d2bda57144288d172dda353a6aed5f12bad332e8e78cc5173a351c64cd3b5243632647df8fc107c657144288f0d2dda3f1a64ccc99276a5b3481d8f35088e0a8c2548d5c993300ec90d8c99276a016c64a923f247a04f49294cc5973a353490d93b5206240e429a844508a20f8c428940d20892e7666280451996019c5ce55d7ac4e0a746ae84a91a2d4ae644a84509abb17ec1f1943f10524c6c42988931076001422895d721f92e768e783e3293a2e742228d472cc25a125ced0c7053a02e40db81a3293a473c05d94e71a362e745cd8d531aba597c9ae823b2dce34242b7818f259e0c3cab94ccb8176539c02d803b2436474c0db8ccb2d9a4ae464c8c952d4d5b3622283e32d53) (ReplayFast.packedGroup 6 0x30dc139934b2df130de13980d32e160e3cb7c868107ae44ec15c82b5053a024c3098037012a0f94947906900ce06dcb8b865d186d5c5e37d93670aa207cc2218361043608ac116830f005617a406785ad0d4e11ac3088434adf300dc1f1902b0bf602643e4928f20c259447ab438f81a60e3ca6c534b87ae1a0417a4ed1831a05d4793480ba6ce536c86786970ed10e3e1c7829d101534562fa913e901717d401b94b70cba3cac8ba8d14871f09cc06982b9053a5c2c01b928f2cd241a41c783d70d02202c96394b70cba3082405c5f5006e0f8c37d880b26ce15440f98361061e5be441d884526963b42405c037088e202c2b785e90b46313445088a512622164b7e84510e4a14cc3d5438f806e52dc1c75715a96e57946a7523fa47e5c4e09e91aeae1f3134452885929855c2e06995e501a64a3cb85903b0262403ab85c0d3251e00dc2fa94b70e56186cb858893109a531c962570bae163ca2b74c2bd2c4e539ca958669271a1aa43b2560f8a761142a7dc5af264a549c332911109461a9c3b24c37986a30dc19c540b8e525bf270fd6e90fa1180e36a940a86cf42b426d416180c21032069c8ad0c06034c1b380372dde3a640b08e1ea55f53ec7394ba197422e7c19c46b3a7be128420740e582520392301c0d306ce5c3c456860322ce409a301c72b006e583c01b90fb00921acc6a58271255e11bc30183e88d6700dc9bf87b3025211bc082830b0d65583e0b2960eae234b0c9715707831a3b923dec0510f795a46372866a89ab129c26a50d3ad22530a775c029003a0422647c5332ae1322e0c3818d1dd52e3e21284d486d3472c3e5836889671cac51f4391900e401a069d25301a50e3e32e8f30871b203414541618e56061cb0740d386ce00dcb83970f01a612cc094937f171e3512069c0d3202104ae395889681a734fc8e587cd006e45549e587d11066204c3e487b300a21cac2dd82cf07c617ec0b08c7d1d9a061c069812b01b20e34105838f0722233a259c5bb059e00dc25986770c961cac44b8b8f8bf65c2c68a4897a3961f443a5d17721f9192e6a28c8b191e40ac86991ca896709cc167803707c65c4439597130b4616bc80785f5089e201c30d92ab2e16224c44b889d0aea15c4426882921c61f4c063864b07d2472c3a5874d08ba2e3c259571384e658e645887b30ade11bcb1c57118b7600dc6a28c8b191e472c86988b10f6640ac2b7846f0b5e58e6b1c9574ae1f5c1c734570da7be43e2b85c72b02ea4692b83c03721f65c1ab84d4b71cfd5c1e1b39705806e3a04a9c872b23895c0e2d985e8ae03018484856e78dc61b943d4436786ce5b9c01b955d2ddf00dc87d900aa1a7113c02887c90f9a420c8aa80b3016a434c038534b830e4d2a979c2b725e51ace3598f2aadd717d48ba56e786ce5b864568e7aadab0e0c4dc56c18b6a1ac2af4c7cb2b7b214ca9a555d8bf644faa7dc8ad006e329474b54f38832286a9b5d00708ee3b32852c6810b5e4294a93913704d54cee227930b855a25264a48098a14b1a048525309889232c604c87d10f92204c8418cb0a5a71c34985529588de4a2ea7d845486cf0d9c929c273007e49ca658d46701690d9e1b39253196149ce20a95e8a4a734fc8b3c03721f71124a0a4cbdadb208da658c3670d020f5c01b8cf726120a7432e8e2a93d704fc87d4849a1024c5a403c18d2b790d9e4f5836700a200dc8e587cd22aa1f2c42990e30f6611bc458856f2a6a5be40ee830b200e1cbc3598f2486cf32c44f58e69059e16ec01b80990f9a45543e88813116215c42ba87b30d0217ec403829d05160bfc1b34807806e02643e588531cee571473c85af29810d9e145828d0016082c1b3807100e60d1c12f88071cee11c45f58848996332f402885bb059e00dc8e587c90f9a420c8aa807100e6281c2248ca51961450e2ca86d1046542962d790a50bde549c03586fb067244de15d87570cd527ae4f583d70d02154401b80990f92420c3e6915500a201c4094807304ae081417a81a3053a02c2869c10d073e0abc4674cb181664904658810d073e08f465a88ce940f4d8480749eb997a1a041eb82cf04e60bd414e88b10ade191c01b80990f9a45543e888130aa24a542dd85af0bd21bec2fd828b051a002c105807100e604a41a3820704be0644401831711161b844f58375140d32f601b80990f96214c7348b1ba98639fa32ec36502ea459c9b5445b8f9620f4969436980a21efc3eb91432482095c22d41af849e53ba0b7c1830e5249ca073c03709ee13f42378165226d031e36e86df0c9502860638fc50142031c0738ebf06d23ecc01b93811f7e05bc69994d5194a3f0c0d78fc718a6313c32e918c82df031c05080e71d7e0da46298c4f006e0f8c9da96471f823f1c2fa816f1e190da601b8fb31eba46143e690e32a923f0c3e8881306d234cc9c1800b009e4cea1b4cca5058353847e341af9f8204c6222953881cf031c05080371f6602643e690e32a923f0c3e88813194a3f1c03394e11a66431c07390d281c3006c07040e7806e02643e691551979031e063900d0142039c16080c7006e0f949298c7f18fa31ec63c8d3f239622c43d988ad0fa21f342ba85712016204c8aa90e325163b34b7c847300ce22ac32e90091e4a4b5c25681a3035e2c6c05e829d2862002c105807102620da232ec067037a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2062c0c504fe00f4939480582ea345a3d8c915223e081a062d16300e203143d88d3e8fd30d1c0289241016608f43f447b1806e4dfc3d991cb0f9a455487183eb2a520d1c3c586c123961f24841867d059e4d84807860725b20a7440288b88ac3358c6a9853b1ab503168b38071a2c601c40628e7a88e3107420f9266871700f4b64810906120ce2062c03701321ecc3e6846f21c60fac2b787b107160314734438b84fe19f4a51803d027e02146a192c3293d01c60388e7a85b312d40c8962a818b39dc01b80990f9a438c1f5856f0f96214c3e790ad0cfa38f42a1818323161c9444b4071a2c60b6467b80af1cee2fac71581770f6611c401b80990f9a438c1f586c122aa1f2483f87d110261974adc8365001e00240629301051e01c48ab839f0c0a15841a3823d21310b6616c867d006e02643e690e307d615bc3e888331c7a060471583650716225e14a863c87171c9439d838b078a3a0216cc03701321f3487183eb0ade1f2c42987b308de19f421e8e69112e530c73f860726b216bc33382d90bd1225e33e8191293610f49c28141122a526444b52fd885e13fa957c4471d21458e93a9162a55704fcb8852758f16459c8064bf98c022fe23f4c10d073e1fa2927c78b1a9948b639684dca2c71e2c73e513b8f1640fa860d0e310aa54d282dc41508113de609f803d00c202120edd16307d5074e0e981db0f791a86350848a9a4f0a7412b82ee8f173de405880d3006e1e2c24c905b2182349a82dc0b10f1612647bc80372d511e2e7bc80370f16416c860c181013a1f3487183eb0ae6402a82dcf79006e22b4812d0fb1cf5023601e808927d202323c5cf790f153dee5fa82f105ee0e9c1e9957e9ef3494c05842f586722e0c17a8f53875619a25c1c2b71705350e18494e29a4f3de468a8f7a999b1b9c37185ee97f300dc99d4bf586060c1c1184b8385760ce2503d36322b6541a467c1a506d122ae13582f0912f245c38086c909fd1b8602496d70046018c9164363860652d2096d4f504bd02c6456812d0162402a096c0b1025a22b46a5412d816204b437080bd006e02643e4907f0fa2204c45681a306c63cda3c5c8ad01a63e0a370c12d016200dc04c87cb10a61f2483f87d1102652dc45680d30f1647f49be86e11d323a3495786790eaa19a43078181012a38c41b9836306ca068c4b991e303391e2e01b80990f96214c45680d32a6a390a096c0b1006e22b4a5b80d3053a549409682bd208104b604c87cd22aa1f4440982cf17ea2fe40968e428dc302643e588530f92420c224937f25aa075cab8464b806e05ec097918527921f342b791550fc601d4b53964a83bb1124a9940b18162192c0ee9069006e02643e4907f03461f44409818106d23c92325c1dd01a63dca0eec1dd2e2a02c22d8c0650b610d8e0ba836883bb22c42b780b107ca59a4033836304e60774afc80bd0c9619dc2d788ab0cd617a409183b70a4e430437d84a30d5e0ce2325c1dd017a00dc04c87c920fe1f444098ca503463cec0c0836883bb00dc04c80672cd21f348aa87d110261ecc23788b10ade3294049829d056a0af415c9431001608249c18edf009207748d3802b061e515a1b1c0b100ce034c1f28363017a192c33b85af115619ac09183b70a4e0722325c037194a034c7c3436986ca11d4007815a86c700dc65280d3053a0af432e8f0881630da469f836901a602c4734803700a2472c3e6915500e6095c3e49083116215bc50386770b5e0bd433585e906c60eac1ac83dc873720f49cf4369806e43ec1b441d18892214c42888550f96420c8aa92e125aa07449e54369816200dc458856f194a09ccb82868105ea39fc1b1c5af0cd61e2c2f442ff8f960262096c5fb28620a34005820b00e204b41b188ce81630da469f8369053a16ec01b8e6900a24dfc8e587d10f921f34409908322aa4904058841f021a0a741679431051a0bfc105839b18fa233a1b4c3690c961b8401b829d26111b860698681006e33cc5c18b8104e63294458809919fe15bc3e582bb056e16bc42985e90df64df419c86b319f5192e1b4829d0d0216ec1678037194a22c404c87d10f9a204c8aa864b0b5e50c4005820b00e2455c1a3825f1006222c3708a388c9700dc65295251cfd0da606983690c96225c6a28d27137e0b6c1e28a00912f192c1b48ccd05ba26fa325c64b053a00dc44b464b853a5494b8243698c960da469f8ccd84e60a7406980371cd24dfc8e581290f92420c920844f201e16bcb1c8c3686d30a7401b8369112f4c2467b436984e6192c3a485af116215bc2f4939104660b6cb82844906d11d2601b90fb2e11192e14e85bb059e00dc33b82dd05c617843a488970c9639d244bc037112e33d46a185fb089e252244bc897137a1dec4e54c379a463dca3a4c29d0e923544a928e808e9300dca9c89bd13961dec8e2438f8e9249d43ba87771461034e069923f186e034c1c792dd009e493c0db82bd29ce02ec66692fd04ae09bc2fd803722ae44fc5d04ccd986e034c1c782bd2c4e5c2c2fd8037255615cc813813120b930de069838f057a30dc13992fc986f034c1c78677057a589ca73970b2dd2183c3b2866b0dce4e34646813119990e3e0698f532c4e30dc1c780370bf64aac2b9905b20493d4e1c78c37053a17ec01b913f0cba3d4a82dc13120b530de1c7970b01a6) (ReplayFast.packedGroup 6 0x3c83f95b8a0f3040c1a88108997b10f49d5873d0c7916362c693a4872341e4a0940b1997a4bac65e83910162368cb8b95b310a647d46f684a90e5e4d6426c40b181620e4465e971f088e4b7c2b794e308a932f665e8390ad2f019c04984192b02578cb4b568f82da5a3ab8fcdd5088e03442fa83e300661154429885910a220f4452959d07d6031c2b885751772368c257951cae3b001ca8e571b801a5472994c3d30f513d9e2b7932909ed0e461c88f66a8f3019cb34826304de51e2b8cc56f08de0fea1c8c3911bbd12660c28498a8f3500405c4391816200bcb8c9479005e0e42b77c19d12f551e6a3c96eeae331e2c7ec57158f561e9c37d8759067152d6024802a8d4751dc9be40b18d46020405894b519c5525ea4b94de81631a8c05897051b1d04b6208950681631a8c058962b2e2a5c5c096817f02ce3692b8bc5431bd95c56b1584470bea5c5cb8a564bac96033ab8bc031025e59a42998bbb08aa214c42a8da3126201dc8aa8167284e11bca5c5715825a059c6d1549789461a9ca4b412dab66216c400812f02591a8e7668f671bbe1a8c097817b010205240cc89508e131c2480446a38d46377ab89d35b09fd1a8e097817b230a1f3c3ff86a302594f5e2b385b88d4714cc05893d70d4612d4097817b230a1f343f19155086e00c4a13846f032e13e2351c647025e05ec8c287cf0ffe1f343f191550fa245dc03396690062509c2379713081e1a8c09685f50a6652e2b89d0690c26191c049812309461a9c35584670c22537ab88c04d00555c2e251812320d14f5e0408d3f27ae3b32b25c6a70c214f5e0588411025e02049eb55d3a03614e481055078b2e541a384c539200d04b6b8581e281630204b88812d016234dc04087090f163362384c447010200e4a998d4a81635c4405887092e0a362a384c0b10e125c42058d711025a111c0408033016254cc6f8412d810204b469b878b25d504b6b88812d1d8e1c26b158dd4825b02040588d8f0066111c22a8853107a0fac2b885752b3a21441f185f508e620a42fa8859114a031c42a915510a601dc49885bb059e186c384817d278e015409780752c96574c09657119bbe3f6404080b0ae17068c8345709805e5052b82c02f19495be6b768850addf4b7c2b79412add3150cb0087cb10a656cab57c7cb01355aa62b796aeaa8b1634aa256a787c208d2b20d66f290149b6107810a916f0d9445b433f86a249b2096c33f0259541e026843707f14fee33f93faa9eb2154a6154b9886e4b2c02695770ade162c30b929d297152d6040962b1a0d502e42994c2a8071c4c35853fda9762254a0553fb8e7618f2975c08119c547462c783f49ecf020469f4291801e0a4226ec34904bd126639784dc877b503443483bc81034fec20984992cd253d4040841327f509fe8738fec8103020401f827104fe3d9c9fe827f296a541a7b3cbf505262ed213fd3fb082602047b4827f197b530c460c8530f96474213fd3fb082609c401f9403010231ac7b3906929b22304a2d829d2c8209fc1a8803502f63f8404e917b0fa215bc4098cbc877f0efc9754499810212647f756758082469ab37d2e910a107860b480970f960782759ceb32b895906a818ec4ac73151c22b562ba30a57e68ad94c2abb30214190945aab531a9c39f4a4986ca2922a83cdd50103230404054e3912a504a040d40301024cf4a5a81eb23a5020624c94e3010253d6b89940281030204a5ad33d110e10fc0cd4d15a532056a040c0811b1e0204a5a9253007234546f854e3810237d2a5ad4b5010237caa5ad23f04fd52666d196511bdd2eb65d68bab0671515e01f8bf4a82f150c29a8db8a7eb363c9b98dec84ff0a5413f53e9888e1114703538582d636ea9acc16b1b69035e0c380d6a697003c14e93f4810348fc0404eb3a81a21426b1c6af0d462c625b0c175031a3a9a040c8c101010786429937c8103500c0948271007e020490282b9056a4fec3c5803700b612645b080992cd241a420a87cd0f9e59dc0d1811721c61ffc19c83eb06ae0d7c1a8856f046608dc75c82dd07c2078c0f083c5081e14cc82393670a4e1ea25b0c0811ac52a76aec94168c4305a40bd8eaa84ff481413888c104fe00fc5fa940305720ad402d8499012659a4834811706723dec1a88233218a18ac310840f26b259bc23384a2810302044608295012a06045b0408181020a549a588c1012a0f9475981a1091a2a729a5c8c1087a0a54a0192050572024c9a59447096a4cecabf82f726b3052c1a884350c4208ca9a5d403240a0ae4834811703912a7654e8a82a67712d421e854b26752a7654e8eb0a6771cec07353098a3a128a961c5432c8148ae2a29012a0e31a7c8384b61832e25b25afc47f0196040a57fcb6116be170457f518b887a48aa0afc15b02be003c212828ea2af05d40c68f42a27b05d40c08f06a27701449e35099883225da76dc47720610396138925b04664b8c18580e49d73061c0c08eb89ac71e2c7c24d5b864205325f5c26f04c60ce248ac96b0b7e25fa45cc1a5227a56a244bc181031a3e3a038c8b9112e01c476d9381205d22e645c8915112e10f414a803701321f3487183eb0ade4d645fc9040922b225c73d48b9a276225e8b18071052a09fa419d4ef049e0ce213fc67d04e61644b3a964881af063477340c581ae0fa2038c0c52dde)) (q (ReplayFast.packedGroup 6 0x43740c78c68984b10ec875439b984a0e6c6374c698d3a1abc1818309091604225bdd4c310a650544068b13800a427a501c449248122c601e90a6873732ac501839b006e22c4589938118d2026401681cf05f20c1c18191d1052a08e40248b8516f656245ea4c699956280c458839b16264e04016830706060a5411c81210092304c5f9c0370987111c1f180990f6645843e484c327452c4e6348cab140622c41cd8d43006e00b434e831d060e02643e687cb22aa214c58994c319920a54085812104ae54a45f74b13873600dc04c87cb10a6530c3e6843d22aa1ecc237869d063a0c1c1828303052a042c9ab8bf304ae304c61a807506ca03645894d43806e2e5c21e80990f96214ca619357174931a665591d1140522c66558a030ade22c41cdc3070606474414a90e716fe00cc1cd8bcf298658cc42988550ade20f48aa82330472567412b80492bbe01d45d48ba701b20b844f6439b805a439c18191d116fe00cc14a8121174e1124aef845504ae214c1cd823297e70124606964d1a85280ea1e8cab140631a45f98329064e0c7419580490b222e84afb972898d30ca418e830706060124606823904ae0a0c14c8c6917162dfc01b80990fa2207c169829d05464e545d24c698066577c19483272bee0b0c5ef939517f631a2843c7010bd12fce194831d0b760a0c5f98c0d860e0c0c024823697e70ca418e85bb05060c1c1828303009208c4316863713da27e41be8a3e973711048754a03a87a32ac194831d140616ec1418b9b060e0c0c022829904612e6ead78b9b17e62dfc5d9825d2bbe5cac5d34bf3973656bca0a90fb2e56111c5fe4b9ba10e313c5ca8b9b06520c742dd8283005a577412e8bf317aa02f40de813118192fce303938129b22fbc46c843d299604c45f94b9b8c0e56bc1948327053a0b0c0498c4f233a2e149c08b97282a10f422294cb1735421ead78b7f17660974aef8ba700ce431c14e8c6985a6206c40e881f101a455442c807308aa002c8434a03a87a280c194950d172a4d7c5fe965718d14d7e22394c310a2420c9af8be8ae5b530ca45930eae570ca4a864a03a87a32ac50190e717755ca66318bf72caf1124afac0512be956be01980391709280e01b80990f9a438c5ca959d21f6280c3378ca29407181c194832714062fdc16192d89407328c0498607064e16bc50186652b5e595aafbc093060e0c24afb543d807e50f2b92c607087a532aa1ed43d17d2024c02d91a6aa3304fc6a1543d865202b419382c3287a0a84627543d91ba4c8aa0dc081014147de4fb89e906fa28ca612cc2519554506470914111bd3096026937725821044325c329063a506c3258295050527c64f989e706ea28022c7c4390b1d192e18383030b3a08da2c7c58f08220fe20ebd09f054647dc169402d984a59dc0eb831d06560c0c184864b10a61f2c04d9471239602640b28b85005a4d62325c64b059e075c4f88c250142530c0da8093064e0cac03394d920d2469c14e802d01321f4440f82d5287a5c9420795190cae10d429181c8aa330c141819518ae4b0c14181865b2a3327e41ba89eca87b013463b4aab81262aaa99fc85310a21f2c841921c987b534c00090fa98731124ae8845697f70a8c5fd4c0f8542276a280c037279202640b2850094070ca419386af0656280a5fdc2a117f927c63258c3d07820b3c4f88327063a0f64502863114112f7602895ce940716bca1e956693e3192c61e82cf064e0c741ec83c11379075e0eb8bba93cb150c01c951908ee1074a7e41d7a96a075a4e9c03b014d075e32582cf064e0c741ec81d7060a274c61c83c113e20d9460e49d3a1ce192c1678329064e028416190e703ae192c16780a1064e0c741ec86ad0d521a744e98a03054218445fd8bdd17ee0f0450289e51411274e1828303139e27441ba89d294070b3c193831d07b21aa434e82a105462fec5ee8bfd17ee0f0450292d913cb19d439f4955825e25520ebd7250c9630f41678327063a0f64023843b0d521a7419583030782075c86c931113ca28143a284f3267e0ff450181470b2e08944ae89a701b22e1412e8c0e83af192c61e83c12e4a0b3c193831d07b21aa434e81d70e8a28161828303131b27944f8837d1419075eaf4805b0c960f04193831d06560c14181933f038a052c98889e513e226344ae837d03ae28342788a04ae4f0e0c1bc8b3aae4b011c14c941aa67f121499f5711884a136a619c6ad0d3a0c1c1818293008a588c61985a1047130966128c3ca96b0244a5a55e98122011c8d34c338526011461945f790a617dc42841d3889200bc0e895e908a6074c9704bcb85262f2aa5ac03b2645515e42895b28c9730f43258c25984a2fa40d283270656071418283651315506e18383030b3a08e28e8c295179530ce1398bf498230c1c181941a979709c4a2b464b987a192c5d1c093060e0c240339710949310e420891d08c975c7c62794b518de192c524878b17752926040832b063a051c1828bcb174630440bd812f032e2924619464b81020a545ca8bbb0c963022b91c43d215146fe3e591bea96b024c183830900ce52d2b90c43f110d5c7e04983070612019c022802aaceb47d4ad25323860e0c24991533f832a4cfa555c05b2ce92a5e555837d152d5c5e2e9840eab7325cc4b8837512e94d660a78100a5d700dc04e8b7d0f92) (q (ReplayFast.packedGroup 6 0x16fc53c4a9995322a7c3b98aa2849b0934bc04b05960a2c245b753e586a20c0c9ef95a69cc74f948b18e62af03094cad34c4389a613445114bb19bf6458c7fa4ac381f24c0a560ccc3199e29ae3978a8c94cb29945d88185178129960c681811885298e5318a65158214345664a658a12141c5614a6394ca298c2828a6aaeff019405c577d80ca0ad405f4abf950a25ec2668978950b261451384cf14652a0e397818b08ee2afa134ca85151a1334541424786a20c5c0a386d511d5090e1a88303067209a46ad82470486569e07c95a68deb091c37a577b9102103aba3c033089a30ec9c080970fd31f348aa87c9210600bc3f453198952452429a931883a300bc0e856f18c1e10d2a71c00129154ebe30093cea54b538ca6150ef896a10fc048819525be1214ba384f92de2152c38992a490f3113443c5085a10a4f624bfc033275e472a495c6fd21861b1431d46f19056521c41491771076185c26683e68d6b260c35a897d0d6e1bc235ac9830d6a24aa37ac243005515962b2802a8d6b260c113896b0dea26044c185bb0b8225dc4bf85632ef60fcc8778629130a1ad4378577b930655944bc492b925625c238cc7190ec15de61f1940caeef024c85454af8722026a603c42b295d251e6038eff128e38aabbac3651e3d2d562448b8696872d0c1ba8b54aee71aac35284beaee30d9477d4b6d86ca3c1a583c6ab0d32122a582cb6d160a16f45834b6d8b8617045b6576f929e1014015544586ca3d52593c1b305422c9a9a4c0332691125ea228496aedb1fdc438576b890212249d5458d889216349b14625a88a18949ce41ad88aa06b4a6957698c4610d2bb3c1b9037e5b1abb2c43927ed161e025858707f15c06025858eaa3b0004a9941e1806e0782a2bd51d28ad4c061d483daa533538cad95277a46e5c02593d30125320a22592c66321892bae181834f0671172e2e5936495d31cac93b4ae795ce2c94574850d16512b9e5938ae70a0a2baa593c5070a122c9abb1c3210666053aa45d3d929164df216cc43705b15d4e020841300c2022a9f5c1a727d54ec621e93b08c97013432545b184ce16c28a7c1ed229d5ae60e796b89f37150c7cd52c7acd24b1a86ac44f21a94cce2a69332a8ff1624a3f45d786b2175a608c04d182130ce8738c32aa3300f4a8c53f389764fcaa81caab2a054f4e0df93d2ad630174b5856498d925992a25c2952c91321e0919752904b0e6c64346db8db62092274c4e92895572622595c8a84f00c4a13544d80925132a14c42f2851532638c8434a86f20641694879a86e21e43e494c8aec31b4c2475333896a5372986c755261a4ccabafc44d210620a400693d8a9cf02eca73935ca7d7509429e8167025e4faabaec5f5089619328f6c7cb23d924ee49d8456aeb70aec1e582ec87731d7c1e583b8a6ab00040029354aeb3104c03082790b2e46ec98fd31f2b7d0c060308300ae5f105c8ec48b9a1ce506a2c6c853117221422c0c5810b1951fe10885b52e5d429622a947f27953c0620890a49157063c99e4063a5ba018c15e86771e0222aababd11105855d563558699091d50d62279434ab27196cac95527aa4e4d6aba9c51d26b5485622495330002534a3a5d2150e9621ba858c18921624beaba8c01b00420222350c6a115be5b1a5bcc3a7076608125bac91916ea5d443ba8b78aea31db45ac4b798ef62de2ba7cfa71f7e11dc75f46af86561abc25147e98fd24f2aba6c65f04a24f5a9d8c73b27615d2e2b78b86aa03062ca805749878a07a2ba3cb8721e618dc27f4cb1854232c245cc7f1210622e2ba2d49529bd5d0e030840b0b9a0222ba0c81f05a95cfe01b83e309525cfa16cc48505b15cfe41487c908d15cf63fb884eae77005c1fb52f18a9e4bc2b43c0912116491e9239700a5ef150ca40885323ea24c497b416fac021f443e79177215a4c84212816eac6f0a8499096872c6d4e2e290938aae7305dc970487f887a21fab9bc05b017d507e364941e8baf1e6c2eb86fe8d431a543504adf8d5e1a742454ac795be2b6c3b98ac6823314ecb984117822e046405c5733ae6640d429a9010ae6b1db450657338a6e14ec8035731a07a40242a0902cae5f18242b64d5b8666356ab95c11d01de4ce2b94c29d29a54f069e087d6ae0310dca65564da18e0ecc05c4eb7ac9a3adc6dd564dac9a37ec0bd8ee4ac9b05fc0c18d92a97f10f439d9546a4cf063c1b5446982ee025a08fc469023e033a61ac045297d205636487008fef1fdc40a926698571fc44068471108d2ffe0168c6a97b310ac21483ab074a1c8a59dcbd9005a0e6c0698be316762ff4b828b8117df104cb804bd996760e6c2249535187a214c156815718692cee59d8c2b005a0e6c069830306122f8c2fd8bff0e562f640c3818d17aa55845f74bd9873643f444e8815234a001423a836517b12cee016839b07ae19e461585fb17b20c14181836502ea2d2c59d838321fa4694b19c893000a42dc23a561dab8a56be4298931287b1cbc87e41558892055c3eb85fb0132026c0028001000e02cc0a98155262a11d29d1c04d04e63042615c449005a0e6c069953510a621443e58c2b02ae00b41818309183a5584a388c02985724c43e593a308920e6c61585fb0132026c30d80072c394e8e224839b02af1f2c04c800702ad4d7e033840aa14f1fc40ae4d438086) (ReplayFast.packedGroup 6 0x2dba560cb71267a2a0e75b897687273bcc8328a8320a90b7e00e85ef16e20cfc99e81fb165502361a8808d062e0f5c9c885ef127207ec1e580e901f2007407e830305be0a541c995f123161cd425b94b1194e572a1c9c2950bde4cf41c9820f04c608d49f7824f05e10e4e5b9836319a6330c6188bc902ee2b1a16fc351011a0c5c1eb93910bde24e499e83cb01d203e400e83930e862b5c16d82df17620d8c6618c31179205dc5604bb1841e093c9f7823495af02341eb874306a20c5c9c885ef220624e40f881fb027e0f2c00e80fd025229ac5b786e7049a0d8a535d33d06061b945b98beb2efa0bc4116917315ae2ec46d4817914d52dbe2f7866b267a0c0c5778b6f17d60d8c178977d045a45cc56b4b6f99a6330c6688c8527fa333a56bc0711cc634ea1c9c351011a0c5c1eb93910bde440c49c81f1267a07ec09f83cb003a03f41dd830b2be2461c39f90712efa352c5778071005e2b5cbba839295df2bbc6d4408d86a202340a745ef84e617c42f7822d16c5245651a8a290a1a2652046c351062e245449c801d01fa4cf40468b2b95e625da046c351165609c404685ef16c72a7c1784b2b8e02447c3ce84fa811b09c46668303045a02342f883cd0e012bce57993851b512bce0ba81811e092b5e78f81751bb1248637186e50f41245649089392afe4cf448a8976955b32843344a6b955a2ae42668aae85eb0bd478281791f1924861a8892104e2053a490c01d12423334653492186a20c0c1e68317011a4f32484d77514f920e678f81791fe90bd60c2816b1e8100762dd8831003909ee2db860716e619a2134cadb15ae29da123c3a9038900762dd80fd06a22dbc174801d0daa0c5c49c933d048e2bcc87c8b0304f64da43148ad91b3609a448483510daa0c5c074841900f64fba134cd9b04d240d213dc0fd16de007436a8939048e2bcc87c8b0310720bd41a88b6305d209ec181892116e629aa581c4fb21b61a9425c94eb09f129ae3a18b03208e40d479e817914d52c0e5748b030b822caa490c335065a5c3217ac6d506a20c5c2dd86e705ea0f2c1b1806f0499240e481892085eb158cabf832d0b7219cc17a50f995e6007436a8b6f0b760d441eb867f21f2158c17ac2f50b4143e600e86d51272091c07e8b6f0f2a13ec3c683d7079a2bcc99e835116c609ec0a7808100f643e46cd81c506c62c7e374955714c7298c64f4af396de0ba441c827b15e6007412983510daa0c5c0748ab380de4fba129c6e704a60d8c1e580612af929be53785c115652bce57985c1163d091e00e835116de44ac123524d80f6241a895c1fb00c2053a7bdc46d0e461ac2123c79f03f655fc1d5834106a21b5418b80e9127216ec07e814f2122156c2ac84b527de14c4216843307fe13fc3148246803b2dbc00e82e913892dce37283ab06c52dbe5b1827b05e200741168a3696c720e413d82e3153e26c4578c5c114712a7e1d386e704a20d8a41cc839139524561e58d9a87df18ac1f78442920f07ec0a74839803a08b41748b6e84f7089c1758a37003b440c07e8351060615bc00e82eb05ca09c4131827b03f60f2c0f881f507ae41cc57590712aae1d9441c8695120e16f45b18af116e6142464f49078b761064bc393690e7d09ee00e8271279900761a8827b1352007417ac413029d091e17183ab079a2a7a00ec9a905ea15bc00e821b05d22c1412384032b4d091e13d9464803b09ec483801d0092091a483c56f24d6496c4d4827b05ea16ec07e8351060656c4483814b062a3dec3cf957f07560d0448a4f7b846a083c58286e71ef52456171879f2afe156c2ac8331253a4fcc9d285310d060ffc92649078ade08d410789a904f60bd48818907068255fc19883ab074e3dec48a8a6581ea2dc248ac56f24b602fc93595b1046a03f4181933d14ca245492f912a94cb16ec1f083ff0ce614bc532978315ce49b2bc4cdab02d636f2bc1c52f22c62b9c0c08f6c94cb14bc531926d22c63ffc5328f1ca4db375c2b98e04a25716ec48a8c07253a13e421e8a9f8cda1a0a48acd9b122929961b28a98920f09ec2b780fd06060f4c3738695160a24e43ca933d09f6299454f427b85ea15bc1e5890704f52d865b0912b1b0a05e46c8512b82e244aa5b0c18716c1241e1a8821b04560ba458286e706c6094c1268b09005509ee0f883cb0ade0d44181925b0172241c13d869724da41c2483cb0505e21b9c1288b83059909ee2b7925b07960bd4171827b0dd20d8c8de824d21f109ee483856f24b649ac21483cb05ea03f4181846d237a03e418a95b104f61ac28dec35106060c5c0a686952102083c4754907879615bc1a8890705d25e0c8de4a6d94da14bc5739286af0f290c545837f13f526a650e85c313515e1653785c3156d5e0e92d80f9046a083c1b197818dd209ea8dec3170d2a0d8c10788eb02992c2618b869b019d241e2b78b0507961b9c1b1825105e208ac5ae80fd14fe0bd42dd835115b20c5c34d80cf26050bd62b780fd06a200640138091085a10c44888aa3046a29fc14a82e916ba2c1437382f5062e449434b84ff237a07ec1e583d7120e0d8c2db8763127e322c70042f58dce24442198431085a16ec07e835106060c5456c91bd09f213fc3cb957f0e7e0cb435282f50b712b6609f84189547243c2e18900907320e450c4a9f951616f45434a7995b2)))) (q (q (ReplayFast.packedGroup 6 0x3dac0b58f1a8bcf06140bc8efa85eb2d742f882f48a0b0ba4a3244dd8a7a30e2174c261075209545b9801d01fa0f3c17491250bce059419f84dd049a2d849e28045014a028c10d80bd0056013c28245e782ca310c54245058a0e14142f386950c2a228a34ac1711e4d185628381711e863cfc7a3853b1871179e7538ecf1dc6386c77384ad08924c72282cec102e23c3a268c18b02f23a8a267cd1902ea33921b1c18d02f23672174d103003a2dcc130833107520f3c174939101fa133c46385070a0a0d8c26881530bbb1c4c884415382ca27f454281531e651346268837f13f61de481a450593ee14b425e91090a09141e214852c899f059426792870c2a1d0c0858506899f0d04835869b0d4e1d04267850793ee14161bf8a32899f0d8c28489ff06fe291a1b1c99113322674267877320690d0648a8341133a14144c942e982ca03f418190dd09f61b448f282e90436084494e918b06c50ba60b280fd23ca13ec36890dd05d2462c14d83638e7e262435389c320d60d046f781751e690d06283850914550ba60b280fd09f61b44603830308621c5425b929d2b4e1cfcae5856d080616b42da8689143509861a8801d07b20d8c34a8317027e07c40fa81fb07b62dcc07e8b1f0d2a0c5c614955702ea05e417483410d3e098462d8b990c2a2fc41b28cc70366517a1a0c6e921ba13ec39d829b15cd0ba65e190dd197d09565b9801d01fa0d441d38a9f0ffa0f641b181fb03e207d437486952aae0c5c16182c504aa298c130c69f184a18540508c7102f2307a12ac4fb180e1e54332424f81720b0a126c35101d22c220d7c97b02175cccb98408d8eda2b3203fc06b0ff5007612a86eb00fe03a407c824d0216023400e82cf01fa0d440378261043e08b4113802b249a01ec0a787b50796215c03780e901f20b8c12781af16e62c7a130c06f04aa1bac03f80f9049a042c046801d059e440c07e835106060ba413083410bba0e9c42b45dd93820d8c9518c288683085cad3426180f6496c0a783cb04c10ba603780e901f20d4417282e904360d04015807b029e17741e583628bbb03a4561425580fe0c5407c808d06a20c0c48386e3106217742f387010ba60f5c1e9814f041e270403d82db04a9241e126810b13050d06a518ca684c309cc6538bea80ff0d440a68351062e1a6c06786d5011a01fc03d814b079646f410d806f005509360fa80f503365c840cb424382ca4cf2085c165267a042c126806f003a2bcc0fd83cb04c203e40748341035e30c40ba8bc8835f0d441b18243035e0bc21a0c01d02162bcc0fd826107ae0f2c0378165011a03f41a883410daa087c581890927c9227e6d481791bf50d0600e810b15e607ec13080f907ae0934046910301fa2bcc56c957725f210e43a1839284c3059419f8b60821701bc0b280fd06a2042c33e8681267a2ae456380f901d209840fd83cb09f61b4439f930320e109860b2824d02164cf404685d90d020d0455c8ac725be19f417180fd2afe0eac13084fb0da21cfc05e86a7097214b4835978315ce369c0b58db884c3042c0b2824d267a440c139808d0bb219f42e782e3003a0d44299890700da098216fc18102ea3bea130cefd059e2b044db899f05be116411e826110a6200c498888b2dfa271c44f89c4958f0d4419f81fb02952ae61a8810b121202342ec8273049a366c5b083cb01f20d8c4e0c20f046924260b2933d0d3f2b1c0c681751859042e1398165011a0d4408586d5043e17742c883170b2e2704198869f0dca242455c87450f4255fc99e8ac715de034c8ab4aef831a31c2563c33506622f040bc8bac95730d44139810b043e1b5418b89c112121a7c074859100de059404680fd09f61cfc1eb8ab927dd2b0689e978893830d44139810b0daa0c5c10f824d00de0bc41d393e4821709341a88303294627042f486cb02164e4410783d293832d8c126c165011a03f417282e9138207ec1e5822d267a093419f84fb25be2b6488f94a32e060d8a126c22d003a0ba44e083cb07ae0b940378b6127222b04126817917822b1c6fd424d86a236a41268bac958f0d8c126c24d0bd12b060c689c1079607c45b0813f025205d46168d1906c600bcbbe937f1c5927060b289c1267a366a4e0c06f02ca02341a889c1067e086cad38ab980f6053a4e0c08d06a249340a5821b2b4d2426037808d06a24934ad344dd81222d82046c06f003a0b3c07e808d05d20b8c175890913824f341eb939109b9270617582e305d20b3c848925b0bae13764cf89b7139613744e0485792d625e44b7898309bb08f426e83490d72215a541c175031a3d02535c44f0bea4c2a484c08d0daa0c5417582e906a2496c848814c90732abc55b8779157117be21592fc8727273416fc37f1375044e286811284a709ac2f8408d811a1b2c00e831505be17bc5b8933d04a607ec5414253811a1a54365831506060d442f782df003a2b041e58beb04a65d440a64253860603f4881801d011a1a5436886cb0daa0c5416f85ef158207c41e583632efa2fac1eb8b71267a45cc34b812904a642445358b2b05b618f441c8ac70726242241cc83900e22bba595c20f05e22b5e115802a94d71d8c15b82f1052a29aa129c3032206023434a86d5062a1b443658b7101fa007416f85ef158207c41e5836317d60f5c094805f049e094c92d829514d6) (q (ReplayFast.packedGroup 6 0x2aac5da450585422f9227cd19b002e1044992842b0c1e0fdc1fc84610b250e7e1cf810d0f75134e02884490132074c3f49290892f166424b440180a24b321f7c52125090d265188a330eda28d219fcaf114790c2e7b086eb1ebd0bf61d5876484f71fac13d8da51b22059c6db414d807e0532041c0832b750bd62fd963685d310a41d483ab0a6109ee13d910d1b0d09ee0bf816d1b0909a61d483a72e6d098622496ce84ab1124852422b81423eba0a9c4330055053e25b80ce829b09944e040f9899a4152046c4771d4901f621684330c8501ee21c83fc80f3141c17e852c803b0d4403c801d00f609940a6407b81f203a403786f4803b0d4400e807901fa0c0c03d807d224a03e4074832d07b207c40fa820f07b61e240fd833527be54240158091118e23e427c88d70a124a1a03ec07b06a2007403c832d07b6440c03e879b011a0dfc4fc407da20601f40a789fd220627ec03d9103134a0d4400e8079065a0f640fd910313ee440c00e835100f20cb41ed83d9039e07c4269898b0ed60d2445e887d0a9214241a8801d00f20cb41ed910313fe1e344fc414f80f60dfc046c351003a01e419683d903e2266c03d9103003a0d4403c832d07b207d40fd80fd09f6054a03ec0fd144e01ec88180fd06fe27d203dc351003a01e419683d903ea03f44bc8351003a01e419683d903ea07ec046807d00f60f6c0f89103029e1e344c0414f92f6260c39286bf0bdd023603e807b003a01e48818351065a0f640f883db03ea07ec07e89850f1225ec34a890680fb0d4400e8079065a0f6c1ec81f50f36260203dc5bb106201ec1a8801d00f20cb41ec81f50c2901ee1a880790daa08bc18b80e900de4c0a03cc08d0b7620c4046807b067e0934174801d00f2053c216807d27de185203ec2e9049a01ec19f808d003a01e403e82610806141203ec35101fa0ba4126807b067e0234115801d00f2053c12a86d5045a0c5c540924d09f60fbc13d40798b7643b403e80790106085c482802a829f023403d833f05d2053c30a426184c229e4569426184c229cc2de8a7484c317042e18ace829f01ec19f822b01fa0074134869309f602342dd824d05d209841d4833116e6440c116814f05ea0c2c2b18401151629b42e08a868ac70d4436a8317043e569a185c90f1216240217ac6d50606158c9b2840307fe194c9f784311ef5053e1a886d5062e08bc116801d04d21a4c115808d0b7601ec19f82e901fa0fdc38a910526ca551c1ef813f1072053a134c08d00f60cfc174825501fa0d4413486d504f60c5a134c2e900f60cfc046870116ba09a42dd8261075209545b980fd06a229fc1858317158e1a642dc83ff0cd210bc298814b03f60f3c08582f4861708ac04685bb049a0984198825516e6007407e83510616493435c4701954623ba35cc3150606569c1f083ff15590c2e3d08ad907bd08ae174807b067e08ac4c0427b81f216ec5b9821f044e09a42b185b904f6441403786692b4e10ac20183f684570074892808d0b7601ec19f82e90f2a0f7c11586290d1508ae07e85bb06a204fc14185050832215c345408d86a20234368830b045601ec19f82e901fa1a564bc86b913050c2e3c8870084570074046830b045601ec19f82e904c20ea45b9910312f617be34a88c512e50c2e0fd879707bd08ae174807b067e260a046c0fd22062dcc13083a905d201ec19f87b5045a1fec115808d1536299c56a8abb15a62b1428486bf0bdd023611587fb00f60cfc174826107522dcc88180fd12120c2c54c879f0ef2023456449098d6e1b0455e490792e61a544c188c58bde261a185c7b50ff6053c462830a8f3f1e7c572430b80f60cfc07e87fb09f60ba4130835102520c2c0a583cf120d1e7e3cf8acb0bde2b82483cf3d1bee3b8481a80c3006a4efc97d414f80f60cfc07e84fb05d209841a8814f079e2afc81a48c5843601bc03095a690af10e497c422b86a21ed4130833106061b2c11582210e0246ac4189273029d1fee03d833f05d2007434989808bdf1dcc2f747b585d201ec19f896c8d7f1ae435f8ae0867f07d465b407b94ca01ec3da81fb21ba0cfa3dac07b21ba51921a4c3492ac901ee03d94d7278a1d0c3ca82e929ae260203dc2e916e6007403d83df03ea03f44bc83df03ea07ec4c2939112f6133481a87798ef21dbc571407b85d20c0c130833123561ed412686ed00f625da3dac3510606098419891ab029d1e7e5658a690a122b9238aca6f156d18564be89830b8625aa03dc045012201ec30a802a8ddb03d40cd46eb8a7214d47ad469383f61a4a34ac97b12d214244c345ef8dda23141ce4505af0a2ac217acac9158a170c53842e981fa00745b9825505d207ec1ef879f0f2e141417a8165008a028a17ac0fd003a2dcc12a82e903f60f7c3cf87970a0a09842f78351045a03f400e8b7304aa0ba40fd83df0f3e1e5c28280910f3a086c11082f5249a569c0a545ef82ca10fc1b5957c8a0b05946cd85ef0cd21a549bd822d087a1902174c16504aa2dcc00e80fd05d20f7c2828d9b09f6301c39d87950cd21a5614d86eb0e2a1a546ce81811df11c566d681811e111bae0b581751b6236fc34ac2a3162113e6216843109f1141628280f905d202449e680610d2a569a2f8c5f1030a05e4783469fad723dfa34ac1650c2b086c05145f19f1e05ac7a145e78bce) (ReplayFast.packedGroup 6 0x2332365c78907b50d4e3658352824b0494aa047bb8d921d1a3dac71922521902136c46f2e95021e043805f00ba4982043c087011209b4840479f8892111c6c1479b87ae4bc23c6c6d50b8231ba36ac6d50e291c1e13982328dab31ec36a8707189d1b566198c4e8bb31b542ec4715873631ea36acc4f0102474461988250daa2cec5dd46d58b82313c63580d3176d1a0ea5a8bb6860b31ec0408b3b0609170662785c12746328a311c5fb0b46111c32645db8eaa487a2e0cc4f0b821e6c18245c1989e16ec03385c1293a17660168c7a8b830cac03392dd1ac50c16b118bba85cf0ca418e86d485c700cc9b087d70fb220f48aa85c107d50556033963a825704ac173809302aa1aa434e83050606536417182dd163a0e04412867f0c4618bc91087408a1715340de91e482570554173812b060609cca6c82dd0466564c2ec935e8257184c0aa82e70102142c09586830e2a176c61985f50f1a1e2c5bf9175178d1e365da97051719176e0aa82e70102176c635471597460b9e1738c7a8bb7142c0aa867f1722320cb75882485cf055461981550bb60b9c285839b005a1c540698b7f174e1bae02882ad29a50b9e285839b02aa0b9c2b792a485cf013437582e72ce5176e0aa8bef0bb60554637839b0e0f1c1c016471596762ed2383c0d31775176e5e581548b8316fca94452193aa27743b989e087230e448e5450b825632ca17cc2a7089e51ba0aacc7b02aa095c095839b0c261a14a4485db0bca09e49af839b0c26142c17c852123b2013414d96728a43311463b8be3088e0a9c028946e8a172e945c58b81054e1c54a1b42f980660be4027840a85f301ccaef915529ea2ff20aac12b189e148463d839b0c261a1c3b5815505f2142c0508aab18ed142e1cd8bfd08921154ae88bfc85f3142c1cd82f90c2a2134a5a94c310a621643e58931103e51c4b7e85c1174d185642894c28a170e6c30980a1155631ba1cbc4470bea224c42680c7113a208484182a721aa428405b82d52bfe0e5cb8d850b104e1c3446445c1888e17d40639083054e435485080b705aa57fc38383972e36142c41388c882ab04ac63d8521189e055430a8ba517021c5444987c90b8251c45bf45c187361704a094715a8d20e6a30ac61517fa01445fd94d28c2b0e6cb8294c310a62144498908328264c3c2b78615174d15f62af888d10e615f20aac12b18f60e6c30986850a420e6c30980a1182231dcb8f839b0c2602845c68031015a32940aa452198f604ac016839b0c261a1438a85210322064c6098c03175257e48ff4521805a04ac1cd8613189e1a1438a830306121e34ab090dd02560e6c3098685005a1de418183092a46303402481290ade0424237852116fe1ecc5c645218736184c3cf852108022ed23cfc7b32e0a31da3c6c39b0c26304c2fa878d0c361864392856f162e185414d478d805a300c449889d21061f4c8ff8ba924362e14987923b17a91c5638a8c088ef30c0c18488b08e2b00b438a878d073633245e785fb23611c561cd802d0ef21e345df871502ca52bc2b78c0c8f1b063c38a4779873617d4941889323621c541cd802d031e2eacb7683e318222ed238acc11009231a22e0c56f0c2914866088155974e02845da412b8256439c4128155186604aa0aac12b0a420554641802d0d521a741828045239a33043a2872f23e630ba0aac155025617045c8802d0d521a741828045239a2e5c3a2872f23e62e222e0c12b02aa14842e0868b063a0ca41418305060609744d189a506ea0df44d3879513691706354869d060a2e2c624802d29aa31148788c570e8a305c183c72f23e50556a5a812b860e2fa4095830702aa2eec38a8329064e0b3c16185c08e2b0a841cd84490bf632c4002800105161a5683d955a8b830a84182803f2646248c1b28c2082ab04ac1838155176e2dfcb2b8ba682ab04ac183852102aa0e6c34a8c830a0a46720aac12b060e14840aa8c830a0a46745c841558a420c1c0958155173e17045fb41558a420c1c095831d06520b3c141815517021de43c64155a39600bcaee87d1282a1c548bb94c482570c1c0aa812b18922f7c5d98b8b0a131124b84412b82aa142441283070cf204ac5e88bb7174e112435cc5fb0d721152095c825167632340958b9082ab142441283070a4205545dd83070f372cec63d415598922f7c6318bb3089217fc622804100c2104c8d4912d0ade305c2fd917902a91e3684b8893113a420c85b87d326aa02623bcc56f06520c9c18e832b174215cc3758b8c8e2b15bc5fb857317c61bae02696d6860f0c1c28495e501422e8c62245098c2619cc1cd8c48860f148428486130736320c5db83070d2a019c309839b176e4fe48ce43078c260e6c02d8aab18d600dc04c87d1103e0c1c9fc82d2860f0c1c1818257007e444c1184509859e148465580a10dd6016c55585090d322ffc8eb93b5218e30740d18c73053a111496b8157180a206c99396548dd71ab434e86eb17461682375c6eb063a0ca4167828301425b5c0268bb5171a1c06a63919c8dd70b3c0508ba318e91b5614196ca8d7f26cc4d785bd13591ae642989312d311a66a0d8aab18d51a561cd8b908c2b0114b6b45ef8892574422a45c1889200bc65845218cde19d433b86a90d3a1cfc18e832707b6313c2908cba8ac727bc1ba89fc8a430f0c5024509a836))) (q (ReplayFast.packedGroup 6 0x16ca2c8a9c96e71c841b949a380225af240ac67b26f50fe6965843701260fe41fb858b102a13a44d147078cee09cc17b870716e6449459140a78dce5a42031d2dd002e19dc03180a7085654aa5cec17112012e667c2878b1b692e5e2208886971b12d4a564b8b86f211d25c4d34f090a0654a3092de970b06349504b818e5e186c8f592b88557068c9988efe85530144224885110aa420c8aa80b5016654a49e582ab0552043495a4b7f82760072458c2350466084436b86b08a031cec21e80e70a0210bc4584b738dae443a5b8c609273a2c1a5b7c6d324c5233e0b588ce94873eac0508e5293ff371c6f98c391af127ee3b887751485023e0478ac093ef27dc4ff877313f50e1e1c389cc96c70df41bd898493db27e44c0837b13d92cee37f963496570ed44194aff95fe43145ae4b1fa50a53243b24b17946e170c51e462380ce536414e8623081d2c4e2fa887d0c312c467c29039035639f2584c03304a9248e22a892325152c0eae2977910a12bce122866695e33b6c76e4aef9f0a04bc76e4ae79a3e355c697858d19f92b96192833107b52b8e7c1853d20152b861b28f0a95af0c7419383d895ab20c411b4ad385460ab47264acf86460ccc1414acd885e45ba3bcc77925551ace19586b28c8b05a432246cb87561b2a3cdc6790f351fa622094ce82331dac08c43578b0a4e4a09bc597026d09361ab87e8822b04541264977984a350a2d8c2bf0b611e4603595fa8f1f1b143c845178f1e145a233c46712ed1716b2a85c495975b9cb8a4ac98066562236dc25b0db5135e0a084d6958f112cb6e433ba0fe0cea370c0352bd9019603286e08d670c8c3594ac5885650a2561c17525d527960bf89e49583111cb1c40b1839e02c255fc16718a12af68e89370957706cc77f4ab9874a27d255bcab7030e05c46cf4ab79d4205d46c54ab1874e3d4a556c1f501091446288885895570d9478b4a7194e20ab41518e4a95470e6c63546ff8642437a34ec31d0d3a1bfa550c71122352a7e3f8880d06d12a6e1b2815e953300bc8b546e58dce0cc419a86e5236d2a5e23b952e81c705c401c80e295171b342d04645801e002c83f90830c892a1e0498a85897a5bc224bc439092d2a0610d8ad68e135ae438447ed80c2416a232c85121060ec615695368613010421484bb225a5d841fb41f3952e0dd41c18aa0811304fc09e8041061215340fb81f303f61fb4044933907f502260208021011211942148227023e14c41d88089044a0e02184c13f027a0104184933907ed0c26010813f008210a421b8309037e489c20580892e860fecbaa827916c90c268da8309004204f402096c701111fb61848021027a0514020808920e65782232c041225a0fdc3698465091d152634d95a8826715243f6813294f715344f54a79820a4ffc0804645834a191253ac321062e1c3a537c5910b3a29bc01f84188fb31114b0747918f221f62539d36b1fb129c67d882a11cc929be3148a1a94db0f849b2823694d31134253931c94cf422c40b846f0ade2e7426d42f985f20a9c00090be94cb42148c248e988224c92427c3e3109d14368a588e886b70d6c28644f389e64d121cbc3972df9298e2f78e428f0b0c7c190831d064a0c8c97242c98f0a0b22523cfc51cfa02046a64a3582464c22519c65729b10b961aa82e507b528ae0fa92168d8f0d5417283d88baf1b1c2eb4a27896a13f2502d54d013527f69ef840e90c7009400c8100817f218c05f45178a2e1d424fac34d07b504e609c801c93e7199412886688b0f10e42c349b58e5215044da49ef8c0e19bc332468d8a8a48b22bfc47f090e48e2145c2a1196217ec0028001051641ecae7457b8af61a342bf49e186fa29ea4e3c3452b891436122850c938312e438984fe936f11248af49b5a38a457a4d6d3b10cf626b24d9c43727ee11f4241961f00c2104c02084310972101c991946d0d6126be861944f2aed26b6aa2949a934f228496249a5a10617d4414800d2141268e23e899da53a5a02203c6e90dce101a2b6c5fb233d0fd621b84b70972164c1fa8483085e4a742d6856d0046102a4cdc5b5117d266694e847d246e537a4c9c34d06aa08da4c8c841215a210c8bb818b0e5e136c30bc4250c2d262e368831681c7030c254847726e620ec420907f0fca42b407149898e26477a4bcc32d063e0a0a4bbc5232b2d02ae14b80aa92470004a4646f187c61bc206dc535094e036a34ac5f508920ab44a4800500021a54a1847d3a826224c44e90830fa64284000809885c74d843ee88a50c020ab422782e30c9924568f69600921f018420a808a89df181c277490b82f645ea484c0412e85241e0a88b86859709141658282920b0974aef4901aade06cc25680c3214e1f5a47cc49b081d208e12e89a08d6b208c45a86b4919b59340e448c980a24d22463c2a124210b2e18f82ca918b01ac2db840a917b575c04c48b18ade4dea446c0512a521f54850487d854e224c44e9177072e2134410885921aa0b543bb95b290cb0de44f94857aac6052a41cc4172a0d209e92d82330dda4b8a40ac4ed09ca13cc41f44e9890613a23fdcb13013101ee21c804b00f64fcc24b47eba1ea103a277c6712445138627784e08f071e0ca6647e983e2516a3ecc3590dfd1e761ac879d10291d461d592848a1b0eccb6141138a1a0e8c089875110ca) (q (ReplayFast.packedGroup 6 0x1d5c8834adb89620a54b3880490ce64d5c21692f91e12181ca9582cf0f1a4b44961930325092b4653b8ad115b51eb602487ad256d4bf62589098a5f306746cd9290a5d719941ff8530a5cb24349f752d18092008401480c917d608c4187833917064b42961c04926064ae2931c29524c54ae619c93df276e1024b588418a56f0124a9194e90466042413890f52341322e6458d990316380295ac67313014aaeb328408a54738340389000a543089c31e529f84de4f7c8375291852a25b2936c673057649b2907ca5b29da483a942c419189149b6a2e83ab05dd498e33982bb28ba0eac1794c498c0e19cca95926105763122930d60727be102292fd3ef131618f25e3d2c3178d495e483929f170d1f56028844d2a521f5405a47b7a6fa553c3db4d3b80662412692c3c10a7a4722688c031120934166828d25284a344226ac4d52b893476028948a9a1734ec68e80e31a1549362aa869f142948ee7e485411f7d48b60df875f0a5d488e3b69444a3431064204469fa34214d434f50e9831643a2910ca9d0666128c03f5219937226ec1ba89bca42316d4332516f8cb645ba23cc43908f218ea900d5291cd147ce20c88e488db12d4358849b081211b423e8418a3cb19c42a9515ba2b65ce28efc527081d47760bb84a91619143e24a850ea3af150c6da51cd82f245fa564cac92e7146f60d985352909233646680b8a36f095cb2a51a98a8639da8c5c00927a94616a7192b6a2f70a84a9b4fa5902641fc65544219cb62aac7d28fe51fb63c5c1508420a2f306e49a651759e263f440bb958d29f145be233840ea2d711246bc515f8646128a670c19f16c223525a3c36508412be66708dc51bca36846f5825d06ca0f0c57c8355168d3c7e15d83cb05e520b62a786070ce2488c3aa8f1f04a22de416144d590a647d426a442182f21084657882ca2af1a9c067512b806e1972677c0e319dd444e31c85dc9c4b389472880e31c2944362dd80ad00e144160bc8da0a1f30a840b18f24957706ac55d50df830e05d475150db9e4a4ef4766447988f24be243bc1bf244d11e638992fe88e711cc23c8876a17f14dc6f550a788d2529477f50a580e23f7a842c4390c0e4d1c31f86430ce242126aacd552b9d427e0858553142942762a28f72a1274d149b444bf819612fa3c3d77308691d0638887870e8142463c394cc953b5d5c33342bf8876024c4e9920528760afc54e4c8d95e23fb2408c85710223d6a032c2110092024c03295b1046e569c07680f1191942163898740a0f700ac23580ce97eb0c74194828317e941c64e0953ca0cb17d48d844cf9a2e05dc267505ba2ce3e9a7d8c55512f53ebe7d680a11ca93e4e1458e7686ff203449890fd06fe11d27c6d6af2b793dee0c397069ed70a8499f4f5f890e50127a9cce70f6e336a7a5c76b0ab13c7e30386710cc9181654286b0895712ac3024f098ce6181ca958abc9e0f21443ec4c13887a19c46094f0588fe064490048bfa5960134abb88bf29253bee6bc8bbd1776591c6714bcd9b0233ac5e6964689ab14d426a4ef9895250aa779c47d26d13b8e25a97449dc3006cab94c718c1631c276dc609117d398e7318df49d6f33b40408d82927b24f46f64eb39af251cc6fa4e639d6637b26ecc553145d36a6167878d1c222f4c9c64a7b8f9258023bcc1910ef229ea4f3c38313cd367e39887a28ff71f2c40687fa9b231cbcb8891b09b171b5c2474d63a13a43f26aac7dd05425d026a1c43f240d334e32b843499a35af47544ccf894e14d492595c494cf062c39784a714cd333625a91b3248d08ae1158e5699930974ad54cc383264f12660c1711301176e54285da997f451422a4cbb997622e4a828e2099772e5c6864cb783364f12659ce8501023552658cd1b2a0a3d2a655c1a506ca05ac0af4ca78a9a15fa651c13f2a865852642c57307ce24c46424ca18bde3a1264cd6b708a9323664c951e990b17ecb18943e98ef14d473c4c758142393a5c7c72f171e4a0a638c4bd08690ba6174855298d7530c4298c6392625bfa62bc5ef1d11314633c94c098930edca2e4c45810235e2621c85323ea24c424cc61704da1262619d0e7206130c601992b6985f150c616d5af2b652226444885898531804a3a46178e5e185c5fb4c1f8a8e14f47044c1d825e386260bc7f1101a057a2bfc4b5236610fc04894cb032a15fc6034c138c0e4de2608c0a11cf930267d68ff90e163c7a602c53d0e15215e1e083c51f91092e01d80912872437402d9205058a490c190824b10ae0212601c43f0122532a5ffc77114811b1e13486c697fb151c29e906097f71294a1f4bf78e5e47725f8d52d23652f8e15194308c0b18144234bdf8036518a346c1850d1922c621b829526d2167423e94950c861cd44584bd58a82292a5e7c8531262425a5e5c931012650fc84b90fd094a15bc392957709d220fa5e4c8512b890b361668333003a1c3a5e3cf9b1f252f0e14e865c829b09c404082950cfa1644a4f82f1029a424a5dacd9b24ad209e1388826909f1fdc4274bb38542058a5d8d72905e12eb62248ba897575be4a614ba9a8f650f2144c2a729a5058e1b284ad03664ee43eb87f1101a0a240b14ba790a621444069083213e002c8504ba58ae6486422a4ba3ac0612a4008800f26350a260078288974352ec396854124952e7e68a8474953b) (ReplayFast.packedGroup 6 0x3fe406d8ff48e63380c06d8dfa8d973f346e68fad22ea3952333c217044200ac216863e8ad30324303894d07160c3c18a83032a560484a3f83810d9615a406580e90d6207f43338bd90c751b2e303843926d218ec07e86668ad30e2c30380c9129a04841c08979222215a42018a1a8ad326042b488f1150115a618783150c0e18f43338ad90ad22d74541889e8ccf07fc0fe87970e822a3a064c38b0606181ca95830f024218d433380c907024f7c93c40c9861e0c0c9ef83150092085cb63822102765b2431f842d01924cb454646358c0e54aca3f843926d211e431d84810c6a4544334466787160c3c18186072a56199c064833908322312333c12107160c0c18783810c0e54ac9ef80490cce23c4015466786060c3c33386072a560ee4013820f04364b0c161863d28ba41d436582068ccf181ca95873101920ce4a0385b70ccd1cc604980492606460496144b18056366c46a438b8c0e04843ea838b064e0c7c4a6883509622a841c0464b92e22d8c4b944b1809225e453e438b8c0e54ac09081430716192c41a438b8242181ca95814307020e2c56787d5009251fc63483b910c6548c08285610052032c86482390e6207cc31c86cf28050e2e303952b00925b5c11b883507722aa20a1d3770286099413a838b0d42018402484b082870124b6b82370052083c080814327c129f69f382371dd610642378a7d16ba37943d98fde8fab181c0908613073620d43ea831f129a0e04a798aa1827e07f454ac3cf0ffa0eaca2e4a918da207ca547c7fd0cd129be4a6875f25d525361db83b30cd124fe0248283046e00a49ac47d58242184c1cd88350c0e54ac02487d5047200a41078101255a0bca41ac6072a560124a3f843926d2587c23c863b0902009c4318635046e27cc87647d58702184c1cd86072a5601241dc9523020a008401480c9046e5b1c39881fd040e321c8d04731aa560b941ea91ab20e62bca368c6d1250a3802368c18d02ea3d1a31ac6cf129907ce0f98a91152a0de454744b181924edc09d9643024d0e066cd898085e701246cd838105e64ae21c0d64306720bce0a19098824319cc14a82f307020484936910725410e060cf8a6e85770aec6f0818b1b190aee0c681871d9d048617986d11e120aec30386732a560b3c3c6829525a20c3c9ef863515660b3c3c686070ce654ac18793df09620a540909357085a513410b841910622d741c04635859e1e3430386732a560bcc18793df09621b441dc829525a2012478481210576040c53e856125ca0b3c3c686070ce654ac18793df052a4b4402484b126ae10b4015821715a20e022b0ced1220a37821c0d0a51bc90bce3688673052a3c7c36882f30ac2067c14a81210ce61cc441a8635070244bc1eb8aa128b91cc65b087308c6b0a5441a863507ae0e02398c29521921eb22b0c2f30da23c2414a81210c0e19cca9582cf0f1a12c431e94e9046620d40cf8beb07020f5c897945d18925332179c6d11e120a5415d86070ce654ac167878d096251fc02492d10ac20bcc2cd83b9020e1f5412b826f17d64a7c9ef81d514fa414454687310e22068c0f7893f1bd6406c79891dd1a891f560248107059e1e3411882f705e2008c1e881ed1e9d0ee656c83b885e71b4425882950c0e19cca958f090ac20594167878d25a2048415d863d29d208cc12b826317d62ad495688bb08de1b3c53e8a8d03de07b48b682f3081e0a7433187a920fa374c69a8e5b1fba00bc3ea507d938644e483e46d1833a1b4283ecde1217e378a368c2bb1dfa4a4215dc6070ce654ac167878d052a0aec368819f20fa03b4113830f24da4f7c559507da5f219cc14a8f1f0da2067c02482bb25f23c2430386732a560b3c3c68295096251fc968909f07a207d49ef907ca13f0a54167878d0c0e19cca9586d1033e4b4402484b105764be4784947f05ee09bc13193df255a41f608390d720a32dbc8d04f4f97062a36b32812694fb59248d046d18da229be5b092f91e124bf2368c67300920aec97c86d1043e0a54167878d0c0e54ac113926d25a20c3c9ef802b03aa12c453783d70272442486b810294df19cc15d92f90da20a5411382f68c6b18d4537911b0e26278601382308f5b2a344f08a7c8da33c2430386732a560a542588f1f0ac30124167878d25a2040420c83b9918a4ab215dd2f90c0e19cca9582cf0f1a0a549ab863d085a43dc2b086d1033e0124b3882bb25a24c0c3d6833885770aec0df83b8956b098c5f587ada55a45e2368c5610ce60a5431e9357085a4be4303952b09621eb43689107156a443c857898a956b0b3c3c680492ce24b4498192c303724b3a3d6c673052a18f497c8f0909622ad45b087ac989312848d04ab5a9d2012411c8eeb08321b3c95547ad88322ad22b0c56116c2067c95a45618ce60a5497c8f1f0f5a0a54b38804926ae10b4339863d25f23c24af286072a560b3c3c684b128fe4b449ef9303289a0ce49568561024e127c20c8b6714b60c543588731213d2d9e36796648ac3181c339952b255a4f7c0b28f09052a12c40d181ef03da45b462482f705e6103c12b82170cc6296c237907d0f52270c2b0853b0a8237e489c8ff28ac315845b385351e8e38042568b0c96cf3d3c70491dd20a12b6e5b58b670eea2d4a3d6c2950ce618f425887ad220e2b6a942c1791b5d441e33982bb28ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0c92d84790c6642a454290aa874f19c4095947f0c0e5e040a19781025607f40878ab906b61ac2127d1e5019106e64b5897d12e6260c4c289870b86488a0d7c973130a0de44ba414386da06fc0dc835b06721ac424d807e821f126c25d840f0cb214c203cc0f5019219c40879377027e0e9c03c86311176435c2794079849e032408780f5074e04fc9bb81431176435c1b984630ce206bc4a281ed00f21812231c1f90915050e087806101ea483412780c90ce225041d38143027e181c090847926ee18cc338812b0c0e118c5bc81af128a199e1d2866d07fe48b4302c10b23ed06be0d7820488c70124a3f81f90aa6118c07790d704460dcc25fc8e311c20de447b4463820e1b649f980250c09108635384a2874f093c12b8143009203d4087813f0c0e04849bb80c910c6548c0828029047218cc318843516e6435c25f81bf03fa07fc1dd85330c9615848e4838f86c63efa127c0f51ef2043a0a1c0f5021e181c090847900c20324338812b21923de413a83db0fa9043e07a80c90ce204840a1824f12f20e3c0fa9575289e0124090824f12f208dc01380c9046618cc85480f502860e3c0fa957508c611bc30383a7075619b4338914703da51fc23c863116e60cbc095810f245a12f41ff92ff0d6a0d244fb866715561ecc6ef438f8242093c4bc80c9009208dc11986330c62009c8548b730915093e07a81430c0e04840248479019219c409590c9049e43841c7830d29d208e445d8027210a10642048b6709150e3e07b936907710d6e25e96f4849f0d6c07a814300924324303812108f20324338812b28fe08cc11b93e70c6618c40148027041e42a4956957508de118c834824f071e451c1ed832306b20fbc336810f150a14bc97f83ff0d6a0d2433384210f662be235ad1f72022199e35089a9142d043e08785e382160d22087c4a302160d045148a3113d2043c4b045b79d323d54a229055164e41721f7c65907de103a1c7c205289e0d8419c934d0aa50d6e07a8143219203240f681eb0ce2012418682391176009c245862f0e2613ca19ec65923bd050e3038121009203243388143067a0cbc4bc8233046e18cc3188029004e3bac08090a908c6582c5b9848b07561a4c1d3866d06b614bc1ff838f0a4b287c50e876d14410e3e368864a86b7128c0858341250e25ea19ec1430c0e0484024847901ea0324338812b28fe432419e8239046e18c4870926903fa43b41dc85b7048a4da497f85530cda1c6cb7a433d809200a4107962c82870324090814312f20ebc1d48233061b18c42454143ac86181c090804908f203d40648671025643240a18239046e18cc31890e10bc6590c3388a91061a073489190a90a4a14641c7430d8256019ca6c865b06b6103c0828c87040d050e01495b681eb0674064867101ea4404090866704422ed207ac121019219c407a831f0e0a06742ad83df01a2366c4be897112ea25ec4c1833d0d860c343bf86b481eb181c090847901ea06740a14479acd21b9207ac0c90ce203d4880812108f225e40ce866787be366c4ba897d12d6260c42b85c31ec60f0c7d04479819219c4090819d07be43246cd897512e6215c1b28efe85e704aca6c80bb0cb6588207ac12101ea25e40648671033a0bca1c7c38f12310bce1ef90c91b3656e20d7c36d091503d60248121019208cc11b93e70c6600a4013820f01ea067418f832f127d03d685481210ce204aca3f860701ea1b942ad82f308324da497f8a85033a366c0d742f3a582067417940f5817245bca6c40c98092181c064847900c21cc493c80f501da199a39bc93306ea24a207ac4790e62032409080f5063e2a5430388350e6e29bc5b98b148e6f1cc430380f5129a11e409f8121063e2a54102806124f254ac193947f0aa61d5c33483ad0e6e433c362848a8e6f1cdc06588f10446486239bcd9f0e6e1e8a41ac061241a0672350d0430a8240ba07ac47900c2032430380490d4203b407a866701091a8623c93770242181c398883504cb0124a95879700c249e49068265153a0ffcb5896c70d42546241ac0490c0e54ac23c87310f2e0324864813f00c24ddc09081ed24f248f41328a9d21a2041c56f87d5a4324504a2c4797abee591a398c19d01911b2e3658b43169d1b2e365838306fa2d22365cb3906f22cfa31ac69f145d11e6064860701a2048431a831f129a25e4b4f847901fe03d49b4819d152a20c43a087970cd20a743ea873122622dd488994b114121b2c9758a1a8d970f0c36547d5839e1dac20c898f143a257c6ae8a108f2f181c4a6831f152a08143ab875f0aa511e609086350c0e25e4100952b009251fc11b802708f253ca3aec63b0c7a10b454046358242080431a94f28e832c5c4d847319eaa359c8008e0d00661972100c329040115a64f982c30cd1158eb938b4506ea2d42245c98d0ac60de41c189e287171eac3a9873684030c741418c0c81d328044328a1e8193181ca95947f07160c0c18a80c9129a080406580e90d621d7433483a703fa0e02100c38b0c0e15a4030937701922534b4f830f062a0124090866710620e0409f808b020611bc245846314de1cc49438a950ac211144a682010a66154c22987570f46214c42886690e4a20f4841829d09aa1d0472f93b91e351d061f4959b00023724ae78d7a8e632b443988de522723f7a398c7312272) (ReplayFast.packedGroup 6 0xe060198039006e33621becbc72ba63df21bbc53f0a6e3dd2185c5471f3614ec7c542f3821628ba132cdaf030e3ab210fc49510f10486185853d2da101e65b58b690ee22d4a00dd0e7024201e42cd801b00c2087c13286710c5a18a40cf8b6105e648f418b837707b60e943d643778b360184179923d062e16da179c19f0c5218b433883df05e6180c1d742f380c200fc042822706ed099610f81ae849f0184bc0803f0116102410c81252d8d087e00d8061007e01e410f824f16fe089c042424f8036087c0309781007e01e42cd859d0242181c12786710c520f7c09f879724f248f49068a79225e25141ed91470ccd093e030803f0b3616743038ab1045e04fc91e8a79229e0992117c03f07b2485cb1f421f8036018401f80790b3608bc113821f010a49e449c8115096108be00d806100f208bc179824f00360184117807905e60df487b921886fb006c030822f0c0e01e4179807d16390bce1129279033908be03c85b7045d093e31483ae845f006c01f80790b36167453c813f0701006e03c859b05e618b431586290036067c5b0822f221e33848548b730f5908be00d807905e618ac316859b0b860c5c10f822f0c060c8c18f824f19c2145c10381fd215214640e6424f8126019c83d977680370bcc338812107de2b9409082f30ce20fbc1ef90e100f2175c314862b0c5a04ac2cd859d0c0e006c8a3846b03ea07b41be830f07b61ff41d5866d11b6093c9f7437d80921674a3f8231020e008c013905121521c841be401ba1c2006c55c8393872625b200dc01b09250fbe03c82f30c5a236c17980790c5618a431690a916e60fba2e1c07905e616de314862d075d145e6cd896c8927012408484192a462314876823100464aaa093c49f024d0df64e689b906fa26ea235c0ed0035101650489f906f228fa1d6c8e111be0df447b438794122ffc51f437792da0e1c4dc401b80365a92179c0790b3a53ca10dc96d13760ddc4de41f187362a8c5db897f172103d605c964d05e501e607a807919c207c41d6821a87df26f44e6837913750eb6030803f06b308845408115010907c603c81f10437067c10d41f180f2067c1d680f5080a01e46708633074e42a4318806103e2088c235894106b20b9419780ce86b318141ac43a780c21964249840e83e31014318863301ea00fc03c8237004e42a45b08b730c9506be0cf83a681eb01e40cf8405024203d44bc807919c206bc31790a9075a18c4389910929d20fbc4a090e103e22d844ba89830eea261a202c079033e101223cca09147a1dd4520440580f20e9a0d7c079033e06ba1d7c9bd2daa27320d7c121075a03d44a090e100f20d64302894b16c206ba1accc8b03e225d44c28221070625c20f8cc8b12d90686110848a81fb019c1b680b881f328fc51e877b141103d6090807919c20eb407a80fd0342432c07c8359249207c4349926907560e941d7435980f2067c03c821b00f203d43198b6111aa06bc5b990a8834303d403c81a106b218c4a50435980f2067c0d0812100f20eb407a80fd06b207fc6708405046618cc8548b730a2e41b41d7440586a60d3455c83db07560eba1acc12100f20eb407a83a907b60d341ac823327ce447431990a9265e0fbc1d7cb610371068603c819f024201e41d680f501fa081c0fe81a104372d844b641a180f203d45b08633075a235485485190aa503f61ef827b034225d44b5897d11aa215c07c8985070625c41a989830ef6170c7d040f98c6218bc2ee823281eb01e40cf80f900f20eb4865874101ea260207cc079033e03f403c83ad20da086c89282330c721d0407a909911aa03e207ec079033e048403c83ad01fa181c10381fd075e41d44f986690aa64a3c89a43af80f2086a1d6c079033e01e433883a796c2260210dc6070c762d8421c9098842f158c0f7cb4b16820df45ac4143918a498207ec27b0342260207cc713212503d67bd8d93031637ea064c0372b2101f64a5887b219101e60908049019204ac33880f500f20c54187910100fa24e409c80fd027e4da420c88c5080e4ab414180f90c6218bc8848235004e1c4a07cd47f0c0e03e410183b7075e181436881ae81f3154c9f9875f0d6218141ad8fc90da20eb44b7897505a225aa03ec0c90ce201e403e862f221201bc389407d819219c403c9101061e0c5407a812b00920484a3f8607074e059407680ff26d2085c0f780f900fa2f9c981828324b608d423c91a10412539c0a181ed07b60eac91385e30b6d050e23c94e7040a050c8b683b70d6903e60248079074e03b410b81ef01fe03d4064867122020c3c09581210c0e18cc23c80f9003e4f7c8548b7916e6086c0f683ab0cda093e20283410a5e042c1a4903c84372de410283b70cda100c07440f98442086c8808a812a1223bc46c88f511ce23dc2e1915301f1085e0308085042e088403e802a83df0e9c07a81f903de01e407f936901da03243389101061e0c540e7812b01a251fc303824f27e64d3420c88c5080e0ce4358875f097a118c21a8633137d1ad62db8605923227ecb9a8a0a8b6f3f242db89cb133e170c4e2446391ae23d447388d3226235721d3c079061e0c5407a80c90ce20484279846300c20e9c2a944638242032433880f500f20c3c2798463049d13ce0ff9301040d118e187831502560124a3f8607074e008400f806b0206)) (q (ReplayFast.packedGroup 6 0x24c25a80612f0251fc358849b27e213ac23f852b01d2452c28680f481d3181c03e801900c25e0400d80d50e6a1cf4a3f86b1093612d421e9725004a4fc4275833d07b214ac03f803f21025d9c04240d5803601f4b92809301aa03a48f18b8d11fa13ba074c01b00fa5c94049843d154a024406a88f700324ddc1ef828511c623d43bd881110ae39246e091671ee1035600d843d154a01f4b928093003201848b2923d01aa20b40f591e281ab4f4c21e8aa507b6118a03ec019007e184c074807d06560c9c194839b0bb259dc9918c8118422f9428281cd0586244a03ec0e900320184bc0803f003610f4a3f860700fa035439e873b0e6a4e1c35883df004a009c91e83db152a18a43188239221e04e40c881a081ab01f4074801900c2181c06a83df0ce22ac411740d580fa00640309781007e006ca3f80d5182652fc2cd8225253a2ab49d840d5803200fc030801b00fa03a421e80d52e46440c91e83db152a044c3499147010a240c11083ac8227440c27e84f711520eb206ac07d01d200640309781007e006c21e947f0c0e12e425b929d2b96190c31d906d01aa1a4c26f95550109035600d801900fa0184bc084b7007e41b4074923d07b60cbc25183a90ffa1d443cb921b26ee0d0406a8e091ffe076481040d58a420d240898127054239b203ec0e90036035403e873b21ee04ec8c98302827700640309781003601f439e947f0e6a1ac406a8027004a00fc09d86290c6208e411a834f1e0a262a0d0c47f020504ee47880d481eb262c8a0407d81aa01f433888f080fb03542188091003610f430380f500fa190c0d08221037203a47e48093027506e6142893512960eb20d0c0d50032024421880f500fa009c01f806f046d03d607481f1003501f606a860701ea08b4316807d0e6e249a07ac0270032018407a8227075d03d691e803f24f24ea206ac0e900320184bc0801b087a51fc3039387086a12e425b95cb182618ec1d3826501aa233419180f481ab10f425c80612f0212dcae5864316e64a740d084b900c25e0425b95cb0fd22dcc06a81b9062a122a132c01b087a181c00c80612f0251fc9c38435097212dcae5864318264a7401f8797247a1c141ac801b0c0e2dcc3f48c1300324ddc132437da112026c0ba8f2286ef368c0b88d8e84cb1b6427284df090e07cc365837704ca05d40b88d9886ef049c86f8dde81ab12e40309781096e572c5b987e9007e4ddc8808705289e08dc190831f241e0354118c13b1f9107668b38e9282773a0479e8bb320790356865944f2202044c1e1813b024e1b2c27181f301aa449c6c7413b9bbe39a486d9008824f14ec6f78e7922ce3fa2089cdc71c9e416c7d940e980320184bc0803f003610f4a3f86070ce60a54a82808104e2474455e9357154a0df493194bf05de071c2cd8735270e53342ac892b0d620094013865501d22e0c9d4813b024d03a601f802704625a2c1a8819703b2243477f81751b81006600d861302265c9404983dd00320c74193832907361e345c8850505060b0c4118c82803303a400d81132e4a0f7400f9781004e0064012947f0c0e0ddc881835b08da166c609899307be4f4c1ed4463ae4a4f4c86484be86ef006c0899725003e5e04012947f0e7a0dda1eec01b02265c9400f9781004a10f4a3f82cf26ae2a943c6859b06ef1cd423641138036044c074837d15ae006ca3f860707ba19c4609952b06ed0f7600d811301d20f7c1bec43d0c0e19cc14a93572a562ac4a5f859b07ba09bc25843778b360df2181c8d711c6238442b892f1dfe06cc78142fd80ce03d20dcc1970c0a06e4132817502e205ac6c341f1ae46464c47b88e311ae215c77f913302ea0e0c1bc88d511be23840cb9101122203fc4a580d108c5044e00d843d03e2304c9ab80e902260c7419383da822703a40f885170036181c1bb843d26ae304ca3f81130e6a4e1c31882fd0126080655885688227006c0f88c1301d241b421e935721c2080434d869725960bf420c85b707b60cbc1d484a308124f9c36b8a21131e287c50e8a1114261db4089420183e2181c00d843d0c764d5c60980e921c2145c1bb947f253a0804b9193d10322007c88e841909fe27d4204832f26b5080694e910f223a5c8a074c1f10a2e006c1bb8201064e03a439e90f70a3103a6100831f003607c46098705087a4d5c4bc83270a2e0c0c34b92cb06e603a2181c01b06ee51fc94e85192e46252c605893511ba236447182d11f9108060f885170532006c21e93571826181c30985c306060c74194812b07362edc100869d050618ec64190df0bae139c56845d7a1924504b9145c383e2145c00d90c906ee146439e92cb01d3106407445b78d360c8c18884a327ce102228cc01b28fe4a74b9188e111c60de4478863111ed145e00d860706ee10f4a3f863f0c8604ac46d938686ef0cc41bb44b1a8fe0c741a6929d2e4600644f0437da53a23c4b9141f18b36167400d947f03e20cc4193929d23e65c8a0f8c59b0b3a15bc00d947f0c260ddc1be81f125390df620c801b11ca5c8a1bbc607066a59a4a95953b0ce60b0a0f8d0e703e10c2e1be830b06ee48ac7bb4493892639847b681a51e39124e55d8e3b034e389a045c0612f022314840808a87df04f400e870f21010f664a6875f0a610cf624d84bb0a5610d4294801f06790e9688089410465) (q (ReplayFast.packedGroup 6 0x369c25482b2870f381c5cd812482a757047fe81531fe63c7439684a902f213649748868844f025494382270786026c3e8881f298e0b52113c227296e413c7a685410e5a51f2113c095250e3eac7f980810e5a089a159c3e30c02521a035d12900d608b431d40dd859e0a8c159889b16b61bfc16782a301ba2cda1aec41524a90b460d7876b00320b443b3889b29c90d6e033853b08961d3442c88512b92229442585a3258a103c212850e85df180415187fb134d0b46846811305a206bc00c82ee86631dac6ec42ef888a14ec177853b088a45848738df485df0f0c8738ddb08ae214c42c87cb103e472ca3882d71a7a46dc76442d184ee07e214cd6511b5909de0d78081052a596420c8b2083f300647e341af84ee06bc3b58c81003906be13b81f9053206bc3a68ad30ed600641e182b311362cec5ad42b3966e0acc59941af8ed606ba14cc2770ed60064644801c84ef1dac309839b003908c616389da8433006473f4211a4fe42220fdcb6b05662d4a0fcc76b059e06be3c6801c8273030c5634125a09e3bc40718f4c8227006480740f580a2032e156955a803b439c0fd801d019600649bb8218803b032c01f81fb0032007489480f5022604fc09287350e7a06445af81390d62572c1088cbd194613ac4f5899309e504e657284788227007409280cb01ea00648948113224a597c14c4125803a032c07a801903f1044e00c801d2252032c23c80f5824a044c13c8917272203d2089d0ff0225049601f85910c6e0d7488b91010861045e56d81170efe1ddc5bb411795b62d6c3b98b56819707ec00c811704624f4410c8117046201240c8801d0e7a1cd40fd8019058e44a40d782770b220494b2f80cb15ca4eb43588211132623c44f684e1027213ca092c12508f109de9e894f2835f045c1188049003a1cf439a81fb04ee06bc0658ae5275a0d5c35841af803a00648948479272206ba13bc0490e7a1cd400c912904ee1e3c0658ae521c2572c3a08fc284ef1bf423c423183f608c400e8117003244a413b91252cbe447c14c4277803a0064894847906a606ba092c12504ee245a0d7c1af00390a661d284f113d908a66ad90ec819706445af80cb08fe04e408442278a82089cac8841d17a9089e01780372cc22e8469e421587024a2a0fdc295139107e689483f483ab042c2a98ada82a7150429d8ff2803b00742c8944b022e10f431d860b02a64da496f92cb292a0c941988ae5062e0dbc2454153803a512c0a98fc90b22045c21e863b085e565400c82c7053207e40ea846f2dbe38443d9900483f30494110871f0915054e00c801d0b22045c21e863b0e3210bc1c381d5147e29043b6876f147a1e7451741259362282416889da803b045c6618117087a006400e859d26d208a423e92cb0c7a18ec9d682950e322b945ba8fc918022f4c6488cd508922dea07cc43d085e12e425b95cb0c75007607c812500320acc08b906d03f200741138218803b1bfc21e8061007e48f41ed832f02a602140fa81fb003a13ec53687ea82a7089410a863b02a64f5c9284227883214920fcc6ff003210f431e966b0c8216249b2860b03aa0d04207806129e5075627b81f909fd049614a80f90c7a16241e583d103aa0064092841907960184971978107dd049620393df024a0eca07cc0f9044e006410cc3dd1f92086474091671bed08668028ddd2b822dea07cc0f900320ebc8808218844f045c21e82950c8218f42ce80190f6a57341ac8b750832089c177835b2545089e113871f163910c692c923c87eb154c1d243dda05639d46f58bf91fc90f6686691030e450ece205888105e10ebe8618941220200fc030823707c21bf4382840f0d36457a1d6c2a713b508a6a2793688433106400d4125843209bc5b28beb045204944fe43a790ae2d4a1d2ca2f147a1dcc520438b812a133a1adc5bb15fd0aae0de82aa861312d41844359a1860e921a7c54121390d26281870886831ba45b7433dacee591a193c4bb27e10c0e307835a85e719e489b40cd89760332161c5891db50a1601784d284cf0ecc2e24265924248c2117c6b70db507c6223969283df00649cd41d988220fd20e6c3f31211029e19a83310586029a0dccd9b033a56e2066c0cd093906be87b8b148343009c11b413b864a0cd414141278066577a08bc55305e5044e01f9101222e4f9c1af808481eb4f9c91e40e984ea4aeca2c40d59dc203c46c5407d80b602e4b268093007e0c8c19b8117265a085498b406b878607ba00dca1f13ce280200cc6130032006c38a85af13de1c443378607222254ac2c8947f00d61acc3aa823b0bd24e4436293e711f21ac2035c66f0c0e16bc88889ef2a5616449ca947f299a42443c18789193a0e2c13b823b093e27f200dc6130e2a006433786070b2218ec21e842d0b5e27bc888952b26a651fc00d86b30eaa1d6c11d85e927223b849f3840f09361be49818049035d006e00c866f0c0e164431d842d2b2a16bc4f7894b28964444a95947f00361d4c03e8a9d04ce01ac03f85e9129e45643ae848a80fb16bc03385b1081e253c11185e90df61bdc19c849f0d61006e2d791110eca1a9c34b92210b5e444403385b1081e559c4a783230446421a00cc613003600649bb807d2e4a024c06a839b0bb21a0c5518c210a0a44aa06ac01b00fa5c9400c80d50e7643dc39a873d004a) (ReplayFast.packedGroup 6 0x11fc4b244b1a5962e1c2c5929d008e10ec04881950d224e3c838441789c20d22134c26914550d2602f81d309ca377c2588349090a105a258c8f1139201341a492cb086e55dc258858b043a26c4278900b04ba13ba278d66900ce431cafb802b253a253c21a974d081d139623684308963089453f443183a60d262aa8349145d0c6625381830a720c6202fd45300bd0546612815082230144534405f9bbe10440e9811100be10dc27884e523961f2484187d1114a207c02b405fa3961f2420884f1096210c402f44b1a10612c49878e6a89e3472c3e888a508224d7c83b85a3201e019c9fc975c8223044469f44ef88c633d2272d19b06ba5cea258c5f511e6218223fcd231a7d105e0a48965186e34fa088d72f0221017e2318e7280bb017c02e91aa8223074c6ef8417022211fa02bcc7918fa39a402b900e88ff39a4231c44d05150d261a48f7287b711dc4c89372874711242ff41d39f82074c80483db08c60e8c82c8ffb0962357a1d1c3a308c740e4804847f2412118c023843b012243c4988906906da07b41c3840482e712a40b944e388fa12fe4cc8487a46e266a1edd00908fe0f6c81c94b500fa118a1edc4bf20120f6c70284871ff50f6e25f900908fe074c81b83db115a31cc271807da35e01f44e444e3893a398225fc4bf09c3436421d92ed044a587a25fd009097e40e226fcf6b2a690e36005838c897f540c73c8449051637ba23fc47f207112c60508033120a3a3a23fc47f074740241d1846288ff402423f84b11f0212fc26f869f1a920974664881d22aa01d4094812f17123b6226fc45910b2207c6648d4889a7018487a811f099f41bcba944bf8876024401693f72c3e540c369856f097e1a7c4d98e7908fa326c64f8b13247240ea25fd503187239e2258c1d3206d121e050803721f63a3a23fd03908fe40240e983db206e22b47f443db8bde0f6a23fd00908fe074c243449fa3da472a243cdef090e39e424ec4490515121ea6c829d1a92467481b447fa01208fc236c04100c2104c99b94192305074e7e0903903a64024231c5ef1cf10ef6000828883a70e8ca2981d286bb10442d7952711d1054602384112bee205c84595810b0605441a041d3a07240241ae81d31bde352401783bc83a70e8c80481d307de104473c8def07ba40ec218c5af11d2231420386af09f22a721f7c41120ee5604b3483ee87eb0b4cb3d8c4c87df1abc2cb917308c2128c191832f036e02fea1680be86bb40e4804835d07de39e21eec2f904ae0f721f7d4e1082a09e481d8def07bb0a9c3e9856f0bd6168c62688a1114e1f2c3ef921c86bb53841ae43db9bae02846be41d383a60f160e38947132d0c6e1538c4c83a702847f4945320120c6c1d181af1bde074c01b83bda1f639e20e9cf6d1cc2074c69c43a381423fa218dc12d201208fe2aa863480af17d4153844f0fa60be485090d5286a57fc326823f2956015c1d1831a8767578cbb743afa3a6274ca1d807d03910e9e409881f0bf60b7c1509297231d0e9601b8e1f01310e1e389830b8e8a0f2496442df8bf643f415096e5233d0b4616785c1052a4b2c21c859d1de64eaa159c1d92e8a29220a9c4392c3e0734bb240c9aefe4d72035c15300d603f400c80c9203e3ddc6f18fb7078e069e15187fb23f103260a980fd0ed603242a3838682a7069c0a9843d110d069e03581a7201107ee01982fa834f01ac07e80191f02151c1e281a703f60acc0c0816b1b4d0ace6f78037011d07ee7038f4d006e56143e787ff2cf2068c0d28e91178602f20d3c3c50a8e375c7fe82df011e2b04017885b1a72200404084932cf1054e07e876b01bb0c2c2ab8a2e819303f47c0806b81fa1dac0a983a701920e9406e83df0ed6215c21e853f003207ec159874d089601ac7858ae102d6069c59e8c1710e90ace7de870b1e5d07ee21e876b00321ed49a781fb0e9a2d6a0fdc53f1f7a3cbc7699199284901ae3b58b5b0e3a1c6403540dd81fa054c1d383a502261d3429f876b00320f7c42b80dd1b42069c0fd82d116b503760a980fd074e0e9415981131dfa1dac42b844b0e9a14fc00c8037013a1f244258b3d01ba3c2a1d2c0c9087a221c1d3815301fa0324159829500320ebc3a6843d0a7e1dac7a5801907490ebe1e2853f1bd20604a7b87cf0ffe59e40d38f2e85671dac07e855902a60e9c3b5853f00323f8c3a683c503f503261d3853f01fa1dac2ab82b3172e0ebc1d38153200e03241f181850e5a0ef2064c53f003240646f484a7030a1cb406443af874e054c1e280fd0ed6155c29f80191fc61d340fd43a781fa054c7b943a58f6a2ca21c3c55905650c0638c87610e3610d20a9c0fd0ed615640a942d18a3e2bb2159c3df074d09de033874d088a14ec428835b2b92212c14e85a3017a145420741af882a0c020a9c53b145d03f616880fd1fba09dc1598f290032407c7db803702ea02748d687d081fb054c168801901fa06bc1e183870a22530a1c3ce071e9a2e6c0c98cc11de106be168815301fa06bc6e58f111736064c6608ec2835f0b440a980fd265637ba07ec2d1035e006407e8037296e3d34a63865c81fb3c741b280fd13f1089e2238b7a82a70b440a98fdd1e52089c159d0e71bc5089e80980191586407a0a9c019035e0b44113815321ce37e20a9c019035e0b4411381530a8200641c390e7088e)))) (q (q (ReplayFast.packedGroup 6 0xaa472845d7ad9a3e9a2e2c1d300be05847d9921b035e3efc7d384a7088a3f0c2b985fb0de116de68e8d728a2f17fc7e144938a7a3d72160c4452c2d08061608fc282c3017c7e481d30926145c7d98161040216da2e1cf5d1a6604bc75f420188da370c1008f5882c305847d985b79b8e11142cdd7091a65058628b81611f4d1036373840c8a2f3eccb0e8fbe896f111428b449380be074c249822c82e300e40b880c32a921fbc8a444938262371a116c05f1f65058e3978cce80bf017c0b1822d1fd90ede0978ec6845b08b42cd805f02c612dc0e984931ed214f49be885b100216dc9be885b1002216440f853d2b56097460496a324de0a7415183b71e4116deb518d12871b0e3442943b780ce16bc05e840f0cd60edcb5d422d845a48242cfc1931a85166e25b822d2412486c016843f075e12dc11692092436074c0b1805f0a3e164661c8e5c8b133da4a858f188a7f0a2c72e40a7807e029c045d6c70115147e29e8f688927071c2498996896f017c0b18fd8878b561c3e491fe82c70f1460883c50a7e147c11681d302c612dc86e8abb0b12143ca4245899a5e347cb098d0c896f14fc0b1851f078a074c25b8d2f19d6155e29e844522c112de028948b1f09058e1e29047045a16240e9851f078a14fc2a881930aae209422281630066049c0fd928b04ae15bc23794a329ba301c27d84b9096e0d5cab586b08b13074c28f83c5026237ca2abc4450aae34ec0b1c2a102c6347a2abd5f51ac914fe1e280a11cfa074c116851f078a14fc287844508ae21448418f85035645ea29fc445243613a6a9c8df2878b147c050822d03a6155c274853f078a111405083e30b1232fc2568e368b1311141f185510ad200cc22a928b10a611bc2c1cbfb29b915a60508cf689d313a428f8557045a074c22280a107c615a49be885910a2207c2c194e10bf6593c2bc8e348b074df44298931282239ea2b4d21b1c7913a60e9822d0142155c90d84e88ac750446bf45578a7e147c0e980a1026235e229fc5ef0a3d14960d189228a432e946f8427984f2243a28fc0a11cd243e40e9405d8aa227ac02e92788a33486c6ef44fd9bbe22b4805422d80be08b47f6822d09fa40c2286c001214113f60e984fd014208b473e844508aa21448e68f3889fb4034116c05f0a1a3f9c0e984a709fa1114116450d8a1a028427e85ef1ced145ea8e948a8a1b13f4b6681d289fb017c7ec9007014239a40e983e3089a129c2fd82a12636002c53444cfaa0221b49b9422dab8a08b4429405f89fa138402f41d780c203bc07b84ce80bf143409684fd0a1a075c02f81d321e2143c22c90dd10aa455428b8d4c896312142584517a07e2bbc949450d89fa514c0eb805f23ce017c0eb81d309fa411c27684ef08b2214484184450a1a35945ee8e948a1b13bc612850c8a2b43cca308b868a1b353476e8d111cf913f627e850d03ae11b40b090468a23019ca8681bb24a24c0a287c53d1f0914360eb8df300be075c0e984452e123532282c5350a7a3e3a27ec05f03ae074c6f990310a6a1114278c45710a61f2cabd44ed8a6a40c20ebc1d709c248221c1c19307e6115444a838289d32aec0e3899687072e1c95984fa83af075c1e2920921e248240eb805f03a60e0c222845710a624c48fa8c391cee0e16aa8826d171d0e0e29a83492cae39da0ebd20909e213f402395f72cd210ec09b81d300be11140eb8383088a115c42c881f10b62004ad0856f25be214c49880472bee59a451784e9078249bc2bc829d017a068c0f2817d1dbd0e0e22b8859114a214c49880472bee59a421d8137145e13a4ad090fd0ade2e1c27690f307063e0c2df825d2cfe34c21c1d1c9070a0e0c53b8221152513a6965843b012213a45c3856f0b16186494e93ec83af011c222853d08622b8c12e845510a621548aa807502522e24758803100e6002c0068bcb03ae3e1a27ec05f047e13c690481d32622571c878843b026e28bc2779732840323049be41618aa20104209843707ee11f448d858b25965064bac950300c20a6c53a891f264608049b28161129e41ac26744e58a7a36d2218c53d1a51105e27c94fa84cb5bf43928264880b1114b8443498a6a351a116c8f3287d0446230951480bf017c80640d9a426268a02fc349241243c420b8d3f0692482420b805f03a6036480d90270e861cbc12e8b0b165e25e411090e116b243242b140d9984a13bc218850d01b240540888e6e81b30974287840507e64c4486c81f7045a089406c8a4e880b10ec0268907061613f44838373080910c680584ef0a0a14342cf858b04ba13bc21d809109e21a9c27e86a9040210c42728af489e3097421d804d061613f490f87ab129620c42ef84f08a1f299c80345058876013440b8b87120e0c2c12e850509fa143676781111c2d141690f87ab129620c48b484f089fb0eec018825d05ae20748aa920089df02440268c2500ce4c4486c94d920d25934ae381ed036e13bc10e802b129e033c20786a7164a487a278caf715f60dd457e44ef887602444839257243e19843b44201814e080435844e5844a26c2100d2370ea61c4c10087a6886325e44054109929e480c08444178826018420b95bf2c3e10b4204894f21ea5d4c1118b20882f104c030840900c2253c976906f044a247a06ccb0101b22bda1a4cf730692105c21890dd0292) (q (ReplayFast.packedGroup 6 0xe0c0bb813304ca37549da8ded096a563c6bc844900c25e046c78bbb2d9e37c420a87ed081612842d98281210200fc4874265870603e40bb826506fa4ed472e437d88924ed429f4265a76a22b484487d122ee0df425a958f093a01842a793b517d239ec20a87ed29c2102c2508e7f0b6609921bec605082a538473b83dd20650be624e8e7a82ef04cc0bb421792624a0a0bbc4c1033e2d84544413381f204cc0bb82d91f7e04cc7e2813301f205dc7e48363027e371c3978c4f01361f448bb96fd00c25e042cc8fc682ef04cc7e280f902660e0c6e393b51c9e3e9c09f803d074609e47e1400382ee32e4001918a826703e41c18133042e0b6481a90470c0e37da10bc1331bee04cc1c180f9276a0df43e588532a6a3a02099c0f902660b6409f93b5042e0be44128f431bfa331c743975302ea177412b90bd20ad0be610b838301f204cc16c813f276a0be45e08bbf1af646e4ba985dd0b46095c6ff82a707e90be610b80f902660b6409f975304ae0184bc093b51cee325417c85dd2065085e09980f9072e209416c854f027e018420991b92ea61024bc08249094217748d585cd2c3e10a4ac7828116ca489410b4397870604cc07c86290e5e0184bc093b5177635e45dc85dd072e37d2314c607070504ce31480f90a9e140c09f80d1039e01b44b28133145d18a607c83830c5218ae6f993b5071e3fb2314c0f9027e00f41c193b50e5e181c6ea8d79089209e42904607831a46c420f8a048c0b22b481745d59be60e3e8b38e7c87073ecc1c790e7070504c60988fe287070e3c1c184e11fca175476a921b2036038c79845d5a436406c814818f1e621d0c397817913090e0e1c784e101f20e3c90d900703fe4ed41c144d18eb20f3c2ea87a8870713442fc85ff1fc2396c78b872f0952136c4378813070517fe76680e31e4907fe2a7803b21d604fc0c78977085246d410381ff2b1e0f54bb39316871f3ecc1c78dde842f1e9c3d5894b1062085a2c1c32d26c90e3e07c838f276a39a400c85828bf33b3423b8fd88bc70efc7f1438f871e3eca2efc4371ece55da2eec54f08261664462813f21020c2443b438f871e377a2e2c04108265d0c48d4599a9c21d54030854f08265d4c20488c529b612848d5438fa02203e49da8e69071e160e1df900e871f403407c93b51cd20e3c1d387d1013647fc86f856128323c5a1c7d4e101f21d542a790890fa2207c8bb83e520160e3c85987250be6491229cc09b074b0e9c3e8438fa0163f642b983a487072aac8fd4377a3c6532c0f684f525e103e602f90e701f10d16b228edf1d4a18041518ba2848b403c1229006826304c478b42459d9a3c94098c0c32c0503e602f801902a603e2082c43908264fdcb0f85990222123a07cc0f90262017c00c8245020a37546f7861307360ddc6fa83e31b1e0d140b281391b450dde309839b03220d165de89ad1bed04160988dd5026237bc098805f048a00641f18e6281f304c46e381311baa0914098805f003203e40828def07c637dc6fa83831b1e368c0618377158d04166f78df71bda0414ae281e5aa2e363a07cc131048a017c00c93e90c260e6c0f2838f087a154439d8921068a381c6be828900024a2c07c88fe8a271cec2a881912be25aa4a4d43459af237d46d182a7068a530a1c7c1311bde017c0988245003235e46f68df5054e271c6d142459bbe04c691f805f048a04c41c78fc90aa23e9c00c8513088a14021c7c24500be04c400c838f1cba13be1df8fee871f017c277838e8a271404286c449255d0e3e73c903d08920e3a277c05f088a184c1cd801d071f1544280413182623f0409882451f4e00dc2228fbf0a6a0e3c525413180be00640988e79077e40ea098c24500be04c400c8e5d1fce3fbc15389c71e3104c6098824489270efc73b43838aa21cec490805b012600f409f927b032227ac8d393b1293607fc1e783d508ce17344fe4245a47e0e0a082c05b012600f409f927b234e59a4a6c90692c9a09140db8aeb2356202cae3810502122c1c5b2840e87070e0c02f43bf854e113c30087fb12921f5c28643839cd200648078bf91fb107965e8801c83a75444a6140b78a6a129ca7e80032631017e05b805f1f8906a610e8b8682c33afca128f0c816f02dc0e9805f02c20e0c0d481e51f66540c7ae90dd26fa214c3f88d0507433afc9f58f0c845b052452f41e58706017c0e9822d1eba3efc2229481038f59d442940b782c206a41c1805f03a602dc7278f5d0356138486e81c70292170c4a940b780be393c1c1855503a6017c05b8f5d024206ac0e38994816f0e0c02f81d31896311c7ad8fb5016e39320d4c05f1f4e074c02f83831f663d7424980a11c9e06ac0d494851a6506a61f18493096e06a4a708f0d1f8e12b4a2b41a9888a3c4c9be84ad228902de2268539094e569405b88690bea5d7a05bc1ab094e56940c2886910e2420c425975f10024f640d480b70a2617e40f280590e9e0e841df438382c2017c7e481d31f66160c277838321e205421c1c5c51f7e154422285d725be0e0c8c345d79c9e3afc5ce8f0c89df074c02f84ee89ab5714429893109aa11bc9588b8689df58747d9415182a213ba2e2c4e11a65160e0e9805f1f9205842e28fa71f66175c6998fb30142111422a8445006654cc1f18853107a567423785dd0aa2160a2eecc5918aa) (ReplayFast.packedGroup 6 0x21c01e8176810f538401e808702ef124c8194087807a006481788ad206100f601e8057010e05dc00c879f152e363a0bbc087007a015c6bc8449152e17bc6ca408780ae00f48b393811c3100f601e801900ae021c6bc879f028b11545d38df4810f015c01e80190e9100f6043813f007a09e2098cccf1bdd021e02b8087206218142f78d7a810f01f4342805700da1754397808703fe3bea043c18d0e5e021c0ff8d78810f00dc8e28a0480af015c043821100b600ec03e812b02ee57f40a2824518da3f6c76293b3026105de02b80870422091416f801902ed0b7e636807d067a1a12122c057010e084405080190489084603e8b9b0422506c3428c6d0679021e02b808700321104933824482ef3f6c0988ec4810f021c7ec40f98f2657aa043c1af010e17fc803407f80fe253c981408780ae01f434280a70076024409590eb031e10ac05186e51946018486b83c924f20dcc0748221079e07cc0438179202e39ac4639014810f3cb471488c71e55015e02b80f91fb6374c04393b51fba05dc00c82ef1fc505de03e876b014e084476281771fc1021e07c8dd31cb6021c07c8e5b1ba63f6c02b8fe10e520b7a0bbc5f902ed03e603e80570ed6029c07c82110ed64ed42a9810b091a29cc511421180b600f409f95fc81f3377c07c805701fa422485d91da81fb006456982a11ce503e603e80570ed6029ca708686814f1a2c00c868880af015c7ec40878032178a02bc07d010e015c07c80a080af377c03e8087014e015c07cc67b2021015e84487c921061f44452881f00ae4032053c6752021021e0438ddf014e29cc3d940a781420064b2a928129b1021e6ef8087201e2fe47344087803213f4806407d80fa4ddc053807d0032021c07e93b501f2486c7d381139b8e3f1c5fc8e4e81f301f487380a71b8e029c7d3808700fa006407e93b5014e03e47df8e4f1f8e1124300973f1e1903e67d980a7814e4ddc03e40a780fa006404380fd276a044c90d82c7014e3fbc72e83bf1ba9029e0538e7f01f235e2053c3ad014e37d2089c087022601f407e93b500320844220926706363974246831b1cfe39dc163834508ee0a8c59a431b858e303a108c087022601f407e93b500320844163831b075a35e218dc11300fa006404380fd01f208469da8e7f1bea459c7f7411380c201f404380fd2f024ed400c876b0226084421e854d096a0b1c56983c3124a2ccc63884350c122b3424d803f2646428cae5819103ea32f408f906701090846043811300fa03f49da80190422110493382c715a612345398b34842301f404380fd276a044c6ef83bf1cd1044e089807c834f00d40c3960c81f30f0c0d340a787860a84108407d81f23f1407c882500fa021c270950308260c6c1a694191be639f422480a722ba51c476e40a780c214ec81c840909420efc82293d3014d0d3603e84e101f2540c73e8df30636112404380f906360d342789030869b1504818431ba01a03e603e80f9086e4bb4b0f822513910be673b849d1bd903e607c808685032e048f5842524961142118c449088a35f203ec08700fa486c3b5874315d228fa044ca71046101f603e8fc500fa3e9c03e8dc7283602241408e4e85d315cc0ed428187462fe4100407d80fa3fb403e80891be6506c1c7407d85023754140807d093a0222140c281283635e42f78088850306bc04488ad28360be203ecc6f00fa39720ffc4490a4105de0c4872925f61b843e7842506cd02267d9900d0112486c0bb848d14e628920bbc0890076063c051813f21d6021c90d876b0e860f0c3958add16b2328c86b837316a20dec5a28315069a27d4b3282e909e503e63b587430965022680680891fb2506c73440899bbe021c39582de810f02242708089010e439c90d90350e86411c3978a3e810f022487380f90a9e022401d8177296a018420a927308165e04043417782ee022490d80f903fe4ed472e82611d0e3a14b558e1a84c338ac0718e18810f1344043417782ee022490d80f903fe5d3c2468a2482ef03e4044921b03fe0e0c2468a250bde3232099c83d2a623afa044c0f9011204cc6fb8019276a3a047e483bf209104ce044801902a604cc1c1808901f24ed46e38177096a4cec9d88e4b02ca3e320bbce4f2a6a214c3e58fa71f7e53e47864133811200640a980f90706022400c93b5026605dc6ea879f1bea530c429883d04c254c494583bd1ad90986237887f27e905de9da8dd50f3e37d4a618853107a144c1f18da3185237b2099c0f901120e0c00c93b502ee04cca9a8fef054e4cfa0bbd3b50e9104ce1138e7e811302247e2808902660e0c07c8dc71f924ed47278c4f00c25e040bb85dd04c105de9da8e4f02ee098634a8fc682ef4ed43238e4f1d7e3e9c1308200811304cc1c180f902ee0c6c4128df3208e104c0308409094246e42d183092f024ed42ee958f2c120994af180891c420a0474d408980824114153892500565b1c0448bde86370e0c0bb80f906fa37dc1cb831b0b8a37b218dd3b51af20e5c8dc85a31bea0c6c63188a0872f0184bc08bbb0bb90df61c180f9276a127474080f9070604cc0bb849d276a0df48dc85a31c320a0473f437d80c25e049da8be90bb90a062238035117909962d9828121025d4a0bbc38301f218ac099838301f24ed40bb8df704ca3b2c4968e6684cb459c740417781f2))) (q (ReplayFast.packedGroup 6 0x504033966321920f4419194d9251e09bc187836110ba122c3628743244a1d1437d88810d4e2c62098d62302610e9624093f2826304c41d1c6eb1af10e3e428908301e90bbe8ad94c283fb018c17783a507460e3c0fe8f86874b5794177438fabca0e3c1d1d6231be90e3e017928f29b20a741c7865d1e990e3e01784c1088a14d4b338a4a8707111429a962e85df018cb1182ef071e14246fa437d87060df21c7c509071d0df6208840706f90e5e6f7956f1b450e3e00c9623175a37ca1c1c677082223a42d784070942126c27c866522221d6c13585930bd50bbe031962305de0dec6bc437d8cee1044780841686f75c2420f91b086e300646f9426584ca2fda1b3d3690b3a5daa1a6c0191e710d1600c8f8485df39fc13fc0191cf904ce2a18c4322f9018e031813304fe111c177433d852e1104a1180a90086066a18dd2e90c290c26253975e85df268c78c426586ca5db2031c06304ca3fba031c78d0266018c5d68e5c857710ac13986770b5e596c8c892bd2a561acc5c142698892268a132c0191fd9018e149826504d2018c7f7426985260114af294d928f205541f090c50469099687390032bca57045d442018cee16bc8ef866a83ff0a7462841339baa34dc0fe820103fe063409992e083ff08040ff42118e5e4712100d705005e08048e587d122ee0064a1e90028403019c8638bc31e4104c60c6813083ff063497087cb10a61f2484187d122ee51540ff8019052a39947b79005140630ec1eb867f1a4d07fea1e8fec83fb46fca5341338f92420c9b08e5c826357e497040dd80323fba06bc0a701b9021602d86c704d20212059c89d104249ba045c76b0cea017a03ec07d2a06003a03ec08b042201f2045c00f27765384098407d801e01f404593770d09022e03e80a7001e1384059812b0032035c0fe808b1b8e04cc7288f0f078a3f2a099c36301361f443e5917710a65714a1e8fd281af0064007841309c202cc0208fb51f763714397818d03fe3af401a9471234a1f443e7842522ee42b430f971909b502ce00782010422035c099800f09c201f4095801929c2029c0fe808b1af239dc059825725d9035e00780d704034ddc098c00f0826010403e812b0d0a1a1c1009753027a46e437385c704ca587c1fd84290fda563c87a40d78266003c03e812b0032538405384e103fa022c06b8df31bda1cbc5b0813081af11242098041057640e406b84ed12750aee22480e91f2504ce0078211026639ac9bb800f09c235dc20980411ce203a60c6809b0fa21f3c8bb90ad01d108460078413086e246c9fb81cd001e10dc9fb847d090626cc030804100fa04aca7080a723725e042a886530b6a196491c86b1004a009c399872307b21c0c3d24133801e4ddc09942018ba246e2099c00f09c207fc80681331bbd022e209806108121284184958f011504ce099853883ff003c0fec41311f504ce0b29311057503a60c695512e323642059c6072af61f443e5881f10a65714af78e8e814700fcb638084801f48fc0d7800e807b43ec727400f801e3e9c01e90e7001e03a46e3403d80fa1a1401e80e9014e003c051921b1ae637346e7844908aa54cc4288001210602cc0d18d9d23c624da051c00f00fa1a1432382011f8a01f400780e9007a371c053812b0146394462d844900c25b3c0ff8ec0814715cc01e807d001e03a46e380a702560f6c03097810266028c70a4133889207fc22a974f0266214a074c0e9001e3e9a074c0e9001e00dc0fe821105bf0064122d0fb282a08862238e58842300dc87d88ad045507f6074800f006e43ec72a40e9801e3ee47268bf921123ef43e8801922ee50447dd403d9f66003e91f80e9001e00f490d8dd481d303a400781fd14e230f47138175195e4c1a0fec0e9001e00647f68145828a39720f9c81320fe11c20a2c4490a7d03a601e921b001e374c72d85e3001e396c00780191fda00f490d8dd3074e1f448ff8f16801f48fc0d7803d00fa029c2a880e9001e0f8c90d81f30f3e1a1421e873b028a360c6b786012312203c40990e3105612949d884f7032211bca988d6c828b486c0a241f380fa486c095806d003207cc5e68d7f282217ec449913f216e001423a83651add07ce90d84490bde13a2074c00f0a3200f2007d23f035e003c074803d00fa029c342803726763294a0a815d888a40ea09fc4450a1903f61518e96801f53840748037007a006404c87d1102604fc03e80a7282a03f4b70841f001e0a3c1b28e32827f459c07440fd806e0264a0a87c9083a111483f96e11d1e478c71981a302ea0572045c0612f0200fc04540e9806e03a407e8e7315a6197471440fd81d206bc03e868501fa00dc5fc865d1e5d03a600c94e101d239c44568e6e81d3006480683a52111015e96295db0fb100f691f803d21ce015c72e81af00ae39dc030807d2f0200f402b80a71cfa05dc051c03b012204ac09f818f24f203e405180e9194608841e790d703fa0dc4715817903e5015e1088fed0bde015a108c1af00fa04ac02b803d00c2029cbc081ff089211544298851101a420c2f78c8d26aa4a2a0ffc4490076024409f818f24f2028c0748ca3079e11bc29281fc82ef38649b990e5287900f691f803c810f1124ae284a7134a214201ec03d1baa00f472e8087007a13ba043c03d1cba00f400c8057093a3fb201ec03d1bda) (q (ReplayFast.packedGroup 6 0x53a1b1c467292d0c2621b953d0e2613da175cdf5251e099213dc6110d4e5c2a132c0b11b69098e208935f0b5a024cb3481d929be560494792c7064610843084253a0665c146f642138dd640ca0eac1d503e214240ea40218936008419342118a9a013421b829526d2167445882d1292a4d0c175826304de080c448820683e35c1473f41d59af21bac6fa41518dd2103208ac4e51bdd040e287903880f31414826406380c601e469940a5883e01ee0b684a904c901e603c80631f4d01e6031838f014a040c03c801900f503fe1d280f1aa7a4bd4244848725fd03b607f80ed022a03c428a40ff95024fbc87980ff170d040e03c80190205033e207865b145d029603c90770032019cb34809309821e34067843b008e309494794e729b241a486c80a5064607b40d4840f0cbe196c331843502a2017c92b90c303a906a6023894f094600ac23081a8819f4a3c06741038206214c6e3802f08aa08447e241038f960d8c1fa40cf819e214c3e591cb1b8d03be6e882771b9501e603c841123b201e408183f1042610449af85a32b021304a6c9069053a048c0f880cf04a609ec07741f1a0d20fc4ac0851d11da3d747868fc703e23f12129c375019e0594077421388225604b808a490292170c2309069146a2582081c07900ce52741f740ef90a621643e588a525c237446268dce819f57147e0407980f2040c067807b87e2116442991f512620c247e240798206033c03c807b098232da03dc78d278a024c21d8c712cd201ec97f804700ce03bc01582132a1905860c281791dfd040e067807907e2019c260906904a60e940b08685145e28d40814253833209ec0a485c312a1058683480672cd2024c260878d075a119c081c1bb081d01e626080cf0242024c2aa83fb0876040c342805f0ed60c040b0906d11a201e20b0c05f0ed60f7c0ea41038982033c1fd81210f1a040c7e395b310a61fc47ae81611f81040e21d80672cd2024c0818425285a4e7420b97732ef5040e0338093017a040c0e4832d04a6105e251848126d10fee06784c10aaa04841b196ee85df50b4033966901260b14190825107f5062e342805f0ed6035a067c78d019e011c9478416819f033c6e38fc7005e201a067c0cf1b9e3f5c1778f14819f062c03380cf012610e463891192cd213043c6804b074a01ec24b92ff0916124e06a95b0891725e492140cf8982122ca6c942d019d122e3c6804b082d1096305860925fe4da220bc0672cd2024ca6c90692c9a06dca8681bb06420fee207894f1065062e1fd818b07ea102e3e5940b1f8d0fee6c496452e110fd69708dc6871f018c1c78e4f00322eb47e243f18a863d721c7c0631c9e018c10d8fc7071e11521edc5af09f219d4332875500bd0f3e14e96f286630cc402f42219f8e1bac727421b889208820feccdb134633aa098c3cf1ad10306841813080c7018cb118063018207f4af2806301821e3410d81fc862333ac0588cdc8437086c6a78ce31a52111c68b92e914f50046223966100210b6e0588d2884374b1c83481a3251e019c04984c1043633b46b08d21088a268c96b8d691a1e04060a0810084374a3cb3084c1088e086c5b082db00220e0c39784d910de45dca1e42db8982536419180cf819e0b6c251421b888e0c8c947966100ce024c2608141020200441c1821b0c460c4445091f517090406025858f020100462608ceb1a3e0e2c300836500225cf2080c321064610e410d810083fb07f41ed43dd93463bfa1edcd4f00320f142248cf687b300646a643cf934634820abc1571a2d000e2248d5f0006347a1e4c45710a647d4498830989320c221e2cd4d077b268c68b41fdac4607f2184cef91dfd04c60d5813106110e9e2a18d288043008420743838a6a35221bcc45710a20cce84182ad2c225032001c1b3000507f667184c10716111c50241318c9254da060c0632c46018c0fe81310f1a0302129c253081d033e03380932b02103c208888107c25d343559773086a033c1f8802a8623188c45288592b8a37ba16dc46126d1086e025894f094600ac240830f14b5030606080b120d2068c16d80670126191c260928f258e598c1e890c906224a1c1d3821a8623571442c8851114a212c311849507050b6e8328db484a716e49eb97732739030618880c120d2530c0d184c104f6111c300885310a2216c3e592e710024b8477f8d850a86423a081c3330246040620785b927ae1e1a060c31100ce59a404984c1009606746cd80c10822163c9af95810b660b6c250849b20d20db40e184670a3a149ca00826b020200ac081859701a9040e1fb83fb085617242e385930e464ca43a141018a4e119c25085ad0096163c2088029020604dc2cb830f25fe10ac080872327861d0c340825285b71a7c2aa8aae818313041888d9b033a012c03380930c8e0de483481a306da0ef401580c105b60f146de8cb91dfd0f1622394a9290259bc6d542db8126019c025802b0982366c0ce966900f603c4a6c81b905b625b21dec36d00ce59a404984c107c2103c233851d075a25ec4b9854316d9040e08190792ec622421d6c43918e201ec5b892fe86f313046cd819d0d3e3ec21bac04b0d221204251431180ce598c86492c707a2024c26083ad16c2086e0cf897512e60c8c10d837506f225c44c2831115020a548ab8744875b191c96384c1074f) (ReplayFast.packedGroup 6 0xf8c6bc8da308925af2110c601095205e41b282912625018e110806300961e3418083f107ea0fec13783f6880b0f940ec43fb8066130a137c26f17e659641fbc033214e1f443e4881320fe3e1c4a18f3b29520d9423843f587ea0fc2137c3e504dd0fd6822844729523e1494783f510a61f2cb9c8f3887eb571481c43f1a96e40ca1ebd4c3075b214c3e5818129ed0c066f683011bea111c6da948110a24ba46d1430184421e3402580631be60f94b2c826e8443088418083a18a1239fa180cdf50443111c025803307c60e8ca61885325161f2ca7b822109924e82110c6eb1ced05f60d1812914ad018e025806302fa1e2c6fa417d8f160f8c2fa80b1298621440be8bab1b4505f66db928f1bf2503c6d2406380961e2c6fa804b0f161e7c01995330bea530c42c88a5018e00cc6bc8bb90551012e02580631a6501de21f8091299618340c993330a9a4594562898900cb126c5c6406380963e9c0258065044201dc03180191f8a1e34b348047239e05f42588f5d07423f020bed2cb008e59a403391cf003210ec049878d18062a1c93b90ef0936170c0a4840f171a194c7e4873f0e56298203bc22100ca012c03190e7008e473c21d8093026e045c03b8fc4822f1a1402f876b135e0c042ac83df022d01de873843b026e1a140239669239e300c87785f30b8605247e3878d2986214c42a893100ee45547ae82db0a9652e42378ebf02fa509a16dc3df10ae2972168c04701264a3c28842218442012c032806300323f14b3480931b8e4b2c017878d239650543e8841f22ee18642b782d1085e12e494e85b5117d0476b348067086e024ca6594d924ee197c47c40bfacd2019c965804d01264f449b48ef3292a4e94a6f95b1029e0c8c197811d017d088602582db2e0a3f1a032c04b00ca018c1108e4e84ab05244ad42218442095486e85d71f8109563c6809121de314c75f924700624ccc2e1825480cb012c0318065075a35cc1eb84051ca50f5e6b9878d0032395c5f084b52e120b4414d88da875b371c224859a803f10dc8cd88e90822005c00f86e907ee491c1ae40658096393c025806485b7012c6e340658dd63f1a031c04b00c63efa025c065009634da159c15508320accac0426fa51e07620abc74708110196b11804b00ca57946718cf700323534224815684c7204c83f8a9a80cb1e34031804b1a8e0eb4032826f19ed01966a6806519ee0b6c6a7406584c633dc947806484c7098c67b43ad80960eb2047cd29011e35421d6cd4f19c60e5e1568c3c871f10c46a4437d8a6647ba188ccd7062233b20abd53502ae214a1a4c3491aa50c5e02884491d8e0c5c7b440b5a78202d21bac01920610d8e5b9871f086906862248f3700a2068218bc17d03410c2654280fe85d705ac0d0c1a529062a7c3eb404b8096018cb1197211fcd012e02595e503410b46017809923aa1f2c39288532baa20fa0d0c2d11cba14240d042d180c6012c0d080190f1a0bac16885091cfa00bc71e8bed0bf602648cf97090f961c9422288531cf211648fe84b50a663a0441f867911e10bae00c82eb0a1239f2175c78d05a20bac28497090607111473c42eb886e00bc25a854d27a646cc96585fb0132467c3e8872522ee20fc27b8619219210cc23e856f06065b0445f42d1805e43ec73b41a180c6012c6ea95e50f1a37b40d082d11af201446f7948b1b690b461688d790892115442a91551b6a44ec6c742d19af20e948c38437096a1124a928455053a214484192d50346470c96580f1246e1d6ca87853083431e346f681a1046211544289083072e35e20d0c3710342191c2248eb283431154429893103421fd46fb41a1a596013425a854d23660df433c879b07ae2e343aa87332db6126ca6d92f51062068493b404b80963754b828fee856710f404984b5093610d4304974d017a147413d90a31ebe065a0ecc41903b1094e03380930b02126c417958083b34b1c9af958106460c849cc41d58aa207061eb868100ce4a3c96396630df64d9a00ec01d0e76512a025c1d500c61e3412981c103b20acc168804b04df59a4137404b80ca0b84081845310a61f2c97081651d72019c025848525be1a44175840f218a02f2175c04b090a1a4435d8363081d0b86223926485a31e34b348df304df4b2c9e882d1052a1674137831705c109be026826f11610ace0ec82eb056641141ba928f088e0c24b158edc8613024c25a9669074a121489e830925c214cc8ae4375805e4a3c6528fa285d70acc6f9427b896a09ea159c437012612d4a6f9669292a182425a966900ce024ca6c90692e9a103c13dc49b0a3a4e9439e84f683b359a4049841103b20acc9af958129be16b413d80932cd20764a6f841126be16b42d995810566098c96d8437094218443898df304ca41140178f851dba411c0bd808e84cb1a042a583d315950706129878d0c2604b4132802f03820194b8282eb0d4640ea175c4051f310706309966900ce024c94784b529be0134b82906903823e1c1758375081e0f842b3964b00550dd6965804d251e10dcb3480670126126c28e811f2b62065c4ce42eb896a10dc1d284852a7a0c244e0854b02ca4b843e5885323fa4122132c2eb1bea184c032826486c74b7c2c1968480cb0134b34806701264b1cb3194d920d20c8c190826f06c6103c1f0974d1102431401594df00ca))))) (q (q (q (ReplayFast.packedGroup 6 0x14c05480550382057c1f28419039e2bbc0a48621032e29320e0c62103a502a6029801700960154054804b002a411415e80bd03463ce40d0d58502d21f4413187c882bf080482240a9888e03441f186011e7232b4654958502d21f2489c93c910521b04257820d16f901566f98053802a005c025878b016237d4100878b29aa37c200bc01500c6012c3c680171731008e77f8b6d02bd005e25a81bd0a9a59b4b13949d288e5df415c80170046013c5f5833907a252cc094835124fa4b3200ac063009602a421f80150342014c14b934f00aa30d40b281dd025e39e4618937d0a7a4fac2b7885b27f62004ba48e3680ab4cac71e405381520a4c0258063015200540d081c1087e00cc1f1934f186a05940ee812f1cf21114618937d0a7a4fac429885510b638cc5ed8bd7107a12ac8aa88010ae20fa49e3807503d2078c239805500a60d0c1ca87ae83bb38743db8e1283830a4cab48e3c834300540548063009601440d08297269e0704a458ed9025e2c220e0c297269e4cac77f81c11dfe006402883e31d6a4ebc75d41c1973a3e020d0c0150152018c0d0829300a2522c9a781c127ba3cd20e0c05107b9068600a80a900c6012c149805107c655a40d08f810bf64f3c77f41a1aad23e1200ac0a90526018c054801502724d3c0a48e3d087e4d3c60e84b5012238ac21a83650e3e294200ac063015204e400a8019052e4d3c37581dc802b02a4149804b00c602a40e0813900c64d3c22484b5087e012c01981dd002a2bbc88593cb0f7a14cc3df81a3107a0fa423784f7222a3e142a3956a802b018c21f934f0892012c0199533008a30d40b28015034219dc13981ff0ade0fac200883b025e420ca0e8ea483ff08cc1a985af0bd100562248eff2a961124019953300a20f8c41e83eb0ade3ac40618f83002a09ccb3e41dd9f0e3b7c9ee8f3a838302ac149813900664d3c57795c28273064c99e40778a9a12d48d980768153012c09c81c10151072620c8559142907068b18019027e54e20bbc4ad29fd04e6031804b0152458c00c933b0a1204e4a5b8e471d3a47f442987cb2b0a38d209cc43d003212d42a6845b10a62c6a054cd7901521bac09c4173803237d209cc3711be902a6025878b1af2012c3c5803303ba012c3c580a91bea16bc33b8033089254ccb12845514721b7c154412589361ac491b9210815717d422394c310b222940638851210600cca998051024e2c24b1294d325aa04341a382b1055e4252054c04b0f160e8a046d04f00324132031c0ab2bca049403180ab009605dc09c817303fe508c021808d088e11140e0408d852e110405481652846010ca6c82b500ce593483483e50392048c204840f0aaa1a7c24685cb14460fec04641ff82e63e1479c87b7207105de03180ab0096049409c81730066439c45582e12516115423b88511d564ba477a4139827205cc1f19069034605dc873904d1f1e4df43008851281e3d0a0bbd0571f22413c2208297284614f49be80a90086216c0b28ee91002423a09cc17307c64cf487388ab02ca413482b8f4302723b9a0b9cc33251e41a40d1933d21ce05947c28f39208a150c30084472d1a114a092c0ab2bca018c0928173052605da0e0cf9913ca3bc20bbc5550d3e270a0b9c12500c602ac025878d02ee0f8c99e829302ca066c0e081731e7501ee2fd807a82e75364834829d034605ca0e0d669038105de055812500c6012c3c6933d052659a40cd81c102ee3d120e0c033088e530c0fd88550ade4554b389397289104963c6804b00c602ac94781c107c622ac6658c6b02490706019965d2a6659741f1933d052605940ff96fb1e8a530c13b95c71e8e07047a041ff9e7e05de1b2906906da26ea064d49d002e589c15c81bd21d6063c21484d72cda0322055c0ab057609fc02581ff057605dc15d81ff0602018a174c03305d10c064558e3d0a8617ec03d8e2a857707fc055806300960aec180801900660fd2180c8ab00320d342c68f848577012c0ff80ab00c60aec18043dda9163b62180c04b089200cca998063060243049b989a31d510c06028829308190aee4558449006654cc1ee858d26c6309c61182a883ff02ac031804b1cee0064019844900a20fc415d8301003240c422480332a663dfc81785af192e324c76b82a9025e47f4aac81ff20690aee1f882bb06ea014422480332a660a4c99e8165081a412c77289011e81103633b827317610aee00c9031089200cc3c695330526221c15d902e86030c04a99840d291640b2206cc3f18820aa434f957087e322ac7bf8f330892554ca0e4213889200cc871883d10aa323c95f40ab8426018c02583f1015639fa1fdc3e308a6105c42940ab87f602ac71e831b93ca3862055c40d052e11041fd8033088e0f8c02180ab02ca0c6c2a1948110a620f41f5856f082e38aa18dc44706363bfa20bd1f509525144a3a440d9cfa0f8c5d58e2a87f722ac0198447251a4a2a1fbc2a92b890fc6025806304260fc43758f870b1a3cea1f8c3f10066439c45583f5a1822bc41f443f187e222ac86093731dbd0fc6224803307c6530c869928b10a6131c49896fc86033e3ca45904c8427084c73b426f8892111c74440638096018c00c826f2bca458a137c0632bca09ba0f3cdbb03ce36e2100c2bd00ce080405e41dd9be207746bc426f9bda018c02580191be6) (ReplayFast.packedGroup 6 0x2e348f1878d00c61ce409a406389f61e843d386fb229d012625a849b019a562c0e5852a80371dac00a804b00aa028400b803307ca1e342a8801b03260124035805f251611540fd846f10a215bca6e8c0709f6420c39c8063253a266c1ab868480c72f84630956f1835012605080330f1a4ccc237807704364a2a00dc0170aa21dac00a804b00aa028401983e5003601ac02f928b08aa11bc42987cb00c6022c08f8795024a03e402495391ae503e605080f8824b005402580550142005c0c880491c9d047e05095f109f603e60b294f71b96373c6b98d891b3a05c46e6401b8096015400a80a10066006c237928b08921ecc6b940aba986396200dc017096a012c02a80150aa20f943c680ab00c64f4c8f18b8d0cea46cc00d87390f2a1c5c092811f064e48dc20c88e5028627c4a65835109ea03e2092c67507ca1e340c883b901f1006e00b804b002a0154055806323c619d43aa855107ca13ec0f687a5083220c400d40ab802a005c02580550aa21e3405587390e6603bc5c6875517e2049209ac49b0b5e4a6a077c04b002a0154031c063014200cc12240ab896a154405084fb09ee0594216842b06ee086c9548063814237446e780ab1ae50156873801500aa012c0778062822b372c2db8db080c70064031845510a2420c08a8dcb1ae655bc6ce411580660b7a077c0ef29b2019c02a8019002a50b446640ef802a00647e3801500aa012c077801900c63afc6e3954d2ad903be00a801900aa018c00b804b006604547e494c304ee214c0778f110f9605d4a7b41158aa21cec94a95f080ab439c00a81f900aa005c00a804b026a00cc0a081151b8e4cec0e88ac11f9105063758e38826b012c00a8017026a12d421e8093086a182422380190f1a59a483480670376103c13d846f042904d600c878d015312d421e8093086a1824b34906900ce06ec7af827b081d015600c80151f8e005402580a900a9045600c82451ae502a600a8017096a012c1f2878d231a142cb3684b5087a024c21a860918e20064a6c849b076a4eb43b19243058a21fc12886c90682055433d85e8802f02a400a804b002e3efc7ae80a1026a00cc1f283e32902214c41e83eb1e1a47d42a184a90b1a05b4a3a81b10455005e8738016815302a400a8fbe815302a400a804b022a31d40a083e500d600cc78a8f11182a3064a9983f6828301441f2806b237a317462f81ad1fa504560548015009600647e08b031f8d02a600a804b0152045405081358892393a08acfc513463c32089c7550cea199207ac0a11f8e393c0558fc48153006400a804b251e086c72780191f8e0f8c07a86010fae51d47864017802a005c0258dc71f7e02a40508f5d140e393a054c0191eba0a7ca54406b889211145214017802a371c00a80172476012c7df806b08920a7c00c8c7480d7114c42987cb2e723c32031c447088a3f5200bc015002e006402580631b8e063420594f680c70054031804b1b92536414e80330cba3c3a031c017002a012c00c811280ab393c5fc8dc6802f00540258017039e02841f280551f9e373c1158c6718ca3f4c0c6974680ab00cc02a844900a22c24a6981272c4a54cc22a823d068e214c428825f107a420c401880925aa1ee41cf810d026a316202ace512c3a394a024c20302fa081a00bc04b002a028400b83e52e9e5674712819f0425005e00a804b039e0f9406880171f9e373c1158c6718ca2b2478a4017809600541f280a1002e3f1c3aa829b0a9e110c3c688db29aa0d8c7e186750b5e2fc42ed9335261a19ac33283d5229e44bc24d923722860e4a00bc0ab0bea39448d88d72802b018cb90801500c6012c3c680170152012400c806b022a0f5c5fe8055088a41a40d181a11e99045633f815f088e00640ae406b8152073c02483e500d6045460f81c8822b0124054801927d2073c019811508a6214c41e83eb0ade0a549fd406b87ca19f40358df700324fa40e7803307c60454229885310a220f41f5856f102a17cca4c40a98092006401980a9032e10140a083991f31050600c80490152065c0a0840507ca156420c9581087a530c834885308ce116a0a0c01907ca19fc0a08176832f00641f2867d00d6065c0ea8f890cfa00cc963965b04fa1ecc844916108de1f3429990e3273e07020eac447088a41820e0d669087a024cb298627271210d42d684e70f6217a20cbc67d003207540bbc15f088e11147cc415f8a0214cc8b040a9809202a41f28db5028300640ec40a9809200641f283e30cfa01ac05481d51b6902a600c93e91c12384430094d91b5e0a740bb4055875a114a029c43d0e76065ca35404980320f94b34928f056619f4b348253087a024c25a843518e20a54a3c944b27f632f4935849b064e13ac56640178f1a012c0318015002e01240298df30aae40e2029d5e501621e2c1f18e0726fa21442fd8298809302a402483e502823e12024c0491f0a57940ea94d920d20a740d1805520723ce425688af1dee014c77a4055a9b20a74af280551c1d01260248f84815300cc3c580a907ca079c0a0d5e503b102a63c5806707c6057c1f18447298617d442880a91b72593c77f4049809209cc03392c7032205041e8830f02120d84b8b958082bf4b746df85fb1b5a381c0ea96511e0e36a2054d4d9053a579402ac1d51bee37bc029c35b0fb1005e00b80150096)) (q (ReplayFast.packedGroup 6 0xb3c2b440f5ae5a0b3c05082271af103be397887d2df9018e873806281cf0e9c6a340638032018c6a780cd00c6338a066c227000502ae0978f86813f019cb348093013e5364834950d2c9a511cb95832129dd018e05590e700c605ca057c0191f0d02ae00a80330c260f8c22394c303f64a2c4298859103e229436086010156117442340ab901a0a8c522967f05a616fc055408f9b1e11dc6f64063802a018c01990fb044e0862031c01500c6023ca9c844529b20a748e587d1103e0b541e18033003240eca6c829d267619747ab408f802a023c11380af003240cc9c08cb5050a39fa064c227002902ae05585fd108e193c326870d0abe2212055c6dd0dbe1942052d19d2081023ea6c829d0032018cb3392e10f9232bc79d40638066329202ac44900a9015e1c1834880ab111467d401786ca17ec00b401b86ca005e0d28c170fae520c00580091a2a0a3a001c01700365c84001404982d6014c67b40038092000c00a804b19c6201468b94f70fa21f246948fa519ed014e1b281a500ad01260018017002a012c024805500320f8c0298cdb19ba3d4c6738ceb095a1fcc2fd8445084d014e15e80bd034600640294055857a006405e82010346014c66d8ce919d60d942fd8573227e58cc30c4053900a53dc3c587d10f92098c68f40498036000c00b80150096018c02480a5015a01541c0806300a6338c0c0808f1a9d029600a80031a51018e0318ce31a92078468b406399ba34c477f8d2d100a111c03140498036000c00b801500961e3405683e50092015692783108093019cb3484b5012610f4159843504a619f43048f5f27e632f49d290690c4e09ecac0840f0ba616cc36c83132801006e0018017002a012468c83651a56006c02a8cf90892069402b8d590032355c175800b00122e7a02bc601055a0ec43eb87f1101a0a440ad40559a320d9483494d906da27e416e89ba8093012400a80030036005c02583e300aa015c00c80a515ce345c2a1807a814b33cc77f8d2f0892283a02bc0151a2e012c00a80170006012402a83e300ae02942c68cfe814b111cb20405799e634c477f844909520ab430093150441015600d833d2bca015c02a8d21185e347a02ac54300aa01ec6b440558952111c02a40579a5e34c477f844713450126001819d002a006c00b804b00ae01246958d1919f206941b280ab12d1012600d8049003202948b18cdc8093006c02440578006005c00a804b00ae00640648ce50f16355a064c04b002a005c0018057019a006400d80a5814a336c3c58d1e814b150c06481fd014a33aa066c01919ba1e2c69740578036012468c8ce51ab200dca7b806706ca2df49a5865c8093012402b8cdb1a4200dc22394bc80af150c02b8ced019300dca7b8365297a1f440f987c880af0f8c2238cc508a5012666e8d3115863bfa00dc1611a5605ac68c40118c020ab402b40038006005c09c80110006005c00a804b0036338a00ec67d0039006e40280370036458c00c8295027e02749e487cb0ade214c9fd90fb08a233ec29d8d008037201406980370036347c6af8445095a19741b2804880372014064801b1a2d032614a8019006e358404e93c90f9615bc42993fb0fb235aa00dc805088e018c6a440118006005cb90804b002e004400a80d319c5004600180172e42000c00b80150096004468f8ceb006e197414e962722c5004694782950a9a338c25a843d07ca01c407385bb08322c8448e97688007000c00d8017002a012c00883e30192354c68c8d57088a12b412195ac8193353445580c901c6268c2228d088193340c2678d1a8023005c001801b002a012c3c68d470022353439783e5019222ac06684490262268c68185fb007211dc89f886b0526342c2b78706819b33bc67840c9888e0f12055c36d12e5004606480aa8007012c00a8017003603bc066801101ea034c0018cfc8023012c00a8017003603bc066801119ce11140fe40118096005400b801b01de033406980112bca35a2008c0150096005c069801081eb08c40fe40ef99ca034c6ab40cda51e458c671401ba1ce006a055cd1701c6341a00dc0150036012a031c4ad00ab0d94300884e8093027442787c9050e568a00dcce3071600640e98d4e802f34cc00ac04b07ca005402a801700d6006c7e486b91f8900f642989310fe9005e00a804b00aa012400b80a1007a43742e18b091c9d012600b80550f1a012403b803d8096015400a80a1006600f46e34049802a012c02a80f48037012c1f2801500aa0124035845510aa455400d80170142018c86e80330b864f2c7274049802e005402580550142006c03190dd087e02441f2878d096a152c02480ab23c62e343aa91b3024611843dd87e7048e1e92055c04b009211bcace90e310aa21143e38017002a0154050801b00c6437401985c3279602aa024c0170a9612d4031843f01221e3427b873900922e34a6591b3093648da024c017096a018c21f854b09ee1ccc39c8503002a012c02a80a100364374048876b07ca1e3402491b3086a170c0a486b1058e43dc12a895f0aba159c4ac841912c616ec12085a9111e232c1ce89670eb20b244b24063802a012c02a80a100360f94031806b2a720452031c0150096018c23787b31b8d018e00b80ef002a012c02a80a100660f940318dc71f8a43eca9040638cea12d42a591b30eaa) (q (ReplayFast.packedGroup 6 0x4da49608137014a029c344876b010603f441b800300960b3c4bc80a700320b1c864817102e605de150817682f309bc6bd8b7b1d1105de0f88d7882e7275c4ee85bd13b105c6001804b059e25e4567813b00321a241f0824915d646ac186823881fb10e409b93690b3a013446c815b01fa1b9c37186be82b75d5409c86bf1062507c9f3840e81fb10e463892c126d2167402683a525fe0b0c20184928107000c02582cf058e01fc4eb89a10af62b3c41b887313ba22d435b942f0de6273c0418958814f000c02582cf00320b1c4d889db146e04ec5678979106e28f415080fd0b7a28e41f0824920e62bac4c990c91629029616782c704ae097405289d713b615ec344888310e61dac44588b529561bbc4ec89dd07c22b52052c25d00ff0a8407e4023823e000c025839b2cd2019c052815b004643c403f919b014e040c258845915de21548aa8075207209747ce870b1ea1029e08f815b0876008c03f839b2cd2024c1b192cb00ce466c87880a50006012c16790ef24ee2bbc0a4849b171a029c16d8b6d14b101fe08f815b008e008c878843b014a024c001804b059e01fc096811680ff047c0ad802321e20294001804b059e04b434290ef15de052481f825d149e01d44bc87c52192207c52c95ab16d9008e001804b023e02940ad802302e210ec09b804700ce024c1cd82cf021a01fc22c885522aa033c2aa817304ba01d457780ed06c626ac1418355070e1b2a0b9c11f02b6029421d8137207d033e03396690126539c98894d921b20c8cae381a9019d05c616781618126011c2884023823e056c21d80a52cd2000c025839b251e04dc0118a8701fe2bbc81f825d2b060582011c0a5023e056c21d8137251e000c02582cf0d0a40fc12e816110a6216442a885b0fe2203440f9155100201d42f889b1091602f40d181712466008a0b8c2d703be3e120b0c47b1f09057e9c5866082bb013496580672cd2024c32d8657081e537c4a795b12539056e052811f00ce056c8cd80030096536414e815d207d03c61d28429097a03c20aed19d1be5056e001804b29b2047c052829d00ce0b3cb26925524861044342815d136209740ad415d9c1e4674831415bae0a382a055c0ab1dbd0296052811f0283000c02582cf0032024c026851082730f845b285b9046e0c849b640a5a1ce0292092d17d1f0d029608f84390032000c025839b059e536414e80bf0b3a4da409b848b024a02946fa4127809a019cb348093074a124c97f4125809a019c04984472986214c42c880d114a59fc2d1840f09360354a04802a823f000c7f690e7023d048e28f8fe8823f000c7f6801900063fbc08ac4470006012c5bd8dd4821b13b481c40f980622232027c02f21f607c200ac43f03264594999809100ee47844c48329025644d4a604003802a013c00140f5907a0f8c6424063898a358a027c5ef009d0056031801507b1018e00a80f51a9d013e031801501f2000a00ac04f002a17bc0198015009e2414031903f00c603d40198015009e4114860959d07d61b044828051089216bcb1281271612115412c88510b4e420c50c8a392ab64b542f082a5021a08bc51d404f802a04541678063014203d473f8139023e022c027411f80c6005416780a1023e048c09c8125059e38f46bc8e8121ba0f1c0a48c1d07be257209cc063002a0b3c0508115009e048c07a8063002a0b3c050811f022a39fc0a08139012210fc5428e3d183a0dcc715814386ca09520a0d0dd027312d40198e3d1af2472ca0a87cb23aa1ecc429872508de47f422c8e810a661c9a091c015022a047c01980f507ca048c92685550d3e08fc20c85e50bc2173c17481db145a26ac51885750ae2169412d88b28247005403182cf01420454027801500c60b3c050811f024638f418d8e768247005403182cf0142047c08a81231c7a39dc8d48131830a47aa091c015059e018c08f80a1022a03d40198e7f005a115417d928b17da214c2b7846f1262048c9f985af0eaa19d433285f3246e186c37b83150e4a1b6208fc063002a045416780a1009e03d400a8063059e028408a811f1cfe022c2d78e79088a115442988591262207c4338e810a761cac1e1861b05aa1e042f983ce824b0b3c05080330606505208fc11f022a04942a684b5087e064c42f9332824b005403182cf014204540278063002a0b3c0508d7901ea005403182cf0142045408f8e7f0a9a12d40199415238a1ecc392846f09ee4d049448e80823f018c00a82cf0142047c73b412390a624c474590fc823f005403182cf0142045408f804f80660f9473d8419269215cc12e804f0d1e230a08fc063002a0b3c05081151c56047c09180f51cfe1cbc0bc82810a820e247404123802a018c16780a1031e098208fc11500c6005416780a1006635e473b91cb282a1f2c8e287b310a6133422c411580c6045400a40f581ea047c2f7800281eb018c00182cf014203d467b411f80c6353407ac0f5002a018c08f94c310b2207c429880d0af2462477f411f8066111c945846f2986214c49882cf01425cb408a811f024a12940914125887e064c27f87252df9048e1f190d2823f530c429880d12625cb4b7f91891c5904561678c1080b30a9c90a844707c6530c14490d32e1e21640008059114a0bec94590d50aea15c4ada845d25a503d6031800301ea338c5fc806301f3) (ReplayFast.packedGroup 6 0xf60118613002a000c02582cf0d0a53cc001804b059e0584947803d00d240cca618859103e018c7bf4069802a00f4001804b004609748298447024e530a01ed28f004600f4635812510b2207c7c38063800656ac025403da51e0054001804b0046097401e885310b224c440688a500c6111c07c4063802a410201ecf832c7a410200ac015007a018c05f841106ba58a2031c03d017e04b4001804b00c601a4011811f013e35e40438dec823f00f400a80691bdd027e01e80691be9018e01e8015017e1044ac0962908c25c2a01ed453007a0054001804b00460b3c30980630116027c001804b00463fc429d8590813f000c02580230bde3982031c03d28a6050201ec00300960b3c0118613002a018c08f808b00ce5bdc04f81391fd23da47f8803d26f904e621f8091004647c40c981b708ce128cb89843508c21c942f98c0706fa186a04fc01500c6000c02582cf0046184c08f808b0c8e027c42989311fce544c7f8411fa0ee018e0228003002a024402582cf0a21005600a80bf00d2000c0258023059e184c096813700c6047c9a08ded1bee15044ff411f80c6005403485bb0006012c011879f1bea35e498787d7023e1f72031c015017e04dc214812d082201a4001804b059e008ca6c907726be018c14e85a30b6637d46f68c4d114a2164a5d8df72b1e0b12031c02320d2068c6fa8ded1b6a368c2fa84472d1d0056031813928a6000c02582cf0046184c0a285af002a437472e83171e3105160228091096a10fc21a82c70f2205142a69333032646cc8b286cf0e262624308958f0d561ab42d685850ad61acc19c8491047648ba0a2ca71058e43740a4871f12b227441db97708273514c03185bb251e00b4080966900ce024425a843f086a16bcb5085ab0b622a14b7b86b3093648dc2ca8a330df1040694780030096008c7f78f69088e0402031d45300063f9c0a2844900a2514c09c80030096008c2c88bdd00c64c720a2c13928a604ea0a0c5bb0006012c01182cf14e204ec02884492ab61f5c3ee811f1fdd04ee0018e5c8273000c94794531fce000c0118f690263150c09892f6824f214c42c811f9262203445280f8822b000c7f3410b81f2008a080c57910362064498880d109a03e684b90fd0d7a2f8cb3f820b01f1035601184570193214c8fa8931070901a604a80bf0822032403480d5025a58a41ae91cb0f96214c01790fb1d12571474840d580d2000c02580c9017e472c3e588530f92420c98795b3025a31dc73b40698192008c05f80d5026e10ac1ab8429082258a42cb812d080e472c3e49083005e0e848cd85af11d204040348449136e4b54501853303460a74283922725b21d6c09592ff0476507c2f641018b5e10442038be91cee13e44da81131d01035601180030096472c3e490830b76191c98780fd0201032605f800300960b3c06a80c9025a41dc1f7903320760b047c340d5817e1044ac080670126008c001804b23961f44409881f29b2126c14e82d304ae013409685972c520354b6c802a817f000c6ea80230006012c05f814482030e448e587d122ee5bf435e88a5103e3134169825901f102fe0018dd5022a000c025802323961f4440f94d9053a0b5405f906929b2019c04991cb0fa2207c14e82d304b21f2c42991770b765c240da841f23aa186435e80f91fde16bcb7b8a390a46334a07cc57d2b6902fe8e587cb10a6184c167845508b21114ae091d501161df47ff409f813e022c0858458813f3fdcae28ffc804702fc873809f0046006407c8003009633fc26f8cec81f3033467140eb889233fa04fc09f017f008c6a6409f817e0e6c08f80190006012c167804700ce59a4049931129b2593486c82ef0c4a027c5c340bf8736008c6a680eb0282024c03380eb003210e409b804d26d21674001804b059e02fca6c8c710916049cbaa8881081e126c06a93032a1903ae00c80030096337c1138d3c8107097407c40238106008c001804b2cae39f2053c2cf058e1a146074083a1ce020c001804b059e008c00c82c7023e0e6c09680a70202097415080ea82030144224807f29a1029e08f8083025a000c02582cf00460064163839b014e097407e80eba7a204b496093690b3a000c02582cf11ba268409d8acf106e52540b981ef0806537c0a78222814f35fc1138e96814b0a8c6c14083a1ce000c02582cf004600641638083014a155434f810113a9029608f8439026e000c025802301060064026859d014a029c0758101854203f61518e7e81d7047c21c813726d220dc2ce804d0006012c167802300320b1c4ed86890ed603acbaa8139045205f2075c00300960b3c0118019058e237408f8439026e25e456792c126d21674026839b01fa05f487680eb0de903f6201810120e5029e00c8439026e4b049b4859d009a0b3c16388d913622684344807f054205e463b89ab0f321afc1f0840302b600ac24080d48107000c02582cf00460064163811f08720e6c041804d0b3a4da409b80a5014e2b3c8b8883701fa05c4344876b02ee05f64eb89dd13b205cc4ac86b70696157c2bb4171859e0b1c4ed8a37147a28e42de807e81fb10e409b800300960b3c567897902761674026801907c209245b2907315d61a944c9836f0371029e21c8137059e006416389a101fa01fa041c00300960b3c011811f087200641cd804d0b3a)))) (q (q (ReplayFast.packedGroup 6 0x107c8d880228097012caa6801500460264002845506fe214a025ca050029011604981bd096a42e433094d8807b011406680158016005401e8ce3009e002c001804b0092015486e82a11a0e2d3468b405580163522027c00b00ae008c001804b1872002c02a8cfb19f214d406a403d80160054671803d0122002c011861300ca12d4027853323664b2c5ca80f880cb002c0248d470892002c1de8022809f000c0258023187201260058cf6807b10ec048800b004600f402484b50326459421a87250be6186c8bb8859298603ac22a40498016351c0058d4f0016000c025802319ee2e4c077403d801634a46a780491a2d00560058015009e338c011803d00ca43c4043845910a624c4b6292cb00ce57a4b34809309c62e1a043c00b071d0196005805708b2214c4988023287a351a027c0150016338cb3480670126008c30995e9007a013c9238b870ade01942998bcf08b10196049966900ce57a49238b87096a20fc36680f8809f002c6a3802300ce527402780c908b1013e00580e6808b002c6a7403d8016353c001804b0046530c42c88a510a624c42239097054659fc2df91c6802b002c671800b28a6352a005c0030096008c00a802f23961f443e6881322aa00f45879709245247140058b8a807b000c022809e802b011401e800300960054b2b8d74802b013c022801529b2055432d94f2809f00f402280031bb6011400a802329b2055414e85a32e1d011602780650006012c02280872e125774181404f807a000c02582cf002a008c309804d009e029c21b84b52596021c8e59709093e1f4420f853322ee177c8d9847d0536236c5fa9238814f000c0258065008a097404391cb161e5c24aee849f0f9a0eec20e853322aa01d409480a5040a081c0d18165161a38aa052d1a91c79021e032803d0006012c01185ef1af1013e001804b059e01940118613002a1a14022825d13620b2c4ed804f007a000c02580150046184c05380a480cb0114001804b00ca536414e919d0006012c12e803d2d3a471a032c065086e019c0498045002a000c025802329b2021c0af850b01134b2c016811c810f0b3ca6c825d0c261a1424589b080cb0114001804b0e0200f46f680030096536414e804504ba008c8e382d3083e085c40d40639bda14d46f7404580c601140178015204901160228063802a008c049966900ca10dc031802f2396505465287d1083e45dc30c856f009a4b2c53f95f708fa12fc820406580c60134afb80030096008c8e587cb10a611640179415238a1c943e8881f088a329403280150d424104044904b29b2482c043408980460dec0314087acd2019ca6c81bd25e21d542a79235232e043c283852f01e212f4a0f953c80cb019400a8045005e4092022c03d002a000c025804500450196a6c829d00ca021c965802d007a00546dd802f282a32942228f9f023a3e52032c0030096018c8e596d30fa1018e01e80151be101162f78d7e807b00f4001804b0bde008a01ec0450276000c0259657007a43c401e804521ba10ec04883631c7a38ac60e8142807b000c02580230bde011473b803d008a10ec048802317d22fb43978ba9287a135420e88931cf241fc1848e191c56228c45b40478bde39ea022c063008e01148e780fe80c7000c025806504ba022442c881f00c50226001804b0046022401e8047008a473c1678613002a0b9c032845926fa1154299841b083a107c0558cc910363c740b58365185502ae21f8091299605542bf865308320edc116404781120194001804b04ba008c023928f29b20a7416991c71036107c222893125063fca023c065011202fc001804b008e02aa07fc089017f000c7b440aba2fa0452044c0652cd2019c001804b004657a404490f101563bfc05f8eb100620d9407f885310aa20348aa8475001648a207fc089259602ac87880672bd259a401e80910046184c22c84550a6611147c080f9896a49dc41f849b171a152205fd0ef096102ae04480672bd20194001804b04ba59a401e80910046018c40d881d103e0f04498915510b234948e4807508aa14cc094812f083e52e45c492471db1022604480ab1efe02ac011803d0006012c03395e90876019412e966901222a9c26a943d1f022a1405f80ff1d61033e01887e100e902fe449889d20fe2084155930505a502ae03280030096019caf4843b04ba59a401e80910046018c099881d1a4a45548168075150a04bc07f8ed6813f00547f5406580ca00540018fea80cb005404f90f11f06019caf4803d2cd2027c9658091002a008c001804b1e6e17ec602816b06ca40dc44c927700ca410a04fc087011359a401e80672bd2539c19190d929b24a3c04880150006012c01182cf0c26033c0d481192a7e103ca78805e810f00547c18023002a04c4817404790b2207c664403d8046184c00a800300960b3c342803d008e021a01ec03d008a011c0118613002a000c02582cf0d0a1064b4b935f1806159c0808b652345011e01e843f01220054001804b00460b3c309804721e2045c8778089088e530c429885912622034452809f04ba0a8c8e3409f888e000c085804a811305240118613002a000c02582cf0d0a02ac4b24087859e022201ec03d0006012c043826f08aa2144841809f261e39da04fc0030096315c0114087804631ac01e80230006012c034c5ef1cfd) (q (ReplayFast.packedGroup 6 0x10fca6585f3000653840348fc2810b024421f94cb096a2a14001803b005a0184a709781014e02fcb4a89d306d6474c90280bb288e02141b794010cc2195c32f80a32d8e0d7c4d889f92db60cfc23c9444817f001c72e40ab811201140508d790bde371a044d721000602046bc8059000653846f884491932011203cc449193101a6b5f845480b30154044805900f201fc05080690155021e150926f010e2062055c0791f8d01fe0038fee80f3000c05580a100f217bc71e807f082a57842d180fd189a59ec2bc407fa9864a9442c8573103e01fc93740798156001c05f8079254a15cc7d740bf887e024425a84350006018401d800704f210543f695e10ace184434b8713017e289c27b819502ad02fe2a5851b0d0e3f241ef961916e902ae003800304963974053c5ef0135027e0038f688137001c7d34059800606bc6fa808900aa111c2fa80450142530c4298859126222940638059013e158c15392150135027e04f8d7280b336c45d780591ae1027ea6188512106111c04d9533242a000415394831b39026e6e68bc500b10226b908df500060204030978100aa00b404484150fda578425085b31af20ab404388930fea5bf46fb872504c90226022800301024a942b980791afd021e84190b728ce556a03cc2ad0bea530c1c694d280ab001c001800f00c25e0402a93d300cb018416785d9007e09c491e92f3109101560018007001e494c0038003001e0184bc0877924364ed402280551b26365c6b68d850bea5a6c1b282ad112642dc1464055807255746f8404f841e23ac301870e808b001c6ea404180fa3e12003c0032a06000c022807d008211b40038055009e39da02ac003008a01f40208e3c800f000c022807d005a001c02b80411af1012e46084588083000c022807d000e00b402b805508da012c02084492c2e0dd202bd1b90b6a01842098409012210ec40b908b0682044454290f52c0a093a02ac00700820dc2025c045000601f40038345008302b4001804500fa012c020809508da015402782f880ab000c022807d08da01540228fbe80ab0104027804a8083001c00191b90b6a01842098409008a01f4016804100aa024421d881721160d0454284d301da075c08440558096112497b8003008a01f42368dec8097000c022807d0826010402580e908da3dfa025c449009613040038003008a01f48dc85b500c2104c204802d1b6a024421d881721160d04542869f0791012e001804500fa11b42708db68093000c03e85ef1ec101165f78002807b01842098409023646e42da8151086e50644d9891b25964fdc0a58341133243d418f914d0c1e1d6c864852d09d61c8a006c4372832587cba9858b0019008e02d80b90386431c92195d9058900362099515254e0c842dc91b8801722744108578800f000c2e2803d0046001c0228023001a00f4818803d004600347c28023001a00f482296e9001600f60a980028017008c001800b002a46e42d18007001a383c6e784472d5a56ca003c00300460034003803d26ee3e3a01ec00326ee01240038003010200f409f8023001a413403c8e870356115c44b85f680930124003c03d0006008c006804b000e01549bb8fa280ab000c0409377030601842098e9b20be087c204400780064ddc0038003010200f409f8023001a39147cb850506f1001e00193770096000c040803d027e008c00680551d1e5204a5e8851000e503202ac003010204fca4094bd10a2000484180ca8097000c02b8df5007a000c02b8023282e020409f804b1b720de46b8404b807a000c02b802301020034025976508de01546be818501b50156b1e8851018237ba025c003010238146c080c1179100f6011803d0006104c0308409093600b40a8804b087204142c3815918e1012e011800d208a00f601e8049088e000c0408023001a4ddc7438601055a225ca8d40498006015c6f6403d8006008c00693771f0a008c001800d00ae5ba400193771be5008e001841300c20544020807d21360c14977920d25da0cb48dc936516ca5d54adf400d8092184c0228049007a000c02b800d0046413c6ff8e891f224df4a45885300020bfa011c00d0006015c024803d082601849f1804b0ade008c02a86951c7d01562fa959f0d2a3a0a011cdf91b6e35ec0d5846526f9003601e804900aa008c09f804f0006015c03694171c0e3adc6df84a708ae522c428800d2885015601e804900ca013c02a85350d2a390202ac0032eb20152032c003009200f402b813f282e56cc42880651b720ccc6b84065a82e56cc4288def018235e202bc413102e07348454055800601842098041253215bc896842d23720ecc204404b80c2104c98f4049809240cc0248f870096013e2a189148097000c0058df5009300f402480030016012cad988530f96366c04d40498092111c2fa80032372168c005803d002a35ecad98859114a0ab43264049809200f402595b310a621443e5893101360264b7e84cb2e39012e34a80a48093000c0058015185901160019759031500f6a818002804758747cc4015a3ae37b2005c41300c2102424d91b90122205c84586d30b9a123c8dd80f701f608748794003802a000c0058d36802b012c222800b1a92008c00a84370096112401e80450091008e025844500163524025844900920054044803c802b002c6a3804b002a) (ReplayFast.packedGroup 6 0x540019505076206946d1400f801e2fe4008400f800e3da4008802917e600a400a80070006003c14a8271008e112402e80a708a6214c3e592fb1d8d00a60148037002a001c001800f052a09c40238019029a00fc22480ad06b201c417d856f046a0f84abc86be8053012401494c310a621443e58069000e025455b809722fe00d475040498006001c007827100b900a60038fe7000e000c007806100524b8a008c003009200548738011008a36d400a90e700060a5413884c1008e017449e81e52b65011600a90e7008900460018011009301f400a90e71b69004600180152a0a37b46da800300c24b8c0088029827a5e040144011802a439c0018061009237dc0088dee8053000c9718015052a09c401f86130736586c91e93a9009e00a40139081079606fc1768b2b2171012600192e3002a0a5413880ad003219fc17882f7079a0b32023c67f291d010600a80190ff100ee00c807e805b02bc00a4017800e037400ac0150006005ca0d8e7d005a0054224845510a61fc44068cab1e7100b600a8003005a0b3c020402d802a3f1400b80032836458c001801500da291c00181af000601840168053030a4d8c42d880100764b8c09480468077012c01d804880a70054025802d1bfa4cf40b2803b1e86014c3db808c80970054b908df2808f073c0018017283600540818b1103c500b600180172836011c8b18047002a01247c288ab0006221c21f933d02ca005c00a806d15e20214086802d009632ec75580b71ddd012e07190e9094e32c2024c0151be5011e00a800300fa3d92016c003002a3e146f9921b2061005e00a80071fd9005600181af002a00b445680032836005c73d402d802a00b402a8047009601540038003059e01f47f785891e321f443e48169102641fc00182cf00fa001c09185471fe201647f391e303460da478c4047802a089c016c007002e000c05f80811f4d005e00a8449051600542248003002e06bc28b809b002f00543c58015002e112400385fb0302006c78c4017802a001c7b4800300c2001cb0d892d1d8d00560558015000600b4a0d80470092018cb5a8e7b00c60054016804700925ad400b80490a7a30e47e14063802a00b4023804900c6000ca0d801700fa390c7b1804915c630e2031c4451931012600b8003283601240318e8d010e3f42031c003283601e4aae9411000a224c85b847506ca38ba024c00300fa012472040178006506c0318017206e11140018887087e4cf40b2829307c601b403588270ade461465996bd1c6101aeb7d8efe802f018c001941b002e221c21f84450d3e5aca00bc887087e4cf40b28017026239041348efe802f3a0c7c58f3f0892005a031c00300da486c031844500d64cf4455816507c602246688ee481130f8c2678cb31e8217ec0d9935080d7018c001921b267a22ac0b2844507c6058cb5596fb1d4d018e001921b00c6412c4558f4901c63bb2031d33d0526000c138806125c607d42fd941105da44fc449829d2dc5011e001802d283600541188047059e01f46f78c991afe13746dd4047800600b4a0d80150bb2011c03e8dcb1b62373425b8d72808f00b40238003283600541188def09ca114442989311be250440164047800609c402e802d283600541188df10ae6011c031808f2abd01767bc8002808f011c01680032836005411896b30ae6000c138853b177a37dc02e8d8f00720fac42191772821011e00a8dee805b00540018047059e01f4016804501121a7c2aa806b00b659a419880d70d0a474c90280bb2876196c17e840f064609d425180a304ce1a6c353824d06be1d148cb406b80060b3c03e806b0113000c167807d005a10fc1d7800700d2015429e859080d71a7c063405580060b3c04f4047802a001c0018045008e015403e81211f563d640358fa9038e115a034c0071fd10156001808100aa011c003933d02ca11544288069011214d47f440699cbe3fcc8bf8f1a80ab001c22284491cc1011e00397211f4d0056055801500d2028402a80c1014a028406680cb008d03367e180cb8a8615cc8be885323ea24c430b40a580aa005403480a11f7e3284001807d01490306065800300fa298c052c0cd0bde0292034c01500aa035400380c12cd2000c02d807d00d20164016845910b62004022943b23a6511c0d180a30252179c0f140d580aa005404d8069000601f402c80c6819b5adc22c40cb8006032603e8f5c818f001c2c840c18006027e03e809e802b015400a803b015706bc00140a7800e4652044c72f050100ee001800705264cf403092e3110e5e0404282710076024416785d90336209c376846b01e603dc2b2870f241e1684545869706e62c741e683a90756156c28340858006221c149933d04e200ec16785d911560184bc092e30f0a07dc0fa81eb009e212417683b50a0d01a60038fe680b3001c8e04015802a000c04094e1082a57842d18d791bea0ab4b87401580b2015400a8045010a01a4224957110a603d46f84085808a016402a8015000602046db8d7b1bf61124ab8953310a2000484194831b4901a6622800280b3000c92980450006020402a805900c2586a02cc08f1be215cc1f390e310aa45ac22a405580aa016404480ab010a0284016800300d2538473d8091087e532c2f990b3227e45dc01c885908b214cc2bf8e1880d317bc22480850122))) (q (ReplayFast.packedGroup 6 0xf2009c02700fe004402580690026003c9b4846f05460c6400a93d1009e0f040d3401380d2009c03f8011009601f401482a3002600549e8804f030e4b843e4803d995e023a009c02f0896129c9d3809900264dd201bc7d110264624047402780ba00dc008804b0546018200fc08f00ba2b0c00a401b807e001600d8027003e00142fd861300ca021c0468029002a00448e587d122ee4c8403d4005804e01f4002401f800a009c03e801b00ca02340148011003e01da013c01b007a015c03282cf0b820014026801b010e00a42fd8051005e472c3e887c90f9a45dc409908320fe1f8c04580690a9a0b649e984b50bbe013c047818708de11f466680bf27b6030c06f802700de068c09490b90eb64bd411b823905ca0812045d083005255bc047405797de0192012cbc3011d001600d861300ca021c046800f000a004415080570052009400a82f500f7011c1ed8077ab3200ea02bc00f08da4bb400a82570306108a002c01b000a00f4012c00f003600a402891cb0f92420c9ec8069011a021c032804d086e015c2428309011e009403781a5016a041a02bc029001e4e0c02740058036001401ec5fb007346c400a4005811a0014032401b8072006c260861300ca001c048843b2c46004403e802900a229a40348a85007a023c1b983068073006c00380650876024400784c10c2602b401c8011054200f439783c113be44845064039ac46019200dc01b00ca184c0468007002a588c90d8077002200a40348051089a355401c83c30076022c023401b803601940078007002a43bc027808f27ba015c014401b801e01a422685fb0036023a022c16d0089019602e8033806600fe00c807e806700cc01f80d3002200dc15080618cba023a01fc033006e003c01f801101321f443e4881328661914047403f8066184c93a403380c20194167807d0052232401d80510066001c046803f194e023c00a807b008e4d04875407b85422d1a01fc2cf007e01a2032c061001e023c150968280c300cc030800711560042030c6d5000e0044047800f00c200a4028808707c602b42fd93cf00d2019403d80a7007642d4421883b102641fc46740a78eaa16bc33b80bb02263144179842f056e2e0c13581c507a61bec92e85310bd21b3409a407b801e0054023834f00f50186019806129c2437400a872f008602443098293267a09c4413846b0aca2a2c4e64065a1ba00ca01fc0c1007e011a019c019006500e6028825d2be500ce02e807f009e00e403280a70066034c00880990f92061c066808e814f00e403280512706003a032c0a700ca00e406a800701ae02cc00a40d7811a01da06ac011001e1f6c04740a7814e02ce071808e814f005416786d500ca029c03b8006814f00e4051c00f27ba023a032c04f00ca01a201fc44d007d019603284cf00290196027803900ca028c23180688147028c0698010814701440078a6500d1019601c806500d21134028808f095a4c72032c0a3000d00fe1e18d54807300e4014807d29c201fc01d805d0022003c15080b3282100e601c802929c201fc01d804f00ba15cc069890b001d00e605380290982538401f806104e20194007807f091a00ec027805d000e05fc2b9803908ee024414983ed25c6210409487e501ca0384397856515162c8a032c065000d029e00a9721000d007621c804d0b3a4da41088295003a5254053864307c21cd445f40cd854232ba032c0612f020a4c138975b00c902fe8f181a3017d031e03e8062816b388c46b403d8e26031a002c271007a5d4a000c44f055a29ac0028001016902de2dd856f2d4e15bc05b88310465032e14a8366819304ac0ae40c7809a0c2a060c019011502fe0ba8a9a80af52d402b40bb865e1aca05bc56f160902be2418998815701341fc40a9a89e430c53f40a7846a4dbc11c40a5804610fc4438011054e5a0c04740a3887e221c008401b82d6006a001c00308fd027e00185608137000c34c40978006348a04ac0031bcd023e0018f24811b000c63d4089800636ca043c00318fd0216001902280ff000c80640798006404a035c0031bc501a6001900880c7000c6a0405d80063f6202cc0031d9d01560018d8c80a7000c757404f80063b32025c003201d01260018f2a808f000c808404580063a8a020c0031e4d00ee001900a805b000c80e4029800634fa011c0031cd1005e001900700063dcc2cf8006802b000c803401180063eca007c0031ee5001e6ef8003800e005400780110046000c0408017006e0104a3b84588047003c00180810045005e001807d0059005600380150032003c0018011117237d2007c007001e086400a4011802e001e00894b7000e00a444494c28053000c00382cf00fa004401488b91b69008e0498003007e01f400a80190076008c2884029801e38f2008c007044e0112003c007088e0044a9c80288023001c008800f000622e472740298022371a003c0071f4e004600180152a0a0204014800f00220f5c6bc4029800600a4064403b800600fc04980150c260e6c00c80a90a2100a60088003001e020471e80030102003c00a95051af209c402e8295007e01843c293a904122df471540118006020405f800f801e459c00a90e70021003e00a800f0075004600a80191bea003e1cb801521ce530c5d38dc72a6a003c156933e801f003ca6188512106) (q (ReplayFast.packedGroup 6 0xe404f89508007002400081cf005e005c00f80810aaa1c244b04001800e000c0078027001a000401f8046801b003c006806900120164013807903464b5c020400d801e0034014802300a2068c02792d7011d00368e587c920fe013c01d8083053a01ec0d19331011d001e00980068007002c0048015007a0014394800300aa05bc02985fb0035000e002802f001a0044044803500060092008c729002205fc2a28017078e04bc01981e8801b00243948005004e006429b84a72162027c0064019804e008c03580310ad9003604a874b00d500260048017005e007c00689570026002c030401380160012006c081001d0026005809b0002012c026807321e201dc9658437004e005c0058087025a004c048805f0ed602a400e8009129e0ffc03f802b0cca024c2f983fd00ce08745968b3115ea001c3b6804300360212004c087006e01bc32f929d00e1001603e805d000a0024878800e801300f421d920702ca0054022808e800b005c0318001009e01b4002803f0012010c016801107822afc0244009802e00441e082d7103a455403a400580fa073c02e8017005e022c2dd8043000a0cdc192833500b6015c4aa4005805e073c00b85bb0086025c21d808d0eaa002435584bb00ca007c006801921165a1c1a0800480331a6c1f9802114aa0894527400d8976005c5c3809908c2001603a80050a5214c400687c2801300bc0e780170b7600440218097011a00c4a9e846f0132001406780090031025e195831d065204ac02d8057149d022e01d807d28a60172036c081002d018e00883c1039e018c00b81cf005e007c040895c80b701b40a3405780da016a014c0570051008604380208107467400840038982000a002c02f0009020601780968047009c011406f809654fa02cc02f00b10156017805480a700bc029404f805e013a021c25d002100de025840e805f002c03e805d005e022c000402f805e005c03b829d0022467401d402f800e4374005802f00fa021c041803700b900be03e805d008602040148087184a10ec000802f170e2d54237848100de1294008800f007a00541e0872f030a136c437881f24e200ea017c0110ade3094007803d005200541e0872f00760974b44401b803600a4017919e813701f402e40378136000200ec0370039004e0648012807f00fc060405f807e017a04dc2bf0025026601b9246812700dc05740918156004a046ca870025022e83b80128107026c0094081abee004a03fc0372b6101f6009803f014101ee05e801280ef53640094073806e469a038c03729bd01be01b923880d341a40094067806e41ba008c03f0021019601b843480c700fc1ef4061807e0a6a02dc03f0505015e02d8012805700dc01540518172004a025c06700250116254872f0bf60d943fb889d10e2187413684da807f004caf28000807b00fc0004039804e066201bc093002500cea2090fc804f4a3c00940258bf6579a010c12b0ca6008491b401b803601f2011c0c70036018a00fc06d029100761da8b1e80370204009401987821f0403940178052004c00b80010032506c02e4017aa06004a001c1891d3d0006000800280270004011400b800200640014005801601040b380588003004c0028001004a005405680a5002d001600280138002001a002c00521ce01fa002c025089e268c047400180360004014802f000a013c0098025015a023c9b087d70f9611a400a93d100ba0b8c0384001804a2fe402e800126ee01fa00dc025077e0042002c00500ba006c5fc804a800b004c00293770051001600280a2802701fc00d8001009500160128005004e009400280510026004485087d70f96007a009c087011a004c012801b000a01b406880ad0002007403f4013802600dc0198010806f0efc0124033a21a0172013c01529224bea009c01b00960ab40128013000201fa012c01b0095004e00c804b004a001422792410fae1f2c97d8015000a113c009878d003201b406880ad00ba0044043801c804b0064002803b0106012a00fc18725c1004e01a924115321f5c3e5883d018a53da002c029000a0064009815300b90016009800500fe01740148647006a201c2e28014800b01fc002804a8027004c01a82ad00c1004e1f280330095002e0bf80448007008c00580032e42001c0408029005e0094a6c400d8a661ffca1040038016012c006800f000601fc058933d29b241a414e81a302ca005406c808e8007002c0018b97000d000e005808100520054006800f294e1f3c85682950096019c049808d010e007c21c804d0b3a4da409b846f00760c643468069008e51e433f885d24d602dc065925f06a2000c529400d8096004c00390e7001a01fa009c00b002a0204014802f031a02743e4833b011d003600a808f1346112c94780688017003400380130142017400590f1001e0044025845f011d002e008801300fe012c00a8027001e002cb7f40278026028402e800d05a2001a009c00d21ce001a006c0110096004c30980a100ba00dc01c800f004e20e415187fb10360b4c12b800c8073004403e91e9005100de009804b0bea00e2013c04d0052472c3e887cd22ee45543f194130ade4b7cabb804f000611bc0bd94268027012c03f80270026021c046801101264da47718015007a003c01b9600807b004403e8029005e0a8c04c87c9031a) (ReplayFast.packedGroup 0 0xb000a00240008017005e073c040801f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38997 : (runProg 6 (evenMask 217) (s38997,get4 s38997 0) p38997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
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
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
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
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h30 h36 h38 h44 h56 h72 h77 h82 h85 h94 h99 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s38997 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3475,Z7765,(R u1 Z3 1)⟩,⟨Z826,(R (R (R Z4849 u8 8) u36 36) u72 72),Z826,Z826⟩,⟨(R u99 Z1800 99),Z6168,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7026,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z183,Z3764,Z183,Z183⟩,⟨Z1035,(R (R Z5092 u22 22) u36 36),Z1035,Z1035⟩,⟨Z2152,(R Z6610 u104 104),Z2152,Z2152⟩,⟨Z2903,(R (R Z7157 u44 44) u108 108),Z2903,Z2903⟩⟩,⟨⟨Z506,Z4126,Z506,Z506⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5386 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2381,Z6747,Z2381,Z2381⟩,⟨(R Z3101 u108 108),(R Z7301 u77 77),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u30 Z685 30),(R (R (R Z4764 u8 8) u56 56) u72 72),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u30 Z1512 30),Z5958,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2568,Z6898,Z2568,Z2568⟩,⟨(R Z3288 u56 56),(R (R Z7469 u44 44) u108 108),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3551,(R Z7811 u104 104),(R u65 Z25 65)⟩,⟨(R u82 Z920 82),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u37 Z1882 37),(R (R Z6262 u77 77) u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2780,Z7050,Z2780,Z2780⟩⟩,⟨⟨Z293,Z3820,Z293,Z293⟩,⟨(R u21 Z1151 21),Z5136,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u99 Z2214 99),(R (R Z6637 u44 44) u108 108),(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u121 Z2937 121),(R Z7178 u77 77),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4362 u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),(R (R (R Z5469 u22 22) u36 36) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2420,(R Z6777 u77 77),Z2420,Z2420⟩,⟨(R u121 Z3150 121),(R Z7360 u77 77),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4785 u8 8) u72 72),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u27 Z1571 27),Z6016,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2588,(R (R Z6924 u77 77) u104 104),Z2588,Z2588⟩,⟨Z3311,Z7485,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R (R Z7828 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u27 Z954 27),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1941 101),Z6327,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2803,Z7077,Z2803,Z2803⟩⟩,⟨⟨Z406,Z3868,Z406,Z406⟩,⟨Z1194,Z5165,Z1194,Z1194⟩,⟨Z2329,Z6658,Z2329,Z2329⟩,⟨(R u57 Z2954 57),Z7232,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z603,Z4662,Z603,Z603⟩,⟨(R u27 Z1398 27),(R Z5604 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2449,(R Z6858 u104 104),Z2449,Z2449⟩,⟨(R Z3207 u94 94),(R Z7384 u77 77),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z768,(R (R (R Z4804 u8 8) u22 22) u72 72),Z768,Z768⟩,⟨(R u30 Z1620 30),Z6080,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2656,Z6945,Z2656,Z2656⟩,⟨Z3353,(R (R Z7668 u44 44) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3716,Z7848,(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1012 u18 18),(R Z5052 u56 56),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R u121 Z2093 121),Z6476,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2847,Z7132,Z2847,Z2847⟩⟩,⟨⟨Z483,(R (R Z4002 u8 8) u72 72),Z483,Z483⟩,⟨Z1234,Z5190,Z1234,Z1234⟩,⟨Z2358,(R Z6723 u104 104),Z2358,Z2358⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7277 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4744 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1446,(R (R Z5783 u36 36) u56 56),Z1446,Z1446⟩,⟨(R u57 Z2493 57),Z6876,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3258,Z7429,Z3258,Z3258⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4825 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1658 u94 94),Z6124,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2690,(R Z7010 u104 104),Z2690,Z2690⟩,⟨Z3413,(R Z7745 u104 104),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3514,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u1 Z9 1)⟩,⟨Z830,(R (R (R Z4855 u8 8) u56 56) u72 72),Z830,Z830⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R Z6206 u44 44) u108 108),(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R u101 Z2732 101),Z7030,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z190 u72 72),Z3782,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z5098 u22 22) u56 56),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z2163,(R Z6622 u104 104),Z2163,Z2163⟩,⟨(R Z2910 u104 104),Z7161,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z510,Z4162,Z510,Z510⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5412 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2392,Z6759,Z2392,Z2392⟩,⟨(R u57 Z3111 57),(R Z7305 u77 77),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z689,(R (R (R Z4769 u8 8) u22 22) u72 72),Z689,Z689⟩,⟨(R u30 (R Z1521 u22 22) 30),(R Z5966 u77 77),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R u82 Z2574 82),Z6905,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3294,(R (R Z7473 u44 44) u108 108),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R Z7816 u104 104),(R u65 Z31 65)⟩,⟨(R u82 Z925 82),(R (R Z4876 u8 8) u72 72),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u101 Z1891 101),(R (R (R Z6268 u44 44) u77 77) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2790,(R (R Z7060 u77 77) u104 104),Z2790,Z2790⟩⟩,⟨⟨(R Z297 u72 72),Z3830,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u21 Z1160 21),(R Z5144 u56 56),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z2285 37),(R (R Z6641 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2941 121),(R Z7184 u77 77),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z565,(R Z4454 u56 56),Z565,Z565⟩,⟨(R u91 Z1384 91),(R Z5493 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2429 u103 103),(R (R Z6786 u44 44) u108 108),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3172,(R (R Z7372 u77 77) u104 104),Z3172,Z3172⟩⟩,⟨⟨Z729,(R (R (R Z4789 u8 8) u36 36) u72 72),Z729,Z729⟩,⟨(R u91 Z1585 91),Z6034,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2618 u35 35),(R Z6928 u77 77),(R Z2618 u35 35),(R Z2618 u35 35)⟩,⟨Z3315,Z7646,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3663,(R (R Z7832 u44 44) u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u91 Z971 91),Z4909,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1962 37),(R Z6462 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2821,Z7081,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1198 u85 85),Z5175,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2336,Z6666,Z2336,Z2336⟩,⟨(R u121 Z2975 121),Z7255,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4718 u56 56),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1403 27),Z5656,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2458 u44 44),(R (R Z6864 u44 44) u108 108),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3211,(R Z7388 u77 77),Z3211,Z3211⟩⟩,⟨⟨(R Z773 u77 77),(R (R (R (R Z4809 u8 8) u22 22) u56 56) u72 72),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1631,Z6088,Z1631,Z1631⟩,⟨Z2675,Z6976,Z2675,Z2675⟩,⟨Z3372,(R (R Z7672 u44 44) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3742,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1021,Z5071,Z1021,Z1021⟩,⟨(R u121 Z2106 121),Z6486,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2856 u103 103),(R (R (R Z7145 u44 44) u104 104) u108 108),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z488,(R (R Z4018 u8 8) u72 72),Z488,Z488⟩,⟨Z1242,(R Z5215 u22 22),Z1242,Z1242⟩,⟨Z2366,Z6727,Z2366,Z2366⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7281,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z673,(R (R Z4751 u8 8) u72 72),Z673,Z673⟩,⟨(R u21 Z1461 21),(R Z5848 u56 56),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u121 Z2529 121),Z6881,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3263,(R (R Z7446 u44 44) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4831 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6142 u44 44) u108 108),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2695,(R Z7014 u104 104),Z2695,Z2695⟩,⟨Z3432,(R (R Z7749 u44 44) u108 108),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3522,(R (R (R Z7802 u44 44) u104 104) u108 108),(R u1 Z16 1)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u99 Z1847 99),Z6222,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2748 u85 85),Z7036,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3799,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5116,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z2167 u108 108),(R Z6628 u104 104),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z2928 57),Z7165,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u27 Z524 27),Z4182,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u82 Z1348 82),(R (R Z5427 u22 22) u56 56),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2404,(R Z6767 u77 77),Z2404,Z2404⟩,⟨(R u121 Z3132 121),(R Z7338 u77 77),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z710,(R (R Z4775 u8 8) u72 72),Z710,Z710⟩,⟨(R u27 Z1554 27),(R Z5998 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u82 Z2580 82),Z6911,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3303,Z7477,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3602,(R (R Z7820 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u82 Z930 82),(R (R Z4886 u8 8) u72 72),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u101 Z1902 101),(R Z6280 u77 77),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2794,(R Z7064 u77 77),Z2794,Z2794⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3854,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1168,(R Z5151 u36 36),Z1168,Z1168⟩,⟨(R u37 Z2296 37),(R (R Z6645 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2945 121),(R (R Z7195 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z579,Z4526,Z579,Z579⟩,⟨(R u91 Z1389 91),(R (R Z5505 u22 22) u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2434 u103 103),Z6791,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3186,(R (R Z7376 u77 77) u104 104),Z3186,Z3186⟩⟩,⟨⟨Z738,(R (R (R Z4795 u8 8) u56 56) u72 72),Z738,Z738⟩,⟨(R u91 Z1592 91),Z6044,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2627,Z6934,Z2627,Z2627⟩,⟨Z3321,Z7650,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3689,Z7836,(R u1 Z89 1)⟩,⟨(R u91 Z980 91),(R Z4954 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z6467 u44 44) u108 108),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2831 u56 56),Z7112,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z459,(R (R Z3895 u8 8) u72 72),Z459,Z459⟩,⟨Z1206,(R Z5179 u56 56),Z1206,Z1206⟩,⟨Z2345,Z6696,Z2345,Z2345⟩,⟨(R u121 Z2979 121),(R Z7267 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4733 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1423 91),(R Z5703 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2477,(R (R Z6868 u44 44) u108 108),Z2477,Z2477⟩,⟨Z3234,(R Z7392 u77 77),Z3234,Z3234⟩⟩,⟨⟨Z778,(R (R Z4814 u8 8) u72 72),Z778,Z778⟩,⟨Z1649,Z6098,Z1649,Z1649⟩,⟨Z2680,Z6980,Z2680,Z2680⟩,⟨Z3378,Z7678,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3749,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u82 Z1027 82),Z5081,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z2122,Z6548,Z2122,Z2122⟩,⟨Z2887,(R Z7149 u104 104),Z2887,Z2887⟩⟩,⟨⟨Z495,(R (R (R Z4034 u8 8) u56 56) u72 72),Z495,Z495⟩,⟨(R Z1250 u72 72),(R Z5303 u56 56),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2371,(R Z6732 u77 77),Z2371,Z2371⟩,⟨(R Z3075 u44 44),Z7285,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u30 Z677 30),(R (R Z4755 u8 8) u72 72),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z5863 u56 56),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2547,Z6886,Z2547,Z2547⟩,⟨Z3268,Z7452,Z3268,Z3268⟩⟩,⟨⟨Z809,(R (R Z4838 u8 8) u72 72),Z809,Z809⟩,⟨Z1751,Z6148,Z1751,Z1751⟩,⟨Z2699,(R (R Z7018 u44 44) u108 108),Z2699,Z2699⟩,⟨Z3443,(R (R Z7753 u44 44) u108 108),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R Z7806 u104 104),(R u65 Z20 65)⟩,⟨(R u82 Z913 82),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6247 u77 77),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z7046 u44 44) u108 108),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3814,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u82 Z1140 82),Z5131,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R Z2195 u35 35) u44 44),(R (R Z6632 u44 44) u108 108),(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,⟨(R u121 Z2932 121),Z7169,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4322 u22 22),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1365 27),(R Z5443 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2412,(R Z6773 u77 77),Z2412,Z2412⟩,⟨(R u121 Z3142 121),(R (R (R Z7355 u44 44) u77 77) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z719 u77 77),(R (R Z4781 u8 8) u72 72),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u27 Z1564 27),Z6008,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2584,Z6916,Z2584,Z2584⟩,⟨Z3307,Z7481,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R (R Z7824 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u82 Z934 82),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u101 Z1937 101),Z6310,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2799,Z7070,Z2799,Z2799⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3861,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1182,(R Z5155 u36 36),Z1182,Z1182⟩,⟨(R u101 Z2310 101),(R (R Z6649 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2949 57),Z7199,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z592,Z4550,Z592,Z592⟩,⟨(R u91 Z1393 91),Z5591,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2439,Z6843,Z2439,Z2439⟩,⟨Z3196,(R (R (R Z7380 u44 44) u77 77) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z757,(R (R (R Z4800 u8 8) u22 22) u72 72),Z757,Z757⟩,⟨Z1603,(R (R Z6073 u44 44) u108 108),Z1603,Z1603⟩,⟨Z2642,Z6941,Z2642,Z2642⟩,⟨Z3337,(R Z7663 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3694,Z7843,(R u1 Z100 1)⟩,⟨Z995,(R Z4998 u56 56),Z995,Z995⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6471,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2837,Z7116,Z2837,Z2837⟩⟩,⟨⟨Z475,(R (R Z3986 u8 8) u72 72),Z475,Z475⟩,⟨Z1228,Z5184,Z1228,Z1228⟩,⟨(R Z2353 u38 38),Z6714,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z2998,(R (R Z7273 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z630,(R (R Z4737 u8 8) u72 72),Z630,Z630⟩,⟨(R u91 Z1427 91),(R Z5748 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6872,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3247,Z7424,Z3247,Z3247⟩⟩,⟨⟨Z787,(R (R Z4821 u8 8) u72 72),Z787,Z787⟩,⟨(R Z1653 u94 94),(R Z6106 u77 77),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2685,Z6997,Z2685,Z2685⟩,⟨Z3385,(R (R (R Z7741 u44 44) u104 104) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z175,Z3757,Z175,Z175⟩,⟨(R u82 Z1031 82),Z5085,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2137,(R (R (R Z6601 u44 44) u104 104) u108 108),Z2137,Z2137⟩,⟨Z2894,(R (R Z7153 u44 44) u108 108),Z2894,Z2894⟩⟩,⟨⟨Z499,(R (R Z4046 u8 8) u72 72),Z499,Z499⟩,⟨Z1254,(R Z5353 u36 36),Z1254,Z1254⟩,⟨Z2377,Z6742,Z2377,Z2377⟩,⟨Z3093,(R Z7295 u77 77),Z3093,Z3093⟩⟩,⟨⟨(R u30 Z681 30),(R (R Z4759 u8 8) u72 72),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 Z1504 30),(R Z5871 u56 56),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2563 u18 18),(R (R Z6894 u44 44) u108 108),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3276,(R Z7464 u104 104),Z3276,Z3276⟩⟩,⟨⟨Z819,(R (R (R Z4845 u8 8) u56 56) u72 72),Z819,Z819⟩,⟨(R Z1761 u97 97),Z6155,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u37 Z2708 37),Z7022,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3463,Z7759,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3508,Z7766,(R u1 Z5 1)⟩,⟨(R Z827 u72 72),(R (R Z4850 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u99 Z1801 99),(R Z6170 u77 77),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7027,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z187,Z3775,Z187,Z187⟩,⟨Z1040,(R Z5093 u22 22),Z1040,Z1040⟩,⟨Z2160,(R Z6614 u104 104),Z2160,Z2160⟩,⟨(R Z2906 u104 104),Z7158,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z507,(R Z4130 u22 22),Z507,Z507⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5401,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2382,(R Z6748 u77 77),Z2382,Z2382⟩,⟨(R Z3102 u108 108),(R Z7302 u77 77),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z686,(R (R Z4765 u8 8) u72 72),Z686,Z686⟩,⟨(R u30 Z1513 30),Z5960,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2570,Z6899,Z2570,Z2570⟩,⟨Z3291,(R (R Z7470 u44 44) u108 108),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3564,(R Z7812 u104 104),(R u65 Z26 65)⟩,⟨(R u82 Z921 82),(R (R Z4869 u8 8) u72 72),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u37 Z1883 37),(R (R (R Z6265 u44 44) u77 77) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2781,(R Z7053 u77 77),Z2781,Z2781⟩⟩,⟨⟨(R Z294 u72 72),Z3823,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 Z1152 21),Z5137,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2219 u108 108),(R (R Z6638 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2938 121),(R (R Z7180 u77 77) u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4374,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),(R Z5479 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2421,(R Z6778 u77 77),Z2421,Z2421⟩,⟨Z3155,(R Z7361 u77 77),Z3155,Z3155⟩⟩,⟨⟨Z724,(R (R Z4786 u8 8) u72 72),Z724,Z724⟩,⟨(R u27 Z1572 27),Z6018,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2594,(R (R (R Z6925 u44 44) u77 77) u108 108),Z2594,Z2594⟩,⟨Z3312,Z7486,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R (R Z7829 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u91 Z964 91),(R (R Z4901 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1957 u104 104),Z6328,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2804,Z7078,Z2804,Z2804⟩⟩,⟨⟨(R u1 Z411 1),Z3875,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1195 u85 85),Z5171,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2330,Z6660,Z2330,Z2330⟩,⟨(R u57 Z2955 57),Z7233,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z605,Z4666,Z605,Z605⟩,⟨(R u27 Z1399 27),Z5636,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2450,(R Z6861 u104 104),Z2450,Z2450⟩,⟨(R Z3208 u94 94),(R Z7385 u77 77),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z770,(R (R (R Z4806 u8 8) u22 22) u72 72),Z770,Z770⟩,⟨(R u30 Z1621 30),Z6084,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2662,Z6972,Z2662,Z2662⟩,⟨Z3355,(R (R Z7669 u44 44) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,Z7849,(R u65 Z125 65)⟩,⟨(R u82 Z1016 82),Z5065,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u121 Z2096 121),Z6478,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2850,Z7133,Z2850,Z2850⟩⟩,⟨⟨Z484,(R (R Z4006 u8 8) u72 72),Z484,Z484⟩,⟨Z1236,Z5191,Z1236,Z1236⟩,⟨Z2359,(R (R Z6724 u44 44) u108 108),Z2359,Z2359⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7278,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4746 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u30 (R u21 Z1449 21) 30),(R Z5839 u56 56),(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨(R u121 Z2516 121),Z6877,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3259,Z7430,Z3259,Z3259⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4826 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6130,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2691,(R Z7011 u104 104),Z2691,Z2691⟩,⟨Z3415,(R Z7746 u104 104),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3517,(R (R (R Z7799 u44 44) u104 104) u108 108),(R u1 Z10 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z4856 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R Z6207 u44 44) u108 108),(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R u101 Z2734 101),Z7031,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z191,Z3784,Z191,Z191⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5099 u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R Z2164 u108 108),(R Z6625 u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R Z2911 u104 104),Z7162,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z511,Z4170,Z511,Z511⟩,⟨Z1307,(R Z5413 u56 56),Z1307,Z1307⟩,⟨Z2398,Z6760,Z2398,Z2398⟩,⟨(R u57 Z3112 57),(R (R Z7335 u77 77) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u30 Z690 30),(R (R Z4772 u8 8) u72 72),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 (R Z1524 u22 22) 30),Z5982,(R u30 (R Z1524 u22 22) 30),(R u30 (R Z1524 u22 22) 30)⟩,⟨(R u82 Z2577 82),Z6907,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3297,Z7474,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3577,(R Z7817 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨(R u82 Z926 82),(R (R Z4882 u8 8) u72 72),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u101 Z1892 101),(R Z6270 u77 77),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2791,(R (R (R Z7061 u44 44) u77 77) u108 108),Z2791,Z2791⟩⟩,⟨⟨Z298,Z3835,Z298,Z298⟩,⟨(R u21 Z1162 21),Z5146,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z2290 37),(R (R Z6642 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2942 121),(R Z7185 u77 77),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z567,Z4470,Z567,Z567⟩,⟨(R u91 Z1385 91),(R Z5501 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2430 u103 103),Z6787,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u30 Z3173 30),(R (R Z7373 u77 77) u104 104),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z733,(R (R Z4792 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1586 91),(R Z6038 u77 77),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2621,(R Z6929 u77 77),Z2621,Z2621⟩,⟨Z3316,Z7647,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,Z7833,(R u65 Z70 65)⟩,⟨(R u91 Z973 91),Z4910,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1972 37),(R Z6463 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2827 u56 56),Z7108,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3884,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1199,Z5176,Z1199,Z1199⟩,⟨Z2339,Z6674,Z2339,Z2339⟩,⟨(R u121 Z2976 121),Z7256,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z614 u108 108),Z4722,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1404 27),(R Z5659 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2464,(R (R Z6865 u44 44) u108 108),Z2464,Z2464⟩,⟨Z3213,(R Z7389 u77 77),Z3213,Z3213⟩⟩,⟨⟨(R Z774 u77 77),(R (R (R Z4810 u8 8) u22 22) u72 72),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1640,Z6090,Z1640,Z1640⟩,⟨Z2676,Z6977,Z2676,Z2676⟩,⟨Z3373,Z7673,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3743,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1022,Z5072,Z1022,Z1022⟩,⟨(R u121 Z2109 121),(R Z6538 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2857 u103 103),(R Z7146 u104 104),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z489,(R (R Z4022 u8 8) u72 72),Z489,Z489⟩,⟨Z1245,(R Z5221 u22 22),Z1245,Z1245⟩,⟨Z2367,Z6728,Z2367,Z2367⟩,⟨Z3052,Z7282,Z3052,Z3052⟩⟩,⟨⟨(R u30 Z674 30),(R (R Z4752 u8 8) u72 72),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u21 Z1467 21),(R Z5849 u56 56),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u121 Z2532 121),Z6883,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3264,Z7447,Z3264,Z3264⟩⟩,⟨⟨Z804,(R (R Z4833 u8 8) u72 72),Z804,Z804⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6143 u44 44) u108 108),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2696,(R Z7015 u104 104),Z2696,Z2696⟩,⟨Z3437,(R (R Z7750 u44 44) u108 108),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,(R Z7803 u104 104),(R u1 Z17 1)⟩,⟨(R u65 Z872 65),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u99 Z1848 99),Z6226,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2753,(R Z7037 u77 77),Z2753,Z2753⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3810,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u82 Z1133 82),(R Z5123 u56 56),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R Z2169 u108 108),(R (R Z6629 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2929 57),Z7166,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4198,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1349,(R Z5431 u22 22),Z1349,Z1349⟩,⟨Z2406,(R Z6769 u77 77),Z2406,Z2406⟩,⟨(R u121 Z3136 121),(R Z7339 u77 77),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z712,(R (R Z4776 u8 8) u72 72),Z712,Z712⟩,⟨(R u27 Z1558 27),(R (R Z6001 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2581,Z6913,Z2581,Z2581⟩,⟨Z3304,Z7478,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3603,(R (R Z7821 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u82 Z931 82),(R (R Z4887 u8 8) u72 72),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u101 Z1903 101),(R Z6282 u77 77),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2795,(R Z7065 u77 77),Z2795,Z2795⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3858,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1173,(R Z5152 u36 36),Z1173,Z1173⟩,⟨Z2299,(R (R Z6646 u44 44) u108 108),Z2299,Z2299⟩,⟨Z2946,Z7196,Z2946,Z2946⟩⟩,⟨⟨(R Z587 u44 44),(R Z4538 u56 56),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1390 91),(R Z5538 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2435,(R (R Z6822 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3187,(R (R (R Z7377 u44 44) u77 77) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z739,(R (R Z4796 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1596 91),Z6054,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u99 Z2630 99),(R Z6938 u104 104),(R u99 Z2630 99),(R u99 Z2630 99)⟩,⟨Z3322,(R (R (R Z7660 u44 44) u104 104) u108 108),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,Z7838,(R u1 Z90 1)⟩,⟨(R u91 Z982 91),(R Z4960 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6468 u44 44) u108 108),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2833,Z7113,Z2833,Z2833⟩⟩,⟨⟨Z463,(R (R Z3974 u8 8) u72 72),Z463,Z463⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),Z5180,(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨Z2348,Z6700,Z2348,Z2348⟩,⟨(R u121 Z2980 121),(R Z7270 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z621,(R (R Z4734 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1424 91),(R Z5734 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6869,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3239,(R Z7393 u77 77),Z3239,Z3239⟩⟩,⟨⟨Z781,(R (R Z4815 u8 8) u72 72),Z781,Z781⟩,⟨Z1650,Z6100,Z1650,Z1650⟩,⟨Z2681,(R Z6993 u104 104),Z2681,Z2681⟩,⟨Z3380,Z7679,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3750,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u82 Z1028 82),Z5082,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z2126,Z6550,Z2126,Z2126⟩,⟨Z2889,(R Z7150 u104 104),Z2889,Z2889⟩⟩,⟨⟨Z496,(R (R (R Z4035 u8 8) u56 56) u72 72),Z496,Z496⟩,⟨(R Z1251 u72 72),(R (R Z5317 u22 22) u36 36),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2374,Z6733,Z2374,Z2374⟩,⟨(R Z3076 u44 44),Z7289,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z678,(R (R Z4756 u8 8) u72 72),Z678,Z678⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),(R Z5865 u56 56),(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2553,Z6889,Z2553,Z2553⟩,⟨Z3270,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3270,Z3270⟩⟩,⟨⟨Z810,(R (R (R Z4839 u8 8) u36 36) u72 72),Z810,Z810⟩,⟨Z1752,Z6150,Z1752,Z1752⟩,⟨Z2700,(R (R Z7019 u44 44) u108 108),Z2700,Z2700⟩,⟨Z3446,Z7754,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R Z7807 u104 104),(R u65 Z21 65)⟩,⟨(R u82 Z914 82),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u37 Z1878 37),(R Z6248 u77 77),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z7047,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3816,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R Z1145 u85 85) u94 94),Z5132,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u99 Z2207 99),(R (R Z6633 u44 44) u108 108),(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u121 Z2933 121),Z7170,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4326 u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1377 27),(R Z5452 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2414,(R Z6774 u77 77),Z2414,Z2414⟩,⟨(R u121 Z3143 121),(R Z7356 u77 77),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z720 u77 77) u94 94),(R (R Z4782 u8 8) u72 72),(R (R Z720 u77 77) u94 94),(R (R Z720 u77 77) u94 94)⟩,⟨(R u27 Z1565 27),Z6010,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u82 Z2585 82),(R Z6917 u77 77),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3308,Z7482,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R (R Z7825 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u82 Z935 82),(R (R Z4895 u8 8) u72 72),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u101 Z1938 101),(R (R Z6321 u44 44) u108 108),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2800,Z7072,Z2800,Z2800⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3862,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1183,Z5159,Z1183,Z1183⟩,⟨(R u101 Z2313 101),(R (R Z6650 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2950 57),Z7200,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z593,Z4594,Z593,Z593⟩,⟨Z1394,(R Z5594 u56 56),Z1394,Z1394⟩,⟨Z2443,Z6844,Z2443,Z2443⟩,⟨Z3198,(R (R (R Z7381 u44 44) u77 77) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z758,(R (R (R Z4801 u8 8) u22 22) u72 72),Z758,Z758⟩,⟨Z1606,(R (R Z6074 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2647,Z6942,Z2647,Z2647⟩,⟨Z3341,(R Z7664 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3696,Z7844,(R u65 Z115 65)⟩,⟨Z1006,Z5003,Z1006,Z1006⟩,⟨(R u57 Z2067 57),Z6472,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2839,(R Z7129 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z478,(R (R (R Z3990 u8 8) u22 22) u72 72),Z478,Z478⟩,⟨Z1229,(R Z5187 u56 56),Z1229,Z1229⟩,⟨(R Z2354 u38 38),(R Z6715 u77 77),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7274 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4739 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1428 91),(R Z5749 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6873,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3251,(R Z7426 u104 104),Z3251,Z3251⟩⟩,⟨⟨Z790,(R (R (R Z4822 u8 8) u56 56) u72 72),Z790,Z790⟩,⟨(R Z1654 u94 94),(R Z6107 u77 77),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2686,Z6999,Z2686,Z2686⟩,⟨Z3386,(R Z7742 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z176,Z3760,Z176,Z176⟩,⟨Z1032,(R Z5089 u22 22),Z1032,Z1032⟩,⟨(R Z2140 u44 44),(R (R (R Z6602 u44 44) u104 104) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2896,(R (R Z7154 u44 44) u108 108),Z2896,Z2896⟩⟩,⟨⟨Z500,Z4054,Z500,Z500⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5359 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2378,Z6743,Z2378,Z2378⟩,⟨Z3096,(R Z7297 u77 77),Z3096,Z3096⟩⟩,⟨⟨Z682,(R (R Z4761 u8 8) u72 72),Z682,Z682⟩,⟨(R u30 Z1506 30),Z5887,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2564 u18 18),Z6895,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3277,(R Z7466 u104 104),Z3277,Z3277⟩⟩,⟨⟨Z822,(R (R Z4846 u8 8) u72 72),Z822,Z822⟩,⟨(R Z1762 u97 97),Z6158,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7023,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3469,Z7760,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3509,Z7768,(R u1 Z6 1)⟩,⟨(R Z828 u72 72),(R (R Z4852 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u99 Z1811 99),Z6194,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7028,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R Z188 u72 72),Z3776,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 Z1053 21),(R Z5095 u22 22),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z2161,(R Z6616 u104 104),Z2161,Z2161⟩,⟨(R Z2908 u104 104),Z7159,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z508,(R Z4150 u36 36),Z508,Z508⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5404 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2388,Z6752,Z2388,Z2388⟩,⟨(R Z3103 u108 108),(R Z7303 u77 77),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u30 Z687 30),(R (R Z4766 u8 8) u72 72),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1516 30),Z5962,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u82 Z2571 82),(R Z6901 u77 77),(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3292,(R (R Z7471 u44 44) u108 108),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R Z7813 u104 104),(R u65 Z28 65)⟩,⟨(R u82 Z922 82),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u37 Z1885 37),(R (R (R Z6266 u44 44) u77 77) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2786,(R Z7056 u77 77),Z2786,Z2786⟩⟩,⟨⟨(R Z295 u72 72),Z3824,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1156,Z5139,Z1156,Z1156⟩,⟨Z2276,(R (R Z6639 u44 44) u108 108),Z2276,Z2276⟩,⟨(R u121 Z2939 121),(R (R (R Z7181 u44 44) u77 77) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4406 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1382 91),(R Z5481 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2424,Z6781,Z2424,Z2424⟩,⟨Z3158,(R (R (R (R Z7370 u44 44) u77 77) u104 104) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z726,(R (R Z4787 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1580 91),Z6022,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2615 u35 35),(R Z6926 u77 77),(R Z2615 u35 35),(R Z2615 u35 35)⟩,⟨Z3313,(R Z7644 u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3641,(R (R Z7830 u44 44) u108 108),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u91 Z967 91),(R (R Z4902 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1960 37),Z6454,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2805,Z7079,Z2805,Z2805⟩⟩,⟨⟨(R u1 Z417 1),Z3880,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1196 u85 85),Z5172,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2332,Z6662,Z2332,Z2332⟩,⟨(R u121 Z2973 121),(R Z7249 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z608,Z4670,Z608,Z608⟩,⟨(R u27 Z1400 27),(R Z5648 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2451,(R Z6862 u104 104),Z2451,Z2451⟩,⟨(R Z3209 u94 94),(R Z7386 u77 77),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z771 u77 77),(R (R (R Z4807 u8 8) u22 22) u72 72),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u30 Z1622 30),Z6085,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6974 u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3357,(R (R Z7670 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,Z7850,(R u65 Z126 65)⟩,⟨(R u82 Z1018 82),Z5066,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u121 Z2100 121),Z6481,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2853 u103 103),Z7135,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z485,(R (R (R Z4010 u8 8) u36 36) u72 72),Z485,Z485⟩,⟨Z1238,Z5192,Z1238,Z1238⟩,⟨Z2362,Z6725,Z2362,Z2362⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7279,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z671,(R (R (R Z4747 u8 8) u56 56) u72 72),Z671,Z671⟩,⟨(R u30 (R u21 Z1455 21) 30),(R Z5843 u56 56),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R u121 Z2523 121),Z6878,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3260,Z7431,Z3260,Z3260⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4827 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1712,(R Z6138 u104 104),Z1712,Z1712⟩,⟨Z2692,(R Z7012 u104 104),Z2692,Z2692⟩,⟨Z3417,(R Z7747 u104 104),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3519,(R (R (R Z7800 u44 44) u104 104) u108 108),(R u1 Z11 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z4857 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6214,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u101 Z2738 101),Z7033,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z192 u72 72),Z3786,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5100 u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R Z2165 u108 108),(R Z6626 u104 104),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 Z2916 57),Z7163,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4174 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1331 u18 18),Z5415,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2401,Z6761,Z2401,Z2401⟩,⟨(R u57 Z3117 57),(R (R (R Z7336 u44 44) u77 77) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u30 Z691 30),(R (R Z4773 u8 8) u72 72),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 (R Z1525 u22 22) 30),Z5990,(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨Z2578,(R Z6909 u104 104),Z2578,Z2578⟩,⟨Z3299,Z7475,Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z35,Z3598,(R (R Z7818 u44 44) u108 108),Z35⟩,⟨(R u82 Z927 82),(R (R Z4884 u8 8) u72 72),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u101 Z1893 101),(R Z6272 u77 77),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2792,(R Z7062 u77 77),Z2792,Z2792⟩⟩,⟨⟨Z300,Z3839,Z300,Z300⟩,⟨(R u21 Z1164 21),(R Z5148 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2291 37),(R (R Z6643 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2943 121),(R Z7187 u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z570,Z4478,Z570,Z570⟩,⟨(R u91 Z1387 91),(R (R Z5503 u22 22) u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2432 u103 103),Z6788,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u30 Z3174 30),(R (R Z7374 u77 77) u104 104),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z735,(R (R Z4793 u8 8) u72 72),Z735,Z735⟩,⟨(R u91 Z1590 91),(R Z6040 u77 77),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u99 Z2623 99),(R Z6930 u77 77),(R u99 Z2623 99),(R u99 Z2623 99)⟩,⟨Z3317,Z7648,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3668,Z7834,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u91 Z977 91),(R Z4911 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1973 37),(R (R Z6465 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2829 u56 56),(R Z7110 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1200 u85 85),Z5177,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2341,Z6686,Z2341,Z2341⟩,⟨(R u121 Z2977 121),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4726,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1421 91),(R (R Z5668 u36 36) u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2465,(R (R Z6866 u44 44) u108 108),Z2465,Z2465⟩,⟨Z3219,(R Z7390 u77 77),Z3219,Z3219⟩⟩,⟨⟨(R Z776 u77 77),(R (R (R Z4811 u8 8) u22 22) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1641,Z6092,Z1641,Z1641⟩,⟨Z2677,Z6978,Z2677,Z2677⟩,⟨Z3375,Z7674,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3746,Z141,Z141⟩,⟨Z1025,(R Z5073 u22 22),Z1025,Z1025⟩,⟨(R Z2112 u97 97),(R Z6540 u104 104),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R Z2858 u103 103),(R Z7147 u104 104),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z491,(R (R Z4023 u8 8) u72 72),Z491,Z491⟩,⟨(R Z1248 u72 72),(R Z5264 u56 56),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2368,Z6729,Z2368,Z2368⟩,⟨(R Z3073 u44 44),Z7283,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z675,(R (R (R Z4753 u8 8) u22 22) u72 72),Z675,Z675⟩,⟨(R (R (R Z1494 u77 77) u85 85) u94 94),(R Z5853 u56 56),(R (R (R Z1494 u77 77) u85 85) u94 94),(R (R (R Z1494 u77 77) u85 85) u94 94)⟩,⟨(R Z2537 u97 97),Z6884,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3265,Z7448,Z3265,Z3265⟩⟩,⟨⟨Z806,(R (R (R Z4834 u8 8) u56 56) u72 72),Z806,Z806⟩,⟨(R Z1737 u38 38),(R (R Z6144 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2697,(R (R Z7016 u44 44) u108 108),Z2697,Z2697⟩,⟨Z3439,(R (R Z7751 u44 44) u108 108),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3525,(R Z7804 u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 Z910 82),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u99 Z1854 99),(R Z6245 u77 77),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2758,Z7041,Z2758,Z2758⟩⟩,⟨⟨Z247,Z3811,Z247,Z247⟩,⟨(R u82 Z1134 82),Z5125,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z2170,(R (R Z6630 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u121 Z2930 121),Z7167,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4210,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u82 Z1353 82),(R Z5432 u22 22),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2407,(R (R Z6771 u77 77) u104 104),Z2407,Z2407⟩,⟨(R u121 Z3137 121),(R Z7340 u77 77),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z715,(R (R Z4777 u8 8) u72 72),Z715,Z715⟩,⟨(R u27 Z1559 27),(R (R Z6002 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u82 Z2582 82),Z6914,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3305,Z7479,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R (R Z7822 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u82 Z932 82),(R (R Z4888 u8 8) u72 72),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u103 103),(R Z6286 u77 77),(R (R u101 (R Z1904 u97 97) 101) u103 103),(R (R u101 (R Z1904 u97 97) 101) u103 103)⟩,⟨Z2796,(R Z7066 u77 77),Z2796,Z2796⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3859,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1180,(R (R Z5153 u36 36) u56 56),Z1180,Z1180⟩,⟨(R u101 Z2304 101),(R (R Z6647 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2947 57),Z7197,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z588 u44 44),Z4542,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1391 91),(R Z5555 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2437,(R Z6840 u104 104),Z2437,Z2437⟩,⟨Z3192,(R (R (R Z7378 u44 44) u77 77) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z749,(R (R Z4797 u8 8) u72 72),Z749,Z749⟩,⟨(R u91 Z1597 91),Z6062,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u99 Z2632 99),(R (R Z6939 u44 44) u108 108),(R u99 Z2632 99),(R u99 Z2632 99)⟩,⟨Z3326,(R Z7661 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,Z7839,(R u1 Z91 1)⟩,⟨Z985,(R (R Z4962 u22 22) u56 56),Z985,Z985⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6469,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2834,Z7114,Z2834,Z2834⟩⟩,⟨⟨Z471,(R (R Z3978 u8 8) u72 72),Z471,Z471⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z5182,(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R Z2350 u38 38),Z6712,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2981 121),(R Z7271 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z622,(R (R Z4735 u8 8) u72 72),Z622,Z622⟩,⟨(R u91 Z1425 91),Z5736,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6870,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3245,(R Z7394 u77 77),Z3245,Z3245⟩⟩,⟨⟨Z783,(R (R Z4819 u8 8) u72 72),Z783,Z783⟩,⟨Z1651,Z6102,Z1651,Z1651⟩,⟨Z2682,(R (R Z6994 u44 44) u108 108),Z2682,Z2682⟩,⟨Z3382,Z7680,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3752,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u82 Z1029 82),Z5083,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2134,Z6554,Z2134,Z2134⟩,⟨Z2890,(R Z7151 u104 104),Z2890,Z2890⟩⟩,⟨⟨Z497,(R (R Z4038 u8 8) u72 72),Z497,Z497⟩,⟨(R Z1252 u72 72),(R (R Z5323 u22 22) u56 56),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2375,(R Z6740 u104 104),Z2375,Z2375⟩,⟨(R Z3077 u44 44),Z7290,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u30 Z679 30),(R (R Z4757 u8 8) u72 72),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u30 Z1501 30),(R Z5869 u56 56),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2558,Z6891,Z2558,Z2558⟩,⟨Z3271,(R Z7462 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z815,(R (R Z4840 u8 8) u72 72),Z815,Z815⟩,⟨(R Z1759 u97 97),Z6153,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u37 Z2703 37),(R (R Z7020 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3447,Z7755,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R Z7808 u104 104),(R u65 Z22 65)⟩,⟨(R u82 Z916 82),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u37 Z1879 37),(R Z6254 u77 77),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7048,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3817,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1148,(R Z5134 u56 56),Z1148,Z1148⟩,⟨Z2209,(R (R Z6634 u44 44) u108 108),Z2209,Z2209⟩,⟨(R u121 Z2934 121),Z7172,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4330 u22 22) u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1378 91),(R Z5462 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2415,(R Z6775 u77 77),Z2415,Z2415⟩,⟨(R u121 Z3144 121),(R Z7357 u77 77),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z721 u77 77) u94 94),(R (R Z4783 u8 8) u72 72),(R (R Z721 u77 77) u94 94),(R (R Z721 u77 77) u94 94)⟩,⟨(R u27 Z1566 27),Z6012,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u82 Z2586 82),(R Z6920 u77 77),(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3309,Z7483,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R (R Z7826 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u27 Z941 27),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1939 101),(R (R Z6322 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2801,(R (R Z7075 u44 44) u108 108),Z2801,Z2801⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3863,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1184,Z5162,Z1184,Z1184⟩,⟨(R u101 Z2316 101),Z6654,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2951 57),(R Z7230 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z596,Z4614,Z596,Z596⟩,⟨(R u27 Z1395 27),Z5599,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2444,Z6846,Z2444,Z2444⟩,⟨Z3201,(R (R (R Z7382 u44 44) u77 77) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z759,(R (R (R Z4802 u8 8) u22 22) u72 72),Z759,Z759⟩,⟨(R u30 Z1608 30),(R (R Z6076 u44 44) u108 108),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2649,Z6943,Z2649,Z2649⟩,⟨Z3351,(R Z7665 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,Z7845,(R u65 Z116 65)⟩,⟨Z1008,(R Z5008 u56 56),Z1008,Z1008⟩,⟨(R u57 Z2070 57),Z6473,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2841,(R (R Z7130 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z480,(R (R Z3994 u8 8) u72 72),Z480,Z480⟩,⟨Z1231,(R Z5188 u56 56),Z1231,Z1231⟩,⟨(R Z2355 u38 38),Z6716,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7275 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4740 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1429 91),(R (R Z5775 u36 36) u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2488,Z6874,Z2488,Z2488⟩,⟨Z3252,(R (R Z7427 u44 44) u108 108),Z3252,Z3252⟩⟩,⟨⟨Z793,(R (R Z4823 u8 8) u72 72),Z793,Z793⟩,⟨(R Z1655 u94 94),Z6110,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2687,Z7000,Z2687,Z2687⟩,⟨Z3388,(R Z7743 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z181,Z3762,Z181,Z181⟩,⟨Z1033,(R Z5090 u22 22),Z1033,Z1033⟩,⟨Z2148,(R (R (R Z6603 u44 44) u104 104) u108 108),Z2148,Z2148⟩,⟨Z2898,(R (R Z7155 u44 44) u108 108),Z2898,Z2898⟩⟩,⟨⟨Z501,Z4078,Z501,Z501⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5369 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2379,Z6745,Z2379,Z2379⟩,⟨(R Z3099 u108 108),(R (R Z7299 u77 77) u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u30 Z683 30),(R (R Z4762 u8 8) u72 72),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 Z1507 30),Z5930,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2565 u18 18),Z6896,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3280,(R Z7467 u104 104),Z3280,Z3280⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4847 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1763 u97 97),Z6162,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u37 Z2712 37),Z7024,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3470,Z7761,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3512,(R (R (R Z7797 u44 44) u104 104) u108 108),(R u1 Z7 1)⟩,⟨(R Z829 u72 72),(R (R Z4854 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R Z6205 u44 44) u108 108),(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R u101 Z2729 101),Z7029,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z189 u72 72),Z3780,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1055 21),(R Z5097 u22 22),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z2162,(R Z6618 u104 104),Z2162,Z2162⟩,⟨(R Z2909 u104 104),Z7160,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z509,Z4154,Z509,Z509⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5408 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2389,(R (R Z6757 u44 44) u108 108),Z2389,Z2389⟩,⟨(R u57 Z3106 57),(R Z7304 u77 77),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4767 u8 8) u72 72),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1519 30),(R Z5965 u77 77),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2573,Z6902,Z2573,Z2573⟩,⟨Z3293,(R (R Z7472 u44 44) u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R Z7814 u104 104),(R u65 Z29 65)⟩,⟨(R u82 Z924 82),(R (R Z4874 u8 8) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R (R Z6267 u44 44) u77 77) u108 108),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2788,(R Z7058 u77 77),Z2788,Z2788⟩⟩,⟨⟨(R Z296 u72 72),Z3825,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1158,Z5143,Z1158,Z1158⟩,⟨(R u37 Z2278 37),(R (R Z6640 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2940 121),(R Z7182 u77 77),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z560,Z4422,Z560,Z560⟩,⟨(R u91 Z1383 91),(R Z5487 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2427,(R Z6785 u104 104),Z2427,Z2427⟩,⟨(R u30 Z3167 30),(R (R Z7371 u77 77) u104 104),(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨Z728,(R (R Z4788 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1584 91),Z6030,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2616,(R Z6927 u77 77),Z2616,Z2616⟩,⟨Z3314,(R (R Z7645 u44 44) u108 108),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R (R Z7831 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u91 Z970 91),(R (R Z4903 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1961 37),(R Z6461 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2806,Z7080,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z424 1),Z3881,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1197 u85 85),(R Z5174 u56 56),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2335,Z6664,Z2335,Z2335⟩,⟨(R u121 Z2974 121),(R (R Z7250 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z612,(R Z4710 u56 56),Z612,Z612⟩,⟨(R u27 Z1402 27),(R Z5653 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2455,(R (R Z6863 u44 44) u108 108),Z2455,Z2455⟩,⟨(R Z3210 u94 94),(R Z7387 u77 77),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z772 u77 77),(R (R (R Z4808 u8 8) u22 22) u72 72),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1626,Z6086,Z1626,Z1626⟩,⟨Z2674,(R (R Z6975 u44 44) u108 108),Z2674,Z2674⟩,⟨Z3359,(R (R Z7671 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3739,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u82 Z1019 82),Z5067,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u121 Z2102 121),Z6483,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2855 u103 103),Z7136,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z486,(R (R Z4014 u8 8) u72 72),Z486,Z486⟩,⟨Z1240,(R Z5214 u22 22),Z1240,Z1240⟩,⟨Z2365,Z6726,Z2365,Z2365⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7280,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z672,(R (R Z4750 u8 8) u72 72),Z672,Z672⟩,⟨(R u30 (R u21 Z1456 21) 30),(R Z5847 u56 56),(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨(R u121 Z2525 121),Z6880,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3262,(R Z7445 u104 104),Z3262,Z3262⟩⟩,⟨⟨(R Z802 u8 8),(R (R (R Z4828 u8 8) u36 36) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6141 u44 44) u108 108),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2693,(R Z7013 u104 104),Z2693,Z2693⟩,⟨Z3420,(R (R Z7748 u44 44) u108 108),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u1 Z15 1)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z4858 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6218,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u101 Z2740 101),Z7034,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z193 u72 72),Z3789,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5115,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R Z2166 u108 108),(R Z6627 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2921 57),Z7164,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4178,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u82 Z1347 82),Z5417,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2403,Z6762,Z2403,Z2403⟩,⟨(R u57 Z3118 57),(R Z7337 u77 77),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z708,(R (R (R Z4774 u8 8) u36 36) u72 72),Z708,Z708⟩,⟨(R u30 (R Z1526 u22 22) 30),(R Z5997 u104 104),(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨Z2579,(R (R Z6910 u44 44) u108 108),Z2579,Z2579⟩,⟨Z3300,Z7476,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3599,(R (R Z7819 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u82 Z929 82),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u101 Z1901 101),(R Z6278 u77 77),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2793,(R Z7063 u77 77),Z2793,Z2793⟩⟩,⟨⟨Z317,Z3840,Z317,Z317⟩,⟨Z1167,(R Z5150 u36 36),Z1167,Z1167⟩,⟨(R u37 Z2294 37),(R (R Z6644 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2944 121),(R Z7194 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z576,Z4506,Z576,Z576⟩,⟨(R u91 Z1388 91),(R (R Z5504 u22 22) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2433 u103 103),Z6790,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u30 Z3178 30),(R (R Z7375 u77 77) u104 104),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z737,(R (R Z4794 u8 8) u72 72),Z737,Z737⟩,⟨(R u91 Z1591 91),Z6041,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u99 Z2626 99),(R Z6931 u77 77),(R u99 Z2626 99),(R u99 Z2626 99)⟩,⟨Z3319,Z7649,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3670,Z7835,Z88⟩,⟨(R u91 Z979 91),(R Z4948 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1974 37),(R (R Z6466 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2830 u56 56),(R (R Z7111 u44 44) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z455 u77 77),Z3891,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1201,Z5178,Z1201,Z1201⟩,⟨Z2342,Z6692,Z2342,Z2342⟩,⟨(R u121 Z2978 121),(R Z7266 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4730,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1422 91),Z5691,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2471,(R (R Z6867 u44 44) u108 108),Z2471,Z2471⟩,⟨Z3233,(R Z7391 u77 77),Z3233,Z3233⟩⟩,⟨⟨Z777,(R (R Z4813 u8 8) u72 72),Z777,Z777⟩,⟨Z1642,Z6094,Z1642,Z1642⟩,⟨Z2679,Z6979,Z2679,Z2679⟩,⟨Z3376,Z7675,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z155,Z3747,Z155,Z155⟩,⟨(R u82 Z1026 82),(R Z5078 u36 36),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z2117,(R (R Z6542 u44 44) u108 108),Z2117,Z2117⟩,⟨Z2886,(R Z7148 u104 104),Z2886,Z2886⟩⟩,⟨⟨Z492,(R (R Z4026 u8 8) u72 72),Z492,Z492⟩,⟨Z1249,(R (R Z5273 u36 36) u56 56),Z1249,Z1249⟩,⟨Z2369,Z6731,Z2369,Z2369⟩,⟨Z3074,Z7284,Z3074,Z3074⟩⟩,⟨⟨Z676,(R (R Z4754 u8 8) u72 72),Z676,Z676⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5857 u56 56),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2541,(R Z6885 u77 77),Z2541,Z2541⟩,⟨Z3267,Z7451,Z3267,Z3267⟩⟩,⟨⟨Z807,(R (R Z4836 u8 8) u72 72),Z807,Z807⟩,⟨Z1750,Z6146,Z1750,Z1750⟩,⟨Z2698,(R (R Z7017 u44 44) u108 108),Z2698,Z2698⟩,⟨Z3441,(R (R Z7752 u44 44) u108 108),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3539,(R Z7805 u104 104),(R u65 Z19 65)⟩,⟨(R u82 Z911 82),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1860,(R Z6246 u77 77),Z1860,Z1860⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7045 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3813,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1137,Z5127,Z1137,Z1137⟩,⟨(R Z2193 u44 44),(R (R Z6631 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2931 121),Z7168,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4226,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1356 u94 94),(R Z5441 u22 22),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2411,(R (R (R Z6772 u44 44) u77 77) u108 108),Z2411,Z2411⟩,⟨(R u121 Z3138 121),(R (R Z7354 u77 77) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z718 u77 77) u94 94),(R (R (R Z4780 u8 8) u56 56) u72 72),(R (R Z718 u77 77) u94 94),(R (R Z718 u77 77) u94 94)⟩,⟨(R u27 Z1560 27),Z6006,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u82 Z2583 82),Z6915,(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3306,Z7480,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R (R Z7823 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u82 Z933 82),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u101 Z1936 101),(R Z6288 u77 77),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2797,(R Z7067 u77 77),Z2797,Z2797⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3860,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1181,(R Z5154 u36 36),Z1181,Z1181⟩,⟨(R u101 Z2307 101),(R (R Z6648 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2948 57),Z7198,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z591 u44 44),Z4546,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1392 91),(R Z5583 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2438,(R (R Z6841 u44 44) u108 108),Z2438,Z2438⟩,⟨Z3195,(R (R (R Z7379 u44 44) u77 77) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z755,(R (R (R Z4799 u8 8) u22 22) u72 72),Z755,Z755⟩,⟨(R u91 Z1598 91),(R Z6070 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u99 Z2639 99),Z6940,(R u99 Z2639 99),(R u99 Z2639 99)⟩,⟨Z3327,(R Z7662 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3692,Z7840,(R u1 Z99 1)⟩,⟨Z989,Z4980,Z989,Z989⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6470,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2836,Z7115,Z2836,Z2836⟩⟩,⟨⟨Z472,(R (R Z3982 u8 8) u72 72),Z472,Z472⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R Z5183 u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R Z2351 u38 38),Z6713,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2982 121),(R (R Z7272 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z628,(R (R (R Z4736 u8 8) u22 22) u72 72),Z628,Z628⟩,⟨(R u91 Z1426 91),(R Z5747 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2485 u104 104),Z6871,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3246,(R Z7397 u77 77),Z3246,Z3246⟩⟩,⟨⟨Z784,(R (R Z4820 u8 8) u72 72),Z784,Z784⟩,⟨Z1652,(R Z6105 u77 77),Z1652,Z1652⟩,⟨Z2684,Z6996,Z2684,Z2684⟩,⟨Z3384,Z7685,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3756,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u82 Z1030 82),(R Z5084 u56 56),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2135,Z6562,Z2135,Z2135⟩,⟨Z2892,(R (R Z7152 u44 44) u108 108),Z2892,Z2892⟩⟩,⟨⟨Z498,(R (R Z4042 u8 8) u72 72),Z498,Z498⟩,⟨(R Z1253 u72 72),(R Z5348 u56 56),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2376,(R (R Z6741 u44 44) u108 108),Z2376,Z2376⟩,⟨Z3089,Z7291,Z3089,Z3089⟩⟩,⟨⟨Z680,(R (R (R Z4758 u8 8) u36 36) u72 72),Z680,Z680⟩,⟨(R u30 Z1503 30),(R Z5870 u56 56),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2562,(R Z6893 u104 104),Z2562,Z2562⟩,⟨Z3274,(R Z7463 u104 104),Z3274,Z3274⟩⟩,⟨⟨Z816,(R (R Z4842 u8 8) u72 72),Z816,Z816⟩,⟨(R Z1760 u97 97),Z6154,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u37 Z2706 37),(R (R Z7021 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3449,Z7757,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,(R Z7810 u104 104),(R u65 Z24 65)⟩,⟨(R u82 Z918 82),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u37 Z1880 37),(R Z6256 u77 77),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7049,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z290,Z3818,Z290,Z290⟩,⟨(R u21 Z1150 21),Z5135,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u99 Z2211 99),(R (R Z6636 u44 44) u108 108),(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u121 Z2935 121),(R Z7173 u77 77),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4354 u22 22) u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),(R (R Z5468 u22 22) u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2418,(R Z6776 u77 77),Z2418,Z2418⟩,⟨(R u121 Z3149 121),(R Z7358 u77 77),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R (R Z722 u77 77) u94 94),(R (R (R Z4784 u8 8) u22 22) u72 72),(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨(R u27 Z1570 27),Z6014,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u82 Z2587 82),(R Z6922 u77 77),(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3310,Z7484,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3635,(R (R Z7827 u44 44) u108 108),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u27 Z945 27),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1940 101),Z6325,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2802,Z7076,Z2802,Z2802⟩⟩,⟨⟨(R Z352 u103 103),Z3866,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1193,Z5163,Z1193,Z1193⟩,⟨(R Z2325 u77 77),Z6656,(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u57 Z2952 57),(R (R Z7231 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z602,(R Z4658 u56 56),Z602,Z602⟩,⟨(R u27 Z1396 27),Z5601,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2445,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2445,Z2445⟩,⟨(R Z3206 u94 94),(R Z7383 u77 77),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z760,(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),Z760,Z760⟩,⟨(R u30 Z1618 30),Z6078,(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨Z2651,Z6944,Z2651,Z2651⟩,⟨Z3352,(R (R Z7667 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3713,Z7846,(R u65 Z117 65)⟩,⟨(R Z1011 u18 18),(R (R Z5017 u36 36) u56 56),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u57 Z2074 57),Z6475,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2845,Z7131,Z2845,Z2845⟩⟩,⟨⟨Z481,(R (R Z3998 u8 8) u72 72),Z481,Z481⟩,⟨Z1232,(R Z5189 u56 56),Z1232,Z1232⟩,⟨Z2356,Z6721,Z2356,Z2356⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7276 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z642 u5 5),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1430 91),(R (R Z5779 u36 36) u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2490 57),Z6875,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3257,Z7428,Z3257,Z3257⟩⟩,⟨⟨Z796,(R (R Z4824 u8 8) u72 72),Z796,Z796⟩,⟨(R Z1656 u94 94),Z6122,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2688,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2688,Z2688⟩,⟨Z3390,(R Z7744 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z182,Z3763,Z182,Z182⟩,⟨Z1034,(R Z5091 u22 22),Z1034,Z1034⟩,⟨Z2150,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2150,Z2150⟩,⟨Z2900,(R (R Z7156 u44 44) u108 108),Z2900,Z2900⟩⟩,⟨⟨Z504,Z4094,Z504,Z504⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5378 u36 36) u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2380,Z6746,Z2380,Z2380⟩,⟨Z3100,(R (R (R Z7300 u44 44) u77 77) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z684,(R (R Z4763 u8 8) u72 72),Z684,Z684⟩,⟨(R u30 Z1510 30),Z5954,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2567 u18 18),Z6897,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3283,(R (R Z7468 u44 44) u108 108),Z3283,Z3283⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4848 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u99 Z1799 99),Z6166,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u37 Z2714 37),Z7025,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3472,Z7762,Z3472,Z3472⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38997 ok38997)
