import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s41596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171569856) (lf 8117504250012521594950) (lf 57349)) (node (lf 8265006124671624773784) (lf 954870336271843392) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819325103) (lf 6641602578033813061672) (lf 12819325103) (lf 12819325103)) (node (lf 1062977070778040484) (lf 8781641045777941495816) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 110512261243017) (lf 3375413) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 138548935098396) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925339) (lf 9150539925943575281722) (lf 1925339) (lf 1925339)) (node (lf 139104127639781) (lf 8707863078881247084556) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 2214797335) (lf 3473779) (lf 2214797335) (lf 2214797335)) (node (lf 532525) (lf 17047289982) (lf 532525) (lf 532525)) (node (lf 12691900407449786155032) (lf 806234503990509600) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 7852564533) (lf 129752707727386) (lf 7852564533) (lf 7852564533))) (node (node (lf 846764701413228684) (lf 1144021517937393688) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 138001528610971) (lf 6641539521041959993372) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202699579551) (lf 1153057309863182440) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224719085) (lf 8117414159328276348964) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335431) (lf 3293449) (lf 9445777909713082318918) (lf 1335431)) (node (lf 55528894308389) (lf 1117009268907638868) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691421857) (lf 954873083440300072) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266394278) (lf 6936669403027247153164) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 774704907278172292) (lf 3547567) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 368677) (lf 13423149096) (lf 368677) (lf 368677)) (node (lf 184724396580942) (lf 9150548947436481200212) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773452463) (lf 7674566188674247294990) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 32437673631771) (lf 3359103) (lf 32437673631771) (lf 32437673631771)) (node (lf 134702859460773) (lf 139654889193596) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846119067) (lf 990890335318802468) (lf 16846119067) (lf 16846119067)) (node (lf 2089207) (lf 8560289133987883630618) (lf 2089207) (lf 2089207))) (node (node (lf 86441664369572064459407374) (lf 1008913529384468508) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570860061) (lf 6641602571436743295004) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329633) (lf 84671522357256) (lf 70925010329633) (lf 70925010329633)) (node (lf 2089087) (lf 9445669804630327558180) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9463472261) (lf 3227925) (lf 9445804936808404729936) (lf 9463472261)) (node (lf 125906229502117) (lf 1144050654123114616) (lf 125906229502117) (lf 125906229502117)) (node (lf 1859779) (lf 9150611973642008690728) (lf 1859779) (lf 1859779)) (node (lf 128108608659657) (lf 7305649320498383061004) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1204243) (lf 3293521) (lf 1204243) (lf 1204243)) (node (lf 33538124849165) (lf 138550008840236) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241820755) (lf 1112473779751305228) (lf 6241820755) (lf 6241820755)) (node (lf 893033) (lf 140747018862606) (lf 893033) (lf 893033))) (node (node (lf 8043618172539877081226) (lf 13087653934) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564823) (lf 8412471985918548705304) (lf 1564823) (lf 1564823)) (node (lf 139103053766869) (lf 15570722920) (lf 139103053766869) (lf 139103053766869)) (node (lf 8523849851) (lf 8560136014899087638560) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191075032088930599054) (lf 1116999921246863400) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557187741) (lf 9297969746852769595420) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345490593) (lf 6936714436824497684488) (lf 141302345490593) (lf 141302345490593)) (node (lf 9408965512754617893054) (lf 8707755018878469062716) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208351879) (lf 3326241) (lf 11208351879) (lf 11208351879)) (node (lf 11342766215) (lf 136349643374616) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147913) (lf 8265105209906579554348) (lf 128106595147913) (lf 128106595147913)) (node (lf 893035) (lf 140746884644876) (lf 893035) (lf 893035))) (node (node (lf 10182981059645553180690) (lf 3318163) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 7449468943) (lf 136351925076026) (lf 7449468943) (lf 7449468943)) (node (lf 1108007568553951382) (lf 1112519959240359948) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023635) (lf 8117288053041151606810) (lf 2023635) (lf 2023635))) (node (node (lf 51129505521677) (lf 15436177510) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622761) (lf 8265006119719660945432) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451415) (lf 1153030368271532102) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926889492573) (lf 8560226086891635212320) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 87046201075363972919820312) (lf 1144021519413788718) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 7084401006900703232156) (lf 9150611967044938924060) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772475619) (lf 129751499767816) (lf 15772475619) (lf 15772475619)) (node (lf 8658034785) (lf 140751448047696) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 286727) (lf 3162371) (lf 8781587036667273412678) (lf 286727)) (node (lf 1335331) (lf 1026927930309902400) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 7822194198753371848744) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 8781695088973470040072) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793297612932) (lf 3522869) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 95668115193886) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465223) (lf 9298113881832055013440) (lf 5436465223) (lf 5436465223)) (node (lf 138554371817700) (lf 9445777877827245113356) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 204809) (lf 3408249) (lf 204809) (lf 204809)) (node (lf 483379) (lf 126458065109076) (lf 483379) (lf 483379)) (node (lf 6376104027) (lf 16577200160) (lf 6376104027) (lf 6376104027)) (node (lf 16712114357) (lf 8560181047596826542106) (lf 16712114357) (lf 16712114357))) (node (node (lf 990895282651873420) (lf 878294296783290396) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1126003273486450842) (lf 8264852999531353325596) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1144037465621446814) (lf 8117197971152999383048) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224653501) (lf 120957285662756) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597579) (lf 3244301) (lf 8191345275000580702288) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 1026943873429831776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728417) (lf 1117002670025932840) (lf 141300197728417) (lf 141300197728417)) (node (lf 1908841) (lf 8191048000041778364428) (lf 1908841) (lf 1908841))) (node (node (lf 774704907278172292) (lf 3260743) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4094009381) (lf 136350717116456) (lf 4094009381) (lf 4094009381)) (node (lf 1835217) (lf 9150621013826612281444) (lf 1835217) (lf 1835217)) (node (lf 139654017630382) (lf 6936714440123032567822) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10404369013426366930962) (lf 3539327) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1098979476296319140) (lf 7084252369413516525592) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332555767837) (lf 13289021510) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034793) (lf 6936714450018637217824) (lf 8658034793) (lf 8658034793))) (node (node (lf 122606352326811) (lf 1135014318951071772) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221912093) (lf 7895981168451274506268) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010313297) (lf 8191047997842755108872) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358985967) (lf 8781650068370359042084) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1105927) (lf 3195163) (lf 8707908158857985982556) (lf 1105927)) (node (lf 8412526040113757855906) (lf 86871619387416) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736546106338197510) (lf 8264952087519248678956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608430249) (lf 9445471633052583362572) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403111059) (lf 3227993) (lf 10403111059) (lf 10403111059)) (node (lf 130303739076749) (lf 116559910174766) (lf 130303739076749) (lf 130303739076749)) (node (lf 14765695186) (lf 12013633548) (lf 14765695186) (lf 14765695186)) (node (lf 1056873) (lf 8191291195521168441358) (lf 1056873) (lf 1056873))) (node (node (lf 33537319477275) (lf 13087752250) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023575) (lf 7895981166252251250712) (lf 2023575) (lf 2023575)) (node (lf 139103322218653) (lf 16577822828) (lf 139103322218653) (lf 139103322218653)) (node (lf 8255266875) (lf 120957017227296) (lf 8255266875) (lf 8255266875))) (node (node (lf 8191210140077751713934) (lf 878304193461829676) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021037) (lf 8265006121918684200988) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345375905) (lf 8707601867903835865096) (lf 141302345375905) (lf 141302345375905)) (node (lf 70927023841345) (lf 114362497499206) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745419399) (lf 92369446043676) (lf 11745419399) (lf 11745419399)) (node (lf 1044949476249747592) (lf 9371954890327439704108) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 9445624755439914237964) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080579607) (lf 3457381) (lf 2080579607) (lf 2080579607)) (node (lf 130854635823270) (lf 117660629778496) (lf 130854635823270) (lf 130854635823270)) (node (lf 6510272597) (lf 891811142040076302) (lf 6510272597) (lf 6510272597)) (node (lf 1859795) (lf 7305649328194964455450) (lf 1859795) (lf 1859795))) (node (node (lf 6241624093) (lf 16912572540) (lf 6241624093) (lf 6241624093)) (node (lf 12953526425) (lf 9371810764144247308312) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664186958) (lf 1044949474772582480) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 68726792364093) (lf 8191345248612301635616) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521357631641) (lf 1008913530995081268) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298010295745849426076) (lf 7822176178857304195102) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1876069) (lf 8560181037701221892104) (lf 1876069) (lf 1876069)) (node (lf 141304359002361) (lf 130856648556636) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 8707854103567829532742) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 1135012668542779456) (lf 11208532131) (lf 11208532131)) (node (lf 4362592289) (lf 9297933724652820332584) (lf 4362592289) (lf 4362592289)) (node (lf 131407277777123) (lf 5682236762817187397644) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1171595) (lf 3359035) (lf 1171595) (lf 1171595)) (node (lf 1044928033423917192) (lf 136350046027806) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6375989319) (lf 9150620994035402981440) (lf 6375989319) (lf 6375989319)) (node (lf 138554371768492) (lf 6051225688587089690638) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 88520954929289) (lf 3187075) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466531) (lf 136353804124246) (lf 1466531) (lf 1466531)) (node (lf 14967087323) (lf 1112503467907874848) (lf 14967087323) (lf 14967087323)) (node (lf 16443547861) (lf 8560226083593100328986) (lf 16443547861) (lf 16443547861))) (node (node (lf 18144022454287) (lf 878300893853155356) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222026797) (lf 6862945485923151052828) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690051153) (lf 6936615357632695353352) (lf 53332690051153) (lf 53332690051153)) (node (lf 139104664395965) (lf 130852890460196) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 8560289163674697580624) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 1144037463741677664) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602264933595545760) (lf 8265096200508301541416) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121032807) (lf 6936696424625011425292) (lf 8121032807) (lf 8121032807))) (node (node (lf 1216014783430647814) (lf 3244363) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 7315365933) (lf 98967589650476) (lf 7315365933) (lf 7315365933)) (node (lf 14698586323) (lf 12013600776) (lf 14698586323) (lf 14698586323)) (node (lf 7449976913) (lf 103363622961166) (lf 7449976913) (lf 7449976913))) (node (node (lf 120407194837147) (lf 10604339230) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564857) (lf 9150287705672744402968) (lf 1564857) (lf 1564857)) (node (lf 12839366271999406669852) (lf 13960110160) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 136905641238713) (lf 8191093047033168429088) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 122606352326799) (lf 878297596123529256) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570810925) (lf 9371720694350722990108) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510223393) (lf 6936696422425988169736) (lf 6510223393) (lf 6510223393)) (node (lf 141304358756543) (lf 120958896275516) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4764803079) (lf 3326235) (lf 8781713150650979549278) (lf 4764803079)) (node (lf 8412526040113757855876) (lf 98966247473176) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007083520135) (lf 9297996777246626889772) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835670185) (lf 8560136003903971360780) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3556974611) (lf 3244381) (lf 3556974611) (lf 3556974611)) (node (lf 129753983254668) (lf 105565196386356) (lf 129753983254668) (lf 129753983254668)) (node (lf 16376365269) (lf 936847138179645452) (lf 16376365269) (lf 16376365269)) (node (lf 1007733) (lf 8560280120191559106574) (lf 1007733) (lf 1007733))) (node (node (lf 6241361947) (lf 1638595) (lf 6241361947) (lf 6241361947)) (node (lf 3825639465) (lf 9371720692151699734552) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232520860) (lf 17181335680) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980598971) (lf 130852622024736) (lf 16980598971) (lf 16980598971))) (node (node (lf 53328528793629) (lf 1116999921515298860) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472885) (lf 1117002669220626460) (lf 139101174472885) (lf 139101174472885)) (node (lf 9445746397716005126304) (lf 8117414143935113560072) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658083905) (lf 129755660517446) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1188972292462395396) (lf 3244331) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1384489) (lf 102265050841116) (lf 1384489) (lf 1384489)) (node (lf 745551) (lf 7084387492795500675124) (lf 745551) (lf 745551)) (node (lf 16846282987) (lf 8781587004781436207116) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429659287) (lf 3309933) (lf 14429659287) (lf 14429659287)) (node (lf 3154485289) (lf 136352327729216) (lf 3154485289) (lf 3154485289)) (node (lf 6510272537) (lf 1071955127135223822) (lf 6510272537) (lf 6510272537)) (node (lf 2007157) (lf 8117414153830718210074) (lf 2007157) (lf 2007157))) (node (node (lf 121506840682651) (lf 878294296514854936) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622809) (lf 9150539907251877609496) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195735) (lf 1112519963803762768) (lf 123710025195735) (lf 123710025195735)) (node (lf 114852675792889672121417788) (lf 9445723845626832846880) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 123705863954585) (lf 1135014320561684532) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523358271) (lf 7895981169550786134046) (lf 8523358271) (lf 8523358271)) (node (lf 130307766132963) (lf 8191291192222633558024) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358969537) (lf 130856782774366) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 8707863110767084290118) (lf 1335429)) (node (lf 1351717) (lf 136352864755832) (lf 1351717) (lf 1351717)) (node (lf 70922862567457) (lf 900822191330246696) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108608413863) (lf 8117206980551277395980) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 147337511018500) (lf 3277117) (lf 147337511018500) (lf 147337511018500)) (node (lf 1342130966160048162) (lf 95668786282536) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 6375989263) (lf 1135030264822464608) (lf 6375989263) (lf 6375989263)) (node (lf 8523735087) (lf 8559982882616152113166) (lf 8523735087) (lf 8523735087))) (node (node (lf 101165338640520) (lf 3416479) (lf 101165338640520) (lf 101165338640520)) (node (lf 7852171301) (lf 139653010145376) (lf 7852171301) (lf 7852171301)) (node (lf 14967070931) (lf 12013830180) (lf 14967070931) (lf 14967070931)) (node (lf 991351) (lf 8191345245313766752282) (lf 991351) (lf 991351))) (node (node (lf 52229017165839) (lf 954848892238331932) (lf 52229017165839) (lf 52229017165839)) (node (lf 33539064504349) (lf 8264898035527627112476) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838175) (lf 8117206978352254140424) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513900345000124) (lf 8191246171619522560036) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483101701) (lf 3293455) (lf 8781695128555888640080) (lf 2483101701)) (node (lf 125905692598437) (lf 1144039662764933220) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 9150548923247225389096) (lf 581699) (lf 581699)) (node (lf 7047258153) (lf 8191075021639542636556) (lf 7047258153) (lf 7047258153))) (node (node (lf 86871016292486) (lf 3178833) (lf 86871016292486) (lf 86871016292486)) (node (lf 7315234853) (lf 116559775957036) (lf 7315234853) (lf 7315234853)) (node (lf 14698569875) (lf 1112503466297262088) (lf 14698569875) (lf 14698569875)) (node (lf 8657952849) (lf 122055320911886) (lf 8657952849) (lf 8657952849))) (node (node (lf 6862900449933387776138) (lf 13087604776) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564851) (lf 8264852997332330070040) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441811996) (lf 16577691740) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153058410315284664) (lf 103364830920736) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606218076303) (lf 954870334661230632) (lf 122606218076303) (lf 122606218076303)) (node (lf 95509714830349899919622172) (lf 6862999529118679597084) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 141302345490653) (lf 8191075019440519381000) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099734106334) (lf 130854501072956) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10134560903) (lf 3211553) (lf 10134560903) (lf 10134560903)) (node (lf 6912598055) (lf 116558433779736) (lf 6912598055) (lf 6912598055)) (node (lf 1035937878814244998) (lf 954873083708735532) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117020816129196200) (lf 122055186694156) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5704687641) (lf 3162463) (lf 5704687641) (lf 5704687641)) (node (lf 385039) (lf 105565599039546) (lf 385039) (lf 385039)) (node (lf 122609976631447) (lf 999897532962947084) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007267) (lf 9445777878926756741134) (lf 2007267) (lf 2007267))) (node (node (lf 2214830093) (lf 15033524320) (lf 2214830093) (lf 2214830093)) (node (lf 3825541145) (lf 900818891721572376) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701911) (lf 1112510067527876678) (lf 69825498701911) (lf 69825498701911)) (node (lf 16846250171) (lf 8707755003485306273824) (lf 16846250171) (lf 16846250171))) (node (node (lf 35736342732825) (lf 954870335063883822) (lf 35736342732825) (lf 35736342732825)) (node (lf 103915996946589) (lf 9150593952646429409308) (lf 103915996946589) (lf 103915996946589)) (node (lf 7181475939) (lf 114358336749576) (lf 7181475939) (lf 7181475939)) (node (lf 70926889590849) (lf 122059750096976) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 110511187370119) (lf 3178801) (lf 110511187370119) (lf 110511187370119)) (node (lf 7046766629) (lf 117658213859356) (lf 7046766629) (lf 7046766629)) (node (lf 876635) (lf 9298023803242437673012) (lf 876635) (lf 876635)) (node (lf 7315693613) (lf 8707854071681992327180) (lf 7315693613) (lf 7315693613))) (node (node (lf 14429708439) (lf 3457393) (lf 14429708439) (lf 14429708439)) (node (lf 385065) (lf 14362935382) (lf 385065) (lf 385065)) (node (lf 8120868889) (lf 936847139119169562) (lf 8120868889) (lf 8120868889)) (node (lf 8121131061) (lf 114359544709146) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914654638221) (lf 1008913529116033048) (lf 103914654638221) (lf 103914654638221)) (node (lf 94905178124558541550665754) (lf 9150593950447406153752) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025162911) (lf 1062970466325332060) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224768189) (lf 8781713116566119088160) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 123708011454621) (lf 1008913531397734458) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575611) (lf 8265096195010743402526) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132901) (lf 9445669789237164769288) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304224555201) (lf 140753058660456) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 155653) (lf 1157564759124213952) (lf 8191291226307494019142) (lf 155653)) (node (lf 1008911880453079196) (lf 963877535526600768) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325087) (lf 6862963506918730334248) (lf 12819325087) (lf 12819325087)) (node (lf 1099005867797004452) (lf 8560289124092278980616) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 756688309476966532) (lf 3391797) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128104447402121) (lf 139648446742556) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794187) (lf 954873085050912832) (lf 1794187) (lf 1794187)) (node (lf 130307900350637) (lf 8781650055176219508748) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1677910025) (lf 3539315) (lf 1677910025) (lf 1677910025)) (node (lf 532521) (lf 117661971955796) (lf 532521) (lf 532521)) (node (lf 1549304248956272664) (lf 10737836064) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980582645) (lf 130852219371546) (lf 16980582645) (lf 16980582645))) (node (node (lf 990879889489084556) (lf 711654512359882780) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 855787295844221082) (lf 7084261378811794538524) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1144037465621479638) (lf 6051162634893771505672) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224719069) (lf 8707709969688055742500) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597575) (lf 3326217) (lf 8781713137456840015942) (lf 1597575)) (node (lf 55528894341157) (lf 1135023667417153620) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744801) (lf 1008916278968844328) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076843046387410583718) (lf 84671790792716) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 85771370446980) (lf 3162439) (lf 85771370446980) (lf 85771370446980)) (node (lf 499757) (lf 116559507521576) (lf 499757) (lf 499757)) (node (lf 15034097864) (lf 9150593983432754987092) (lf 15034097864) (lf 15034097864)) (node (lf 139654017663206) (lf 8117288046444081840142) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10404224882845128286226) (lf 3383707) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846777897163571364) (lf 5829873772398985314328) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9224371956933029675162) (lf 990882085961695268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023655) (lf 8781650062872800903194) (lf 2023655) (lf 2023655))) (node (node (lf 88521357615255) (lf 1116978478823964700) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221977645) (lf 6862963500321660567580) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321745) (lf 7305604282303086018568) (lf 6510321745) (lf 6510321745)) (node (lf 70927023726687) (lf 8191345250811324891172) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11074084997) (lf 3277077) (lf 8560289170271767347292) (lf 11074084997)) (node (lf 125905692565637) (lf 1144050657881211000) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 9150620980841263448104) (lf 1630279) (lf 1630279)) (node (lf 128108608659625) (lf 7674584201973245181964) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 188435) (lf 3342673) (lf 188435) (lf 188435)) (node (lf 59927477723149) (lf 139649520484396) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852499029) (lf 846775145632071692) (lf 7852499029) (lf 7852499029)) (node (lf 1056877) (lf 7674737325460087685134) (lf 1056877) (lf 1056877))) (node (node (lf 1286173) (lf 12080734260) (lf 1286173) (lf 1286173)) (node (lf 2023615) (lf 6420241640352802766872) (lf 2023615) (lf 2023615)) (node (lf 139103053766813) (lf 15570231400) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615723) (lf 8781496943784004911136) (lf 8389615723) (lf 8389615723))) (node (node (lf 8191210140627843104918) (lf 1135014319756378152) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472891) (lf 7084387479601361141788) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345474257) (lf 90169080578056) (lf 141302345474257) (lf 141302345474257)) (node (lf 2105473) (lf 8560280145480326545468) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 13355835527) (lf 13355835527)) (node (lf 15503532199) (lf 138548666662936) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035209) (lf 9150548925446248644652) (lf 128107132035209) (lf 128107132035209)) (node (lf 909419) (lf 7674737324360576057356) (lf 909419) (lf 909419))) (node (node (lf 10182981059645284696068) (lf 3342687) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 131403384938639) (lf 138550948364346) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108003719927611542) (lf 1153019920293822476) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056419) (lf 8191075029336124031002) (lf 2056419) (lf 2056419))) (node (node (lf 51131384602653) (lf 15436636262) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622745) (lf 8412580072309605793816) (lf 12416622745) (lf 12416622745)) (node (lf 52232641437727) (lf 990906279244038224) (lf 52232641437727) (lf 52232641437727)) (node (lf 70926889492541) (lf 8707800039481580060704) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10625756967207516225564) (lf 837768496066019380) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401697964) (lf 9150620974244193681436) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504007331) (lf 130851011411976) (lf 15504007331) (lf 15504007331)) (node (lf 8658034753) (lf 122060555403356) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 286739) (lf 3195139) (lf 9445669823322025230406) (lf 286739)) (node (lf 303139) (lf 1035935129564659776) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 8264916056523206393896) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616135) (lf 9445777875628221857800) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 900812294652502150) (lf 3359031) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128105521160329) (lf 105563719991326) (lf 128105521160329) (lf 128105521160329)) (node (lf 6376005711) (lf 9371900858127027437632) (lf 6376005711) (lf 6376005711)) (node (lf 130307833233580) (lf 9445795892225754628108) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 2214797321) (lf 3424633) (lf 2214797321) (lf 2214797321)) (node (lf 417811) (lf 136353669906516) (lf 417811) (lf 417811)) (node (lf 8255152219) (lf 936836688792412192) (lf 8255152219) (lf 8255152219)) (node (lf 16980549861) (lf 8707755000186771390490) (lf 16980549861) (lf 16980549861))) (node (node (lf 990895282853224588) (lf 774704907143184412) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1126004372998078618) (lf 9150296715071022415900) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1144036915530088606) (lf 5682236760618164142088) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224522429) (lf 122056797306916) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335443) (lf 3260685) (lf 8707854109065387671632) (lf 1335443)) (node (lf 95119098552483) (lf 1117015862219309152) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197695649) (lf 1135017068535447592) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047274597) (lf 8559982881516640485388) (lf 7047274597) (lf 7047274597))) (node (node (lf 1171471) (lf 3342663) (lf 1171471) (lf 1171471)) (node (lf 3020201997) (lf 138549740404776) (lf 3020201997) (lf 3020201997)) (node (lf 15034097864) (lf 806229004821676040) (lf 15034097864) (lf 15034097864)) (node (lf 1144045712696983726) (lf 90169483231246) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10404369013426501148690) (lf 13087473688) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1098981675319574692) (lf 7822122132363240767512) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 68725987057693) (lf 13288529990) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955258445950943288) (lf 90170691190816) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521357582479) (lf 1144000075715338268) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311917) (lf 8264916049926136627228) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555735073) (lf 8559982879317617229832) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358985951) (lf 9445804912619148918820) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1006706695) (lf 3244315) (lf 9445777921807710224476) (lf 1006706695)) (node (lf 8412490009117514285188) (lf 92369177608216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736550504384708614) (lf 9297969755648862617644) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835899593) (lf 103363488743436) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161207443) (lf 3277145) (lf 14161207443) (lf 14161207443)) (node (lf 130304812884109) (lf 117659421818926) (lf 130304812884109) (lf 130304812884109)) (node (lf 134155184283858) (lf 9396215820) (lf 134155184283858) (lf 134155184283858)) (node (lf 860241) (lf 8560226076996030562318) (lf 860241) (lf 860241))) (node (node (lf 51129505521691) (lf 12886040640) (lf 51129505521691) (lf 51129505521691)) (node (lf 9076653869361316282518) (lf 8264916047727113371672) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053717661) (lf 15973376110) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114833147) (lf 122056528871456) (lf 17114833147) (lf 17114833147))) (node (node (lf 1318945) (lf 878307491996762156) (lf 1318945) (lf 1318945)) (node (lf 139100906021021) (lf 9298023790048298139676) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564942032) (lf 8781388844198808289288) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8658083961) (lf 120959567364166) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 1122313) (lf 3309863) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 94568469331996) (lf 15503581351) (lf 15503581351)) (node (lf 127556839325832) (lf 900825490267832366) (lf 127556839325832) (lf 127556839325832)) (node (lf 15906726115) (lf 8117504218126684389388) (lf 15906726115) (lf 15906726115))) (node (node (lf 10268893331) (lf 3539301) (lf 10268893331) (lf 10268893331)) (node (lf 130853629116558) (lf 123158187999296) (lf 130853629116558) (lf 130853629116558)) (node (lf 8120885333) (lf 936847138313863182) (lf 8120885333) (lf 8120885333)) (node (lf 1859763) (lf 7674584209669826576410) (lf 1859763) (lf 1859763))) (node (node (lf 51131384569869) (lf 16913031292) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711688377) (lf 954873082366558232) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 1062963873282097232) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658419804) (lf 8560280130087163756576) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 106113677910173) (lf 1026927929504596020) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808193998979228) (lf 8264898036627138740254) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930430971941) (lf 8707754990291166740488) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304359002337) (lf 140752253354076) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 8781641079862801956934) (lf 1106053)) (node (lf 15235063971) (lf 1135014321366990912) (lf 15235063971) (lf 15235063971)) (node (lf 4362575929) (lf 6862972514117985091624) (lf 4362575929) (lf 4362575929)) (node (lf 128108608643271) (lf 5903597691702104670220) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1269899) (lf 3522875) (lf 1269899) (lf 1269899)) (node (lf 1044936279962468488) (lf 138549069316126) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7449731143) (lf 9298276011418640646208) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 6936669404126758780942) (lf 1957999) (lf 1957999))) (node (node (lf 101715631349897) (lf 3219847) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466515) (lf 139652339056726) (lf 1466515) (lf 1466515)) (node (lf 14832853203) (lf 1112511164489383968) (lf 14832853203) (lf 14832853203)) (node (lf 16443547829) (lf 8707800036183045177370) (lf 16443547829) (lf 16443547829))) (node (node (lf 52229017165851) (lf 837755301926486044) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026781) (lf 7084306414808068325404) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329693) (lf 78074452492296) (lf 70925010329693) (lf 70925010329693)) (node (lf 139104127525053) (lf 140748495257636) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1089541) (lf 3211535) (lf 8707863116264642429008) (lf 1089541)) (node (lf 125906229436579) (lf 1035953271707844708) (lf 125906229436579) (lf 125906229436579)) (node (lf 1153027620231151776) (lf 8412670153098246389800) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274537) (lf 87970325725196) (lf 7047274537) (lf 7047274537))) (node (node (lf 1216014783430770703) (lf 3260747) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 7315234829) (lf 102266124582956) (lf 7315234829) (lf 7315234829)) (node (lf 14295916691) (lf 16577003528) (lf 14295916691) (lf 14295916691)) (node (lf 909421) (lf 108861181181966) (lf 909421) (lf 909421))) (node (node (lf 120407060603027) (lf 13087522846) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515687) (lf 6346391613663047041048) (lf 1515687) (lf 1515687)) (node (lf 105181121531399715726983196) (lf 13959618640) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 141303956185273) (lf 8707601881097975398432) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122608365609119) (lf 810740296400142376) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570810909) (lf 6641611578635998052380) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838113) (lf 87970057289736) (lf 8657838113) (lf 8657838113)) (node (lf 140204578824415) (lf 122058407919676) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1543626759) (lf 3440927) (lf 1543626759) (lf 1543626759)) (node (lf 1368103) (lf 102264782405656) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 7896071249239915102252) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117020816129425608) (lf 108861046964236) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5704687635) (lf 3277149) (lf 5704687635) (lf 5704687635)) (node (lf 129754989961356) (lf 13423247412) (lf 129754989961356) (lf 129754989961356)) (node (lf 1761367) (lf 1112503466565697548) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 9445723835731228196878) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537051025421) (lf 14228217940) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639541) (lf 7084333434206809341976) (lf 8120639541) (lf 8120639541)) (node (lf 1135028616763703452) (lf 17181892736) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17114816747) (lf 140748226822176) (lf 17114816747) (lf 17114816747))) (node (node (lf 35736342749209) (lf 1135014320024813612) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557073053) (lf 1144024266984898588) (lf 106115557073053) (lf 106115557073053)) (node (lf 1153045214564843680) (lf 8560136001704948105224) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70927023611969) (lf 130855172161606) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 9740061028098481635332) (lf 3260715) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 2751782949) (lf 105563585773596) (lf 2751782949) (lf 2751782949)) (node (lf 876623) (lf 9297996781644673400884) (lf 876623) (lf 876623)) (node (lf 1126030764565946594) (lf 9445669791436188024844) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10671546515) (lf 3342701) (lf 10671546515) (lf 10671546515)) (node (lf 4362461229) (lf 138551351017536) (lf 4362461229) (lf 4362461229)) (node (lf 8120885273) (lf 12013748250) (lf 8120885273) (lf 8120885273)) (node (lf 8389599349) (lf 8560136011600552755226) (lf 8389599349) (lf 8389599349))) (node (node (lf 103914386186381) (lf 878297595049787416) (lf 103914386186381) (lf 103914386186381)) (node (lf 9150449853405299277976) (lf 8265105198911463276568) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862875) (lf 1153057308252569680) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852675792886373586534460) (lf 8781650066171335786528) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 123708011454623) (lf 1144021519816441908) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228341791) (lf 8264916051025648255006) (lf 4228341791) (lf 4228341791)) (node (lf 128108474425509) (lf 8560226073697495678984) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358772929) (lf 140752387571806) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 8781650087062056714310) (lf 1597573)) (node (lf 55528894275619) (lf 138551888470140) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362543137) (lf 7822257249148155150376) (lf 4362543137) (lf 4362543137)) (node (lf 131407143526599) (lf 8559928838321111941132) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 147337511141389) (lf 3309885) (lf 147337511141389) (lf 147337511141389)) (node (lf 1342130966965370924) (lf 98967321215016) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7449731087) (lf 1117018065336205412) (lf 7449731087) (lf 7449731087)) (node (lf 69826438291503) (lf 6051252710184853962766) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 828750302635278472) (lf 3441021) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 93091568025198314593337380) (lf 136354743648356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846151899) (lf 16577232932) (lf 16846151899) (lf 16846151899)) (node (lf 1040503) (lf 8560280126788628873242) (lf 1040503) (lf 1040503))) (node (node (lf 52228882915343) (lf 954870333855924252) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860085) (lf 8412471988117571960860) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338081) (lf 8190993954647226564616) (lf 6510338081) (lf 6510338081)) (node (lf 9445872513899808129212) (lf 8117504231320823922724) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 106501) (lf 3326223) (lf 9445777915210640457808) (lf 106501)) (node (lf 125906229469349) (lf 1117019164512288870) (lf 125906229469349) (lf 125906229469349)) (node (lf 811075) (lf 8412724196293774934056) (lf 811075) (lf 811075)) (node (lf 66527500738601) (lf 8560009903114404757516) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 95667109314694) (lf 3211601) (lf 95667109314694) (lf 95667109314694)) (node (lf 4094009357) (lf 123156845821996) (lf 4094009357) (lf 4094009357)) (node (lf 8043744303020015894674) (lf 999897532694511624) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1056879) (lf 127552879132686) (lf 1056879) (lf 1056879))) (node (node (lf 8043492070650799079562) (lf 11543863340) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1466535) (lf 9297870665461944008728) (lf 1466535) (lf 1466535)) (node (lf 123709890978005) (lf 14899634270) (lf 123709890978005) (lf 123709890978005)) (node (lf 1121531563521933496) (lf 7305757417884556427296) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122606218043535) (lf 1008913530189774888) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714830349899516968988) (lf 7084360458003596869660) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123710025212065) (lf 8560009900915381501960) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445881521099734106302) (lf 140750105870396) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11208302727) (lf 3244321) (lf 11208302727) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 117657945423896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575395639430) (lf 7896161321232462676012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117020815994978472) (lf 127552744914956) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5704687645) (lf 3211615) (lf 5704687645) (lf 5704687645)) (node (lf 909359) (lf 13423296570) (lf 909359) (lf 909359)) (node (lf 118211661586583) (lf 1112511163147206668) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007251) (lf 6936696432321592819738) (lf 2007251) (lf 2007251))) (node (node (lf 4093911069) (lf 15033983072) (lf 4093911069) (lf 4093911069)) (node (lf 8120639529) (lf 9150395792063801491480) (lf 8120639529) (lf 8120639529)) (node (lf 53332690001951) (lf 999907980940656710) (lf 53332690001951) (lf 53332690001951)) (node (lf 16846119099) (lf 8781541979780278698016) (lf 16846119099) (lf 16846119099))) (node (node (lf 53330676293657) (lf 1035935128356700206) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100905971885) (lf 9298167905236374257692) (lf 139100905971885) (lf 139100905971885)) (node (lf 106993846205060452603936802) (lf 120955406614536) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 8658067553) (lf 127557308317776) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 92919001325701) (lf 3211569) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112224777) (lf 123155772080156) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486246157188972610) (lf 954873084245606452) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8389500973) (lf 8781641047976964751372) (lf 8389500973) (lf 8389500973))) (node (node (lf 14429642887) (lf 3482023) (lf 14429642887) (lf 14429642887)) (node (lf 532527) (lf 15034024032) (lf 532527) (lf 532527)) (node (lf 8120967193) (lf 1112503467505221658) (lf 8120967193) (lf 8120967193)) (node (lf 8389566565) (lf 120956614574106) (lf 8389566565) (lf 8389566565))) (node (node (lf 121506840682637) (lf 1035935126880305176) (lf 121506840682637) (lf 121506840682637)) (node (lf 105016045559963) (lf 9298167903037351002136) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862815) (lf 1044957171353976926) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067180253) (lf 9445804910420125663264) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123708011454617) (lf 1135009370007896122) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575599) (lf 9150539910550412492830) (lf 12953575599) (lf 12953575599)) (node (lf 134705812644005) (lf 8191345235418162102280) (lf 134705812644005) (lf 134705812644005)) (node (lf 141303956119745) (lf 130857722298476) (lf 141303956119745) (lf 141303956119745)))))) (node (node (node (node (node (lf 286725) (lf 1157564758855778496) (lf 8560226107782356140102) (lf 286725)) (node (lf 1008911880453079192) (lf 1008911878976176192) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325179) (lf 7084324435803647606824) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260004) (lf 8707863076682223829000) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 900803497552822404) (lf 3424565) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101716168319113) (lf 92369580261406) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925259) (lf 1008916280579457088) (lf 1925259) (lf 1925259)) (node (lf 139104127639725) (lf 9445732841830971326476) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2214797321) (lf 3252619) (lf 2214797321) (lf 2214797321)) (node (lf 1369129474180087848) (lf 123159530176596) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1549304248956256280) (lf 12013797408) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16712114405) (lf 140747824168986) (lf 16712114405) (lf 16712114405))) (node (node (lf 990895282853224602) (lf 756690508633669660) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1126004373065261234) (lf 7822131141761518780444) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1008928926708973726) (lf 76974940848136) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224719037) (lf 108862657576996) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1204363) (lf 3178765) (lf 9445795924111591833670) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 1144030866671910996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557171361) (lf 1026930677478359080) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266164902) (lf 7674539165976971395084) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 94567463469188) (lf 3211591) (lf 94567463469188) (lf 94567463469188)) (node (lf 368653) (lf 123156577386536) (lf 368653) (lf 368653)) (node (lf 15034097864) (lf 9372081013107238862932) (lf 15034097864) (lf 15034097864)) (node (lf 131407344877742) (lf 8560009904213916385294) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10404368998033204142098) (lf 3408255) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9002857885867424759972) (lf 6641530511643681980440) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 12617932860) (lf 1810525) (lf 1810525)) (node (lf 2023639) (lf 9445777885523826507802) (lf 2023639) (lf 2023639))) (node (node (lf 88521357615247) (lf 1116999920441557020) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738221977629) (lf 7084324429206577840156) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838173) (lf 7674539163777948139528) (lf 8657838173) (lf 8657838173)) (node (lf 115457138711704186634747966) (lf 8707854084876131860516) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 11074117765) (lf 3326229) (lf 8781650099156684619868) (lf 11074117765)) (node (lf 125906229436549) (lf 1144052853146370172) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504854511682) (lf 6862999537914772619308) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835915977) (lf 8117306059743079727116) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 221203) (lf 3178841) (lf 221203) (lf 221203)) (node (lf 103915460010125) (lf 105564793733166) (lf 103915460010125) (lf 103915460010125)) (node (lf 761941) (lf 1112492471449255948) (lf 761941) (lf 761941)) (node (lf 893009) (lf 8191246159524894654478) (lf 893009) (lf 893009))) (node (node (lf 2214830107) (lf 13087703092) (lf 2214830107) (lf 2214830107)) (node (lf 1368215) (lf 900814493674995736) (lf 1368215) (lf 1368215)) (node (lf 139103322218709) (lf 16577790056) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 108862389141536) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140627843104910) (lf 1144021519011135528) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100906021045) (lf 9297996768450533867548) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890896033) (lf 7674584199774221926408) (lf 123709890896033) (lf 123709890896033)) (node (lf 70927023841401) (lf 8781641074365243818044) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13355901063) (lf 3227941) (lf 13355901063) (lf 13355901063)) (node (lf 11745419427) (lf 139648178307096) (lf 11745419427) (lf 11745419427)) (node (lf 127557309112518) (lf 9371909854331165917228) (lf 127557309112518) (lf 127557309112518)) (node (lf 876643) (lf 8117459182130410602508) (lf 876643) (lf 876643))) (node (node (lf 10182981059645553131524) (lf 3309923) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 131404458745999) (lf 13423345728) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568553853078) (lf 806234502782550030) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056403) (lf 8560009910810986151962) (lf 2056403) (lf 2056403))) (node (node (lf 4093878285) (lf 16644137080) (lf 4093878285) (lf 4093878285)) (node (lf 16711622837) (lf 9150449835259330035736) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 999913478498795600) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889361469) (lf 8781587015776552484896) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10625756967207516225560) (lf 878304193998700596) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9298023808194401697948) (lf 9298275991627431346204) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772442787) (lf 140746616209416) (lf 15772442787) (lf 15772442787)) (node (lf 70926620958785) (lf 127558113624156) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 548883) (lf 3227907) (lf 8191345269503022563398) (lf 548883)) (node (lf 319523) (lf 1116998270033264704) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 8486276985408123666472) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 8781713103371979554824) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 900812294652502148) (lf 3424567) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 828755251310133384) (lf 117658348077086) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449747535) (lf 8265105220901695832128) (lf 7449747535) (lf 7449747535)) (node (lf 138554371817644) (lf 9445804899425009385484) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 3825475609) (lf 3449251) (lf 3825475609) (lf 3825475609)) (node (lf 1482931) (lf 138552693194836) (lf 1482931) (lf 1482931)) (node (lf 6241869851) (lf 936847139521822752) (lf 6241869851) (lf 6241869851)) (node (lf 16980549845) (lf 8117504225823265783834) (lf 16980549845) (lf 16980549845))) (node (node (lf 1302559) (lf 878296495806578716) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 6346436651858344083484) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 5903597689503081414664) (lf 1843297) (lf 1843297)) (node (lf 139104664527069) (lf 127554355527716) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597587) (lf 3293453) (lf 8781641085360360095824) (lf 1597587)) (node (lf 125905424130211) (lf 1117015865977405536) (lf 125905424130211) (lf 125905424130211)) (node (lf 869299194305118368) (lf 1144024267790204968) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66527500755045) (lf 8781343810401557757964) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1215997190170861574) (lf 3162443) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 7315234853) (lf 139649252048936) (lf 7315234853) (lf 7315234853)) (node (lf 1728595) (lf 1112473779482869768) (lf 1728595) (lf 1728595)) (node (lf 7449976937) (lf 7674584203072756809742) (lf 7449976937) (lf 7449976937))) (node (node (lf 87421711769747) (lf 10470121500) (lf 87421711769747) (lf 87421711769747)) (node (lf 93696104730989123072213014) (lf 7895909108658213191704) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718556701) (lf 16577511494) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956283625) (lf 7674584212968361459744) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122606352326807) (lf 783713205909569566) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723839311901) (lf 8486276978811053899804) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313249) (lf 8781343808202534502408) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358887647) (lf 108864268189756) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1543577607) (lf 3277083) (lf 8707908159957497610334) (lf 1543577607)) (node (lf 8412526037914533249156) (lf 94568200896536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768159698950) (lf 7084387488397454164012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899561) (lf 7305757406889440149516) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161240211) (lf 3178845) (lf 14161240211) (lf 14161240211)) (node (lf 103365704188044) (lf 123156980039726) (lf 103365704188044) (lf 103365704188044)) (node (lf 16376307922) (lf 16577036300) (lf 16376307922) (lf 16376307922)) (node (lf 1056849) (lf 8707800029585975410702) (lf 1056849) (lf 1056849))) (node (node (lf 1946378253) (lf 13087801408) (lf 1946378253) (lf 1946378253)) (node (lf 1515577) (lf 9150359763266782461976) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520916) (lf 15972884590) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980599019) (lf 127554087092256) (lf 16980599019) (lf 16980599019))) (node (node (lf 18144022470681) (lf 1008900883859898412) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557138605) (lf 963880281889751068) (lf 106115557138605) (lf 106115557138605)) (node (lf 1013431976714698912) (lf 103363220307976) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70927023808609) (lf 122059079008326) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 9740061028098481635332) (lf 3162411) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15503515783) (lf 95667980976156) (lf 15503515783) (lf 15503515783)) (node (lf 127557309112456) (lf 8265006131814288850990) (lf 127557309112456) (lf 127557309112456)) (node (lf 16846266603) (lf 8191291194421656813580) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671562903) (lf 3408231) (lf 10671562903) (lf 10671562903)) (node (lf 130854635823246) (lf 125357211287616) (lf 130854635823246) (lf 130854635823246)) (node (lf 5839167513) (lf 1044933529370951694) (lf 5839167513) (lf 5839167513)) (node (lf 1728691) (lf 8117306067439661121562) (lf 1728691) (lf 1728691))) (node (node (lf 88521223397517) (lf 17047249022) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416524441) (lf 7896161310237346398232) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664186910) (lf 1112518864292118608) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 114852675792889672658419772) (lf 8707854082677108604960) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 123705863954589) (lf 1035935128759353396) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592315) (lf 6420241643651337650206) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418583777378) (lf 9445624753240890982408) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 141304359002305) (lf 127558247841886) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 9445723866517553774662) (lf 1138821)) (node (lf 15235080355) (lf 1144019867797536832) (lf 15235080355) (lf 15235080355)) (node (lf 4362575905) (lf 900815594260381736) (lf 4362575905) (lf 4362575905)) (node (lf 131407277777095) (lf 78074720927756) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155085) (lf 3178813) (lf 1155085) (lf 1155085)) (node (lf 1044936279962452104) (lf 139648580960286) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5302181903) (lf 1008922878186094676) (lf 5302181903) (lf 5302181903)) (node (lf 8523735143) (lf 84671925010446) (lf 8523735143) (lf 8523735143))) (node (node (lf 87971199107208) (lf 3375485) (lf 87971199107208) (lf 87971199107208)) (node (lf 1482805) (lf 136354475212896) (lf 1482805) (lf 1482805)) (node (lf 16846135515) (lf 1062947929088426016) (lf 16846135515) (lf 16846135515)) (node (lf 16443416757) (lf 8781587012478017601562) (lf 16443416757) (lf 16443416757))) (node (node (lf 18144022421519) (lf 878304192388087836) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311931) (lf 900812294920142876) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051105) (lf 7305550239107557474312) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872513900345131228) (lf 7674737337554715590692) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 872488965) (lf 3244303) (lf 8781650092559614853200) (lf 872488965)) (node (lf 99517413531813) (lf 1117018065000661092) (lf 99517413531813) (lf 99517413531813)) (node (lf 1153027620231119008) (lf 9150539916047970631720) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66527500754985) (lf 7674566187574735667212) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9961593105864873598982) (lf 3293515) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4094009381) (lf 105564659515436) (lf 4094009381) (lf 4094009381)) (node (lf 14698602707) (lf 1112497968739041288) (lf 14698602707) (lf 14698602707)) (node (lf 8657952873) (lf 114358739402766) (lf 8657952873) (lf 8657952873))) (node (node (lf 120409073885339) (lf 11275427880) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515671) (lf 7084261376612771282968) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861148) (lf 16577593424) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153058410315284712) (lf 8781388857392947822624) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 87421577519247) (lf 878300894658461736) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570745373) (lf 7084333436405832597532) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010214945) (lf 7674566185375712411656) (lf 70925010214945) (lf 70925010214945)) (node (lf 140204578824383) (lf 127555966140476) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4764852231) (lf 3522847) (lf 4764852231) (lf 4764852231)) (node (lf 2751782947) (lf 105563317338136) (lf 2751782947) (lf 2751782947)) (node (lf 1035945575462789314) (lf 8265006130714777223212) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1117020816129425576) (lf 114358605185036) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3557007385) (lf 3293533) (lf 3557007385) (lf 3557007385)) (node (lf 1062952877763625100) (lf 116560312827956) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6376054855) (lf 990890333708189708) (lf 6376054855) (lf 6376054855)) (node (lf 2023669) (lf 8707908115977032499214) (lf 2023669) (lf 2023669))) (node (node (lf 51129237069837) (lf 14228676692) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362543129) (lf 7822203197156533583896) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266232471708) (lf 936857586157355078) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17114816731) (lf 7674737335355692335136) (lf 17114816731) (lf 17114816731))) (node (node (lf 53328528793625) (lf 1144021519279570988) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472877) (lf 7896161312436369653788) (lf 139101174472877) (lf 139101174472877)) (node (lf 1153045214430625952) (lf 8781496930589865377800) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 8658067577) (lf 140750776959046) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1188972293469052932) (lf 3309867) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 2751782921) (lf 13423050780) (lf 2751782921) (lf 2751782921)) (node (lf 745539) (lf 7822284277342989189172) (lf 745539) (lf 745539)) (node (lf 1941613) (lf 8191345237617185357836) (lf 1941613) (lf 1941613))) (node (node (lf 14429642899) (lf 3285391) (lf 14429642899) (lf 14429642899)) (node (lf 385069) (lf 139650862661696) (lf 385069) (lf 385069)) (node (lf 8120967253) (lf 16577151002) (lf 8120967253) (lf 8120967253)) (node (lf 8121131109) (lf 8781496940485470027802) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506572230797) (lf 878307490654584856) (lf 121506572230797) (lf 121506572230797)) (node (lf 1531963) (lf 9150548914451132366872) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 999920075568562268) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224768237) (lf 9445732852826087604256) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 106113677893785) (lf 864793392365174842) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341883) (lf 9371720695450234617886) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681061) (lf 8707800026287440527368) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224751841) (lf 129757942218856) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 9445732873716808532038) (lf 1138823)) (node (lf 29140078370853) (lf 963886881576763476) (lf 29140078370853) (lf 29140078370853)) (node (lf 8657575969) (lf 900825489865179176) (lf 8657575969) (lf 8657575969)) (node (lf 131407143297191) (lf 9445372553860781031436) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1206988891270258692) (lf 3350935) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1342130966965354530) (lf 102265856147496) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1712209) (lf 1117019164847833190) (lf 1712209) (lf 1712209)) (node (lf 131407411994799) (lf 6936696425724523053070) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 101165808427144) (lf 3473789) (lf 101165808427144) (lf 101165808427144)) (node (lf 103916265447589) (lf 138555109113976) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070875) (lf 936847139790258212) (lf 14967070875) (lf 14967070875)) (node (lf 974951) (lf 8781641055673546145818) (lf 974951) (lf 974951))) (node (node (lf 86440483642843358226989070) (lf 963856091493089308) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 33539064438813) (lf 8486258964412544385052) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329681) (lf 8559928836122088685576) (lf 70925010329681) (lf 70925010329681)) (node (lf 9335178535360133824700) (lf 8191291207615796346916) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483134469) (lf 3178773) (lf 8781713142954398154832) (lf 2483134469)) (node (lf 125905424130181) (lf 1135043454868357240) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630403) (lf 9150593959243499175976) (lf 1630403) (lf 1630403)) (node (lf 8121032745) (lf 9445453618654073847820) (lf 8121032745) (lf 8121032745))) (node (node (lf 95668115988618) (lf 3244369) (lf 95668115988618) (lf 95668115988618)) (node (lf 7315365933) (lf 125355869110316) (lf 7315365933) (lf 7315365933)) (node (lf 1744981) (lf 1153019920025387016) (lf 1744981) (lf 1744981)) (node (lf 909393) (lf 129751902421006) (lf 909393) (lf 909393))) (node (node (lf 8043618172539944263818) (lf 13087637548) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1466519) (lf 7822176175558769311768) (lf 1466519) (lf 1466519)) (node (lf 139103322218715) (lf 16577708126) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410315186360) (lf 8117414157129253093408) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122608365592719) (lf 1026927928699289640) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557187765) (lf 900818891990007836) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345490641) (lf 8707583853505326350344) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445881521099733975230) (lf 8117459208518689669180) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13355786375) (lf 3277089) (lf 13355786375) (lf 13355786375)) (node (lf 11342766243) (lf 123155503644696) (lf 11342766243) (lf 11342766243)) (node (lf 128107132035271) (lf 8265096202707324796972) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 129751768203276) (lf 1925227) (lf 1925227))) (node (node (lf 10182836931263069306884) (lf 3244383) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 7449468943) (lf 116560715481146) (lf 7449468943) (lf 7449468943)) (node (lf 122609976533143) (lf 1044933529236733964) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007219) (lf 87971265249306) (lf 2007219) (lf 2007219))) (node (node (lf 6241394717) (lf 15301959780) (lf 6241394717) (lf 6241394717)) (node (lf 8120639513) (lf 900825488791437336) (lf 8120639513) (lf 8120639513)) (node (lf 53332689936415) (lf 1062958375723958342) (lf 53332689936415) (lf 53332689936415)) (node (lf 9372081034554964132026) (lf 8117504229121800667168) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10625612834976808796184) (lf 1116999921649516590) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100905971869) (lf 9371954881531346681884) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 122054918258696) (lf 15504023779) (lf 15504023779)) (node (lf 8658067521) (lf 129756331606096) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 110511187370117) (lf 3244337) (lf 110511187370117) (lf 110511187370117)) (node (lf 7046766601) (lf 125354795368476) (lf 7046766601) (lf 7046766601)) (node (lf 1794243) (lf 1008916279774150708) (lf 1794243) (lf 1794243)) (node (lf 68726792429613) (lf 9445723834631716569100) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7895918115861830975622) (lf 3359091) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362444841) (lf 16644636792) (lf 4362444841) (lf 4362444841)) (node (lf 1549304248956272724) (lf 990890334647713818) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8389566549) (lf 122056126218266) (lf 8389566549) (lf 8389566549))) (node (node (lf 121508719763613) (lf 1116999920173121560) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001528627387) (lf 9298275989428408090648) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202699612375) (lf 1153057309192093790) (lf 140202699612375) (lf 140202699612375)) (node (lf 139105067180221) (lf 103365099356196) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 864779649745649816) (lf 1144021520219095098) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575583) (lf 8412724190796216795166) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079461) (lf 8560280116893024223240) (lf 134706081079461) (lf 134706081079461)) (node (lf 1157564759124410592) (lf 140753327095916) (lf 1157564759124410592) (lf 1157564759124410592)))))) (node (node (node (node (node (lf 155655) (lf 1157563659344150720) (lf 8707800060372300988486) (lf 155655)) (node (lf 1008911880453062808) (lf 1008913531800387648) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12819226783) (lf 900814494748737576) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021611172) (lf 9445732839631948070920) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 900812293645844612) (lf 3473717) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128105521160357) (lf 94568603549726) (lf 128105521160357) (lf 128105521160357)) (node (lf 128657491771530) (lf 8265096213702441074752) (lf 128657491771530) (lf 128657491771530)) (node (lf 139104127590573) (lf 8707908114877520871436) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 270361) (lf 3375481) (lf 270361) (lf 270361)) (node (lf 434227) (lf 125358553464916) (lf 434227) (lf 434227)) (node (lf 1794139) (lf 10738393120) (lf 1794139) (lf 1794139)) (node (lf 16712114389) (lf 7674737332057157451802) (lf 16712114389) (lf 16712114389))) (node (node (lf 8117414157133615939724) (lf 756690503801831452) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227824150620029082) (lf 7895918118056491204636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144037465621479582) (lf 7674476113383164837896) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304224653533) (lf 114360215797796) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1335435) (lf 3195149) (lf 9445804931310846591046) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 1035945575126450262) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728441) (lf 1035937876733116456) (lf 141300197728441) (lf 141300197728441)) (node (lf 9076870067985174806694) (lf 8117261023746805940236) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 94568470126730) (lf 3227975) (lf 94568470126730) (lf 94568470126730)) (node (lf 892973) (lf 125355600674856) (lf 892973) (lf 892973)) (node (lf 1712328) (lf 9150593984532266614870) (lf 1712328) (lf 1712328)) (node (lf 139654017663150) (lf 8781370833098833657870) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10404369013426501156891) (lf 3441023) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1098981675520925874) (lf 6862891440528599253016) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725987057749) (lf 13288128563) (lf 68725987057749) (lf 68725987057749)) (node (lf 2039929) (lf 9445804907121590779930) (lf 2039929) (lf 2039929))) (node (node (lf 105014166282395) (lf 1134992877333479452) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311925) (lf 900814493943431196) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321697) (lf 8117261021547782684680) (lf 6510321697) (lf 6510321697)) (node (lf 115457138711704186634616894) (lf 8707863092075386617892) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 90169349832837) (lf 3162395) (lf 9445732885811436437596) (lf 90169349832837)) (node (lf 6641602578041397330052) (lf 85772107743256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027664488512300269574) (lf 7084360466799689891884) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835915945) (lf 8707601870102859120652) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812127763) (lf 3211609) (lf 1812127763) (lf 1812127763)) (node (lf 130304812884133) (lf 13423198254) (lf 130304812884133) (lf 130304812884133)) (node (lf 134155184283858) (lf 9395658764) (lf 134155184283858) (lf 134155184283858)) (node (lf 8657903697) (lf 8560181040999756775438) (lf 8657903697) (lf 8657903697))) (node (node (lf 18143888236557) (lf 12483387450) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023591) (lf 7822194189957278826520) (lf 2023591) (lf 2023591)) (node (lf 123709890928797) (lf 15839158380) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523833403) (lf 114359947362336) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843072142) (lf 878300894926897196) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399599773) (lf 7822284264148849655836) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345474209) (lf 8117306057544056471560) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658083965) (lf 8781695117560772362300) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 13356032135) (lf 3260709) (lf 13356032135) (lf 13356032135)) (node (lf 15503515811) (lf 86871887822876) (lf 15503515811) (lf 15503515811)) (node (lf 114362699792520) (lf 9150593961442522431532) (lf 114362699792520) (lf 114362699792520)) (node (lf 1007723) (lf 8560181039900245147660) (lf 1007723) (lf 1007723))) (node (node (lf 10182981059645553180676) (lf 3391845) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 104465350049934) (lf 116561118134336) (lf 104465350049934) (lf 104465350049934)) (node (lf 9076798001593970114710) (lf 12013649934) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056371) (lf 90170288537626) (lf 2056371) (lf 2056371))) (node (node (lf 6241361933) (lf 16644595832) (lf 6241361933) (lf 6241361933)) (node (lf 12953526441) (lf 9298023787849274884120) (lf 12953526441) (lf 12953526441)) (node (lf 69825364353055) (lf 1112511167710609488) (lf 69825364353055) (lf 69825364353055)) (node (lf 68727329235005) (lf 9445669802431304302624) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10625756967207516209176) (lf 878307492533633076) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808194401632412) (lf 6862945487022662680606) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8634112179769926238370) (lf 7674737322161552801800) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 8657838145) (lf 129757136912476) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 548899) (lf 3260675) (lf 8560280150977884684358) (lf 548899)) (node (lf 811043) (lf 1116999922857476160) (lf 811043) (lf 811043)) (node (lf 4362592317) (lf 9150359772062875484200) (lf 4362592317) (lf 4362592317)) (node (lf 108203214782563847118569510) (lf 9445804897225986129928) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1155211) (lf 3522871) (lf 1155211) (lf 1155211)) (node (lf 1044936279962468516) (lf 123155906297886) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436465167) (lf 9150593972437638709312) (lf 5436465167) (lf 5436465167)) (node (lf 1135037413930598572) (lf 5903651735997144842254) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3825410057) (lf 3473785) (lf 3825410057) (lf 3825410057)) (node (lf 1532083) (lf 123159664394326) (lf 1532083) (lf 1532083)) (node (lf 6376087579) (lf 936836691409895456) (lf 6376087579) (lf 6376087579)) (node (lf 16980549813) (lf 8191291202118238208026) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022454295) (lf 810733704162213916) (lf 18144022454295) (lf 18144022454295)) (node (lf 35738222026805) (lf 6420223628153316507676) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338141) (lf 6051171642093026263048) (lf 6510338141) (lf 6510338141)) (node (lf 139104664527037) (lf 129753378816036) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597603) (lf 3326221) (lf 9445723872015111913552) (lf 1597603)) (node (lf 99517413499043) (lf 1135030264486920288) (lf 99517413499043) (lf 99517413499043)) (node (lf 1153027620231151800) (lf 7896161319033439420456) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731273498665) (lf 9445426597056309575692) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1216014782356905990) (lf 3195211) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4094009357) (lf 95669054717996) (lf 4094009357) (lf 4094009357)) (node (lf 14430150867) (lf 846775145363636232) (lf 14430150867) (lf 14430150867)) (node (lf 8657952877) (lf 8191093037137563779086) (lf 8657952877) (lf 8657952877))) (node (node (lf 102815008792731) (lf 13087506460) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515699) (lf 8264843990133075312664) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861204) (lf 13959299123) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141303956283577) (lf 8117306070738196004896) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 105014166282383) (lf 864777999202385950) (lf 105014166282383) (lf 105014166282383)) (node (lf 33538661785629) (lf 9150359765465805717532) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657838161) (lf 9445426594857286320136) (lf 8657838161) (lf 8657838161)) (node (lf 141304358887615) (lf 114361826410556) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2617319431) (lf 3293467) (lf 9445777922907221852254) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 95667712540696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 8264979109117012951084) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474212521) (lf 8117414146134136815628) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 945853788618670227) (lf 3195229) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 129754989961380) (lf 102266661453876) (lf 129754989961380) (lf 129754989961380)) (node (lf 134155184283858) (lf 891811141905858572) (lf 134155184283858) (lf 134155184283858)) (node (lf 13577380159482921549904) (lf 8781587005880947834894) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 4093878299) (lf 1638539) (lf 4093878299) (lf 4093878299)) (node (lf 4362543157) (lf 9297933715856727310360) (lf 4362543157) (lf 4362543157)) (node (lf 1008927827197329564) (lf 16577839214) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980599003) (lf 129753110380576) (lf 16980599003) (lf 16980599003))) (node (node (lf 35736342749213) (lf 1026927928967725100) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557138589) (lf 1026930676673052700) (lf 106115557138589) (lf 106115557138589)) (node (lf 1153045214564941984) (lf 7305757404690416893960) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023808577) (lf 127556637229126) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1188963496369373188) (lf 3195179) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8486285992611741450374) (lf 98966515908636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 647235) (lf 9150593962542034059310) (lf 647235) (lf 647235)) (node (lf 16040943843) (lf 8560226075896518934540) (lf 16040943843) (lf 16040943843))) (node (node (lf 10268893319) (lf 3424615) (lf 10268893319) (lf 10268893319)) (node (lf 1071961176664227982) (lf 126456722931776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120967255) (lf 1062947927880466446) (lf 8120967255) (lf 8120967255)) (node (lf 9224480056518695862450) (lf 103364428267546) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103914654638235) (lf 878287699444989976) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622825) (lf 8265096191712208519192) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664121374) (lf 1071971072536854608) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658288700) (lf 8781641058972081029152) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 106113677910169) (lf 1116999922052169780) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592287) (lf 7084324430306089467934) (lf 4362592287) (lf 4362592287)) (node (lf 107598678076773038304280612) (lf 8117504215927661133832) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358969569) (lf 129757271130206) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 8560289158177139441734) (lf 1204357)) (node (lf 1017911383462019235) (lf 1144021520621748288) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8657575997) (lf 8264952085320225423400) (lf 8657575997) (lf 8657575997)) (node (lf 131407277777063) (lf 7674485122781442850828) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 147336437276676) (lf 3195197) (lf 147336437276676) (lf 147336437276676)) (node (lf 1342104577880981538) (lf 94569274638376) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7449862223) (lf 1117009269243183188) (lf 7449862223) (lf 7449862223)) (node (lf 7449927727) (lf 7674539167076483022862) (lf 7449927727) (lf 7449927727))) (node (node (lf 101165808427158) (lf 3391869) (lf 101165808427158) (lf 101165808427158)) (node (lf 4094074917) (lf 138553498501216) (lf 4094074917) (lf 4094074917)) (node (lf 14832853147) (lf 846775147242684452) (lf 14832853147) (lf 14832853147)) (node (lf 9298276040562678857908) (lf 9445669799132769419290) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 34636831121423) (lf 864776899690758172) (lf 34636831121423) (lf 34636831121423)) (node (lf 33539064504365) (lf 7822176177757792567324) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338129) (lf 7674485120582419595272) (lf 6510338129) (lf 6510338129)) (node (lf 9445872513900345131196) (lf 8117459195324550135844) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 73733) (lf 3260687) (lf 9445732879214366670928) (lf 73733)) (node (lf 95119098552453) (lf 1135032463510175844) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620096901280) (lf 8265105207707556298792) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 8121032805) (lf 8117288045344570212364) (lf 8121032805) (lf 8121032805))) (node (node (lf 96217938911367) (lf 3342667) (lf 96217938911367) (lf 96217938911367)) (node (lf 3020201997) (lf 13423181868) (lf 3020201997) (lf 3020201997)) (node (lf 14430134419) (lf 936847137911209992) (lf 14430134419) (lf 14430134419)) (node (lf 909417) (lf 120955809267726) (lf 909417) (lf 909417))) (node (node (lf 120407194820755) (lf 11274838056) (lf 120407194820755) (lf 120407194820755)) (node (lf 2023609) (lf 7822131139562495524888) (lf 2023609) (lf 2023609)) (node (lf 12839492372788973043740) (lf 14765416540) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445854497302812360888) (lf 9445471644047699640352) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 105014032031887) (lf 878307491728326696) (lf 105014032031887) (lf 105014032031887)) (node (lf 95507501207548606221221916) (lf 7822203199355556839452) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123710025212113) (lf 8117288043145546956808) (lf 123710025212113) (lf 123710025212113)) (node (lf 140203773386943) (lf 129754989428796) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9597689991) (lf 3178785) (lf 9597689991) (lf 9597689991)) (node (lf 2751782919) (lf 13423018008) (lf 2751782919) (lf 2751782919)) (node (lf 963880284776317062) (lf 9298023798844391161900) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1049465172316979368) (lf 120955675049996) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5704491033) (lf 3342685) (lf 5704491033) (lf 5704491033)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (node (lf 122609976631495) (lf 1112510063635562508) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 8781695092272004923406) (lf 2056437) (lf 2056437))) (node (node (lf 51131384569883) (lf 14362894422) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120705081) (lf 7084360455804573614104) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 1112503470458011718) (lf 1826911) (lf 1826911)) (node (lf 17114816699) (lf 8117459193125526880288) (lf 17114816699) (lf 17114816699))) (node (node (lf 53330676293663) (lf 878300895061114926) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472861) (lf 8265096193911231774748) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913040483) (lf 108860778528776) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590881) (lf 120960238452816) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 92919001325703) (lf 3326251) (lf 92919001325703) (lf 92919001325703)) (node (lf 2751766537) (lf 116558702215196) (lf 2751766537) (lf 2751766537)) (node (lf 876611) (lf 8265006135112823734324) (lf 876611) (lf 876611)) (node (lf 8389501029) (lf 8560280119092047478796) (lf 8389501029) (lf 8389501029))) (node (node (lf 10671546503) (lf 3441009) (lf 10671546503) (lf 10671546503)) (node (lf 4362461225) (lf 14228717652) (lf 4362461225) (lf 4362461225)) (node (lf 6510256153) (lf 891811142845382682) (lf 6510256153) (lf 6510256153)) (node (lf 8121131093) (lf 108861986488346) (lf 8121131093) (lf 8121131093))) (node (node (lf 121508719730843) (lf 954870333587488792) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094124059) (lf 9298122867041077215256) (lf 4094124059) (lf 4094124059)) (node (lf 140202833862871) (lf 1044956071842349148) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768221) (lf 9445777888822361391136) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123705863938201) (lf 878307492936286266) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341871) (lf 8265006123018195828766) (lf 8523341871) (lf 8523341871)) (node (lf 134706081112293) (lf 8781587002582412951560) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224751809) (lf 130857453863016) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1204359) (lf 3260681) (lf 8707908146763358076998) (lf 1204359)) (node (lf 55528357437477) (lf 1008922877850550356) (lf 55528357437477) (lf 55528357437477)) (node (lf 96718788228421268288241696) (lf 8265006128515753967656) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266394310) (lf 5903651734897633214476) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 95118293049477) (lf 3522881) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 105564391079976) (lf 1417261) (lf 1417261)) (node (lf 6510223439) (lf 8265105231896812109908) (lf 6510223439) (lf 6510223439)) (node (lf 140203773485231) (lf 87970459942926) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (node (lf 134702591025317) (lf 139654620758136) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698569883) (lf 1112503468176310308) (lf 14698569883) (lf 14698569883)) (node (lf 2040055) (lf 9445723842328297963546) (lf 2040055) (lf 2040055))) (node (node (lf 86441664369572614550765582) (lf 1008892087766876188) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723570860077) (lf 9150341751067296202780) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689952801) (lf 6936669400828223897608) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445872510601273245884) (lf 8781587017975575740452) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 303109) (lf 3195157) (lf 9445795929609149972560) (lf 303109)) (node (lf 99517413499013) (lf 1135043458626453624) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 8486529186987256873000) (lf 1728707) (lf 1728707)) (node (lf 136904835916005) (lf 90169349013516) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 783713206178758790) (lf 3260753) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7315234829) (lf 136350985551916) (lf 7315234829) (lf 7315234829)) (node (lf 6241820755) (lf 806229005090111500) (lf 6241820755) (lf 6241820755)) (node (lf 7315726417) (lf 130851414065166) (lf 7315726417) (lf 7315726417))) (node (node (lf 8043618171440365453450) (lf 11678081070) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564839) (lf 8264898033328603856920) (lf 1564839) (lf 1564839)) (node (lf 123709890977949) (lf 15570108467) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056315) (lf 8191201133424225517600) (lf 2056315) (lf 2056315))) (node (node (lf 7010483411371519295630) (lf 1035935127954047016) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557187757) (lf 7896017197248293535772) (lf 106115557187757) (lf 106115557187757)) (node (lf 123710025113761) (lf 9445453616455050592264) (lf 123710025113761) (lf 123710025113761)) (node (lf 9445881518900173848766) (lf 8560181066288524214332) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 10134610055) (lf 3293473) (lf 10134610055) (lf 10134610055)) (node (lf 11745435815) (lf 125354526933016) (lf 11745435815) (lf 11745435815)) (node (lf 114912455614601) (lf 9150539918246993887276) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 130851279847436) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981046451145162756) (lf 3277151) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 3154436111) (lf 123157785346106) (lf 3154436111) (lf 3154436111)) (node (lf 1108007568553951430) (lf 1112516660705427468) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056439) (lf 7674566195271317061658) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477261) (lf 15302418532) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526453) (lf 7822284261949826400280) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 1112518863621029958) (lf 69825498701855) (lf 69825498701855)) (node (lf 2072701) (lf 8191291205416773091360) (lf 2072701) (lf 2072701))) (node (node (lf 10625756950164884652056) (lf 1135014320159031342) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100905906333) (lf 8486529180390187106332) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772459235) (lf 127552476479496) (lf 15772459235) (lf 15772459235)) (node (lf 70926889394241) (lf 130855843250256) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 110512261111941) (lf 3309873) (lf 110512261111941) (lf 110512261111941)) (node (lf 92919941079177) (lf 136349911810076) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925315) (lf 9298023806540972556346) (lf 1925315) (lf 1925315)) (node (lf 13429788191944845590572) (lf 8560289126291302236172) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1253401) (lf 3424627) (lf 1253401) (lf 1253401)) (node (lf 368681) (lf 16913072252) (lf 368681) (lf 368681)) (node (lf 1549291054145634328) (lf 1112511164086730778) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389566517) (lf 127553684439066) (lf 8389566517) (lf 8389566517))) (node (node (lf 121508719730829) (lf 1135014318682636312) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001394393243) (lf 6346391615862070296604) (lf 138001394393243) (lf 138001394393243)) (node (lf 122610245099679) (lf 1153049059969204328) (lf 122610245099679) (lf 122610245099679)) (node (lf 139105067049149) (lf 7305757420083579682852) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1008894837821505688) (lf 109964250579008) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114341567) (lf 6420241649148895789096) (lf 17114341567) (lf 17114341567)) (node (lf 1099008067021611234) (lf 8707854069482969071624) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 1157564759124410560) (lf 140753461313646) (lf 1157564759124410560) (lf 1157564759124410560)))))))
set_option maxRecDepth 524288 in
private def p41596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10b28e5c377232a47261dc886d122222528e3c5930a6946562399194a37f23d446991bea38b47140d2814f1e0d47160a191c3812202e400980a2a383172425451bf898a14da8dec5c5095146ee05191b9814e011416751b78b1a12a28dac2d7053146ce7aa81491e0d46c61ba829aa35f16f425451ad91ea22628d5c89d105d468623891a0a35311c488b51a780ae42c28d2c8f510b9468e48988cea3430ddc062812aa33f16248cec51923371c942715199812245fc00980b8a32f11cc16b919586ee0a6a8c9c5110b0d463e28887ad231d4646288918f8b72161a8c6c2a3054e3f028c5c70d0f2d46160479184a313058c29a51878122461602b80b8a307057c04d51818a922bca8bfc09122fb05ec051517b806a02628bcc7250e42162a8bbc7250e42160a8bac6150d4945ce04b8825104e24444898847103604940038070a2e31cc4377516f862a09328b6c03500e145ae47a884ca2d30ddc09351678b4616c47a447858f5a161a3bcc7790f0a1bba8b2c2e70d55458e211842b0695458618983110061457e2d185b11ed145760898084a2b70ddc55951598b5e3faa8abc8e110fd45560d88584a2a7230c46b84a108e214c28a8d15122a6165c2d19046a2a74544817858f206d45462cc85af0b4a40a2054c025002e02a28a7c03b02b2025a8a6c087010a0db408b514b835606bc1a5514986da046a8a3c4810b09434607a84e0948b1c8420290d08f7b1c843de4a3d8e821c6c3e386990f4928561868363064d0e0e1878382942328f45228a110f8a2852522c7cf0fb229128a2c20b20d9450e0378831906245064888818a27f0cd419881c8a1d343a44b2513d8b76154289dc099104e244c40d806e916f22dc23d5139813244de2509135905e2274461438388060e0a899c3ff085d1ce638f873898731c7c61c5131905201c4897c905103944b64b287d712b11cf638f873ca1d70b9c13586a2924343ac49050878e3e421a884c09301224422895c371210d44a607c81bea24f03b408b50e781220fec8734379861204841bc512586120de2891c335066206fa890c331022d248e4918920a23f1c7c1b78736a23b143c0cd8124a2370d0421a511983f210ca88bc0c50249445620482e6a2271c1c8625111824a443e83988249873194461c510d81f2442e25784e2a213101c1738345037d441e45389051069227e44f88a1123d221648688849123248c448510584be0b9c198828ea207101c17350f1925a43c44984e13812602440478e391c3e066c70942f385e624fa880c2630c4543fe2f886eea1fb1c7c3268736a1f71b3436186bb2079433e38f90cea1f30ff421a50f78dca1e6287ac4090d49283650687e30fc2281285bc32d216e214a444c1691c4d205640a8888a1e71c843a587b8a1e3073c4a550ef8fc6265a876c30d07a20d7c3878326a1d7248c48350e992d21f644a550e7886a0ccc173490b921a242a872c70b0f310cae186832aa1c71d2c3cb50e1861a0d7c19341c5910624220e0c1c10682071286fc1511c3d43760ef90db904e436648988589dc70ddc77150d78e1e1e6286ac14d1ce923f638f870906ca1cda40bc81711fa1b4a869c5dd0c45220e48c8882a1a31d5c3de50cf8e061cda47cc8fb11f14336373834a94571c4c1944a0d941a1f9c5155067861e419a520c30f0e421d5c3774325861a0c92194c30d065128f651e8a410f922832833c75720cd0bb63a587ba85d70bac19f82eca19703ac08c50c9969a13d45a350c781e20462137c21104dd210e47a8842a18b12bc266479f8a2e04ea191c30d06451e6e3cf86d70f35430e1878751071130d638f870516e52d9e187838296c72d8c33b8b668c0f1c343ce46018e3e30d221bc72304ce178c310411d8c021b643034115823a0cd408a4433886e0cc421950c186da0a4a85fc0452151029604782c9008a029285ec367052642ee19f842ea1730dac39e50b7921a223222cc43d08b142d638f8c3986de1cf2268c36706da0812264c4c90db613425bac6d70dca131a14ac36d062603ac834429185220ccc14a4b7386de1cea5b8cb7316e22dd42748b78986f0dc439e4c3586e21cea617cc2f187230f42748c34985f30bc61b84eb186130be27784f5185d2dce8598b7309d62dba859c4ef09ea2db2858c091017542be3828734a15b209c489887aa157024405c80bb010e021407c840706da41a2854c08f0149429e488886c9027204c45550a59056428e47a88d2a14300e413d80709023204443a509f805e009c84ec669090d21a64708868a137146437750998cd21a2a84bc91310dd425602a909385ba02c2848c0b120df41bc437508f8a3a121a836c03d20da0262846c2772117014403850898cc60b6c14c50878e061ce2842c36f0519228e1b6828e911724444514881865a2204491888aa10704140ef508190da2444412507f80aa02c283ec289010d41ae205874b20d541ee0588473053141e64129077922220c283ac111069541ce4888846a0e32124837c913106541b6113882910cb2414432506b8e4215ec3f587bca0d31c8c131834aa0cf10141c54387880a1d5c1c35065845a08f4018506386d207d408b50618e421a8482fc26b0c4d310e3158639188541761318620a0b718ac2eb85eea0b303c4270505780ca116a82ac5d70c19414e115823700612d6e1a7835516b5) (q (ReplayFast.packedGroup 6 0x6340dc91f522d23c2a437c1631aba357c0488473017a02e48c282d705c60b9402f8deb06964b2c08587330ebe079c3ff885906d20d7c4898a5110de46861cd829aa0570b4c0c58a6a9beb024428885b91bea49243d6918f2466160c0dc87832056050c95e91a10146006c24351a1a342057c92f51a19c6a054c76f502b9bea4924151918f031a16e4919875f03721eb492381bd24ce468440985110b061c940dd927b059e011492d8057234e0b5c171902b06960a14041836906e2201292dc2a3258a36940288105006e4b3c0ee51a188e60bec20a925b23424ae614d928b9022213a933cb6705a6499c93dca6b156a2aec2a5842d06d22ae427b8a4ca4cf105455983771dbd49269249246a32f213c8cb91a6911f0cb4450888ea48f37d42dc9009231e0a8c919818d03721d7c91dd1b3257137d62dc84890d8a127c804918f037a06e45b38f0b06ee2b7a688c1e321b214d2409d2731dbd11be237848911a6204a424c9131091234e23888d30a6a48ec46748d3891237bc96b810b05f221860f3885d80ea491c42e4813812211c46888f5d0a6a2354470889b07720dd41bb8edf0a3a0504933858a88df1224239847106060bec20a8f5d1b6a14d402888d511a6238447a8875103e4a2c038444b89120a8c96a841508960b5c93d444b8912024423780bf0d4e1aa402484810c12162c26988130ed2112c6fa48139bde112e08581e70896204c430527b891211cc96b876924f637d296bc48908e637bc93dc0510216079c42c885d122623d4437881f24f54b567b187691eb94b4e969815702c63b7a969cf5d02923c32968c36708594b3e42e924700dd4b366fb92cb88e2169c95f52c983ce436686c88cea58f491c469503f8cb619642ee862691e711cc23788f3115640fa95fc535119e042c489885903cd4756417889d11ae475281fc67f0bd240fc32a4f1785463c5c36192be9e2f3c5c9379258a08343ec82052c5882a49649059270a58706340dc92731e2948ee489885924754b067b186c31ecd4afe9398f12a57b1c940a1854f095e47f40ad8d0ca577010c1448250a5733d54783841524e5408e81190070d9a4092811c6c30d8a402a804d009200e123481150098d661b14804529d812214740dc929ca56f4adc7188e210296393a95bd2b7028e058477852b79e7a055476d52b584fa01d2959c81b2563244c41352af84720a42956c43f090d422e01b908aa5570144954c03725214a9e01a9274a54b3ec43b08fbaa54710747dd4387861e0e1a950c5110a9d4a7e27b8536a53b04ec00f80b8a5371d543de5173806a45ca94cc4c501bd4a5e3d782e50d4d4a361fe928d038d4a5604d8051006a4a4e413891310364a428ddc17523754a46085806e9c3f387c0af814902c6389a70fd29102d6055c70f52919c6e054c770528f95ea2bac3e68af0a51b0cd42165129880e44a2944c51125114a2e0028298908f211c06f891110794a260c08550a50f06c46b6503f8c12112a815d1cb19f1138e81f902b0eca138a8cfc3771e2540fe3b18769205e35b604880b900be17043d6919f23f5138e04880b900be35b481f85c10f5a47ec2c4851909c523be48688eea50b05940b48e6aa507080c0ff8369085d49a60099268a503211c931527f8b821eb4401527d895e1bba93dc299000a01ba93bd27705160da40415279830a028a93bc7330ffd49d613e908aa4e70ddc92cc47124b1498e9318128a4e30ddc6d2526f86ee3c5a936c3771e1949ae010824aa4d300841235267819a0324271526582162952931c00b0539496e288808f06ea0ddc76f81b924b549860839205908e48140f0525f8292389292ec2d7031a47da92dc175027949661dc812724af41cc44a525589123f72929c4890ec63f82928c18d05ae21368d4884d232a23d443951a1892612247b2918f031a06e48d08edea49f12442448e6d23063d7a926c49309123d948c18e70a49712447ec5249892612247ef52338f5a48ca923c8f5103d49162628530a48703b48a65241821601d291fc1470326166c841523d820e00dc06f523b820e079a91cc023090d48de2989235a34622ea919c8030ffa0dac21681bd05ca161c24086a6a463059404d522f86d248b62168341023148ae06f9229903620fe489883e903b241440e8074a44f0d0421652258326482a43ec81d120a21f2911c82b234a079a886c7252219488608380dea43f200c3fe921d86d610b290dc58324331c9407c84e2908324144205217818a04a290ac5b70951484e12f82e8a42309f4907c10900eb00dc03a520d861e0e128dcc08f02f646e2905c105235248260ee9207908e48164888856a4070dc41a551b9a37245fa89ec5112279480644e8860a2d32164489884922d147fe8fe8486a2171c9488551fd8ce219bc37751fb83621e128fcd0070ed240028fbc091017947d620a81e2a3e746541bb887322d6049a8f8d16306961ccc40351ef85ae0a6a8f6d18f08660b4c55a519791c221d48cb51eba036402424b9002a0371234245901aa3d3171425251e78b7e12a28f2c08f02f646ea8f1c02d090d1e162e08784a3c31edc2c351df8f5a1a9a8eec8030b0e20143a787030f39476e3a88384a3b3110437751d78082028a8eac5a70a69474e2cd810b03cd47460ad8f54a39f05b405148979226225a8a0c07310db450443651cd86d2) (ReplayFast.packedGroup 6 0x28604780a08e771c7c39d47378e3e1cda39ac71f0e691efe39087be819f0c4c0674327861a0c9a311c7230c4530d6391905e8c4f1c8c313461f8e46187a5f7c72320b9188639186208c4b1c8c3124457887a115a2f3c4410bcd085e18882168173024405c40a3811e028a543c72520b1137e39284de89cf1c9427344e18e4a1382272c72509c923ce3268c3491bf23d446f48f1829a0314888809c904f042401a804b00de209c40d48cf8a2a23ca44cc4d508f6111c4578913114921fe28885bb22a9209e489882710fd21d602c887490ff0acc04c487580b60d2a426c08f22f920be159809a811b00dc0464823811e05ec8eb4813913a208a33fc8bb2562025a2b3c0970ac7209c489881b011b0424037408b8116004c046455d8b8612a2237c7690a69112e028916c870b042c2d381e68437014494840bd817a3ebc24486c51f8102f6225846f017a408c24890330d8640da05ec44b08de138c151821b070a158c24880bd031a0694783855d238a0ddc42682fb24b11576225846f09c6086c1c28563092202f40d28f071aaa204c15182d322b502f6225846f09c6086c1c285630922401c36090051aae355405d82a3012202f405c82d705ca004c02f834b0aba47148e7881310ea3c1a2aec2d3150e2b042ae856715761fac561456381760a8c6b28d67105e06340d2914b1e1e158c8dc902902ae19fc17d884c8ac735944098f0f054639b416981530ac619fa417d0330d8240c46b38d6501760a8c04880bd01720b5c172801300be458c1a5882f2372473c8148f0f1026055c43ad1cb06ee0c0c54e8ab3050e0b3a417cd6505a62b0455a91db0ac70c0c5598a97071e0d845584251850e0d2a124c251003209221c2c21b089611bc271875f070a171c05d882f0922401c6aa8d570d82158c802482f817635946b390330d8240c42b1c563035e06ac8f840bb8122018417180ba8ac7024405e80b905c60b9402f91f08437112c237821b2496158a33fd2731e1d158e2378385054611cc23890031eaa401c8008595082a058c29a88d5119e238448988f110fe226c42c867f0776158c0c691f48f5706d41a54563862a17a404880bd01720b5c0098021060a09c4110824d1f290e168fc849120521da4819421b889611bc925821b031a112c23782a301223d5441791d1070a46ec7834385882a482c8d491971bcd086e225846f0546024405c801f0ac60e142488f5f082a226410d81750f3d158e04880b900be015c009844b08de138c05e82e505c60b5c1518563092235946b38f5f1be20d2c20a87ab014605d40828f0f10260ddc56c836914a51eae239924f05a620b455a88e106be21d48d08ab08ac7024405c80570026112c23790031eaa158c6f380a302ea1eaa479c5130ddd226623984711e1e05241bb83b91132225447a891110e64a02437c00b0251086e2488f5f082a40cc15184731cda493c8fb815f105a0b5c47082d311e221fc43a889b053219fc18283bb0412086c2f48271062a09247ce4385889611bc27182a30122400c6aa8563070a3d547838193247520be7aa9003031a398c8c1815f104e244c42c859b23e90e1628b81750f3e04f400f802d017e121c17286710709204e5b383890ce24a5a3d5c415236648947834563889611bc7aa84151aae355480184e3054602442398e6323ee460c16b82e305ca20b416988e110fe21d4182829b232a0a6413883751e0e0824105851702823e5400b80cd0192091c273834b06be314c2b18bee89c747ac2488493206911be244848b0d8a4062225c44b036211bc8118489092641043d5879b09c6024405e82e5054602e40098ac105a6473c5b38ae324de1b0c8cf47ab889606c423790230912024405e8493208202e401185110b76161c24fc69f090d11be048844b036202e402f8061017a11bc24f8d6d0b8240242498d6f207a35c48b186c1207247742e09163040a1ec43d5834b23e213441b8879d0db21c2c82f8654893f170404881b10172017c0308049230e14448c79199232216148bc90090f62134c2498df71ade40f473880350696458c15e86c1013213441029039105e0dc48f8889d0ebe23ca237c44b09124a1c804444b8896408c24492c102b6112c81184890926410496084150866127c237881305464b0420a843310de06e494e817523d921be20a851114e646042c3818d1e2d11be244849320824b0420a843308de204e3cd8af288df4b0420a846f031a06e478b449f8896408c929925488df144404880bd01721a7c91c444b9bea127c2258143253a4b4a225c49f054637d4238844b031a06e4437858d08de10546af8d111025357e20a84711abe0ddc93081269abf3c343b48f1288df4b54237486f9bea127c43782a3089606340dc92330ebe11bc20a88130b4e061453d48d3a3fa1a8a409cf0d24da4962237c47110263b7c17d91f28897357c43787ad093e37d4785858d230a0a8c23784152022112c4695011a3f240049658de688df46141518f5525aa11ba785c0910172004c3d685870a3a49e26afc2a31bea40aa437c49f1bea4024249902d1eca40f40b18415057a1da443792c31abd37ae145834a9abf40b481e87691eca10540b19185259921be249903d205a1da415e8f6502c611c48ea924c893f37d423884890d8a127c365918d201240447ac901f0f5a058c20a902b10de))) (q (ReplayFast.packedGroup 6 0x51c28781930ad6236c46e8849114e04940038446a717211446b5389880248329c3c2e305ca0d2a9c2c4ed03bd4e0e0dd81bd06954e0625b919aa6ff063405c52258b2a48929bed37304354dee10d80512257124426a912aa6f306dc9bbc487027e1d6490653758a2215329b9c81b2562415a9b8c4d909754dbe26b84baa67300d499c821aa6db24543b6536b846600c29b4c33103854d9e0c993658a1e04929b1c05f00c20d2a82ec49320b91eae0db87aaa6c314340c8812526bf481c0ef529380964a4a8ddc50d032246ec092535d804209329add2b304354d662629220a6af41bc0595355887a42729a9c1990b364d469a2934f83be4d368d28836a697019c1a5534589324d129a4c191235202ba9a3c0c501bd4d160cc80aea0f3015424a8191028e02bc83c8096a68703040a053418cd2423e049908ea67f100c450533d822a0414523533b8216416299cc81b2562453a99bd12f25214cd62c9852ea6670b64105907aa663010405140d184160a8411280d110194cbe30a8656a65b0b2402280a0a657025c994c84310554c9e420884aa64b0adc04c532384160a5a990c787210d4bbe38492eea63f066c45851eb808647aa98ec709064d182e26a860aa63712640cd80b2a6330adc13c9144a62f06c48c353158176452c8c353138b8e1542305c4930c161112988c66d261f19ac37752dd85b24b746f3530d8e260caa985c0c5029a4472984c247049617f419353078f0e1a32982c44905ae1824352530385b2379c4199301a5624bfe15290aaa5fb135422352fb855642e6331820b21714be6152866322f64bde8d588b6a5eb233c377866d090d4bce04892e58cd217e4972501b8932406a978c66922e94af624c92bca5df0d9439c52ed85222a82975c02b04954b0e15b82772586112a974c365064d4b9e22491071bcd4b962f992cca5c70adc13b92e1a2f64acc8b652df806a4b7641992dba5624b6615280988ac7158c8bd52d7a49a45ea96ac1a5017d4b4e28f86eea583012c01a849b25814b3e47688cb0bdd4b3634492ad8f1a1dec46792ad0ddd4b2e20088a0a54f4b0c95352c5829a445a2b3c051006a059c2b352c3a56645ea960c2e1203604248a152bd833602ba943c8fb10492be626a8af8a5034ac404e527b8f021bba93cc7870d1123fe4168825102241dc47f5273807a082c04e926da1024222933c8f510664ac404d526184ee0424039525f8f82200a92dc8250139495620287570f8143fe2fb90fea4a71fa43cc524f8172017c1a5524d9052492e897920ea49312bc2705247808242a291dc715142948ce2868128a44b14242985075822641d28c1c5092305482e8d58096a3f315ac8f9c8df115147b63868798a3d70a2404151dd8966033a8edc05d0109475e3c287ad21a547564088298a3a31eb42c151cf818a054409251cb81e603dc01851c5a0ee02ba8ddd16b106e02ba8dcd20d11421b9436b84cd0aa546ce05a906f053146860bd80a6a33f082c14c51978dd218128c6c61508a9460e2c78530a303202440c8070a2fb0174018516989021e128aac2a722a9456e2f48226a2ab0b6481c8833016140e684b866105b240e4446512b9032222c223509185b2424478548d1916a234287ed0fd053144464668530a20321d404150fd90ee22da869c4810d4517ce10985f2a1a31b948cd50b985c20a62226c6ab0b121824269844ca167084401850af8a3a1e12855c167013541fe2628538a0bf143490b505d8c16112282cc04b00dd415e01a8096a0ab135448150418a1e22c281cc00f053140ce02580aea0570afc8015023856645ea2f9c5f30c22179a80dc04b0161406603180bea02320cc804d2b1200700ec04c4fc1813200040584f1785b202ca785c66112330b6414d49178eae1014906491385ba379a488c19b223a243600380ae920b185422c490380aa111a480c063017123fe0588009053123ee83b88f585b2379a478c04b11d30b6405848e780ae42aa472c145241522c601d88f08f4f13ec859471d8e3a4152307c71d0c1d183638e860c8e571c64395471b8e361e9a3d2c71b0f49113621c844c888b10e422244498872112218dc3070635111e21c844691430c3c8ed44e389c6122480d48939142224a42ac8a110a9227648688b0865b24341964877913a21da428c89d10a1211644e88449077227441d488d92262232405c9131015218e489886291c323ec47448d99232245a465c91911cd176e47085da84b7238412d489b91c2226a464c8f511952036482880c916b241446448a7920a229a407c911101d202648888089167244446c46d392061b4a458c8ff0da522be48086d28bb723942ed447b916611ea456c8b108f52236457847a90d722d423d480f915a11ea196c88d0659096e435825a8023203c008480b90160042406c80d0021202640480109dbf024c04881c09beb05b40514de7892a41fa6b8c71f225528f61fb8a3c9adf1c8c8804d6d896e4342176c72105d9359e1b790fc9abf1c8c869479f81261e7a61bc71f186d355e38f90ae9a231c7c85c4b738e3e2dca09ec093027904e60498138827f024c09f41418126050222dc43d08b5115621e8454817f024405f4c53887a415a3dcc7210f712d6e1ab8b5a87170c3c1c54389861e0e223e0c7210f811eee39087ba8277024c09d44bb887e12ea053c08f014d) (q (ReplayFast.packedGroup 6 0x134ca3a54f980a21122252c5b7094953de20e94b2a6fb00d40b0937ca9eb03e427054f38bf21a42a78c08508ae03c48a654ef8a6a482e90588d6a9db033425d54eb8b7a128aa74c27700e9539e0d88900a9cb042c52654e38f121a42a70c5110b724fb2a37d46f01354d2e032934aa84305d4a1054df92222092633c1b9028131361bb8c4c97430c5c15a8ba098bb319c27c8c5ca96716cc0f34c75917e12825abd4b316ae035c63a5137a26e025a63ac0d518e95376025808c96af2d5c59454db887a121aa6cc105164b0c5c5924b5796ae036c5af54d789424fbc03a54d580c6115aa69c0f1233553461a083310235533e4658908a3c7478c09f54cd94fe29dc2758a78a997012c2479415a82a01ba9aec01326b95326025913b806a44eaa63ca7f09ea29eaa62c489298716c425054c180560932a5fc59f094152f69ae8082a977041c52c54b987222b42a5bc495120552d65238a6f01b229daa59cb29177603645e354b1891e128240ec81d105152be0cd9032a95b0b0404e54ab8a8a1c343ca54a98af6102c3df4c9d82fe02821d4c4e109e1016e108847d0906010c02d8030873b0ea41d7839d18e12e8e5d18c4717420e3c5d24c4797460e4c1cc8c46984f32746148631184d529e02591c500e1527624585970941522e062803b291604a2622c6150d4a0b9c03184e108b52e8e5d18c45074a313262bc30f061a5272628c17d07cd312ea538c5718960e3c62854a7a94e31341cd8c46a94f0e541d38c44a94b03b40e440eb81de03ac01854a3891e02c2a50c48f2287012c8a180b0a93f05f43c58554a93b05f4214878b07c93e0e15f8f82922341cc83b84991221526e8b588bea933219442554978be2233aa4ad31b16e220cc0019280993f327c0628f00a92703d4018549189021844352548f8c36116aa46c6c10d963f72a45d16b10560272a44c71506513e0e15d82b71f05521e15a8e46a90b1e0c3888554a9071d04a1f876f11b22492a40c48f016502d602a84950169314e30d8c52a7671be49d9547f902a247a47bc90b11ed51f64488914993b18f43198c9ca8f71204653c7230e421a8a651c04b00e132860328458993f3c047db8fef1d7a053c5b8d31b0f4f41c488e44f196e21e9c64f84f109da328a64fcca109ee329a3d3c4f90f4e13cc64f4c9b8c82357a612cc250c7218f464d4c25985218dc6125479898a51c2a3bc1b9230d51d60c68584a8e72434092547182ce4bfca37d0a50a6151b645d9466a8d716342aa5469880e0ba2a33c5a309414e6e0a2939aa8cb051c4175455a56241dca2a809681ef03dc076808491470214043825f1145518e26a858f193d51860b8879ea39f14348e7545f898a460aa2ec45f094922de1bb88b710ee0a6aa2dc7a317b951660d280b8a8af06948c35455800202baa29c661053951462509301a60222ea9a4c105028a031406f883d20ee41cc9a44b738ca22dcaa27c51d02795136018916104ca0d2a3a6c74d0e9e121a1fbc3f70f49512e0098021049d512617281af23ed511e16d829aa88b118402e8904a88705ec2a7544180c642c2a1fc7410f4950f636b86db0aee13841a087bca8770f7450a54398e1e2852a1bc6690d1950d63a587bca38f14248e354338a22121a33fc1610cfe4fc2a18c40b0f8150be25d930ea85b451c2c1840b0f7550ae3348688a85306c410254278a221612a12c4810d15508e0b894218a2e153aa0fc5b923a144d689a93f0a83b46ac8a9541b806a50660b08096a7f700d49fd5417891216c410d9415a7de1282a09c3752823145c09f540fa25e0232a06c051011947168e28818a81711ec851852ea8131c7c32a530f8d221a2c3a6930ea80f0cc44505399807605340628097104a20a44458841088e4e6427880dea80b06c405c54038f0e171c2a8940189021a229ffc6e90ce54ff616b91f6a2df06348c740e3a2de038a9fdc09927ef4ac49fb88bb09414fde02888251052222c89793f6a7f3082c40553f780de13c422353f59076230a9f9c191015d4fc62d584a0a7df204c46153ed8f0e15329f5c81b1032218c44582270c5611229f4c20b044d4f9e45388bca7cb48d429c53e38a1a223299bc037266d4f8683b8878a7bf16e42a853dd80124f028ffc43d23fd4f6e1b18116a7b341dc9b653d78a3a071a41cc2a700963c2c16c8811107202b2848c2a7092a42429eac6690d4d4f3638993cca7a700e49bd53d189aa15aa0ddc1bb01714db602a8495015d22b645388ac902f205c9b653cf90764d129e6c24106494e5e0859396a797198444653c98f5a1a8a9e3d185080e469a9e2c1bd23094f0e16e80b2a78319841538298a77f0b649dec66105314cfe09f933f0275239e02e88e6a77701049d353b980160a629dbc49b21254ed63b085ad0a714ece1a9872aa7630d141745379a6f21e7a9d6d3ad01bd4ebe2a8854f0e1a1d3437753ad800e01ba9d5c75927114ea60629366880b1d5c20287baa74f05d405153a5837246129d1c8d90ed94e8646488a8a6a306642ca9350a73f031494c539da44a4d1441d88d6a693012c9a4539b806e012c948881b1032212483b9348a487490c042539989d2111a9cbc04b26a54e568b58010a72701b418a8271048d4e4613385e3042d239e22b88e708b137ae07c84e485070a0c6f551118a1a4d9c2ca907322214e3e9c58530a71b) (ReplayFast.packedGroup 6 0xdc18541c586a607124facd5713e953f62e09586913f1f5444f4477801e11da82ac49520a94d2601a94fc8bb700dc9a4443b8876176a785c2a71e1509663158258aa37010ca8d471b87ea1c6aa4fc5c7293d42be0d490aea0bf054482f5599879e5662adcc3d12b7158b63fa8d70a9130d8ca44543b8e1e50ea2f9c66f0be535b63928d6c9acf1c146b3562b8cc60a72590cb1f15ea1f645905629864e0922b13c51729b5589622e84a6ac47145c0b88550ac43010c14485f90946022432d85b70b862a1c1b886db0e71587e45d961d8b6252c2b0dc7932c115866284856aac2f117c2535615831a0502b09c8b30add58464068834a1eb43d4351401190860042b07c04101410c2e18583072c1b041406e560b891253e2b04c51702ee154ab03c16f06f6069c09c5605859642a2b01c00710b220fc06f55858b361354248856aa12b015424a9585212958068c39469234d57fe36c87050c4e195aafec3710e7157ee45d95f9891e519aafbc5b12aa1526ea5f949b27512b1e16c8ac6a9e3010402e845f29e157d647d88b8abe7219443855f18a7a121aaf7c48b0b221282a5fc48b297d57b60259344abd7142429a51d9887e4762af4d3b103854dfe024937ea6f305d428b808f0146005c00d9378a75305149d455e785921a3aaf2d153102621149d655e3820a4d1e0a29346abc31c1c39a55df80da57760048226a7f712249fd4073903e01caaedc4390a12124440755d98af61ef2aebd12f117a519aaeac7a10d45574e0288f3eaba30144412888b1e7d31d6298848b214631d2a0ec5a325fe059c262941ca8db4ac4a3655cf84ee0a840258039266601c2471c1990932165428488e2ab9b123c9f85333903241dc40d9097266541ee16c907aab9705649cb540f8096503c9db55c983e20212addc2b70139560616e9580a5fb0314ac052b787924b2a0e2d5bb038a4eca859c43d00ce42ca79fc49125f93b8e07881169db7024c7714e1f9db6066c79f471d8e8a1dba34bce1f256d096612c86970e39571e1d5867d0ed9571637a863b2b870d6c3954485890a024487582eaab8303e40e455bfa10e1a22adec40105cd227e379863d0e55107e1ab86f3072a1d1420f889f0ed956ee37c831aab730d7c192c70f064956de3fb836b210d3a3e04980911d3a0ddc74755b58e061cd2ad9c4090f7d56c6200838aab5f100435349f5804e005497790b50499278e4f189f493f7066c4d649e393c60e9c4fd55ada14e41cc437c29b052e11e443755ab91b224229abc49b26ae42e2ad4c409286954662869519221e026a4c2c9850c7a268aad3c78b0aa11c6e3a3871aa6e700d4025937300e156961b0871304760ca2ad1c0352501241622e8904ab3f1c24acf443187fa10c2ad0c0c501c9567e1b2873aab3b0d943848324a60b1254982559b84160892877d0ef1345566638a90e0ab2f00f4acac2ab227150e6049808f030207dca1c8188ab271e4c3465267854a499aa1cc48306c605f419394390e2a1532ac8c43d087e534aac7c95b12b200c2899c36b0fe244ca916c36903ea48b2ac6c01f0171562e0ac809aab131c1c30055878f6206cc2c35585a20e4172ac1cafd186e42d404548e391c615aaac0c19b223a41c405a55278a1a0ddca93928b288d55fe1b6834aaafb0f4c219557ba34614d29e8c50927a155e60b0809aaaef010c18e8285048d55d60209520aae705fc819557182ea0282ab7c4d5098a2c0aab6c20b211155ae3c886eeaac71444ab15211905244bc90840c7818e03a40925569883a3ff2ab3c0630061559618e8287048d558e2db8586aab7041413b806ca81f503c41a48e5829e064420a810511c952be24c94aea0670114aad48e591ca07749a69032aac3011416290a8a9f714341bb9527001653eaaafc47f0d55557620a81630709556e16280a0aab304545a5508382ba420a1dcc4170771511e3319446aaaf0db408c8345051955560d8919886470d8c19154e9820a53a2aa9c2771f1d554608381deaa9f085c018554d80ba021aaa5c0ff03cd55262628ac8aa8f131427f55458a1a549aaa1d2350a69325626a8b0e832b168c2628c9480a7014c0ca80aeaa831c2450a51c5a38a01baa9fc04b255154f672e82af1f6d49ae009926aaa77008421b8458aa73117ca9bc05d08b1238e471883b015d54d615592fb210242aaa99c07324520372992c8bb25624c9299bd337117954c601e9324aa5f2064849d07721250ee63b283b8aa5b1434458552b854a39725dfc4d5177d11de23a800d08ee549c1bb9529909e204414e552786ee055c09440ad8322078c42c8857109241dc05980ad08e2001c09255258192068c09d552386c20c8aa90c1790141547e0b191f4aa3b018c482551b84fe0844123551982aa0492a8bd0a5013554562fe85f50ddd544e0f68900891b12342458ff086130c241f9888eaa230d8c08c54a78332529aa87c0630c3611628f1c0930a420dfc8f14903892a240aa86c66928664a6c243550b8bf20b2484c530580aa41dc4459305016121ae19086ee88f71984158837708f621ac8b588112a1304a40059452aa0f0b2c053550580ae490e9219186a79f415402a93cf1155540e02884d523f2111aa80c50d02960492a7fc1630b2a142423754fd82be0272a7dd073214e049c92e8296a8eb16bc2504903911641dc02a8903015e)))) (q (q (ReplayFast.packedGroup 6 0x5f1e02e845f08ad5f1624484a0af87001c79f57c1819a1332bdfd44d04d20d2abdec2af1f755eeea6d846aaebf16dcbaf57b988e211cc93157b790c60892bdac3752c55471e3b291c6af67119c32d53f789124fdabd8c4810aa532163ee8c84af5f0b5c8cf54c39176530a8e2c49923894a862db92a0af5b09ac32a542fa84a50babd5c46108ad5ea63ba86eeaf4f1e4c34757a58dc2131abd1c3ff0d4d5e8620181c6af3f100c09d561fa562587a32cc7230e3e1962bcec349066e045abcdc30d0622091abccc18d26d9553622f954caf2f04fcbcac0cd0ddd5e4e13d93e8af1b5024bc65791a10e1ce43838552af1f1174b9d578d849a5c661869718af17204c82c578988ba128abc3c20b28a55e160a381df2f07436c04b578182ee1e7a137c06104dd5dfe1bb94530016048abbec7f525dd5dee3e281c4aef31e8494787cf0fa62c52bbbc16f03f95dd60b581531e195dce2918486aee311ac253576f8c2a463465086a321ea138437287bcaedb05f41f2576b803e115abb4d34b09ba116abb3c1651f855d960b28faea38b012c8e25763878a04fabb0c30d061e0f82997c45d265d5d7e2888902aebb16fc255575ba12e0a62bacc6e509995d5e22784f0aeab1c7c3908804aea7458483a5751840e03b4101574f874e2ac247fc8ff01315d369698140ae9717242555713813220b4412881120ee5c4aba4c46309555d1e41a88a720a95c4eb8980b0ae8b228448b8802ae871184aa657418cb619642ee8604ae7f0ddc92dc1532b5a496ab9ec14703265a5a21dc51702ee1542107c20f08755cee2e184a29ab359b46ac53758b6e4dd2b9cc14d012d5cde18a8246ae6b166cb59538589d24e12071c00b0412038ab99c2d7277957ae2ca95eaad0f1e2cb4351d78362475a83ec05720f95cc61bb95acae5f015cb799314aceb1474b3a572dac121e2c2e9572b82e25a22b94c42902de0802b93c3f907862282b92c1710a2e59aab91c491101d5c8620e81e6ae3f168420e81e48507347468f8282ae3b06042aa462584d61892b8dc70b0c09248649087a4ae330d7c1a5507d808641f2a90c0452a415c5e03184592e2b51041359468ae0f5c1c6fa571380124ef2b88c10902a2037ab87c5bb0a2247828b8c5fb22e15c361bb9446ae171a8432a570990224f02b83c01328b15c161508fa4ae074f9c79f5521858a5482b80c7250e421622b7fc0bb28920c341af924eadfb0b6c331820b21f95bee22c89010c3206bc0d5828320ea022a8b8c34b04a245c432a56f9834a5182b7bd23b064e1c3c2aa56f59ada116ab79c0430226593ab78c3fb085d5bbe1fd82e8addb105c7b356eb8ed24362b2dc1492cb6481cb5652c98b2a53fc0b192c8a6cf21249b35209832648249d456e98c82116ab73c6110d455b9620a9691820e5a423dfc3ff0f7d53ee0ab94faadc71d641c456e188ae5b7e22d861508d95b7630e845aacb70ddcb2d40d381a60892b6dc31704495b661bb814917855b5e13a860ca7bf14449ef56d58f2247f2b69c61508b54b3e3d9875c8c1b175c967860cada310b41b494e4ad9f1424ac256cd882a0524b5184f703b95b2e108824ca7630d049d856c987fa0f4c21656c78dd217fab62c3a703894ae695c8122ad87032401856c1861a0c4412656bf80065402b5ec2a1233d5aee0209331215205fc167511180064442b5cc3450666045ab5bc33f03855ad6142827f06955ace26a968cad63002479f56af81da0d2ab56c1932d455aae33082ad233d11ee286815708f55aa607c81c2ad4f100417456a58056091ab51c14923e95a860de969f85ca4062ac6c1b92b1a050288bc145222d5a6e286969aa1b3079c86c8538ad3b04149d4884f1096577e434912f2bbd5a6e0a58530ad3303b4064879ead2f10742d081e2ad2b576c46694fe84a30a04128569381920502b48c15b03cd09be30b826e908f04149d48145018a211ab47c2a302920ddca23928b2cb55a360c9850f0ad55a2e0ba96898a2e04f2a34c90128d25102b43c1770aa95a161fe842cad0705cc0e156818122015c0219160acff015c031846a9dc305340ac81671dc14dae122936aa5d7005c975567d861a0c44127567bacae04fc0669310acf3429404e41bb80be06eab3bc50d02aa14d2b3ac1b92ce702fc00f8140ace310f42348950acdf1204346566d8e461c94031845aacd7069409e566982ce059479e4f758b2216a47ba566782ce3daab32c72308b5598e2328086acc30584912565f8d1212042a6565d8cd2477a407c50f101d596e2878193024d5966186830f07d1595e189830f027d59562cf85b5208d594e0dc80b8aca305c40d2958d0f3d593e1428082a5a71484969564d8e521412b25c7930aa559263878326ac8f11b422c5645836247dab21c01b005e091ab20c31d049158fe36b86e30c05493e8a5924eac7b116c235563b83060f82b1cc72501f20d2ab1bc3e3025e0faab1ac789286950263919408ac671e4c0be913cac630534091562f88c6129aae3c5cb040546ee0a591baa6c3052c9b0538d89224e3281cc2a720714cce1509332aa4f1becae34fc1891e3f029abc2e126ad54661519526aa070554a8c441f8fb2107aa53c4912a054f3e24a93ce988f1264a53439d873a311aac3c48927e14c7e287931ea9170534a45509180aa4242888c14b222149ce15292728617) (q (ReplayFast.packedGroup 6 0x1b343658ccf19b232ec19d833905d219a43668d512b260b1c6828bed19c633246948d190912604266cc6eb0dba35fc6bb87892b261a241638602999f34046828bed19b2333c45d92b12af2332266ccd050b56149436586cd06760ce4174849d091233646a0833b06720ba43348d2919c70cec19c86ed067a345a66cc32f067a35fc6b0944502361754c248cbc999f4fc46824cbfa7c20c1265dc339065e10b46828bed067634541668d25082a252c65d8cbf199e0b9cc388ac50d0a1af417c8a9f046e45f4149917505b233c2667c339065e10b44a5833b061e0c345688ad928d224041cc93552fbe613265fcd05082a34045f6830f199e057c04d92b1117632fc56c94bf06ee356cac68cf6997f0cec19c82e730e633a265dcd051a4a10545f68d15059a0ce4197842d06760c441868cbb008635741739871158a1a1c12682890d960b646764cbb9a0a349420a8bed1a2a0b3410c8339065e10b4187830d129a61c45688ad90d0e1a14576870107320ddc366875f091234145f68cbb197e338c847878719b23354af5923527e132ee680809b104a20a4958888b225e22ec36586bd1a0a19d4a5f8cbb08965b5cb054cbb9956423c65d4d5d9a0a10544a696809a2b34546924d178c2a4f246224d159a0a340419c832f085a105455a4cc3854a0a8c6614d01854a33be5f68cc899cb0b1c2fc92ba97db2fb46728d01014a1b1468a4ce5b0b22fb4c3e986d19de33949eb96591a52339c6798d37091201548dd4ce599de0cec19c985917da61f4173832f085a345c16c8ce50592491a68bc0a530fe345a677d85917da61f4c368cef0d8a3572677d86b0d8a33bac3ec041011e0cbc187830d00ae458499890a9129225148c296c9129a0e3c68c95611a492fb6c2c8bed30ed615e020960497db0a8419d8339067a3414c3e8ce705ce0b64c2b988127ae0b2c0df8becb103341419c832f085a3494c3fc415158961f66828041011e0ce4197805722c258142168d2530f710544a6586bb0d623d2c2cccb130b23464c2c832f06760a3413b8d05065e0cf408d81d0b0f30ce4197830f061a0f841f487890869616619c832f30f210b437386dd061e02946828d25082a2b64c38879d30b20ddc6795879808a0c3418882c5048e093c19d832f052617e4c3bc6c51a8d4f5e0b993d6b0eb41bcb5541d5a2d6473a0e8c10b149507360e881d5039a2f220e8cb6103a22ca2c39c2d9158961c6187830d30df2b4456c839b15e561b6047986ca8ab22eca2a88b88453082c01f8228acaf595c45c95ccb0db01048be586ba0ee61a645c961cb0cf20dc8d281452bed595e83b907312194f5e19c833d061e0c4c09c93d72cad587eb0f914ea7b34f644125857861e0c4c0c68191033233ccc2b8d3ab0cb41dc45c9466b0c71da458658618ebe14d2c2fd41d1a6d617618b8377159d616e18b8d24a26f00ec89b517d86220c4c21e917cb0b305d4c2253378912014499b93f0ab1b1474ac654bb898a52eac2bc51d02812f2e5e5839b178561560bb9844b0a70cbc19e811ab0a31bfc38e584f8b622baac26c30f061a612e5388a6f071e29cac24c10514b9611e16580a0a37703148dd58458a2e595ab2cc17f0f260b2cb2c5843a0e65512987d30f0f1a1a42aa7c063087a0244a6a84591ada1864aa758418bee4bd2c1fc85703bd60660b19818b07b201c40187330f620d2a9ffc6e527fd17862f08620b0771c4c377583982ba395ac1bc71121894a660059298b06b06341c781dcb067000404e5831807a19fac17c15f2987530c04d54978bee525ac16c2a9233d46e60ba93a70a2e005c09d813f080646e2c15c1b923ed5bde1b196f6b05306e405f513b80a2042489d582790224ef2c12c51d03721612c11c7872cbd60869fb8098afdb064c9d4850f2fd95f4ebe98554b03f064c820534386ea06349a1581d84165aaca2982d706ea59ca9a4cd6d0f3d124e24984d52ba61e8c45488df0ad14ace9a492b325515fe615497f8b03714740dc813aaff30ddcbfc48ad8872142445695d2b0331da429c5817899260562628a58b0271c3c1955811a98654c2992c03d264a5272c07c5e927d1603695888bb297d602e87e82d7234d60260b390ab2fe75fcc41554ad807a52b2c03d28b242d60168208efeb007530c04c580181060ccc89357ffaa5a3bfa4e3c9c70442273abfec03f02b60c5c06e57fb81e21392bfcc20b2c5554a6287814f06ee082c33182a92a52485abfbc2af05563df2114c3170451530e95894c2afeb0ab49f457c389aa064cb46850f0292236c46e8849114e5f0c092577f85625dfa091d28b02455fce851945eafe3330465f834aafdf0aa472657ed9092236c2b757eb9086219abf4c36b09e15f9e72881491c755f9634686910cd6180a778c14d1de15f8e1f5963703055dde0d29776a1ef1b6c87b575380fa5d4abf0c4d508895f7e0988180afbb03b40e15631818a58c2bedc141027605bc90657d98f2610ea840d0812d5555ae3c5843a8eff1dfcab5569982ee5a62b2ac5ab2ca95f5e2d69028a19b1b7c86657d58db219ca5d4cbab16fe156c5d457d38a2e0602be8c369022d5f3e0a081889a4334040b08d20af9b29cc3e88a82af971c4426386e90c05049e0918127001611e414e57c98b5e5932bb1c5a52c99540612492eb2ec5069e0d3837b2e5524360c8890d2a01) (ReplayFast.packedGroup 6 0x41c69859071295d610ec21883cb1ab01549a958d3a83620a4420912f020a056426293acabcb0574af2541580a25052c68c90309024c12c67c1993125633638690c4a8fb0b9405f4c73896612c409f4c71905231a689788412759319617187aa8ee71d143b68771a8fa4492192c36106491b463b886d10ee53186186836106952fd61d8839f18e12fc65f88c6117e615946344bf198ca2fc42ac8bf498cb156c2af8c6487230e441d583a318e5632ea5f93f52689460621c80512301423601c908c9b833704c64c277316309f47c64dc19ba609e46e0535f83264d7ac28c39b30a109be140826eae4710e4b9156c983d65b22b13c0932c4d211e01b88469eeb16ac7ba441f87da107a473c31111cd510e2dd9442aadb0a84ab642138bea084a107c665041d5c3e0d9970ea0fb118c83e562180264e9a44fc35b113d4e0607c98b081eb03d49c04d0d80f634326b5ccbb1ad556ce2319620a6ef024c9bb5533806e54ca9d6c03727594ebe24093aea9531d4c2434c99a95256cc8fb4c85990a32625b8c0c502a22dc2a37c5a728dd14160838504a5274a4ca0d52458b464912c63c1432bc9532e01b85a30212532ac62c81901194fde0cd850f0b2e47e282bc03527ee415ac61c9170b11510e2889442b18301543d692e78d4e1a8c16b860925cd4f9e24793e6ae07165cb8155478b1e551ac5fc0bb2892493a9afd3a90b3e0514082935eb17b1ca458558418b7a3ecaafdd2b12bf541ee000800520f5457602b915d2629498601c9260a94317c4c2042138426186ca5058bb82122932a0ac4892829579601b85a302125792c5cc2c90d1562de87a82e6b16b18549aa98b38d4643d494d52fb812e20b440892faa787126c9e154b3883a042ca59406580ca032422b80f90f3d62c62bc9248994b118cba54c8b86820b9a644cc8919161f746524c898f8e1f4464455c9a30e015cae44abd958219dc55e58afb15e3fd43648ffcb15f1b0c3608ff8b15b1b0c7f558ab8d823f3ac54c16b2959441e88394b6b14f396c3608e5cb14b1e842b458a3833647e2c50c4090f75627e0108019010d3e9615b82bf1f4962769f082e8b137131472b589987f6101c1024b2196421f2c3e887c71925625e3748a868ddb0cf437684e0b12b394c02a8e14a27f44fc2684cbf85b232fc47458938b3655429a8c15d26a162460cd91cf20e24db2bf9d2ff02ce5fcac47c8331e2d1a7602895d31156204c04645e18d3a09ac2f0539dacc205849ce88d7000246aca0c588d8a12165ca3c5739829a44dab81d7030941443e01d92c5221e5ce28f9cf3f23e65612c45c15921ba453a9f3c59709424f9c82a53138f0e4c4ac44d8431199621e1ba9446ae270afc16c9712b10b0004c41c15d000e4d62c40c51d0126536ac3fc2cb1939579626295e4921b5a8c42c8857109241dc486587d86661782c3cc39b038961de0b9929cb0e3594c0dc958d00c25a9c8fb546183525182c36c7070e7561ae0dc8586b0cb41dc474585f887a1192c2ed2b110ed616e16598598f1250dac26c5a728f15f7e01a809caf7305cc819572180ae02fab7ec3772b5a22541db45e384ce178c31156d783224db2b62c2a12df947e624c84d523f252dab33c36b0e0a1fec39c56598fb25b12b18c6ed0dba131a5e1c15524cd2e8e2628fb0873b2e8c1ce8bc317720e445dd4bc387460e5c5e140ef81da03bc05c4e219c9e05447105567aef22c62a50c66b0bcd4776079812d23b9443628891d1221a463a9f0d0b1080e02e271dd3e12cce38ea9f0c15d02b239da9cac573090d4aee3c39436a4c7055404b52398b5a5c8291ac4b701ea033a82fc7070e71400e54f82fb153121de152957890a3214443b92629a9701ec6984d2980c61162679c849024933661058377007e031423b939520bd32ee6a3807b19b233246948cb1266202946ad816d1a32349465d8cf29a5301ac19d832f061a029468c828d04ee2a6c6ad985a99cf05e49964cd9854a351c8018825246a339c66c8cb10d7a1b2c6a58d410cd251146944cd99a8e00ec91a8ce72006336468c8829225e09dc6514d29a60a34a291accd91a32400c414912f012a48d465880470622112c694523580f6015c98b94591a7633cc8208fc1831a461a66cc6bd1a9619a4801882520e641dc4168811007601ecc2f8d2119e6053466c8d2506ee5cfcbdc948b2c620b5c23c8507031a0a747e0800911d2339a7e0c091247202fa6bfc005211135ee266854c99b30b1c66c4d75829e2e426b0d3f5122535769fa88e89ab705e4a83431181220c44189843d2acd34860b898449a2f19a4a194d1589aa255a680c28f010533dec3280b099e30b6401b8109294133be0b6933099d3251c4a1838f12952b4e56d8ad3071e2b92671c0c527f13366187830d0f2605f41f44cbb861e0c34c2e444b84ee112a03dc07b30ed2fb645d88b9256241dc7e0407b8d9a35445f68cbb00f66154671866919d2149436586cd19de341466c917519e634a46738ced828e499a674c339067a47dc35387ad0385338e35e8d4a999f1f043fe407b8d7a352c3658bed0cd201ec24584890d4e1eb46bd91751ab501ee66792b1117634149f88ce280ef01ec03b803099c719a466792b111762fb468284a10b3e477c6ba4ccf99de32ec680809b2a62050c69082c730f12fb66678d3719760cec19c82e90cd2))) (q (ReplayFast.packedGroup 6 0x1f6a888379079a01f4a4487150ab60d8c18686d5022e1084bd290748dab010c448452982ba437a03ec529054e0de403e83cd156d14a6549807d0ab61b541bc83cd27b607ec55b83cf07a22c14a9085292e092c162948e7895bb059c0ac8f488e3b00ec38e4a93ab562a4a54ac3fd07f65c82549c12106f20f341528a9082431c241bc8363024101f61bc836300fa1c24090ca950e7101f61b1811906f24f6c21081ef03f62b741e683cf077a0f44040807d15264bac125813918860484b8c4a9386f20f349ed957503f6156c36a83cf07a22a442948fa515252b761bc8363152b10a408b4a939cf20ae47224a9195762afc27a8ab892a7120c23e8030922b1f14a41455bab5654441bc83cf07a21554a4483cd0086156c448c27f0495156e1bc83cf07a20ef41868c4327b607bc210907508525cac090d7010e3e1c942ad8cff1afa048444845298a526432449c151029a39f2090c893122a048453d87d78fae2a0248acae30fae2b7a449ca8f0fae2a4a448ca7f15c2048454847718542391238ec16725fe4ca407346d586f20f441e6869086f30d8c36a8379064609fc08c463bab1e259427a895286f343b41bc463592820be449c452b89ea259a1bcc363263a14ac1bc990f15c20d8c36a833f085a07ecc8784f515bd0de629583630daa0cfc21681fb0c6a10bc3e181ef0c7614b437e83a10e8a1c7448d891512162244193871306f21dc427a8beb2b8a2ff23b8c3630daa0cfc21681ef15210de61f983788c770d8c36a833f085a07ec58b8a950a5748ec58683630daa0cfc21681fb24762c1431a83630daa0cfc21787c3085a07bcc87923b0a5618ec5fd8c8107e604841d08745224a224c48f83270de21c7231dc6350a560d8c36a833f085e1f0c21681ef321e48ec379863b0c7a1f0c29586f32b86242446c8add0e3b0e8438e463b97d2306c1f9812107421d143b8871c8c6b550436a8363067e10b40fa81fb2476648c53d462f8a32161a316c62d0c5e2f82316c635173618b45ce46358c6a18ec5ef46998bf219521fbc69907ed648ec918a76a98f0a9c7db4e2195022a0c3e28a7e85e30bc45344bcd89aa2f3236ace2124761b5421981fb03ea29dc97794c6b24713d453f46d586c60c3436a834322c6045ac90c5170a995bde53d8a670abe2a0a710c3631c425bdac8fc59722bd6476c8e99151e92052477d591d9f623bbc0a58f38b22b058c0ab8edcadef050c36a83fd1886643c91d8363064e43b4b7b86db0a52645409c944f002e028c543855b1f66059473a591582865bdc191983f111114a60a199150a512c3e0b48fae952b13d458e455b961e156c54a855915192c4e7dd8fb30b3a3eba2adc55b0abe2c4a36ac3630daa5c62bf3c0b905cd5cfe157973eadbb0ff40e155ab86c638824ccc99913452f6e03396dc933f1f545ed4999933213d44cf499d9332268c275899c9de3057c0a98edc9c4307ec08b424b8422092a444c8891c42059c7784e2191123882728ce5102ce3f0a779d5ab0ed52c3e58c8b0f0aca2a3a772cee52fce38aa772d91d1de6057c772591d82a6051c7a0591b9dfe3ed40a98e5ab2331c7c39087fcb22f17e432d52a5b22e4a947db59178eca1d8c7f34bdd97b61f6c3e38bdc97b72f943f08bda995342cc3104be397c618f43188b9c97c72e7c3198be298871c841ff9718823707ec08d46d58daa0c9a620c5e90c6e3102444c165029e2222317cbe30c5e2e7a620c9c10c7228d261fcc3f1886310465459158a5a14ac582591380c202e2c88c0352271643e1b183f9064e1b5c906590d8a5229ec2938a768a532a045868529162d642e362953d8d663f7a9d1c44f23350986a9e82bd057e392a12ec26104b924963a283f5287e249415393a2ae2300dc2629710b07f0114051578583222444c1f5739806a5e12b3bd07310ae624a949c035252547e60cc85950a1247e234fc4810b16451c34f84090b7a1eea9d5d58d275647dab01c47128f14a7e286929f2ced551e0cc93532c06624a9ccd3992e7152de4649546a38b06648e251d1892a52dcc6084d309024742c84d0f528694b9e02a849525cd641e39a8d570e061a22911d41b02c2488ac82c199278555fe02b80bb010a021c9f080ef2afd0c9611a832484bb097401859038a8a132237ac6f50c6e1caac80cdeb1ada137c25a8140b1ff1d4c3dc58fd89aa166427e509d81224272c7dc5c70f0e15529f2c5ab27ca4fc23d8c7b1080e161ac7cc9010172017c27258f786d65e4237cc6f9276663d69d18908af535ea498887810bee1a42bd4c68b0d1a17dc2f897a8b16300e40364dc7b1e662c46e358f384f209dc6fe58f18bd63f9205ac0b520de0a5abe1c4912f8563be9e588daad67166c9b3c50f03261244b5991f311b6001c9b358ed887a11aac75c3771dfd63a67be83771dcd3a7674e8f4cb1cf1ba43718522b1cb0dac39d579380725e4ac71c3771db95dce33088ad892222b22f2c02f042e1ba437185e52ee531063198c409e4306640c88f20987f18f43188637187d23de47b872a9d3b638c7a74e1f9c3e3a72c71c5eb1e5563863238d6eb1bf1a4c61a44539ada00c422980fb09c96376035811ab1b73eec1bb8f24b1b30cfc198828caf8b214446b5657891e595a0d9d36d27ea5f120d6c1ad03665ad2c6bc6a70d4609ac31154d1a9a25f72985c03526f5) (q (ReplayFast.packedGroup 6 0x44dab80c723003600543409255890e1d3428c95149987650c22b4cbd8a36545264bcc97184132be2648fd73382131464bc63d192d31366268aa099570b6475f4c4d8c7a2bf25b8cb71003600543408c4d2be2128a626c7870bf2355c5b8823d003600542fa86810e16121c6be88cf0e46309c6a24b718e161a1c34085f9002a01140218b71002617d4bdd9943119e1c8cb1e4be3952e0be45574b718f0e1e4c187832f06722dc4ce18cc3085e32bc65e8cab082e31325b8c5172f751b562fc86870daa286602199c319611b563a58721048a08f4022801b0066005400985f50bf21a04343870b2a2a1b5450c84870a3e2f8c94d9925119e102c204947d047a010c2fc90f324aa364c6ee8da116e2376a92ad25504fa400a92acebb1fda41c477f50f3808a17e473086c91cb52f8e3af87890f0e1fac3f6818911120e1c1ce8fb31f62392cb8084a91f5d28663a58721008a005cce390f328621f0492a87890f0e1fb4ba68a19031222241ce8be31f69671e3f490cf06620bb2ce2c33f0c4643d236ac7210daa121ace1c0a519920cec035832f05263504152827d152d650e392874f328567066148c2109ea308a50cc33f0f5e18824aec95d0c6e2862cdfc05d04da188acdec0f12745455624c850922a95e2eae9978b115510c68918430b3230db4cc856c38e961c0c3f4879686a70d4c37a5669881a0c0c80150c9acd238c40b48e369c9f432427b84fb18bd38c6718815902ba393a718d6691c61016604980592d8561ae28e986ab3770ff41fd91f6b3730fec21a48878da251fc18d46078636221c82d40eb8a96181a03bc36d01d601dc08c432587b60c92a49c3c7292566de11a9522b36b0d9c21759b383ea4732cd8c63704460712cd7c35f079a10b2cd6c03529dd66ae2888550a6974d2c22d4e27b2fe389a9b1d363017d66a6cbf8e33028a388acd3c36b0e7166960748308b3470d7c1e6842eb3431c8c135834aad0b448cb42599f8d4609ac353599d8bc6188c2208030b33719a435158f19fce63c47c459998eea1a22b89c2bf05b25c4c330800500020a6483788e896e30b645b85997a34e097cb004e47854e0a941508e46ab030314ac059958cd2329c8ec88cf2139664ecba909cb323097cb57598f858e1a42ad3c5c72b4d500ea019312b2ff6604cc4997eb31b2c5c58a87d915d56626cc4814d32f9662e214927ea807525ca015989829a0594777814d02b23b74cbd803b2c663bf496c92b111765272cc3c5c52e9163f639498fcb30b1c943918454b3071ca42cc8502b30365ec0ac814d237a3b72cbfc14d1df165f63628f00b2f705340b38efab2f30cd419881c6b2ef1a0424359758a26120ca5059738a2216e4886854cb2e30d7c1b3824cb2df11fc16599650d1965b600d90a8b2d71c3426359698eea1e048ec59678c7e1a8acb2c77d0f1e476299ac5090ec24cd2cb1d8d925a1658613b80393279462e3a6918ab2bf0cfc1988292a9eb15fca7a595d87fa071acadc38b07c965663349906a82f00e4a0b4c758b22142463a5957a14622fcaf759558ade0b5c3d086a6b2a701742308088aa1f11b4a875951896a15f4291594f86ce653612f828ca95f1e9ca574cf3a95e066c28780c519e620caca5c1772821652626b845ab28f146424359458bee64c43465943896a5452ca0c30114e5631ec63932cb27f023c02084528c3b4f840e1452f80ce187422c43ad8a12460c1d6852eae87010c1449742b27b012c6518831276d64ee84b956cb273168c89c593781d6045ac9ac59d02ca44da6bfc2a51afe4b62c99c46d29a964c63be86eeb25f19a42e691df0ba92206534830314e50c1e18383ef1102648ac96c7e9286964ae0f79126b2530dac39b592786d61fec82f592587fe4a6ab57c4072d5d648e37f83a7063557f638395fcb21f0f7486b590d879a0c8a0cec1d301d20672974c70925d1524e097838286cb1c241b2832881f703eca495875986e18043818802910f2384443583982fe541a249c59909255fc632f88acafcb042452c57a58a8a131a9b0c0c526c15c6619d8339065e0cf4bf8814b19a933f60b0814719f9319e18783130a3a319ab80c5090b2253bab60c0352c8f498c41495c5908256ae0629710a3e714248f94bfd97fa14246b255a590360232aa0d077117257baa88c4632eb9310e0258c42a913018cb2353db8262070a8c9c5bb0362464a994c2e923ed4c762ca9618a5b7010cb605125871e071286fd06f29453e9696d881a9c8b425c8cf4d7d8cea33fe65d8d30990309f49704c43a0ee528a60dc2d729452ff618783130a0e14346338cf895c72b5c1c78ae295230b64c3a88f490eb0b64675463b8b5216b47a343798afa4a6a090cb15162e1f1458c407daa2256ac03e8379079e0f4409085550e261334289855082431324548830d06c60de41de83cf27b607bc210807d145608cc12281212b5618ec43a95a5185d21d6392959110ea00c46b6944f24692a461bc83cd2b560484548463b804a0074264863a95230bfc5484be597a218f45ca4bd99cba05647a7499f888211fc5ce42f194da0bc453547d78fae267c5ec47d78fae1f6c5f24bfb8eba47625f5d7e502392fa6231811c97bf1f145564b9d8d1a18123b8c2a50ee12c161ff87bc95272b74c1c8e3291233b842948e27028a38da36ac7552135156e71181511cad) (ReplayFast.packedGroup 6 0x280a4e2d9d3089611fcb7886a50d763fda34dcd6f089611fcce1868d0d1228bcbbf89c5067e673c34d49c5b3a635046a2843d1f9e11f4011802d086a10bc0fc81f332de04ec05c8e5b1dfe3aec0a692669363008c858469b937e008c1fd83ff07fa26c44e2955f017e1a6c65549c18faa27026b7c441087a35bc311826b1362674c01182d921623aea85dc33321756756220843d141635bc4db59d38d92112a519ca3b0c6e28cace8c47f088210f4ce259cf84720a3ace6c36f3385672e390874b23b1648e1a79922b3930a9472959c785b632aacc0c7050c055fdebfb99811c9527764ee87d513bd670e23f90cf0e6e67063828688b3730cbc36e873692a3192c4a85981855238fa31dc63b1fae16d47a44a2fb30228b43ea8a2eb31326a43ea89a4b3031f6c3f08a3eb2871d2cc3d49e993d21f4c4f9588193aa1f2c4e8587bb0f61f443f18a42b0f7285c3e58a0eaeff59e450987d5141d59e63f187dd147d534e3f18a2ca6b7259c3ea896aa67359e429a529585823eea92ac4952e2543ce42490972efd14ae6b789628897112c295893d06020bd417f894d128224e41b399b889f710fc21e896709f613bc49594d312ad41f6017801b004600b4ac74c9788fa325a225d07d21e6398414f809b24aa43cc730844b1ff2354c6a8829f08fe20b443498af058e65947c9803d04f24fa42f486888897112c304925520fa43cc7308d530a563d4c21e8fd51aa20a7c23f847d087e4d6c7ff92951fc2122404d882525621b1444588bb1ffa1114a5f84a132ca134c7f9858d0d12160c3d990fea52b41f48798e610a563d4c21e8fd5053e254423192951bc9112e83e90f31cc210f47ea844b24ce3b0283ed0f31cc214ac0ac8f52889743cc22582d11ffa4ce46f2907d0d8a3f8299cd0f31cc214ac7a9843d26723f52225d35b1ffe43cc7308d530a563d4c21e8fd51aa2495414f847f087e666c16399651f261a2401e90ff0f663fccc40809d10524ac489788bb08963794a5f987ab10343cc730852b1ea611fc0a1814723c63c129add35b1bca1af4c3dd62f1fc14d6e2958f5321e6398421e8fd5006a4d6c8798e61053e45eac3ad0ff0d1161a604198eca28700d48a1585f8c6218cc4e057c384c6189abddc9630d2a25b292ac52b1ea614ac92a57ab8bf20b324fbc9e7073627da4dec9bd0c7a28d2879d7ab266214ac923957d1ea6253420a8fbb02fe43cabd5cde50a563d4c082811512555c061c78fbaaa7f44bca9f5693941e25d42798a02ac7b006c05151658e460d0c1a3872122c94e8600d90a907a6028a92ac43330f63eea89bd30530d1446e0058224a0230a9480888e88a5714ac00d8e61109a43ce7f584c9098a2552807c20b04ee4602295d00f0a56432621e846712a1403e2958fe1201e254400d8023087a3f5424490c9010624ac8f586511f26259c01e82b709f644e2864c43d1faa11f421f802d29a6255ca0e84d51fd63fcca3085bb0b0a66240f4892ea01f2544295985e987b13dc27c8c3c9c7705e40514a1d943e28844bbc43f087a13ec277897729a62872718c70b0bfd14ae8de8feb098a46f42648954847f14acac7422f845e08fc0184d77866a446a69dc05d2f55337e9e78e6499bb4e8427f4bcb9c4a05447354bc597960e3c1d38bc499930cf419781189987024c28b9354995f14340a89244992f00b409d83c70281320e26484ba98b305bc0d4944e815f124402a8199015e2dc69a691f496bb166cbe1423d83465a4a0cac4e13102466a00ac5f9032a010c2368b5d16e200543c4823d008a12a42e48c2798fa062c4404b5d802a1fe45ae4be58bf2396a00ac01516bb12a45f24a199fe61b56bf98fea802b065402185f908da1a1c34085f91432309c391801b002a121c3a695150a3e1b54cc090f28dab43cc5b8801b002a1d343438b5d0d0217e42fa86d51432309c62685cf1aae121c39195150a3e12c4ca185070b1a010c019875f299a53bca898fe31df6376c8388eb6989b31ec30f4c27832a010c00d8015002617e43408487328658f25f2c195008617e42364b5d832a010c00d8015002617e4340868714325c04243846b0ae2116a0cacb71047a011400d8015002617e4340819516ba31345f28c59065e0cec8678c271abe121c2b8845698b3011411e8b71032a2d746268be50bf21a04b808c8297cb1e242e087f517c9313611e8b5d032a31643fa8c4c97cb062c5f28c7da192056c7184c5998b231f40228cc898b306542c68b7100661d7c63e8d3b18b234da63ec23d16ba1b542fa85f90d0231f463d861f1907641c6134c7bb33e357c3514b5d96ba06545b88045003600cc00a85f90d021d7c63d8c83192e337466f9254992f3f6c2c685bf090e38ec28394ee99072dc42fc8fe498f706545b88043008a00cc2fc875f1bbe31ec6bb904318fa1a748074c7d802a004c3408cc329b531ee2c68e5b1fda3166284816729dd06562fc819518b212ac7ed4c59832a2d765b880450bf2396ca0e8fe496b31fdcc94419596e209142fc86810d0e132463e99072b6e1e240ca84a31f5e2d642628fd696b3316463d83a31905065634386810086091436a8b7118fa56dc2fc990730ea1e245ac84c903292d666ed8fb102122d145ac83a316b931f65b884c9048a08f40228675184e128c6578cbb192e131472b97011fc6165c2458c7d01b6))))) (q (q (q (ReplayFast.packedGroup 6 0x88c4cdc7dd08952646111821f125e1a6c2258991088215244cd971b14521f9451a499b93361f9c51449918446112c4c887dd146d2646225869b0446266cb3c42238eba253210fc92f0eba1a6c225802f0036088c10f8a130f360f741ef8991048e093c3858d67137126463ae821f14261a6c3cd83df1322272a10fc75d0d36112c4e2821f023a2824c7887611fea18ac31c99d4843f112c34d89c513424a943ae89e1133628244ff89b70442087c4ea49ff8ca227fa4f0c44b0ebe276e3ae977e93ab272c1ec89e6938b112c3af875d2efe1d7c977875d0d3662bc225802f003627144ff89bd8ca20932111c44b0fba088a4d0cf8f0ec23e22111c92f0eba1a6c225802f0036088c4b5879b07ba0f7c4d0824f0e1626e6ca1879493431a6c3cd83df134226a6723893c93431a6c3cd83df32d9088e4978223134226d44d483d92b3926a64da89a913e21a6c4cd8a37138608847c489b92bfa131451149b9887e26e438384c6937325fc06c8a22933711044cd49b58d3611044dc8705136a17fa4dcc02f00364bbc12689a99872286a4d0c2230602274a4cdc7050c09088e22587d10445264600d90a91c8d088e497869b0f360f741ef802f00361c0c4c8824f0f2a1d2c4ea89f3147219e41114991888217fc302864d2c8525be38384cc8ebb112c23e89bd0eba07e44c883ff12de266c2dd98f7286a66224cdc96f137a1d740fc899b0d36112c3cd92a5135125be4cd89bd0eba07cc0fc802d08fa04ec4c883ff0036028c225842f06be25bc2ad85bb286926464de875d03f2266c34d847d13221e6cc7b89b8932326f43ae81f9005a11f40f9813b0036028c4cd869b089626449528889135126460fc847d13211d763ae84a90d36112c4ed90fa8ebb26f43ae81f513361a6c2258a2f0f36152c4d08a2d12f213e450f49a18fc2259a3aec99b0d3611f421f89a10f361d742a749db9336276c1b5842e9343266c34d844b145e0dac25490fb13b610ba4cdc9bd089611f401689e1079a0f4c1df83d5027e4e844b7c47d134207ec4b789918aa6649c9ad496f9342156ccc48991133625ba4d0c47d0aa2156c4d487db13412786cb6869b127a277e153952a93b711fc4e8c3fb2f45088e1118f8e939f19dc4e7499bb24e03644cd49bd8d36112c23e802d086626f4abe83bf07aa04fc4e8843506d666243618f4f028a3c024e8c47f00460fec1ff83fd0d4e02fcce389e10f8e277a4dec69b089611fc2208023087a26f421a833f07f60ffc1fe86a7017e671c31389e113b61a543618ffa937b10cc4de869b089600bc00d8337065e0dacab28d41274227426a0c01b07ae02847238d4093a3391c4e987d513a13506220843f07ae1dfc549898c988324bc4a280d5125526f634d98ae92e731044de4971888200bc00d811d0bfe0c84123455bb2f6156a3aec70d09991a6ece989731a8235144b8869b04e2112cb31843332ca1d749ad56638036008cb3184a9094e07ecc3456638036008c21e8d6facc659c24ecc1f5010525ce4b8847f12e61a242fb99a712e6275e9ad844a92e725cc34d82ff127925ce4b895b712e20f5485d869b04e21a1ca04844b08fe1104017801b005210f432a89730c4e4f541fd96f133460cbccb892ad13b2275c51c87cb1469275e21f82211f121314cb589d693b327bc3e589f293af28843e58a2492e71a6c1388687281225c41ea847f088200a421e83ff0e964184cd1842f065e0da495691ed05f2275c4b980d913b132ae0358466938f3ebc1bb8ef892e325c44a6421d938e087410f89ea938b27fc325977e936b192c50d497186061a6a3aec47f08821a3434482c733011a6e655869b0e061c7c23f8441087e00a484392ef1ae20cbc1b78971255a26d426389c48d37670c6558d6f0d36112c23f8441087a67343ae90610d16195432983250fc610fc4f787e7145a61ecbd28a20b0f7036406d897d134a02040fb81148ebb112c3ae987ab39b1d74225987b19561a6cce18d6f0cea112c21f872108121d2ca1a90ff19fe10748f38d04b3871d744db8cab0896670caaf987ab3871d7465589b71ade112c20494353386557c50759c3887e1f845038577140613ac50097a58e1a5e92655c75d0d36112cce1875d1956112a176c40b05d9670ebbf996f88fe1934344588185b23adaaafc36f210d35be3ae89c093bb105c20e8f38938325344d8c2fb12811d7634d847f08fa10fc49c8367138226c4217834306720ffc1fc875c9363557c34d8939138235bc1df8367089611fc23e843f136210d419c83ff0ebb1d74c3a49b188fe008c21089b10d1219343218a2f0d4a07cc12f97e69363108423f92131362671c344864d13b9557e22587230e42666c35d8d4e9adf11fc34649c192720d9c34d844b138210bc1ea8d6f0cea11fc34585f90c9e557ccb284a719fd557e3908d1b054262026b7c47f0c9a1a2a4e0c3ff2b6e26e622589670f9625b234dc44b0d3626e46b7836b06ce27044e14d6f88965dfcce68cab936e1f744e149b98d3635bcce98d411a8a112c23f844100524ab4cb28fb5082e1aec7fb86a30e96435c8f689b9136e279c500836d01b225d24dcc36706d226d44dc80d912e1271606c89b88d3735bc34d844b33a635046a299651f6a105c220847f00524ab486789c5141e1aecc3d87e11fee1d2c50399d10f7a47b42bb8a0109d6) (q (ReplayFast.packedGroup 6 0x19444b3825904be0e7c146834d12d6129c10e843d08d6194423f864f0d12286c3ae87ff081218a42ae84a90b7a12743e1872b121e23e44358b750f821a4c50f86ce90d7096412f839f051a0d8419784a7043a10f423586510c9e1d743ff84090e42110421f87170dde1ea4174439f8eba10f421f84a912d608742de84df04b2097c253869b093a1f0c2318081073e0a3c198834d06de0d843ff8a2110d62fa4b1f86750f821a4c4b388ef11ee1b3a477c631144e13cc4bd486b84b2097c2538463073e0a3c1b7869b095225ac10e85bd08fe1a244778a1f087a10fc26f901f1a2a41321cfc4a708c61d7412c825f0d3625ac10e855d0952172423f8023124e329c87a86a30f525f9c3f7839f2ac22484435823b2fc521ae220802f003610fc127967d10d5248610c823504720b1c4904927ac020baa1cfc219094e118c3ae825904be1a6c4b5821d08fe1ffc1cf823504721a24490c8ef0bde19dc7fa439f922e25ac10e855d0952172423f801b21521a340c5847d005a0e7c09f8fb70d2e19ec4c648ef946618ac3188a348ebb12a410e825904be129c34d847f07f61fcc35182e88d37110421e897c87eb1a6c1fa864d8e8e0d7649093b284b311fc4e086a7143a25ac4b6894112c608743e38a3d124e23bc485825912be17fc3ff87fd12ce1bcc318872b27660d744a2892b061a08ec38981fb133e1d74cd745ff8c9a17fa4e0c21d13821fcc3f88a08943b110421e97c292fb19243114979866a0d141494977943a25dc27c84f7145925de4bc897712f928a68cd80f90b0d289621f843d01f2139a511c06b08d5288637f86f313dd285e00d80a3274266ca4f5c02f0036008c01689ea941300bc00d8023005a273a4f5c94d2b1e076c49549d3a15226a24e7c4fb2b1d19f621f843d243117be51b8a09146a59644f545d7843a1f0c4b5896312ce257c4a6893d0de60d5c33e85d70e56533c2f745ff88fe110450b870504721a342ff46798cf2273c4e946798cf619e451b4a1f8cee257a50dc4410de21bec3798605146927961d3839513c9285e2209980934b18f44d24a13890250b24dbc33d136d27ce4f995048ebb0ffc3ae497789ea25da503c66d3331280e151970c940305f4ad349ff887e651a4fcccfd2e3106761f7819c82370da408d49f3ab9212aa4f8c3ab17e927a6248973493c30dc486349db86d264aa137c2e304dd275e3818b5893ab12d4a7a49cbaeaa60f24e4c0372d39034643280d0938b1254c6049bb855a607203cc0792ea526e683994fa936f0cd4bb4428385120a0a32cc659207d26d624e9150934305749ac499b8b7244324cac0372c1926460a2920893031204b3d497f888210f4c7049758442181a4b7c19b1db90e7e1cf898d074227221cfc3b5073e26523e9d07d03f224ba3aec47f08fa0d0c1fc8bfa8d371f2c3e38a3e84470f1c48b421f8816576210ec21d0286087c3ae87d30d3625bc11184c91321088e225869b044608743e987c913e225d406a897e92eb087c34d87d313e20874afe89808d371a6c10f87030e3e08740a1847d0882006c21f802d2f22028c19791d90efe1d4409f8795b2fe392c0a78e228d37087c381821d02861a6c23f801b0f361e548f189a08ebb1f4c3ae899b12ea279c509821f043a050c34d844b088210fc4b792a507ca290438389ba9337087c10e81430d3611f4381874b33961e54197979092eb112c3ee821d0fa6087c4ba95fd13e2260606d8a2292eb1f4c10e899b12e925be23e843f12de154a4bac97f01aa27c23e9d2ef043f112c4ed821d02861a6c225847d005a087c4dc830d0e1e26d409f99cb12ea1f3c3e989c50ab626dc2a2898109f228924e2c1432c7925d6186870f339608740a1875d0d36112c00d8a170f9a281c4e280a107b61e6c50a854512ea13e450049c58eba112c186870f3396285c3e68a07005a08740a1847d0d3626d409f843f087a156ccd489b70a8a16ec4ba8a0109be13b450149c38e1a131e21f84c693731d744dc89e71386132450084f909d625d4ac88a029387112c34d875d043a27144e18a170f9a281c2a289ba938b1b0c6a349c38e961c848ec870d1377036c50049b98fc6112a4d0c0a30ab5264651280db13e5087e10e875d0896283c4d089910a8a288410f844b043a1d7450789a10a8a28840a1869b08fa00b44da813f136e035c4be49b78e1e0c340a18441087e0d8c50a83290efe40cc67a814d199926d63878751078a1e5a4c8c43f32d61a6c3cd821d028611fc00d89b523c626441ed80a10ab526d6510869b043a1e54387821e9323288410fc0db13dd0876111844b0fc60874111821f125e112c4c8854913431f9c516499193ae08764c88223043e24bc34d844b043a1524b6187e70fa228c210ec21d0446268422549918446112c4c8821d13431f744da421d843a0d9410e8223043e24bc34d844b12ce1f644b5844b0a920f7438790e30fa508763ae844b043a5dfc10e8223043e24bc22585490fce534a3e9c7d314621f3c51647d38fca1f4c521421d93420874497821f0a92088c225955f0fce26ea4c8c71f043e110421f877f065e421a10ec9a10e0624bc10f8549132217a4111869b089626dc3738d190f2e0f7c10e49b78e061c7c220843f0efe4764b61875113d208847be838f13f21f4c4fe49a19342286c4db8c39138526de18182229343) (ReplayFast.packedGroup 6 0x110421e834d0c3d08fe11f821c86a713ac4b3423f81ee00bc00d8023005a1fe43fb823e86a30d441a9435b8ff21fdc4e74355867210b21a8c5570ab228944ab42238852087207bc0f7127225ac10e87c3044603dc12c835f08fe11f400d80230c6a0bfc1fd893d335e0f349e68689143e257c1a88fb70df625241d08745125e1f4cacc96c9336607e44aa8933010624ac2a6852706b237fc3b58d7904ea669448f435180362d9c6fa82d2844725ac10e87c30446288407b825906a218a423e802d1272259c4a295c305fe242449e88d906aa4e8421483d3077e24bc09f894911221494c28435581ee24e4111896706b625ac510894506a218a410e87c32b86242444183550636086417f893d04b20e7c4a487450df21acc36283f51f5e25b43f984a8873f08743e1891712da0b3c3a086750df10d5607b893905fe24f412c863507f625144b5847f00460e3427d839b1292245ca4980b92fce667c1754351844603dc1aa8973005e006c12683511f190d5611180f708fe11f4220801b004610f412c821d0bfe0d543028083073e188c30f8345067e667c3d680bb142e47343f9995d0a56181c2a88c971122175a303c3d30a55181607b801b00460d54043843d08ca03dc12c847f088210f425487f318f63134bdd8ff68bff006c011843d238235ba2ebc9a5131114ae23f868d12e113ee4b58945076624ba1cfd85f137e18f451d4355b1da129cb38422381ee088c1aa87050036008c04380830c9618021aac22306aa129c32598ec86ab2544b38435181ee0e7a111c0f7005e006c126847f0d12088c1c6825906d644cc10e87fb06a20b4c05196c906aa0e7e49c89450442257a1aac47f0d120d5450f896a86ab11f42c38023005e006c0168fa712da563c1a9c55f12650d4607b802f0036093423f8689215219e41aa4223844612a407b821d0ff609621a6c47f003600a4011802d087a667ccce86a284b324e4181894c844703dc00d8023087a432404384650c9625ac3228939128a257c50f896306a21bfc4ba40f792d603dc111825901ee0d4c4b542598472287a111c22301ee19d44b5825905aa0d4a12cc22301ee19d400d82cf2151088e07b867512d6110411186dd0c0a287a111c22304b2653c12f8367051e0fec00d8023069a193c2eb8084869b25ac50f80f6844703dc4b582230bfe287a111c39f043a201c1a682590ffe1024111825f00460f940f697e6869b0d3419a839f04460f8c12c821d0ffe102440380f70cea097c01182e7017215ec3ae439f92d603dc33a869b06a50d3612c825f051e0d3414643538cf624f21a6c21d04b21ffc204825f05ce25ac07b801b0046490c3278a1e844703dc11199b707b219d411a801b0c0d088e23f84410cf208ec3898b9c81ef11fc27d86890d1a03dc11183612799088e23f84fb12d608741cf86890bfe1ffc07b89170a560d3407b8faf12d611fc27d86890bfe0e7c1118259043a1ffc20485ef087e484c3d490ff0d963ed2111c30d061e32ec2958fae81ef09644b5821d073e11fc27d86890bfe1ffc20488070d1a17bc1a9834d04be008cbf392130cfa1ea407b822307ca0c3c2eb8c408447110421f830d307503de2bd82cb053e17a4138801b087e088c384828f051a193c87f80f719760a0c8a28cd08e130f6451081ed071a08743e1833506da070c08f969312921b3e1f6877289f70e7c1a9821d04b2097c01184fb0d9e0cd4198836f06c21ffc40397e70af61c243aec69b05a20f940b9817903851c261cf894d0deb0c0449e46cf86a6006c4e9825904be0d4c146828f09f60d346b5839f0036008c16880a302fe05e43678651010a45341a085d68d9f08742f7834d04b2097c01187ff100e102417397e72706173234dc01b078e181e05182d089f70d4c16784fa8a5727944fb44fb803642a41aac35512790e7e12c825f06a60d9c1478629329e25ac10e87c308fe006c011839f0d121a34cb7864f12ce0214c86894509f60e341df86f90e8a252227dc3fb0036008c0428a1705990e7e12f8367051e653c1fd801b00460e7c05193a1142e050c21680850fa6194427d439f85a226a21aacfb71f06521a1a9c96b043a1f0c220843d04320d4c2ff82390476259c49e89450762071431486310a550d4e1a6896b043a096423f8441087a1a246b58353073e0d544bf90610ffd17be38f87210ffd0d5610c821d0f86110421f892b129a257c4b183550df6416c47588cb11c22054484891d32461bd44a289670e1208d438f86ef127a1cfca93439f88fe1a241a6839f1ff61af47ee439f84b20d3412f8441087a17bc1cf862286a70d3423f86891ad609641a983fb0bad17be10e847f005e006c011802d0d461fc43f989ce8baf097c23f80232fce484c653999086a70d341a9839f851243221a9c023069a11fc3448d6b04b20d4c38f99910172097c17399d105d50d4e1a6847f0d1235ac10e825904be008c3ff872108120d4a1a6c21d04b2097c011843d0952129c2e4875d073e11ac32887ff0e4210241a6985306a76644bf3434d92d6096412f84a70d361d7421e839f08d618a43278651069a1b3c10c85d7046a17bc37d821d0f86181c5058a0f13ce416ca6783528c0f1bec5ad886b147627bc1d3860690d71bec10e87c30e56596448789ed11c2416a367c2190cf208d433b85ee869b129c21e839f08d6))) (q (ReplayFast.packedGroup 6 0x23e62eb8559008258144658751121d175e4a085d68c6b143cc514527ae8e23d2095c3770a1e066c98d88331092425c483812a85c318d44a288f900820b6447a82a31066212484b82e10a4e0b24996957102863b741bb886e85c30a8c02a82e11ea1251646586bd1d4d247e48f8941925624ba49ec8bb234632ba49cc6c51eb124ce3628fb68ea324bc7a2801b26821d4424795f52bde457c250492f91963a7a495c8f520ee22e4afc49278b4648dcafc49238cd22712490c7650b52550ca58491f8d8a3db2484c2d911ea20cc42490970d96247c7a082a306ee242248fc8f51066425c16c950b123a3ce4c7193231e55247615082a31e51243e76e8ea31e7a0b64151837711ea20cc84b86cb052e3dac105950b1e5d2426aa2890780160a5a47cc6bd1e85232e295807b0ab246148d3818d05ae232c9dd924726623b7414f814302fe23bc7a78f390cc2638c47bc0c5257123be00d93bb278e015c02091850176023c0528d1703860cd41a480ef0eee3402465c5590082232cb0288ee910723ac44148cb8a56156446588eb11df1b147a748eb8036461484e81312661232e441855891330a9c23d4883830a4cc22acc5591b6521ae3ad8388902b14242c8853488f711dc23d47f190c65b6a3e9c377041622ec45c8863112e56b411287cd85ee0eda3d2c4b92a291dde00d8669213a023c68b847d32ea184434492790ed76424ccd475da7ce3d2a3a8d3e71ed11d1e233894e8e7f0ffc3f694348e131644a2846fb82d63ce237cc48928cd1bde95d8f528deb1444a0f45598d8a15647a7467d854e3d3a33dc2cd2849156633d8f450cfa156234dd5d31e9519f6846881b10c609dc01c86cd0a563d4c33492bb24f20a7cc07467b8ab21b2c7a68f2b0bf21b34295866924f23d4a303d2172516280a2accf450ab200dc36286071ed918d636286bd1ef115667a285590c6a19e601b86078b46181a31ace370c0b00d415298208ab315647a286350c0a3d2231ac6350c9b1b2c7a64635aa163caa2accf450ab218142eb460782125052302c4890bff575c84645d78d7a3dba2acc559318e149a2acc0a51e5d14ae35e8f508a4f1af479a44c7a7de57ba237c16b08dd11f600d86690122664c96642e185c2437c85c444b831a06e48e78edc88831b6c291443f8eea49ea131c69d1b0d073e13186431abd07360e681d703a6073c597443d812614848ff43f7896a12dc9aa8ca887eb1c4493e40e7898a31d2070c0e7000603821f8c84927510ece26997c6875f0ecc1d78ac084db0b4c5a542678036099c136803087db006c20497be873f006c94d94a90f790d7601d997f01390d6e21c850911310d5613c8dc286a7382413c8dca869b10a44034325a79e3e2a12cc03522625f7a11fd56d1e55088e12f86a4843b0cd491340f785ce1a92017c6ff324651fc3b6402982e6611a011c6f306ae63d4395401b843a006c1ad80f7005200ba00dc01b01ee1fac4b68223004618241ad801b01ee1fac3e183f10dea131c3a389452f7618c41ae4223803603dc3fa89668047006c07b87f50046259a016c70f0ddd008e0118963005a0d6c00d80f70fd61f0c01482590dea2874263896d128a1a4c1f6864c805f096419286f4805b006c07b87eb06b61c8c3878441087e0c34377875107ea1cfc3e1843d005a241c491896d07ee1e94c6f8940805b03dc391870f088210fc18686ef0eee0d6c1ab87c30e561bdc5ba89548047006c07b87eb0c520d344b1401b80522534017801b004600b4ac78355044603dc1cf854b12aa110421f844b0f061ddc2938945047e0e3c4a4830f0dde1c9438f835312ad08fe07b82230eee1e0c3c5823e873f088c07b847d125e153c386839f08961e2c3bb8527128a0e9411fcd25047d149e07b82230eee1e0c3c58441087e0c3437783372c9113a63a5870324a5088e111802f005a006c011958f0052253485480a301ee12a43f3844b2eaa13a44a2943b064a020c86444e9805225343f3844b01ee006c85480a307be131c1c784e888ff06a4444422380522534014839f08965d54254822301ee1bd41ef847f09d33ebc3628fb7197665a223fc6f508fe131e07b8949256e26c223fc0f70dea0e3c4a28325060624e21fac3f107da27f21cfc35512b50d4615e8f4e844703dc11183510e1a1c0c4bb4351873e00a411189eb040e11fc07b847d3396256c497896d07ea0d448bb8d1287eb110421f877907ea1bba1cfc39f12b511fe2548d0c873f0d54225435b805225321aac0290fce253211fc02f005a006c011958f01ee11f4220843f33961bbc4b6917706a23eca111c0f7005e006c011802d2b1e56444e1895709d22552014c0f721da088c07b823f12aa1c341cf892f0036028c23f8441005e00a4011802d128a131c2a2958f06b60d541a1833907f24ab44a482d30732531c49e4355844603dc11f89550e1a112c217832f06d6672c4b387cd12d9088e11180f7047e2554386839f125e006c0518441087e0d541ea893d0a4e0d6c295843506861bbc3bf8b748a570f541e8833706ce6594b218e4686b703dc00d802f004600b41ad4527873e00b423e80f7078604fc00d80a3065e0ce421a87f90f1612a44fc8d0c86ab110421f843307ea13ec377832f06a913ee19b834308590fd623e802d0ea21ddc09f8696873f03dc11f843f12aa1c342a584ce869b) (q (ReplayFast.packedGroup 6 0x2947fa410185c2040413989c10d8a26347438a251c364f3c73f895f136238aa512c09112c6255c28b8e7f293638aa4c6c07b131a289472c93cf1c29289672e8e151443248c3668e60931b397433dc66912c6329c33d94971319273eb728e4a938327f4139c10104e60c96362832491f75cb4a10432594420b844e083250b624f3c7f789cf1bba0104c3f8fb32dca23ec42b49cf8cd200e410d93051031270651082e100f627042d88a251fda4f4c4e74a2580f6289c9e98a250b6201ec33486b11b260104c3f8eb1056a5b9442c89e510c649e42f48228944f34f475c87771fdd27067c689c11f1d211642288f494431b1451082e1011e255ca0b8a25ad763782510c08f12ae3e3a50fc849212e049a4f7c66924f1273e6ef9331277605fc50e49c19d56346c3bb46b18cd2329c3bb4273820209cc35889c0936326c4b0e49c185c23e44a0b8de3091216c49dd933109423c0c0bf88bb020e03144e08fb88ecf10544c8427382020b843b3889704e63fea4e0c83f2ff9225e080876705c209cc17089c11f22378c2d893cf00823fc4c3f85111f720ad420a8107062e056cb48885910ae20fc44b90772ffa0edcb6b936d01820dd4b0a8f0293634fd4b6b476793f21d9c50b89ef2776273c4d84a1d9fda3ed4b2d8efe94370c5c20a82db2df9285e35e8de2941f167cb2d49d38ba6274a4f7c6bd1d7d274e4f5984e939f010404793c500ae469c1749213066609944b580828d731ae46f249c180d60454170849d08ce041c52b49b1a30a469c9e395e889f713ec2f749a9811e24e2261ca9525a1040636281011cba1b1426149a584161984c05484585420b64722883289872114495884509863e3c7fa82e10b56122403d888d0d9a3af47fe91a705ae4fc445d88b92346425c45989a508f25af24d2cd49230a063405d8057008256147f793a527061eb4780927702966182446c6bd1ff5220e9e78fe2908b1b147f34767a82e0b823a1c5ab098a041c8a9884501c1130e36284c28da71da48c444c385c2130c2ecd3371bc1130e7c482e1282e376a25fc667111909ce6b094c4841f4f4c7f1410d8e9a279a080c2e1134a26c444189a909124fc44619201117222cc44588c122ae22ec84b91a30b5619a471f93051c2a0c2472c820f02c60ad48fa841503ce040408682728613142426a8569088a1e84304999a841f19a424493f111724c1470a820f28ee388a107c48927e2331c66588bb234623042d586750872052c28693e32d361b3429a84bf098639843a1876d0f5a246cccd889d0c1217641074273831a331c66591f705ae60b4182820b08f2199c3328273052e14d429883090ece12fc369488385c2270424493f11186480445c85ab30ae5b943348883260a3ac24e0c2e113de141c24493f1117a44bc45d91a3138242344e78dcd02c649124d8c9a51cae0b844d885b130ae3ec44418eb713a64f3cc8e895f1fc526c64d882e094170b5ca4849a593ee26944fec6bd1cbd269617089a513fa27e2504c31701c127f6c2b848927e2230c90088bb212e16acab696e51f7127e635e8f90934b0b8424489a527e127de35e8fe893df023c4f6c669090d27ae20a92a28fe31fc440d49e7994e426c24349e58d9a3b024e9c0af1fc6257c77d96d703222dc24d4cd85135238fa4e7d85b13871b346f249c1a66e370a4d8c6691bb63e2484688211032455c445960b0c1226c47d8985b137f1b347f549b184ee105415a830505ae1a924d4d58727de42321ddc2b5062e1d941dd49a585c226a445e912f1176425c4d249a9917a44bc9558dc2934b4234ab68de2933f058c0a58d9e931b1e4c34442e185c23d124c4d3012bf125fe2cb913892fb122404c9139104a1634c68497b818a0634a81444d831a0b5c226422f8e9a148a00dc01b045d016600d805892ef006ccbb4077803601da4bac01b231525ce00d95f092e3006c8e5496d80365efa07dc01b01f525ae00d993692cf006cc9f425d803609724b1c01b2139114e00d845292bf006c9a0495b80364e524abc01b1a2d255600d94a080f3006c03c495180364daa4a6c01b2d01252600d92f4893f006c24f4945803654324a0c01b22c11d3600d874c9273006ca19493380365132497c01b26ed247e00d908e921f006c83244878036121a484c01b20a500c600d80308baf1eb42e642e18d8a0b822acc07b270647da295cf751ee10b867a785d705c2006c244807b0ab21e4c684852b0cd21b2cac986891e9a0b1ccba8f2b213a54c474f882500aa61922acc4890c9a0a943668f530f121d742ac8f2a8ebb0b1ca7942e185c238ca2ebc2e10bae3d3c79c801b1c661af47a889091d3e499c778816b01263d2468b875c9213342403d89091e924bcc3264909854a05ac37cc09b256222ec37c48f9a562425c6bf45d785c23d3c47c82cd0bad23e61708f49283a38ca33dc01b213a65d433d46f78cd24c122ebc52b0d9a1bda2acc03d22ce44e2170cf450bae1564170892f266205fc33a893327763b741bb909085c3175c2ac933102fe050c9dd8edd0082232c1708e9f11f23d3a3d3c7a7257923e600d8055087242a414f808f014a345c47c8909041600fc062880d106a23d2484cf31120f0b6409548f99f661d4616c92fc85c3175c2ac933102fe0b822ebc5d71272247c2ebcf4511f2175c2ac80412c0a24bc3a889091db9) (ReplayFast.packedGroup 6 0x145cbec85510d0a02a499f4355864a09cc04a849d0886226cb83835513810c96073827302ea60fc07382732776039c139849d08862f5cb83835506492f5e19182731136257c44b8eb891370c8c5eb48978d3a364a3f8ceaf1b361fc47d9435382ea58cc44d432381ce09cc0ba8323265a02542218c9706a6208c365889686a7325c073827302ea0c8c996849d088632b43149095052211a4550862904fa0d4a656c0e704e605d49968517012a110c44b9313064132a635e8ffe992f1b2c073827302ea0c8c28b932d0886025408093131046257c366852719e2381a191c0e704e64eec3658322990704ec00b93a68647039c1398175307e0c8a512d7c1267d0c8e3628443012a040413980e7011e289419193e71c0928962218095020209cc073808f06461a747f7489ba8c216ec0d4944f01ea630a2ecd12b21190c8ea3089390b7606a407a914681cf1b140738a250645039e07385d9012a110c677889a8bb30c8c22186c519060b8405285d89907320c362832301ce5c1c0b6932d1d79320e19180e702da4cb436294cb1bc11f36066814086471b2c1398095088606ccb8383230f9a3ada63ac4c514ed0c8e3658273012a110c0d98cef04e6025422181b32e0e1f3463a83231d7931d633a8bd68f9b025422187cd1135313601b91c493631a747f147cd8d8a1b2c3e68a35136228ca51ad5cf1f1126c603583228f9b09cc6778de10646376a303c8331092425c51a452990126312139c6c504e50d56314835484e7110c29482e10f9a181c1399573014a3edc20a87cd2ae63edc028844305c20414954815b103e46942d881e6923305fc998460784e6181c0528f0084e714a413946078d961f3429482732ae6011422182e10c0e02947db8de11fea10541bb8a0f00ae4cc41448fef010602e49e299b307062b62303c5290c0e09cc0528ebc84e7110c04a86cb04e5181e294844313620b822ffc2a3146914a636286071e021b2c29487cd02f64cb43038d5b0bfe3b9a294c7cd02f6181c41185291b55181e36587cd02f6023c30380452ae64cb48bf80a11f6e0a7c75e88f520de2462303c0c50f9a208c3038c4d22fe00cc6f0900f1f1d313630387cd1046378435cca331d79181e65d87cd02f6208c24e8443189a55546ad8c750d621ae42ff8f911f163df4c74850f029e181a35ccde31966500c35c4c7588d23e341488a751542053c13b8dd2989b1f340bd8c4d1d560314411803f201e364a626ccbb189a3e3468d94030d9a3e4a626c055018a10e401f8a3e8fe30a8c01b820b0fe12fee18b803f06ee258ca24850716ce290c56780490656501436d86d70a451f3622187cd012a226e36581b28f9b039c77d8bfb0d8a01040628fe717ea029485493311f623e2414f8143062e0ddc01f820b18823adc98b8fe30a1e04a442788691022226c11287cd052d310601f843900aa211423c8a4297f7039c6ed86c501ce3f9c07380371df6031480780a51f112e764918f9281cf039c5ce80a532f9039e36580e6947318a451c4bf582f2611a073cb9d32fa2e744958095088606cc191933102863a5498b80e71df91fc613b87f121192f5e3628ebc973b122449ec93d28cd2dc6105803f018a0ddcaa28317109e21a4408822505f20a5a5adc03f27f12d660209605030a028a521c14f018a082c1bb880d1096485a520c46915411e9e02a87a6947f23d41059610947b1224b81491985b23c041bb812b12323fbc32e8938946b06441bb8149024d1f4e3c39919280514a633a8cbb195a500c3668dae8647025422181b3091210e429483230d7a01446ad97070cea32ec01b85ff1a363e447738f7d31d25124c5f8157054626e45b38819112a01c41dc83031f2610ac56c45ff806e082c150908d04ee460440d80c510c65b6c77743239ab65c1c6e18da11b9a05a401f83170a1a0c8cb628de28647370c6ad8dcd056a5c1c6d08cb328922d9c1bb87d3159e57bc25083232dfe37742c694288a5314a42448d930bfe3aaa294ca3d0d7a28d42944a3d80aa10e46e1803f11ea2114105883320ee198c40588b91bc60314af78da112be377251dc2b9056a3eda51cc49d08860d562348291154209f41aa4a378d9a3ff251ad5f52bde52c42d48a352b9e3e2a51ac66912464c147c98819211928ceae78f8e945f1824aea4a27946204343cc86112791273e28d84868def4c5c7f145598ed23eea294c0511f223afc999908c86431af43668ffe836728cc1708a2f0202289c0d98e5b064257e419088b90dee13663628e5c864312249f886c51cba2f9419082890b56127426c82c719ca1d74a1294e307ba54042e8852917320bfc5d544d98b5612740c58c7d09921734c4d8bd68643385414494090be601ec13789cf058e33943ae942525d60c8418e877d0dde15649c384d91905273e46192010b56273a519c2e1145e12249f8810105c2289c0d988bd225e4aac6c24a2f8202289c0d98e5693b716c4b7241b38d8a0b844ed81b3091257d49f841b3945e412402a98cb2086257c4918f1b209606442da81b29463146c3388486945f542c7f349db93b63aeca858ebc93b70b84517898d04321224a8585d9230a015c8f5912713b613241b8815d098a1d0c58593e52cb22b9a517cfe72a163f92513c6c50202289c4fe4a2d858e538a513c6bd014a3fea512c0a51fcd038e00280e2931b)))) (q (q (ReplayFast.packedGroup 6 0x3ec46ed82bb27f51be603d816713ca226c073807b1bb6373415d86f891371b1444d89c0937f25b49b1489b8202226c7f382c70d963f942fc94e3137d27a6366904a938327044f2d05700f5270607381011bc20b1c36586cd1bbe17e4a718de492571b2c6fe435589020d52073c6c501cd240e0be84210401039e35e80e691c34c4424348afae62209244dc16700f50c2648183088e13059cbb346e1b13a42c223ed72f0dbe5cbc4b193170dc2515c29140e78e1211f47fd80e71d7a4f9c7f7897d146d14c6cbf926681cf35240808cbb00f6039c24484432e5e0b8465d8d492e5e277c5ec94c288fb1c242988cbb08fa015403d8489202111f6080807b0912110c43b847d1d7e3ee41528057305e0b848f59317192e3fc4c9a8ffe88fb0a242fc85f313de502423e89e490ef17e40d947098e123fec7f3807b0202039c244844310ee4c0c75e48779a9232ecb9782e127e222ec95889df2af11c2665d85310e1201ec43b93031fd121de2988cbb0e1224ac3668feb124622ba384c07b0912110c43b8ebf1fd2226c17093170e123fc244dc07b0912142a43bc1010bf20a2403d84890886502443b82e12e5e3adc152889b1d6205aca36809a913704042fc82c729c6279243bc07b091221dc28582a5305e3ec243bc1010bf201ec24482c729c6142c4df45318a6219e63658ff48a6314c465d810108861b2c7fb86791d7621dc170807b11c23ed415d807b0076226a470d63311c121de22181010cf23aec03d887711c34f9c7f6487792be33b477f46798cd23514048972f12c6255c17085150a26145c7f695150b3e0c9450e45318a621b2c4958fe48a63110c29882e10cf21d0e3658ff68cf332ec08086cb1a8a5cbc75d45318d9601ec2448fe50a1744d443b4309aa3e10540c693fd060906ce3c9998e80f714c436288e100f619a489b830880f719a40d983090202039c3658be513de1a2403d86cd1c3901ee5f281cb13de19a4192843313d601ec048896312ae25cc28b85430a1619e42cf8bc88d7f22cc4f446798cf219a45f28325039605247728cc525e519e64b185171c563304979450b99b64bcc73f44bf831a5612192c2c72f4d06ce07381b31cad00be285802e8367039c1848443039606cc19286bf1cb90c9633a83090886072c0d9848927e2230c90088bd116a22ec2d581010432039c21c8a93313612fc08396e50e864f94be4802f03cd0c263628325061214c4073867927ce3a044be86cd1d1519e619283090a62110c17080e713810c9636283090a62039c72e832500a219e470a809112ae28f43658e7e8cf319a465d810101ce17cc2fc86890ef61e34cca8e14864b040419280e70a6232ec1848e5d0cf217cc2fc8289281211f470a467981ce040422182e10a6232ec24e846519950c26362830901ce14c49f386791cf239d449186cd1cf919e649583098d8a039c72e83090cf2395a250c78102190c26298810101ce110c1708489198e168c25088b9111622cc1848a2106490c262d18489061133563658e5a9997361470a8ccd00864572663ccd719aa3864b978d8886ff05bc1bf813c995b005ca6049cf8cda273a64bc5c70fa607a48c3426784ce66725ebc4b509bd14162628504897f142c25f4a219c2a4c5c72c497da31e1bd40c684d3220e4db2470c0e71cb904063658100915f4f9c7f1489d881651f23a4c515090d1bde34e8e588bdb1324c4d8af689b30c5c0b280e082031af42f686f72a624ac445d82b7258600f408084890886378c44e84d928ea1b1489c8ff11ffe3fec2d8851105c24c4c98b81711d7e1d24781489d8bda1bdc15b803d02021224c9c8fe88edb1dd43ff474980aa4e6237bc10113f117b6080853181ce27f2226d93b1065040608080e70912110c22685ed007a4b0c15b86f70e92136436291390b620b8498b8fed0a623fba3a4cddf0a621b144be46f7820217b415b92c3007a1134244874909b244e42d186f722cd1d2624499391bb517b6080844d01ce3e342f685310e9117b624484431f12168c25088bb11724ac444588b30bda1d241848f8b262e21dc17047498d8a3e3a2f6cf890b4612245108dc2889b0404226848908863aac01e82b70d8a44e426c8ebd0d9a168c75c8ec11d6e266ca7044d9891225fa080c44d01ce110c0808e151cb638fc2f68e570a6213622f6c0e70912168c25088b9117a22cc897908d1b0a4c5c8c38e59031a4f42298c675197619ea260c20b007a0a5c8cf874908f21994a7785310dfa130444e88af123623843b685ed04512e7626998a4944300d4152913892fb3e3c9618de0920709c4181954b0111226e9f3897d1fd911362268a211136110c9f3890305c22e74b0e88bb11724ac483b95312dae3e3c4af8ee6973b1224c088f8a92072f5c28885bb12061b344129531173a3e3a5ebd3e706a63e2a44dc89b14431134073844302021b1472e89c19382288472c49c181ce4fdc3668e231cc2145c0b89312889b27042268055015612247c49531104a41dcc4080b0947305ac8e349c1a83a113244dc4892e25225eafd95308fe345a48ef444d81ce24ac72b435580aa41dc44580b1089a4db21a9d2872a610c960738d8486471e4ca1b427382ea60fa073c0e704e64eec073827302ea60fc192832304e60254221835506a628e44e0435381ce110cb8383531ab6225c3f840a982ea) (q (ReplayFast.packedGroup 6 0x358c334804112463c34062897b0be217dc62090290f4e050c0a798471f5d310651889e692f701ec6204923808201ec677895f00523d748148faf015f056c2cd80ae9027034c40986f912f6248c02a849500f610e4474883316b60314ae78da498831a2c1658c411f5d25ee019950b1a29248e019950b12be248c01f8055092a01ec21c88e9266620d46ec827701a30344036481381a600cc03d86f92a160104409897b17ea3ebc77c8c411f0d25ee03d881300aa125477c91bb1e8d204e020807b19de257c0148faf02d23d1c6788fd88dfb10742d681e281a701ec0698fd685c723ac17140d380f61bf406988131a02345c7568d9712f63a5a68bc07b0872345401f8dd91df20144062827716b6206c03681051e8e356c5fd8fae9a2b01ec7c34d019026034c37e807b1c86361c712897b84ee03140849711245201d2409c0d30dfa01ec37c8eb505c7258c5ac8d5b05c514cec2180e481a71bf403d88130df2257c06997070a65034e4af807b01a614ce6cb869d1d91034e4af80330cd201ec21c8963194e141c28f8521124637646988fd900a209dc87f86890d161d7c14f8f47041600fc0ae81050b2a01b440d91a310c614cc0698b5a924701ec6e2869d1f39204e03d8812902f515c6778e1690273ad44758e548dfb00cc03d950b1ca9199eba392bc8ccb015403d93452dae3c3a256c49109aa163cb0c43ad8b1e0eb2019c07b1fae01ec7ed8033095a4c0c37c44ad8066015403d80a51f0e1b247f089231fb262449e790551df23d1c4558cef102642846ec430989225f82019c07b1fb601ec75a867500660c24152807b1a010c2633a803300f60c241528fd700f612b4a2b918712f63be2256c07b1f0e082c13c953120da20a445a8f470b4e18dc282430980f63f5c33a8033129a0a9422184650cd2329c021915d00ae01ec67e8f4702c255e42d3882d104a20ac8ab91a5214612b41848fae895b05846978d330f8619a4653867508860e345168c7b0f5a1ea47ec95152bd65984aed84ad0dfa199433388169a270584a374d01a54e376267ec6c91fc1336eb1f8cda99e316540574ce58a46179425c803099b7639c29186db0c05335e4ad839e99971d2c3f58798998f24d4181894a998b1faca1a4c0d8f424b9a5e4c18b14d266dc53741cfb16e1a92019c1cf1d7a2f24334808f039e01c424384430066356c8f391c1014a5dc45cf8cef08831a243a684410f3100ce0e78ebb179200cc0e78cc5014a30341658eb71d3e0a442218eab04f23ac40b18cc71d7212446c9803f041601449f592a8998f257c0c2846b172930360e78bc9198a029401981cf05224264a1b870b0c061774334844318f63aac13c8c0d0c62331c3f48c0e998f1b240e78ec0998b19a40478487248e4cc41658443030a257c28f84df1d6e1324ab78eb89793073c70a44898b2a596a0e7c1cf179239742448c06998304245254c0788865dc2244d187266212244c6c1ed095112269988143248e110c24482cf02e60f4c7a78fe7131a3c048d785a726ce3fba4c6cfe709921314ab48ae689130104998924700ae461c0489561030a06d40968909003600c40418231022e0dc4244898c979301ec7ee4a3ba64e473a2f1cfaf13d65bb2244c24d0bc630fa0e7c0330886073c4b18a3b014a12241719770973f31ecb1f889b0f79122633480910596426444d848897372e6c31b8b9e954f2a9c31b8aa8975f2aac54d839b15392eb613b8aa0947728ec4b1807b088602941718b0988d2288497642e38122015c8d3918500824cc41718131030a4c5c0d585e5006228f625c80ce947701ec22182cb248e11a40528291180e2886c648dd8839f00cc0e786f888fb257c3de81b728fa087e00f8138839f110c0e7821f2ee20b34510421f88865dc44b18669230e12a405d8575043e1a243c4906b0b9e1a8ca2b98e70c45087e334963f18f6357c10f87ef1cb61324c4d8b090c622c2a0e7c443039e0b1c2219771129a11f40c58c7d13cb1324c4d8a76839f19a40489099286e17f45f28c7b0e9a279427487992382062c63e8baf0c6218f45d681cf171928767e091ce8df301ec72a4605865e0cec149979a80e301ec75a40338df201ec50e803305423aaa019c051053e28f43028e5d2152029c009803301720634c64970500e2206c42491cf1e023e3c0b98a3a8c0b0a7c22190990cd250dc44d870b0c06177435282e3179242a430280132fcd2f261508e3e947b01ec1508f86943b287414f8e15248e0a846c74a1d853e110c50e8a3d248e42a400980b90c0a0a846e44a3d9c8e0a7c51082a11b0528863029186943b395414f92470542371237cc29f0df242fc70a46f9853e1be485f8e5d053e42fc22189e50546392a4f2d0990cd2226c048848891370cfc6af90f48df301ec72a80a51fb9181684c8669095231ec83594368913426433484a918f650dc4ad96348203172c10040e7858e426203dc07b0c0a279402a80e700f604046f193b711f220ca080c0e713ca01ec24481011b9a287444d89e501ce32cc65886f900f6110c16c8de710664ac404d814302be1b2c17086cd1bbe500c6f2410181ce279437c807b020212241918a1dae263782191c2c70645279607389e50d8a37824f2c0e70df204044f280e7142d27966c98cb319624bcc4e0c6cb1bbd226e152807a8df3039c03d889b0df2) (ReplayFast.packedGroup 6 0x3bdc4838fcc840316bc676944500ba1d94491820108c9248e67687650b5e511449184648ecb16bc67694451fb633f42d78e551fae1d9457c8d208ecb16bc75a85af131239547d78f871fae3f840b585a50eca52b441590a320fd26262d789889a435fcc7ec49899caa3ebc7c38fd7007a05aca5688251056428c4c48ef912225cfc7ec8d1f85ae59724c4d0af28be3f622d7c5af1a2e33b22d7cced1312511402e85af0402347636586cd1ff108063c9817d2c66330c4f785c70852521440188070c0618043d7948f2b8208022d7cced1312330ca2297f719aa34744ab85bb059a4aec4e685af0d963fe268ec6cb1f1a3bfcc8d8fed29be54c268dc7050e75262667689891a2f51143658eba9313345c6769445131234663658fe49a2f33b468ad44519a933b60178fc91a2a33b40178e531d663e1401e9531104a346468b8fcc9a3319a448f8ef705b25cfcb198fac9a2f34b433a8cbb0d9a3f54a01814302e2244477b4d15805e3f24680c02f19f71b2c7e74ced805e33b47e44cf1859a1a42676c02f19da394a3d3c31702ca1e9a676ceb31f0a225c7e5497f855625fa671c189111224b2669d15112b12c260628b089973122c2478ec497e70ddc1dc48958b8219a48ef87ad333609acc4c82e687730a8c0ab83b92e6222525dfcef920823f62584d889195d2be63c4998a948709741474a3f82ae44724f6c2c72c8125be852881490df1d3486b48178a2e258a3d3d11b01c90d4e28b809313d9098e41280af813a00f47c34071830224b2019c50f0d9d00be05780a504c600cc0498957005d00ce038807b1c4a098c038807b015e19a401989390122385c47a82d91066212484b835306463eba3bbc2c7286d0d4e0a78377054621ba131c07100f6098c71a8e6d00660d4c712851712c64f3c70b435380f601c401982631c6a39b466880af032603149d481450f4e41cc70b885712f60d4a131c07100f6098c73646f982ae3892332c7a90ff9098e038807b04c601c403d8cd119a602bcb9785271c2d02be057802e8bb3163c1418bf2888728c487f9098815f01c403d80af0cca145c4af89631d5a176428b89631c2e05d44af8ec91d5a110c40b80411d4200a47d78317082a056c34c8bbb043a13945df469986561c543c685528ccb02bc038807b0886199434c86f91a3a347c3bb8eac8df3199403880af0d3223bc37c45d980f6365c76480510bb123be3c982cb286d1be6221807b0cca01c405786990cd2023c49c86f911de33ec67c87778eee2c22477c44300f6199403880af0d3219a404789390df23ebc47780510072258c2838439148523be4b1851507123ebc65c8cb71b4a1ddc1bb8291144221162348c188df310e46cb8e971d92014401c850f3072290c7d7469980f610e470b8e431b0e33447128051007219ec737927519c6206a332c0af00e201ec33486f9011e208c020893930fe3ebc2738ea11d2e3b24303c59b2cb5139e0208823011e015c4a088ee82574694c4940af80e201ec095895f015e149c33240af92be01ec7ec807b09ce181c02080291f5e1a640578f2c8d330104ab8829f02ea1a62303c07b279e38d2273c517092a01ec67781712626390c73984d50b32082c15088f5108a0b64419883708f2425c46f856b052e06341ba972a825719a4038812b0c0e023c49c807b09ce19966f895cf1f39139e27386648ccf0a84483466580f63be2303c07b1c86573c6c3412b80e201ec37c8823008261fc7d7860705064db441b88df0546199c42282d908f204acac28edc8c0f01ec03886f9008261fc7d78669011e24e44118f9d1e1e3d7c15a86070cc9202e2198a8a8d3300fc02a84390d324db4419820b05b2202c05a80c128251a6602a8439031a1e7c0608a3e8ccf241c77545318596564a1a9d6971ce50a0e0cc896e80e301ec34c802f19da0d4c03885171a4205c4989828300f6119667e8fda8507145c10c86690be617e43448283064a1e343bd9795267d01c6232853100e10d4e232835289cf0154333435380f63e1c1a98eb488cb33b434c802f00ae51244b19187262e42c428a81ab08ca2534b79897b33421ef4ccd44658d3200bc67689630a264c5c22191870356139c0c6965100f60a94678807b0886119457c8fd899e3025433d8d65208233e2676c07b19e233b46808ea10a4e3d7a680cced19e201c403d93cf1fb133b6678807b1e8e3ad4334891f19da3be2678c07b1e8e00bc67889630a2e01ec26a859b271a3be2678c669012224e403d8fd8943b4bcc33d497b92c614544f785f50bfa6652491c2cd257523a60aa929e8d3301ec34c8dd8902725e48a446cf86ee522a34cc02f00f6110c33484670d3a3f644a7893889b30aec7d742838e460d241a1871f1a3e0a0c34c43198c8a13c2017c07b005e3f5a068c27711d24ccc0688834805f00bc981803281a701ec069402f805e00cc97f8829225e01eca068dd881a737647a380512ab500be01992ff104a41cc03d8eb5005e287477c402fa5fe20ac85191a51052210441688110076059c33a807b023e515c7a3802f056e131408385a71342344c26c871d2472079c29c800b08f20c64367829c805f515c7a392ff1056428c8d281670cea0a9426281070b4e344c38e923903ce5b940178538806700cc03d80d3102639aca858f9b1246573c6f7492380f600cca858f9b011e))) (q (q (ReplayFast.packedGroup 6 0x43626390a0815b02b40f184c109ce098c056809112ae205c1719445021a3be47ec8f871fb6051c0c9803d056e09e404e882d104a21a483986c926ca3f84005915b13dd139e0868f8709820adc01e82e309ce072c0868891013a20a44208ef9018a26847eb4501a7523be2273c4c105c6098c08680ad1fae3e1ca228fdb04f20adc01e8161013a20b43648fe1105222d443484e71fb214740dc87ad0b164fa42d384c5020e134c31b850089cf0adcc0444c1821a3952171c10d1f0e02b40868e55056e3d1ca2b9317230e06345df426399b204360868263288a2be2131c02f1f0a0436056810d03c7139c171410d8982098c05681e3021a5114048953110564ac485188bb0d963bfca5f8fed12ae32bc7f2450b8c3a02e2131c1e3288a02b413193170c99098e26081e30cea32ec056850b2a620adc41688110d9651147a6966d288a015c0489187262a42c47f282d704160a5c9aa837513aa098a285c4c103c654c495888bb0d965114af78fec898334540f14263a6aa144c334948f12924ab434494370e260b34212976c83c702b40f1810d012200bc13189571f9600bc1708e532a6220ac85181611dee14349224263805e04340f182e11ca654c4412907304033bdc9d48fcc83c70434056802f0542394c8c3818d262e3bdc8208fcc821b04340568817005e19d40f181b923ee0b5c13194450d96396c7f28d3f1a8654c415b85ab02c20802131c8170cea3f2c1508e531a56349c2d581612af21b2c100c82d105621a440890a30d9a13020f1c10d015a205c0f194450d96396c7f685d91fc9078e40b802f1ca63f342ec8fca821b02b4a2b867f05c102b608680ad1986078c04789570a160104c3f8faf1fb23e1c75a86671df1078e285810d288a08040f18fda8403080408680ad1986142c77c81471ca9078e285826303c63e1a131c50b1d69078e08680ad03c6255ca228279126a0b64882893e83c7142c7c3850b1d6a04340568cc30a163be472a8fd912220adc13140ad8402142c08694450cd21c9c04794db1fb63e1c75a8fd70a0e09e40f18ef90322052c0568faf30b63f8488b92070df902b60a594451fb610543d08fd90b4e1b240568d1f1fc11e860a58191093216543d096ac83c719a4014895f1f5e3f640b182b5082a066424c859503c6217c42b91571166655418247278a160434a228fdb0a163e1c2858e551fae3ad4100803d283220b44149157116a225c7ec85a7056e09e43648fe12cba1eb416b8305081a10547d787890ffe1c9c28248979056428c8d28825116605840cc849911465982100c50b04023d1a3d0c85910ae212483b94728a17043468b810d0a16023c020944504021e84661987f12ae19343658eff1f6a3fb479081490b3e244442b96a28f43123c285810d288a080433f86cb1fca16ac3d08eff03221b347fc985b121a3ed23d0c5ab288a00a44af8fed1f6a06640b191f5234a22fcae6456f8ade0b5c3d093d48cff5114326450b8cfe04342858cc3288a225c4e986cb1dfe3e340c88147007a0aac04e882520ee0b64a4049d39a2a043244bc10d288a0804326450b8a1619fe68b810c8bb300f4245867e8a171764247850b1cae60447c4450b8bb2225c247850a912f17642d5820113a6225cafc9657117a230c71188b52402276c0c68a932bed276e28e858509a6626c08384fe93a7274c7f1859f1cae3e2401e848f2b29274e4e98161091e57e433f9455007a06647c549d39cb257e4c6588bb12470004003883f1341225e2ec95f9117241dc45d883f040264bc16b98852945179601385e48bb308047958f490402225c719410d821a3362299c15b312504360178eb304020b84017810d05b2587445c9077290206440cc8ee912be3e62086c2010a66010404786751976248c017866913a60b2cc2d8029193a4264a1b85d50bee17c408681c11f963f3415085d893a708041708533011e00bc4e989571f5a3f3416c8199290220dc8d289da93a700bc1708fad1f96459c16c841502c602b477b895f19da3f32299c02f1f0a00bc10085331d6600bc15082e113a61e4c729803d0132209483b86cd05b23f54a40997303323f324e9c2a105c23f2c729803d091e16ac89c4533805e080429982cd1276274c6908eb293a70b84334930712ae10cc4e94d2185c200bc2478fcb3062394a67ec5a7020e4d82676c1992a3e4d34a404ce5866610b2491c92319b300bc7e44923805e248c66c820105c200bc3658f0903220b64c33948099b3080466c8af9005e0a84491848f00520b8401786cb1cce00f4c014029808200a266cc201005e26246808f951d863ebc8028f55082a09e410582d9060a21ec43c8863212e41dc83d96da95f31b2c7c6498985420a8c7bf49238d963b1a299c5331c820abc7bf48a3a70a4c72299c2ab2fdd11967d68cd91ded0ee62328eb284030804020933102862fd44118cef011e19a4299944529b6141c45189231f5e3ad44e38fe11fae3be416c83b89247248c493cfe50d923faa491c9231d2a2c247584923898a249a451c66929b6511402e87650a321704b2e87ad112a228cccd81e9337a16223b2c66929b6336c34487750b5f339429184b517b514ce1009331028601045fa882319de00bc2d78f951f5e3c1c8008317018a00fc26285328b5f08040208bf5104633bc0178fad1f962c2477b44659f5a) (ReplayFast.packedGroup 6 0x78c1148135032a019c29682b50d9611f2296c6cb1ba5065604793550cd2065209ac22903c619d465d8135042b023c9aa851f0a4219a430a8ca7316643fc10a8688826b08a403380ad03c611b4296816d138666142978291011e4d5433a8cbb0cd2073c30d92d30f025004be5813504f2377a296c5cd323e2bea23ecd9d1c06241c6d54263922e56bc90642158f02085496942298452098a134c669252e487a131c1e3011e4d540318441015a11b4a6a89d5120108a60f18675197602b41318019811e4d5428f85212cda19a4978861521fe0b94a12868933364834114801908f9098eb83991f0b9a11b457d4019811e4d5411486690d0e1e0400c413598422e54615852d125504363ef83951f75019e086813500ce078c04793550cea32ec056866910d608840ca829108da6324c838c2918321b2c36898db0b521f2c611895b185908863348ca7011e4d5428c8a312cba1eb4351999f0c360b9c37783fb0f0267043ff4067826a04340f1808f26aa19a40ca8669026a04340f1808f26aa02b466d86890e9a148c25a806700261302033c08f26aa19a40338195a5e218542208269039d019e04793550cd20a4466d86890e9a16bc03381cf08a263245504135815a078c0479355021a018c22082910cea32ec09a94e72d4206545b38262826b023c9aa8063088219a466d81350d12509404f874d0a461b6c258832b0442632455180db153508865378a7d044229a2220c6153336116c3aa995084c70a44c648433153e2a7436589dd31b506560f1808f26aa02b433487ad3336186c62087810d121c143fe8571326504d6031808f26aa19a466d87650881047e1a284e117b504360f1808f26aa14843348ca70cea32ec28f811f21fe04d4086411f83c619d465d810d0cd2329c04793550a3a1a2408f821525a61e04c5a81358d963ed40b48fe4823f19a40f186890286023c9aa851d0cea32ec056970700321e0438787270ba20a44365843304ee1b440ae8f751e82305c1d28c1e821b19a465381e3011e4d5428f85210a3a19d465d80ad021a1a2cb3790ff0e161d7c969950f04c504363348ca703c6023c9aa851f0a3a047c33a8cbb015a04342f38591255e1a1c0ca861b25a61bc4382871331922aac3638131026a2aa45428a9d175e1f541f987728d8f6324363848b130e1b2c01c8ebb009603420cac1cf068a06545ed45e7821a078c3348ca7011e4d5428e867519761a2410a92d30f0262d468e42158c36179c10a81ce821b078c04793550a3a19d465d80ad0cd25c1c114810d0d0e00643c085d10dfa1c9e978861505ca4a6cccd46fd85221b447ba98c917311b4636589e88033329c969861b0bce0064051410d83c6023c9aa829f0cd219d465d86890b22043468c422982622402086c51d0bd200e436395ef1176218c114827b2bba0432114c2291f691b1e3658fec84c719a465386751976147c96990ff0bba1a9416b8263091e012c0588833106a468c89790a11fda20547f242639d6e3ae4cab881483c7078c1318f868cf7102ca1a460f82ca4a02131c1e31caa078c05682ab1bb209dc01e82631bb116463348ca70bee17c42c0d2d326a9139e5588ab3071e2ad2131d24d0131094e414912f1945078e01782631f0a19d465d81e30b02139c30a999b0cd243d433f867b25e218a4292802f0d260b9c4b082530c1e23b446c82cd071a1e4c363896889cf1854ccd866921ea19fc00e845b194e4aec84c94370ef6139ca1a458184c62be2171c02f015a375a131c0ad04c600bc6eb826305c6078c2928675197600bc33486930b0218a433d8615333643d433f81cf12c21644129860f071a1e4c476896911b21b1e36686d08b230aac166893a8b03098c05689c084c716042c882628c3b1d1c4ab459183c619d465d86690b224bc433d861c8b2333542c0c1e30cea32ec2c085910cf600bc2398eb28bb30424a6445919a0216062c081e30b2219d465d86690bb24bc430ec615333643d433f82e704be187233fc669194e121c4a2949713dd17660f180ad05221b2c2ec861d84ee24d22ecc9571fd9168e4ab846d129d164615581e30cea32ec33d98c925ad1606245803912fd1306236845683c7078c7c481e3283a38fa0f1c0ad0b02376c26093250982078c239c04b25c5078e36580ad03c613042c08eb71fc6510416b877122f620b48ab84730b1a456401e87ad333661ac30a8f1b31e65cfc1828fc3081a1e2440144738b2211cc768861533361eb43668ed288e711cca204591a0864bc4239c2d708e51606a0e84c089cf135c87f44c782aa14348b94473807a082c155917b227211cc41644c19cae139c284859109160b8c0f184c100c657bc45c88b30b021854263999a8b0357bc45e912f3192483a273c5a303c6130417184e729ce3962273c277015a240405d806309ce2a84552846d0b9a18542bd999a89cf02b4148828d06da1854ccd845b0b0238e42e69848898f2e7422d447388e64752260c1e305c619a470a848f0096130472c84c71cb645d416b8cf6898f012c85086c71032398483b8c1b2cb91306025848f0cd2043472d917505ae550405842e3815a36120f1c1e3005e3f2a0f1c26303c6168c05682e3005e54c44168811056e09dc01e913925c21b3423980091f9a3f548da965c83c7078c13142e3805e375a131c02f1ca5078e2c8848b2b2d)) (q (ReplayFast.packedGroup 6 0x1e865e28bb917820e545dd477385ee29a23b8cae1163a0e54578476595562f7c554474788160e7a393c2a31f751bf628d92ce8df32bfc57e87c516011bc60db947c8d8f1c94b324699acda45922d5c5ab1f5d0e8e3b6927b0ffd0e5e1d1839729710e8e56783a315b10c46188972e8cff2bc43e58af48ccf110c653974d0702098a31ccaa70c7a18e458d463b8176493a2f3d99f0b5f0b9c35345ab9f663eec2ce8afa8b2361bc5718395074e2b3a2bfc8070f5249ea232c1ff03fa1fe466584648a5b114453a43eb87d63eba295c4850d4d088e4bc8223052511f621196f107fe4f52232d6f10d4d110e20584070d4d088e834822288831b347dd43ebaeea1be473543a18f5a17044024399973618f431c8be087232c8c5c284f917150b8e0b281691cf906560ca8c4b13e231e41cb8c7e842b310c41241e39cc23fccc468fea832b10341c88c4a81a311b453a4067acaa14aa00cc019005e019c7e440ad8ff21fcc63d940080cf078c047866926aa019c4ab8513015a1854ccd90f501a219fa056c1e300ce023c9aa85150cd2589c05682cb02fe1e4cbd381950716065419883f914560faa0cac3e907ce0d7c51540ad803202b40f1806714420a443349627011e255c9aa8faf042a36946f881951b2e066c435927117ce0b646099103080e57045ed419580323ebc05682151b8a078c03382b50cd2589c6d28a210522023c4ab935510d649c40ca4215803202b40f180670cd2589c0479355042a21ac1718f8686f30b6411042e39f5e2884148846d0b22573c74b421580323ebc05681e300ce288414886692c4e023c4ab935510d6085477582a306ee06566018d7502f6065210ac1e3011e4d5433480672c4e21ac00c8faf015a2884148821525760aa460182e307260e641d08c05180256e460842e3971a05ec2f184331809085601c81e3011e4d5433480672c4e00640568a210a0e0a7c7d78ef9138e082c18b80c5029e0894a4c8128832b018c047809f017602e4285897101f2314c10b406783c6023c9aa80ad0cd2019c30a999b21ea0654165985b21320b8c1bc8cd70bee110c28c918d0996332432584f0832b078c033808f26aa0854220806303290856334861521ea023c9aa851d0a3e0854068c33d06763112033c019015a376400c80ad1442019c068801903c6616c7d08f9b1ab63cb40ae810510ba48e2068c01901a2078c00c8d7d00ce356cc2d82cb015a288414884652cda078c165808f26aa02b451885192912186c377878f2cdd11962e882a1181618ec7f0406780323e1c0f1808f26aa019c4358019015a288414889c71539019e00c806701a108860258499194620c405840d1ab9e3ad2033c1e3011e4d5400c8faf015a5c1c28e8a211fb23f5c7a381630b2a105408288608033006401780671f0900660568067005e375c00c81e301a2019c017867519761ac411040d180ce00bc7c2806703c600bc068985b08c9034603380ad005e375c01781e30032019c047895708fa03443658fbf202e3c243338ec681a300bc03381e3011e00644ab847d197202b436581750a2e00e41488fbf1d8e012c13b8699062e26cc068447d815a00bc00c80670522205c4b1886b0a5a09ec2bf847d1f5916461bb8c188aff006440b8067005e3bda296c9630032205c43580ad005e019c1488fbf1e120ddc13b884488fb0ddc422406783c6023c00c89570cea32ec33493550a26019c1718ca712aa27ba09ac2a3120d019e0f1801911de078c00c80ad00ce023c9aa86692c4e255c43586cb1ba6380c6d58377141e36ec0bd814f14e1019e0f180193072078c00c80ad0d96023c9aa86692c4e21ac1488fb5319263ac54e4019805e019c7c281e30032616c16586751976023c9aa813508860b8a23bc78f0d1d0066033802f00323e12234c04b091e3574af744558eb6483200cc6751976078c22a895f026a00640ca445583c619d465d8135042b006410a81948033023c9aa80630032110209acaf900cf11a433a8cbb00ce04d40f182cb08aa110e334808f090e1464653844288ab078c334808f026a121c5188067059619d465d80ad286e1e3c4f3861b0d4615f42368454826b04d4234c1e300ce616c01784658d9a3f5209ac1e3026a019a171c6690c2a62ca09ac08f26aa616c1658669213250dcc59878f0c2a186c301406780ce0b8c0178067026a0886ae78eb2826b078c4b1813512be21ac28c808f146200bc0338675197602b43348465196a373c6d18377044243fc3448a270f021b346f64465805e019c7e58277005e078c03386751976262409a8fad12c614640478a3112be141c056866908d2329c87f86890ebe11dc17094050092119223bc163082a16ac95f446985222902110c2911bd209e454e4135805e019c7e5802f00ce262409a8fad04420b8477b847717f508a62338ad284433f345078ef6826b00bc03380ad1bae019c0f197071196258c28f8521005e19d465d89890a0e19a409a8ca721fe1a243af8fad04ee1054110900d297e1b34460901522ae1e041828a0b25a5088620a81630b5614d446a88d722ae4804182925d23e904d603380ad052211a45d64067815a078c09a895f045206540338dcd12be023c9aa85070cea32ec6ed82210d9636746d58e0b02ae2482114c0ad03c604d4047935512be018c220846d29aa15fc4804135815a) (ReplayFast.packedGroup 6 0x88ecaf836704450b8e3348ca7003200b42fe82130cea08e4118824319fe07fc44481ef26aa220417190b30062018c29681ce85c719a465384b9246a033ca8a8bdb066a0d0410e8755317e16ba0ffc0930b0104be142804300b25ad41c08443027903465908382805b034402e8019008600b4334812f25d20c44b2483270d221b5c11a82e304c6020c31c818b03ee07d442e998d03fe1f843b8431180860a141b1808285c74ba402e8043046a020c31c8a150e12217438783110fae07ec440412f8cd21a2c00c80d100ba00b4097828508460b8c4378188884710cc23e99b485c719a4211888910be29cc17187e30fba5f3453f84e91501108e00c822b050a09c4021805d0d8e19a4049805922fa5ad41c08443289e0b8cae38c7d179229cc538838f10290b8e7dd82e3309504be00c80d1008601740168083186e18e423f885c820329cc53f87cf1505034606886691afa657c1118333025e00b4080818b0312108c480857709a119fe33f87e30fa22c7a368ca4d157e13e455c457785ce4f54662874b0ae615dcbed846d2ed50406068995f025e22840804441a50a3eba080c0d10cd235f4caf822306c200b485a90bd020222245398a7f14de29c43f19700820303443348d7d32be088c1b0836d066604bc01681ef0e9a247c8f6839f296a1a9c63e810105cd0e0e7dd8727156a5d3c560412f8cd203446be995f04460d841b6836f066600b485e81ff0b22245c90686a716421b9436b82e705c6133c03180b9070604bca5a41ff88823eba0f1c1e31fc107be0498ce281e30b8c7dd40d1805a03c406881ff245a07bc0fd836908fa4a0a0ffc02d0cd2329c00c8d7d042607fc0c4809328564d5496987030c7211fc7fc438184c61d5c1c0999f219907fe068802d186e18e4384888081a300b4078801903fe03440a1818903d650ac876935d2e4e1b42068c1ff005a344431c870901a107fe01680f10cd207fc0c4942b0846081448f85ca88ff1b347ed44238cd2110c0d481a5286a0a56ccf91030d4d07fe01680f103fa081c2e5847f01a103c62198c26805b00643348ca7005a07fc021805d0e9e0db413f80812a6e115c0788ee30f9a07d40f7842322c60a54187917d0272338a3e6c1ff005a1d3c1b6808100ba115c77180f12a6e19a4a1587810eea18041d082631ada138437684b520d2110cbe780190086084c465888914e91d3e0ff8019008600b43348ca725b60c44088874f22c601f4b65474f805a00640ff83110cd2329c409818903ee07a43a787810eea1f32409c01903fe4b6c109942b11461192188cc7d03162204127c21d2fa107fe016866903fe43041b6995f0676088a0ffc02d049e19a40ff81ef08462404a1587ed0bcd07fe00c802d049e19a46538213062206240fb81e9012635f43a7878103fd1d3ea00880710064ba43d787a9195a5f6a188c019005a093c109866906221e043ba8a15195a098c3a782030886204c6be88a3294a338c62048138cd21dd400c802d04c6093c10988bf12191d3e0f8813908cb222444043118cea00b41278669194e500493f8cff08ca0c44236801f1ada115a232c8072ea223644f08bda862307c409d890c849f31f40c5922f10262202016c669194e0064a1587810eea00b4021805d01060214142827f09921d3c18881cf089e093c232884522061fb49ea424f850a592402e80430cd2329c1098189012621bc8be9425049e1bbc01584ba908b1e043348465040e440c3f593d48e9f19a4a158775003200b4021805d01060a14b2482630f0202145b98c7d03161d3c3f688ef08591d3e3e1821914fa29cc53f8a6f14e218dc892402da85619a4483802d108a1d3c0c480931182081409894da89cf0e5c27348c1b2be19a43f595130bcd21163f6842b333e0a4a3a7c02d120e50ac334820703fa1fac3fa999f0d4e0a4c197995f0cd2329c4bc8c610eea1f0c00c821304c6228c881888900c621141ce88c0805b50ac016818901261e043348ca70032084c6be81ffa5a6536a016c907285619a4016820703fe275c3f6999f0d4e1d3c881402d920e50ac3ba86690fd61fe4ccf86a703fa19a465380190426098c881802d121b22240684907a8561dd43e18019043219a463e818b1afa29f4483995f04460dbc1b0836714fe29bc5398637038a0e3c1318a70920f24b43c082130cd229a444082f921da1fb410e8a6d26ba667c1fd82e71146310428548ef87f61a9a476d66915c91c263848e5091b3200c40387af240522e66278c49071e3152437c0930cd222e448446d1812621bc00c8d7d0cd2329c3af8213049232b414f974d0282257c3818507316613042278c2522a21b423e6c2130cd24b6c96986ef04c61f32384c70902d239da080d95f114242f4b3581a50a3a0402368cfdb1cb6026c41590a30a6a1b42465c09322fa228a460c46d177a2e9c5e799b117a121160488845121122fe45181a5062604e2451c669194e1e043ba92d304c65e5a3a7c6690032084c65388a3114200b4444839908da02443a6866929b6222400c8063194e084c33a845719fe12d429186ef0afa1e047fc8bd30f962f42016c1a52cd604e428f874f062600b465648b98266536a3f3c7e10fce324a451c4432d3d218643082fb05f22e4a430cb8f06062ed242fc9172b5e2d9a42ece892096507481d4845947a258a40ac6cd1f5d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1332088caeb0fc62c52044c2a51cc1019e62e8b4a805b006403380e70059019e090805d0d8e0064021802d058e084c2fe985903fe04440338d570baa022414281d7086a0ce41ff83fd0982161a0ebc019058e17f41098669063a11da044c2c70cd25e6c26094db004e023c123889103f60f3c268406782220064090802d058e6164334806701120a144e884348113006401682c730b204442fe806732520484021866903ae0d0419883ff07f61aac02e84c9022e0224227874e80ef01dc2c085932fae3d7a119c2331d723d2c0c88efc84670a0c74f81931d29075e00c802d058e0484021979b30b217f403399290222174402e86c71aee10d4abb8369004e4d540eb9515045b12d425884f083af1b945ba83a880cf006401682c730b204442e8812100ba010c119823b045a359c179837d076a009476f958f1262252c4b281d70fca019c7b3437d8efa0df41f142f380320b1c11698590ba219a48a882f30efa58d429583b485e70064163822d04fe08ec1f187570122281417989cc863b010c188917c8467006401682c730b204442e88213024217f402181ff00ba1b1c1c686692f36355c8a8831d090a0d043b8877d2a2a43d41198a0d26aa0fdc25886a68467017436380432f3654546ab87090086084c10c9355076a0fdc2588233185e0c0c300477180321ddc016474f8ba21a9e08b84f0890b006410985fd008607fc18e82c72f36017436386690e9e1df4b1a9515333e1a9c1a580cb0716491c24289512c751d3e3bb8018863b010c1638331063a1d3c3be838b07c202940c141fb858e6164334979b0982536c013824709921a3450683dd03f626622dac2c70cd216d43464757a6aa1d6c1da474f858e091c1f1802707161d6c9aa4709939a0c045024111805a00641639859024211fc16395750e1101f6088807d2a3641d223fc6c908fd1c267f086cb10b91a667f28665afe63fb2300cc8f18ee307c0e2c63d0389048600c802d058e19a4090868a8baf19a465386910f1e64c2090c1211afa00642369985129e13049aa45af88861edc2c5459d8b3a1f743f18b1c8b3b2bc43ea8af28983146465e42f385ce0bca23bc31118810ec61b389ec83c71f6c3f34121803200b416398590b96006401685af0b3a006401682c730b219a46be81210d1e1df41e88b050c020922090c019005a35f42ce82c730b2084c33485fd02421df400a83d1160a329c11182470d461bbc010802707ee1302090c019005a35f423b859d058e6164090806303c635dc28541e3acda1094c5f4121803200b416398590b3a17f4c94847703c6070409083b126aa64942bb88910bad18061b381ee8baf2f74b7b8067206d15de4488a7a8243006401682c730b216742fe9929071a1a4c1e08cd326aa64948a88b19162a2aec56f8b1702421bcc49243b192b20ec449641e38b3a00b4212842100320b1cc2c85fd325235f423b866903c6175c1cf812103de26d43b2857704fa37622ebd12d12d1167600c802d058e61642e5802d003216742d7c0452c09167600c802d058e1674c2c81e288ef006401682c7042619a404993550d32147c2908d7d25a6545423b459d803200b416386690b3a1a2a2d4d28f2ef2559c3f28b1e8b3b006401682c730b219a42d4877d002a1814653859d2a2a4d5425a98b3326616ba2c9c5a10b263d722d7c019058e19a42d790cf066216d6b1a85e68b5f19fca1a86a132be04ba2d4c46d15fe2bec3ef8ae48b3b27d450645818b6a3dd42ce8f688a5b50d4204852c8aef40c47888ecb1be641c4737452db2be01e2232c8fd223e09221d8c3b132fe2f2a1d8c1fb0b52167486a8e2683f7224ccbf8e2e83df657c4bc829320d2097c355407980f22f8a097d00305fe2f8a07dcaeb0fa22c6203cc2ff05ea2a62016c019014a00b203bc0671fc100b601680190bfa07bc021812f00ba1b1c334807721c227441cd96f3085e03ec0fa811103f601e46be96b480f3010c2fe812f00ba021c03c80931112134203cc05d0d8e01e4296951a81f7006402e80430d8e020c1168d7d2d6a01640c4888919c6132407d94cc80ef00b400c85fd03de010c09780770aed04be300805d11e6020a03bc019008617f410985af0b02044400c804300ba119411c822d010235f41d8845700ee12dc09780ce88cb006402185fd042607fc23245818032017402186c70bfa084c3348083047208b46be85810b5f07fc0c44581808607f41d8844312e25ad22bbc01903de010c0168c7d031615dc4408285047208b41d8896a8aef062c63e805d0032010c0418239099235f41d8890f025e48d4a66412f845a017436385fd042619a4969812e8a5b08c43438665076913462648998876b0174363804322fa00c43d293548763024c444898b0602265a1d7d91f1f5d0e6e021842d239a593a1c1c8070bae1ffa0ffc05d0d8e024c8be81fe864f245c2f3431192960c0449d41ef83de19a46538019005a17f4109867519fe07fc0c442e3928e250c1cd896883df19a46538019005a17f41718d7d03de0c448708223064e00544bb874d048e545401084b509810c9e00c82e3005a17f418890e10cd235f4111832707060ebc56b83b515610e0e5378a6b07622a02193cfaf064e0e0a211c0172d490e0e53582ff14d10c9e3658708862300646be82e30cd2329c01685fd042607fc444994114d5) (q (ReplayFast.packedGroup 6 0x19a4163875d064a28b4a128ca70bae0a541be81c5004e119c00c99172a1619d401782fd09920e1c12887b70cfe402c80a941d1cd10e1e065937086fb4bbc843828704910a5600c81c50bf228b43348325005e009c14a81119faa172c0884295838a00643ae85f9145a0d5c323829486af19a43b54295838a00642fc82c7284a28b433483250eba542c12492eb07ba0f1409f829506ae174403b8576852b19ec14a435783fa58b4101424da5d20932171c66913a2329cb9782e286931b643718798822345440884323a86a102c18ec40923ed0716017802703890c4633f8fd485fb32ec6aa42e388660ec421a423b83121e82111c669011e31020ffc2e11ea907ee4a984ba83af2744653842b0c75071667d8fc881df015c05c93e10122010c19a834901de25c41159100835b19a4653972e8337394c0b58fca821b0a8c1528e4c81a312e4377407d8b223eb2013c0190cea009c03e8cff0c2a666c3a5866921ea329c2fc821301a226dc3d682510caa4bbc381935d32921bba068c6690c2a43d4ccd8ca70bf24bc41099435198a64b43f6970b0afe0a1c12884db269501f601380718cd200642fc8688805b1854031826f08b635b448486550e661cb41a584db0ddd009e33a8cff005a009c4ab81c5003201c43c389f50f26330c861877b0f1a0094048851100ba1b1c10986ef09ae4dbc2a2858500fa448c218822280fb19a401381c500ba1b1c01680710ef61e3400c82130dde135c2888957004a4dbc2a285af0b0a2f6c0219075035a020a038c02d004e255c0488cc300e201f48c786f52252597203ec02d004e255c00c807112d219a403e89f5129625943ec86f306ae034407ec9eb1ea5034629282190cea0e341638325110e24ec4a182fd047624d2038c02d0032009c4ab8091038a0174661913d2de601c444a81e9231d01c6b879633085e0432013c019038a010c0168cc30cea009c19e8339067632ec4a6917d1aca33e4675887503920b9c4fd4027838a017400c802d004e01c43c3879301a210ca038c027038a017401680190cd201c403e92bb13a20b1c1cd407d803207fc0164071804e071402e86c70032010c016821300e227bc95d85fd0472233c4ec931280e300640e2805d0d8e00b4013866900e24d54012807d01a35bcc23e842e80fb010c163832502fa10842a9855100fa07cc041983701fa5ad2038c1c500ba1b1c00c802d0cd207ba013c02d1986075c0fd809100e21e1c86180271dbe066a013c1c500ba1b1c01680710f1a0064109877b0dde075c0fd8cc321861e1c2418027004a010c33496f313ea034411185450976592426d824d2d6a43d4227895d19d23ed2111ca0d2c9233a47dd40d18d0e0c42038c1fb003200b403889ef257608e4663407183f6120c04781d7003219a403880d10d1e088c11a82e31f76252c4b483a712850b8e00c89f51422245c17188148447006401681c503ae07ec047848300e20344013805d0086093404194392476154a038c0710059034600c85fd03f6075c0168cc30cd21cd4068824110be43a47dd89e331b61b2c93740d1803217f439a8027038a01740168cc3044608ec068819521d23eea068c38701a1088eb798043261107ee00c81c500ba1b1c016866904264ab4a6d81ef8a2a144ca8a868883af0064191802c838b00b42d181c4821b255cb1985bb2e1e25645b38947129625a493f810c838b00b400c866903de075c0e2832f067207ec21641c5803200b40f781d71986084c10c8669063a1f0c4bd89ef25761e1c65389d1044616d42fe8241119e2d9c216935506d6259449a82e3038a250a18ec019005a07bc0eb81ff8cd210cc0fdc2c72b25075e0f7802d198619d40eb833d065e0ce419d8cbb196e359467c8d0d03860a4c6b4827d03262a120ebc02d0032084c0eb89ef25761e1c2f785fd04720c720ebc1ef005a330c00c82130cd207ec0eb81ff255a024476f90c3033724c44a5894713d63a3c76e8e1f03363b6a0ffc019005a330c0fd81d703de084c33481ff2bce01c4467886b0ba611b42d585910e2a5c72038ccc326aa258c76f894b126227ac76e8e131c3e054c03841ff8032330c0eb82130bfa233c9aa89631dbe24c44b4894b13d6387c1d383ab1286090449d41fb805a00641098669064a1e4c2fe81fb0e3e1c845908d730d9636020f7c02d003219a40ff832513de07bc1be832f067210ba1bec1ef003207fc016866903ae27bc109837d0ef64ab45828091071327442f3437d83fe50aa0f7c02d03ae07bc19c995f07121e341be438983de0cc401681ff13de1cf400c995f067219a419281cb198619d41d486d7071211b41da43a983ae0df20f7c01903fe4264164802d13de19a419281cb198619d40f7830d065e0cec65d8cd133720a4c3448d6932fe0fdc2a1839883df00640ff9099005a330c334832503ae27bc0e58213075208d44bc90b507ee120c28988cf25364ab4270871703de11b429d94d5227d0fde6618b670cea4d544b289471296250c20f838f12d23eeca1a867e875300640ff802d198619a41928b6703ae27bc0e5867506fa1e3423683a90e7a0ed656d8ae515fe107c57e43a98db60cd418f84e126ba115a1bec019005a084c18ec8cf05e7331c9aa41fb919e07ea0ffc0190bfa00b4109867503ae07ec67f88ce83f711b44a7935483af19a465341218a26) (ReplayFast.packedGroup 6 0x3f82034c07b1fa900be17b8aa4804f11545b38093090d006633a86690032009c0e2802f0be60bf40348091003601f425080708037071403480270cea00bc17e8669194e00642f985f90036274403b8a2d021a1e043ba87f90fee1bbc06591cd045a258a086c1c50032009c33a802f05fa01a42fc8077145a19a400d89d1194e0a54a7980cb085a4b44cd7836b26ba17341148268819719a403b80270cea00bc17e806903ae006a03bc1c50cd201a400d89d10032009c33a802f05fa17e41718077085e0d9c1b5831080ef009c01781c5003217e400d950b058e1d741e8835704921924ce48ab68037071403480270cea00bc17e8669194e0a5400c85f900ee032c516801b00ae0a2408684e9045104360e28069004e19d401782fd0cd2329c14a80190036032c11a85cd0086666c40286452afd006e0138675005e0bf403b80cb0f0207143348069194e00642f987750dde17e45169297052a542c00d84e9021a258c25c81ac821b3314086828703fe2aec55a8415075d0a1e274826f0be60c7c14382512296017c05f846720c2194a18fc4e924d608a6b8590b08037032c0138675005e0bf403b8781038a19a40348ca7003217cc3ba86ef0bf228b4131929733364f541c389630972006c0d6c3110122094402f8908803702443998fad3342017c00d8228819701dc0348027005e032c7ea83230cfd032e03b8069038a19a40138675005e0bf40488ca7052a1c0c065874d0f31032e0e28077003217e4163837c80ef00640e280690cd2009c33a802f05fa329c14a826f29e601dc94b80cb035a0e0c39980ef0695032e0e280770032009c065880708ce645c143831e81970714034866900ee4a5c00c94f30eba17cc0138675005e0bf40488ca704de1ccc39684671f5a0d2c02f831f10065d143d486ef0196006c569431f80d2009c33a802f05fa07143348ca7052a62fc2e64077803201a40e2875d064a19a40138675005e0bf46538295063e015c0d6807703fe17444f5889d0f7a1b9436b8b751faa137c6438c8d331a1ce41b884ed16c10c7e03481c50cd2009c33a802f05fa329c14a8fd508ce0c7a192c027005e0c945908fd4864b01a40e2999b0c8a19a40138675005e0bf465382951faa0c7e8a885cb190903ee0b28fac80d30714334831f00d2274400c80270bf20e243d680e7226610bc1b3835f06d2645c9ae80fa863f01a40388669063e1fb41c4431f80e201a4334838907fe50d2188c467322d0c1eb71885e852b1ac450e42818b4e1412126c1b10895008e3ec802281cf17e4073423d8e4a0fd211bc05723d508d64a6972e83f717c4ca2419bb23247c20c3c34f060d0446582838881f747ac2334069803207142fc950b005e009c334806913de0c940868fc91faa3acc729848f05b22fb4a3a4069838a00642fc8069051250242f9950b0cea00bc01382fd0cd201f451681110f5a5974ccf85e72b7a061c1d087ff0eda0e8c3c080fb03161a5c49689e6830f597400c81c50bf228b4a0485f30cea00bc01382fd0cd21cb40cd86fd030e03ec377419b8fea1dd484d87b0830f00640e285f9145a542c93f8697030e2202088c02f004e00640e2950b0bf201f4516810d033600640e280690bf201f451681fb122e1ea43d782890222195430b94090be6542c33a802f004e0bf4a00838320ea08d4c80823d069613241b9831f070108d608683b883f700bc01381c5003217e4088950b00fa28b408687ff03371d7c0cd4111838a00642fc8069051201f451694090be619d4017802705fa19a439681110c8a666c3d787a90fd21bbca0086a505ce0d1427292e9099232b425d419b9f923f2c7298fad1f9a066c4b7809a8223071400c85f900fa28b403482890086627c12640fb819a199a03ec02f004e3f543668fc880d3009c034861d038a01f400c802708ce17e432d8287052a00bc3348327046a3eb203ec0690cd2071403e87ad333e59746538295003200bc01385f30cea0bf4399872d064e440c07d87750fea18bc37740fb804e00bc088407d852a01a40e2802f004e03ec7ea81fb0f6601f42ce90d7122e08a47d641fbb336191c33f40fb852a00640e280270bf203ecbd9807d805e009c274891725de01f2088d2e900f903ee01780270622071433480190bf2179c19895be80d300640e2802f004e17e433480fb022227bc3448fd50cfe50d41a0833f00d200640e285f30cea00bc01382fd0bf219a4344878d0ef61c843779099075208dc11589ef286a0d0427292e5004a28342a281fa82230a5401780271f5a04441d582358032009c140823504510a0600c81c5050200bc01382952a16043433481cf0c922ada088c39b02220a543ba866904c50eae07d83a9803207142fc80272f650446017802701f604421cdc02f004e00640e282951f5a03ec2fc94f30b3a3f543ff89170b2208d4bd94381a9da1bba07dc019038a19a407d82810c8e073a07dc019005e009c0e282950e3e17cc2fc867505fa119c32b861700e21c0c07d89ef0ef6233c99092ef0dde0cd41988cad09ca50d445082e7097615141c082291f7503ee017802700e20a5427480fb0eea3eb4334826325d208a207dd1511faa172c07d407180e207121c0c0fb1626105c80182f985f22b12193c32710be0d041c04387803207142fc9098852b00640e2802f004e17cc2fc867505fa))) (q (ReplayFast.packedGroup 6 0x5d4b1086f1125e35b4b6f94d480570be406980ef02a6081c15c8fe11bb23d1c01595731f0e128401c827704a2642c9bd810b1f920ee416b807510da5aaa1dcc0630c2a406422d86a908165aa2128d5731f0e00e43c5817f2c4210ecb04937b1f92642c30a845b27024d22015cf4705723ebc01586071df100ae7a38faf082a376469a8d4b011e145cb1081750d82642c7ed86f1090e24bc00b802b019a032408280a123fa045416787830bf62d8c13782512f190ae63628f4708ce20cc0e388490a01081e3628206846b1acc7e9420781a6054c0bd80ef1fc260fc8d08207059d054e3628152839305f42e3878b0852080cba88803081607220a9c0ef01a60be47f08dd91caa0afc8bd882b234a054c7a38235247e3be211ac0ef05f2034c7f081531caa08d40bb8f471bb2056499e42359e8e376472a82bf1f5e10540af82d314d62ad491694e482a712146ec8e55057e45ec4128d311a6a08d415c8ef902a61984b918fc9321600b63c585c70852200c0be80910f5e1ea41c583b918a20f942f982410059054e77c850f1bb2395415f917b104a41cc41688111f5e054c4e395088573171c24281710a2e0694b3596f90572395415f8faf02ca0b4c48b8b7f1756157c5d842358b8e12146ec8e55057e45ec4168811046a11a40be852a88d33e1c72a82bf138e5e1a11acdd91f0e09dc2e38e5502e20694b7c823505730d34b948371219508d67d782d502ca2e84a918b8c824f05d428b942108d21542077c6c501a60be47f08d3105723ad4093823501de0be40698fe105723ad409384bf3216395415f8f470cc21b047ed94451f9210e424885051df2143c97b94648a0b05dc0ac958b0b36041c416882b10224694c4981e7031a0bec8d89688897f395415f8f471f5e057c04d882b234a160211ac0d32d7614147c38e5505f2034c7f082b91d6a049ca98882b234a209441688111e8e3f2435f8ef90a2e0564c49818d1375049e69a8127046a642a093c8231caa0afc25f85c7024d12fe4118e550b8e05f42148203031a06948208ef8824f208c72a8f87007a3ebc25f81271df112fe7c388231caa05c40d284bf2df10ae606982f90afe0ae42bb85051f9115de7a3819909324db441b91a50aee55cc2c98fae85733d1c0cc8f870572168c250944526ae3f7a2d1cf8715223f222c9cf470b03166cb72457f85f2126406988230aef5c4c72a45539b1a064c6c5452b8f1610a440184db85a2419c1f343f1abda0fc441944d1825620da25fc2b71f5e0b540b28d6d1751071e9d38045038d101e0838a48838f4e9c0ba8017014e50443cf9979038e0d1414682cf077e56f403e41c7838e6574c6c840688fb0a24ca94407880e01f2234c7831449034e17c80d31fce3f74245847d1bc211a475e84bf1e9e519c08588bd118644bc9008075060605741c244bf9fba3784245946711764ac425f9707127a3c0225fce5d13be45ea234cfdd1fce11f42348de088fb3f7423dc07b1fa20ea63658ff5288a2232191d7f31fcd0bf600093b683ab28bc2b440d38d8a034a0abc2fd288a3afa069c47d05f20c8c7eb84bf01a6055c1538dd91e8e3f5c2ca85cd02160ea47d782c52ab1055eb838ef92a423ebc15e815708f602f4a2092511201034e25f83231bb23f5c23e82f91f0e128413b81d51e8e19840698fc93216018c30a845b09a6042c03a94b7103d034e6ec80392bb6206406941d585725c1c77c86612ee63f24a20890105ae06348cf81d510e512fe1918dd91fae0be41c38eb4864711f417c8fd70a120c8c2688f4709b63ad42958faf29fe233445986c132163f6ca229185097e3f22295c0570082023c16280a102e646148d3850b1df2063416b8971239e0824b84884e89b73f5c7a385090932136a268cd3509a23ad411a953c89a354847d787690a121264360990b1fb651147e484390b1e1314268432386461416250944532150c8e7c382b91fae14247e48439092214141918eb48a0b124421c8509134913a62308d3b2a6e4e444b344db833240e4c4743ff900e0ffc3fe44d18cc2502a25bc4b5096e04fa23ec6c508f912863608fda890b395418f8eb488fb0be472a8477afe63f5a233cdd91d6a57b47a344658576402222ac109020e36f2226c06328d25c54b7a90b2889737acc7c4431889a641220fc10513210ff6b72803b250221621fbc27d249a5f7a1fad38f2b550f1651d95aa8773201c401959f0f52656a1dac16b07690ede800847b1e0d0ed6a8b846e869b171c3c5834c87632a54cd943af821653221d5c85111550ea620a92c88743042c2cd84fe873756ac9c5945e870f012c8aa438382b62c9212ec25d05190e062848d12840f171c0be84290f165d44103880706e204621bec6532f86196a1abc67714c50c9eae89022864b65e489343238cc2082c16c90fc863f1264b894311aeb621ea17ec04108c2239a17ccfef0d8a3f6217bd38b0a6d0b8e2d3955081df461492393c7277603bc0e14287a422408a134d6032e2508b628781932c26215a114d8ff0f721d5424341ff8576054c04e882d1022280a093c153055e0ddcb9f809d05ae20b44129721102241cc0c6812683df495c1db41d78d761b3400c8fde838b355c59040679c9e019a0d6c70306fa1192086c66b0c4d032e00c807180e21b3435d8fde80fb400cb3482f880ef12040f740719952) (q (ReplayFast.packedGroup 6 0x127400c848d0d7a3e4410b82770212535a04fd4e7093a006435e83211ea2027caf28fe88c03180472e8f8f2a6209dc41688292562204489788bb2ada3fec30a9241293a3d3c7f791d7146d180624e80190c021af42468e5f1f22085c01a95948c03127400c80632cda0244a2093b127c2130cb8a9469008e116c1999235126517ee01b993c8be318548c68ca109c117be0ba85171905179e00f8d6d2dc116ae24e86cd005515fe15186630b55027e3c3966d13524f7ca70866b013e1a442bf87110c05027e031966d0122027ca20890128d24f840dd91dd066624ca091c3770322287c41993f30012001c091829c85070a0c6dc8da90322366a2ebc5d71ba236dc0a48da68baf64544cf8db08ba3023c4e781b930ee56349c491f6847b464c11e887e8b97135c30a88d28b774ec428545b5890e144c26686d90e224b3211ec5110122121c33589cf0032510426b840926221eec90982e929c209ac383823d0caa52222d7c17b227a510c2dd8511011e45dc4ba85a3133516ae28788b687db1c841f644698cc211a22d1c08f127219bc0bd94430b7644f49d7897509ae1bd22cfc46d2e2d115e86284568b2f0dd48f742c3858648c22c9c27b0a09160608585b1031a06e4b9c8f028aff018c048895509ae5ba4a6a457796b622922afd5d30ab3135466e4553868a5ada295c1a92e551416062814f062e54ca234c14b0a1a0ac4234450193aa136eb8a845a89b335b4270851f0275134e95888492d7e5062261c1b912010a0e1418552897f04540838a4688431d642104027a41a1d6401344a18ec215621dac2c3076911a623486d289175a6c242d38b268d11de75e932d1d5511a61bb97c488cf127400c8465a9963af221fc15119e510eea4e8ff088431d6c24343b180ae130c1d8808287d71f0c01543e7a74a2d621dcc2790bd600fc8cf95f32fe90ea641d979887430a2497542fd85b63b5a17cc31702ca037210bc5971fe103be01886e9042d01a65ed8d6d2165006e03481d7003502be61b92ef216a355ca5e406980d21b3400d40699fba1b0c00dc01b015e01a435e86c5075200647ff401b80360bf4057867519760be407783558032071a077c05d0d8e170407742f9815e0bf400c82f885fb02bc23d86c5015d09462128421069502be05782fd00822fd4677801910463f5c7d782511fbd0bf67f0801b0b8202bc411835502f210a417e8fd7104613242628a7702a23be21aac01b015e208c7eb931719de2c3c2628faf1fba3ad477c87690a1a14dc1aa88d481df118469d83a12a6d02be72a801b015e4c5c75a801901dd0e8626e84d70c2618648b1843f139503be1038fde815f39547f0801b01de0e8481e9317015d0ede489846510650e86077953c86bb245c8c842fd835205bc10140ef9fba03bc00d82fd085249fc3c58fd685fb006c98b8eb500360afc85782fd105a0d7217ec811003642bc17e40ef803603bca2284a11fb90d5640882fd938e3c2a077d0af262e03bc766900717863c4a077d0af057e03bc214927f0ebe0bf492a8f070a1a055404d91bf10550bf698b8eb481df0afc29290af262e3ebc1f580ef1d863c1c04d882d10220edc16c919481df3ebc29290af07d60afc98b80ef1d2e143436740ef8f5a170424a80ef0136063441283550f0902be1038ecc803700ac00d80af19de4cc4411817905fa27dc35e8fb916123c0a17ec02b003602bc99881791f5e208c6778fdf1fae094677c8237818a54620d3c03d2b7502be057802b003627f472a80af8056006c33a80af1976069c128823705f301ec15cc6bd1fa508de02b84612cda5bea0d3c0af0056006c33a8cbb046e094435e8fff1a9e171c3c394032c4605f40d382bb1f710946057802b0036071a11bc02b003608dc75c82071fe108de057802b00361af4bf98fe883933aac1038f90838f1af43a140af805609440e481c70cea33fc7f08d352806171c3c3814302fa05c477c8237018a3ebc15d803b1a6a19d467f8f8719e20c5ca4b854d097a0394421882b015d08de64b823683930724015425180563f840e481c71d6a09447ec82dd0b8e1e1cb1199190cea33fc77c9403028605f426c949484a3006c7ef420785ba126c33182a511f223fc41982fc8393006c7ef86b71fb5071e23b8fd8834f3afc7f8931f1e05066e0b381651f61054e1f283e7058e0ca2090c3ff199d03be9ec809a81a7481c84140338fe60e22016d8331e7d00ae17c80d300563ff47ee802d006605fc0778f4f02423c04998935f1bc104867ee807b1fa255cc7c7878b2c1212f435e86cb07523fec7fa8de10c2a00e413b810b188e01d475e881f00c6232422d84d3074103bea4f834d14021c1c090403385f2034c0158ffd005a3f747db91e51e9e00cc5078f0080673f7403d8fd1005a1af41d48ffb01de071a016cfdd005a3d3c2cf8e5d00f63f4424589df0d7a1b2c7fd8ff5288a64446f0402d80661e2c7ee807b1fa235246b585c702fa10a4401815309b61af47fd802d0391054ea4f817d0b8e1e2c7ee807b1fa235ac28b9525034e492435e86cb1ff63fd45ed819a80673f7472e8fb704c200cc7a7815f301a026a019c2611f6e39740a980331e01054e2e382611fba397403d8fd1091605c428b82d308f637848bd882520ee23c475e9441034a59ac48b92cb17e2155488987fc80571b1401540ef8a2e) (ReplayFast.packedGroup 6 0x2c840ca8fba886f10dc70a447daf8e0174ad94437839610dc231847d0bf20a240d9848d0d260bac16e8c15060631aa246d73b086511f621b848d2a72184c021847d2f8e118c0e5869305ba129454386e50a260bac339848701263b7c3f9448d891a10da3fbc5c32ad510de70a804303961a4c3db97c72a7210dc17587e708a6024c76f82dd0fe726b43f4c1990fd11f9e22f84a481c7041c07147b78fce394a218c22708621edc70a47e9832238a23dbcd850096126c3db8e3e82470524091443185c2089c70a831108c61294b9d87e908621aec74247e98d763922246c463094a5cec35d848c8fcf425472d47e58b6e66aa3f0d89717dd1f7ebe3953908be54ec25284528fb720c410d47d9843a418a3ebd53f10691ede01c952f2675089e11381c706423adcb17940f1bb51d464d88fca838f089c0e387b70ea11f362db92a112ea66aa3dbd62508b11d4671987511d3d1c3695099ab0e1a0b7e86282de8ea31d4422c87b7094a4cc49dd81431dba3d14ac08f4a888311047a247b788c61d46a078db288831d447a541c7888246f40e345858d7617b20e3c6cb281e071a247c5b12a521a9a220c2270882123a16fc2df0b0912367428e692e8e244a220c48d242a361422086f78dee394a220c45d23d101ee03d84408f6701ec51045e380f6178a3d8c07b138d1ebe03d8bfc8f4b01ecbb2478380f632da3bdc07b1f5d1dc603d8e708edb01ec7b2476b80f6342a3acc07b1a1d1d5e03d8d868e9f01ec71a474380f639ca39ac07b1ec51cb603d8e6a8e4b01ec817472180f640a238bc07b1cd91c2603d8f5e8e0f01ec6f846fd80f63762369c07b1fb91b3e03d8fd88d9b01ec7f046cb80f63ad2363c07b1a611b1603d8d348d7f01ec7ef46bd80f640d235cc07b1bed1ac603d902c8d5701ec7b346a980f63d72353c07b1df11a5e03d8f148d1f01ec775467980f63c3a333c07b1e19196e03d8da48c9b01ec783464780f640c231dc07b1ec118be03d903a8c3b01ec731460180f640022ffc07b201517ee03d8dee8bdb01ec6fc45cb80f636d22d8c07b1f0d16ae03d8f9c8b4701ec6e2459f80f63cb22cbc07b1f35160603d8e4289d301ec7cf449d80f63b3a247c07b1c2e089c246940f1b0d1236cc3807b10463952113c22708f71adc7f2435588be17b2113c35508f612341138ea5281e36ea113c48d1d3e089c6d9448d9e9a38cca788f45212a3a7a23dd1bd06a91186cb08dde86ab0c841aa845980f63d1a1aac07b05c2208c35b8ecb281e37ca190c07b1fad0bb603d8fda85c301ec72a42df85da160a0e3c07b104637620abc1090a09027e7e4807b8642127423d80190d7a055c170807b1fa6027c23083551a5218640e38fe90b6200ec8a79479020e0b7c414850731163c0c420818d1342030422c41c786aa027c190849d08f6006435e815700f63f4c23094d5038e35b47f882e10b6234a430c949b020e3c0cc458517031a116680c96a70281071e288847b06aa0b842d88321093a006435e815700f63f4c04f84611a5218640ac914f020e20acc4591a5031a079c80c841d05d23ffc2dc87b082af01ec35e8321038e127423d8019013e397c0ab8fd286ab1af41aa443b8bf228b21aac1c7093a11ec00c8ebe864312741aa847a86231adc72d41c7838e0b8624e809f00361af423d80191ea1071eb0f81c708f6029424e847b003227f20e3c43b0d7a127423d80191cbe0b8424e847b00321af40558f91038e0c84188809f00f613a47e94311813e127423d801900f63f4c230805d011e353c33a8cbb1a7611644e799c709ae184c87f820b05425ea437782cb0e5a1e047dc865b0d121054138865d06220c1221dd61f05c3027c21d82e1091a1184055847b093a00641758ac6891b10ec326447b8d8a11ec04f44738a2e11ca242d82902ee06e42cb968888e705d42a844679fa6015475f44659d560c5c758443b813e127400d42df898a041c2428cae81630b7c0584005800a002c4d042fd80ae02e40de90b12426600417442b9907e41dcc4293b6852f00dc9158074813f1b1403d809f1fa2027c03d849d00320ae2137c51d090d08f62f08486813f027c11e8de082a70ccc0a9423d893a006450b422784fa17ea10aca7f09e6291a0e4c2d905f9027e04f81c9014a16ac10a809f0392029475e848f11e220cc84b8849008a1af47fd82271e9e119c7f39561274e3edc2ff8f00844f352465d84651fce55cc2d141359fc63ec409a8efa842b027c113809f014a07260e4823d1cba277c75e82d9042a45ea11ec49d0392006435e99c71d7e397c02592df2945072604f8cbb0392089e35e8ffb00c659b40488cbb093a1b34a4685ab1ffa3fd4b5087ad0be6185413796d3136e28c42e584d722e1072624e80190d7a397c01a92d9256222ec21d849d00321af472f806303923d442c080b88393127435e80191cbe59b411e941d13ed027e04f81c90d72089c24e801913f1089e35e82770072127400c99c71d7e123c02594a30542082c65f883310c6425c1138225233e0a5c2f4865d071e1a2c1658fb8839312740e480191cba3e3c2398ebc839312340e48e3e891b1af475f84731cbd027e04f8679093a006424e859e813f32ec300809f1f1e16ac13b82a129ce3d3c36686bd02163ff47fd80750f5a185440d86a30d52425c32e97ae842f5fac112409f813e)))) (q (q (ReplayFast.packedGroup 6 0x1362422cde327363c0a41bc0fb0d7d1f5e0ad877a8f6f03ec72f45eb8e52126426a80b0855b17ac15697928e2b1f5caf643a98f5a16f41d44503833217342d384c9020e13145b7832517f113469a7936c88fb13140ae810708f9126e08a94ba875327148e8848111560ea42c3447daec623449da447192b61a8a230c67714bd111e155820b10222104103829d26862682218d2931b510d76baf8fd2840f437404d41c7b06a0502058c44711522324281405382b200ec08385a7098a4bfca3c871d104a20a4415847120ee21048d290a300a626840ef81e70a72001c058818681f703ec05581c7040e089a0e3c52509921a4c05582eb038d02d676e80a501563ce47a298e31e56082c5f980b51ea646bc1194127824e2b3416ec5bd13d5049e5668ac50b7a10ca091c5b72ae605d409387cc81f702ac218809508c203ec29280a506b903ee07d940f024610c408382dd0d2602ac23e94f12c5e235444a44618862025409180ab09361494230835d2ae613449dd8463094a2112268d40f10c5126e16e80fb0d2602ac08388d50e2911f6083869311aa376a23dcddb11a63772218c12301f61a4c05582dd08f6041c43d847d0b6e0bacba487e708621574467443181561edc218815924cd11f6055869301f6048c24d87b708620b7423d810702b2134443d847d0d6e3fb223ec15924e6499c7c5847d1f9911ee05587b70862048ca0780fb1526376c08384d11fc611ec01d84632e9253ac2c68feb083a5e0c0f347b781f61a4c05582dd020e235224dc123281e02ac24d85250862218c0ac84d10d663fbc252846308be1eda24dc49b0e2b1acc7f3449b89361acc72e449b80764bfc412882920ee2104c4193b68573118cb9d4123a81e126c05586fd106e1b4c38a809500820ae4190835d30fe4cb43bd81750cc60a8c09142b98e2a20dc3698107281e1bf42d393610d4e00a43bd96e510b20ae442b4715a81e1bf4170881502b21c54933809e8e2b5d0c38a48d58a4a13142648ac905de2962469c4c502ba041c9a88001020e551a177d6b905de0d0489048cf9f9e3f5420e85b30e5231b46888c6e913b3e14b128f8c90f704541758a4e825705648a78199025620aa437c4c9297520ce08585a724451f869cb8fec8f4f0c8408a98168e4b16cc2d387248e2b16c401e815925f5183e28f85212a2a5092265d8190562609c46a43b7b0823eea191d20b2305071e16e954881f71a4c05580fb0a4a1c520d9d5ab0cf106a600d86fc81f7183c26581cb0156089c24d86930352671c3d380fb10f6376a07dc1cb015602540e383230bf21a4cce385c503665e241db901b106620d495888a72ba603ec7d682bb2fbd0ede6eb83b71b991e9e34980ab0396089c26599c7093621ec3cac6b71bbd06a630781a9237a3f8a307c4cb039602ac44e822689970c8c0e580ab044e02540e3801b2c5e1a4c26582c705ba0bac1528aae89971a4c05581a90396089c04a81c70f4e006c17584cb05ba0a943ca87e10076183a3f0cfcb01f605c4536460fa12a183a3cac2dd012a1e54a4a8ef7212a3bfa3d3c1cb0156089c04a81c703521a4c3678fe3099617147e690952e923fb2265c0432e86132a191c0ab03960c8c04a82270a4a1a4c38ac4c905d6671caa443238d6606a47f78e5d0cca46f419144cb88be0174be395392a9a1f8404241a9a3ce06a220bc4c52b564e2c29c41a98f4e105c43781a919ce1bf4cb085b08353503c16e84170f4e02ac437877b0396025411385250d2613140b488cf0cb606a428e816d02764cb417580cd0b462edc18b84cb0e2a2eca467c2370ef51e9e8f386658d661b4a20bc2070cc90ec61e983b085830b043d343eb80320faa057c043015d0eee20b83ba8fa7171c3e9443d8dca10f2465c4813165230e28f94ec9183128c00c48bf8952006245ec4a7003122ee049997f1c26023c0a28e290122066470847a780761e9a1adc49106b507ee0fd868a877705a41dd48b785462dc221ec6df0879227696086fc912b3f9484a8fca90df479c00d47b79fea42547e846658cca503c6c24665803616fcba487b705c2117cbae437fb0124072188c52106fd071e43781c7113a081c1888e3f112a329435d8e6086230c4423d86b70cc9228e61d97cb1861228687f868a913b479c4374895b2c23612449c45f15ed2236bf9904e910f37ec43dc10922851566ae984c50212163c2ac48758ed223a4037486f838e0b842d89535064121b603d8a090ef5218e3598de090bf3e1434e8f8a85f300f417c41c78a4a081c0e3460f92263ed4307883290a3105415a830486bb089c1ae843087f70fec672435d86ba214242ec233149121460e58693022a041c17582db149d048e09186a68707041c1c1435d88c258bc1ae484585ba1acc64f435d808220dc24d85b10da661fc33182a10ef64d5c35d8123031a066436686a72d160d7436748378d26642a230c83708c120ee353939b0df920de05286b70d663fd23efc59b2f09118623086b71d7511863ef86b708c23e32418c5b7015224e23efc08f0d26010440a93bb0fbe1adc7c6993b1066244c9e181911e11205635b82ec89a306642689904886310c472b443799be39d2218c22705c210c421b8e14902716ccb2647f39b0a012c3f990772bda396221bc4371026012c24d90930fe5204e21b8d848fe720649548d84891b) (q (ReplayFast.packedGroup 6 0x1fb43f085828573049c017813d0fce02ac0838115057210540ad8175165210cc10e928d0b8613642398b2f165a56dc2778b30857303ec0938065020e04f46ea8c4d1f65049e3f3921500ca04f401793bb0102105407d80ab038220ec545824f080d020607d8fb8805f049c032802f054a03ec1d78de2805f04f403280fb005e020415c42c38b4e55e486d96e4857331f40c5826d820e1dca040c0fb00ca3fec07d813d00ca1f9c01780811cbe09b42d98fff05721b047fb426d854a16dc083826c8103019407d80810b363fc2040c13d024e0a940838080824f01943db402f805e169c292813d0fce0194127815d0316049c53d82dd14e5049e07d88d31f662004828402f827a019407d824f005e3f140c58c7d082a29ca040c159040e026c0cc882b1f664694b72402f8fce04f403280fb005e0204252845f1cbe0a940ac809b06ba2092040c59b049e12cc7d9402f827a093c055806505de1f9c16185b7024e12945758081005d0b0e09e87e700ca03ec0558325101606647d98e8320a21054b4890db0585202e54785c313d6202a3dfc45f23b51e7e07d8ff123f23f4a09ec0fb00ca04f4083870d027a019405582ef01f613241bd82d915911e460ae81451e391dce264837b16551c36264837b14b10f0e53b837b898a3fa216fc159313504f63f3813d02fe01941bd85110b6e1f94950878b0f220b7a1bdc37b027a05fc998811501f6019408380ab077b070441d8a4886f71f9c032837b0fce1fdc09e817f01560ef46bb995d2d161e7c1df801719390ef607d8065027a55cc3f3817f2662041c3fb83c3083a04541de43c39f5609a470743bd81560bac16c8b5283b703fc0ed812a827b019407d8ffb01f6019409e8839020e1dcc20687e710ba2124815882d105220ac4088841234a0774a7b8191110504f63b987e700ca03ec28b81770fee35dcc7b97d106f6041c09e437b8fee05dc28b81978b6e1c3209ecd7702ee145c292838d01561efccae813d0f3e0dec1df83c3077a10d41b384231c8e2d345998b4f16a21bcc0cb89148ee71dcc3f3921510f5220e01d82bf01f63c9c3c59375097a037c00593be90f703ec03281070156070441d80ab14920bbc42fc2d91511212607d8839020e38b40c881dd10b2215c424907723523c5a42ec8391076077442c8857256240ac71689111d0520ee0c881991e4520e60ac81451c591dce3f3806501f602ac0838839083a1fdc746815902ee291cb4c82ef022e29b41b687729073019408380ab14aa0bbcc39480182c6169c08384c510f51fce0ee90f310b112ce20a84b28fcf03ec03286be8b1310cc10e96850f5a16f4a7585890b0e12d49d190d28fbf4f3c7de47db9b0a0e1c72c47d9a3f2394a37aca5515d213b457344b7950a0c0c54544b385a6098455a412b96722fdc0ec8b88824712cc2588c732f3e24ba032c123020e1314095806509921bd425b4123824601947f3412b8da6048e095812300ca041c26486f5022a60546ed80370fb21f6c7e547d9b15a16f4bc4847a8deb048cb1791af315d17be3608e5a88f71b047f24269809600dc13b933300d904ae0918065020e02ac26483210b4e0574262936110f61a9c3bd812b02e62cac16c96b9176e440cade944e82570c8413482e0824701940918fe711a63fba091c0650256048a1f8c5cd14ba166c2d387208247045408380ab0992048c23d85ef038208cc59b84c51fc60fc477d45ef820e17bc7f185a702ba131443d8b2b02e63eca2f7c0370096041c46995ed272e20d40ad912f1f6201b4bdc82771f1104ae032812b0a07041c2648503266253c42f78a59098a220c7e545ef8992041cbfd85ef1fc6169c26293610fb205cc77e45ef820e234c4008fca8a0702ac3678503064104ae032812382463f8c72c85a704d1048e469812b1cad01963ef85ef00ca1bd43f3808f1bc24e6cae78f0102463e3a3f3c1071bc231347f740658fbe17bc37a8115242a01923f0d2a1319a1f92032c10701561f9c04780ab02ea145c243865d0fc2019415382d90fe6056c41c885d1f9a3ecc548883a90bb012c0cc84990d3a46cc7d6820b107755cc42f48399bae373454895731b851fce08387f3006e4e5c7e687db8fb623d23f9cddd31aa375a3f0c08f0a2e121c32e82a705b21f840ad86c11bbe3fb47da804b03321264ab991b304163e323f0c6c10fc2377a37ac5ef242a1f7c0558115020e1bd43f3c1c110b91bd63ef8115020e277c52682d302ee291c0ac87f28bdf1b4c37a87df10761bf40ba93a70bde005c0c6941106ea20e237ac6f50da51f7e08388cf0fbe233c3f388d10b6e39745ec945d24ce3f42468c7e71fde04ac72e48cf8fce1b4a44ac5b70a22486cab148018156066426a8a8d064a296a3f3c10710021f9c3efd33129e24eec0a19215015608cc3ef91b709a11f7e7e687df1ded1f9e400962f100222543f398ab12fa62ba44ac801112a233c9e792551cb1233e729812b1f99225622f973b315d20064009445112a027c4be88ab8d861b3244ad44511290ee615383b8912b1b3c9e7809e9003523417646f5912a041c1708159205620944159073234a53dc36685b90dea463c3d6818d03ba103420a877b0f16200488996870d4e46a4b8948958d9e04ac17047d99f6610543ec8ae690f71054b7544b7822a2962032c45d0be2463403284b72f42) (ReplayFast.packedGroup 6 0x6404784870a26052446582ef09be07344b98541063223020e6c6690d12072632088bc81ef00bc3348029011e121c000822f099203dc0c282cb30b6426492394370b9e65644658127022a072207bc22f099202ac00081c1005e19a4014808f090e4cb49988cdb022a0a4484c868905961d3429190f7323a03dc3fa95b7039908be01786690052023c2438191005e00a40ed81150cd2023c0a49959045e25cc137846b118108be3348531029227ac055808f090e1454088932d11961a242ee860300a61c4415c88bc83b719a404784872662064629f88be80b715f42784029800200a44488183005e19a4055805b045e0c940c8811505ba0e6484395b72246073445e90f10c8a11c20e6c1cd1646076c5c143998cd21a2432588bc85bb00bc01480010306224416e805a87231e847dd435d8cd2329c872868721fe0e24bb04325805e000402d822f32b200a4448818305bb19a445f82dd125a121a16ec4c90ae25332117d1af0031019633486a30d12200c3fe864106d6346a02dc029005e016c0324199845e121a07bc39107323c8202dc0ab0002070401484c91122060c017805b01ee045445f87f5075d0646b17801880b7016c01786690d1203dc45e8115000200a44488183025702ac00081c109920eca07bc02f003258bc02dc0ab0002070401484c91122060c017866900b603dc1928775003219a4c738523096a5f1cc6b87eb117d03de0558001038222440c1811501ee0e445918b850fea56dc27b812a81ef06440cc87e908623c6202dc0ab00020704014802f003219a4a1b868906ba090c2fa823101ee121c02d88bd08d601a40e78451006212e429180cf0eaa0d04bf393d481ef02ac00081c11122060c16e405b890e101c63d889b0f52148c25c803100b666fc07b4407af8e114ca9c43b38c960ebe119839086bb02ac00081c1005222440c1802f0cd2336c192c48705bb08cc4c1412798f6226ca1a4029805e006490a8029005e0064334800101560704093818102920b741778433117a22fc878848712e6232c344861719350bbe22e976e85bb00bc0008029024e06040a480ab0382045400c8669086627ac45e88bf2ee243c424388cb0a760ae622786f484df19a42438973119615040e4d7571181049e00c86690f26564c34482c7117a22fc2ae8047024e193c32086a30d4a232c24f90e7198d049e2ae80ab03825dc4957963f0222049c29f813d998e121a093d0f12c7e121c28988cb0c3611449c8860300621c4c06783411aee656a014c02f0032485401786690032000405581c10052060409e8149086627ac093848703925d244b9943704d35eac34441c98a2a19a402986890a7a22fa029c05318f5052600c89ef0f0e170c040413d830202ac0e086690032329cbe3845f2a725174376973b0c3610cc4f58127090e25cc2da92cd0a2601dc9868a8716ad049e4cb88bb135d00a60178019015600a4b1786692b260b1c00c87930d1258fc63d889b0aba1ef2040c5510aaa521425884cc80a71ef4465833f1abd00a63349593058e00643c98689288a5f1c22f95390a5e5174b9d861b0c061b6ca1e84e119164f52000c00101f600a408a81070e1a00040178053012620dc41880010052014c017810702ea4cb407d8de3006e012c07d91c525224ccc7d44029805e014c0008093015600a40408837248e53c4175812704de58bc33586830c3e46bc21989eb15da2bbc562862b0391014e00080fb00a604f47f48e5f2526378a09ec0fb0002014c0178837027a16dcbec87b71bc63ee402582af256504f607d87b71fe2572c6f141278f3e03ec82293cf2025014e0008081012603ec093851d04de19747f48e5f1a9a2a4c2d392ff0076041c029882d088e20a2093c0fb1fd2234c7f840b381f602ac0838ff108ce4d4a040c001106e485407d8ff101f6585c9e78fd280030004040802f0cd2024c24385170a0e257c26480b30a06126a059c02f1fc6166c0cc80b310ae14ca000c02f12be19a404984870a0e020409385a728f200bc72c8163272e000409e8d84800306642d3939d112e02cca0c885700024e14471413d8032585c3ec4127805e257c3348093090e141c28b8127010102ce24c9077116615bc0594127871a31f40938fe3272e376a040c081027a045401786690126121c28b886e810304f401786690126121c28b895f029202046fd8fb302165ee41348fa28103052409e8115005e19a404984870a2e147c2908ca712be02ac2cd808105964f5cbdc985b0572426445082911b8e173ccac85e9187a228a15cc6690126121c28b851f0a42329c4af82cb27ae5ee4c2d88a10522371c2e78b3e829300bc4af86690126121c28b813d022a05240cc8fe28293145c264810714922964098989b15ba291a09ec02f0cd2006404984870a2e141c4af813d29e200a47d988d30fbd04f609388d30b4e51e472c41279fc613240178019024e0564c4d8893086d049e08384990332166cc6784d110ae22cc2b583b31f95020638a8dd080cb173c45f402f81021054017813d00ca03ec08384c906f61c341278ae6810304f40328080805f04f40328127005e0ae420a80fb020e05244728f02829303ec7068dad032205243f942b981f637549cd8ef4805f049c3f3802f011e04f4032851702ea0ae43f287cd020e0454040841505ba056c59442dd8b6e))) (q (q (ReplayFast.packedGroup 6 0x2040258221204620a489794dd04431b0c6f2404b800216fc8579789063e012c01a9023105220ac89790a320b20ea477b88e910ea1d7ccc58fac81030c640e68253016600040cb85bf0102209c1104081863207341298197064a0a9c811882b214620a489780350096000485794c901023bfc47488750ebe662c7da43258d82377a18cc319039a094c0598001032e16fcbc489df0bb20c7e92a8dd68633094c0e6826f1bb602047f242219bbe08846f24253816600040cb91af2a2262ba110c5a50441065e0cb82531fde149c7e84253832e073418f92551f99065e0e680b304de589412981971bbe3fd47f683871fc9065e129819704a60c620cbcde1032e3fba18cc08105bb377415cd7f31bb50236025808c84a7117c34c84ab00021724ac18729143107360598e5d039a094c72983a90d863982137c0b304db46f400042539ca6396426a84950156625482a88a911be094c72b858f0a120d6c2b4865d1819094e72c80010b8a094cba486f71b09094e00085c51ca6396c12991c11cc1094e82a88a9119200042cc98fd097a508c31a8e22839b000405981cd0b7e5e24c5342218ec21ca411041cd839a395c72e80b306aa1f6a110cb172b6a2c52046c4c5011a4b1c99a41cd9cba02cc00085c52f1217ba0dfc5f102931b6c8cb40b588ba14bc30a932f210a194a059c00305c2209c36940038352000607d800100063d42040c035204609f412940658cc20522001c0010166023c0df8669090e01946d980031e9a542c13640039b660b646828d0904fa573c79582c9265a62e4307814309823b747a594af00060882032c1bf010200047a480b300ca01ac923961730ae0734052829f1e8a3ce479582d9016a082c13c895f1e96415418b803f2f6e2292136d5cf1e5506fe00081bf039a02047a480651e9a58bc262804b010200042648115021202345b5881908ba41dc47a8f44845f04246df41fb9d3a2c1a059c065010200047198f4903f63d34b128f4501664b74933803d02d63cac0738f3883f7000471982a503f636cc0258c8083f70004719808103f63d14549926683f70194000845f03f653ac3648f5283f702040008f492fe63d2a0dfc0010d823d3a0a4c05506b504aec048f4a8163024c3078976810303ec0008f5101620204000812b037e01ac0fd8191022a05247a641fb837e0004032812b1e9a3d2c7a7869d1e8a1174b9d86c31ea5073622c8db32c5e3d32095c001037e3d2c01b812a837f00046d9808100ca4cc40a193bb00023b7422094f11b65020607d800101023d420cbc035025709f41bc4081810202c6000921508b102060588081032e035c334812a832f000476e8db320e23d2a095c0011b66209c7a740f782125e2a06bc0930a2e121a058c0b100ca000476e92152c2e66a422040b180ca58bc05840b39e9e49547a240b18a2e019404984870cd200042ae9617095248542c680811e9e3d347a98f451e9600ec1598729092a015482a84d50162229445492b11192027406b84fc8103000471940658002116202ec669011e121cc738cdb0b9e635c3f5868880b719a42ba857b090e44249ea402f8cd242641ef8688805319a40938777173d00060008029005e019402d80fb06f633f42ed8e0080b703ec781402f80ba016c000802f00ca615c0c24065805202ac41b82eb242a000401480fb0156070441d885e80bb03ec014805d0002211202ec02f0002016c0c181810f2600a4055883700ca4dd402e80fb0f6e00ec78190791fa501762db97492f8e54e402e845f08ae1374a7586d70db2188419f87bb037e558a032c02900b620dc0a196170165016e014800101f60194998811500b61e44136405b81f600a40178065000220dc9988107022a02ac02d83bc80cb00bc0148001106e019402d84c9112203ec1e1405b8a22016c0cb4065800200a405581c101f620ec41c8a6680b71e1c2e1855101025002014c02f0cd20064014808f090e329c00080f70a2227fc2648065030a0b2cc2d9099248e50dc3858115025607ec197873900b61a8c32084a6825750dc92390990cd2023c2438ca732b2016c3518223008a18142604065805e19a4014808f090e03dc28884c913fe28c4653800101564cc408a8065039a04ac11790870e060cbc3cc82cb114108be334808f13fe28c424385110156016c9ea999f0d460d7430a909905960e2417389eb0682466c37a412b803204ac0e6c0190cd2616ca7585bd0f5a4f242c48645100901969988115265a19a404784870a221324518806532b2073402d86a304464264165838913d6435c5ab42238e161774301405b8ae6016a0e6c01902574cc499681150cd250dc34482cb261a16244f58b5680cb0064998866930b653ac2de87ad0b1211ac3518065100a186c3c0873b065e088a07bc02f0cd200a40478487000203dc0958191030a0b2cc2d90990b9e232c32088c0832319a40478191090d04ae014802f003203dcb1781150cd2023c2438149099204ac2e788cb05de23043228bd709e104ae055802f005203dc00c962f022a05242648001038219a4047848730b608bc0958a070a4612d40e68b23170e13b45c241cd800202ac119412b805e00a407b80192c5e04540a4985b045e19a409581cd11821fbccb3422f800264720e6c0ab005e00a407b80192c5e04540a484c9000207041d741498cd2) (ReplayFast.packedGroup 6 0x19a4047848723ce47044658d5b237a22fc45e80a5194e50dc344930d0bba1904301963f173e336c36d86dd0222098c18f811f1bea05b495780170272110c0f881a306e60d2a032c0190cd216fc2e499070c7e232a02ac73f0711007687593d4802b000c00c800123ce000c00a801d117a00be33486450c96666c87a992d0d11007600188bd00d200bc0008003002a00740558055117e07e40018069002a00bc33480650d1250d487a84090c9201f2032c6410c9e232c09e4055803219a417785250992015458289d10dca0e7c26f80930ab6267202aca45003258bc334804b286e1a242fc85f70c821a9487a82cd02a60b9a025d4350cf60342017c0030cd202ac1c48003003219a400a802f003a426414f806905de19fc973837f1cd100be00a80030392666a00ac0030cd20074292806932b20054025868900ca50d4198833f213243d43118349058e0a3c017873f0cf60152032c003003a01a4cac80150cd2149402586892132635c1a483d527aa667c0559103058e44140178055800222fc0fe858d01fe22040b380ab1ca6396c73098950bd63962025c669173e00a463d889b024e08641cf9437048208e40574015800601a400c86692c2e00540258689286a1cfccaf80f08097005400180192c2e01a4025852d286d012e00a80030032585c0349959003a149405592af00ca012c02a818901260e7c078c40900f901560558003003a1494034801500020064b0b92af32b2019402582c700a901963438669160a2744b1f839f3346086416380ae8097656402582cd0d0e19a410c82130bfa09041188243015e019445e404b8d0e291416383e52c7e1c4c19483310f790056001866901560e24034801d000600643348015333e4f54b0b995901560b9ccaf86390cfe223474440158096000c33480190d46667c9ea80012c2e00742928ca701561a1c11180150c0a02c407b8189071203c207bc04b000601a4334800101561df4099811101ed04ce00186690032329c02586a304461a1cb0b80150c0a1df4a8a875f333e4f540349959003a149426480ab02860f7417383410662657c08c8247213e141c25a84f10b1a04cccd682dc826714942648be5313662f473040f78cd20064b0b999f27aa03c688182e701a30d0419882bc8097000c33486a30c3601a4cac801d0a4a02aca1b804b059a000c33486890d46186c055801d0a4a01a4cac804b0c061c4cccf93d5000256f41c4910507ca01560b78cdb05e5012e3348689286e667c9ea8ca7043217f41208239058e02bcade838905ce121c590833925a603c411d8fba803b012c0348003003219a406882ef2c5e00747e58055260a206472b8f8924c20b72068c0690096249a034c00101ee000a00ec04b00060064334800101ee007403482ef1f96125416c88f5106a229c82a88871ce901a600188bd009602ac000800301ee007406899591fca01a487b84c90cd211ac08f81352132073c2278451026e062404984870266242431c4137826e2224a6641378126121c3a681110c72024c8608909026e07f209ac669015643942fe86e70e9a10f43a5818911120e248778fea80d3000c02584c90156000407b801d32b203443be8669058e42640938015194e1e3c2fa86050dde04bc45e8069089e009424184ba825f19a435190f52c6901a600182c7213219a4055848700d2232c25c8451121e04447f5812f222a19fa068c2190cd250dc34482c70bf217f42fa8243048208c411c8d57015e22f4032846a815f024c0c483071112269c4c989a3131e26143ea987880cb121c06885210eb61d540c4888907122c841c8401d80060064334962f2c2e00740939099058e0d24c6b99c5286900760018001003222fc2c686692c2e58bc05794370d120b1c63d889b073e007404996f303122224032842f21dd03de8e0801881a3329c2438069039e1144018894101a1023697789bc8097000400191bd0031000e046800123ce03dc04680012382000c09a831900963edc7f78ffd1e023e3c06283bb24ae28fa025c319026a000c025800102f24cc417b431980960004677800301ee28cc6f042f79bc23fbc21f8f00826b02340008003237a3f9a07bc0030096000404691c12ac201146fa884d1fce3edc78082d917e63ff2046c0030da501968238f1f0c6a4052001c135000600048e082f70a4a1324032879b063258bc253845d23ce0234262803f30c63ecc6e680f71f590c660008003238262ba032c04b0002000c17b8135238205e499898af094e11748f3808d2b9e375c0328ddc811b3e4c6e1808d1f150bde09a800305ee11ecb178318863f010499887bf03ee517218cca351bb50bde1368002857b04640fe41358096000c0009561008a21348e0879b099204d415e8769098a2c3215ec6c31f7504d6000804b000655840228df5109a479c09a426fadc621ac24341cd8a1a131417b95aa8007073400195cf0b61073600181cd00960004363826f06420c7c3bd8169057a000436186cd215e1a9cad5831910790c7e000952100950c6616c973084df55cc2d7402b8d8600aa129c69d013d07361f588aa832f1b3c26a809e8167006c3834081a826514a025c001016607340cb85bf04a6012c6f0803504de3f9c04098af2f124b747e840818b7e42bc780815509460ea49b98fd104fa11747fa404b839a094c05981970632)) (q (ReplayFast.packedGroup 6 0x26c41591a500ae041ca7b86cd08ca0b5c16e801905c200ec36982bf013620a4420882d10221b143638661233e0a6414d85b1001608241ba80dd062a010c02b86f1012200c402c93872d6a108c16981770f16109c1f24465817e60a40c698930d9d0006000846488d3000423b419d800206720d0c0010341067e000819e88cf000475e445780023a4a229c0011d2911460008d8a888f0004748444380023a62220c0011b2910fe0008d98887b00046c8443780023aaa218c0011d51101e0008d8e87fb000476943f1800238521f6c00109390f0e0008eb0877b000475143b380023b021d7c0011d7d0eae0008d92875300046cd43a180023ae21ccc0011d650e460008d9c8713000476c438780023aea1bfc0011d350de60008eae86bb04f4170801b02b21162162c5112c9507be0f7923281cb5cdc072407180e202d403d835d0a2e0b1400d87872c3615343bd87a50b1a116415283fc86bb01ec05a94e10036116416282a50d4e607c367435b8b6249cc35f4355892e15fa162c2e1027b0b1409e8041003611642d886bf06b60d5499893a7028605fc3538a1b0ef50d6e14f924686ab01ec162c13d00320b141679246858b04f416e80190b621b4c0b1d1a705ae5aac439916b02c62464190416380320b743699185031a1b0c36691cf0d4e4e941f5413d85ba006c22c804102c61afc162877b00f64e9c17e813c80f7000403d42c5800255cc03d416385ba029436986c500ae02440208941230a469c05d818d05ae0a9c0259573058a0c84b0781730d4e473c42788110d824ef401582ed041255949c1404b85ba029436982a70cc2469c16b9185031a006c22c877b00960c849bc86a702b61ec447b404b85ba006c22c877b082a029436982a7230a06340b1804b274a00aa194c3291692318c27c8c5a86530ca45a384f318bd0ca627684eb169903be07a80ef23350c7e5738af109d62ba218cc31316062c4427c8a5a86270bfc58584f314b10bfe27684eb14c10bdeb3b93a885eb169c083803f05e7131424542ef8f46125c2d097ec85cf18f414042dd80021b2a16cc001003201ea160c6fd0d9e211c35342bd8f120b2c34842af80023a7a147c10716d9098e02b93e1234e0104ccb826284db461c02b9331008207a4ccb8082848f091c6ed426381065ae4174424b820e081a123c6b7048e0004349807a848f58bc7f2424380023ada11dc23b090d09060e58226815302a406b423b9426073c2c1422384ee2142109c6e50a36073c5148582839f146c3a9848683931ba433989fe837f10e47a241b3a3920a6a066c10527262652012c313004a033496988e083474a547c9419980023b520c4c7250d55055e2d3846882a71cec316407b80f61b2a08fc50f0756574a07bc38d06ee09bc59340ab855e0aa42c0407b864201ec05540d1831a461417040ab816a02ac22c80d101ee615c17040f7898a13242d38115020e2dbc07b85d50f121d7408f8b4705960b8208fc30105fe0bd45af8b3d329e2d5207bc46d16d502ae35f881501a21164c268509023e1b3c3d785070d8a024407b82c7008602ac14485f9049627b4a7193830baa5c842c393b107d903de22c816101ed047e22c8161012a0454083811f07e261c40c140d1816a1dec22c85a7082a03440a9924700820f9c99883b10b9a13242628c8682a71dec20a81630316131408384c91656093c5e340d188b21dec0b18107082a169c0f388590dfa1afc1518037098a034209ec6cf2d1e1a9a068c66305b6034208fc115148e041c08485ca80f70c8403d811f03520b8400d970702f2548426485b10d4e0424262827702a22cacaab8b96826f2044c434135812226fa08fc01b023e1ae4099c109098a059c63892fe823f01ec0d48035023e198c16d800f054a4b64416881105360dd462c86ce823f00d4b2386a681f7125cb6240f7a4e616c203dc07b016902f605e8898816b199435f407b80f6029405a82e081e35694068c83f212e4ee406f40b586421afc3bd81a9057602d203dc77b003601ec35c86b109d203443b897070d2e0314c2195aa81a309dcc54882d105221a442084c5058101ee3bd807b01e203443bd801b01ee1cb42fd86012e0e09dc02881570ccd03de068877b003603dc3ab9707046e196a07bc77b007203ecb8380f70c9a01440848277228255b2088c2770a0903ee30e827702121314845922910d903debfc95c510e103463bd80d101e3165c2c09707046e1a3a068c77b01a21cb4b8394e70cce54a439040d18ef6006c06887572e0e539c32d9529016503463bd82a90cc60b84b8394e728820b5c8cf88711082123c0d9407b8ef601ec157801b0b2e168c05ac16b006a026c4168829102221048448109253101ee04a807b24e502be0a281931645003e1528035092e142497c92d9001e49b2055c5f9074101a60b9933080bb58bc052805d117d019600c86d280ab130484c404b8d4e1dec3b487b124b2226200ed09921ca50da00ac0190cd2023c00e91c1090e01a445e88cb0c8a6562001c0b508ba12940df400180061494264800101f602ac1bd80148007000407d80031fd1005617599c71591000e13680fb0d7e00060018669000202ac00a808f090e22fc00e868900ca01a200ec0191ab646f48e091e7011e19a43a690f704c606646fa816d19de005c02a81390096110c00e40698032) (ReplayFast.packedGroup 6 0xb241658a9932c62b1420a82ae81431a4c01580a080e70c5403940a1812a0904002409f831a4d24119409b8db65b1a04cc54f07ae1532040c4c5048501ce154959a80e30fecb77406d83960012025d3a903261684902402b8a4a01ea002c02b00f601b42d8804b05c200ac35f800505921992002c45900960b8403685b12ae6011400284bd014255c49238143027a0b02025c2a508b2056402586fd006a00ac35f8005097a0b74bef882d10522044420923d2bc6030400586a700e20c841c086cf0a3a06e4bda814080e3012c37e803508b20564bef8829020a001425e8841247a0384af186a70016030441591a5105a204401586bf0a2e01c43bd962b06ea071a038c1772f6a5042025c45900da16c4021802b0d7e001425e81590076012c33a809f00e21dec15d809d0d6e20b441482ed102221042fc82890cc6038c14c40718cea12f4163809f0076056402182a50cc60274416882922ae2044420809b053209c4005820901c9012e05a802b800a12f403685b100ca01c422c804b05c200644ef82dd205620a4420882d102200ec0ac80572442002c06293bd0d4e0b5cc14802a8097012cab984c880e3019403685b1000a12f422c86fd00e201ccab982e1056600d404c882d1052204442080c90102578c3534081897a05dc91e80c100160202064d57302b20b82039c4c9000901c600284c90ef611640398415000a12f43eb80710d4e1bf40328105058245bc3f9407188b20b7403887d70d8e1b1437e8073000a58840ba851701ae048c378892f0cde4ebc06481050b72045492485e7032e2cb2039c4590ef6105403282dd0032001404886cd08661d8c4ba8af280e31bf422c80650ef60ac416e801905a6105455a99bb2da101b610c8005097a116416e820b054200fc03682e102b20d6c04e8065105a20a44158811225e21048d293c105ae47dc0c694e90dfa015c08382dd268e0774353841d3052055a036c00509921164036803f00e201cc37e82770542082c00284bd020a019433082dd2482206c40f883f212e46949a393c10d4e0b5cb108485017e1b3c1f5818d2e3e1b32039c06502c60b72038c0710dfa246403d40718d7e55b44388865054209dc9f48125321617a436682bd0da501b622c8005097a041c3bd806d0dfa0c5c0ad803f01c2210c420882b10b60b7415a8415013a03440ee406d862e056c01f82b504ee041418a80e1044a210c0048072800b116400286fd00e200dc08282c50ef60a8c06685b104ee0c5c18a82250012002c03692292ff90c56082886710d2210c41097fd000e62c2066c05905c21dec15180050dfa0414367841513221a9c0ad8037008a0c1c33a80190592027c35f95710cc60c842ca81e710b2216c41f9097225e0a64004800b04120332183c02b0da50b1603883070b9a1164183832102ba01c4367859500b20b8416286a702e629ea183c45900b20b8403886cf058a23ec35342c5800a1bf4082805905c24ea40c98145083e034c839841d0642215c366817f0f1651ac0ef40d38b2a4ea40c980d282af0fac366407188b2001437e810500b20b84162807102ae05fc3d342c585ba016417081b3a53a14740dc809102e64eac243415f80b20b820abc4590d4e051402c82e1000a04f637e84590ef6105435387b1054604f435f866314060b6cc8586b7214e06cc36982ed10f21d7c11185b1059253ca09ec77b08b210543538065027a055c190413d80ca1dec3d886a705ba1164048826f020a1fcc0c6918f08662b62038c4590d4e051402c82e1000a01c422c877b082a1a9c16e80910dfa04f4c8586d3265a16c413787b104ee5b64cb18b90827b0c1c3d88a7080e31164353805905c201c4190903305ea16c2092c6c30d76019435f40718a220b142a786d30b7222aa02cc2dd00e21b3c092845900b2050c0a3929d0d4d04960af86bf0d761b340af8125293e01ea092c15f024a01c436780050dfa1dec2e082dd006a04f4c3589170a5601ea0afc12500e21b3c00286fd00ca0afc811882d10220c5436690af02be1ec43d682dd03621e1424086a30a32019436286c7085249fc3bc86110d820bb218ac6c300c9049603886cf05ba0b5c04f82db0d7e04940d887f11155049616b80710d9e0b7422c91f700b206e40a386a680e3155c14d806500e2049214dc6750055049600286fd00ca1b4c35f81d7001e1b34092832082bf511c14d86bf0cc2019209ec38d054a1a9c3d8925a824b049422c82a5000a1bf401a949f31f61dec0a18171013a22bc353412580b2051c09e86a6801b003423a8124827b05840af83212c361dea02cc2a500b1026e03286bf0da6027c18286b701360bb204fc06500e30b6c35f405980e2001437e80650d7e5f7c414912f105a204401a80592111026e2fc841d082a1b34516877a80e3001437e97df105244bc01a82dd00e2510410d809e80e3001437e97df105244bc4168811006a0b5c9de805980124a4437e4005803604f4038845905c20d7400286a700321b4c15f809b105646944148841104a41cc01d80c52752041c4d086cf268e53dc19086cd0b72463c3d6818d03ba5b34206877b0f16200a002c13d05ba01c400c82e10da60afc00d845906ba026c41591a510522104416881100ae016419080052e661192002c01b000a116202cc13d05ba01c400c82e10da60afc00d845906ba))))) (q (q (q (ReplayFast.packedGroup 6 0x4de4052808f08660174b1284a709520284039811f00c202bcc6c80d101ca064c25b80b700f903966d882771e51034628781152006034405b84b7032636c42498f42814319a44b180bb119625cc07b405d806600042ae9839086648547dd80a5011e0a446e0805d0cd2258c45f88cb200625cc35099071641017600080a5006660e42ae921526f20172039c5bb216101766e082910866017409189eb18390176b3f85bb200500ce02e8073014200cc7da855709521b241db4033814201cc0198fb31f621424052866901ca0a446e0812f126e3f1c07d8f8c81cb19a4072412f8d6e3ee2091cf430d6e3d02072c00104da098a050c07300020174b1780a12e0e174408a8fb31e725894b1780a5099252ec0728f808143017401984a900e619a40508557076e1aec7dc411f8d763bd2050c00100ba00cc039866901920282072cdd127a63ef2064d431063a1f02050c001099212a4064818503da07e48e080b91f76004c85486850141032600084c9095219a405180a700261a1485880b92762142c8e081f31f7602865d18c8880e7000401986691ab6541cb028173002642c42dd805d0002581400990b10066541c0b995b10002581400986690dc20d1c19d80730002581400980b9002e0b2c25486910af21e3cc81942e80e70004334960500261b8419980b91ab60b2c0528681145646bc87c83e280bb00cc334807a80670b64000808f014a121c03986db0dd227fc28f80a10952032407286030d1243dc66591c131ae3ce402e890105223704a68803281cb000405d84a7011e121c28f89ff2c4a039487b88cb01ef326c34440e5800202947d9962f2c4a3df4254858d011e121c28391c1030a028c08a8013216202e4285818d066a0874ca688810bae09dca5380d081930004047848700e627fc28f80a1094e12a425a80c901c611ac0728013014603dc8e0818481ef43dc7dd87b922321a243258b2081cb1b6c9f090b101721b843e093b10666142c8e081f321ee3eec39c8b2081c7018c26d40af8dc2017c0e193288143356c16584a90d1a1e242e74073811e121c03980a101c63f1405780e50d761adc7dd8fc301ee1a22072c0a11e7a12a407285230b7a15c421991ed0f3227ac381831e81cb12a40008f3d014a3e040648dd101ca47dcc8982e904ee636408a803281cb00047e281b70262028c05380130d0e1aec85886e10d6e3eec909826b1f861fd432a40e3811e000424380730142032428380a501c65894254858d01ca1a243af811f0f8646bc3fa83b70a463ee424b8123036e04c4051801321621b8490997ac824702e48fb9913003e0124b5382e9027263640a186550c1255ec45284491f59047e00084a92c4a032405280af0b9e1e641a485750e0647dcc898c3505d2636432a40e580e6023c24380a101ca129c25486870c9603dc7dd80af0866173c4ad8b2081ef470469284fb21fd03960478001090e029c854868b0d1a004c87293e1216202e48d791c127624f6a071c08f090e01cc0648c07000202847d680630a022402068cf3b03a2373a064c001230a4cc402b91a704da0f9c09885ba815f0004b8391e70a45028600095072c0a05cc0098523017215d42544073811e000424388bf00e6356ca83960502e6004c291805b017101ce00088bd117e023c24380730a46155c8f391af00b6256c1db843301721a8cb3f86450cfd01ce0008ca7014a23acb8381151a4a005434490ff0522370479c803383a2373200ac1153026247c05d88bd117e329c00a846b0b9e1e043f596e70ddd0056b1289010522173c3d587f50ff20dca000c0d10786029421b8015000200fc18b80730755005601986690142247c00a40a181a200cc047866901420324057893923ce061499683c301c60ef476e88b706fd038e000803301a2028406480af23ce023c3348939030a4cb4071815b062e0394228843f018a105415a837703dd0396000803301a2028406480af23ce023c3348939030a4cb40718317007e01ce13b807281c7023c2038447086204140a2841501ee48bc53940af81a2000407281cb024602bc99685e9261a038c203844706f210c4082876681c7072c0e080e302b60c5c5c0811f29b20a0a08fc1cb0229038e21e84571f6609dc08289c906022642057c0e50396048c0e080d1006619a400090993172038c08a811f070610f422b8fb3020a02ba091c0d1006606440c2411f888e0de4303843081cb00cc00ac015055d03466ad82af01a200cc16594370f1e42646ad808f0cd2121c653891f27ae4b4c2ee812e81a300cc3348531048600cc0ae80d1059650dc3af985b0766114c2d6841681a30eac000c001006702841d74001a48e0b2c164866903b622fc06880150b9e038c01983c3055e000420a8ad081c719a416582c930264c3434440d183b60284064895f23ce2d62066d8c918160c0460f405d83b653c402e40c980320fb205ac377023d0286050924707561a4c17580a50142491cce38437054209dc0848bff2aae2d0a050c0b50396025411380b505920b2c35980a1019205b423440a1814202d48e082cb2ada21cc1e183b3235a0eea064c431046e111a05ac0a1016a032423186b7070d032625380a0816b0b2421b82cb07861a4c17582cb014202d4138827904ee0e44b1282db088201f4219821d235e0ea427284d5159502d616d869305d6) (q (ReplayFast.packedGroup 6 0x6f40e3410f88ce005408783a0838f5fcc1f841bd875e1acc0008466836f4f8449990b083631b5cbea40658b6e157403241a386660d9c32c419f88420e2a0cbd67f094d06460488486821b19a4086417b92be61c20b7c027036e10048fb410f80020fc402c98d3055d040e01a9263105244bc412907302aa09f495a916d098e043c0818007009e48cc1f990b7029d05b636183b2829f03a40cf40658a2208ec10981c900c902f62889177254212bc9d74059a3ce016416e4065a33622541a087ba80b3479ca73805900f602f443f806500b206ec86880f6817b01648c9807a80cb0194a7381bb233a53f4b2281b13226016417440658b8206c4a138059095201ea02cc05923ce0c84a02814f0a3a1a9c98b86fd00260194b608e3b05c101968f3801900ca0164190814f0a3a1a9ca028063017a1dea0a7d1e723f604943664059a80a017c03181b1242a466443f82e1221601620a6c1eb2db9052e1fc83c1004d04fe0ad81651c7904f6035810b045d04e613d803904323fcc08481391cc204f40a1813f1e0a03141cd8feb02fa3eec0d183170b260be40048216827f0eccb28816f1fd6068cc04413d876618a4035813d1e0a59440d28feb02ce04fa09ec62900d63fcc287814d027e063409e413f87663fcc48098f908d62f347ea413d84f64b14925884a82731b341d997071e0a04e48e1818d078a46f47f5413987665c1c782810902f205ec7dd8feb0b264dfc1e2412f808a0244226412392e601da08dc48128b2069400f91f702821004bed401b8bda01b400d86aa80b70244240869f039e162a025c19305ed005e01d81fe802b016c6ee8015071a005c0198d85057200541c68017006636140978de30756258c3348cb319620a543c98ddf0d1201dc091401780b6377437e80171b4204e46d98145023615746f28107083a012a08dc11b002e04e40a58dda82731bf46f091c10441046e6f0805b1bba1bf46c282b3027237846c282b31b0a016c6ee8017303e368200bcde1002a016c6ee812f1bc61bf41d580910cc2046cb8384a92ac205cc6d9858d1b86029c05182a70416005c00980b92162063416b8299077221c44398ddf116a237c4828dd72b0a1354b6781070a0e376c27f8487027e12f41e497b0827336cc8de8138823737846c282b300b6377408d8139b012376a08dcde1002a1bf43fb8220802b1bf400a855d1bca046cb1286c91bbd046e37e83ab095200548de8db3025e378c2ae8de5094e373402d8ddd0122375c050844b09aa37843b1811502b6041c5bb8549165900560978de307561bf46e6805b1bba02446ed81391bc2258c08d8dd7092200548e094491bca0e7c46593d50c12135416b844517e622946d091a32e0e28e46c240158236375c6e6812f1bc60eac6ed81391bc21bf402d8ddd196632c46d9801516ba368200ac9630cd212a4253851f0a425dc401790ff0b9e1a243fc87eb002a17cc1d1411b825e378c1d58dcd1bb604e46f089630dfa12a402d8cb31962018ca20890113aa116ca4786a1027a36cc2e7814f18ca06d496981310f021cbca0087ff0bfa1c4c08d83831b85053e6e68db300b637742448da0827b0eaca2082d712021bf48e081a51bca2fcc6d041398dfa12a42c6813d0272375a09ec66100b6377428483ab09225a54aed88991b6623346d0970708de361209cc6fd2c4a0c9202dc6fd027a016c3618de0824717a498c8dc280b704bc6f183ab0122255c6ed86fd0cd227fc4af8da1139e32cc65888bd117e479c8d7805b12b637948fb89010d460b5c235861117e6048c377878f1b9904be37e83ab025e091c0a7816d1b0a04e40d98da105b62fcc09ed1af1bc904e637e8191095204f42e4813883231e540b68d850dfa0eacb8381151b66377409782472c4a375c22584c909aa1314147416d8dfa1aec6f291c11b66053c15d812f0586091a0a7c8630066053c6ee816d1b09053e37e814f095105b609797f3048d04be37e91bd0dfa1aec6f285c3025d058e1a2805f0dc104f60b1813d1b09058e6d08db302c6091c0a5cda11b66052c08a84c9098a041c59581852ac20bd46e1416380da16dc2e18ddd05de379209ecda10b1a36cc036813d048e16dc2e18ddd1bca125cb9e87a3045904f66d08db300da04f46ee814f8b7a04e209ec1470b1a125c0c984d310b2236cb46938522220c8a09cc6bb1bc904be6d984a900d9048e4ff9874823f05dc013401592c6147c29088170cd2005207bc7bb037a0c7201fc0a5000a006401f807b006603dc3478377029e006427480012aaa46842d5829f0a1e601ca23403f807e00cc18b801905b205ec41186bf04160aa4844887110ca08943d982770f061f4c2c240fb80d6045207bc2d9000200cc1c6937881cb18cc31e8c90815b19a4056408fa76202dc28586e1025a0994018405d88120e7a019c08f006619b43a68689006619b4047800100ba03943bd84870eaa14843a680a5139e58fc25384a90c96190435180f700e6173c03087ff337602ba07bc001006603943bd80a52c7e129c32584a90cda023c24387550e9a47047dd8b2103f207cc8e140e58efa19b4165868c80bb00cc37186d70dce1b9436f808f129100ce019805d30721dea068d5b10716100c05f405d800200ccc1c937900ba010402b81db10460bf4039405d806646f40198001307248547d9855d1f76) (ReplayFast.packedGroup 6 0x41cc006880e832301a4000874d0a861e5c0d881908367485401141a1866a4da20ccc0690f821d4c3a4418f83c666320c3c18d02db2404000415b806a0274a0d86fa8297052c7b940f18b1e1424078414b9ef23d6cbb98f6e82930004b8381458b9e12a20a0c00100be06d405c411facfe000208ac5910d0a139a082d5db1fa903c601a933881df568c45240dda226201a061c0590182060a011c00100b20304061802316b24cc40208185099227ccab0846317d2037405e81fa81bb01a4000802300ae030c02c94f1008206ec0609331030a558417e80bb01de46bc5ac924707be0ec400089f317d2118c264805701e2020c06e8c3906262c0c27c8b1081e3045c1b8836d0b3a18e48258f8d05ea3c9206ec00100ae020c52d8c390625008e00080690186030402c8015022a041405c91f7003e004c02482d7014642a40a18185078e0f7c1ec83d3053e0b2c1c695610212047c5298a6314aa1d1406e829104ba18a41b784a714c2193c230802281bb1324a5d8a4b1fce09dc01b80dd1dda131433080f081bb000401b8901038e3e5c6918a4914c6294452a80dd031e04ee1068186823f000402c80c101860054082890123ee0b5c05c80132152028c0c295610596050c0248edd006e031408f8f6d1eb23cccad584390416004208fc059023e3cbc0e68761235e3cda08fc0c5006e082cb55887110822034ad584391ead041600a810900b2045426484a914b215e408280590af216f42648115021e43e41b5831314b5043e52a8303149504162de8059022a04145308c39094d041602c811509d6296a061c0590182060c44880c313c903d60d980008187030400080c300b23b7407a8015230e06347a4850d221d03d602c80c31e92030c02c8ee11dba00d499595aa8187030406140e186020c0c40e97de8187000404a80591dc2060c08380c3230e06ec52391272fa20db444040c380b23b8404a8183097d016e000851d032206e4c12858b00b616f420296728183024c04f40bd898a3d2204fd8710001024e000809f018202f404982e528ee14740dc80590322016c07a981b0282052c01383c7022a030c526830114a9030e0858014817b130c0004093800201644af80c3012a030407080f53036027c05e818b0cfa06e428e8141078e51dc08a809322f2319c082846b0376594c9c3919b00260084ab28149149a2af422a4105822a00540848b4481c301a400080c10a3a06e407040c3800201a4060851d0372030c070c49f0b15030e000805901ea606c06181731c65030e00080c1037214740a082e5004d0306c158000817b01a4000851d18ce06e42db9563127260948f0849f0cde59d408f80bc813f0164002409387964b2a048c0690a2216dc8bb878b0efe135c11d408180d21b940e4406981220002005c49109aa222c45981d50611000e22f8014800300040018242800301a402c82af0126005416e809f08be01a4001800b0276020406081070b4e0ecc1cc881308fa231c46284672562468c41f888b000214e41f8875f007642ac4d0829f000e50dc82e83ae818346bc16e409f894e0b72005c09f05ba01a400583f1000206648d781448017027c0838093002a04ec03485570076071c221851d0076041c0e384430b4e131497f871d28f220b4414882b08f2204442091a5214626840f381df0a72030400580c307de0d3c0c683a70dfe05040d0837510a6221414e82ab0635024e034809f01c2056c0cc8037020a071c221809300d6043c16e8a310b4e131402c811502ba297452c85bd2bc252ac1c4876116fa1f8c86c415b813e0384082803700d201ac087895f038e110a070c10500d2155c0708843107e207c46382e700e903862d3810502ba1314634885b21060e141f78037061656ac4d093ad01c2002c00380c31042207c1a781a11192214c1408719060618c417d825b0659051604f80690aae076c1d9847d070d04ee0a181610275027e04f806900b20454034855700061324a5d81da80d3000c034824282774cc41f84069874204ec03482dd238205b2034c00309920204157810702ba489446688d720e646ac9d48453105e0fc40348801078501a60348173022a2caa09dc3a10b1e1424001808108ce0004a3883f081bb031401b843900a214a2025c1450095000e00182dd237a0aba001c00308ce00041f881ef01ba005408281590742072c08a930b00960e642298cc305d6671c52740dd88ce00041f881590742037433480d70096114a06ec1070b36027c1c3800107e2056416e83af2c2e0e6426a860b2d6622a422988c909fe660c25e83b30b861e1cc90400385ba1b041c3962f0005027eb1782dc8007041c0f783a10b361b041c3867503960b7400a8115006e027c1f886b3075e03740ad83c32ae610dc00193d30731037616e80dd02ea2cbc2e1816c813f00dc1d081cb05ba0564985804b012e0e64229882b08ba145c8d2973b3126474c1d9818d08320f0c0bb813b013e5daa06ec3a10396114c0e08233018a4ea45918b39109641cc0bf85491082215c1e18b3b01ba0e9c0f041efa42a0b720e3c5a705e506f659090e9073d043e16e810f075e46bc90a86bb07f9043e1d781bd0d5a043a0dec1c707420164157852500f60e1c0e381ef074200540de83f1076616f4255845d26fa0e620f7c3af0d5e043a0edc3a100b20aba087c10f038f))) (q (ReplayFast.packedGroup 6 0x78405c983f217e55840228185028204c409681fb0062178433882310612138436d879d01f604241ab8a5e825f0524011812f0383288c2534149a17e011402b80b901da06e416b8281023260fcab0801103e205248d784a9038604b401881ef04ce08241188083224e0dc461f8f4d0b1a3ed47f284c509950526ab0983f02920612082c2a7059e42a41bf8040816b015c02080b90502028c85480ed2d0500468de822d00b207c41538661055a0044c1f95610286087405a91c1236e0414284850d1df9041633084a10a6a1b0c46681051fe500460f891bd055a08b402c8011008242a471d82ce802300dc0088f851f1615647c44011841607041c28efd1f9a0314ad5843900a200421c2c4c50ab2163c2848ef702a20fd20e0cfe31df607047e542ad845a5894113816d02320b5c0c6838507125aac4388865055a3f941e28efe87133b9c1e28f88870b60fc10b84a88567484c0f48082843b60fc02b898d017107c60f8821d237247941598045217e0e1402b808701720e1e14080ed242a070a1c2c1f1043a47947db80fb02123d3c1c083838aba10ca1c0c41514a90ace0f8821d23ca0b3c85482b300810dfec648085152d0ace15380fb317508767f381f106fe08b41598fb7054e3c04ad5821d10790dfe7a782b306f30dd47f34337850a020a159c0570172010485481f10146263416780870372015c05c8185026204b40fd81ef006217840418231224e0dc461f8ff483e355840f88057008202e40518e3b02fe05cc0118553058e179415941f1aac2554c0f883371fce46f407d8cc0866f55840ea8085051a0cd419b832f06f212f47f3962502fe4a8405182e500260bac8de82c701ae582446196d486f355840ea828d06ce0dbc042962506f213242ae9215021212a402e858d0a8a2c84812855f1fe50de6ab081d5051a0db4bf241f18212149426484c506ea55841bc962502da0214c648f4f167a07c425443798a4a008c7f785591fa10dd60e58525098a132407d97e4854f0a7c4ef90bf054e0a847c742ed85da03421b9c37131b90b6e7a782338d663d42115c2390c8602120bac53f046503ce05181ed2152015c190817501da06cc16340ed866a03cc07682b3010608ac16d417582ea05221aec1d505d50d6e0c58c7d14d50d2e0a080bb06950656216920d032909e60238278869f0c0c573434986d222020efc00304c903762db805903be1e1c03880dc864b0164191832500450d0660784f518110c9602c9215064701b43a7429386d26372127c059148e093c539428986660cc4174408780860a2419080868373015c0f04015810e664400a4119800606e2035c06b0231011e0358046852301ac149428d80d60a32042c06b052100560428014810f021c00a408381060052045c08b0029044e0898014850b0a1400a428b8516005213fc27f00290a26144801480ff01fc00a432188c60052020c0410029010e021801480af015c00a40a1814222fa18fc3e3091906f63e181bc81631a1c05841dfa382077a18ed5ff0cb10236325808c829303d40a441a386d6068a0e6c151039903de07b822883b71c7c0ed426f84fa49020b7c16f04dd0c6e0d7890285e71a041794317876e1dea18ac0a517c9021602b8084810f015c043408380ae020a188d62f002902ce02c80b2835306a4002430b834a0c4212dc25b1a590c26031845a85fb0d9c21a41cf83624ffc26640f7839e03da17dc5730af608dc0f1422188ba088217cc481292e12a415c868885ef0aac17542f5854a1d3a179c5df1c610bbe15e921c83a363240e84123806a0adc09141df8b864fb43c397d28247077c0d3400199320002034c069024502be0578000811f0004034808e80e701cc00040c981920002071c0e300010bb60348420833f01a40cf416f82de000207bc0f700010bae370800081a30344000411b823600020cbc197000104be097800085cf01a44e7406580d20192050c00100d202820bdc17b0001073e03481ce85cb112c0004135826a0002137c06904dd0b86034893885bb60a400042db80d2290a114c06904510b26c5f8000858f142c0004295852a0002162c97b000109361268000858761ac00042c180d225da133c06904cd0af6cdd8000857301a44b942b580d227fa159c06912e10ac6034896c855f516400042ab92c60002154d8f900010a76c89800085336094000428f9a520002141d2d500010a069f0800084f701a44ab41bb8376000213cd54f000109b6b92800084d75ddc0004265a9aa0002131cd5900010976b8b800084b759b40004243adf20002120d24f000108f6034895084774064000423780d2127a119c06929b508be8e18000845b5c1c0004227a8820002110d51d000108764dc8000842f544c000421380d22502106c0690e9902ee05d800083ff452c00040bf817e0002030c0610001017e02f800083f701a424340b7816e00020f7c0691211015e02b8000806301a401841e3a3ee000205cc0b9000107868588000834b069400041ab835600020d7c1af0001018e031800083bf20b4aef882883b70dc4b5741b7800201a40db416382c600020eac00100c2097c85841c986660cfc21a405d80d200043a3805d23ed071e1528e32816b3bec7f18fb1016a3f2a0e0c0c5087201442bb95d28373000403494d51a52510448089d5047906d602c86ce801b) (q (ReplayFast.packedGroup 6 0x421c1998331004e260405740ab8a921e1c02c85b705c210cc2f1803f0ef61a1415183250f4a2e92054c62f0e86027e0b283f680cf1e343c38071213208a405480ab0a92152c2d4809f0e4e03f414480e30492285403340fd815201c406681e0815701c405480cd0f0e4264345878d015603f40f08289023903f6114809f01fa174a08ed62901c7097c14840cd80c2015ca25926b06c20a42055d1bd0ef603341ce964906c20a2493581e081531e1c84c82290d161e3403880a9237a1dec19580ab073a033686192cb0486007c14140aba34246f43bd80ab02e215242a596e3013e22e404298c9068102a63c39099045201c4071811d0b52027c06698c90152152c393834081531e1c7dd80a930260e72054c7871f76430c96580a9027e218208ec0710f0e4264345878d0ba6152407ec4a702de058c08f82c705d60d1c4c040e3810a015c1ae409f8b5212a400d407180e2129c04f40c98e823bca04fc01901961e1c04f80c90b8e0ffc0cc87fc8193027c06587870ef600fc00c8071019209a434640c98cda19ac12e80c906fa1ffc2fc930d0d06068c15e8194813f032c3c3803f003201642dc99ab013e0602038c0e30196038c01f80fd0b8e06a407d810906461e9452380e301fa16e42e3853f03f619b43c3801901921ffc038822703c232ac02b40fd8f0e038c01f801907fe1ff40cc805902f64a22071c55d00fe03bc22e91bd01c612a42db82e501fa1e342a4853d0a8a0ae416086850caa075417b801f267e50bc1a180ae81fb01fc07783110b6e46f4219800116423fcc172858d01fa2bbc57a8ae90d2a15842b294a7204d03be155947b0529038e39180ef01c601fc22e82950239038e0778019025e113c071412f8032047661a862700c20782077c6410e46182437486eb0cd6184c308930f05c249e414f811d09c600fc3bd812f0e86006c07785fe825f19ac39186eb023a075a077c16501de53e208ec2f903f5023e0f080b90082028c854808f01da0aac09882c682270af421a4105857a0bf206ac05701720a040dc80410566028a02ac055055501fe254807f237a1b9c36e833b06720cbc19e830f061a16dc2e187bd0e7210d4082805701aa084c16380430a2e6114c2a82f70a920b5418f410580fe46f42e183390b6e1b9c3de832f067a637419c84350dba1ce46828d51021610745b487cb16c9035602b8041042502f6052808c80ff01fc08280bd2c621b7419784a901aa01642e481f70dda1ce418c40d5865e0cf4c6e8a590216341203fc105017a58c41978057042602e402080c30dda2c0c03f912701aa0c8457b40d58dba0cbc39d831280ff015c05c8213020a02f4b1881ed03d612ac03f834f154502f6b18832f067a0c340828a77017a01ac06a4105898a34da05ec057042602f415780410ab502f6197833d061a58c408b810501aa02f40ae8d3681ab2b5406a8a58820b0cbc19e830d2c62045ca5a40eb857a10ac12040d383aa0a42040c043010102de12d8d3d0872124433093cb21fa2294b5840b580b20c1a046c011011a001402c829a811b0044369408182260cda010c0fb24c900460f880b52c4a0c4400881b30d863f5434e8ff2802302d418896250aba46bc3a880b5004258948d782e50aba1f0c1888081095202ec00881f1011a086413b80fb0992042c52d8a5914960a341b782fe811b0234ab080371f0a4dec7c5408d8cc220047d688ad062d020605a83112c4a00440f880810aba46bc7a28f492ee63d2a040c0111ea61b0c0f84045877e652a010c0b5062200440108013008a078414082892426020404680f7086a058cc6e80b704ee3caa05bcaad14962a7c09e87cf0f922aa48438aaa811b020405a8311002258940f8855d235e03aa040c0b50622004401081630026078414498dd0502484cb1280810aba46bc26484a905ca042c0878a5914b61fec17f4081816a0c44008802102c6004c0f0828931ba0a049098045086a499420e813d149609dc7c940659fe6034c7824021802202d418880a300ca00842ae817f01f610cc4f5810914a900860f88011016a0c4405190a90042019404081e3030a04c40fd81b127fe133c07d810b14b21acc1bd408183c201840f1956102e60f4c01181a1051a01f2032c011046607c2010c4a70102018417484092dde008414482d72152028c0b180b50622589400898dd016e15740bf806503220b3c046810513d62c8409e8a54820b5894051817f274e15740df8edd16423fcc7dd83551ef502de0b18011016a0c4414498dd01020184b77962503e202dc146802301d6042c08740b7aac2058c00880b506220a24c6e808100c20ba420496ef004258940f884a9020a0b942e780b701d71acc0a540b78952058c00880b506220a24c6e808100c20ba420496ef016e028c0f880eb0ca21fd4325810f096e074c576867715e503ae3ff820d01d60c62082d561235e1e6c0468b211f763d4c085838081030a240518163002202e4175808f068e03d404080cf036d02d600880b5020a015c02080b921524e9c1c34105816a004408281c104e660fc031822702da0a0490a81c3095203e40ba85e10611041600880853192047407d81051d3a04245a04105810a074205ac011025e041401180b5319202140a4810b0992047405e8e9d1865052607d8a4a825f00440f88149025e008c2538a23023e) (ReplayFast.packedGroup 6 0x293400082a68053005c00240218002023200bd1bd000202d2004c1a9062212a42e198af000300842ae80090002005c1c680331cc1000601084a90052000402d8021237a005c1c68033001238cc08587c30b6e01140238c39021e058c1b9402980021f0c01091bd004f0dac0894001804246f400b838d0066002402d8e330b66042c3e18793000235dc149802716f61f545bc40278f8616dc02e8a6514c21f1453140018f86008400b8793031e2c842db80450001002600487c30042005c3c9802709561294014804504522c84023c12100d2014c13280170f2600a43e18021094a46f4255804504522c8438f92ef00b601fc1c6803310ee01c482f873900ce582436d833f0aa6033c023813480e3099438f8021095601fc00b879306621cc41448071017e007cbc0819f07ca151c29f84bb262207ea038c331004212948de80170f26070cb1b80d70d0604ba033c0670e7101a60298265002e1e4c01487c300421294255804504522c8402d8335068a1cf439c887700cf0a3418e4053804212ac2528029008a014c2728deb00be4ec405f40538042016c00b879300521f0c25284ab008a08a4590838d00660a3c02988770c2609e2029d90730fa1cf2022c7c3004201fc00b879301de65640294029804212943e191bd00fe005c6bb804500ce0aac07780290a2613841324067804212ac02296670f86129400b879304521be2022c021237a1f0c25280170f261a24348942b090263fcabe98f70df1009e004805b0f86008403f80170f264854254805d004e19a41559437285603bccac86a3194e01a411598c90ec9009e00480670042485402d87c3237a005c3c98163004e21dc175801f00e20af408296ef015e011403c407185d601240b187c3242a01748de8b21027e4bbc61c82892d4e0f941f198dd02860a7c087825904ee042c795406780421f0c90a805d237a005c3c98333053a07242a98b2120be586a013c021242a1f0c8de80170f26009a02dc7c3004246f400b8793062206e490a84a70006047405081c92ddd009e05581c9023900260108009004e016c90a84a7000602847ff405b8012016c013802100fe005c3c9806704fa354c7ff82ab06a650ac03b8f050bd23e4c0a3810b0245019e0048027004201fc6a98fff052a3fe202dc009004246f403f80170f26016c2e199191ea20a54a1582c5015217a498c8f2a80130024013805b81c60082013c55d0041002634982a5004246f400b803b02b202744168829102244bc84480092552015c0dc80b905020bac90a855d02c6070c90981c902ee2202010c1d70d9a006400b87930042001402c834d02fa527c5008c570b8e1f4cac4851510060c6c3e04021802e10a40024017802e01b400b81cb004e008403385b704f60b9c25287e501fa01c40c0811f00b60b7416180dd3141019e25480b3002e027c4f581cb0866019c01386750a4a1cf40298ff3094e047c02e81e10502032400182e5014218940659213153d032e0728ae909aa4082064c0d315e22bd45798a9f0de6032444f40b3802e072c03383350666129c055c11f058e145c17b409f804201fc01385c3013e1ff41ff8199286e0b14166409f804e019c01080b30b86646403f82c500ee07ec04f866d015502ce67882cd0e0a2faa04fd91900ee61b42a64067862201c43148021002e072c0138675094e157402e82ef0c96191432889eb25de33c454f8af515a22bb4577821904ea1c0434a860c8043005c0e58027242a157421989eb00ce008418840678066129c0e5811f023a023c09e80fb0701005e01380670166005c04f91bd242a157402e8433038a3fca04fc0b300ce00fc3bd80cb00b2027a065c01901661db435b863a802f019c013869128560a7c00b8067237a48547a54073823e01ca059c067004e01c40658689016646f409b80a505de567408a41379e9603f62db93750fca444c14c81808167009c0658691053e50ac0338017807e1dec059874f0e121db400b817b1db902ce02c80b30e2e1af401a8165002e027433c882d026e09b2065c07100ce192c2fc80cb036a00fc00c874f0b3e1db43d29272819746f425585b71e95019e065806700fe03bc07e91bd02950456019816f0229052e35d8f50827f129c328807c825f0ccc1b7810d0cad019e07e80cb237a019c2e184330aae009c08e41218e7a42d414488ec80a706f4590840b081200043da823b0cd20aac029942a823b129c02e811f16420784cac82890e7903f603380cb0b86038e8de8f528197019c00285c70195019e013806700e2038c07e864b0c8a597c8898309195606a207ec03f02be06a4889826504a5038e8de83112f121a747a240678952075c2ab803f0032009c03380e301fa1b5c2fe812130461cbcc3640fd803203f408e98e50241047637285151af503f6c8c8019100e200c39d832f066201dc3e097590a99038e01f801919e258fc09087050e7602ae198836b24bd02a68de8f4c804f1e1c013803f015256dc03881d700cd027e38b80b30c8e0aec04f406780ce1dea054c027003200fc3c380a900e2421c1448787004e00fc0548071210e0dbc03e40a98ef611fc033c01b0e865ef4054402789521e1c29e85490156009c7dd80cb237a07ec16084330d0a019cbbe9087280e0e72013c0ab0a7a0aac2a4878d0f0e075c8de81fb058210cc34280670e3e)))) (q (q (ReplayFast.packedGroup 6 0x9e3e187370cfd00963e1812500520a9c0258009053e50dc0ea911f05d6015c069836716410076000800900520a7c15394370bf242fc3e1801d05d649a447e8025057a0d7cb77842f0226078c1e781a50ab60bc2012c7c3005d00760008125001200a414f82a7286e058c3e1804b0bea17e42fe90bf00c20d1c199829d042200c439b8025003a01642ad8b21029a388200ec5fd0f8617e419987370089002601387c300120ccc867801d008b0724017c125009619fa004c02700520a9c017829f001242fc02a82f3062a011465386b519c101160928029054e08343e1829f0012009c02a84a705e6007403f95150162011415a807280ab426406682ea804f1f0c0928029054e012c14f8009003a58942fc81ad0d16009c33f4045800201fc45f80550b9d00be1528028801300a4004801e804f07240828027021a1952004c00100520a9c106801d053e1f0c85480a70066004c004990f071a07849658396803b00a4017801d003f0a841528e3e803b1f0c014802f003a016414f8045055e06941858063003e01840f182a70236581c17480e7024e4262022c0010f860494014802f003a016414f82a70efa011405c80d1131a017c16084a90a4607cc25c823d07c1017e000812500520a7c01782a7008a078405c8281131a426490982490ab643b444040458f860494014802f003a0a9c3be805900ce0a7c02f804507ba512c2fc819680bf015c1e88425289649a42fc80d2808b00042ad8029053e1f0c02281af07160f849778100808b015c02f81e303fa56c4035836307c10076000829f0f365fdc10690d721ca0074124944b06b900be000829f217e42a41168013008202e40c682a1071100a600080450f8601bc02c802f057a132401483d303d607d40fc842f05525fa2014c02f00de00a4092822f03e612a2014c001024a1324017806f00b201c4014989b14ee000472b807f0ab605a415781411c9601841284029800201bc02c8071099200bc022807d1fc61664048997b03360efc01440918f860af4cd1809106d252d2048c00100b204947f182bd00fe1f0c12082c9053a08a47f481f328b501f600084c902ce31d2038c0011a7a34e4c048ccc80bb000472e8fef30123f9a017c02f00de01643e1805d164201bc3e18125005e129c61c807115560c0c57940718f86016402e87dd0f8e2bd2017c12500de016402287c300e21c0c6b890872b6a0dbc0488099094e00bc144807c813300043cd83df04d6156c44040918002016c106879880e301bc3e1805900ce19fa037c001024a008c00081250f860512033d5a90cf6078a02dc2cb0119014e0f680b8808b014c0228ac280a704943e1804b80ba03dc17d84a8808b1f1c3e587d115822afcadb8ab4806f000403d4029834a087c157402180020b6200bc03f011900261eb8432800300040108009008a00a4085805302fe05dc71180370096396428885b7002e39843c59375097a578c421881f04364ad4729978f1cb5005e0048037002e011407d80210216050c2d9841d29662d8442c8099107e12f4af1405380420024085805b0042005c00480fb00a500060108009008a050c0148001012a00d4033806f04c25f7c414882b225e469410d826f29663f447fa978f1ff901be010800900520004033810b006a01140a181771e02012c0628fef0a2216dc0378ffd0f164dd425e95e3052e210c13e881f1fea086cbc78fd080df005c004804501f6008408581430b661074a598b6110b6026425e8c6880cf0024014804500de04240bb902310564694414912f104a41cc01a8021028601fc10d94b304de02847fc8fd500e21174033822100ee12f40489374814300240148045021205dc01081430f16019c25e937501425e3c10040a19dfe4ea47f6406f80de00a436180210012408c414912f006a086c2ae8fd480df011400480290212408c41591a5105244bc010814300de52cc1378fbb2f1e3ed2037c009204620ac8d28829225e20b44088035004201140a1841503ba063411d82d727ba01ba010c0170042071c0048e33014244ec7a240a1802e00a400080a11e9a088416d40a1802e00240108e33038e027e908917a80f3023471940778c260a3a038cf05247e3fca034c2211e99019e6348008808f0bb41f44045802e002407d8047008a00a40008069041a019c52883db0e1e15743cb4067948e00a400b8067071a0e941c18a5480cf01a40338045000201c403b8fbb0d863eda03bc07700e20f5452a8a5700f22984328810e80f3005c3f18f5280ef01c400b95b514c201dc1ea8a5500f21f8c7bb4079801209f45258085047218dc52f40779f761ca47a04071802e1e2c79c406980ce01140148a630fca157400b800900ba29940388a5500d210ca038c0170f923d4a033c045001200a400b852500b6014c1c6806714ba16dc02e8a6500d2295420e8411083601dc531874100e24bbc53086f329061dbc48d890b0d6e1caa038c06714ba01dc5238a5101b6296429d807103f501de00b804500b6014c0338a5d148e0f6c2a28a5101b62962038c05b0052019c52e85b700ba29945318009002e0114029806914aa104420e838d0002149452886ff29061a4c0e74069871a0414089836b079a0f545258a6114a2298c13e82772ef5019e8db802880b715740144053886627ac52a4045808a011e0848008808b) (q (ReplayFast.packedGroup 6 0x5d340c98efa80430024002800700023fac8e08f49031a079447c88588037014401a82a50ac500460008009000a005c003801b1fea09f40088ffd1a923f9c4198f4f00b217240108aeb154a0754075401b8012001c7fe801b1e9e01642e4974b1fde008422e8fd105ca325200dc00106f1004600380111cb9005e03f800780da006c0038059002d006e000800700b2025403686a905ea059c01d809d1052210401c801b006e4e7c76e4037800200dc00340398002001c02c8095006e060a00dc001000e0164036801b1dba00de049807a803700140048001012a001c02c803700da0bd402b86a902ce00ec04e882520e609344169157017e0b5c18283590eb21dac00d8557018a1434a4592c5018e0fcc0a7885310aa0cb4494825704aa1c6c404807b0f5a26aa01bc00900020254003805900721aa435581670182060c0848036807304240008159000e016404a80390182060c01b4039800a00040048035000e01640ac8097105646940c481e6806f00145398007037601641278a47084e6372003c00105b20c1a002c005000e01b2018c05705020d2c01640138002395a003c001000a072c0038013021600c454980e08063001400980070057000472b81cb099203eca5d4027810a63240a44013800a10540094007800a072c02b81b3000e009c046400780ae02e40c68005095216341808007005600c4083800480630004103989a8057000400281cb1525001e0008005000e132402b80b903960c0c5498aa314ee07540c1813105ed001e153800700ae02e40dc807f000a072c015979d33220b441818a968057000401584c9000e0b44368402b800e015c05c81b900fe00140e5802b00020d9426482a705a22ac455c80d9149900aeb5c81da800f00042648005039606cc043800f0282010c0dc82a7005a001c01581d90062296408b830306da2a8a018c00105bd001e00080bb000e132402b80b9050201fc00281cb081a062c098812d005e0c0c54b8285069658e4893871f065100be05d804300ae02e40dc807f07be07bc04181db046e1ffa015c02b14d500b602b828105d6484cb5c8082805706cc02b80b9050201fc00281cb081a22040f782851ada0d2c8938a790e3e0852007c0010086015c05c818311220b1c07682a714d5001e0008009000a27ac00780070056030c7f9402b80020024002800f13d6001c7f597f31cc1001e00080091fd6008c003817300c9003e004800513d6003c730805b014d003e0008009001e008c7f9400f8002002436a400b80120222002c009001e00140058095011200a600080091fd60164c048ff2804300047f7858f1fcd002e00291c10015007615f98051fd9003e002800b081a003c116801d004200a40158205040602e407f8179009202f48e080091e0a3eec0888f92805706340008009045a008401491c11fd60f147824029811a22fc06a40218012000402c85c91fe63fac7828fd505ca13240a8855909aa131402b805317a900760008009000a08b4005816d031a00742e482171fd63c1405183c500810076254800a801f002400080050016395c730800f00c605b4157818d1c465d2c1e28002801f0024000800b000a394c73085c900b2396472b82e50992626ca31400b800a0004004805902ae01ea002c001000a002c38486a90042023417a874f21562094839824d1056428c4148841105a204401d81670e6a1d6401b809303c63b7416b84c50a1a031445896ab277a14dcad080df01d204ea005c021001602343a7400b80025fcc3544005800a0e3400580131c65002e004800b000a0a947a9917b105a2094408888b005200740078f452ba653ac7a5400f84423d4400780091ea610ec11f401d803a3d32014c00100163d2400e8f4d08ba00a200ec2a5013e002e002800b0033000415280071e92129c549801c8017001471980078082016c8544005800e178c002855707d600da002c001000a001c384807b00021aa479c801901261cd476e87690399001e0038f510016003e3598f4e8017002400584a91ea616f47a580071ea2001479c80a5094e3cac48e816f007209dcab6820b10e2219445382252ba60e3c7a28a9d08ba0212005c00900023d242548f530b7a3d2c0038f51000a003c719400780020024254858d000a3ce47a48f530b7a3d2c284802b1c66071c1da815b1e9e2094414882b0cd241cc459800b225e428c7a2800700d100ae00480011e9212a47a985bd1e96001479c84a702de023405e82ab005608842ac8f4480573cac13b840d023e021405c8a9d0726638c09888808053159c7a2400780023d240b58d031a0e0aac2838693054a103c209827d04b201d4003804d009e223c196892910a600ac7a58103005100ae004816b075a03c42c784ed072a50fc2b68129033900a60498edc804b00047a4400580023ce40028079012a0d44169835a802f005c3a74005804a129c00240259e720094014803f0e9d00a679c80251c6600241888057011e46bc7a940278622023a012c0011e92007e152816b003a0064015401d8012015c00180b91ea63d140c691af1e9612b446d88dd2562229c016401380660232004c02900120a9c00f82a3006500260098029053e002434882a6802700a414f812500121f0c15394370bfa17e40258025003a004c12281e101720bac1448027039242ec0f582af008d) (ReplayFast.packedGroup 5 0x135403d4027803a024c0029023104a222c04880090d363d1200ec3750041006e049801b003a002400280211cb2394cbf88e5e803b00240028235000a408c412888b2ba61acc7f84009805600740558009004e3d42004c0050cea0074046804500b202fc004401d800a19d4046802f00563d340c3802f00c6001402c82af003a396a017c02b005e0084002827d050e006c7198059007239642c78aa5010a0d9c069402f800a19d40278287001b023401f4009815600ac03180050042002403782af02da014c01f902300a2063432f8497104a0554006402b800a00ac42c92b12046216c8978675006a02341378e5a805700842d3810b030e0152013c6b3000900860028675011a0084025800500260a1c03380ab0d6601d2010c02100ca024c0354021800a006c19380128037001433a808c802342b402640058022006c0108027039600ac019838d02de00bc04980f508660014028402f814a00ccaae885710b6222c897826f248209dc05395d31f1500161bb8004805700ac013c021004e38cc048803e804f00dc013803501663d1401c8068804f029401780910212009a017c06f008e013c02c80bc802f005c0184007805e001a00cc019000d005600b8014818f005c07540c581e6001a061c1df000d021e04380068183046400340038006001a011c321000d00060008023000d02feba58006801300247f940bd801204e205ac311000d02ce25480068163000412340af80023b82055c221000d02a6a758006814f227400340a3802e0b22050c0010ab5027e00b99a08133005c158409780022b72049d1af000d02468e080068113005c0ff4005800a2b62042c00515d501fe0028ab480fb0014574407b800a323203cc001031501de0008e7a80eb00047f44073800239d2037c0091ea501b60008fe680d700047f1406980123f52033c0011fc9019600080091fd501860048d5280bf000469c405b894e001a02ac00503c9014e0048ffe80a30024782404f80123fe2026c0050609012e0008fca80930004732404780123e4a022c45d000d00fe0048e60807317240034037801200dc7a980590ab23fca01bc007238246bc2ac8f4a80430084003800100123fac8e08f48804300040108e570012001c00080a51fd63e248d7820e806b589400340218012001c0008e571fd63f2c01980a52382089cb1298c91f123d2416b924110fa088a00dc009000e000401a801b0266098c7f58fcb23823d240108fe51f4a09ba010c009000e00047f591c11e92042c22e822100ee5e24a75828f04ca3fa42c68619004208ec0028017000235b47f18f4902164ec414496ef2d4e1384c6e86db166a))) (q (q (ReplayFast.packedGroup 4 0x20c06780a103d21b6c04d81528053009c001801f2ffe019a00fc019054d005600c82a7004e000c00c806d2a5a3c02001c0010026000c72c401380320232001c019004e004c72e85090006394c21c849131de12b2001c01b001a0074002800b003233340618003051e03e42708015013e1b6c021801f05161cccba0401fb14e0066004800b000a02d405980930122030404782e5003e00640588073009200a403b40198012002c0138005012202d4049808f003e00640608e591ca612b48f9892311b5007e002800b016a030404982e50166007c058804b00ea01ac014c2ab09aa02b403e401f804e0064059858d02c25544c2e885880330024005800500b6024405a8093011e00947198019003e3ce2005c00d000a006c005803f0082018400a8023009e023435b8053018a22fa005c00500c200a40238087009e002c037808101461adc029400b804e00ac04a80650b4e554442c92b1001655e2014c0270056019401e82b7013a20ac8d2802905c601ba014c2b7005100ae004806502c2055403782af00a1009e0c6801a80430b5c006401d80120a0200dc0090171003600281b88013015c002c009000a006c010856700d1001600d80050cea003200dc01b017600740028675011a0024010809305ca009c7198ccd1ca6396401c80c70b1e) (ReplayFast.packedGroup 3 0x6400080090006391c00a812a8023004c00c80090002000c0138e47004a01ac2cd824a8013003c00482ae801f007400d800b000a006401080130006003c01180bf01525f740458271010e00eccd48e4700220272007c013014200a4007802b0032004c723805900b900ae00c80270006004c00780291c8e01640158f8b20823b9a015c021000642040d34029803200a403686c100cd00a60098019004e000c057800f1c8e0054a968edc802b000c01385a70495003e0108015003e003c02f8cf50a1a000405b400f8032004c00280290002003a014c00d003a0014009801b003200a402181ab0102022404c809f04fe)) (q (ReplayFast.packedGroup 1 0xb404b834900f204c4096800700fd0056006800f000a002400b40018002006400182bf1a910006009800100e100460088009012e000a008c0110026) (ReplayFast.packedGroup 0 0x34009800f003600240058005000600440218001003e005419b828506d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41596 : (runProg 6 (evenMask 217) (s41596,get4 s41596 0) p41596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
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
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h34 h36 h38 h44 h56 h72 h74 h85 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s41596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3313,Z7770,(R u1 Z3 1)⟩,⟨Z826,Z4520,Z826,Z826⟩,⟨(R u91 Z1590 91),Z5314,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2590 u98 98),Z6872,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z187,Z3563,Z187,Z187⟩,⟨Z1019,(R (R Z4766 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u101 Z1901 101),Z5677,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2784,Z7028,Z2784,Z2784⟩⟩,⟨⟨(R u44 Z572 44),Z3839,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u44 Z2246 44),Z6294,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 Z2955 57),(R (R Z7359 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4120,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1489,Z5060,Z1489,Z1489⟩,⟨Z2427,Z6700,Z2427,Z2427⟩,⟨Z3195,Z7516,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3357,Z7793,(R u65 Z26 65)⟩,⟨Z898,Z4612,Z898,Z898⟩,⟨Z1635,(R Z5373 u36 36),Z1635,Z1635⟩,⟨Z2642,Z6921,Z2642,Z2642⟩⟩,⟨⟨(R Z294 u72 72),Z3620,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 (R u21 Z1096 21) 24),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5793,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2850,Z7074,Z2850,Z2850⟩⟩,⟨⟨Z621,Z3880,Z621,Z621⟩,⟨Z1351,(R (R Z4903 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u101 Z2322 101),Z6378,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7388,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z750,Z4164,Z750,Z750⟩,⟨Z1510,Z5089,Z1510,Z1510⟩,⟨Z2445,(R (R Z6769 u34 34) u98 98),Z2445,Z2445⟩,⟨Z3211,Z7545,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3415,Z7817,(R u65 Z62 65)⟩,⟨Z927,Z4726,Z927,Z927⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5405,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2676,Z6950,Z2676,Z2676⟩⟩,⟨⟨Z406,Z3694,Z406,Z406⟩,⟨Z1112,(R (R Z4811 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u10 Z2124 10),Z6040,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u56 (R u24 Z2872 24) 56),(R (R Z7136 u34 34) u98 98),(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩⟩,⟨⟨Z670,(R (R Z3996 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1388 91),Z4946,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2361,(R (R Z6554 u34 34) u98 98),Z2361,Z2361⟩,⟨(R u57 Z3106 57),Z7440,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z772,Z4304,Z772,Z772⟩,⟨Z1529,Z5125,Z1529,Z1529⟩,⟨Z2471,Z6795,Z2471,Z2471⟩,⟨Z3263,Z7702,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3475,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z970 91),(R (R Z4748 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1854,Z5481,Z1854,Z1854⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7000 u34 34) u98 98),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u10 Z482 10),Z3756,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u21 Z1164 21),(R (R Z4846 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2219 u108 108),Z6096,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2937 121),Z7301,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z686,(R (R Z4030 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1422 91),Z5005,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2394,Z6598,Z2394,Z2394⟩,⟨Z3172,Z7464,Z3172,Z3172⟩⟩,⟨⟨Z800,Z4420,Z800,Z800⟩,⟨Z1547,Z5180,Z1547,Z1547⟩,⟨(R u121 Z2525 121),(R (R Z6845 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u56 Z3281 56),(R (R Z7747 u34 34) u98 98),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3317,Z7774,(R u1 Z10 1)⟩,⟨Z830,Z4532,Z830,Z830⟩,⟨(R u91 Z1597 91),Z5318,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,Z6879,Z2594,Z2594⟩⟩,⟨⟨Z191,Z3570,Z191,Z191⟩,⟨Z1031,(R (R Z4770 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u37 Z1959 37),Z5723,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7033,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z3859,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4871 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2278 37),(R (R Z6312 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2976 121),Z7366,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4128,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1498 u85 85),Z5066,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2433 u103 103),Z6725,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3199,(R (R Z7525 u34 34) u98 98),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,Z7803,(R u65 Z30 65)⟩,⟨Z908,Z4652,Z908,Z908⟩,⟨Z1648,(R Z5379 u36 36),Z1648,Z1648⟩,⟨Z2647,Z6927,Z2647,Z2647⟩⟩,⟨⟨(R Z298 u102 102),Z3647,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u21 Z1100 21),(R (R Z4796 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z5854,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7084,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R Z643 u5 5),Z3886,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1357 u74 74),Z4910,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2342,(R (R Z6534 u34 34) u98 98),Z2342,Z2342⟩,⟨(R u44 Z3069 44),Z7400,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z754,Z4184,Z754,Z754⟩,⟨Z1514,Z5094,Z1514,Z1514⟩,⟨Z2449,Z6774,Z2449,Z2449⟩,⟨Z3239,Z7559,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z88,Z3443,Z7837,Z88⟩,⟨Z931,(R (R Z4734 u8 8) u72 72),Z931,Z931⟩,⟨(R Z1788 u36 36),Z5436,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2683,Z6958,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z443 65),Z3727,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1140,(R (R Z4817 u8 8) u72 72),Z1140,Z1140⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z6062 u34 34) u98 98),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u56 (R u24 Z2877 24) 56),Z7147,(R u56 (R u24 Z2877 24) 56),(R u56 (R u24 Z2877 24) 56)⟩⟩,⟨⟨Z674,(R (R Z4004 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1392 91),Z4958,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2371,(R (R Z6560 u34 34) u98 98),Z2371,Z2371⟩,⟨(R u57 Z3123 57),(R (R Z7447 u34 34) u98 98),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z776,Z4324,Z776,Z776⟩,⟨Z1535,Z5141,Z1535,Z1535⟩,⟨Z2481,Z6803,Z2481,Z2481⟩,⟨Z3268,(R (R Z7733 u34 34) u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z139,Z3495,Z139,Z139⟩,⟨(R u91 Z979 91),(R (R Z4752 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1867 u98 98),Z5493,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u101 Z2729 101),Z7008,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3780,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z4851 u8 8) u72 72),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2224 44),Z6134,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2942 121),Z7311,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z4042 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1426 91),Z5011,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2403,Z6614,Z2403,Z2403⟩,⟨Z3178,Z7474,Z3178,Z3178⟩⟩,⟨⟨Z804,Z4444,Z804,Z804⟩,⟨Z1551,Z5199,Z1551,Z1551⟩,⟨Z2541,Z6852,Z2541,Z2541⟩,⟨Z3291,(R (R Z7757 u34 34) u98 98),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3326,Z7784,(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z859 65),Z4546,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u24 Z1614 24),Z5325,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2621,Z6885,Z2621,Z2621⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3589,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1038 u88 88),(R (R Z4781 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1969 37),Z5744,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7054,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z596,Z3866,Z596,Z596⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4880 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2304 101),Z6320,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2980 121),Z7373,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z726,Z4140,Z726,Z726⟩,⟨Z1502,Z5076,Z1502,Z1502⟩,⟨Z2437,Z6737,Z2437,Z2437⟩,⟨Z3203,(R (R Z7529 u34 34) u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,Z7808,(R u65 Z34 65)⟩,⟨Z916,Z4672,Z916,Z916⟩,⟨Z1655,Z5383,Z1655,Z1655⟩,⟨(R u56 Z2652 56),Z6935,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3665,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1104 21),(R (R Z4800 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u121 Z2096 121),(R (R Z5990 u34 34) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2862 56),(R (R Z7118 u34 34) u98 98),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z648,(R (R Z3982 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1379 91),Z4918,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2351 u38 38),(R (R Z6538 u34 34) u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3093,Z7406,Z3093,Z3093⟩⟩,⟨⟨Z759,Z4260,Z759,Z759⟩,⟨Z1518,Z5101,Z1518,Z1518⟩,⟨(R u44 Z2453 44),Z6782,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3247,(R (R Z7691 u34 34) u98 98),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3449,Z7846,(R u1 Z92 1)⟩,⟨Z935,(R (R Z4738 u8 8) u72 72),Z935,Z935⟩,⟨Z1801,Z5452,Z1801,Z1801⟩,⟨Z2693,Z6988,Z2693,Z2693⟩⟩,⟨⟨(R u10 Z462 10),Z3745,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R Z4827 u8 8) u72 72),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6070,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2915 57),Z7159,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u10 Z678 10),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1396 27),Z4965,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2379 u102 102),(R (R Z6566 u34 34) u98 98),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3138 121),(R (R Z7451 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z781,Z4360,Z781,Z781⟩,⟨Z1539,(R Z5154 u36 36),Z1539,Z1539⟩,⟨Z2485,Z6833,Z2485,Z2485⟩,⟨(R u56 Z3273 56),(R (R Z7738 u34 34) u98 98),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3521,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z989,(R (R Z4756 u8 8) u72 72),Z989,Z989⟩,⟨(R u37 Z1879 37),Z5587,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2740 101),Z7014,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3816,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u24 Z1202 24),(R (R Z4856 u8 8) u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2230 44),Z6162,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2946,Z7347,Z2946,Z2946⟩⟩,⟨⟨Z701,Z4060,Z701,Z701⟩,⟨(R u91 Z1430 91),Z5026,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2409,Z6624,Z2409,Z2409⟩,⟨Z3182,Z7478,Z3182,Z3182⟩⟩,⟨⟨Z810,Z4464,Z810,Z810⟩,⟨(R u27 Z1560 27),Z5214,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2568,Z6858,Z2568,Z2568⟩,⟨Z3297,(R (R Z7761 u34 34) u98 98),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,Z7788,(R u65 Z22 65)⟩,⟨Z883,(R Z4578 u36 36),Z883,Z883⟩,⟨Z1622,(R Z5353 u36 36),Z1622,Z1622⟩,⟨Z2630,Z6895,Z2630,Z2630⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3602,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4785 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1973 37),(R Z5772 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2815 56),Z7064,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3875,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u10 Z1327 10),(R (R Z4888 u8 8) u72 72),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u101 Z2313 101),(R (R Z6362 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7383,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z733,Z4154,Z733,Z733⟩,⟨Z1506,Z5081,Z1506,Z1506⟩,⟨(R u44 Z2441 44),Z6742,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3207,Z7534,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3388,Z7813,(R u1 Z38 1)⟩,⟨Z922,Z4692,Z922,Z922⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5394,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2660 56),Z6941,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3689,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u24 Z1108 24),(R (R Z4804 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u121 Z2109 121),Z6000,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2867 56),(R (R Z7132 u34 34) u98 98),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z665,(R (R Z3988 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1383 91),Z4930,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2355 u38 38),(R (R Z6548 u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3101 u108 108),(R (R Z7434 u34 34) u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z765,Z4280,Z765,Z765⟩,⟨Z1524,Z5115,Z1524,Z1524⟩,⟨Z2464,Z6788,Z2464,Z2464⟩,⟨Z3258,(R (R Z7695 u34 34) u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3470,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z954 27),(R (R Z4742 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1814 u103 103),(R Z5464 u36 36),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2698 u120 120),(R (R Z6996 u34 34) u98 98),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u10 Z475 10),Z3750,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R (R Z4838 u8 8) u72 72),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨Z2209,Z6082,Z2209,Z2209⟩,⟨(R u121 Z2932 121),Z7169,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 Z682 10),(R (R Z4022 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1402 27),(R Z4981 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2388,Z6580,Z2388,Z2388⟩,⟨(R u121 Z3149 121),Z7458,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z789,Z4388,Z789,Z789⟩,⟨Z1543,Z5175,Z1543,Z1543⟩,⟨(R u57 Z2493 57),(R (R Z6840 u34 34) u98 98),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3277,(R (R Z7743 u34 34) u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z176,Z3545,Z176,Z176⟩,⟨(R u24 Z1002 24),(R (R Z4760 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1885 37),Z5606,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2766 56),Z7024,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3829,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u44 Z2239 44),Z6262,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2950 57),(R (R Z7354 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z711,Z4096,Z711,Z711⟩,⟨Z1470,Z5039,Z1470,Z1470⟩,⟨Z2415,Z6663,Z2415,Z2415⟩,⟨Z3188,Z7486,Z3188,Z3188⟩⟩,⟨⟨Z819,Z4488,Z819,Z819⟩,⟨(R u91 Z1580 91),Z5278,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2580,Z6862,Z2580,Z2580⟩,⟨Z3306,(R (R Z7765 u34 34) u98 98),Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3314 u120 120),Z7771,(R u1 Z5 1)⟩,⟨(R Z827 u72 72),Z4524,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1591 91),Z5315,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2591 u98 98),Z6874,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R Z188 u72 72),Z3564,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1025,(R (R Z4767 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u101 Z1902 101),(R Z5708 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2786,Z7029,Z2786,Z2786⟩⟩,⟨⟨(R u44 Z574 44),Z3841,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z4868 u8 8) u72 72),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6309 u34 34) u98 98),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2973 121),(R (R Z7360 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4122,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1494 u85 85),Z5062,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2429 u103 103),Z6717,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3196,Z7519,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3359,Z7794,(R u65 Z27 65)⟩,⟨Z901,Z4616,Z901,Z901⟩,⟨Z1642,(R Z5375 u36 36),Z1642,Z1642⟩,⟨Z2644,(R (R Z6922 u34 34) u98 98),Z2644,Z2644⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3642,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 (R u21 Z1097 21) 24),(R (R Z4790 u8 8) u72 72),(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),Z5799,(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7076,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R Z639 u5 5),Z3881,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1354 u74 74),Z4904,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2325,Z6379,Z2325,Z2325⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7390,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z751,Z4178,Z751,Z751⟩,⟨Z1511,Z5090,Z1511,Z1511⟩,⟨(R u44 Z2446 44),Z6770,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3219,Z7552,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,Z7833,(R u65 Z64 65)⟩,⟨Z928,Z4728,Z928,Z928⟩,⟨Z1765,Z5409,Z1765,Z1765⟩,⟨Z2677,Z6951,Z2677,Z2677⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3696,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1115,(R (R Z4812 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u44 Z2129 44),Z6058,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u56 (R u24 Z2874 24) 56),Z7137,(R u56 (R u24 Z2874 24) 56),(R u56 (R u24 Z2874 24) 56)⟩⟩,⟨⟨Z671,(R (R Z3998 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1389 91),Z4952,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2365,(R (R Z6555 u34 34) u98 98),Z2365,Z2365⟩,⟨(R u57 Z3110 57),Z7442,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z773,Z4308,Z773,Z773⟩,⟨Z1530,Z5127,Z1530,Z1530⟩,⟨Z2475,(R (R Z6796 u34 34) u98 98),Z2475,Z2475⟩,⟨Z3264,Z7719,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z971 91),(R (R Z4749 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1863,Z5485,Z1863,Z1863⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7001,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u10 Z483 10),Z3757,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1193,(R (R Z4847 u8 8) u72 72),Z1193,Z1193⟩,⟨(R Z2220 u108 108),Z6098,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2939 121),Z7302,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z687,(R (R Z4032 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1423 91),Z5006,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2400,Z6606,Z2400,Z2400⟩,⟨Z3173,Z7465,Z3173,Z3173⟩⟩,⟨⟨(R Z801 u8 8),Z4422,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1548,Z5184,Z1548,Z1548⟩,⟨(R u121 Z2529 121),(R (R Z6846 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u56 Z3282 56),(R (R Z7754 u34 34) u98 98),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3319,Z7775,(R u1 Z15 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4536,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1598 91),Z5320,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2600,Z6880,Z2600,Z2600⟩⟩,⟨⟨(R Z192 u72 72),Z3572,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1035,(R (R Z4773 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u37 Z1960 37),Z5724,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7035,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u44 Z583 44),Z3860,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4873 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2284 37),Z6317,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2977 121),Z7367,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4130,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1499 u85 85),Z5070,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2434 u103 103),Z6732,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3200,(R (R Z7526 u34 34) u98 98),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3376,Z7805,(R u65 Z31 65)⟩,⟨Z910,Z4662,Z910,Z910⟩,⟨Z1651,(R Z5380 u36 36),Z1651,Z1651⟩,⟨(R u56 Z2648 56),Z6928,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨Z300,Z3651,Z300,Z300⟩,⟨(R u21 Z1101 21),(R (R Z4797 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z5966,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R Z2858 u103 103),(R (R Z7085 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z3976 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1358 u74 74),Z4912,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2345,(R (R Z6535 u34 34) u98 98),Z2345,Z2345⟩,⟨Z3074,(R (R Z7401 u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨Z755,Z4187,Z755,Z755⟩,⟨Z1515,Z5095,Z1515,Z1515⟩,⟨Z2450,Z6775,Z2450,Z2450⟩,⟨Z3240,Z7566,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3445,Z7839,(R u1 Z89 1)⟩,⟨Z932,(R (R Z4735 u8 8) u72 72),Z932,Z932⟩,⟨(R Z1789 u36 36),Z5441,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2687,(R (R Z6982 u34 34) u98 98),Z2687,Z2687⟩⟩,⟨⟨(R u65 Z447 65),Z3729,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1141,(R (R Z4818 u8 8) u72 72),Z1141,Z1141⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6063 u34 34) u98 98),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u56 (R u24 Z2878 24) 56),Z7148,(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩⟩,⟨⟨Z675,(R (R Z4006 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1393 91),Z4959,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2374,(R (R Z6562 u34 34) u98 98),Z2374,Z2374⟩,⟨(R u121 Z3132 121),(R (R Z7448 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z777,Z4328,Z777,Z777⟩,⟨Z1536,Z5146,Z1536,Z1536⟩,⟨(R Z2482 u108 108),Z6804,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R u56 Z3269 56),(R (R Z7735 u34 34) u98 98),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨Z141,Z3505,Z141,Z141⟩,⟨(R u91 Z980 91),(R (R Z4753 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5532 u36 36),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u101 Z2732 101),Z7010,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3783,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z4852 u8 8) u72 72),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 Z2226 44),Z6138,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2943 121),Z7312,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z691,(R (R Z4044 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1427 91),(R Z5012 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2404,Z6618,Z2404,Z2404⟩,⟨Z3179,Z7475,Z3179,Z3179⟩⟩,⟨⟨Z806,Z4448,Z806,Z806⟩,⟨Z1552,Z5201,Z1552,Z1552⟩,⟨Z2554,Z6853,Z2554,Z2554⟩,⟨Z3293,(R (R Z7758 u34 34) u98 98),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,Z7785,(R u65 Z19 65)⟩,⟨(R u65 Z866 65),Z4548,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u24 Z1617 24),Z5328,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2623,Z6886,Z2623,Z2623⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3596,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1040 u88 88),(R (R Z4782 u8 8) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1970 37),Z5750,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2806,Z7057,Z2806,Z2806⟩⟩,⟨⟨Z608,Z3868,Z608,Z608⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4882 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2307 101),Z6332,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2981 121),Z7374,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z728,Z4142,Z728,Z728⟩,⟨Z1503,Z5077,Z1503,Z1503⟩,⟨Z2438,(R (R Z6738 u34 34) u98 98),Z2438,Z2438⟩,⟨Z3204,(R (R Z7530 u34 34) u98 98),Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z35,Z3384,Z7809,Z35⟩,⟨Z918,Z4676,Z918,Z918⟩,⟨(R Z1656 u88 88),Z5384,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u56 Z2654 56),(R (R Z6936 u34 34) u98 98),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3666,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1105 21),(R (R Z4801 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2100 121),(R (R Z5992 u34 34) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 (R u24 Z2863 24) 56),(R (R Z7128 u34 34) u98 98),(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨Z651,(R (R Z3984 u8 8) u72 72),Z651,Z651⟩,⟨(R u91 Z1380 91),Z4922,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2352,(R (R Z6539 u34 34) u98 98),Z2352,Z2352⟩,⟨Z3096,Z7408,Z3096,Z3096⟩⟩,⟨⟨Z760,Z4263,Z760,Z760⟩,⟨Z1519,Z5102,Z1519,Z1519⟩,⟨(R u44 Z2454 44),(R (R Z6783 u34 34) u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3251,(R (R Z7692 u34 34) u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3463,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z936,(R (R Z4739 u8 8) u72 72),Z936,Z936⟩,⟨Z1811,Z5456,Z1811,Z1811⟩,⟨(R Z2694 u120 120),(R (R Z6992 u34 34) u98 98),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u10 Z469 10),Z3746,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R (R Z4828 u8 8) u36 36) u72 72),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2170,Z6072,Z2170,Z2170⟩,⟨(R u57 Z2929 57),Z7162,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z679,(R (R Z4014 u8 8) u72 72),Z679,Z679⟩,⟨(R u27 Z1398 27),Z4968,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2380 u102 102),(R (R Z6568 u34 34) u98 98),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3142 121),(R (R Z7452 u34 34) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z783,Z4364,Z783,Z783⟩,⟨Z1540,(R Z5156 u36 36),Z1540,Z1540⟩,⟨(R Z2486 u108 108),Z6835,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3274,(R (R Z7739 u34 34) u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3522,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z990 24),(R (R Z4757 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u37 Z1880 37),Z5596,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2748 u85 85),Z7015,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z550 91),Z3817,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u24 Z1203 24),(R (R Z4857 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u44 Z2233 44),(R (R Z6254 u34 34) u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2947 57),Z7349,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z705,Z4068,Z705,Z705⟩,⟨Z1446,Z5029,Z1446,Z1446⟩,⟨Z2411,Z6628,Z2411,Z2411⟩,⟨Z3184,Z7481,Z3184,Z3184⟩⟩,⟨⟨Z813,Z4468,Z813,Z813⟩,⟨(R u27 Z1565 27),Z5215,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2571,Z6859,Z2571,Z2571⟩,⟨Z3300,(R (R Z7762 u34 34) u98 98),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,Z7789,(R u65 Z23 65)⟩,⟨Z892,(R Z4584 u36 36),Z892,Z892⟩,⟨(R u24 Z1623 24),Z5354,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2632,Z6897,Z2632,Z2632⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3603,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4786 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1974 37),(R Z5776 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2824,Z7068,Z2824,Z2824⟩⟩,⟨⟨(R Z616 u108 108),Z3876,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1329,(R (R Z4891 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u101 Z2316 101),(R (R Z6364 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7384,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z739,Z4156,Z739,Z739⟩,⟨Z1507,Z5082,Z1507,Z1507⟩,⟨(R u44 Z2442 44),Z6743,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3208,Z7540,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3390,Z7814,(R u10 (R u1 Z40 1) 10)⟩,⟨Z924,Z4700,Z924,Z924⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5397,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2662,Z6942,Z2662,Z2662⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3690,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u24 Z1109 24),(R (R Z4806 u8 8) u72 72),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2112,Z6010,Z2112,Z2112⟩,⟨(R u56 (R u24 Z2868 24) 56),(R (R Z7133 u34 34) u98 98),(R u56 (R u24 Z2868 24) 56),(R u56 (R u24 Z2868 24) 56)⟩⟩,⟨⟨Z666,(R (R Z3990 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1384 91),Z4935,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2356,(R (R Z6550 u34 34) u98 98),Z2356,Z2356⟩,⟨(R Z3102 u108 108),Z7435,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z768,Z4288,Z768,Z768⟩,⟨Z1526,Z5116,Z1526,Z1526⟩,⟨Z2465,Z6789,Z2465,Z2465⟩,⟨Z3259,(R (R Z7696 u34 34) u98 98),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3471,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z959,(R (R Z4743 u8 8) u72 72),Z959,Z959⟩,⟨(R Z1817 u103 103),Z5473,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2699 u120 120),(R (R Z6997 u34 34) u98 98),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u10 Z478 10),Z3752,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z2211,Z6084,Z2211,Z2211⟩,⟨(R u121 Z2933 121),Z7296,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z683 10),(R (R Z4024 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1403 27),Z4988,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2389,Z6582,Z2389,Z2389⟩,⟨(R u121 Z3150 121),Z7459,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z796,Z4404,Z796,Z796⟩,⟨Z1544,Z5176,Z1544,Z1544⟩,⟨Z2511,(R (R Z6842 u34 34) u98 98),Z2511,Z2511⟩,⟨(R u56 Z3278 56),(R (R Z7744 u34 34) u98 98),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨Z181,Z3546,Z181,Z181⟩,⟨Z1005,(R (R Z4761 u8 8) u72 72),Z1005,Z1005⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5608 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u56 Z2768 56),Z7025,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3830,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u44 Z2242 44),Z6264,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2951 57),(R (R Z7356 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z712,Z4104,Z712,Z712⟩,⟨Z1476,Z5040,Z1476,Z1476⟩,⟨Z2418,Z6674,Z2418,Z2418⟩,⟨Z3192,Z7488,Z3192,Z3192⟩⟩,⟨⟨Z822,Z4506,Z822,Z822⟩,⟨(R u91 Z1584 91),Z5282,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2582,Z6869,Z2582,Z2582⟩,⟨Z3309,(R (R Z7766 u34 34) u98 98),Z3309,Z3309⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3315 u120 120),Z7772,(R u1 Z6 1)⟩,⟨(R Z828 u72 72),Z4526,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1592 91),Z5316,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2592 u98 98),Z6875,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R Z189 u72 72),Z3566,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1029,(R (R Z4768 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 Z1903 101),(R Z5710 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2788,Z7030,Z2788,Z2788⟩⟩,⟨⟨(R u10 Z576 10),Z3854,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z4869 u8 8) u72 72),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6310 u34 34) u98 98),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2974 121),(R (R Z7361 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4126,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1495 u85 85),Z5064,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2430 u103 103),(R (R Z6721 u34 34) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3197,(R (R Z7522 u34 34) u98 98),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3372,Z7795,(R u65 Z28 65)⟩,⟨Z904,Z4620,Z904,Z904⟩,⟨Z1644,(R Z5376 u36 36),Z1644,Z1644⟩,⟨Z2645,Z6924,Z2645,Z2645⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3644,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 (R u21 Z1098 21) 24),(R (R Z4792 u8 8) u72 72),(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z5816,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7078,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R Z640 u5 5),Z3882,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1355,Z4908,Z1355,Z1355⟩,⟨Z2329,(R (R Z6494 u34 34) u98 98),Z2329,Z2329⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7394,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z752,Z4180,Z752,Z752⟩,⟨Z1512,Z5091,Z1512,Z1512⟩,⟨(R u44 Z2447 44),Z6771,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3233,Z7554,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3420,Z7835,(R u65 Z67 65)⟩,⟨Z929,Z4730,Z929,Z929⟩,⟨(R Z1786 u36 36),Z5431,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2681,Z6953,Z2681,Z2681⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3725,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1138,(R (R Z4815 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6060,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u56 (R u24 Z2875 24) 56),Z7140,(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4000 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1390 91),(R Z4956 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2367,(R (R Z6556 u34 34) u98 98),Z2367,Z2367⟩,⟨(R u57 Z3112 57),(R (R Z7444 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z774,Z4312,Z774,Z774⟩,⟨Z1533,Z5136,Z1533,Z1533⟩,⟨Z2476,Z6798,Z2476,Z2476⟩,⟨Z3265,Z7721,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3491,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z973 91),(R (R Z4750 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1865 u98 98) u108 108),Z5487,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7003,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u10 Z484 10),Z3773,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1194,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1194,Z1194⟩,⟨(R Z2221 u108 108),Z6114,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2940 121),Z7303,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z4038 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1424 91),Z5009,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,Z6610,Z2401,Z2401⟩,⟨Z3174,Z7466,Z3174,Z3174⟩⟩,⟨⟨(R Z802 u8 8),Z4424,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1549,Z5190,Z1549,Z1549⟩,⟨(R u121 Z2532 121),(R (R Z6847 u34 34) u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3283,(R (R Z7755 u34 34) u98 98),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3321,Z7782,(R u1 Z16 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4542,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1606,Z5322,Z1606,Z1606⟩,⟨Z2616,Z6881,Z2616,Z2616⟩⟩,⟨⟨(R Z193 u72 72),Z3575,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1036 u88 88),(R (R Z4776 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1961 37),Z5725,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7036,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u44 Z584 44),Z3861,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4874 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2285 37),Z6318,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2978 121),Z7371,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z724,Z4132,Z724,Z724⟩,⟨Z1500,Z5073,Z1500,Z1500⟩,⟨Z2435,Z6733,Z2435,Z2435⟩,⟨Z3201,(R (R Z7527 u34 34) u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3378,Z7806,(R u65 Z32 65)⟩,⟨Z913,Z4664,Z913,Z913⟩,⟨(R Z1653 u88 88),(R Z5381 u36 36),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2649,Z6930,Z2649,Z2649⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3661,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1102 21),(R (R Z4798 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2064,Z5968,Z2064,Z2064⟩,⟨(R u56 Z2860 56),Z7087,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z645,(R (R Z3978 u8 8) u72 72),Z645,Z645⟩,⟨(R u27 Z1377 27),Z4913,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2348,(R (R Z6536 u34 34) u98 98),Z2348,Z2348⟩,⟨Z3089,Z7403,Z3089,Z3089⟩⟩,⟨⟨Z757,Z4198,Z757,Z757⟩,⟨Z1516,Z5097,Z1516,Z1516⟩,⟨Z2451,Z6777,Z2451,Z2451⟩,⟨Z3245,(R (R Z7688 u34 34) u98 98),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3446,Z7843,(R u1 Z90 1)⟩,⟨Z933,(R (R Z4736 u8 8) u72 72),Z933,Z933⟩,⟨Z1791,Z5443,Z1791,Z1791⟩,⟨Z2688,Z6983,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z450 65),Z3742,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1142 u85 85) u88 88),(R (R Z4819 u8 8) u72 72),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z6064 u34 34) u98 98),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u56 (R u24 Z2879 24) 56),Z7149,(R u56 (R u24 Z2879 24) 56),(R u56 (R u24 Z2879 24) 56)⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z4008 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1394,Z4963,Z1394,Z1394⟩,⟨(R Z2376 u102 102),(R (R Z6563 u34 34) u98 98),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3136 121),(R (R Z7449 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z778,Z4342,Z778,Z778⟩,⟨Z1537,(R Z5149 u36 36),Z1537,Z1537⟩,⟨(R Z2483 u108 108),(R (R Z6829 u34 34) u98 98),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3270,(R (R Z7736 u34 34) u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3517,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z982 91),(R (R Z4754 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1870 u98 98) u108 108),Z5535,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u101 Z2734 101),Z7011,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3786,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z4853 u8 8) u72 72),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 Z2227 44),Z6154,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2944 121),Z7314,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z699,(R (R Z4048 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1428 91),Z5021,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2405,Z6620,Z2405,Z2405⟩,⟨Z3180,Z7476,Z3180,Z3180⟩⟩,⟨⟨Z807,Z4452,Z807,Z807⟩,⟨(R u27 Z1554 27),Z5208,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2562 u34 34),Z6855,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3294,(R (R Z7759 u34 34) u98 98),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z7786,(R u65 Z20 65)⟩,⟨(R u65 Z872 65),Z4550,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u24 Z1620 24),(R Z5330 u36 36),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2626,(R (R Z6891 u34 34) u98 98),Z2626,Z2626⟩⟩,⟨⟨Z247,Z3598,Z247,Z247⟩,⟨(R Z1041 u88 88),(R (R Z4783 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u37 Z1971 37),(R Z5754 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2811 56),(R (R Z7058 u34 34) u98 98),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3873,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1307,(R (R Z4886 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u101 Z2310 101),Z6338,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2982 121),Z7375,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z729,Z4144,Z729,Z729⟩,⟨Z1504,(R Z5078 u36 36),Z1504,Z1504⟩,⟨Z2439,Z6739,Z2439,Z2439⟩,⟨Z3205,Z7531,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,Z7810,(R u1 Z36 1)⟩,⟨Z920,Z4684,Z920,Z920⟩,⟨(R Z1657 u88 88),Z5387,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2656,Z6938,Z2656,Z2656⟩⟩,⟨⟨(R Z326 u5 5),Z3668,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u24 Z1106 24),(R (R Z4802 u8 8) u72 72),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u121 Z2102 121),Z5996,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2864 56),(R (R Z7129 u34 34) u98 98),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z654,(R (R Z3986 u8 8) u72 72),Z654,Z654⟩,⟨(R u91 Z1381 91),Z4926,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2353 u38 38),(R (R Z6540 u34 34) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3099 u108 108),Z7409,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z761,Z4264,Z761,Z761⟩,⟨Z1520,Z5104,Z1520,Z1520⟩,⟨Z2455,Z6785,Z2455,Z2455⟩,⟨Z3252,(R (R Z7693 u34 34) u98 98),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3467,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z938 27),(R (R Z4740 u8 8) u72 72),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1812 u103 103),Z5457,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2695 u120 120),(R (R Z6993 u34 34) u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u10 Z471 10),Z3747,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1147 u88 88),(R (R Z4829 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2175 44),Z6078,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2930 121),Z7167,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z680,(R (R Z4016 u8 8) u72 72),Z680,Z680⟩,⟨(R u27 Z1400 27),Z4970,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2381 u102 102),Z6570,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3143 121),Z7453,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z784,Z4368,Z784,Z784⟩,⟨Z1541,Z5157,Z1541,Z1541⟩,⟨(R Z2487 u108 108),Z6837,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨(R u56 Z3275 56),(R (R Z7740 u34 34) u98 98),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3524,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u24 Z995 24),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1882 37),Z5599,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2753,Z7022,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z554 91),Z3823,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4858 u8 8) u72 72),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u44 Z2235 44),(R (R Z6256 u34 34) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2948 57),Z7351,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z706,Z4080,Z706,Z706⟩,⟨Z1447,Z5033,Z1447,Z1447⟩,⟨Z2412,Z6654,Z2412,Z2412⟩,⟨Z3186,Z7482,Z3186,Z3186⟩⟩,⟨⟨Z815,Z4470,Z815,Z815⟩,⟨(R u27 Z1566 27),Z5221,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2574,Z6860,Z2574,Z2574⟩,⟨Z3302,(R (R Z7763 u34 34) u98 98),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,Z7790,(R u65 Z24 65)⟩,⟨Z894,Z4592,Z894,Z894⟩,⟨(R u24 Z1626 24),(R Z5363 u36 36),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2639,Z6900,Z2639,Z2639⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3613,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4787 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2011,(R Z5780 u36 36),Z2011,Z2011⟩,⟨Z2845,Z7071,Z2845,Z2845⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3877,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1344,(R (R Z4901 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u101 Z2317 101),Z6370,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7386,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z745,Z4158,Z745,Z745⟩,⟨Z1508,Z5083,Z1508,Z1508⟩,⟨Z2443,Z6744,Z2443,Z2443⟩,⟨Z3209,Z7541,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3412,Z7815,(R u1 Z41 1)⟩,⟨Z925,Z4722,Z925,Z925⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5400,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u56 Z2665 56),Z6945,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3691,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u24 Z1110 24),(R (R Z4807 u8 8) u72 72),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2117,Z6026,Z2117,Z2117⟩,⟨(R u56 (R u24 Z2869 24) 56),(R (R Z7134 u34 34) u98 98),(R u56 (R u24 Z2869 24) 56),(R u56 (R u24 Z2869 24) 56)⟩⟩,⟨⟨Z668,(R (R Z3992 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1385 91),Z4943,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2358,(R (R Z6552 u34 34) u98 98),Z2358,Z2358⟩,⟨(R Z3103 u108 108),Z7438,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z770,Z4292,Z770,Z770⟩,⟨Z1527,(R Z5117 u36 36),Z1527,Z1527⟩,⟨Z2469,Z6790,Z2469,Z2469⟩,⟨Z3260,Z7699,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3472,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z964 91),(R (R Z4744 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1850,Z5474,Z1850,Z1850⟩,⟨Z2700,(R (R Z6998 u34 34) u98 98),Z2700,Z2700⟩⟩,⟨⟨(R u10 Z480 10),Z3753,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u24 Z1158 24),(R (R Z4840 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2214,Z6086,Z2214,Z2214⟩,⟨(R u121 Z2934 121),(R (R Z7297 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z684 10),(R (R Z4026 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1404 27),(R Z5002 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2391,Z6590,Z2391,Z2391⟩,⟨Z3155,Z7462,Z3155,Z3155⟩⟩,⟨⟨(R Z798 u8 8),Z4412,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1545,Z5177,Z1545,Z1545⟩,⟨(R u121 Z2516 121),(R (R Z6843 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u56 Z3279 56),(R (R Z7745 u34 34) u98 98),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨Z182,Z3547,Z182,Z182⟩,⟨(R u24 Z1008 24),(R (R Z4762 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1898 101),(R Z5610 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2771,Z7026,Z2771,Z2771⟩⟩,⟨⟨Z560,Z3833,Z560,Z560⟩,⟨(R u24 Z1212 24),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6270,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2952 57),(R (R Z7357 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z713,Z4112,Z713,Z713⟩,⟨Z1477,Z5054,Z1477,Z1477⟩,⟨Z2420,Z6688,Z2420,Z2420⟩,⟨Z3193,(R (R Z7512 u34 34) u98 98),Z3193,Z3193⟩⟩,⟨⟨(R Z824 u72 72),Z4512,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1585 91),Z5292,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2585,Z6870,Z2585,Z2585⟩,⟨(R Z3311 u120 120),(R (R Z7767 u34 34) u98 98),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3316 u120 120),Z7773,(R u1 Z9 1)⟩,⟨(R Z829 u72 72),Z4528,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1596 91),(R Z5317 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2593 u98 98),Z6877,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R Z190 u72 72),Z3568,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1030,(R (R Z4769 u8 8) u72 72),Z1030,Z1030⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5718,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2797,Z7031,Z2797,Z2797⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z3858,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4870 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2276,(R (R Z6311 u34 34) u98 98),Z2276,Z2276⟩,⟨(R u121 Z2975 121),Z7362,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z721,Z4127,Z721,Z721⟩,⟨Z1496,Z5065,Z1496,Z1496⟩,⟨(R Z2432 u103 103),Z6723,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3198,(R (R Z7523 u34 34) u98 98),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,Z7796,(R u65 Z29 65)⟩,⟨Z906,Z4632,Z906,Z906⟩,⟨Z1645,(R Z5377 u36 36),Z1645,Z1645⟩,⟨Z2646,Z6926,Z2646,Z2646⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3645,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 (R u21 Z1099 21) 24),(R (R Z4793 u8 8) u72 72),(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z5820,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7080,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R Z642 u5 5),Z3883,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1356 u74 74),Z4909,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2341,(R (R Z6533 u34 34) u98 98),Z2341,Z2341⟩,⟨Z3052,Z7397,Z3052,Z3052⟩⟩,⟨⟨Z753,Z4182,Z753,Z753⟩,⟨Z1513,(R Z5092 u36 36),Z1513,Z1513⟩,⟨(R u44 Z2448 44),Z6773,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3234,Z7558,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3441,Z7836,(R (R Z87 u74 74) u98 98)⟩,⟨Z930,(R (R Z4733 u8 8) u72 72),Z930,Z930⟩,⟨(R Z1787 u36 36),Z5432,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2682,Z6956,Z2682,Z2682⟩⟩,⟨⟨(R u1 Z417 1),Z3726,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1139,(R (R (R Z4816 u8 8) u36 36) u72 72),Z1139,Z1139⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6061 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u56 Z2876 56),Z7141,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z673,(R (R Z4002 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1391 91),Z4957,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2368,(R (R Z6558 u34 34) u98 98),Z2368,Z2368⟩,⟨(R u57 Z3118 57),(R (R Z7445 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z775,Z4320,Z775,Z775⟩,⟨Z1534,Z5139,Z1534,Z1534⟩,⟨Z2477,Z6800,Z2477,Z2477⟩,⟨(R u56 Z3266 56),Z7728,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z977 91),(R (R Z4751 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1866 u98 98) u108 108),Z5491,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7005,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u10 Z485 10),Z3776,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z4850 u8 8) u72 72),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2222,(R (R Z6130 u34 34) u98 98),Z2222,Z2222⟩,⟨(R u121 Z2941 121),(R (R Z7310 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z689 10),(R (R Z4040 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1425 91),Z5010,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2402,Z6612,Z2402,Z2402⟩,⟨Z3177,Z7467,Z3177,Z3177⟩⟩,⟨⟨(R Z803 u8 8),Z4428,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1550,Z5196,Z1550,Z1550⟩,⟨Z2537,Z6848,Z2537,Z2537⟩,⟨(R u56 Z3284 56),(R (R Z7756 u34 34) u98 98),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3323,Z7783,(R u1 Z17 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4544,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u24 Z1608 24),Z5324,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2619,Z6883,Z2619,Z2619⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3579,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1037 u88 88),(R (R Z4777 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1962 37),Z5735,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2804 u102 102),Z7053,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u44 Z585 44),Z3862,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4876 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2291 37),Z6319,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2979 121),Z7372,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z725,Z4138,Z725,Z725⟩,⟨Z1501,Z5074,Z1501,Z1501⟩,⟨(R u44 Z2436 44),Z6734,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3202,(R (R Z7528 u34 34) u98 98),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3380,Z7807,(R u65 Z33 65)⟩,⟨Z914,Z4668,Z914,Z914⟩,⟨(R Z1654 u88 88),Z5382,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2651,Z6931,Z2651,Z2651⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3663,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1103 21),(R (R Z4799 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u121 Z2093 121),Z5986,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2861 56),Z7090,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z647,(R (R Z3980 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1378 91),Z4914,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2350 u38 38),(R (R Z6537 u34 34) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3091,Z7405,Z3091,Z3091⟩⟩,⟨⟨Z758,Z4210,Z758,Z758⟩,⟨Z1517,Z5099,Z1517,Z1517⟩,⟨(R u44 Z2452 44),Z6778,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3246,(R (R Z7689 u34 34) u98 98),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3447,Z7845,(R u1 Z91 1)⟩,⟨Z934,(R (R Z4737 u8 8) u72 72),Z934,Z934⟩,⟨Z1799,Z5447,Z1799,Z1799⟩,⟨Z2689,Z6986,Z2689,Z2689⟩⟩,⟨⟨(R Z455 u74 74),Z3743,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1143 u85 85) u88 88),(R (R Z4826 u8 8) u72 72),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6066,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u56 Z2880 56),Z7150,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R u10 Z677 10),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1395 27),Z4964,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2377 u102 102),(R (R Z6564 u34 34) u98 98),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3137 121),(R (R Z7450 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z780,Z4348,Z780,Z780⟩,⟨Z1538,(R Z5151 u36 36),Z1538,Z1538⟩,⟨(R Z2484 u108 108),Z6830,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3271,(R (R Z7737 u34 34) u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3519,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z985,(R (R Z4755 u8 8) u72 72),Z985,Z985⟩,⟨(R u37 Z1878 37),Z5569,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2738 101),Z7012,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3787,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1199 u88 88),(R (R Z4854 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2229 44),Z6158,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2945 121),(R (R Z7343 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z700,Z4052,Z700,Z700⟩,⟨(R u91 Z1429 91),Z5022,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2406,Z6622,Z2406,Z2406⟩,⟨Z3181,Z7477,Z3181,Z3181⟩⟩,⟨⟨Z809,Z4460,Z809,Z809⟩,⟨(R u27 Z1559 27),Z5211,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2563,Z6857,Z2563,Z2563⟩,⟨Z3296,(R (R Z7760 u34 34) u98 98),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,Z7787,(R u65 Z21 65)⟩,⟨(R Z878 u85 85),Z4552,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u24 Z1621 24),Z5345,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2627,Z6893,Z2627,Z2627⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3599,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4784 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1972 37),(R Z5758 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2813 56),Z7060,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3874,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u10 Z1324 10),(R (R Z4887 u8 8) u72 72),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2311 101),Z6358,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2998,Z7376,Z2998,Z2998⟩⟩,⟨⟨Z732,Z4146,Z732,Z732⟩,⟨Z1505,Z5079,Z1505,Z1505⟩,⟨(R u44 Z2440 44),Z6740,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3206,Z7533,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3386,Z7811,(R u10 (R u1 Z37 1) 10)⟩,⟨Z921,Z4688,Z921,Z921⟩,⟨(R Z1658 u88 88),Z5390,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u56 Z2658 56),Z6940,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z343,Z3670,Z343,Z343⟩,⟨(R u24 Z1107 24),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u121 Z2106 121),Z5998,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 (R u24 Z2866 24) 56),(R (R Z7131 u34 34) u98 98),(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩⟩,⟨⟨Z657,(R (R Z3987 u8 8) u72 72),Z657,Z657⟩,⟨(R u91 Z1382 91),Z4928,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2354 u38 38),(R (R Z6546 u34 34) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3100,Z7410,Z3100,Z3100⟩⟩,⟨⟨Z764,Z4272,Z764,Z764⟩,⟨Z1521,Z5106,Z1521,Z1521⟩,⟨Z2463,Z6787,Z2463,Z2463⟩,⟨Z3257,(R (R Z7694 u34 34) u98 98),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3469,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z944 27),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R Z1813 u103 103),Z5462,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2696 u120 120),(R (R Z6995 u34 34) u98 98),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u10 Z472 10),Z3749,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1148,(R (R Z4836 u8 8) u72 72),Z1148,Z1148⟩,⟨Z2207,Z6080,Z2207,Z2207⟩,⟨(R u121 Z2931 121),Z7168,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z681,(R (R Z4020 u8 8) u72 72),Z681,Z681⟩,⟨(R u27 Z1401 27),Z4980,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2382,Z6572,Z2382,Z2382⟩,⟨(R u121 Z3144 121),Z7455,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z787,Z4372,Z787,Z787⟩,⟨Z1542,Z5158,Z1542,Z1542⟩,⟨(R u57 Z2490 57),(R (R Z6839 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3276,(R (R Z7742 u34 34) u98 98),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z175,Z3525,Z175,Z175⟩,⟨(R u24 Z1001 24),(R (R Z4759 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1883 37),Z5601,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u56 Z2764 56),Z7023,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3828,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u24 Z1206 24),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2236 44),Z6258,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2949 57),(R (R Z7353 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z707,Z4088,Z707,Z707⟩,⟨(R u21 Z1455 21),Z5034,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2414,Z6658,Z2414,Z2414⟩,⟨Z3187,Z7485,Z3187,Z3187⟩⟩,⟨⟨Z816,Z4472,Z816,Z816⟩,⟨(R u27 Z1571 27),Z5261,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2578,Z6861,Z2578,Z2578⟩,⟨Z3303,(R (R Z7764 u34 34) u98 98),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3355,Z7791,(R u65 Z25 65)⟩,⟨Z896,Z4596,Z896,Z896⟩,⟨Z1629,Z5366,Z1629,Z1629⟩,⟨Z2641,Z6917,Z2641,Z2641⟩⟩,⟨⟨Z290,Z3619,Z290,Z290⟩,⟨Z1095,(R (R Z4788 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u56 Z2019 56),Z5789,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨Z2847,(R (R Z7072 u34 34) u98 98),Z2847,Z2847⟩⟩,⟨⟨Z618,Z3879,Z618,Z618⟩,⟨Z1348,(R (R Z4902 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u101 Z2320 101),Z6372,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7387,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z749,Z4162,Z749,Z749⟩,⟨Z1509,Z5085,Z1509,Z1509⟩,⟨Z2444,Z6768,Z2444,Z2444⟩,⟨Z3210,Z7544,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3413,Z7816,(R u10 (R u1 Z43 1) 10)⟩,⟨Z926,Z4724,Z926,Z926⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5403,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2675,(R (R Z6949 u34 34) u98 98),Z2675,Z2675⟩⟩,⟨⟨(R Z352 u103 103),Z3692,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 Z1111 24),(R (R Z4810 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u44 Z2118 44),Z6038,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u56 Z2871 56),(R (R Z7135 u34 34) u98 98),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z669,(R (R Z3994 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1387 91),Z4945,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2359,(R (R Z6553 u34 34) u98 98),Z2359,Z2359⟩,⟨Z3105,Z7439,Z3105,Z3105⟩⟩,⟨⟨Z771,Z4296,Z771,Z771⟩,⟨Z1528,Z5119,Z1528,Z1528⟩,⟨Z2470,Z6792,Z2470,Z2470⟩,⟨Z3262,Z7701,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3473,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z967 91),(R (R Z4745 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1851,Z5478,Z1851,Z1851⟩,⟨(R u37 Z2703 37),(R (R Z6999 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u10 Z481 10),Z3754,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u21 Z1160 21),(R (R Z4842 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2217 u108 108),Z6088,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2935 121),Z7299,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z685,(R (R Z4028 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1421 91),Z5003,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,Z6592,Z2392,Z2392⟩,⟨Z3158,Z7463,Z3158,Z3158⟩⟩,⟨⟨(R Z799 u8 8),Z4416,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1546,Z5178,Z1546,Z1546⟩,⟨(R u121 Z2519 121),(R (R Z6844 u34 34) u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3280,(R (R Z7746 u34 34) u98 98),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z183,Z3550,Z183,Z183⟩,⟨Z1018,(R (R Z4765 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u101 Z1899 101),Z5661,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2778 u38 38),Z7027,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z565,Z3837,Z565,Z565⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6276,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2953 57),(R (R Z7358 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z717,Z4116,Z717,Z717⟩,⟨Z1483,Z5058,Z1483,Z1483⟩,⟨Z2421,Z6698,Z2421,Z2421⟩,⟨Z3194,Z7513,Z3194,Z3194⟩⟩,⟨⟨(R Z825 u72 72),(R Z4516 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1586 91),Z5313,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2588 u98 98),Z6871,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R Z3312 u120 120),(R (R Z7768 u34 34) u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41596 ok41596)
